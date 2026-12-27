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
private def s2454614 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1089553) (lf 155655) (lf 155655)) (lf 792726454291169416) (lf 118210990497987) (lf 1071986469458690250)) (node (node (lf 1695903) (lf 12080021521) (lf 1695903) (lf 1695903)) (lf 3288719401) (lf 15906480325) (lf 1851570)) (node (node (lf 31338296188951) (lf 119858981978166) (lf 31338296188951) (lf 31338296188951)) (lf 828762948696850582) (lf 119311441764553) (lf 3277077)) (node (lf 2885984291) (lf 95509714816837451367415836) (lf 843875) (lf 3342673))) (node (node (node (lf 172037) (lf 14362001413) (lf 172037) (lf 172037)) (lf 129204361715875) (lf 5436416069) (lf 139104127639757)) (node (node (lf 1812127763) (lf 15704342545) (lf 1812127763) (lf 1812127763)) (lf 3959840787) (lf 14966972619) (lf 210015244632158)) (node (node (lf 120409073885339) (lf 117661166649416) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119897) (lf 12765570287405265141786) (lf 3211559)) (node (lf 3557072931) (lf 140200551866543) (lf 7315677221) (lf 3440993))) (node (node (node (lf 1122313) (lf 196615) (lf 1122313) (lf 1122313)) (lf 7315365933) (lf 972891882211803272) (lf 16040943791)) (node (node (lf 46732801155093) (lf 15435874328) (lf 46732801155093) (lf 46732801155093)) (lf 11363464596172608782372) (lf 5704933395) (lf 17249050873)) (node (node (lf 499741) (lf 128657222615126) (lf 499741) (lf 499741)) (lf 32439015923739) (lf 696349) (lf 3506485)) (node (lf 56628540137507) (lf 1597507) (lf 130857387475110) (lf 3482023))) (node (node (node (lf 1679533) (lf 14630469639) (lf 1679533) (lf 1679533)) (lf 7449485359) (lf 1053955576194228418) (lf 17248936145)) (node (node (lf 47830836387863) (lf 139649252048936) (lf 47830836387863) (lf 47830836387863)) (lf 846777897163456660) (lf 14295793812) (lf 3211529)) (node (node (lf 12819112095) (lf 138555109113976) (lf 12819112095) (lf 12819112095)) (lf 1548349) (lf 69825364418591) (lf 3440961)) (node (lf 1384489) (lf 5704818755) (lf 59930565173291) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 11274616837) (lf 1204357) (lf 1204357)) (lf 1400875) (lf 127008023060679) (lf 1071985919098699946)) (node (node (lf 139273) (lf 12482723857) (lf 139273) (lf 139273)) (lf 11879702697) (lf 5436465223) (lf 17181909208)) (node (node (lf 10330428900450345582600) (lf 138550679928886) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3825655861) (lf 119311374647496) (lf 3375385)) (node (lf 11208532131) (lf 139100906021037) (lf 7181492323) (lf 3424597))) (node (node (node (lf 1220741) (lf 15435874309) (lf 1220741) (lf 1220741)) (lf 1053937981860438178) (lf 110514274869385) (lf 1135037413930401964)) (node (node (lf 82814444134824463330082835) (lf 16912449553) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12148170915) (lf 16040845519) (lf 210015244632158)) (node (node (lf 120409073868947) (lf 136352864600136) (lf 120409073868947) (lf 120409073868947)) (lf 66524279021593) (lf 122060489179290) (lf 3260715)) (node (lf 3557138469) (lf 860289795624386718) (lf 1603340847549022244) (lf 3391845))) (node (node (node (lf 900799099506311300) (lf 12080021511) (lf 900799099506311300) (lf 900799099506311300)) (lf 12684992683) (lf 58829979607107) (lf 17114718415)) (node (node (lf 83418980840616371656237060) (lf 17046683672) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 11363464596172608667668) (lf 6107586627) (lf 3195139)) (node (node (lf 12684894365) (lf 126458467762266) (lf 12684894365) (lf 12684894365)) (lf 1414162721943142426) (lf 12839492371139302883356) (lf 3424567)) (node (lf 100616656707747) (lf 5570617411) (lf 843817) (lf 3473779))) (node (node (node (lf 647185) (lf 15704342535) (lf 647185) (lf 647185)) (lf 11879702699) (lf 5167996997) (lf 17248919729)) (node (node (lf 84022336846697872777953286) (lf 116560312827956) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11437233557518980268054) (lf 1540282755446358086) (lf 3244301)) (node (lf 12819095703) (lf 8389107771) (lf 140202699612367) (lf 3547567)) (node (lf 26940786647049) (lf 117111478853827) (lf 13355938164705535475754) (lf 3473789)))) (node (node (node (node (lf 1335431) (lf 12214255621) (lf 1335431) (lf 1335431)) (lf 58827831894059) (lf 127008023109831) (lf 7315742765)) (node (node (lf 1187977) (lf 14227767313) (lf 1187977) (lf 1187977)) (lf 3691421747) (lf 7449731143) (lf 2072701)) (node (node (lf 50031738740763) (lf 117660227125306) (lf 50031738740763) (lf 50031738740763)) (lf 3825655833) (lf 1794139) (lf 3522841)) (node (lf 11476983971) (lf 851282596235411612) (lf 7181459491) (lf 3424599))) (node (node (node (lf 73735) (lf 16643981317) (lf 73735) (lf 73735)) (lf 3288703019) (lf 119311039013061) (lf 69826438324303)) (node (node (lf 10403111059) (lf 11274616856) (lf 10403111059) (lf 10403111059)) (lf 12282388627) (lf 12396576851988690042896) (lf 140203773386943)) (node (node (lf 1286173) (lf 119860995244116) (lf 1286173) (lf 1286173)) (lf 136901614280873) (lf 745549) (lf 3260721)) (node (lf 99517413499043) (lf 1144019320927797406) (lf 131407143526599) (lf 3342697))) (node (node (node (lf 9887797121271134814212) (lf 12482723847) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906250925) (lf 120410282221763) (lf 131407411994799)) (node (node (lf 117110136348821) (lf 109962437656616) (lf 117110136348821) (lf 117110136348821)) (lf 103915996995733) (lf 5704933445) (lf 3326211)) (node (node (lf 2214846491) (lf 139652607492186) (lf 2214846491) (lf 2214846491)) (lf 105015911276699) (lf 6376054863) (lf 3391803)) (node (lf 127005875314855) (lf 13624713411) (lf 991305) (lf 3375481))) (node (node (node (lf 9961593105864873607174) (lf 16912449543) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11745452199) (lf 7315529805) (lf 1153052362329948336)) (node (node (lf 118208171532435) (lf 128654940913716) (lf 118208171532435) (lf 118208171532435)) (lf 105015777091751) (lf 122610110881991) (lf 3162383)) (node (lf 2214846489) (lf 68723570860077) (lf 1144036915530088654) (lf 3227973)) (node (lf 97318121824421) (lf 954875284410613892) (lf 131407546245291) (lf 3408255)))) (node (node (node (node (lf 1597603) (lf 13422362629) (lf 1597603) (lf 1597603)) (lf 129204361732267) (lf 8486466157489704943750) (lf 8389500973)) (node (node (lf 1543675923) (lf 14630469649) (lf 1543675923) (lf 1543675923)) (lf 3959873587) (lf 14027448519) (lf 17181941996)) (node (node (lf 102815008792731) (lf 136351925076026) (lf 102815008792731) (lf 102815008792731)) (lf 3825639449) (lf 6107586587) (lf 3277083)) (node (lf 8338730055520019054755) (lf 1135011022027194524) (lf 15772442819) (lf 3277149))) (node (node (node (lf 1122439) (lf 17046683653) (lf 1122439) (lf 1122439)) (lf 3288703013) (lf 972891882211819716) (lf 13503516619794991923246)) (node (node (lf 1220629) (lf 13422362648) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 941365585509941392) (lf 140203706269886)) (node (node (lf 2214830101) (lf 138552693194836) (lf 2214830101) (lf 2214830101)) (lf 136351858458792) (lf 8389353549) (lf 3375413)) (node (lf 810742502000967812) (lf 175925887434784) (lf 130857387704518) (lf 3457387))) (node (node (node (lf 1286277) (lf 14227767303) (lf 1286277) (lf 1286277)) (lf 8707709976289488486564) (lf 129206509461699) (lf 140203773452463)) (node (node (lf 1237015) (lf 126455112319016) (lf 1237015) (lf 1237015)) (lf 846777897163571364) (lf 119311307415701) (lf 3514795)) (node (node (lf 6375596059) (lf 139653412798566) (lf 6375596059) (lf 6375596059)) (lf 855787295844221082) (lf 52232909938767) (lf 3178813)) (node (lf 127005875364007) (lf 15235375299) (lf 1621361843396739112) (lf 3506553))) (node (node (node (lf 1302663) (lf 196625) (lf 1302663) (lf 1302663)) (lf 16040452263) (lf 13758980293) (lf 811059)) (node (node (lf 963857191810515078) (lf 102266795671606) (lf 963857191810515078) (lf 963857191810515078)) (lf 105015642841239) (lf 122060287959190) (lf 3293455)) (node (lf 270361) (lf 8389107757) (lf 1144036915261587614) (lf 3244363)) (node (lf 101716705222821) (lf 56630687899719) (lf 131407411962059) (lf 3539327))))) (node (node (node (node (node (lf 548871) (lf 1187973) (lf 548871) (lf 548871)) (lf 828755251310133384) (lf 127007083520195) (lf 1071986469458690218)) (node (node (lf 1695919) (lf 12080783412) (lf 1695919) (lf 1695919)) (lf 3288703017) (lf 1062963875027697860) (lf 2039929)) (node (node (lf 10330428900450345598996) (lf 126456051843126) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 855785096552431766) (lf 136903762043093) (lf 3293461)) (node (lf 2886000675) (lf 103916399665325) (lf 876643) (lf 3227987))) (node (node (node (lf 303109) (lf 14362386518) (lf 303109) (lf 303109)) (lf 129205167055019) (lf 5436416009) (lf 139104127639725)) (node (node (lf 3422740499) (lf 15704662122) (lf 3422740499) (lf 3422740499)) (lf 92484965266054652776169490) (lf 16040714443) (lf 25636626542)) (node (node (lf 102815008776339) (lf 119860189937736) (lf 102815008776339) (lf 102815008776339)) (lf 3825541145) (lf 122610245001371) (lf 3457321)) (node (lf 29140078370853) (lf 140200551866527) (lf 892965) (lf 3490145))) (node (node (node (lf 40134926082057) (lf 1105944) (lf 40134926082057) (lf 40134926082057)) (lf 90673421238059478307651620) (lf 1663051) (lf 17114718439)) (node (node (lf 46732801187861) (lf 15704342552) (lf 46732801187861) (lf 46732801187861)) (lf 11363464596172608782356) (lf 6107619411) (lf 141304291885304)) (node (node (lf 10537361557) (lf 136353804124246) (lf 10537361557) (lf 10537361557)) (lf 1414163272303001642) (lf 1024077) (lf 3522869)) (node (lf 56628540203047) (lf 4765294659) (lf 1071983720075411622) (lf 3359091))) (node (node (node (lf 918828892453732484) (lf 14630838362) (lf 918828892453732484) (lf 918828892453732484)) (lf 3154468903) (lf 1053962173263995074) (lf 17248936113)) (node (node (lf 47832447000599) (lf 100067638165556) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 118761551593620) (lf 3227913)) (node (node (lf 10671579287) (lf 139654620758136) (lf 10671579287) (lf 10671579287)) (lf 4094124085) (lf 122610245099727) (lf 3473729)) (node (lf 26940786663461) (lf 5704851525) (lf 59930564976683) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 11275378728) (lf 1335429) (lf 1335429)) (lf 32438747504683) (lf 118211393151171) (lf 1941613)) (node (node (lf 270353) (lf 12483436602) (lf 270353) (lf 270353)) (lf 11879686313) (lf 7449747535) (lf 17181909176)) (node (node (lf 1269787) (lf 139650191573046) (lf 1269787) (lf 1269787)) (lf 31339772813337) (lf 136354006221012) (lf 3408153)) (node (lf 11476967587) (lf 139100906021021) (lf 6913024067) (lf 3473749))) (node (node (node (lf 1351813) (lf 15436128358) (lf 1351813) (lf 1351813)) (lf 1053944579064430763) (lf 119311039013063) (lf 1957999)) (node (node (lf 10134659219) (lf 16912621692) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 8781650092566125297862) (lf 141304358887647)) (node (node (lf 837756402579759250) (lf 138551887888456) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107974313) (lf 14698496154) (lf 3309867)) (node (lf 88253503491431971867082756) (lf 1144019321196298414) (lf 1892455) (lf 3424613))) (node (node (node (lf 237585) (lf 12080701492) (lf 237585) (lf 237585)) (lf 15906218155) (lf 12175256455500821782594) (lf 17114718383)) (node (node (lf 99516339626131) (lf 98967321215016) (lf 99516339626131) (lf 99516339626131)) (lf 103916265447603) (lf 6107586579) (lf 3219847)) (node (node (lf 12684861589) (lf 128657491050586) (lf 12684861589) (lf 12684861589)) (lf 105016045559987) (lf 1826911) (lf 3506487)) (node (lf 127004935774371) (lf 6644359235) (lf 8121016393) (lf 3506547))) (node (node (node (lf 385055) (lf 15704580202) (lf 385055) (lf 385055)) (lf 11879702695) (lf 630859) (lf 140753462198480)) (node (node (lf 84023517438318590189256710) (lf 117659824472116) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1396146674501730326) (lf 1540282755446358038) (lf 3260685)) (node (lf 14966579351) (lf 33539064504365) (lf 140202699612319) (lf 3391811)) (node (lf 3288670245) (lf 117111747289283) (lf 13355929156955920744490) (lf 3539325)))) (node (node (node (node (lf 1597575) (lf 12214902838) (lf 1597575) (lf 1597575)) (lf 58827831861283) (lf 7896134315035445444742) (lf 68726792478797)) (node (node (lf 1319057) (lf 14228267092) (lf 1319057) (lf 1319057)) (lf 3959857203) (lf 7449862223) (lf 8389500989)) (node (node (lf 50031738707987) (lf 119859250413626) (lf 50031738707987) (lf 50031738707987)) (lf 8120639543) (lf 6376087635) (lf 3162395)) (node (lf 12013854883) (lf 1135011022429913260) (lf 15772475619) (lf 3490135))) (node (node (node (lf 188423) (lf 16644087928) (lf 188423) (lf 188423)) (lf 3020251173) (lf 114912455598217) (lf 69826438324271)) (node (node (lf 12013723795) (lf 12080021528) (lf 12013723795) (lf 12013723795)) (lf 12550824099) (lf 114912858317001) (lf 140754603065566)) (node (node (lf 2214830107) (lf 126458065109076) (lf 2214830107) (lf 2214830107)) (lf 101717040857256) (lf 1024091) (lf 3309873)) (node (lf 99517413531813) (lf 4094042145) (lf 131407143526567) (lf 3359083))) (node (node (node (lf 1286289) (lf 12483354682) (lf 1286289) (lf 1286289)) (lf 12684992677) (lf 129206375243971) (lf 140203773485263)) (node (node (lf 810733704834072708) (lf 116559507521576) (lf 810733704834072708) (lf 810733704834072708)) (lf 99517816152213) (lf 5704933397) (lf 3416479)) (node (node (lf 2214846487) (lf 128658296356966) (lf 2214846487) (lf 2214846487)) (lf 105015911211163) (lf 8523604055) (lf 3440955)) (node (lf 100617059360931) (lf 15235326147) (lf 991273) (lf 3408249))) (node (node (node (lf 1302673) (lf 16912539772) (lf 1302673) (lf 1302673)) (lf 12819226795) (lf 630853) (lf 140753461969072)) (node (node (lf 118209782145171) (lf 136351522422836) (lf 118209782145171) (lf 118209782145171)) (lf 105015777091735) (lf 122610110881943) (lf 3211535)) (node (lf 270367) (lf 4094074925) (lf 1004422578034032798) (lf 3162439)) (node (lf 101716168335525) (lf 1630279) (lf 130307900334283) (lf 3441023)))) (node (node (node (node (lf 873787397950718084) (lf 13422862408) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204227498147) (lf 1646665) (lf 16980484331)) (node (node (lf 1812111379) (lf 14630920282) (lf 1812111379) (lf 1812111379)) (lf 3691405347) (lf 14966989007) (lf 17181941948)) (node (node (lf 120407194837147) (lf 138550948364346) (lf 120407194837147) (lf 120407194837147)) (lf 8120639541) (lf 6107521051) (lf 3490079)) (node (lf 1351717) (lf 105015911309487) (lf 15772442787) (lf 3318163))) (node (node (node (lf 1237127) (lf 17046741118) (lf 1237127) (lf 1237127)) (lf 4094042157) (lf 936859236700815496) (lf 16040943847)) (node (node (lf 29138736029715) (lf 14227767320) (lf 29138736029715) (lf 29138736029715)) (lf 31339638579237) (lf 5839167571) (lf 141304359002361)) (node (node (lf 270365) (lf 139652204838996) (lf 270365) (lf 270365)) (lf 1531963) (lf 8389353501) (lf 3391797)) (node (lf 1368103) (lf 175925887369248) (lf 130857387704486) (lf 3539307))) (node (node (node (lf 1417349) (lf 14228185172) (lf 1417349) (lf 1417349)) (lf 1433647) (lf 129207314800843) (lf 9372022478413690945710)) (node (node (lf 30238247673875) (lf 128654135607336) (lf 30238247673875) (lf 30238247673875)) (lf 846777897163571348) (lf 14497259716) (lf 3547567)) (node (node (lf 6375596055) (lf 136355146301546) (lf 6375596055) (lf 6375596055)) (lf 855787295844155546) (lf 69825364451415) (lf 3350935)) (node (lf 6715398561535624495238) (lf 1017924579749298371) (lf 1925227) (lf 3539321))) (node (node (node (lf 1433735) (lf 1187864) (lf 1433735) (lf 1433735)) (lf 16040583343) (lf 15906480331) (lf 679987)) (node (node (lf 963870385950048390) (lf 109963377180726) (lf 963870385950048390) (lf 963870385950048390)) (lf 105015642742935) (lf 118761685827734) (lf 3424531)) (node (lf 10805821584) (lf 8389107741) (lf 778273) (lf 3342667)) (node (lf 97318121808009) (lf 56630687883331) (lf 131407411962027) (lf 1105925))))) (node (node (node (node (node (lf 286739) (lf 196613) (lf 286739) (lf 286739)) (lf 828759099802173576) (lf 118211393167559) (lf 1071986469458493610)) (node (node (lf 927837191354318982) (lf 12214255633) (lf 927837191354318982) (lf 927837191354318982)) (lf 11215841098488869093392) (lf 1695823) (lf 25233924152)) (node (node (lf 10330428896601853558792) (lf 128655075131446) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 855784546461073558) (lf 136903762043081) (lf 3227927)) (node (lf 3422904355) (lf 103916399665309) (lf 811075) (lf 3375445))) (node (node (node (lf 565253) (lf 14630469637) (lf 565253) (lf 565253)) (lf 129205167022243) (lf 114912455614661) (lf 16980484301)) (node (node (lf 5570224147) (lf 16643981329) (lf 5570224147) (lf 5570224147)) (lf 12282405043) (lf 14966972615) (lf 25636626526)) (node (node (lf 120407194820755) (lf 126457259802696) (lf 120407194820755) (lf 120407194820755)) (lf 8120639529) (lf 14899962058) (lf 3162411)) (node (lf 3020234789) (lf 140200551833775) (lf 565285) (lf 3514795))) (node (node (node (lf 79791760605864921497911300) (lf 11274616839) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879686315) (lf 58829979623499) (lf 16040911055)) (node (node (lf 83418980732527781374738436) (lf 16643981336) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11363446580124630417428) (lf 5839151171) (lf 3162371)) (node (node (lf 12684861595) (lf 138552827412566) (lf 12684861595) (lf 12684861595)) (lf 1414163272303001626) (lf 1024029) (lf 3359031)) (node (lf 88859811084653856798556166) (lf 5033730115) (lf 991335) (lf 3391859))) (node (node (node (lf 253969) (lf 15435874311) (lf 253969) (lf 253969)) (lf 7449468971) (lf 1053962173398212802) (lf 16040730801)) (node (node (lf 47832446984211) (lf 102266661453876) (lf 47832446984211) (lf 47832446984211)) (lf 1396146674501828646) (lf 1761367) (lf 3178765)) (node (node (lf 12819095707) (lf 139654889193596) (lf 12819095707) (lf 12819095707)) (lf 4094124077) (lf 140202699612375) (lf 3506497)) (node (lf 2751782949) (lf 5704884293) (lf 61030076801067) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 12080021509) (lf 1597573) (lf 1597573)) (lf 58827831877675) (lf 127007486173379) (lf 8389501035)) (node (node (lf 401425) (lf 13422362641) (lf 401425) (lf 401425)) (lf 797232803100295312) (lf 5302214727) (lf 140754200232120)) (node (node (lf 32437673631771) (lf 109963645616186) (lf 32437673631771) (lf 32437673631771)) (lf 66524279136309) (lf 136354006221000) (lf 3424537)) (node (lf 12013838499) (lf 139100905971885) (lf 6913024035) (lf 3359063))) (node (node (node (lf 1613957) (lf 15704342533) (lf 1613957) (lf 1613957)) (lf 1053944578930204834) (lf 114912455614601) (lf 69826438324327)) (node (node (lf 10403094675) (lf 17046683665) (lf 10403094675) (lf 10403094675)) (lf 12550856883) (lf 1712209) (lf 141304358887615)) (node (node (lf 981871590655615122) (lf 139651399532616) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297269) (lf 122060489179290) (lf 3457325)) (node (lf 95119098552483) (lf 1144019321196298398) (lf 7449927751) (lf 3457381))) (node (node (node (lf 368657) (lf 12214255623) (lf 368657) (lf 368657)) (lf 11879686309) (lf 120410416455883) (lf 140203773485287)) (node (node (lf 117108525670547) (lf 100066832859176) (lf 117108525670547) (lf 117108525670547)) (lf 101716973740181) (lf 102157552558725185994768402) (lf 3227907)) (node (node (lf 846764701413228692) (lf 136354072559706) (lf 846764701413228692) (lf 846764701413228692)) (lf 105016045559963) (lf 6376087639) (lf 3522871)) (node (lf 100617059377319) (lf 97322144410151951708749891) (lf 8121016361) (lf 3539315))) (node (node (node (lf 647199) (lf 16643981319) (lf 647199) (lf 647199)) (lf 12819243183) (lf 7315497035) (lf 140753462198448)) (node (node (lf 84023517546408279781031942) (lf 119858847760436) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 105015777091763) (lf 1540278906820018198) (lf 3293453)) (node (lf 14966841503) (lf 33539064504349) (lf 140202699579599) (lf 3424579)) (node (lf 3288670217) (lf 117111747322053) (lf 13355938164155175485482) (lf 3359103)))) (node (node (node (node (lf 1335443) (lf 12482723845) (lf 1335443) (lf 1335443)) (lf 10994520702001000833058) (lf 8486430125394151096454) (lf 68726792478765)) (node (node (lf 1450129) (lf 14362001425) (lf 1450129) (lf 1450129)) (lf 3557187619) (lf 100949364644900102929465414) (lf 208915598770236)) (node (node (lf 10404224882845128286226) (lf 126456320278586) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279136281) (lf 6376087627) (lf 3195163)) (node (lf 15235080355) (lf 1135011022429913244) (lf 15504007363) (lf 3539287))) (node (node (node (lf 319495) (lf 16912449541) (lf 319495) (lf 319495)) (lf 4094009387) (lf 119310502109321) (lf 69826438291535)) (node (node (lf 12013756563) (lf 12214255640) (lf 12013756563) (lf 12013756563)) (lf 12550824083) (lf 14027448521) (lf 140754603065534)) (node (node (lf 1946378261) (lf 128657088397396) (lf 1946378261) (lf 1946378261)) (lf 136351858475188) (lf 745501) (lf 3227955)) (node (lf 774711505958748292) (lf 1441184869865881632) (lf 127008828350631) (lf 3391851))) (node (node (node (lf 1417361) (lf 13422362631) (lf 1417361) (lf 1417361)) (lf 15906218149) (lf 129207314784459) (lf 140203773485231)) (node (node (lf 954848892909928580) (lf 117659019165736) (lf 954848892909928580) (lf 954848892909928580)) (lf 103916265447573) (lf 5704818709) (lf 3449251)) (node (node (lf 6375612447) (lf 136354877866086) (lf 6375612447) (lf 6375612447)) (lf 102816351084699) (lf 8523604047) (lf 3473723)) (node (lf 127005338427555) (lf 13624729795) (lf 598057) (lf 3424633))) (node (node (node (lf 1433745) (lf 17046683655) (lf 1433745) (lf 1433745)) (lf 16040452267) (lf 893005) (lf 140753327751344)) (node (node (lf 118209782210711) (lf 138550545711156) (lf 118209782210711) (lf 118209782210711)) (lf 101717107859607) (lf 122609976533143) (lf 3244303)) (node (lf 2214830105) (lf 4094074909) (lf 1144036915530088606) (lf 3342663)) (node (lf 101716705222823) (lf 43435608825923) (lf 130307900334251) (lf 3473791)))) (node (node (node (node (lf 1089541) (lf 14227767301) (lf 1089541) (lf 1089541)) (lf 129205167038635) (lf 4899528773) (lf 15906726093)) (node (node (lf 3422724115) (lf 15435874321) (lf 3422724115) (lf 3422724115)) (lf 3691405331) (lf 16040730831) (lf 16980476092)) (node (node (lf 102814874558611) (lf 139650460008506) (lf 102814874558611) (lf 102814874558611)) (lf 31339638497305) (lf 52232909905947) (lf 3178789)) (node (lf 29139809902627) (lf 105015911309471) (lf 1053968771877191842) (lf 3375457))) (node (node (node (lf 1368199) (lf 1105937) (lf 1368199) (lf 1368199)) (lf 7315267629) (lf 972888033719779464) (lf 17114718443)) (node (node (lf 46732801122323) (lf 14362001432) (lf 46732801122323) (lf 46732801122323)) (lf 33538661834789) (lf 6107603027) (lf 17249067261)) (node (node (lf 4093878293) (lf 119861129461846) (lf 4093878293) (lf 4093878293)) (lf 33539064487979) (lf 696397) (lf 3424565)) (node (lf 30239321546787) (lf 175925618933792) (lf 1071983720075411622) (lf 3285391))) (node (node (node (lf 1417373) (lf 14362001415) (lf 1417373) (lf 1417373)) (lf 3288719403) (lf 129207314768067) (lf 17248936173)) (node (node (lf 47830433718291) (lf 136350717116456) (lf 47830433718291) (lf 47830433718291)) (lf 828761849185206420) (lf 14497259668) (lf 3383707)) (node (node (lf 10551960966121102983190) (lf 138554169589866) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 846779546229620890) (lf 69825364451359) (lf 3375425)) (node (lf 8486285992611741450374) (lf 1613893) (lf 61030211084363) (lf 3187075))) (node (node (node (lf 1695879) (lf 11274616849) (lf 1695879) (lf 1695879)) (lf 8781505959783715651750) (lf 14027432133) (lf 203416228479026)) (node (node (lf 963870386419851398) (lf 116560447045686) (lf 963870386419851398) (lf 963870386419851398)) (lf 855785096552530086) (lf 999917878962077846) (lf 3178773)) (node (lf 10805805200) (lf 68723570810925) (lf 193520355377184) (lf 3408207)) (node (lf 6789194545579406164104) (lf 56630687948871) (lf 131407411765419) (lf 1089543))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1089560) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 828759099802157192) (lf 127007486189767) (lf 1062978719843958954)) (node (node (lf 1187857) (lf 12215001142) (lf 1187857) (lf 1187857)) (lf 11879702701) (lf 5436465227) (lf 141303956054201)) (node (node (lf 10330428900450345598984) (lf 136351656640566) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1515577) (lf 136903762026697) (lf 3277079)) (node (lf 6644129827) (lf 139100906021045) (lf 811043) (lf 3391829))) (node (node (node (lf 1122437) (lf 14630821978) (lf 1122437) (lf 1122437)) (lf 837765199746654370) (lf 119310502125765) (lf 16980484269)) (node (node (lf 5570256915) (lf 16644186232) (lf 5570256915) (lf 5570256915)) (lf 12550840499) (lf 16040714439) (lf 210015244632158)) (node (node (lf 120409073901723) (lf 128656283091016) (lf 120409073901723) (lf 120409073901723)) (lf 8120639513) (lf 14899962010) (lf 3244331)) (node (lf 3557105701) (lf 140200551833759) (lf 7315431461) (lf 3375461))) (node (node (node (lf 756683911430455428) (lf 11275395112) (lf 756683911430455428) (lf 756683911430455428)) (lf 11611234469) (lf 58829979639883) (lf 16040911023)) (node (node (lf 83418980840616371454885892) (lf 16912449560) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11363464594523139899412) (lf 5839151123) (lf 3187075)) (node (node (lf 10805813397) (lf 139652339056726) (lf 10805813397) (lf 10805813397)) (lf 1414163272302936090) (lf 8389304349) (lf 3408183)) (node (lf 96218610196643) (lf 5033746499) (lf 843849) (lf 3424627))) (node (node (node (lf 385041) (lf 15436144742) (lf 385041) (lf 385041)) (lf 7449468967) (lf 1679437) (lf 17248919761)) (node (node (lf 47832447049751) (lf 109963242962996) (lf 47832447049751) (lf 47832447049751)) (lf 1396146674501828630) (lf 47834326425623) (lf 3195149)) (node (lf 14966579355) (lf 4094124061) (lf 122610245099679) (lf 3522881)) (node (lf 26940786663433) (lf 97926090784102505085681668) (lf 13355938164705535475786) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 12080685108) (lf 1204359) (lf 1204359)) (lf 58827026554915) (lf 127008023044291) (lf 7315742797)) (node (node (lf 663569) (lf 13422960712) (lf 663569) (lf 663569)) (lf 1466419) (lf 6375989323) (lf 16711876792)) (node (node (lf 50031738724379) (lf 116560715481146) (lf 50031738724379) (lf 50031738724379)) (lf 3825655849) (lf 136354006204616) (lf 3490073)) (node (lf 15235063971) (lf 139100905971869) (lf 7181459523) (lf 3408215))) (node (node (node (lf 1105927) (lf 15704563818) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 119310502125705) (lf 61030076833839)) (node (node (lf 12013707411) (lf 17046839422) (lf 12013707411) (lf 12013707411)) (lf 12282388643) (lf 5436465225) (lf 141304358756543)) (node (node (lf 981886983952629915) (lf 117661971955796) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614297257) (lf 745557) (lf 3178801)) (node (lf 99517145063587) (lf 1144019321196232862) (lf 7449927719) (lf 3211625))) (node (node (node (lf 630801) (lf 12214919222) (lf 630801) (lf 630801)) (lf 12685025453) (lf 129206509478091) (lf 131407411994831)) (node (node (lf 117110136283283) (lf 102265856147496) (lf 117110136283283) (lf 117110136283283)) (lf 103915996995749) (lf 1744981) (lf 3260675)) (node (node (lf 1302559) (lf 138553095848026) (lf 1302559) (lf 1302559)) (lf 103916399648939) (lf 8523604059) (lf 3359035)) (node (lf 127005338443943) (lf 13356277955) (lf 6912811049) (lf 3252619))) (node (node (node (lf 647215) (lf 16644104312) (lf 647215) (lf 647215)) (lf 16040468655) (lf 663629) (lf 130857723101360)) (node (node (lf 100615985488019) (lf 126455917625396) (lf 100615985488019) (lf 100615985488019)) (lf 101717107957927) (lf 1540282755446259734) (lf 3326221)) (node (lf 8191210140627843104918) (lf 68723570860085) (lf 140202699579551) (lf 3178821)) (node (lf 89462576903014139050622984) (lf 918844288368394372) (lf 131407546245323) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 12483338298) (lf 1597587) (lf 1597587)) (lf 10994736874783114616866) (lf 8486466157489772093574) (lf 8389501005)) (node (node (lf 1712273) (lf 14362484822) (lf 1712273) (lf 1712273)) (lf 3557187603) (lf 14027448523) (lf 141304224653501)) (node (node (lf 10404368998033204142098) (lf 128655343566906) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825639465) (lf 6107586635) (lf 3244315)) (node (lf 15235113123) (lf 1135011022429847708) (lf 15504007331) (lf 3391835))) (node (node (node (lf 581639) (lf 16912523388) (lf 581639) (lf 581639)) (lf 7315234859) (lf 119311039013001) (lf 69826438291503)) (node (node (lf 801725406134829203) (lf 12482723864) (lf 801725406134829203) (lf 801725406134829203)) (lf 6863008549520194945170) (lf 14027432137) (lf 140754602934462)) (node (node (lf 237595) (lf 136353669906516) (lf 237595) (lf 237595)) (lf 136351858475176) (lf 8389353557) (lf 3277107)) (node (lf 810740302977712260) (lf 175925887434800) (lf 131407143297191) (lf 3441003))) (node (node (node (lf 1679505) (lf 13422878792) (lf 1679505) (lf 1679505)) (lf 15906349229) (lf 120410416439491) (lf 140203773452495)) (node (node (lf 954862087519248516) (lf 119858042454056) (lf 954862087519248516) (lf 954862087519248516)) (lf 103915996881045) (lf 1531270608053633044) (lf 3482023)) (node (node (lf 2080595991) (lf 138553901154406) (lf 2080595991) (lf 2080595991)) (lf 855787295844221098) (lf 8523603999) (lf 3522875)) (node (lf 127005875298467) (lf 15235342531) (lf 8120770601) (lf 3449251))) (node (node (node (lf 1695889) (lf 17046757502) (lf 1695889) (lf 1695889)) (lf 12819226791) (lf 14027432139) (lf 811091)) (node (node (lf 819742003734659206) (lf 139650057355316) (lf 819742003734659206) (lf 819742003734659206)) (lf 105015642841255) (lf 122060287959238) (lf 3260687)) (node (lf 270365) (lf 8389107765) (lf 1144036915530023070) (lf 3162443)) (node (lf 101716168335497) (lf 47833655337027) (lf 130307900137643) (lf 3506559)))) (node (node (node (node (lf 73733) (lf 14228168788) (lf 73733) (lf 73733)) (lf 102816082649251) (lf 5436416071) (lf 15906726061)) (node (node (lf 5570207763) (lf 15436226662) (lf 5570207763) (lf 5570207763)) (lf 3959840803) (lf 13893198023) (lf 2089087)) (node (node (lf 120407060603027) (lf 116561655005256) (lf 120407060603027) (lf 120407060603027)) (lf 66524279119913) (lf 50033349713947) (lf 3227941)) (node (lf 29140078338083) (lf 140200551866551) (lf 811045) (lf 3408225))) (node (node (node (lf 1630343) (lf 1187975) (lf 1630343) (lf 1630343)) (lf 7315234853) (lf 972891882211819656) (lf 16040943823)) (node (node (lf 29139004497941) (lf 14630469656) (lf 29139004497941) (lf 29139004497941)) (lf 29140480991253) (lf 5704933443) (lf 17249067257)) (node (node (lf 237589) (lf 126458199326806) (lf 237589) (lf 237589)) (lf 33539064422427) (lf 1024085) (lf 3473717)) (node (lf 56628540153895) (lf 1441184869865881632) (lf 127008761233574) (lf 3309935))) (node (node (node (lf 1679517) (lf 14362402902) (lf 1679517) (lf 1679517)) (lf 3288719399) (lf 981897982156300482) (lf 16040960177)) (node (node (lf 30238650343447) (lf 138549740404776) (lf 30238650343447) (lf 30238650343447)) (lf 846776247694688404) (lf 118761551593620) (lf 3178761)) (node (node (lf 10805829783) (lf 139653681234026) (lf 10805829783) (lf 10805829783)) (lf 855786745484361882) (lf 69825364418639) (lf 3408193)) (node (lf 8486322024707295297670) (lf 4899512387) (lf 61030211084331) (lf 3219847))) (node (node (node (lf 1433759) (lf 11275477032) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 15906513101) (lf 1859763)) (node (node (lf 18143619768341) (lf 117659958689846) (lf 18143619768341) (lf 18143619768341)) (lf 855785096552530070) (lf 122060220711062) (lf 3227925)) (node (lf 1335331) (lf 68723570810909) (lf 1859683) (lf 3211601)) (node (lf 828759099802173604) (lf 98531217785703672605851654) (lf 129207851638955) (lf 1187845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x259e189831b11c5 0x16fa4b4c3251199 0x25b6204896b83a2 0x1f9a4b7c1cb0b7d) (w 0x1bcc03849718daa 0x1b243ef86f292e7 0x70c4bac00700e2 0x115c1ed49778382)) (q (w 0x25ee20484f692f3 0x25aa4bec3770d29 0x15a4292496b8cfe 0x18a4c0c45b12ff) (w 0x1ad2310c6230c42 0x1aec35946238d76 0x261631380629307 0x1b924c3c7ef0e89))) (q (q (w 0x262602886c50fba 0x1174303498b800e 0x1b14003498d8b32 0x14436586e68d8b) (w 0x1a62373c6f30d97 0x11ec031498f8d7a 0x2646301860904ae 0x26224c9c38b0c41)) (q (w 0x1ad24c4c0070352 0x164c34049958c7a 0x1b4c39d82c2932f 0x15ac2b480849333) (w 0x267630d86009337 0x1eb24cfc0e305cd 0xfcc25549a18dae 0x268e09485268957)))) (q (q (q (w 0x26961ac816d0a4d 0x1aca4d3c6bd0d69 0x2e416249a98d7a 0xe8c2b786b89357) (w 0x39c0728976935b 0x26c63f287d2935f 0x1af44d9c6490d65 0x26de35e86b6936b)) (q (w 0x26e61d183a10109 0x6a4ddc47b0d31 0x1afc35949bd8b2e 0x270613d8084937f) (w 0x270e2c1860d0bcd 0x18224e2c63b0c11 0x129c4e049c7844a 0x1ddc3ee876e9383))) (q (q (w 0x272e12e82149393 0xb0c1dc80ff05cd 0x1b5439c875d0e92 0xa443f687f30dba) (w 0x273e28184f8939b 0x2746149836f0581 0x1c64394c7bd0e51 0x102428284fa93a7)) (q (w 0xa94196830093ab 0x26c64d8873a93af 0x13ea4ecc6430ce5 0xff427449db8a02) (w 0x16fa2acc4c30ab2 0x1f5c3f949dd8812 0x276a4f0c79113bf 0x8416249e38812))))) (q (q (q (q (w 0x279e14989e58046 0xd0c3a7c6dd0e9d 0x27ae2b284fe93d3 0x1f444f6c7ef0fd9) (w 0x1cfa4f8c6a313df 0xcc434749a19342 0x27d63f2878693e7 0x27de152832b0601)) (q (w 0x2124fcc9ef0d09 0x1a124fdc56f0c96 0x27fe36989fd8fa6 0x14b23a1c6db0e85) (w 0x27fc39d4a0188ba 0x1a8a501c2c513ff 0x1a12502c6dd0fda 0x152c27c4a078fa2))) (q (q (w 0x282e2a786a49413 0x1a22506c9870e71 0x140c3444a0f8a0a 0x284e196868e9423) (w 0x1ce250ac5030d1d 0x1f943f14a1793da 0x286e32186b49433 0x14b250ec3eb09b5)) (q (w 0x1c8a50fc56308b6 0xcb417f47238dae 0x12ec26b4a21854a 0x2896196868a9447) (w 0x289e01280211445 0x28a636e87ed0d49 0x1a14515c9ef0d49 0x28be5148738945b)))) (q (q (q (w 0x1c52518c5070d1d 0x45c37987158fbe 0xa9c1ac46f380e2 0x28d62b285269467) (w 0x1a8a51bc3610d35 0xec251cc6a50926 0x1f5c3b04a3b82da 0x1f743894a3d8faa)) (q (w 0x1f5636a87d48e27 0x28fe3a287ef0eb9 0x27ca4efc9df0d45 0x1e943874a418a06) (w 0x1ea2522c7d91487 0x1f9439d4a478fca 0x29263ec86848e77 0x15542be848b0d41))) (q (q (w 0x292e39d875e8917 0x212526c3070d15 0x27ec35b4a4f84ee 0x1cec38549fb8d6a) (w 0x7c08482c914a3 0x1e72529c0230042 0x7444fb4a5593da 0x296620485b894af)) (q (w 0x15b452dc6570d65 0x297e2a986a494bb 0x2986156839f06b1 0x20d2531c1d10b75) (w 0x25c439e4a658d82 0x2616312898492e3 0x2992533c32f0d1d 0x18d43504a6986ee)))))) (q (q (q (q (q (w 0x1a84315867294d7 0x29be094835e94db 0x1c24538c1790211 0x152c35287ed0dba) (w 0x364010801f139e 0x14fc5324a739042 0x29ce5398a75903a 0x29ce53986bf1071)) (q (w 0x20d253bc3cf0829 0x14fc53cc3610d36 0x1c3436a87610772 0x8400f81790212) (w 0x29cc3444a7b903a 0x29f42818a7a94fb 0x212539c82114e6 0x13ec27c84a502da))) (q (q (w 0x202451089d7039a 0xc641918811101a 0x29ee3ff87fb0622 0x293453d850314e9) (w 0x29ce41080d914e6 0x284c4068a6914a5 0x2052534c1791022 0x1aec1cf883506d2)) (q (w 0x29d61dc8a5f1072 0xab452983631029 0x29d451082ff101a 0x1d8438486dd0fda) (w 0x84084870d0daa 0x29a43438179003e 0xddc5294a699022 0x28944068a5314f2)))) (q (q (q (w 0x204406c8a6902f2 0x1a3a534ca7301c6 0xc644064a75860e 0x141c2e3881894f3) (w 0x20a4532853f103a 0x275c191880903a2 0xd1240cca7914ea 0x20645264a6586de)) (q (w 0x38c40880d914d2 0x1c3c538481994e6 0x7c34287d90db2 0x206441883270042) (w 0x841488a028db3 0x4a405b470f8046 0x1fbc3c64819819e 0x29a63eb87909407))) (q (q (w 0x297c539c9e109d1 0x297a53ac3f90aa6 0x26fa53cc6dd0fda 0x27b43f04a7b8c7a) (w 0x29fe2c985b894fb 0xb92540c6d91009 0x2a162dd8a838376 0x170a543c6430b75)) (q (w 0xa9c4cb4a8987e6 0x2a3632285b89517 0x1a12547c1c90601 0xc6c3424a918626) (w 0x2a5620385b89527 0x2a5e32484b50ce5 0x171c54cc5c911a1 0x24942ea88d89537))))) (q (q (q (q (w 0x140c49d4a9d9536 0x175440d4a9f928e 0x2a8e2ea888e9543 0x15c04b86290ce9) (w 0x13fc42f4aa580aa 0x215a553c03b007e 0x191c3394aa98b9e 0x16fc32381da9557)) (q (w 0x2ab600c840f0b72 0x16ea546c4111519 0x2ac63238aaf83aa 0x3da559c1d10409) (w 0x18ec4ad4ab58166 0x2ade2c0858312aa 0xe4e1ca805d0725 0xe561e8847907e1))) (q (q (w 0x1efa3bbc7dd0eed 0x1c431c86f90f36 0x2aee21d888e9573 0x2a9255ec0c10585) (w 0xfe42744abf812a 0x1b1636386c49583 0x135c1f983dd0875 0x74444346c789d2)) (q (w 0xc843424ac3840a 0x2b1e3728050958b 0x25c04a86bd13b1 0xa4c1b182c09593) (w 0x227a566c31b1597 0xd8c1dc4acf8b8a 0x2b4e0bc857c95a3 0x21ec511c0c11445)))) (q (q (q (w 0x14144418893112e 0x229c44783310a0e 0x17142e385a5040e 0x2b560cd80950122) (w 0x25f256bc0bf0585 0x11b42254ad98c1a 0x2b52236c5ed0bd2 0xa441734ad58f0e)) (q (w 0x2b76314866e95b7 0x15c02a86431592 0x13b256fc097012a 0x1b9c0384ae187e6) (w 0x2b8e0bc83be8dcf 0x244572c4090875 0x1f7c3644ae7812e 0x18a434b83568d93))) (q (q (w 0x18ac445866f0ce6 0xb94351828f0532 0x1b743a287ed0762 0x15c02a86850fa2) (w 0x25c04a807500e6 0x2b7c4578307110e 0x72c0e88229040e 0x1d402a82010376)) (q (w 0x227c0cd80950122 0x277c3a447df95aa 0x19cc457862b05ca 0x277e04b809515be) (w 0x140c44783e31125 0xa444ef4ae98a0a 0x1a1c19888871106 0x81c0dd81d1060e))))))) (q (q (q (q (q (q (w 0x227c3ef88a70402 0x66c04a809115aa 0x277e147867c8fbf 0x19d256ac2990cf9) (w 0x183434a4aeb8d82 0x222c1c388ab15db 0x2e416f836115aa 0x228c2c184d713be)) (q (w 0x2bc656f889e95df 0x224c44b84bb15dd 0x175444785070a0a 0xb72577c32d110e) (w 0x12ec4ef84d70172 0x1fbc38449df8b06 0x1b043454af38e8a 0x224c2838aa295eb))) (q (q (w 0x2a8a4efc8a313be 0x277c44b8af78a0a 0x1e1c0cd85a515de 0x69c44187e30f8a) (w 0x6a2d2c7df10fe 0x229a3c3c2a90556 0x21fc2d289df8ba6 0x267c44345a58fbe)) (q (w 0x1b123efc28f054a 0xc1c3424aef898a 0x174c43f820715f3 0x1f4c0cd80950122) (w 0x81a57dc5a50da6 0x2bf604a8091065e 0x2bfe04a8091040d 0x21ea580c29905cd)))) (q (q (q (w 0xa441724b0381c6 0x80444381bb160b 0x2440d3887f065e 0x2c1e183819b012a) (w 0x220c1988af710fd 0x1d1c57d88a7160e 0x2a9257bc5a50da6 0x40a552c095070e)) (q (w 0x2a9416f4b0982f2 0x225c0718b090172 0x1c2c0cd82a715ee 0xcb44438687060e) (w 0x1d1c583888310f6 0x2bec45385a50da6 0xa640f282e4954b 0x21fc4438aa51116))) (q (q (w 0x2c1c4418331065a 0x16943698747060e 0x21ea0f2cafb114e 0xb940f183b502f2) (w 0xa941b08887061e 0x66c16e82e1051e 0x10c1918108954b 0x223c43d8af782f2)) (q (w 0x7a41da4b078a0a 0x1a2a0f4c3230212 0xe5c17f83af0d76 0x36407182d9110e) (w 0x14c1918b090fbe 0x66c03a807300aa 0x2a9405c8b07112e 0x69c441887b10fe))))) (q (q (q (q (w 0xed60cd8aff10fe 0xd8443d817903d1 0xa9c16e82d90172 0x21fc0d38883076a) (w 0x2bec45381e515fe 0x1b4c38587470ebe 0x1a820f2c19b0b4a 0x18ac45781e98aa6)) (q (w 0x227c33783b595be 0x1f8436e87ed0b8e 0x224c283888f15da 0x15445586290a7e) (w 0x228c04b809500ae 0x35c16a868a8b4b 0x19ca3efc88f0a0e 0x2542e3889f076a))) (q (q (w 0xb2444143b5812e 0xd8405c830705aa 0x200c1da87de954b 0x2a9434543b580a6) (w 0xed43f686dd0e72 0xd842d286c103ca 0x1696230852a876b 0xee436dc6db0ecd)) (q (w 0x167434047678ff2 0x183457588aa8fbf 0x2a9604b80950c16 0x14ac44d4aeb9146) (w 0x1b5c3c584d7097a 0x118457585a90f5a 0x224c06a8017015a 0xed444b850315d2)))) (q (q (q (w 0x1dc02b80531006 0x2e40f288a30b06 0x174c103887e876b 0xb5c16a80950122) (w 0xc844ff82c895d3 0x2e40f28ae91106 0xed61da88a706c2 0x182c306869d1155)) (q (w 0x1492574c3b51146 0x10ec2bc840308c2 0xf7444f888f15ce 0x15c2d485c50ba2) (w 0x25c048807700e6 0x2ba40f288a30b06 0x2bae193868495cf 0x2b9c3d486d30fa6))) (q (q (w 0x2b9c36088a695cf 0x229c1938a2c95cf 0x2b9c44d854f0d82 0x2b9e1da869b115e) (w 0x25c04885d51575 0x2bee0eb85be9577 0x1a6a57fc1d70b85 0xed657386bd076a)) (q (w 0x2b0a573c5c515e1 0x2540488307062a 0x112c3bb86e49587 0x1454247814100a2) (w 0x2bb41e28469046a 0x270c2f486a10b52 0x1ecc3f687a90fc6 0x1f443e986dd0da6)))))) (q (q (q (q (q (w 0x19bc3158ac30d0a 0x174c2e2887f113e 0x1ffc04b8095010e 0x228c57388af0b06) (w 0x22ac02b80550c52 0x8d60b8857c810f 0x10844498507111d 0x1e9c2be85a90a7e)) (q (w 0x1a843f686dd0f3a 0x228c0f285830aa6 0x140c29f8892891f 0x22bc0bc848e8a2b) (w 0x25433786bf0c56 0x123e28a8897012e 0x19d228ac3310d15 0x18a404388a7091e))) (q (q (w 0x15457483b51156 0x79404b809500ae 0xed61b0869c810f 0x16a2043c08710f5) (w 0x1e2c36b87ad154a 0x160c25d83e309ae 0x1b4e1978300891f 0x1b5e2d483dd09c1)) (q (w 0x297c3f686dd0f4e 0x227c5528adf115e 0x223c24788930b8e 0x21c0f288a30b06) (w 0x1e143c886c6891f 0x1fb43f986dd0daa 0x1b1e25d80970122 0x14fc45586c114d9)))) (q (q (q (w 0x154c3638097012a 0x123c2838893115e 0x2441978ab2891f 0x283417346c7812a) (w 0x220c0718291058a 0x21fc1978331110e 0x1a2c44f83070b92 0x79424786bf15be)) (q (w 0x18ac337448f90f6 0x18f430d86708dab 0x13aa36ec097012a 0x280c3e846e581c6) (w 0x1e46220888e8f17 0x26f23d4c1a70589 0x1ece41f88030b2a 0x123c43d80c11105))) (q (q (w 0x1a2c43f86dd0662 0x10ea36ec6bb0b92 0x15c401841907e2 0x25c0488077107e) (w 0x1e3c3f287c48fdb 0x5400b859c8fff 0x1e4c3d2874a937b 0x29b62c986008e97)) (q (w 0x1fcc3a4c7d70e91 0x2b9e06082c4954b 0x10fa574c5050d1d 0x25c04884090a0a) (w 0x254360867295e3 0x17144534b07812e 0x17ee2fd835e9617 0x2b3a586c9bd0d01))))) (q (q (q (q (w 0x33c16f4ac99592 0x2c4614882c0961f 0x1e42589c1a70581 0x1e4604b80910ba2) (w 0xb0258ac5d310fd 0x3da58bc7eb0e86 0x2c66039883f0156 0x2afa58dca030f39)) (q (w 0x25c04a86730c7a 0x2c0e58182e6963b 0x14b258fc60b0cdd 0x263622e898d06aa) (w 0x1e8a590c409159d 0x2b0c43f47a38f4a 0x171c44f43298652 0x2c8e2ea887e9587))) (q (q (w 0xb9237ac6f500e1 0xb0a4d7c2e7135e 0xb9a592c3630526 0x38c18886e50e96) (w 0x8243a88342964f 0x72c2dd4b298fca 0x19bc31d88a29657 0x25c04a860b0c1a)) (q (w 0x19c430d88a2965b 0x25c04a862b0c5a 0x2cc615b8680965f 0x10fc22083e90831) (w 0x25c048883f00ee 0x2cd656788a69667 0x1af459bc6430d65 0x14c05a812a9673)))) (q (q (q (w 0x17fc1af4b3b80e6 0x2cfe06c84fe967b 0xb9a3a6c7690e99 0x25ea5a0c7e70e92) (w 0x17fc2964b438a02 0x1c363eb870c968b 0x223a5a3c6bb0d11 0x2d2e2828b498b8e)) (q (w 0x1a223d5c7d70f55 0xab43404b4d8d82 0x1e263eb8788969f 0x1e1a5a8c63b0b71) (w 0x19ba3c3c803107e 0xc125a9c6290cb6 0xa4c1604b55873e 0x1bdc3de870696af))) (q (q (w 0x138237bc07101d2 0x25825acc029005a 0x13a25adc6bd0d7e 0x26125aec67d0ffe) (w 0x248a5afc0290296 0x11825b0c94d0a0e 0x171c4a44b6387a2 0x5142958b6116cb)) (q (w 0xb44c28b6309ba 0x2d7c31284c309c2 0x2da61978a9c96cf 0x641e98681056e) (w 0x1a2c28383ef002e 0xb415c89550d12 0x2dae149867c856f 0x2dac48c4b6d921a)))))))) (q (q (q (q (q (q (q (w 0x1f7a5b5cb6d0a0e 0x80419a81c905de 0x10d41f488dd040e 0xcbc5984b6f8a0e) (w 0x1a2c00b801907a6 0x2dbc49483ef153a 0x1eb42d485c90336 0xae45b587c90f82)) (q (w 0x1bc25b5c02d07ba 0x84437346f18fba 0x6a4223844516df 0x1ee42d485e70bd2) (w 0x19f43e487c10f5a 0x24640428293029e 0x21b4418895b129a 0x2dac344886f114a))) (q (q (w 0x4c41c582b70b8e 0x192c1ee802d130a 0x197c312860b16b6 0x18f4324898f16ce) (w 0x2dba15bc62b0c86 0x17a42ac8445041a 0x1f943dc878f0bce 0x19f43e487c50f82)) (q (w 0xe2c48c82930ab3 0x2144c2814f0262 0x21b4418895b129a 0x182c4378833114a) (w 0x153437288fa8f5b 0x171c54e88b9065e 0x1f263e287e50f1e 0x1f263e485c716d9)))) (q (q (q (w 0xe2c3e485c716c1 0x206a3e4c507130a 0x1a2c28387c90b8e 0x1ffc37247ad8f5a) (w 0x2da448147c995aa 0xe2c2a689150f92 0x1a2c28389851182 0x1eb44aa882b1292)) (q (w 0x2d6c32582b709c6 0x19244c78b6716be 0xade31586430c7a 0x2614271c1450a55) (w 0x1894270802d16c6 0x160c4a947ad96be 0x1eb44c747ff8b02 0x18f43ff8649056e))) (q (q (w 0x266c29342b78c86 0x24c426185588f5b 0x51448782930f5a 0x182c4c281310716) (w 0x24cc042898f029e 0x207c4488859103a 0x18ac15b893510b6 0x18f43ff864b0c92)) (q (w 0x6459842b78c86 0x171c48f4559802e 0x24cc34485051337 0x2b56321892f126e) (w 0x1adc5b3c16909fd 0x1e4280856f14ee 0x141c2e3892096d3 0x2db6437808496d7))))) (q (q (q (q (w 0x21426e8b6909c1 0x2daa5b4c86f1286 0x2d7c5b486890a06 0x2d6c15b8ad5131e) (w 0x24fc32186490c96 0x2d7c5b486890a06 0x190c15b8ad5131e 0xade5ad864b0c92)) (q (w 0x5143d6852f1245 0x192c40d8857130a 0x1ada3d6c5c7131e 0x2141d38ad58ade) (w 0x2b525adc85311f2 0x1a224dcc0851372 0x1afc321889f1696 0x1afc04a80970ce6))) (q (q (w 0x2d2e28184dc95ab 0x2da6149829111f1 0x424528ca510585 0x210c02181790182) (w 0xa4c42b884710b6 0xb8c1d28b5b010a 0x2d6e18382b90666 0x19b433986250971)) (q (w 0xcbc1d48b6b84da 0x1a24281850516b6 0x1ad42b6856f0d16 0xd8456a86bf0d66) (w 0x2dbe127839096b7 0x190c3d6852f1291 0x28d43418691056e 0x1a6412b8391028a)))) (q (q (q (w 0x2d6c15c86890a0a 0x137a15bc6bf15aa 0x1a223d6c029005a 0xbc40ed4a358d7e) (w 0x17042cb803d04ee 0x1ad4278868b0b72 0x283c54e86431672 0x19ca5a3cb470d7e)) (q (w 0x215a5adc2890c96 0x26d25b8c8670b8e 0xadc34d4b738ada 0x2dc44dc42b78d7e) (w 0x192c1d086b49373 0x2b5415b89b916e3 0xade5b986bf141e 0x17044dcc03d149d))) (q (q (w 0x1a2435a856f09e2 0x2b5435f86431672 0xade15b8a4f96e6 0x2145bac1650a4d) (w 0x1adc3598aa70c96 0x2b5435f84e50aca 0xcc454e4aa796e6 0x2de65078a9c96ef)) (q (w 0x2dee476852f11d1 0xadc5a3868b0662 0x15bc35f89cf154e 0x2dcc56a808502d2) (w 0x1f163e2867c954f 0x2b54553864b16d5 0x27ec5b986bf141e 0x27ee5b98ad50d7e)))))) (q (q (q (q (q (w 0xc3c553c29905c9 0x211c5078aa895ab 0xadc42586bf0a2a 0xade52789fb10ce) (w 0x35223fc47f0971 0x27ee16e82d90296 0xe42527c16d075d 0x13a2554c05f00c2)) (q (w 0x12262a8857d0912 0x19ba5a3c39d1381 0x2dae2098499094e 0x1a9257dc59715f5) (w 0x1fc1d54b738ac2 0x5b44e743ab875a 0x26ec03143ad82d2 0x149c2928257028a))) (q (q (w 0xc125bfc69b16fb 0xa641a24b8183ae 0x2e160e882fc9707 0x26423b9c7dd0ee5) (w 0x26461af8357028a 0x10ea5c3c5c51265 0x130c4984b89896a 0x2e361b086949717)) (q (w 0x41a5c7ca45020d 0x159435c4b918e12 0x2e5620084f69727 0x2e5e13f81bb0409) (w 0xd5a5ccc40109f5 0x18b43504b9b844a 0x1f943f18694973b 0x2e7e20185b88fc7)))) (q (q (q (w 0x6e25d0c0e31175 0x19ec3724ba38316 0x2e9e05c82c2974b 0x1dc25d4c25f05c9) (w 0x1b2400347718f9e 0xba43a584ee8d93 0x2eae14880e30616 0x13a25d6c5331261)) (q (w 0x2ec62ad8baf8986 0x1bb6028879b0dd9 0x2fe05f837f0585 0xb921bfc5570d49) (w 0x92c1144bb384ce 0x1bc63788070976b 0x2ede30e861f00c5 0x1f4a5dcc16706b1))) (q (q (w 0x174448f47e38fc6 0x1ed63f287b49777 0xb0439ec7d70e79 0x2efe4fc81e8977b) (w 0x1a125e0c7d50d09 0x1f043dc47e38fc6 0x2f0e52a857c8f73 0x170a5e2c30b133d)) (q (w 0x127433a4bc78b26 0x126c339449d8cda 0x10442e14bc98952 0x2f3603083989797) (w 0x2f3e0bc83190771 0x6ec33d8ae10b81 0x1d143c682eb05ce 0x38c34287d10fde))))) (q (q (q (q (w 0xe5601683948e8b 0x6da3c6c47916c5 0xac0da41b78056 0x6e601581b8836b) (w 0xfc21f7c02d07dd 0xf40ee43f1805a 0x77e01e81de83bb 0x76a06bc02901ad)) (q (w 0xec07d41db807a 0x3f601d80fc81f7 0x3da07cc03b01f1 0xfc4e040f78076) (w 0x272e11889ca9383 0x5f2024c0390091 0xe4023417d8126 0x24e049817a808f))) (q (q (w 0x3520bdc0950519 0xa406940d58052 0xa3604b84b881a7 0x105a20ac03f0829) (w 0xfc2094417807e 0x106601f84188827 0x29da25cc03b1569 0x25c23f4a77807e)) (q (w 0x2ad61238ba288ff 0x12c2022c01f0089 0x8406444b1811e 0xf9e01283e68193) (w 0x7121ffc03707fd 0xcc07441c5806a 0x3b601980ec81d3 0x31a0d5c0230355)))) (q (q (q (w 0x8406240c78042 0xa160468284818b 0x3aa4e2c5931389 0xc3438740eb8066) (w 0x2ac62cb8ab08e1f 0x2d1a570c2af1701 0x141c5994b47807e 0x2c3605a8b0c9667)) (q (w 0x25da5b1c03f16d5 0x4c5564035806a 0x273618589cc92ef 0x271a3a2c3150e89) (w 0x1b3400349c78b36 0x1b3e36780068d9b 0x142003c6d1000d 0x1ba402846d18dd6))) (q (q (w 0x14637780508dd3 0x2a2038c6f900e1 0x1c6c0ae40a98df6 0x90e396824282bb) (w 0xa8a375c7350545 0x1db41e642a38e6e 0xf363b583cc8ddf 0x133224ac77d0929)) (q (w 0x1f0c33e44cd8f06 0x1bee3e3867c8df3 0x19f238dc7cb0cf9 0x1f04121467d8f9a) (w 0x1cb63d287928487 0x1c420aec7a502b9 0x1da43ab47118ed2 0x1be63f786f88e6b))))))) (q (q (q (q (q (q (w 0x1e5a39bc7e50ea1 0x1f941e647518fca 0x1d5e3f287c4879b 0x1bba054c7d70151) (w 0x1f5c37d46ef8fae 0x1c963ee87248df7 0x1bfa371c7cf0dc5 0x1f3c38246ff8f9e)) (q (w 0x1c7e3e7871e8e0b 0x1baa366c7cf0d99 0x1f3c26646eb8f9e 0x1cc63de8730899b) (w 0x1b42367c7bd0d9d 0x1e6c38146d18f7a 0x1c63cd80708e07 0x142003c75b000d))) (q (q (w 0xec00d40518eb6 0x1f603e801a8077 0x6a3adc7fb0035 0xe400d402f805e) (w 0xf601e801a8073 0x6a01fc03f0035 0x1ec00d407980f2 0x1da641e801a80f7)) (q (w 0x6a3b5c83f0035 0x214c00d476d90c6 0x1e0e423801a8efb 0x6a3c9c8670035) (w 0x212c00d47979086 0x1e9642b801a8f37 0x6a3dec86b0035 0x21bc00d47c190ee)))) (q (q (q (w 0x1f16439801a8f87 0x6a3e3c84f0035 0x217c00d47cb90b6 0x3e00780848037) (w 0x212008c0110109 0xc402240138026 0x9c02440458112 0x11e01380468093)) (q (w 0x1d6a042c02b1569 0x1ff4017475b803a 0xe60138038805f 0x1daa3b4c8010ed1) (w 0x209c3b6476b9006 0x1df640b877c8edb 0x1e4a3c1c80b0f05 0x201c3cb47939056))) (q (q (w 0x1e6e407879a8f2f 0x1ef23d2c81b0f49 0x20ec3e047bd905e 0x1f0e41987c28f83) (w 0x1f1a3e2c8370f89 0x207c3e547c79026 0x6e411801a8f97 0xeda3e6c59512ed)) (q (w 0xc3c0df82e5147e 0xc8c1df47cf8532 0x92c30447d782f2 0x11741ed47dd8c02) (w 0xa4c18b8b128fcb 0xb6c12981b48fdf 0x200e06787fb85ba 0xba240dc1a713a1))))) (q (q (q (q (w 0xf42e144e789ce 0xa41704827807e 0xaac401482f8056 0x14cc3b64803802a) (w 0x20de12286029067 0x1a0241ec0f305fd 0x38c480483f8556 0xc3c45a4843917e)) (q (w 0xc4445848478646 0xb62425c847119a 0x213e1548681031e 0x3e2429c5950b71) (w 0x1664340485782d6 0x1f403c857890b7 0x15d4040857090bf 0x166c15486808ae3))) (q (q (w 0xac01482dc8aeb 0x219e03f857890c7 0x4aa435c36915d9 0x18344af486f82ce) (w 0x21de299894a90e7 0x3f220cc4a50831 0xec27d40fd82d6 0x12841ed4977807e)) (q (w 0x1f7411349d1894a 0x2edc3004aad8c12 0x8945db8602956b 0x2dae0ea85c29627) (w 0x25425c0c5d311c1 0x18344824ba38a66 0x2f4e07184ee97a3 0x24fa5eac4310cdd)))) (q (q (q (w 0x8944c84bd78b8a 0x2f661b483b69323 0x2f6e4bb83d709f5 0x2f7624d84a5087d) (w 0x2f7e2b6856f0025 0x18125f0c5331299 0x15344a84be38432 0x154c49e4be5928e)) (q (w 0x1fba5f2cbe50a9e 0xc6c46547ef86c6 0x1c544b94be7864a 0x2fae2e988ce97d3) (w 0x262a5f6ca2f0fdd 0x2e044b14bef86d6 0x1ea606087a897e3 0x2fce476854d11d5))) (q (q (w 0x23525fac5d311ad 0x174c4654bf78ba6 0x2fee2e4895497f3 0xdac362853d158d) (w 0x16142c380c3017a 0x1cec3ab82c516ae 0x20845268bfd8526 0x1dd25ffc85d112a)) (q (w 0xdc24683ff000e 0x19f43a187ee891b 0x30063ab87f08eeb 0x1fc43524c038d4a) (w 0x301e38286f4980b 0x1c5a121c6110485 0x14bc4894c098d9a 0xc7445f4c0b921e)))))) (q (q (q (q (q (w 0x1a940d387f117fa 0x218444c88d711da 0x12ec2978951104a 0x12f45ff87f0981b) (w 0x24f447586a5034e 0x2f94606894711aa 0x234c5f688e897ff 0x2ffe5f28bff1276)) (q (w 0x235c606c5d31299 0x30461498756981f 0x24da609cbf71285 0x14bc60ac8d30ba6) (w 0x2ffe6058bff181e 0x160c4a4864d1295 0xa4c4c187750b02 0x14bc46b88ed129e))) (q (q (w 0x14bc49e4c0f8976 0x193449a4c0f981e 0x305e2c085831266 0x130c14989830eea) (w 0x24c449788e91272 0x23623bacc0f11a6 0x2ff43e94c0f8ba6 0x69c18f8bfd8d0a)) (q (w 0x218444c88d7129a 0x306625d852f104a 0x232c60dc5d311e5 0x2ff260ccc19183b) (w 0x23ac18f81a7097a 0x208444a885d127a 0x2ff660c894311aa 0x1f4c3ab8c170d65)))) (q (q (q (w 0x130c149831f0d0a 0x24c449788e9126e 0x1dd63ba8bfd11a6 0x4c00780110ed9) (w 0x1dd4605489b9136 0x22c2be477597fe 0x141c3444bfd811e 0x302e37f86e897ff)) (q (w 0x2d5a60bc61b0d31 0x37618e80dd17de 0x1fe436d8bcf1161 0x23841b18a5f17df) (w 0x307e089898a9833 0x160c610cc1711e1 0x1b3439382169847 0xedc08982810506))) (q (q (w 0x1d3c3af83450686 0xc5c1b187390e76 0x2fb441c88750fde 0x160c2c385850526) (w 0x17244ac4c199832 0x1a943f788e0984b 0x1be43ab87390fe2 0x306626182931832)) (q (w 0xd94141820d0485 0x2ffc47341a5834a 0x694610424387ee 0x220429a85310dd2) (w 0x203442482430d9a 0x1bec274829f0542 0x308c3f987f514d2 0x306447b88cb14be))))) (q (q (q (q (w 0x37446342438986 0x16142c385350a62 0x1cf453486fb09d6 0xa4c0d38a5f0fe6) (w 0x22a441a88df12ca 0x130c12188f510e2 0x314367870081bb 0x235c5f688ec8487)) (q (w 0x23aa06ec0dd12a2 0x3744a388d517da 0x29e43e840dd97ca 0x2fb446e8be70d0a) (w 0x1fbc4d88a9294f3 0x2f9453c896311c2 0x306633f82fe94f3 0x3746098a791839))) (q (q (w 0x3762b8833b0eea 0x90a3bac4a70825 0x1fc43504a79821e 0x16243168c218eae) (w 0x31437f87169847 0x26c0a88c27822e 0xd145e783b90266 0x1b6c3fc41338586)) (q (w 0x30ae52f8bcf1853 0x132c264811112e9 0xdac0d182c0985b 0x30be1b182c286d7) (w 0x163c618c4c90ead 0x2e0450889629867 0x11c5ee4c3581ba 0x227443286e697bb)))) (q (q (q (w 0x153c508894c986f 0x30d406e85d317da 0x5ac5ee8576986b 0x23642808b4313c6) (w 0x23742e885c511a2 0x37461a887f1422 0x30d626586cc97bb 0x2f744658a111835)) (q (w 0x3644e74bdd81ba 0x1a9261cc54b1837 0x234a5f7c36317de 0x248a61dc8d70a5e) (w 0x30f634485050baa 0x30fe25f84c10d89 0x30f65f6854f1879 0x30f44a6854f17d9))) (q (q (w 0x310650687ee987b 0xdaa621c5d31875 0x14f4365436b8526 0x310c61e4c458a82) (w 0x3765ee80dd1876 0x3744a8852f1275 0x1cd43fc40dd97ba 0x2f7406e8b7a987b)) (q (w 0x18c1e884e281bb 0x1384283848107de 0x138e12b8b5909ba 0x26ec29580ad10dd) (w 0x2dfc271814b00c6 0x1a6c34c825716b2 0xcec029839089c7 0x26ee34d869904ae))))))))) (q (q (q (q (q (q (q (q (w 0x138a5bdc4a10f19 0x309a4ddc33b1376 0x2df434c4bdd8136 0x309e2a58b7d8d36) (w 0x310e449881f17da 0x1bca623c31d1175 0x310c46946f384ca 0x138c49d49bb9376)) (q (w 0x138e19d89bb115e 0x4ca4ddcbed11bd 0x1fcc39e829306c6 0x1fe436d87f10e6e) (w 0x154c50889448267 0x138c49c89651376 0x152c35244e381ba 0x2d6443f8b7d1377))) (q (q (w 0x1fcc5f38bc09887 0x310e46e8c431783 0x1fcc39e81a716ad 0x2dfa624c69b06c2) (w 0x3124352854b13be 0xc5c621869916b2 0x174c4694b7f9886 0x2fc45bf8c149887)) (q (w 0x31262e9896096ff 0x237a625c09b022d 0x1efc31c4c499892 0x4c007803c8c73) (w 0x138c5bf8c488f7f 0x9745f444e381ba 0xb0c1db809b022e 0xa4c1b183450686)))) (q (q (q (w 0x1fc439b87f30e7a 0xb0a5bfc7f90db6 0xa4c1b68be98186 0x313e25d86fa989b) (w 0x45c38c87310509 0xb0c0378c518136 0xd8c5bf83b7068a 0x1b6c3f887370526)) (q (w 0x1fcc39e8c4d0ff2 0x314e07188b096ff 0xd8c62ac1730771 0x316625d84ea98af) (w 0x2d5c62b81a916fd 0xd8c422887d0a22 0x1fe436d87f30e7a 0x202c6138bee96ff))) (q (q (w 0x86c3014c2790fe 0x292c1614c5b8b36 0x31760608bcf1497 0x163e25f858f0df5) (w 0x2b2a62fc5050881 0x274c10b4acb8e7a 0x1fcc35249d3822e 0x309c0d38acb18c3)) (q (w 0xd842bd83b898c7 0x318c56587610d36 0x2b2e5268c27034e 0xd141a180bd0de5) (w 0x1cec39b8c4d0586 0x1a943e985570aaa 0xd8c5bf86850d46 0x144443e884511ba))))) (q (q (q (q (w 0x301c0754b7f8526 0x2dfa603c2e71766 0x23125bfcacb034e 0x2d5c3a187db0d0a) (w 0xd8c62e8acb16fe 0x1f543a94b7f8526 0x318e6228972984f 0x149a632c2650dcd)) (q (w 0x256a633c3450216 0x10443df4c698b06 0x158c3df4c6b83ae 0x31b663581d709fe) (w 0xc7c637c31d1189 0x2342638cb7f1596 0xc8445848d18ba2 0x2b2c5bf8c7111ba))) (q (q (w 0xabc15887c09597 0x31c625d894696ff 0x2324639c36318b9 0x2b2c47083170526) (w 0x282206ec4e301ba 0x1fc417386a501b2 0x6441134a098e8e 0x231c18e8c729597)) (q (w 0xa4c27180dd11be 0x138e2a98c5881bb 0x31d61dc81791165 0x297c3fc86db146e) (w 0x17544738a0f11d6 0x31e62c188f098ef 0x2fe44798a4d18ed 0x37447b88f51196)))) (q (q (q (w 0x293639e881a81bb 0x29cc5354bf98fce 0x30c1634a6b8abe 0x8dc4f4873898ef) (w 0x29343a949e986d6 0xa4c1b782650686 0x293652687f298f7 0x14fc06e4c7d8d4a)) (q (w 0x320618e88c898ff 0x26c641c719022d 0xa4c1b582c30da2 0x131c05084ea990b) (w 0x32260ce898a990f 0x2292645cb5706d6 0x1b640824c8d8ba6 0x85a36cc021003e))) (q (q (w 0x140c45e45e18bc2 0x12be257857c991f 0x3212648c62d12a9 0xd1435285430aae) (w 0x1cec39b89ed0a8a 0xa4c1b787d30fa2 0x302e60580c49927 0xd124f4c29313d1)) (q (w 0x1fc439e8737190a 0x25cc63d86a30fe6 0x1a542a189e90d96 0x15542ab829306de) (w 0x325605d86f298f7 0xb0c1a283430d46 0x1f8439e874f13da 0xa4c1b78c7b0fce)))))) (q (q (q (q (q (w 0x151464bc5550aae 0x144452686a51176 0x293642c8891103a 0x13bc27583c90d99) (w 0x45c1638157033a 0x29321e4cc87018a 0x1a144364a4d988e 0x2012623cc9318f6)) (q (w 0x15ec6238a5394a6 0x10c2584c9386de 0x31f264cc57d020e 0x31f62888c8d1926) (w 0x325c0458089020d 0x179437d84cd0006 0x1ca406280ed042e 0x1c5c38c86ff0e0a))) (q (q (w 0x26c1328557022e 0x297c35186a5033a 0xdac16183450686 0x1d3c4f689e516ae) (w 0x1f9c3f0870d0e7a 0xa4c1b782e318fa 0x1c3c40840ed8a22 0x204662388310e1f)) (q (w 0x55c0a88c990189 0x32143bf86ff00da 0x1b2c374809b00db 0x1e8c4f282c3068a) (w 0x1fdc386873d0e6e 0x204435287f30fe2 0x1a542a189e9191a 0x2046288829306de)))) (q (q (q (w 0xc64b8ac51149 0x85c2f286fb099a 0x1c6437f8729018a 0x9942ab81170e2e) (w 0x1a8c352819d0136 0xb0c1a2834314be 0x27b44f28b5706d6 0x1f8439e87d50e9e)) (q (w 0xdbc07688110fce 0x1d4a001c5110526 0x21041a281070e1a 0xcc0188719022e) (w 0xa4c63d86d10002 0x1a544f485430a8a 0x62bd855706de 0x2e406c8a51020d))) (q (q (w 0x22545a589cf10f2 0xdbc52980010112 0x15ec2a9854b0526 0x3b639b83448003) (w 0x2ff4365806d0dd1 0x279416183450136 0x1c3439e87370f46 0x1a943f987f10fee)) (q (w 0x1a542a189e90002 0x62a2829306de 0x14442a2800317f2 0x323c3464003949a) (w 0x1f0a036c553118a 0x26c06244cd8022 0x1bfc0d382c70bcb 0x1ca641888a50dd2))))) (q (q (q (q (w 0x1b4437f87190791 0x323c5fe88050dd2 0x8dc39488410d1a 0xdbc2a286950a86) (w 0xd0c50c85110526 0x29a439b87a3068a 0x1fcc3f887f70e7a 0xc7c18e806d0d4a)) (q (w 0xdbc5268003060e 0x8fc63240038526 0x27b45ab83430d46 0x1f4c3e8873b0e6e) (w 0x284446e406d8526 0x1a542a1806d0d0a 0x2114404887d06de 0x23542aa85570a8a))) (q (q (w 0x26c379406d8aa6 0xb0c1a283430d46 0x1f8439e874f13da 0x155c2aa806d0fce) (w 0x211443e829306de 0x1ac10b406d8a8a 0x1cac38c811715da 0x26c2a186ed0da2)) (q (w 0xd141a182330302 0x286439b8b570586 0x1a943f987f10e7a 0xa4c1b7854500da) (w 0x1e0a036c80910fa 0xc64458431f8022 0xc469806d0793 0xe63f851101ba)))) (q (q (q (w 0x45a036c715022d 0x312a050c1570142 0x10c083810502e2 0x23243448507125a) (w 0x150c36887190142 0xd141a18695046e 0x1d0c3a78a430fd6 0x258c40d87390e82)) (q (w 0x3741b785450ba6 0x22b441c85110526 0x31fc001893b11c2 0xe00188e11902) (w 0x1a92082ca7d0d49 0x1d0c4f687eb18f6 0x218444c881b0e72 0x3742a28533104a))) (q (q (w 0x14cc46b41718006 0xc06e81710d1b 0x1ca629f8bac82e3 0x374346831702e1) (w 0x3740018ba30006 0x5c655388e28007 0x3c00980110f35 0x5e41dc468d9106)) (q (w 0xa324f2c3691023 0x186434a49e988ee 0xd1c1508116949b 0x3340a64a518686) (w 0x2eb60018c1c94a7 0x1a942a98a1111d5 0x23dc29f88e9175a 0x27925fcc00301ba))))))) (q (q (q (q (q (q (w 0x1b6c459868b060e 0x1a5411b8342988f 0x311c3fc4c4b86e2 0xc06e8bad17f2) (w 0x37610486028007 0x2b5a5d6c29318e5 0x1b2a56bc29306da 0x1e8c5fe4bf988ea)) (q (w 0x5643794c478fb2 0xb0c1a28343017a 0x174c45846f38526 0x31ee2e6895698cb) (w 0x42c63ec3630689 0xa4c2e988d70a4e 0x1f4c39b854f0a96 0x31fe63283210d0a))) (q (q (w 0xd14640c7370ebd 0x32161498363179e 0x2312647c14309c1 0x2534293810b190a) (w 0x31fe2a5854f18fe 0x34a623cc470d09 0x170a649c143015a 0x11bc2be4c9983b2)) (q (w 0x326e0ec85ba88df 0x1a9264ec1670a55 0x59c05b4c7f98fe 0x32862e988de993f) (w 0x1a02651c40f10a5 0x329e1578ca58b36 0x1fcc3ea8ac518c9 0x32a618b813298cb)))) (q (q (q (w 0x133c2888cab91ba 0x1cca632cc7f18ca 0x97414280c50e06 0xb0c11c810f0226) (w 0x2b341a28343076e 0x1cf41498be706c6 0x1b6c3f887370fe6 0x133c2e988d70ff2)) (q (w 0x1fcc3ea8c65158a 0xd8c5e7470398fe 0x1c0c5f688dc98cb 0x153c3818caa97db) (w 0x1c0e63f84cf17da 0x1a125f6c2b10d01 0x1cf43d44cab97ce 0x24dc14988c50fe6))) (q (q (w 0x2841a247a991ba 0x1c0c5e087a8995b 0x2f0446e8c6f18fe 0x14fc49b470398fe) (w 0x2f0637f80c48f53 0x149a637cc9d0a49 0x2d2a63fcb4b1926 0x1b043814c9d9926)) (q (w 0x324c26e4caf8006 0xb0c64a83429963 0x1d7c39e873715ae 0xd8c6328c850ec2) (w 0x21c42888293063a 0x155c51c86a31152 0x32bc65488c70d4a 0x1a02642c4cf0a22))))) (q (q (q (q (w 0xbbe2c985bb05de 0x1c943628c33042d 0x44c14080c50dfa 0x31941db819d021e) (w 0xb0c1b58343068a 0x1cf439b86db16ae 0x1a943f987f10ff2 0x253c2a78363062e)) (q (w 0x32146578871106a 0x25ea0cec293099e 0x12ec274436b8a0a 0xc5c5d688c692f7) (w 0xc0ce86c11272 0x2fbe5f7819d8e06 0x235c642cc7f11a9 0x2fbc2a5854f0aa6))) (q (q (w 0x2eb25f7c703033a 0x234c4588bad8632 0x6760ce8bef192b 0x13a25f7ca191411) (w 0x32a43524caf898a 0x2792654c4cf0a66 0x418e87eb0db6 0x32ce2a784cf063a)) (q (w 0x1d3c1618bdd0689 0x43f387e10e7a 0x155c65983170a8a 0xa4c2678ca90a9e) (w 0x60ce836f0e06 0xb0a5eec53f1121 0x216464b497192e2 0x2f742a28533103a)))) (q (q (q (w 0x4cc3524c97863a 0x14fc18e8533192e 0x674000853f1176 0x325e50c87468003) (w 0x4ce26783c90265 0x1a9452f854b1909 0x1c0c29988d70266 0x464a8001033a)) (q (w 0x4ce39e82c28003 0x26aa0cec1870bc1 0x26407543c98336 0x1c0e28084da8bc3) (w 0x2fc21fbc3f7195d 0x5e406249ab8002 0x1b8e37186e8990b 0xc4b286c11355))) (q (q (w 0x279446449ab8002 0x238440d873b0ebe 0x447089ab062e 0x26ae64984e09037) (w 0xfba654c81b1839 0x136c659c3d108f2 0x32de0df8aa6996b 0x32e619181790779)) (q (w 0xc47a86c11951 0x6ec0b840039036 0x164c2dd830705de 0x172447741719462) (w 0xbbc31d817085df 0x1fcc3a48aed11e2 0x286429f88e906d2 0xc8c4f241718fe2)))))) (q (q (q (q (q (w 0x32ee2ea88e685df 0x5c646586a502e2 0x23ac29f8c7f11d1 0x152c2a7855311da) (w 0x23dc0018ca902e2 0x30426b40039036 0xa4c1b68c7682e3 0xf5424f84129037)) (q (w 0x32a625d88d298ef 0x31255ec3191579 0x1faa65ec113021e 0x1c443ca4cbf8e6a) (w 0x1f82661c1071983 0x8cc10b4a05940a 0x26c416142178302 0x29da4d8c0c1158a))) (q (q (w 0x16ea662c4fb094a 0x4c01d4cc78c76 0xfb43814cc98022 0x2ab633f8aac9997) (w 0x333605d82970585 0x333e0e8832f0405 0x33462ca85970f79 0xbf2669c16301ed)) (q (w 0xa543ab4cd5865a 0xdf45264cd78b0e 0x29362c98b5086fb 0x1bea4c4c1a11311) (w 0xf9a5a8c587052a 0xe7c1ab4cd988d2 0xa445a0897c99b7 0xd741398bb49683)))) (q (q (q (w 0x9241af4cdd9466 0x26643a34cdf86b2 0x1724470499985ce 0x38c4644ce192b2) (w 0x33963ab874699c7 0xb9a673c1210a55 0xe3c0314ce999ca 0xff44ba4ceb871a)) (q (w 0x1743144ced87f6 0x140c3d64cef80be 0xa3c3a682e699e3 0x5941d44cf38622) (w 0x1db41a5827b0a4e 0x152c2a689830d6e 0x1a6c006800b0012 0x33cc3ca434b8d76))) (q (q (w 0xd2c3cb80e30dca 0x3400580091026 0x208c5ac881f0976 0xa9415683908697) (w 0x16435d869b0696 0x1284295434b80b6 0x205c5d688068edb 0x2415282ad0f36)) (q (w 0x2d6440f800d0016 0xa3c5938806902f 0x205c40984bb0aa6 0x20ec4118b59103e) (w 0xf844c5434b8696 0x14fc3e2482387ca 0x2c006834b1317 0xd2e5ac881f0012))))) (q (q (q (q (w 0x170a679c53f103d 0xa9440742f785ee 0x156c3524cf58f8e 0x33e61bb82c299ef) (w 0x33ce1a58cf119e5 0x1e5a67dc5c90f05 0x28dc62e4cfd8632 0xa3c34583070f2e)) (q (w 0x1f141a58cf1103e 0x24005800d19e6 0x2467987c50d82 0x1b1251bc00d0016) (w 0x262a2c3c5850b0e 0x3400580090d82 0x33c440f8cf38d12 0x191c0ed4cff8696))) (q (q (w 0x2a82680c5b90b7e 0xcc43c18cff0a0a 0xd2c006800b0012 0x2a821a5ca37101e) (w 0x1c740d54cff93aa 0xd2c345471d987e 0x16436083969a07 0xd2c4178d0300b6)) (q (w 0x16651b880f054e 0xd2e32185c50f25 0xee43b087d515d5 0x1643e18a3782f2) (w 0x201c006800b0012 0x204c41783610626 0x2402c87c3054a 0x1e5a417c00d0016)))) (q (q (q (w 0x1f0c18d828f1362 0x34417879b00b2 0xd6a681c00b0012 0x1f12682c16d02ce) (w 0x340c1b083770d36 0x2c004882f0f36 0x13843e5482f801a 0x34005882f1a07)) (q (w 0x20be01680290012 0x164683c6850f85 0x3426006800b0012 0x1e0a685c63b14b1) (w 0xd2c3e14d0d8ba6 0x34005800900b2 0x20ec31589f08697 0x20bc1838d090696))) (q (q (w 0x20bc1838d088697 0x6ec172881293e3 0x20ac40585bb14c6 0xa3c33f85c50ba6) (w 0x2c00480590f86 0x27c43e88987001a 0xd2e41783070696 0xb4014853f1a05)) (q (w 0x1af44f8c7c5105f 0xd2c004800b001a 0x2c004882e9a07 0x88c301482f801a) (w 0x343e5d986a29a13 0x1f0c18d831319e9 0x34005800900b2 0x28e45d9897299eb)))))))) (q (q (q (q (q (q (q (w 0x74364837f0d46 0x27b414788010ffa 0x33d434287d1130e 0x205c40980590f86) (w 0x20ec004800b001a 0x161437c46c99a06 0x1a143e8828f097e 0x2402c87c319ea)) (q (w 0x2d6440f800d0016 0x80433185ba9077 0x6f40e0880b1056 0x6ec33f80270056) (w 0x1f444c3828f05ca 0x33d402c87c30d0a 0x2c00688171026 0x201a1a5c34b0012))) (q (q (w 0x20ec1a586c901b6 0x261c40b881305ce 0xa3c67a86850fa2 0x2c00480590f86) (w 0x4ec1dc4059801a 0x26c21a5c14101b7 0x149441946c98642 0x20ce37c87d0902f)) (q (w 0x112a41dc98705d1 0x18343f149b1878a 0x340e2c08b5c99eb 0x1e2e342878b09d9) (w 0x56e173815b0d49 0x1a52688c6310de1 0x261c173497192e2 0xc2406081030e12)))) (q (q (q (w 0x344e07181790522 0x2d643e54d159026 0x2c0048d1516b3 0x1b0434d4d15801a) (w 0xa441848c5d06c2 0x6c678881f1026 0x24006800b1a2a 0x24005800d13e2)) (q (w 0x4240608b58903f 0x9fc0fe878303ce 0x1b6c17283bd0376 0x1f643ed89871486) (w 0xac0bc8ac50fa2 0xcd41488309004e 0x207c3e188130572 0x207e006800b0012))) (q (q (w 0xee2568c30915a1 0x2d663428a3d947a 0xb025f4c37517d1 0x32220cfc373033e) (w 0x207c40341a38346 0x32261bb83b6903f 0x345611183a106bd 0x1f0a68bc27b0761)) (q (w 0x88c1af4d198b8a 0xdd40bb8b589a37 0x347e0e785c09a3b 0xdcc1608239076d) (w 0xd8440887968473 0x240158d2185be 0x164014800d0016 0x6a691c81f101e))))) (q (q (q (q (w 0x6fc071882b19fe 0xb7419887830f2e 0x3400580090056 0x207c40780590052) (w 0x204c17282e701b2 0x1f0c575880699ff 0x1d843ea8cff1a4b 0x3400580091a46)) (q (w 0x1d243b08d2099ff 0x2c004802b19fe 0x203c02c8029001a 0xc1c4314cff903e) (w 0x33fc40f880f00b2 0x34861c382de99ff 0x27c402c80290056 0x204c67f82990efa))) (q (q (w 0x2c006881f101e 0x13043ab40298012 0x34343e14813853a 0x97e12f83b6903f) (w 0x1a5467fca190ebd 0x348e13b81dc9a1b 0x80a0aac1550d49 0x20ac2e9880b03a2)) (q (w 0xa4013802b0b8a 0x9c0158cce9a4f 0x1644314d298052 0x116c31f860080b3) (w 0x16467e879a90c7 0xc1c006800b0012 0x130c2a684ea80b3 0x2c69387c28f37)))) (q (q (q (w 0x1ad267ec00d0012 0x1b044f84d27873e 0x2c0048cfd0d16 0x156c27549f1801a) (w 0x34ae13f83b699fb 0x7414b82950d89 0x9fc33747fd8ffa 0x18b43514d2d895a)) (q (w 0x33f62618cfc9a5f 0x2b1a698c0f50609 0x33ea699c3e10ffa 0x33ee006800b0012) (w 0x27c467d832f1a31 0x3400580090052 0x34d620a84fe99f7 0x34de261854d09d1))) (q (q (w 0x6a41644d3987f2 0x5d40844d3b86e6 0x1ff436f8ac7008a 0x135c1f283e307c2) (w 0x304400801d0cf6 0x10ec33285c082eb 0x6c3d284090402 0xac26b84bb0ba2)) (q (w 0x9c006800b0012 0x27d401481d1005a 0x1b840228a70805b 0xb41f283e30d96) (w 0x27d439d817517d2 0x202c0608801003a 0x27c41978d24805b 0x3400580090052)))))) (q (q (q (q (q (w 0x1f64521802c82eb 0xcbc3e181750fa6 0x3400580091016 0x20ac4f880590052) (w 0xf94699402d99f6 0xb2433d837509ae 0x744fa873b058a 0x33cc19c401d9002)) (q (w 0xb44f882b903c2 0xd840f683be8ffb 0x5e43e281090d36 0x243fe8687105e) (w 0x78419c800d0016 0x1d7c38589f10572 0x30401681a7003a 0xa0c3eb401d80b2))) (q (q (w 0x1d7c3e981750f06 0x741b98d3b0e76 0x164006800b0012 0x10ac3d6401d8182) (w 0x7640bd866f16c6 0xce46788a4d0b76 0x18ec014805b001a 0x18ec2c98a630b26)) (q (w 0x24305860d0f7a 0xb6014800d0016 0x1e0c55085070f59 0x3400580091a52) (w 0x2c00487d51a0e 0x33ec4158059001a 0x5d63f3897c80b7 0x20ac4f8802d00b6)))) (q (q (q (w 0x2b8a016c2b919f6 0xce40e8820104fe 0x27c402c80270056 0xae40148cfb1056) (w 0x141c550405b8ec2 0x1e0e6948b4d0f06 0x1f1467d882b00b6 0x2c00e87cb005a)) (q (w 0xef202dc009001a 0x9c015820104fe 0x33ec41581d100b2 0x27c419c81790052) (w 0x1a6a013c7610572 0xd8401387ad0d0e 0xb43e289f100b6 0x34005801d0f96))) (q (q (w 0x58c07c40278012 0x2c00487828057 0x3400587cb001a 0x9c3ea8d070012) (w 0x20ac02c802d0f8a 0x2c00e87cb19f6 0x207a00ec009001a 0x74407832d0656)) (q (w 0x27c4006800b0012 0x194468440098052 0x24403400b8b26 0x3607a82fe8013) (w 0xb1200ec0e30205 0x1df2013c1a1052a 0xa4414987c716aa 0x2401e803b051e))))) (q (q (q (q (w 0x164c31d85bc8053 0xfc2e28793005b 0x262202cc009007a 0x6d202dc3e507c2) (w 0x12ec59343e58656 0xb7c19881b48b7b 0x91c113478385b6 0x1f5e0a2812a8f5b)) (q (w 0x1e5c3fec327146d 0x1a7436083610f86 0x140c4bb48018d32 0x202e23c845e900f) (w 0x2002403c009100d 0x52c34d843f0cce 0xfbc26e803f0072 0x2440084db0902))) (q (q (w 0x24400876b130a 0x203e24083ee9003 0x16fc3c985c70f49 0x2401e803f0cfe) (w 0x207c2838d18903f 0xfc40085bf0f26 0x2006004867f007a 0x11240fc62b0bcd)) (q (w 0x34ec0848c450dc2 0x264a370c0c102f2 0x24310482b8012 0x18e00480628c43) (w 0x27ea417c0091309 0x245db49858012 0x264e0048bda9313 0xfa413c009104d)))) (q (q (q (w 0x244bb403f8012 0xf6004803c92ef 0xea03ec00900f9 0x2403c403b8012) (w 0x27c60048ab480f3 0x1ea42fc00910bd 0x244c8407b8012 0x27ee0048b129323)) (q (w 0x1efa51bc00918d9 0x2463547bf8012 0x2a860048b7c94e3 0x33aa55ac0091991) (w 0xf0c65740098012 0x25404882008787 0x24fc65b891095c7 0x6fc07188c09627))) (q (q (w 0x2c9e58982e505ce 0x3e25bec14b01a5 0xc241724bb782d2 0x340a635c29117b7) (w 0x3c3cb4c6d8522 0x32be43d80110026 0x1b323b6c76d0a4d 0x16e265bc8130536)) (q (w 0x209c1538aad07aa 0x332615585930552 0x25ca675c2e51211 0x1a8c51c815504c2) (w 0xaa4155880699e3 0x33ee2bd8b5899e7 0x4400780130f8d 0x73c2dd4d03910e))))))) (q (q (q (q (q (q (w 0x1a641c5882e9a0f 0x132461a4d098d36 0x346628184da986b 0x159c692c1250a4d) (w 0x34ce19880469a53 0x34f615982b50f8d 0x1a84274849107fd 0xe1403143ff8aa6)) (q (w 0xa9c16c84918706 0x350611286069a7f 0x348e1808d2305fd 0x350e3fc86db076d) (w 0xd5a273c67b09cd 0xcbc3454d45854e 0x35261b488f89a8f 0x2c526a5c32910f5))) (q (q (w 0x352c5164b1583a2 0x352e2e28553113e 0x1a02151c6cf0545 0x300467b40b38166) (w 0x6e45714d4d8986 0x2c1a571c0550a2a 0xf4c4074d4f8c86 0xadc36e88969aa3)) (q (w 0xfba36ecd4f113e 0x4a42954d4f87a6 0x35561e983f09aa7 0x1b046abc53f1155) (w 0x13e26adc6891ab3 0x2b4055852b0aee 0x228c2fc859b0ed6 0x1dc305860d0cde)))) (q (q (q (w 0x17e604b809500e6 0xddc4be8cff0771 0x33c43d868d02f2 0x22ac03a807300ee) (w 0x1dac2cd8b529abb 0x1dc59985f91aba 0x25c04a807500aa 0x1afc36088ab09ba)) (q (w 0xfbc34783070d12 0x356c44984db07a6 0x2cb46ae45f980ae 0x1a3c18385f90f66) (w 0x22ac6ad889309ba 0x10ea2fcc6890d82 0x2b723b5c7ed07ae 0x25402a8057160e))) (q (q (w 0x1a1c10247b3812e 0x16c455d887f15c6 0x164c2cb87b30b66 0x16c62fc80950122) (w 0x171c44785050ed5 0x15c6aa85b1113e 0x1dae2fc80970122 0x353c2e385b1113d)) (q (w 0x15c3b58507111e 0x1dfc25845b18bf2 0x1dae2c98ade8bf3 0x16c44538593159d) (w 0x1dac3618abe8eff 0x229c2e2889f0b26 0xdbc161476b8b62 0x1dae348876a8f67))))) (q (q (q (q (w 0x2c2a3f6c12906b9 0x1dfc0434abb8b62 0x1a82043c4e109b6 0x25c04a85530daa) (w 0x2b2656488ae957f 0x27b42d4860b157e 0x1a143e987d1148e 0x7942e2889f0652)) (q (w 0x140444b887b0efe 0x229c3b588ab0afe 0x21c6a783dd0b62 0x352c56441e580ae) (w 0x16c4453876b1156 0x225c590843e8653 0x229c04b80910652 0x15c0438d4f0b62))) (q (q (w 0x2ac4c2408783ca 0x2b9428741e585ba 0x16c404b80910a16 0x227c02b80871aaa) (w 0x15c6aa87911576 0x21e04385b1114e 0x1492194ca6310fd 0xa9c16f45b188ba)) (q (w 0x1dfe1bc83b68ed7 0x1a523c8c0d505bd 0xa9c59d4abb86d2 0x2afe04385270d02) (w 0x276604b809513b1 0xb0a564c31305d5 0x2b8e1bb8add8522 0x13ea572c0af0d01)))) (q (q (q (w 0x2d2c1f783cf1632 0x2c6602b8d190a06 0x29a4590c7f314bd 0x66c573887a9677) (w 0xa4463581bb0402 0x1cf404a80910612 0x356428a4b538e92 0x224c5a988831aab)) (q (w 0x2c664438af11632 0x2e961888ba5133d 0xa445814d5990f6 0x306c4494b038612) (w 0xc241488b5305ce 0x225c44d8abf0d1a 0x1dc2a585530a9e 0x2afe3a4807500e6))) (q (q (w 0x225c10083c91695 0x2d4c58181bb1126 0x244184829118d6 0xf263a4873d012a) (w 0x77c58c8d59112d 0xcc41038205035e 0x29a455f83c91106 0x24403a87f30e92)) (q (w 0x2afe3518887012a 0xc4c581c9f90d45 0x2afe4438abf114e 0xb9458cc28f0d01) (w 0x2d4e04385bb0376 0x2b3a60dc3d50829 0x1a143e8898716a6 0x221c55f862b0626)))))) (q (q (q (q (q (w 0x81c0c4820496a7 0x5d26acc0950122 0x332434041758792 0xcc41028d5903be) (w 0x18a445581751106 0x19cc33786c10c16 0x2afc3158b53114e 0x24403a805500ae)) (q (w 0x221c0438097012a 0x21c3c3868082eb 0x21bc1aa86808793 0x117429286090a56) (w 0xf240438053002e 0x172444f40538cba 0x14c44d43c98c76 0x1cc03a80770a66))) (q (q (w 0xddc58b897c80a7 0x1e1e18781a70522 0x25c04a80530ce5 0x182c3c388830792) (w 0x18a4443817510fe 0x14e455805500ae 0x2541e4c3c90cdd 0x5d443f8053012e)) (q (w 0x25c04a86d490df 0x8246a2888a8dab 0x1a542f4836106d2 0x1a8c3f88a190f6a) (w 0x21bc45185830daa 0x1cc1d887871106 0x21fc44380750d3e 0x1b5602988ab02ea)))) (q (q (q (w 0x1b5430683c91145 0x25c04a88ab00a6 0x21fa029c17510fe 0x14a1e4c17513be) (w 0xf2631583c9160e 0x316236ac6c1165d 0x38c3c3c7f314d2 0x154c43d88930d4e)) (q (w 0x2bc45a688970a0e 0x5d443f85d5111e 0x277c02983c9110e 0x5d443f85c9113e) (w 0xa94001888a80a7 0x6240da4175855a 0x21be1528cd48793 0x175444f86c710fd))) (q (q (w 0x1a3c282888f0b8e 0xcac5594883865a 0x174c2e2887f113e 0x2540488883114e) (w 0x227c4b6888e812b 0x174c2e285d110fe 0x2a8c43f4883810e 0x220c45386c715e2)) (q (w 0x2bf46ac81b89117 0x227c2e4887f065e 0x25444188a71116 0x35540dc409580aa) (w 0x2bf45998d591126 0x171c43f888f065e 0x25402a889f0b92 0x355c449405580a6))))) (q (q (w 0xcb43458a310d82 0x2d3431d848e9107 0x30429f88ab160e 0x1cc441868d10f6) (w 0x1754447807700ea 0x225c02a86c710fe 0x25f2247c053012a 0x1fc44558a19165a)) (q (w 0x224c28386a1169a 0x223c441868d091e 0x154363887f0baa 0x154c03a807300ee) (w 0x1560298095112e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9371756729744878952501),(1,139650057699387),(3,15089733908562725355524),(4,1139522868595826832),(5,1062978720179380399),(6,7932955736791659724959),(7,927837191354343568),(8,927837191689978000),(9,927848737300267152),(13,963876983758012502),(14,84628017358724685541613588),(19,1387139475112747028),(20,9408713264989821378611),(21,117658147283090),(22,129208120033446),(23,106663500726279),(26,2089281327771555914135819929124868),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(34,145140367032329),(35,11275468937),(36,13422952585),(40,15089778950057228369924),(41,12215001215),(42,136898929483886),(44,1058452575932792953),(45,1724175668055445663579429754945540),(49,112161730035856),(54,14499546182396724600850),(56,14942214005766452543494),(60,106663500832914),(61,106664373272722),(62,113812473921682),(66,12080996517),(67,1859729),(73,1319070),(74,14429905041),(80,1270064574820999191),(84,127242468005662085500534803),(89,15167840403),(95,93091900048575593386844185),(98,10182981046451145187346),(99,10182981059645553156114),(100,10182981059645553180693),(105,98966516703378),(106,116558702747794),(107,116560313417877),(109,175925887434781),(110,1071986469458690091),(116,10256632915856673923090),(117,10256777031044749778962),(118,1878034033922162714),(123,100066162565266),(124,117658348609682),(125,117659959222418),(126,122609909285015),(130,25569517662),(153,15532428756830967447572),(170,210015244001311),(173,115463853326510728799469599),(174,15827729771202034745366),(184,12544168821175362166809),(186,1144014922679910545),(189,97318457409704),(190,1319068),(206,10994750414719189090347),(207,11363446580124630491171),(209,12629004730224578821920678820347691012),(210,1914088669464338473),(213,10773132750418941878306),(218,94569275629730),(219,98967322140834),(220,98967590576290),(226,10847144907794660253730),(237,819750800968704162),(238,1035923583082487970),(239,1035927981531652258),(242,7822248249102035091607),(244,210015244632151),(267,1342130966160039973),(282,1585318751249883161),(284,11807303346649225904173),(289,1703885825068828578298268649308164),(303,1441184869865873447),(322,1369121227842879528),(326,114912791199944),(337,1338782651207984607975840436764676),(347,140204713124055),(375,1441220604195053593),(379,71939609680754869964038323),(399,510089935508051612032952303656),(404,8781690634856765202472),(421,21475295261),(437,1121523315708190921),(446,208915598319661),(447,25636626463),(457,138551150198964),(458,14228742341),(469,139650796044470),(470,1121514519010992287),(474,16980475965),(481,1540282755446251587),(484,94569275646117),(486,126034132625999394608021571),(498,6826119565521689288866),(499,11953868503918762827842),(503,112163609419970),(504,116561924366530),(507,1540282755446284355),(511,7748727318113949533057877208006722),(521,963883583378350274),(522,1035941177416278210),(523,1035945575865450695),(524,1035950524204638402),(566,7343049350197241128486661276581930),(567,193520355352608),(575,130306155331784),(580,12988048106798344429600),(581,1720568580225490976),(582,252562438029986288850331385860),(584,918838240383246480),(586,125732343947000001010942022),(590,140753327743152),(597,8781650092566125297735),(599,1585318751183118368),(600,1513254010252525640),(604,100067571908759),(614,614080526323379183558149144696),(625,1540300897388240918),(627,93694961127440391994794022),(650,140754199945385),(684,1017920730653180084),(696,139652943790294),(698,15772065955),(707,1751954682080706564),(711,1896074272699867186),(722,8634062628077853753498),(728,129207516225731),(734,3468379745757912514585),(752,10256777031044749778965),(754,10182981046451346538517),(764,1765455589385273416),(765,72241988714110318246510746),(784,1139541013624488080),(785,1148557009912447166),(796,14905469169396917846062),(830,237501088940082),(838,927840490963058740),(866,14351864145614343290884),(867,1121523313090568337),(868,4464494904794943995929),(869,14499483139698522718212),(870,14647012050793696116740),(871,14794586003383372529668),(872,14794631044877875544068),(873,9187302805307043135638),(874,9335173977327365120103),(875,13135041128572939681828),(876,153935386189829),(877,3547457),(878,9408979025201357529173),(880,51180957122879852984057036136780005380),(881,9777116656828877504516),(882,12617996332616565317657),(883,1582216129875072045039775274549252),(884,14610163604140780027908),(885,119988027662287466500734994),(886,14942204997467551956996),(887,127243058445614023782727747),(888,14351918195407746891782),(889,234990830374753901008364115623905778370420157467197446),(890,14610172612439680614406),(891,1582161660512826952449269436645382),(892,227055728476210),(893,231453774987314),(895,3252501),(897,118211795820740),(898,3252503),(902,3449113),(903,100063678734341),(904,3547417),(905,3186971),(906,3219739),(909,235302065684530),(910,1724210330074572507794143667339268),(911,3252517),(913,3481897),(914,3186987),(916,14631469181),(918,3514711),(920,3285297),(922,3547451),(923,3416379),(925,3416373),(926,3449141),(929,3547445),(930,8781690577125961555993),(932,3449143),(933,2810167),(934,3547447),(935,3383611),(936,3416411),(939,229254751731762),(941,106663500726277),(947,210560503709728),(948,106663500726289),(949,846779546430898324),(950,14698537114),(952,3252549),(953,3187015),(954,1076477972109123778),(955,3187019),(958,873800593164091450),(959,1441220603993784365),(961,75262569062031781549850772),(963,1724930340168572950),(964,3449173),(965,4464503924089967542294),(966,128656686538949),(968,64080005230596461146898578),(969,1035934577795940454),(971,106663500726296),(973,188022595969046),(977,3514721),(978,900826588974825544),(980,136353669947512),(981,3449189),(982,837765199679496354),(985,93091900062088041737895956),(986,3416427),(988,3481963),(990,1053948976305422442),(991,7600842276523591581840),(992,1144020968852832382),(993,1116999371088609400),(994,1135013769598091388),(995,873798394140835894),(996,29622150960302523693850649),(997,954869784503271508),(998,1040449724510290088),(999,3800299527601094262825),(1002,3449209),(1003,851282594758877330),(1006,1071985919098699949),(1007,1053968769662468258),(1009,563016481123041336),(1010,8670987648569087393987),(1014,8080520683831013228691),(1015,169328750534697),(1021,6789217068525479542932),(1022,8120664089),(1023,15705358435),(1024,9335011874682304741522),(1025,959367887847751827),(1027,9187446939738250166418),(1029,981897982089142466),(1031,130305551278274),(1032,175925887434777),(1033,1878054926387961875),(1035,8191264202515270484093),(1036,66196547779148995651354771),(1037,11363577187812560371741),(1039,13356519129057466269770),(1041,1724175665335251888982071854546948),(1043,8781690634857503539346),(1045,9335119983614021296272),(1047,139104126992528),(1049,207264519176242),(1051,8781713157805590323373),(1053,15237262836703147900950),(1054,7932955736791659724947),(1055,15168086163),(1057,981884780365406231),(1059,12214280233),(1061,12215189561),(1063,103366442524835),(1065,130857387475139),(1067,122609909031058),(1069,15772180658),(1071,9371950409822120460434),(1073,1062978719844098255),(1075,1144036915261587631),(1077,208915598762043),(1079,1121500773102297254),(1081,1144042956669296749),(1083,128657491206250),(1101,981897980142665818),(1128,109962438058024),(1203,100067638714425),(1204,819747499278802998),(1205,1040440377856123049),(1207,1040455772025462947),(1208,37782916629923850497703956),(1209,14462598659850004201478),(1210,1582191371073917402547305542893572),(1211,972895730032459922),(1212,8338914723447854104771),(1213,1540282755446382662),(1214,208915598770229),(1215,140202431078602),(1216,140203504918735),(1217,1148557009912447198),(1218,7822248249102035091602),(1219,3383607),(1220,130307899752592),(1221,1135013769598091349),(1222,71335294326897291684176051),(1223,17114833132),(1224,589330491430527478378198753424),(1225,8375794705192021311634),(1226,140754603040958),(1227,15772475570),(1228,18135953577282813009510420),(1229,116561655160916),(1230,1139541563380875466),(1231,11437373169657520209945),(1232,2924853),(1233,122060489056403),(1234,8080520683831013138586),(1235,140204713033918),(1236,140204713033950),(1237,117111143170203),(1238,1148548761293119647),(1239,421967250557172199599614302640694039199748),(1240,12175256455500821782597),(1241,140754602934479),(1242,140204712902863),(1243,140204712902846),(1244,927846537807249552),(1245,25637412991),(1246,128658297348243),(1247,140204444598494),(1248,1076469725167599760),(1249,1630371791967707210),(1250,129208120066218),(1251,1071985917487964323),(1252,2711877),(1253,1342104578082299938),(1254,1724911646323154969),(1255,1121518367436087446),(1256,1017936125225369795),(1257,17614096474918247351157474233877225490),(1258,1121523315238314134),(1259,1121496924677259414),(1260,140754603008145),(1261,968391031363518614),(1262,1040455773166575782),(1264,3137879),(1265,1040449725718405270),(1266,1441220604195176473),(1267,1387141124581662725),(1268,114912791191752),(1269,1148538315932745878),(1270,3383679),(1271,3137913),(1272,8781708649256549843088),(1273,136903694655657),(1274,3416405),(1275,824258248953872534),(1276,25703686200),(1277,71939757254701410447229072),(1278,27918278712),(1279,20737630264),(1280,1058467972921188506),(1281,3383639),(1282,25569517678),(1283,27649843256),(1284,125736255201705019327307826),(1285,25636626523),(1286,2548021),(1287,140754200223945),(1288,140754200223957),(1289,136903694672053),(1290,136903627808952),(1291,3137845),(1292,3416445),(1293,140754603008190),(1294,118761551667395),(1295,1058466323385409690),(1296,1121500773102297238),(1297,12544177830023884349465),(1298,140754199961781),(1299,186922815889413),(1300,27717001310),(1301,25301082206),(1302,69827109306424),(1303,20737679454),(1304,136903493492920),(1305,855787295844245658),(1306,17114800344),(1307,4685778901167257960827671687643280),(1308,25636626511),(1309,1144036913717887150),(1310,207261968826400),(1311,2629943),(1312,1121514519010910377),(1313,3514649),(1314,3088665),(1315,3416421),(1316,28723585080),(1317,11843079942089057124372),(1318,15772475590),(1319,1144036913717919918),(1320,777511577262185825677240156188),(1321,7859159740101682217107),(1322,3137889),(1323,1040432131384615062),(1324,1071983720075550921),(1325,1153061707843354831),(1326,1153061707843297487),(1327,25636626519),(1328,1148521271623344282),(1329,1071983720075288745),(1330,11585118260682169925658),(1331,136903694672041),(1332,3449175),(1333,4685936913318104653894),(1334,1071986469458731210),(1335,8080529691030267969683),(1336,571993285255278369058466283664),(1337,1724930340168548422),(1338,572013783364026441),(1339,1035941177416278213),(1340,123876739791962463359845468934518691905540),(1341,140204444573918),(1342,3137917),(1343,130857656180934),(1344,188421),(1345,1396207697464320050),(1346,93700532710768609281368114),(1347,140203236540582),(1348,1071983720075149383),(1349,129208119943349),(1350,127008761372879),(1351,6789226075724801400982),(1352,25233924151),(1353,25233924149),(1354,1071983720075485385),(1355,1153061706232570032),(1356,109962437910600),(1357,13423149159),(1358,15436677288),(1359,9372067505057135509588),(1360,1153060607727722640),(1362,3137847),(1363,1396148323836420134),(1364,112712626946228),(1365,1153048512159940783),(1366,71939757146614470708412578),(1367,1071983720075223203),(1368,15503581347),(1369,8523224525002375504008),(1370,7600842271575050961040),(1371,136355481845859),(1372,274854729019061305799199555590),(1373,208915598770235),(1374,11363577188362316300313),(1376,12618036868861838114889),(1377,15436226633),(1378,206716306628633),(1379,14315015698961427202052),(1380,1396182408629633046),(1381,837765199746654375),(1382,1387175209643450404),(1383,15436226681),(1384,1441184320042999840),(1385,193520355377177),(1386,1396148323769196582),(1387,11363460092572981239833),(1388,208915598762037),(1389,1396146674501853206),(1390,11363464596172743024660),(1391,140203437908113),(1392,1040435979809480854),(1393,11363757330148522106900),(1394,15167824019),(1395,93090424309049696622772249),(1396,136903627710648),(1397,25233924121),(1398,208915598762044),(1399,117571246064808974679588868),(1401,2547993),(1402,16980582584),(1403,1261048030589820948),(1404,25234448505),(1405,127006882062499),(1407,8781690634857772146851),(1408,1396148323836420118),(1409,69827109437496),(1410,1396146674501853222),(1412,1261038683667218452),(1413,16644186215),(1414,128658296758419),(1415,7859159751647963676819),(1416,11363464596172743024676),(1417,767592345487607791976140169257),(1418,1040432130444894329),(1420,1851443),(1421,2892119),(1422,140754603180177),(1423,130855843790957),(1424,28186763351),(1425,11275477065),(1426,1387141124581662740),(1427,767592345487607775483398602793),(1428,1878095056884686898),(1429,1071983720075174051),(1432,8338766090915047293074),(1433,9187514494283691925649),(1434,16644882577),(1435,140754603008222),(1436,140204712976606),(1437,23019380823),(1438,71032767638504118662086810),(1439,122060220710935),(1440,4612172437977160917014),(1441,1040453574143418569),(1442,8670992153819391287450),(1443,8818439988574923710608),(1444,13422960743),(1445,136903627808916),(1446,16980582616),(1447,15168135351),(1448,231452701007907),(1450,9408681751339450286230),(1451,11363464597822077575204),(1452,66524480471072),(1453,1153061706299465897),(1454,3615985224646304251954),(1455,1139541010537422992),(1456,8043757814362546061384),(1457,8707827083075684679856),(1458,126458467663945),(1459,999917328065355935),(1460,102266795630643),(1461,8781690634857772081315),(1462,9150512897751291920504),(1463,851282596235452572),(1464,140754602647727),(1465,210015244443679),(1466,122060489089183),(1467,1121522764475736245),(1468,1153058409241305256),(1469,128657827389637),(1470,103915929641106),(1471,1144020970262388862),(1472,139649252049017),(1473,1414163272303042586),(1474,8523251547150365376681),(1475,126458065264724),(1476,932355637073445000),(1477,981901272838471763),(1478,208919893876844),(1479,13909097250749998612488),(1480,15200369335909667225608),(1481,1148548761561784510),(1482,999917878962102467),(1483,828755249295925287),(1484,972895730502492310),(1485,8670825501939333480611),(1486,1720444883825385566),(1487,1071983720075436227),(1488,954810955395948567),(1489,139652607492221),(1490,12618969113984703586329),(1491,11363865418738669363250),(1492,11437233557518980358191),(1493,28412966809694825110355993),(1494,46733204037657),(1495,1540282755714834502),(1496,1540300897656692806),(1497,11437481256048577101871),(1498,1067481766225600674),(1499,117660563202194),(1500,8228103644170304241823),(1501,116561655308372),(1502,15532428756830967447588),(1503,572023680512221240),(1504,14647093112288856678418),(1505,210562785607712),(1506,11437373169107630178329),(1507,1071985919434211494),(1508,140752455327920),(1509,8781690634858913194150),(1510,1135019818724262044),(1511,175925887410201),(1512,1053942376752324662),(1513,12617996332615760011289),(1514,8781713147908308115632),(1515,126458199482454),(1516,1441220604195176496),(1517,1396146124611797030),(1518,14228103185),(1519,9408843898519362584720),(1520,136354072600696),(1521,8781713157803979694253),(1522,139652608213087),(1523,98967321780281),(1524,11363577186163293044765),(1525,102265856663610),(1526,15168102547),(1527,115158154280077014048628786),(1528,139654621102206),(1529,981902378591313972),(1530,119858042708058),(1531,117659019452502),(1532,14499631758486225944580),(1533,136354877866025),(1534,23623090193),(1535,140754200207561),(1536,210563054059570),(1537,572011035054719026),(1538,27918327902),(1539,3456766605433942604918653509387010017104887814),(1540,10441154401987918348292),(1541,1703910586891928834940339568640004),(1542,136354072313897),(1543,126455112474726),(1544,1878054926186668085),(1545,136353804517462),(1546,136353670299732),(1547,17181941995),(1548,1022421581367271574),(1549,1035941177617612999),(1550,136351522816052),(1551,123875410563966681466545386598760192196612),(1552,4685968444563615531058),(1553,4685954936513512489010),(1554,139653412798505),(1555,3088699),(1556,3137857),(1557,572004985458827289),(1558,15121652085187000624538223610226065412),(1559,11363460092572981411860),(1560,1878054926790713394),(1561,1878059874593038386),(1562,14647124667723489001476),(1563,4665206772184756009858194104090628),(1564,1121514519010205719),(1565,119860995883048),(1566,3137851),(1567,14351949740946371952644),(1568,170978017976361),(1569,116559507824724),(1570,1769961385753706500),(1571,66526762172433),(1572,138555109474428),(1573,14020939695025690132525),(1574,11363577187812761837597),(1575,1896069325031907378),(1576,1825538196356770724629394328084501),(1577,756652569845366807),(1578,175925887434783),(1579,1441184320110108703),(1580,1540282755446382614),(1581,1071986469458256035),(1582,3136216739298148761625),(1583,9187446936989941137544),(1584,28186763358),(1585,210473382429295761660389146628),(1586,175925820301337),(1587,11585555197807424921650),(1588,136355146301539),(1589,170427993727014),(1590,31133308234820810900430901),(1591,14698496159),(1592,1144031961552691283),(1593,3136212235698521391129),(1594,1441250840832049204),(1595,117661368910023),(1596,128654940856372),(1597,1135033558257049641),(1598,1414162722144534554),(1599,9187478468235586347188),(1600,2629947),(1601,14757800599428658323474),(1602,10182981049200192692242),(1603,1540282755445907475),(1604,1441220603993825328),(1605,28134754036781940612997284530088870303296359809028),(1606,16643334161),(1607,117111142981787),(1608,9150620958301275152491),(1609,12080865429),(1610,954855483939135528),(1611,3121463),(1612,8781690634857772146863),(1613,1071983720075288751),(1614,1121514519010902171),(1615,8228049585029373919379),(1616,138549740404857),(1617,130857387614403),(1618,15772041379),(1619,15772082339),(1620,954855485818429480),(1621,206720266993785),(1622,777511577262185825677777010711),(1623,113261375897624),(1624,118761551462555),(1625,13624737989),(1626,118761551651016),(1627,8458747758735757983043034493796356),(1628,175925082005529),(1629,109963242799145),(1630,83419239239165634297397269),(1631,3121467),(1632,2810137),(1633,12654718653737749102600),(1634,69521462848593782441025686),(1635,129208120262822),(1637,118211795853513),(1638,11363464596172608577555),(1639,9187518980837935972488),(1640,1053969321632612458),(1641,100065961238674),(1643,229253677752355),(1644,11953868503369007013954),(1645,9408686257138436554922),(1646,586854307718535750471763902618),(1647,855786745484386458),(1648,139653413142654),(1649,1143983580423577623),(1650,170980635459634),(1651,120410080764061),(1652,3615931164406533472278),(1653,93701048998870216314601510),(1654,17115575191167699038926681480905146372),(1655,138554371817629),(1656,118488824206690066144296966),(1657,9187446939738250322099),(1658,563016481055932472),(1659,210015244476503),(1660,11363757330148387864596),(1661,66526829314104),(1662,1540300897656692758),(1663,3121473),(1664,8523413684433464918178),(1665,927841590474686518),(1666,1004406083547381919),(1667,1071983720075223209),(1668,140754468429968),(1669,1058472921193439433),(1670,176480005750844),(1671,115463853326510728799469615),(1672,963155738054457713162245505030),(1673,391859900516835353),(1674,9408897926320587399322),(1675,1144045709810909342),(1676,136903627808964),(1677,8670825501388973662362),(1678,66524212011037),(1679,1071983718196175017),(1680,9334894773945100435604),(1681,69520023853916902279889046),(1682,122060488827027),(1683,1153061708312830135),(1684,120410952949907),(1685,175933739204664),(1686,130857722060849),(1687,210015244607591),(1688,7932955736241568268447),(1689,1121498024188706953),(1690,69521425950597087592202390),(1691,188022595969094),(1692,1540287703517159497),(1693,1387139475112828948),(1694,873801144262352950),(1695,7527113856371033145488),(1696,8707921672961711890595),(1697,210560503709744),(1699,140754199961769),(1700,837769594638147638),(1701,79723116830807),(1702,572011034853433394),(1703,124808261599429),(1704,130307363242181),(1705,120410080764051),(1707,16912621653)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2454614,get4 s2454614 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2454614 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x225c02a8d4b114d 0xca202ac053012a 0x12ba039c0870ba6 0x8ec14240758aaa) (w 0x18ac039805280ef 0xefa039c8a700aa 0x2b3a120c23d0482 0x355a039c8a700e6)) (q (w 0xca6363889f0daa 0x224c19481750d01 0x154039869f010e 0x21c340405580a6) (w 0x15459986c702ea 0x139403980530d3e 0x14c3638ac280ab 0x2c8c02a888f00e6))) (q (q (w 0x225a02ac055111e 0x14e0298055012a 0x2f1202ac01701a5 0x278c44b40738522) (w 0x22ba04ac0d901c6 0x5d60438053150e 0x22bc04381bb150d 0x1afc4ec432980a6)) (q (w 0x1744257c8a7091f 0x22ba363c053115e 0x1a12247c053091e 0x2c6417446d58622) (w 0x25436a87d1130e 0xca404388870622 0x123c45386c7111e 0x25458a8174812b)))) (q (q (q (w 0x22ba04ac48f114e 0x11020bac05315be 0x2964201850b07e2 0x25c04880570b72) (w 0x1b1c4478683010e 0x22bc0ba864d012a 0x14c45784af00a6 0x22ba043cb3500af)) (q (w 0x21c35f8053163a 0x28d2043c053115e 0x2c2c02988af0dba 0x224c0438057113e) (w 0x227c51a8b0a810f 0x2c2a029c053115e 0x2d2444f80530a0e 0x14e0438057113e))) (q (q (w 0x21ea02bc1c905f9 0x894301405380a6 0x2461c3869c810f 0x1b9204ac18b0369) (w 0x64c0ed409789ce 0xba61b7869482eb 0x1a92194c41312dd 0xc2c1614441939a)) (q (w 0xdbc4b8430b8182 0x12be00b812a891f 0x13ba273c01501a5 0xc2458846c79676) (w 0x1b7639d8b568dab 0x24e44b284e31289 0x1efe00887be90f7 0x255243fc0531371))))) (q (q (q (q (w 0x209a441c8dd03a2 0x14c00780130022 0xae058802a910f 0x1e4a445ca95110d) (w 0x14c008800f0026 0x223e2c98cd08f27 0x1eb2449c0b119a5 0x127c60d47ad8316)) (q (w 0x227e1388aca912f 0x336a0cec2370339 0xf1466c4237855a 0x228e3268bc6878b) (w 0x2daa453c59b1a81 0x191c68348ab8b2e 0xf1e1e3848c915f 0x2d02246c829186d))) (q (q (w 0x1a7c000496d8612 0x25be01b8cec8003 0x32da02dc02300b5 0x50c03149b98cf2) (w 0xac441e49d980a6 0x277e188899e907b 0x235a000c2b90001 0xec1824aa38b92)) (q (w 0x440078d03007a 0x2afe029856f17be 0x9e43dfc0530f7d 0x2b0e2e488d484f3) (w 0x812565c1691381 0x2eb44634acf84da 0x10fc23e83f095bf 0x172446f43f1887a)))) (q (q (q (w 0x4c00787c495e3 0x24aa57ec0530022 0x1cc4634b078b8e 0xe9432a86b49617) (w 0xfec3a689ae9623 0x12ec5ae867d07fa 0x19f43a68b0a935f 0xd7c0c881dc962b)) (q (w 0x52c1cc4b17865e 0x30418c8b089633 0x2c760e682fc9613 0x25221cac3950a49) (w 0x3c55a4aa39546 0xc444f24ab580a6 0x238c45988e51647 0x2cbe058812a965b))) (q (q (w 0x22ca599c1a7119d 0xa644714b3581c6 0x286455d4b4191ca 0x2d4e0828aba9693) (w 0x2dae56387250429 0x80a5e2c4431385 0x29f455d4bc78396 0x15944764c1b8d46)) (q (w 0x30de25d84bd11d6 0x1e24f4c49713d1 0x17144774cb781e2 0xe9c1d2868c9993) (w 0x23cc18988e299a3 0x335619388b299a7 0x13da66cc62d11e1 0x4841ae4cdb880a)))))) (q (q (q (q (q (w 0x350624f85b899db 0x1ae2597c163165d 0x5c07c4d458cb2 0x1fc0418d4b8826) (w 0x355e07983049aab 0x116600c84590451 0x117e24f83d508bd 0x327e33f816b193d)) (q (w 0x18142cd8273044d 0x4c3be4d598c02 0x356e0298011001e 0x181c3008275044d) (w 0x357e4dc86e89abb 0x3da5dcc16d1771 0x128c2924d618156 0x16fc56585ba9ac7))) (q (q (w 0xc7a565c0530602 0x180a18fc0530026 0x2aea6b2c0530c42 0xb826b3c9e519fe) (w 0x12426b4c25704aa 0x13d407e449180a6 0x35b624084e09ad7 0x35be35a82790609)) (q (w 0x14c2b4856b16d9 0x14c00984cc96db 0x35c612a82de899b 0x6e2666c3191999) (w 0x43437a4d7384a6 0x186c302410d8dd2 0x4401f85c09aeb 0x14c3df800f0026)))) (q (q (q (w 0x253c67b89649aef 0x35ee20385c09af3 0x130401a4d7d8c8a 0x20cc3424d7f897e) (w 0x20aa6c0c4bb1067 0x14c310482b80a6 0x18e02980628c43 0x1224e0c0531381)) (q (w 0x14c023404980a6 0x20be029882e808f 0x26225afc05316bd 0x14c5a3498980a6) (w 0x2f7e0298bde968f 0x3a009c0530025 0x14c008400f80a6 0x27c602989f08023))) (q (q (w 0x27ea4c8c0531321 0x14c51b49fb80a6 0x29c60298a70946f 0x22550c0531541) (w 0x14c684400980a6 0x34fe0298d3e9a13 0x303a029c0531a65 0x1cdc5c14c0f8b8a)) (q (w 0xb926c1c7f11a67 0x6f6187829b037a 0x2ae63518a391571 0x34226c2c3f916b9) (w 0x14cc49e4d878d7a 0x362e22286e69b13 0xe261c5838900c5 0x22f26c6c6590d69))))) (q (q (q (q (w 0x8840084d8f864e 0x16ec3ba85be8443 0x20446148a0a8eeb 0x364e31280089b23) (w 0xb626cac69b0d32 0x36244a24d97835e 0x36661d28d449b13 0x22d26cdc5071469)) (q (w 0x299a6cec3270626 0x140c27b4d9f8a0e 0x368e19780469b43 0x8f4678813b17f1) (w 0x1fcc64483b912fa 0x4ee1bb87610fce 0x1494090845500c5 0x1204031423d8a4e))) (q (q (w 0x2fe65a58d190296 0x2ad26d2c1d10601 0x369e5b886b50c92 0x89a688c6331a21) (w 0x36a63028601032e 0x6360c9818d0401 0x64e32082890cdd 0x13fa6d5c39f0d71)) (q (w 0x196455a4bdf97be 0xe9417e4dad8cae 0x12642094daf83b2 0x165c2ca803a8933) (w 0xa941958b1c9b63 0x76453884fe9b67 0x3c008801a9b6b 0x195c5e54db78026)))) (q (q (q (w 0x2f2e0eb85970022 0x103c208800f007d 0xa941958b849b73 0x357622e8d5c9b77) (w 0x5ea38fc71f0dd1 0x946339866b04a2 0x36f632286471569 0x426dfc0f309fd)) (q (w 0x3706254816d04f6 0x370e00780130f81 0x37160b684a904f6 0x371e4f180f31b61) (w 0x16fa6e4c40f0b85 0x37046e24dcb84f2 0x37161bb83b89b83 0xea698c3a71a61))) (q (q (w 0x355c6d68db11b92 0x3a698cd31060a 0x36b26e6cdbf0ada 0x103c01f4dad81ea) (w 0x374622e86009b9f 0x2f7a6bdc6571af5 0x3732205c0130816 0x25aa6e6cdbf0ade)) (q (w 0xe9c0094dd38806 0x7341824dd5874a 0x37660bc8dc49baf 0x269a66dc50119b5) (w 0x32fc1a249a78c96 0x376e1b782e9197f 0x165420582fb0b85 0x2f2c6dc8d7700fa))))))) (q (q (q (q (q (q (w 0x102e1d283a70d5a 0x36b45708dcf09fd 0x355a205c40b0d72 0x36fc15886b90b6e) (w 0xe941d38db895c3 0x2b8600a8dbf15c2 0x102e570840b166d 0x190c35a83a51aed)) (q (w 0x2b86205856d0ade 0xac400781d91aad 0x34c427a88aa9797 0x170a698c1d9060a) (w 0x34c433f82af1b9e 0x15bc2b68bcb03b2 0x2afc33f88869a63 0x2b8435786ab1a62))) (q (q (w 0x102e205856f0ada 0x8a2468c5d311a1 0xab41af8bb90492 0xabc4004abf82ce) (w 0x15b43df4ae18562 0x36b635e8d949aaf 0x37762cb85950f8d 0x278c2b7856d1569)) (q (w 0x15bc6ab4ddf9686 0x378620485c09aaf 0x2962087c10f183d 0xb7260fc5930c9a) (w 0x193435c4de38cfe 0x2f1e0d78bc69bcb 0x138405c89ff0585 0x1db43c6852a93ff)))) (q (q (q (w 0x1e3c3a380969bcf 0x34861538d20812f 0xd7a6e1c0111b85 0x33b26f4c16902c6) (w 0x180c30e89890922 0x11544f84ced854e 0xd41724deb80c6 0x37b62a98942806b)) (q (w 0x24fa6f7c5970d01 0x154c4a24df18aa6 0x2bc44ab4df392ca 0x37de19882d89beb) (w 0x256a6fcc3311b2d 0x12ec4874c919922 0x31ec46f4dfb9222 0x16244994c7b92c2))) (q (q (w 0x31944604dfd926a 0x29926ffc91511de 0xc48d4e018526 0x38160a1812a9c07) (w 0x381e1d383a50021 0x14a60b681650a51 0x24cc704c5c911a5 0xe841d180109c17)) (q (w 0x383e10f81989c1b 0x104a708cc2905dd 0xddc3f14e1389e2 0x17c03083969c2b) (w 0x38662e389589c2f 0x2b47024e1b925a 0x3876001890e9c0b 0x387e18d8309120d))))) (q (q (q (q (w 0x38864ae862d12ad 0x1a92711c3cf0825 0x3c4bb4e119c22 0x23ba712c5630026) (w 0x2ccc4724cd999b2 0x38a615282dc9c4f 0x38ae3c683d100f9 0x2052716c0830751)) (q (w 0xa4c63e49e793ce 0x1b6636c880498fb 0x246447982930689 0x23fc58988d4900b) (w 0x38be44984fe9627 0x2c3a718c2931bb5 0x12846a94b0f8556 0x38ac2924e33801e))) (q (q (w 0x2f8c6ac4e359346 0x124416f4be384f6 0x5943c6852c9ab3 0x170c3ff4e378102) (w 0xac405b4e398afe 0x38ee0b4816500f2 0x38f648880e3116d 0x25da71fc32b1c51)) (q (w 0x2512720c2a90556 0x2472721c9390976 0x5a455a4e458006 0x35661538d589c8f) (w 0x251447a8b0b1211 0xad415989769617 0x5b471b4e498d02 0x392e2b18ab49c6f)))) (q (q (q (w 0x181a726c5531281 0x392c27d4e4f843a 0x31944634e4b9b42 0x4aa728c91b11ea) (w 0x32cc2924e53801e 0x24a42ea88dc9cab 0x39660ec83049caf 0x204272dc1671c09)) (q (w 0x2da45a04e5d9852 0x2da670282de9683 0x14aa62dcc5b00f1 0xbf272fc5251cb6) (w 0x316c0314e618672 0x180a62dc11b024a 0x25da731c59b0442 0xd0a732c4fb0156))) (q (q (w 0x30f41a34e67987a 0x92416f4e698d4a 0x39b6251878c9cd7 0x1492737c1b305b1) (w 0x39ce35c8e719cda 0x1e273ac5c512ad 0x8643014e77824a 0x6b40cc4e798caa)) (q (w 0x23d451188c69cf7 0x1e4a511c9451272 0x9d43034e7d8b8a 0x2ac01d4e7f8c02) (w 0x2cd659a88ea9d03 0x209e44388ab104d 0x6aa455c299120d 0x14fc49741ab8e3e)))))) (q (q (q (q (q (w 0x24bc560891e8e3f 0x1b446414ac19266 0xa9419582d89907 0x3a163528dc29d07) (w 0x2442743c31b11ed 0x31c449d4e898aa6 0x37b66f6896298e3 0x3a2e48d853f121d)) (q (w 0xc0a746c0b10075 0x230a747c7bf156a 0x245c4ae88db05de 0x2b8657086809d23) (w 0x3a4e1b4837711c9 0x255a56ac1bf15a9 0x1c7c4a24e958a7e 0x3a6674a89329d2f))) (q (q (w 0x38a4340818f0ff5 0x23ba714c2a5065a 0x381274dc8d90fde 0x379c3c68e9d8102) (w 0x76417e4e9f9cbe 0x219e04188669d43 0x3a8e46785c91229 0x236a707ce0f0021)) (q (w 0x24d2752c95b0ba6 0x8941af4ea78a7e 0x3aae0bc88c09d53 0x165c70781d50021) (w 0x48403141d58566 0x383e292852708f2 0x236a756c4bb1845 0x9f2757c8d90c5a)))) (q (q (q (w 0x34547194eb1838e 0x3ace2b582b50252 0x2e6a754c2b31d51 0x148c59e4b9b8566) (w 0xd543034b3d8cfe 0x3ade4bb885e9d6b 0x4a75cc6bf16e1 0x3aee63788631cfe)) (q (w 0x3af649485c712a9 0x234a75fc1cd04f9 0xbfa760c8e9034e 0x183448b4ec38672) (w 0x2da63eb8b689d8b 0x236a763c58312b9 0x23f2764c9270baa 0x175446f4ecb8a7e))) (q (q (w 0xa9c3404ecd9256 0x392e2818e4a9d9f 0x13f2768c2a50d01 0x23f227ec03f0076) (w 0x23ca0dfc8d3037e 0x49c2964ed386ee 0x94c1cc4ed58026 0x20b409d895c9daf)) (q (w 0x8a276cc8a110d2 0x3b6e519835d04e6 0x1f276ec4570025 0x18dc378445788ae) (w 0x3b8628684da9dbf 0x34d60098ab51a69 0x34f2771c89709fd 0x3c2664d3d855a))))) (q (q (q (q (w 0x4842288062899b 0x1fb2772c5270a4a 0x49c00847ed856a 0x3b9e159835f04fa) (w 0x28a46f88d2f1c99 0xe6c0084e4d93da 0x15a44d94ee9873a 0x115e22b897e9dd7)) (q (w 0xe62776c53f123d 0x11846a94eef8242 0x3bce776892a9de3 0xd0a77acd11158d) (w 0x138277bc36f0526 0x26ac2934ef981a2 0x3bf63dc87f49df7 0x22c277fc0cf09c1))) (q (q (w 0xfa780c325064e 0x1492781c0f30802 0x2b644774bc5978a 0x2f163da8bc495b3) (w 0x252782c3750771 0xa0c3bf4095848e 0x1b6c1bd80da8507 0x1514365477f8fb6)) (q (w 0x3c1e2aa855712e6 0x1a523f2c5990fc9 0x1a72784c61906f2 0x3c18f4f0b8012) (w 0x12dc1f684829e1b 0x3c4630e84551e1f 0x3c4e1ce839b0999 0x8d278acc290d49)))) (q (q (q (w 0x1b2c3c089730962 0xacc4c8423580a2 0x88c00749918b36 0x268c50f835f0ace) (w 0x374278bc129056a 0x37464c887c30b32 0x204278cc1270a4d 0x6cc12c4f1b8646)) (q (w 0x3c761c1828b043a 0x229a78fc53f0f95 0x11743ee48a788aa 0x19047314f218b32) (w 0x642cc8d5c9cc7 0x218c73180109abb 0xdf456348638b36 0x3c8e03e84609cc7))) (q (q (w 0xdc630c83710d29 0xe0c0d982a705b1 0x2b1c76f86a29e4b 0x3b7e2aa85570a8a) (w 0x282278ec61f1e39 0xafc26b4f278522 0x3ca60e687be857f 0x1f0c4c4845d19cd)) (q (w 0x15a6e8c9911ba2 0x154c4904057855e 0xd8c18d83b69e57 0x3cbe0858c7c9e5b) (w 0x3cc64de82b50d01 0x1382799c4bb11f9 0x2d7c0a28f359bce 0x1a6c60b8699105e)))))))) (q (q (q (q (q (q (q (w 0x3ce614986f89e6f 0xd7279dc27306b1 0x18744534f3d8566 0x18be3178b6a914f) (w 0x6625b5cb951c81 0xc3456d4b958b36 0x39063ee823c861b 0xe2279fc31b11dd)) (q (w 0x4a403e4f4188aa 0x3d166498de69e87 0x13827a3c7671a5d 0x2f402d4f499cbe) (w 0x25144f289109e97 0x3d3e00787ca9e9b 0x3d461d18e0d0026 0x3d4e35a8eeb1c0d))) (q (q (w 0x2d160948b450fd9 0x3aee2cc845d1d75 0xc7e00785d3063d 0x3d561d0899100f5) (w 0x24147abc1790039 0x21ac7534f599186 0xe9c57e4f5b9d16 0x3d7e1d286b49ebb)) (q (w 0x25027b0c4bb1e71 0x3d5c4634f599eb2 0x25727b1c909128a 0x369c6b74ea79d4e) (w 0xfec6af4d6f873e 0x35be1568d6e9abf 0x2aec1a1860b01b9 0x3761b48a190e6e)))) (q (q (q (w 0xe9c1d28eeb0999 0x3d9656a89069b4f 0x3d9e35e863d0d65 0x3742720c45b1c81) (w 0x2db432583a11d66 0x149c70284e09ba3 0x13840b28e049d67 0x2a9c47e4f698a4e)) (q (w 0xe5a0dfc90f037e 0x268c03c4f6b828a 0x3d967b289549edb 0x1be27b7cda70d69) (w 0x251448484bb0532 0x3d727b8c91b1272 0x1f727aec6b704f6 0x6cc74147dd88b6))) (q (q (w 0x3c2c22a86009ee7 0x9740a889d29eeb 0x18a4e9c3b70772 0x38b27bbc253028a) (w 0x3d5c45b4e2d8102 0x230a7bcc8f91222 0x236a7bdc941133e 0x24164a9890515aa)) (q (w 0x234c46a8f611195 0x3d8646c88db0b12 0x2aea627cc4f1285 0x32fe14c8369197e) (w 0x266607280bd1331 0x149a061c0c31e95 0x13327a5c5b11cee 0x18b449d4f7d936a))))) (q (q (q (q (w 0x18b44964f7f926a 0x336447b4f81924e 0x13dc44b85249f07 0x3e1e00b80f69f0b) (w 0x1a0469185991d01 0xcb42ba82a51c52 0x32a665488d49f13 0x38427c5c5d511a9)) (q (w 0x28fc56a4f8d8aa6 0x93412782de9f1f 0x3e4e74087fa9f23 0x3e564638bad11e9) (w 0x77a7cbc91b1272 0x225c7174f9984ee 0x24327cdc5270a4a 0x42c6994f9d8b8e))) (q (q (w 0x3e7e0d089d29a67 0x36526c9cd930d35 0x17244674fa18d82 0x3e966148c649f47) (w 0x3e9e49685d511c1 0x234c4978f8d1175 0x16f27c6c9391276 0xbba2dec8c70532)) (q (w 0x234c45d81bf147e 0x50c06a42ef9272 0x6cc7b54fa9815a 0x3ea46f182db1c52) (w 0x38a615285270d02 0xfe433d8cad09dd 0x2b0674b8ef31582 0xeec258806f0509)))) (q (q (q (w 0x22ec0f081790afa 0x29a4560841b1f1a 0x1e8c3f887370fe6 0x1a943fc86db0fee) (w 0x1c4c49d8e970aa6 0x1e043768733158e 0x186440e889100a2 0x154c1b4806f96a6)) (q (w 0x14fc2a285431276 0x2b062888e8b1d2e 0x53c1a3820b0de9 0x1ba41d780a106ca) (w 0x1b3c36682770e32 0xff44848a2113ae 0xa842a080d907f6 0x21ec2748299053e))) (q (q (w 0x29a437d87370a7a 0x12ec35287f30fe2 0x25944a28df30b02 0x20d443888a91272) (w 0x2b062888ac11236 0x1a3c2828e291f35 0xb7470b8f76995b 0x2b02714cfa905b6)) (q (w 0x1ba560ce99195a 0xda42a985450a86 0x24ea037c90f125e 0x30443f84cad8a7e) (w 0x3b7c3524f6b8d4a 0x1cdc30b86190fe2 0x149c0858a651bb6 0x224442c88e90526)))))) (q (q (q (q (q (w 0x14fc532c90f103a 0x2b047cb8cad1582 0x376e29f89329583 0x4ea560cac11d31) (w 0xc6406081338266 0x3a2c29f82ee9dbf 0x3dde183832d0662 0x243a7c6c6fb0275)) (q (w 0x299449d42ef85de 0x29965608f770a7e 0x24e47ca833115e1 0x3a645608a651236) (w 0x2b064e1893494cb 0x31f4221810b0a59 0x1ee448788e91582 0x14fc3f0874f0fd2))) (q (q (w 0x3dde1d38db68fd3 0x5940b48ee30a59 0x3d6a771c5051a6a 0x26fc3158a7b0fd2) (w 0x279445a47e994ca 0x1be47d18f958532 0x1b6c58981bf0976 0x1f9c3f087eb0e92)) (q (w 0xcc474c87ff1eb6 0xc1c53d87e9065a 0x192c51a8ee30d16 0x1afc35b8eeb137e) (w 0x267c46347e194ca 0x12ec14c867d0e9a 0x24e47ae89451212 0x29ec3ff87e11236)))) (q (q (q (w 0x28d4771868b060e 0x1adc77589bf0c96 0x23f23f0ca650d7e 0x171c47d47e99646) (w 0x3d767c5892094cb 0x3e2e46785d51219 0x28fc7cdc29913bd 0x22ec7d5c9e51f53)) (q (w 0x22ec188892f11fa 0x5840494fad91fa 0x38b435c4faf829a 0x3ece6148a5e9f63) (w 0x23a445d8fb598ca 0x24127dbc92f1276 0x24163a486fb0b12 0x3ee618483111165))) (q (q (w 0x3eee48b85531845 0x2592577c4c715dd 0x3efe49d8fbd8a7e 0x1adc775864b1dc5) (w 0x5e47a34ee38d66 0x243c45d893506d2 0x376e7df8ddb0a7e 0x242c4708f8f13c9)) (q (w 0x2e844974f8f9192 0x3f0638981169743 0xd2c11c8c8318f9 0x1d7439c87530a7a) (w 0x21e44cc8f390df6 0x2cd41b18bad117a 0x31cc45a434b9742 0xd2a59ac8fd11c6))))) (q (q (q (q (w 0xd2e59a8ce91502 0x2e8645b8d1311f1 0x22ec6328a3f00e5 0x31ce47e892f11d2) (w 0x1f863f086c11541 0x127633a849d0519 0x13da550c6c1182d 0x320e28284f91e06)) (q (w 0x3eea674c50513e5 0x3c0e48a89111bf6 0x242c14c8ce51f35 0x251c48e88c918e2) (w 0x22ec7cd88fc99cb 0xc444084fbb925e 0x1d5a7e1c8ff117a 0x30f463e4fc58ffe))) (q (q (w 0x319445c4c3d8d46 0x2eb445c4fc791ce 0x285c55e4fc991ce 0x3f2e04d8344942f) (w 0x369e35e8da7136d 0x26da7e6c5c512a5 0x2e72668c9b519a2 0x321c6044fcf8aa6)) (q (w 0x163440285410142 0x1bec39b84e30b16 0x1a943f987f114d2 0x37b425d829306c6) (w 0x24dc4a188f312c6 0x1636418886d12aa 0x1a9a7e8c5c512b1 0x2341df46378c6e)))) (q (q (q (w 0x5cc5ac4fd38116 0x202e1e8880a96b3 0x26c26e0c6b11b81 0x20c22c446988d2) (w 0x26c62528e1288b3 0x29c24fdc59b13f5 0x165c57f4a7183b2 0x2fe612b8bf895ff)) (q (w 0x268a6fcc2a91bf1 0xe844d34e139c66 0x3d5632a8f549c67 0x347251bc1d9146d) (w 0xa4c2474d1d8636 0x3f562b28524891f 0x33727ebc16d16e9 0x1fc55f4cdd854e))) (q (q (w 0x34c632c8d30957f 0x1c7276dc2a71db5 0xff4535471d8046 0x29ae18c8c5c87fb) (w 0x376262ec08d19e1 0x2ff411a4cf18632 0x1bce24986f2846b 0xd2370c3190dc1)) (q (w 0xd617380e701ca 0x34c2073c16d157d 0x159c7124abf874a 0x37661bb8ede9a63) (w 0x1be439c8abd1189 0x24dc1b182930976 0x16043f089191286 0x22ea712c7e112aa))))))) (q (q (q (q (q (q (w 0x3a5a76fc369179e 0x1b6c76f8fd98976 0x3d6c3f387eb0df6 0x3d3a76fc2930d22) (w 0x18f45888f531baa 0x1afc31e86b51f5a 0x3b7c2b4856b0a7e 0x45c0a785789dbf)) (q (w 0x2b1c29587130942 0x131c7008c4b0216 0x1fc437d8a190e6e 0x2d4c23a85450fe6) (w 0x2244497881d0d4a 0xa4c2a585111276 0x1a447458edf0a7e 0x31cc6a38e088e27))) (q (q (w 0x1c4c49c86c10572 0x19c6127867098e7 0x3ce43ae8c570695 0x14446a382930572) (w 0xd2e35f868b060e 0xa4c55e87ef1161 0x17247b04c5786c6 0x315c39c82b9182e)) (q (w 0xd2e35f84bb0696 0xd8c1a58a6b1179 0x1c4c6398adf0526 0x12ec7e1434b9c4a) (w 0x1fcc3fc86fb0db6 0x339434d86a506c2 0x2b7c00186c11a8e 0x152c1a582930572)))) (q (q (q (w 0xd2e7128c730e26 0x356c4d383a51741 0x2b7e48d85690ad6 0x3c0c5a08d471f45) (w 0x247436082b9182e 0x244448d890f15be 0xd2e71287130696 0x1b5416181a10485)) (q (w 0x443e542438612 0xc2418c88b48e27 0x4c00887a495bf 0x192c35a47a5801e) (w 0x4c3894ba18d7e 0x1b944854713801e 0x344c4604c739192 0x24cc5d083a51206))) (q (q (w 0x24fc2b585690f26 0x33947b5895899cb 0x24cc25d89150a96 0xd2e712834b127e) (w 0x1ffa672c53f15f9 0x19b2689c6bf182e 0x3a6223fc67308fe 0x61c6044e098b02)) (q (w 0xd0c1e58c870142 0x1cdc27184e9068a 0x15043f987f114d2 0xd8c68989590d4a) (w 0x20a449f89151c12 0x19e42c088651266 0x152c288834b0cee 0x2af446441879c4a))))) (q (q (q (q (w 0x241c70f89ae8697 0x152c32586bd1ede 0xa4c43688a51062 0x163429f896116da) (w 0x38944aa85110572 0x61c49b89431232 0x61e0c389550b02 0x1c4c5d083a51f59)) (q (w 0xf2e3f0856b0ad2 0xf2e1e58fa11271 0x24e449d851100dd 0x61c47483cb1f42) (w 0xf2e29f88f480df 0x2c4c25d8f951209 0x1f9c3f587490db6 0xa644d7458d9eb6))) (q (q (w 0x20d445488711212 0x16362c68679928a 0x1fac37d86db1f29 0x12ec58949058fce) (w 0x2aec3f389050e92 0x9b4336860b0cf2 0x163431e86b50752 0x163635f868b060e)) (q (w 0x275a33cc3a51741 0x241633c8ab50f7e 0x152c1e585150b1a 0x1afc3f0856b0ad2) (w 0x238c3e488b28b1b 0x23ac61b868d0cf2 0x15a42b5858d1f42 0x24222c6c7e10a96)))) (q (q (q (w 0x152c29f89450b7a 0x2aec0f88b1e8b7b 0x1e3c0c48a1903ba 0x12ec06c84eb03ca) (w 0x21bc152832d0e3e 0x2cec43d41e59442 0x12a40f2894512ca 0x3640b58ab50936)) (q (w 0x152c1e585bd1442 0x1bea0f2c867149e 0xc3f98d471682 0x23dc47586a50976) (w 0x16340f28fa10d82 0x22f20f2c7e10a96 0x1d2c7cd458d9646 0xe946d945bd8dca))) (q (q (w 0x61c0f2806e8cf3 0x23947d08e8a80df 0x3a52037c18700de 0x79647789331f42) (w 0x7942c0818700de 0x7963d4806f830e 0x723a5cd93131d 0x5e41888f9b15e6)) (q (w 0x7946d689608f53 0x61e037818711e6 0x81c101826b03bd 0xeec0b9896e83cb) (w 0x2841a382310416 0x1b34563871706ca 0x1d5c150829f0d8a 0x21b445288310a7a)))))) (q (q (q (q (q (w 0xfec39b89370976 0x15043fc86db0a22 0x1fcc53484e909c6 0x24dc25d86a50fe2) (w 0x250c4b18ded12aa 0x24644aa81870b02 0xa64601406f80de 0x3c0098f1e830f)) (q (w 0x3ae435b8e0d0746 0x14fc389420b8d7e 0xa444d74b1f95fa 0x21c44548df30612) (w 0x255c49c8909106a 0x2f143f849af928a 0x30de53e8aec9813 0x3dfc49a837703d2))) (q (q (w 0x179a6c9c53f1a27 0x1de4374844b0c22 0x36ce27483fb0d9a 0x2bf2704c10512f9) (w 0x3ae435b83a30416 0x15ac58f420b8d7e 0x3ae435f8eeb0416 0x218a105c68300de)) (q (w 0x16c43058f1f1e32 0x24bc2a98e091346 0x1bc49789331a26 0x38961058cad0d06) (w 0x3b7e14883091f19 0x288a712c53f1c49 0xbfc1838d3b09aa 0x8bc77287c51dd2)))) (q (q (q (w 0x3641fd86c5158e 0x1bec43d84e9052e 0x1e2439e8a6916a2 0x12ec4548871106a) (w 0x14f41568581128a 0x26bc63089a31272 0x16044b2868300de 0x24e46f9854112ae)) (q (w 0x23a243dc20b1c4a 0x21ee43d8a238796 0x1314263873d0485 0x3b7c4e685450fe6) (w 0x207447e829114be 0x90e1bb88591122 0xbfc182832f03b9 0x364c7548243055a))) (q (q (w 0x3a5c29f89330b02 0x2c5c1824c61995a 0x2da58bc2ad05fe 0xad45dc8cdf1632) (w 0x255c2c089ae9b27 0x5ac0b68b1718c2 0x21ec433857902ce 0x288c341806f0416)) (q (w 0x216c6a9807c90f7 0x116c31f82ad138e 0x24cc2c08d130486 0x32b443d868300de) (w 0x271c03e42438416 0x2c5e22d863f10b6 0x90e74b853f0485 0xa5c53487b51b65))))) (q (q (q (q (w 0x308c3f987f1052a 0x2c5c710895d0d42 0x26bc156853d1c26 0x204341806f0a22) (w 0x20d44b284850106 0x255c2c088a910e2 0x25146f985410976 0x21ec10582431272)) (q (w 0x1b04684420b9446 0x1a0c037820b0487 0x21ee1d08f508417 0x16644d7c45d0c11) (w 0x288e32a82231eaa 0x3db4630c45d1da9 0x49c754807f0ad6 0xad40948d14995b))) (q (q (w 0xe8c6564a239446 0x1c3439e86e09a27 0x26f64de8bec9a2b 0x36ce0bc846f0469) (w 0x15f2369c2ad0da5 0xe8c35b4e2582e6 0x3bac3468ed58ad6 0x32ba76fceb90d7e)) (q (w 0x3ae435f8eeb1daa 0x3d3e66f82289e07 0x2ad46818d3d16a9 0x3b6a5aac7bf0026) (w 0x3d4624880630242 0x32b27a9c4550921 0x32b651180111c1a 0x2c5c03d8079163d)))) (q (q (q (w 0x5e44644f5590b6 0x19041118cec9ec3 0x1a0c767806e9ed7 0x3d4c2964f6d8416) (w 0x354a5a2c129168a 0x384c5a2816d167a 0xa9c7d08f6d1eaa 0x219c341806f0416)) (q (w 0xa9c7b68f55168a 0x82c7d0868300de 0xd7445384909ea7 0x33b431f8011024e) (w 0xa9c2cd82251ed6 0x33b678f8afc914f 0x216c775856b001e 0x3d4c51186bf14f6))) (q (q (w 0x82c1538fa1114e 0xd72453c68300de 0x6142364f1f85ae 0x1ba456386eb0eee) (w 0x13a42a080a307f6 0x1fc453487b509c6 0x308c308860f0fe6 0x257471083fd0d42)) (q (w 0x20d44b28df31152 0x1ffc15c853f0976 0xfec0c282a28dd7 0x138c27485e90146) (w 0x1fcc3f88a690f6a 0x25747108c231f9e 0x20d44b28df310e2 0x1ffc15c853f0976))))))))) (q (q (q (q (q (q (q (q (w 0xb8c6a386bf0dd6 0xcec10588a71f42 0x3a64288868300de 0x357a151c20b1f42) (w 0x1fc453484e90a82 0x308c308860f0fe6 0x22a4438895d14be 0x12ec41a89651be6)) (q (w 0x1de2375c6eb0a7e 0x179c1fd844b1372 0x29a43da853d09d2 0xff461187f30fe2) (w 0x25744848a5f1c42 0x20d44b28df310e2 0x1ffc375853f0976 0x1a0c037833b0a22))) (q (q (w 0x82c7d088a70546 0xa8e1058fa11d32 0x16a2375c6bf0a29 0x37dc3b8819b078a) (w 0x3c2456083610dd2 0x28643da85c70d2a 0x1fc42a185450f56 0x24e40f4860d0fe6)) (q (w 0x224449d8f7f126a 0x1bac1518933103a 0x1ffc341806f054e 0xa8e1058fa1114e) (w 0x82c7d0853f1be9 0xa8e1518e0b0546 0xa8c1058fa11d2d 0x3bac76a8db68417)))) (q (q (q (w 0x2e72151ceb90d7e 0xf418047878f0e 0x21fc18048a78076 0x4a4079839d143e) (w 0x216c2cd88a7107a 0x26e61568b4f065e 0x14b21ccc2570731 0x13e41ea8d5f9126)) (q (w 0x52c06b4df789ee 0x3cc1cd80b706b2 0x29545ce40d78252 0xc2456d4a558afa) (w 0xc2418788ca95b7 0x254c2e488da9c17 0xab41cd8b1c9ea7 0x159c0088d30963b))) (q (q (w 0xf4c1f84d318ac6 0x654182443d887a 0x224c29349939326 0x1ea7b5c4f91eab) (w 0xebc139827b135e 0xc0c33f82af0562 0xc0e2798f290602 0x26be4eb887f1441)) (q (w 0x2432794cadb11d1 0xc4447e4f6d9f92 0x31944874f6f9176 0x24227bfc8bb11d2) (w 0xa446ec4f8d9d96 0x13e444b8d5e9bb3 0x37644ab489789ee 0x24cc48188c111de))))) (q (q (q (q (w 0x357e4148865113a 0x23a46ecc3771399 0x4227cac8bb1272 0x231c47a81790182) (w 0x1c347c68f950a7e 0x1b046a34fc38fe6 0x3f6e29f8b069f93 0x3f2474c8fc91336)) (q (w 0x32961598ca49fbb 0x357c4cd82431fb5 0x8124cdcfdd0486 0x159c43f8afd0512) (w 0x3c5c0948b45143e 0x1e469a4a1f8f8a 0x1a045a28b1700f6 0x2c5e153885b0aea))) (q (q (w 0x4a405b82231e3d 0x13cc29f87cb0e26 0x287c58b85630ace 0x1a042ba885b03ca) (w 0x3d1a0f2c049054e 0x24244ae81790622 0x14b250fc957118e 0x18347534b179c5e)) (q (w 0x357e0828d358d2a 0xd8450f8b170a96 0xf641eb80d505b6 0x6bc7a8859d00be) (w 0x79479889850366 0xa9c4f983310d02 0x90c1058fdd1336 0x9cc3f640d59c36)))) (q (q (q (w 0x13f40788f171c26 0x36ca078c4f91bee 0x152c31b86a70c6a 0xd841b9837501e2) (w 0x345453587a10fe6 0x242445488710522 0x255c41a88c711ea 0x268c27e40f19272)) (q (w 0x2e6227ecdf703cb 0x3b2a31ac97701ee 0x152c352853f1f2a 0x283c36080f109fa) (w 0x106c0f089b9194a 0x82c06a850513e6 0x13f67e186a481e3 0x13f231bc60d11e1))) (q (q (w 0xa240c782010082 0xacc00881c70d02 0x152c2b185670c6a 0x3cc43608f6b060e) (w 0x27cc5078a670d1e 0x3c410580d50a0a 0x13f63608fbc81e3 0x354078893b141e)) (q (w 0x3c654e80d58416 0x5ea4c2ca991249 0x266e33a866b04de 0x320c75b80d71a61) (w 0x82c2828ca510b6 0x11dc62f40d7855a 0x13d4292839508c2 0x100401f8ee91326)))))) (q (q (q (q (q (w 0x35c21e8f31080a 0xab45a7832d1b46 0x82c07885050d1e 0x11de79d835c81af) (w 0x141434780d50665 0x264e06b80f10416 0x3c05b82d508ed 0x4a45a285671ad6)) (q (w 0xa9c3408ca5007e 0x1e4409084769373 0x357c6704791854e 0x440c7879106c2) (w 0x37d42ce854b0ace 0x10044dc8f6b1e62 0x14c340843d080a 0x1a3c06b8993054e))) (q (q (w 0x82c28280d50486 0xc64474405381e2 0x3e5c29f8ddb1176 0x35e33f830481ab) (w 0x158c19783030d1d 0x14fc70e40f18ace 0x1f8455080f11c06 0x2de2078c20b00a6)) (q (w 0x35410586c11f92 0x3dfa06ac05301e2 0x1a943fc86db0a7e 0x2cc2078cfbf1f2e) (w 0x118400b801907b2 0x2aa441781450a56 0x1b04550869b0d32 0x158c2a580d501e2)))) (q (q (q (w 0x35610580530fc2 0xcb44d784f30d1d 0x14c3f085670ac6 0x255a078c0d50416) (w 0x3bcc29f83038b8e 0x24e43f4890e8f23 0x1fe436d87911176 0x27cc2828e1b0d4a)) (q (w 0x82c02987e10a96 0x1e4607880d51f42 0x246c46f8ad51211 0x1a943f987490a7e) (w 0x264c7b781be9327 0x386c35287f30e92 0x264c4b241bf9d32 0xc1c4c982ee9373))) (q (q (w 0x3e3c48e49939d32 0xc1c17789b91326 0x3a640df85050d1e 0xbbe55286a4837f) (w 0x3e840788791037d 0x1f842a5820b01aa 0x734102405380a6 0xebc74740d58512)) (q (w 0xfc01d84fe81e3 0x21a445086e6837f 0x175478646e7905a 0x1a223f0c7a50f23) (w 0x14c2b286bf1dc6 0x204630420b8416 0x3aa403c486980fe 0x21a643481271346))))) (q (q (q (q (w 0x23fa185c2910615 0x21fc17f48a19e66 0x264e156832f0da6 0x3c324dcc3dd0b51) (w 0x283e3d287930b9e 0x6e2532ca651205 0x93c1ab4a9984aa 0x1a52550c17b048a)) (q (w 0x29ba53ec6a514fa 0x12ec3724a6f856a 0x2d161488c00962f 0x17a25bcc4510905) (w 0x93c7774b998b12 0xacc773835706be 0x30061978b1c849f 0x24924c9cab51325))) (q (q (w 0x30044c94c5f9f02 0x31861fc8c6c9327 0x16fa636c5c70f25 0x3502641c5bb094e) (w 0x9e42dc4d418946 0x372c41342798b7e 0x9c413a85ba904f 0x20476e85249abf)) (q (w 0x440df4d6b8106 0xfc2df4da38026 0x10344bc4db3807a 0x9e41ea803e92f3) (w 0x82c2928527024e 0x3c640084dcb9346 0x372e1058dcb1562 0x16542cb898b0f95)))) (q (q (q (w 0x376e52f892e9317 0x103403e82b30d01 0x262c6e586450b72 0x372e12189a30416) (w 0x1a8a6fbc2b31bdd 0x16ea701c5e71dfa 0x270613c887f1382 0x128e251849f15fd)) (q (w 0x2f3270ec55314f9 0x187c3014bcd80be 0x12a42dc4e2f843a 0x9ac2dd4e8f894a) (w 0x117401f426b84de 0x1944111860914de 0x3a9e7a7835e84df 0x364e0b5816d1b25))) (q (q (w 0x5c2bc8dcf04f1 0x357c5374dcf9d1e 0x27046e78db3001e 0x31ac47a4d5f9d1e) (w 0x373c29f8ac09b9f 0x1fc43a487b51f1a 0x110c7df86a10fe6 0x16fc31581bb0a56)) (q (w 0x90c767854b0b72 0x372c6af812701ce 0xf546374ac18416 0x364c6d98ac11dc7) (w 0x90c6e58d5f024e 0x35da560c20b1d9e 0x31ba137c9c104de 0x364c6d98d5f88ba))))))) (q (q (q (q (q (q (w 0x38bc6f5812104de 0x3b3c560863b149a 0x82c6e58e8f0486 0x3b3c5e685a484df) (w 0x49c0b68bb91d52 0x641598ab10022 0x82c1218e8f04de 0x2ac4008426f9b96)) (q (w 0x1e415a8ea68b4b 0x9c45374ac180fe 0x37ae1d88ea69b27 0x10f2773c74915b5) (w 0x2f34778443d808e 0x2dc16a868e9dd3 0x364a777c4f509e2 0x3ba477785c110fe))) (q (q (w 0x20c323886708ee 0x372c4c581291bd6 0x164c2cb85950cfe 0x364e121820b04de) (w 0x3bbe4338e1310bd 0x262c007839b1795 0x16546e58eef0ac6 0x90c105826f0b2e)) (q (w 0x5b45604bcb9b26 0x165c2c98bcb024e 0x82c6e5826f0b2a 0x2f2e1d08d4484df) (w 0x196403d840310a5 0x372e3218d769b27 0x82c35f8eb91dd6 0x15ac2934eef84de)))) (q (q (q (w 0x9bc7778ef1824e 0x3bf632886089ddf 0x7441978acb1709 0x19463288d069e3f) (w 0x1a2a683c56914b5 0x2df41ad4f338666 0x3d3e1bb82c09e77 0x240a74dce9b1229)) (q (w 0x230449f89150f52 0x2e84136847e9edf 0xea27c0cd9b0c96 0x3e3e4df86b50ad6) (w 0x2dd27cacd9b1539 0x2792358c3a90d62 0x340c6ad899f147e 0x15ac6578afd1b6e))) (q (q (w 0x1a2c18386b10d6e 0x3e3c7ca86eb1682 0x3712358cf371f02 0xa451fc2e7147e) (w 0x3c343758edf1f1f 0x38c18881790b9e 0x3c0088afd0f4a 0xa8c78187930026)) (q (w 0x3e043588ed516aa 0x322a151cd9b1e6e 0x333405f84c508ea 0x1cf437d8a191576) (w 0x16243b0875f0526 0x1da44f283690d1a 0xc8c3de875b005e 0x36dc6ad89051e1a))))) (q (q (q (q (w 0x1e4c0078caf15fa 0x2fe1d38dd51c0e 0x2fc35b856b141d 0x2fc76a8b54817f) (w 0x3e0415182e31a8e 0x2fe5088d9b1e6e 0x2fa151c3311e49 0x354430440bf9dd6)) (q (w 0x38c7c746b19966 0x443468d0302f2 0x2bf46db8013001e 0x11fc1838289195e) (w 0x3e543758d470d16 0x284431e8a7b0ad6 0x2fc79b8eeb1b36 0x1f9477f807a817f))) (q (q (w 0x32cc35886048ed3 0x1f9667c8b2c8d63 0x1cf436d8f4f1659 0x24165a087e70fd6) (w 0x27ca4f2cfa91645 0x38c51f4a0f8a0e 0x3336659852a9917 0x2864534809717a5)) (q (w 0x397c26e40978fce 0x3c009803899f3 0x14b42cc8f429dbf 0x15a4329845b1c82) (w 0x15a42b580129c83 0x3c0e1d286b89dd7 0x3c8a05fc6bf017d 0x128e2928edd0946)))) (q (q (q (w 0x1a2a76ec2af1bdd 0xe946c64f0d8d7e 0x39661d28e589b1b 0x363477d856b0fc1) (w 0x2fc26d86871a0e 0x2d523f0c32d065e 0x15a42b58d5300f6 0xb8c5a785951caa)) (q (w 0x3d0e65980bf1dba 0x353c77586591931 0x1a1c6c64f4f87de 0x17c2958cf91ca6) (w 0x15a42b58e231e9e 0x1f846598f431caa 0x1f23f0cf0d017e 0x190c4df4e538b2a))) (q (q (w 0x26c27a7c0bf1e87 0x372a7c0c5c10b2a 0x3d3c2b4856b1d72 0x16542094f4f817e) (w 0x3e5632b8fb09f1f 0xd727d4cb750d71 0xa9c6ac8383048e 0x9dc7c089c09ab3)) (q (w 0x1acc35a856b0752 0x1afc3218a351a0e 0x1f863f080bf1e9e 0x103c2818df703c9) (w 0x79605f85651b42 0x1184293805f165d 0xeb44e04d078a4a 0x79468385931bca)))))) (q (q (q (q (q (w 0x273c6d08411081e 0x2fe05f87e10aca 0x2fa0f2cde709b5 0x3b4c4b840bf9b36) (w 0x241c4b088f31c16 0x256c30689608fc3 0x3e0605f8ee09e9f 0x3ec66a0859708ad)) (q (w 0x36ac32b8f1916a9 0x395a7e1cbcb05c6 0x268c7d84fdb91a2 0x354c03d4fdd8a4a) (w 0x388c3218d7710a6 0x39542b4856b0b4a 0x4a7c0cf811966 0x221a4bcc59512f2))) (q (q (w 0x246a7efc5690ad6 0x3e3c2e04fe198fa 0x19647c7c1cf0b76 0x3f9635e8f369fc7) (w 0x3f6a5f5cabb17d5 0x15a46bb8fdb9fc6 0x3f9e32180bf0ad6 0x1e27f4caed122d)) (q (w 0x1e27f5c5950b2e 0x1ae2194cfeb0652 0x32cc7b48fed8c86 0x3e067f38f810a4a) (w 0x3f9e1d48f951fc5 0x7446bb849f0b81 0x3f9e35c8fe7074a 0x1a127f7cbe713f9)))) (q (q (q (w 0x32fc4834ff19b3a 0x10447aa84fe9fe7 0x2f2c7e189ad1aee 0x3d567c086430aca) (w 0x15942928cb31ed1 0x3d547c086431726 0x3e546df84a29eab 0x128e2b280830822)) (q (w 0xa4c1b1831b13fd 0x87c70683569b7f 0x19ba706c2b30022 0x3e06145820704aa) (w 0x2b662e28ad912a5 0x3d542e285d11249 0x24967aa80bf1d7a 0x270c2f581410c5d))) (q (q (w 0x2a4a317caed0c1a 0x309e47a8fe1184e 0x240a75ecfe111e9 0x81a7aac5c51522) (w 0x24a2103c28b0366 0x32045e74f958b8e 0xfba640c8f3100a 0x32fc4814fc39c2e)) (q (w 0x32fe2e28957122a 0x39027f0c60b0c09 0x271e329845b138e 0x115408d898918b5) (w 0x316e2d885250a4e 0x240a3d6c7ad1cd5 0x3906460893f1eae 0x1ea735c0d309c1))))) (q (q (q (q (w 0x1a047abc5950b2e 0x17c1f68e6a9feb 0x2cc664c8b309fef 0x1a027fcca1917d5) (w 0x100c1ed4ffb8afe 0x3ffe557807a9ffb 0x400648d8f3911e9 0x35c220cc3d50831)) (q (w 0x2aba6b8cf0b0012 0x324c79d4aaf9eae 0x12447064f3b89c2 0xf144e484689eaf) (w 0x27263d4890688d3 0x245279dca6f1e75 0xd5a801c8ef1b7e 0x1ed42f48209171a))) (q (q (w 0x725c6c70b1432 0x4aa00ec1790622 0x401602f845100f2 0x38de7398e370751) (w 0x22cc471801d11d5 0x1ea63d488c4a00f 0x402648c89071286 0x401c7bc87b31ec5)) (q (w 0x375a3d9cb4112ce 0x387c6694dd7874a 0x401e19a81fe99a7 0x3a805c45b0a49) (w 0x3f7a4e3c9c71a26 0x344e2c9864d1ffe 0x2bc26e84270b71 0x19544928593132e)))) (q (q (q (w 0x3f7e2b4856b001e 0x3ffe12b8255161d 0x3d8c7ac860d0bd5 0x1f4c3ec87b51486) (w 0x3d3c3f045eb9fe2 0xcd40ff884b0bd6 0x82413482711c72 0x11dc79d8a61051e)) (q (w 0x192c05f8fe50742 0x14ac22184e10172 0x1f862e290028bd7 0x123a71cc2891d7d) (w 0x25847a788c50632 0x2cc43f088f31232 0xf641ea81b90bd6 0x50c29584610032))) (q (q (w 0x138402e80b916fa 0x249405f8e6b1fee 0x192c2b485651fca 0x7fc042827c8287) (w 0x10dc3578b5a891f 0x192c1448205091e 0x17ae6eb8ec2886f 0x3852598cf9b1189)) (q (w 0x1a343068caf0642 0x3bac57e80110f7a 0x3f9405f814316da 0x23720a1c56b0ad2) (w 0x2fee6078b7d97f6 0x241c462809715d9 0x37d4607895b1286 0x6ec0e981c71096)))))))) (q (q (q (q (q (q (q (w 0xd8476b824f03aa 0xe847068121043e 0x15ac2b4854b1fca 0x379c05f85650c96) (w 0x1f4c50c8ad8812f 0x93e6138ff103ab 0xe940e982af0609 0x25847a78ff283a7)) (q (w 0x2abc0e9824f1232 0x3f942b28857012e 0xfa403d864b017e 0x50c6f3810b124a) (w 0x17146e58792812f 0x2fc04b814396da 0x390204bc56b0ad2 0x93e3ec8a430b8a))) (q (q (w 0x2f4a6ebcff11b3a 0x1c245c68a030b5a 0x241c4628955003a 0x256c4b089431e9e) (w 0x9c41ab4b8d9bae 0x2e3417f830505aa 0xe841538ffb1fea 0x21ac7bc4b8d8172)) (q (w 0x28645218f591ec6 0x3fc46ce87d30fb2 0xf6403d486ba012 0x397c4358ed103a6) (w 0x2fc2a58fe5171a 0x138405c856510ae 0x190c2e04b8d812e 0x2fc2e28b6c97a7)))) (q (q (q (w 0x2f4c2b4856b0f26 0x3bac3df8011007e 0x2e362b58569171a 0x2da416d81af066d) (w 0x379c42b81d30fae 0x3a7c1548565017e 0xfb41f4807b1eae 0x25c2b4856b124a)) (q (w 0x2f4c3c94097971a 0x1efc008803f0b8a 0x2e341f4809716da 0x15ac2b48925017e) (w 0xd645e68460812f 0x4a46a982b50742 0x26f25b4c0171fca 0x2ac057886b1cb2))) (q (q (w 0x3c7f284e10172 0x159404b85690ad6 0xe942f540af817e 0x3c5b480ae8bd7) (w 0x3bfc2b480970ad6 0x3fe43e940af812e 0x25824decff11942 0x26f447989191c62)) (q (w 0x9f458685eb039e 0x19cc305824b0d5e 0x192c67c843117aa 0x2da405f8fe516f6) (w 0xa1c05880b50216 0xfb46f3811f00c6 0x25c0078925015e 0x2f5205ac5690ad6))))) (q (q (q (q (w 0x47c03182871ffe 0xfb46f38d5319f2 0x2bc3258b7b016a 0x25c2b4856b001e) (w 0x2be77d8097924a 0x2d60bc82911915 0x2da67698c811189 0x3cfa5c6c1d11af5)) (q (w 0x2c2a640c6850b8a 0x1f4450c898715b2 0x2d256ccff10fa6 0x250c46289071c3e) (w 0x336c56c88f312c2 0x14944d1878d1f62 0x249405780bf1fca 0x25c73880971b56))) (q (q (w 0x38b473940b5815e 0x2bc292878d016a 0x309c4b04ad9812e 0x1a4c6958bd49617) (w 0x286436d8beb0c16 0x2f9c65587d30fb6 0x32025f3cb8d09ba 0x2c2c5b48be703aa)) (q (w 0x149c3c6810b15b2 0x249405f80970a4a 0x2bc05a8e9f1fca 0x2be05780971ce2) (w 0x2d66bb8e7d0999 0x49c05f86b90742 0x93c34241d58a4e 0x1ed42a1862e849f)))) (q (q (q (w 0x255400e870b1432 0x25844a188c5120e 0x93c41888a512b6 0x11c1178e6f060e) (w 0x10ec031849102fe 0x11347ee849f00fa 0x3fec0ea84b51ad6 0x149422180bf1fca)) (q (w 0x24943818ef91dfe 0xa9c19d84e10172 0x75604b8dab015e 0x25c0ea8f690d71) (w 0x745228a9083ab 0x2d5465784cd1b6e 0x1672317c0bf024e 0x3b4418283d9032a))) (q (q (w 0x18bc7b4886b054a 0x754321864b0c92 0x138438180b90056 0x149c29280bf1fca) (w 0x7560578925012e 0x2f144c385af05d5 0x38c00e870b0e12 0x250c462890712aa)) (q (w 0xc1c127895b12c2 0x6c416f82d90172 0x383c6d584911fba 0x39b41f682a71c6a) (w 0x7543c68cdb1fca 0x2bc49280970a4a 0xbc43fd41b1817e 0x295c6bd8e73054a)))))) (q (q (q (q (q (w 0x20c7368e3715fe 0x1e3466d802b093e 0x3a7c29389250a4a 0x3b440c782de849f) (w 0xea471587d7054a 0x3a7c1278e73161a 0x1e3404080830362 0x25c292852703aa)) (q (w 0x41c43c4097815e 0x1e8c5698cae815f 0x1a1421d87d9095a 0x2d5476f803f0626) (w 0x288c65689c71dd6 0x2fc49280971ba2 0x6c62b585690a96 0x1ec0eac0cd09c1))) (q (q (w 0xa1c4318ebb00c6 0x1f845be424f8cd2 0x8845578eb10b5f 0x397c066845d00f6) (w 0x15a405f863d09c2 0x18be04b81b10ad6 0x31ea385c11f14a5 0x9c4305848f17d6)) (q (w 0x53429186091cfe 0x1cec52187b30172 0x32043e987d91432 0x18ba247c3350726) (w 0x2494788824f0d5e 0x4022291c56b012e 0x138471c80b90fc2 0x39e412c8593036e)))) (q (q (q (w 0x262403188630432 0x18f405f824f0a46 0x159449280971e22 0x3f940d883930ad6) (w 0x36fc6ad41b78d5e 0x6dc10ccb6d0d1a 0x6c405f856b0ad2 0x10ac45185ae836f)) (q (w 0x19cc19a84db086e 0x2c444ca827704da 0x2fc49280970c7a 0x15a410c81b70362) (w 0x6c60d880bf0ad6 0x288c0dbcd771cf9 0x2fc04b863d1ba2 0x1c2a10cc56b0ad2))) (q (q (w 0x218c031807b0126 0x93e7888669050e 0x2ac2f585c51edd 0x137433f85930172) (w 0x218c5ea8e7900f6 0x3c4431e898900c6 0x15ac0d883e90432 0x2fc2b28925012e)) (q (w 0x166c653848e84b3 0x9643858d1300f6 0x1abc2b280bf0c7a 0x3f9410c8393049e) (w 0x25c0d883e90126 0x272212cc56b124a 0x19fc05c80ab0bd6 0x2f5473c807b09ba))))) (q (q (q (q (w 0x18f44c4806310c6 0xfa405f88c51e22 0x3ac45be4437924a 0x1c2c3e18d130442) (w 0x96448c8943086e 0x18f405f824f0126 0x15ac2b48565012e 0xe4c49281b107d2)) (q (w 0x8863578fe50432 0x262403182870cd9 0x9664de8b7c849f 0xa240e384330409) (w 0x218c305825916b6 0xcd43858d1300f6 0x6c41f4856b0126 0x2c447f282190726))) (q (q (w 0x3c4405f8221049e 0x24e04b863d124a 0x2db4007801100b1 0x2fc2b58569012e) (w 0x24c49281b107d2 0x397c6c9841880b3 0x24942708eff0ed2 0x24e2ba8a230aca)) (q (w 0x2624031828717a9 0x17cc0c98bfa8363 0x10c40d8811f0a56 0x33c41f8fdf09ba) (w 0x15d404983e900f6 0x2fc04b8f110c7a 0x2db202cc059124a 0x25c31e8059036e)))) (q (q (q (w 0x1662b58569017e 0x25c511807f1d66 0x37942c989c08127 0x32fa0c9c07f0106) (w 0x47c03d88630c16 0x42c78884dd0362 0x64c511807f1c0a 0x25c2d8863d1e06)) (q (w 0x24c7f280590a4e 0x2da44b04093924a 0x25c5118fe5017e 0x24c02c85270216) (w 0x47c2ba807a8127 0x24c75984dd0362 0x3c442d885271c0a 0x18f4511807f124a))) (q (q (w 0x2d2049c059012e 0x316c0498981017e 0x16604b80590c7a 0x8b2049c5931115) (w 0x3ce43e840978496 0x1d3454185c0816b 0x382c5ae867d07e6 0xc6c3068e14817f)) (q (w 0x24dc49a88e91272 0x47c29f8ecc823f 0x243208fc3a1134e 0x6de48c81b18ba2) (w 0x12ec6c087c91189 0x160c7ae8d81120e 0x152c5a08ec91096 0x16460a81b70aca))))))) (q (q (q (q (q (q (w 0x3d6c7639000836f 0x1f4c3e884bb1432 0x269c72b8cab1d2e 0x47c60a81b7074a) (w 0x1642b285691fc6 0x269c7748476823f 0x5c1d08129056a 0x954357866c836f)) (q (w 0x192c04281b904fa 0x38e404b866e838f 0x7fc19a842d074a 0x73c68f81c70402) (w 0x25e558864b0512 0x2fc3ab8fef120d 0x304c75285830976 0x2fe60a864b1682))) (q (q (w 0x7641d282b11cc1 0x364c0db8097017e 0x152c02c811f1562 0x24e204bc5690aca) (w 0x2fe49b893519ea 0x3f6a08fc36919e9 0x354a0dbc5690aca 0x124425b866f08f6)) (q (w 0x4a45378a3304d2 0x23f20e3c64b0742 0x2fc18383131b5e 0x24dc487893906d2) (w 0x1a1418989088433 0x1cb450c87d91eb6 0x47a110c97b0f1e 0x244447f89450626)))) (q (q (q (w 0xfcc33c82211282 0x14fc650411f9a3e 0x280c4bd8e968443 0x47c110422d8fa2) (w 0x14fc4b0411f8c96 0x71c10c811f0443 0x6dc5588d930556 0x15942a580971b5a)) (q (w 0x3eb449c409780b2 0xfec362411f921e 0x71e2e28e94836f 0x38cc04b8219970e) (w 0x88449b424b80b2 0x164719824b049f 0x24541498fc48497 0x171412cc7d311de))) (q (q (w 0x1bc6d68b870976 0x1642b280970496 0x36b47af89670d0a 0x92c037864b0d7a) (w 0xa1e04b856500b2 0xd0a19ac53f12b9 0x19ec57783938426 0xa8414f81b68833)) (q (w 0x2b1c20c875709d2 0x151455d86150c26 0x1f4450c87371406 0x22ea0dbc3690fa6) (w 0x6dc21bc685064e 0x37f4499890f1272 0x20744488859126a 0x25bc07088c6836f))))) (q (q (q (q (w 0x28c12d891b053e 0x12ec2c487570a7e 0x2ff419a89f5144e 0x280c3d18e9918b2) (w 0x1f4c3e887d9045a 0x123e57588c0866b 0x6dc19a84b78b8a 0x92c037854b050e)) (q (w 0x6de04b856500b2 0x2d041b186c91179 0x1af46d68f5f11d6 0x16449789110c96) (w 0x92c03781b71d2e 0x25e2b28059012e 0x170423f842b1555 0x1afc13b826d0d12))) (q (q (w 0x192c04b820b1742 0x2a9a04bc56900b2 0x1af460b41b78626 0x180c1388a868497) (w 0xda419287e30c16 0x16449c890f11a6 0x164c45786551446 0x7644b442878496)) (q (w 0x8b434283130b76 0x15942a58059050e 0x92c2c988af0caa 0x93c04b8a4d07e6) (w 0x8b602c80970496 0x1bc10c824b012d 0x159404b8a23045a 0x15a44e0422d80b2)))) (q (q (q (w 0x16410585930ad6 0xcd62c98650850f 0x2e82291c0330ded 0x25e04b822d050e) (w 0x25c2b4856b0285 0x50c6e5820a8287 0x1642b4856b012e 0x170c1ea8524812f)) (q (w 0xd9436541438b2a 0xa1e3a38b30845b 0x26a22b2c0971671 0x3dc22b4c0970c96) (w 0x1f4450c8f5b1d8e 0x3fc4127456b8fa6 0x2f2c1d281930ad6 0x15a427280971a8a))) (q (q (w 0x1645c3456b80b2 0x15ac2b481c70ad6 0x71e02c8569049e 0x71c49f864b1725) (w 0x17141d080971796 0x13e4204850e8ad7 0x50c68389eb0b5f 0x192c5c982770106)) (q (w 0x71c2b585691d2e 0x8620a1c059012e 0xda463341c780b2 0x15a40a181c684ef) (w 0x15ae39b82768287 0x50c04b8193038d 0x15a412741438ad2 0x26fa0a1c14300b2)))))) (q (q (w 0x50c1058659012e 0xf8c494414380b2 0x26dc4da887a8327 0x1064397456980b2) (w 0x8e479681c3050a 0x2a9c56a8f3906c6 0x261c36d8569121e 0x1f443ed873b0e6e)) (q (w 0x23a434282910fa6 0x37f447e83131b5a 0x16440e88591266 0x26d43c94419812e) (w 0x17142b4c6bd1daa 0x17ae04b81430aca 0x36b418982590d09 0x17ce20c85c50976)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,92367500042293),(1,139650057699387),(3,15089733908562725355524),(4,139101912670389),(5,1062978720179380399),(6,7932955736791659724959),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,963876983758012502),(14,1261055728110739476),(19,1387139475112747028),(20,9408713264989821378611),(21,14362566807),(22,129208120033446),(23,106663500726279),(26,51509674140279809521437292802819096580),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(34,145140367032329),(35,1376393),(36,1638537),(40,15089778950057228369924),(41,1144051209986597076),(42,107214464581781),(43,855785096552456355),(44,17114554581),(45,210470662604424519479910858758),(49,13691617436),(54,14499546182396724600850),(55,8486488679886760657016),(56,14942214005766452543494),(57,1396163716932083737),(58,1585336893124976672),(59,1369127825113989160),(60,106663500832914),(61,106664373272722),(62,113812473921682),(66,12080996517),(67,8781713157805590405283),(72,139104060137653),(73,8781708652005261951134),(74,11476992165),(75,17114587355),(80,1270064574820999191),(84,127242468005662085500534803),(87,10330428900450144231432),(89,15167840403),(90,1697910941091848245),(95,76171477274741064618967096),(97,25692219556204164505796614),(98,10182981046451145187346),(99,10182981059645553156114),(100,10182981059645553180693),(105,98966516703378),(106,828762948495548552),(107,1022421581300023446),(109,175925887434781),(110,126039298403474342844784690),(115,8634080632029593223327),(116,10256632915856673923090),(117,10256777031044749778962),(118,1878034033922162714),(120,76774390441858018972123294),(123,100066162565266),(124,117658348609682),(125,117659959222418),(126,122609909285015),(130,25569517662),(134,65798368007487139863547262943834980356),(135,15121510078609214046209153087049875460),(143,9298122900030587584596),(153,21104029882855727572451231075473080324),(157,1039908021006430444536213848068),(161,17114554543),(170,210015244001311),(173,115463853326510728799469599),(174,15827729771202034745366),(184,12544168821175362166809),(186,819753550150434983),(189,97318457409704),(190,1319068),(195,4685914399168258334775),(198,806241101665296520),(201,1117002666804420677),(206,1342132618984276011),(207,11363446580124630491171),(209,12629004730224578821920678820347691012),(210,1914088669464338473),(213,1541591888941272553707278082113540),(216,109963646017594),(218,94569275629730),(219,1396182408898207782),(220,98967590576290),(222,170427993628707),(223,999917327796682898),(226,10847144907794660253730),(227,1148556458881409145),(233,1148518522038804630),(234,117111142981779),(237,819750800968704162),(238,1035923583082487970),(239,1035927981531652258),(242,1053962723825197210),(244,210015244632151),(259,828761848849703048),(261,136904634491092),(267,1342130966160039973),(268,138553901875321),(272,138555109081173),(278,118779765956988535008526340),(282,479133192635847967051101789558443071291396),(283,1148521271623344298),(284,11807303346649225904173),(286,1058467972921122988),(288,1441211807900737568),(289,16980582587),(293,17114833131),(295,138555109834872),(296,1153052360450621608),(300,113949892610835476743241810),(303,1441184869865873447),(309,127008761061551),(311,1144051209248342203),(315,11585555197811786997810),(316,1040455772562571422),(321,1441220603993759785),(322,1369121227842879528),(323,15348808028010471448631),(326,114912791199944),(337,1121499123700572329),(347,140204713124055),(351,102761830983068566870712357),(372,1711436585125765173),(375,20871897182),(379,71939609680754869964038323),(385,138553901154377),(389,11363577188362450542617),(390,1396182408629755926),(399,927837192025522297),(404,571992983282154454622022131858),(410,129208119845033),(421,93096659623816177224425522),(437,1121523315708190921),(440,208915598368813),(446,208915598319661),(447,25636626463),(452,139101912670395),(457,11585037196439035723811),(458,122060489261253),(460,1135037410910306460),(469,139650796044470),(470,1121514519010992287),(474,16980475965),(481,1540282755446251587),(482,1459212463790161989),(483,30830375736082308503060484),(484,94569275646117),(485,138550545391668),(486,126034132625999394608021571),(498,6826119565521689288866),(499,11953868503918762827842),(503,112163609419970),(504,7969948313477736579208),(507,1540282755446284355),(510,572013783364026447),(511,7748727318113949533057877208006722),(517,1148544913002389558),(521,963883583378350274),(522,1035941177416278210),(523,1035945575865450695),(524,42374274394699377022105544475946967124),(539,206722414092372),(542,8375794703545371508904),(544,4685896366076239192089),(555,1148538315395580050),(556,932356736383549611),(559,119860459299015),(564,3320792278522405650501),(566,7343049350197241128486661276581930),(567,193520355352608),(571,846779546229661850),(575,1153052360316616880),(580,12988048106798344429600),(581,1720568580225490976),(582,569483248557709473859642834972),(583,206723622051942),(584,112162871140533),(586,125732343947000001010942022),(588,963885232645791938),(590,1153051260670771376),(593,5172593874693108241112054520823966),(597,8781650092566125297735),(599,878304192523108507),(600,1513254010252525640),(603,25234817145),(604,100067571908759),(614,1117005968963780728),(625,1540300897388240918),(627,98966986522773),(638,1157564758922084437),(650,140754199945385),(657,193134968324319696343904960528),(660,120410080796831),(684,1017920730653180084),(690,140204712976603),(692,631425893080136758926597537894),(693,15385584476995954630706),(696,139652943790294),(698,15772065955),(707,1751954682080706564),(710,11806880046219618902071),(711,1896074272699867186),(722,127007418769566),(727,74961924211786391649575062),(728,129207516225731),(734,3468379744108913549337),(752,10256777031044749778965),(754,10182981046451346538517),(757,1148557007898763385),(761,347130055841377296565236469026822424289335),(764,1765455589385273416),(765,72241988714110318246510746),(784,139104127639708),(785,1148557009912447166),(794,65289927264465262073856146),(795,1053941277240696884),(796,14905469169396917846062),(824,9445804952206936875181),(830,237501088940082),(838,927840490963058740),(856,1071985917353828522),(866,14351864145614343290884),(867,572008835561603094),(869,14499483139698522718212),(870,14647012050793696116740),(871,14794586003383372529668),(872,14794631044877875544068),(873,9187320822454331687062),(874,1387141674270367780),(875,13135041128572939681828),(876,18790940677),(877,3547457),(878,15384854805890759827492),(880,6247675430039044540199953204641796),(881,9777116656828877504516),(882,12617996332616565317657),(883,579387977797812130688010534940),(884,14610163604140780027908),(885,140204444131497),(886,14942204997467551956996),(887,127243058445614023782727747),(888,14351918195407746891782),(889,28685404098480700806685067267793215569804396724230),(890,14610172612439680614406),(892,227055728476210),(893,231453774987314),(895,3252501),(897,118211795820740),(898,3252503),(902,3449113),(903,100063678734341),(904,3547417),(905,954876382378442836),(906,3219739),(909,235302065684530),(910,210474893807931214330339803142),(911,117661972275286),(913,3481897),(914,3186987),(916,14631469181),(918,3514711),(920,3285297),(922,3547451),(923,3416379),(925,3416373),(926,3449141),(929,3547445),(930,8781690577125961555993),(932,3449143),(933,140754603188405),(934,3547447),(935,3383611),(936,3416411),(939,229254751731762),(941,106663500726277),(947,210560503709728),(949,846779546430898324),(950,14698537114),(952,3252549),(953,3187015),(954,8523413693230766112934),(955,3187019),(958,873800593164091450),(959,207266330902557),(961,75262569062031781549850772),(963,38387342839918694645800982),(964,3449173),(965,4464503924089967542294),(966,128656686538949),(968,927837192025522249),(969,1035941175671111782),(971,106663500726296),(973,188022595969046),(977,3514721),(978,927851486079336520),(980,9150125540347937742868),(981,3449189),(982,56221729135171342276321428),(986,3416427),(988,3481963),(990,1053948976305422442),(991,113261375971486),(992,1144020968852832382),(994,1135013769598091388),(995,873798394140835894),(997,954869784503271508),(998,1040449724510290088),(999,3800299527601094262825),(1002,3449209),(1003,851282594758877330),(1006,8781708649257691111597),(1007,1053968769662468258),(1009,563016481123041336),(1010,6491133700454500367552201334603796),(1012,96721887808381444122173465),(1014,986391685037899923),(1015,169328750534697),(1021,6789217068525479542932),(1022,8120664089),(1023,15705358435),(1024,9335011874682304741522),(1025,959367887847751827),(1026,94909827262577444943003674),(1027,9187446939738250166418),(1029,119860593516741),(1031,130305551278274),(1032,175925887434777),(1033,1878054926387961875),(1035,8191264202515270484093),(1036,66196547779148995651354771),(1037,11363577187812560371741),(1039,13356519129057466269770),(1041,1724175665335251888982071854546948),(1043,69823804938916539466498194),(1045,1139541013624758459),(1047,16980484252),(1049,544989436484976690),(1051,8781713157805590323373),(1053,15237262836703147900950),(1054,968378385838825619),(1055,15168086163),(1057,981884780365406231),(1059,12214280233),(1061,12215189561),(1063,103366442524835),(1065,130857387475139),(1067,122609909031058),(1069,15772180658),(1071,9371950409822120460434),(1075,139652943757487),(1076,8670969634170040967327),(1079,1121500773102297254),(1081,1144042956669296749),(1083,128657491206250),(1085,9408794353975390855252),(1087,113262516822174),(1089,9150409311109021220904),(1091,8781690634858308944030),(1093,8781690634857973399710),(1095,127008827916394),(1097,12215083159),(1099,69521425968616984666505398),(1101,981897980142665818),(1103,102266125508775),(1104,963886880704323638),(1105,1148547113099509926),(1107,7158165463548002844818),(1109,1116992771199557683),(1111,127008761045161),(1128,13423149177),(1154,115157047326842945460961316),(1203,100067638714425),(1205,1040440377856123049),(1206,563009330740633622),(1208,37782916629923850497703956),(1209,14462598659850004201478),(1210,1582191371073917402547305542893572),(1211,972895730032459922),(1212,8523382158137434161310),(1213,1540282755446382662),(1214,208915598770229),(1215,140202431078602),(1216,140203504918735),(1217,1148557009912447198),(1218,126457260343368),(1219,3383607),(1220,15906726044),(1221,1135034114925822098),(1222,71335294326897291684176051),(1223,17114833132),(1224,1071985916682657955),(1225,9187406393047214530718),(1227,15772475570),(1228,215427258723184499366816006163),(1229,1153051260938977448),(1230,1139541563380875466),(1231,11437373169657520209945),(1232,2924853),(1233,122060489056403),(1234,8080520683831013138586),(1237,117111143170203),(1238,1148548761293119647),(1239,9187406390848056967318),(1240,1004422027338637506),(1241,140754602934479),(1242,140204712902863),(1243,140204712902846),(1244,1603389776487792676),(1245,25637412991),(1247,140204444598494),(1248,1040455772562514078),(1249,1630371791967707210),(1250,129208120066218),(1253,1342104578082299938),(1254,1724911646323154969),(1255,1121518367436087446),(1256,1017936125225369795),(1257,435579043755310817428385038501224976179218),(1258,1121523315238314134),(1259,1121496924677259414),(1260,112161730027669),(1261,968391031363518614),(1262,1040455773166575782),(1263,1396163716932059161),(1264,3137879),(1265,1040449725718405270),(1266,562997786136993817),(1267,1387210943570026501),(1268,14027415752),(1269,1148538315932745878),(1270,3383679),(1271,3137913),(1272,1071985919098699932),(1273,136903694655657),(1274,3416405),(1275,824258248953872534),(1276,25703686200),(1277,1071985916481134748),(1278,27918278712),(1279,64382531563124441716531250),(1280,1058467972921188506),(1281,3383639),(1282,25569517678),(1283,27649843256),(1284,125736255201705019327307826),(1285,25636626523),(1286,2548021),(1287,1121513418693976233),(1288,140754200223957),(1289,136903694672053),(1290,136903627808952),(1291,14130588799418749042713),(1292,3416445),(1293,140754603008190),(1294,118761551667395),(1295,76170960747876112453828668),(1296,1121500773102297238),(1298,140754199961781),(1300,27717001310),(1301,25301082206),(1302,69827109306424),(1303,20737679454),(1304,136903493492920),(1305,855787295844245658),(1306,17114800344),(1307,69823546725023656029962390),(1308,25636626511),(1309,1144036913717887150),(1310,207261968826400),(1311,37780998146020537098567702),(1312,1121514519010910377),(1313,3514649),(1315,3416421),(1316,28723585080),(1317,11843079942089057124372),(1318,15772475590),(1319,1144036913717919918),(1320,777511577262185825677240156188),(1322,4685954936513512472608),(1323,1040432131384615062),(1324,1071983720075550921),(1325,1153061707843354831),(1326,1153061707843297487),(1327,25636626519),(1328,1148521271623344282),(1329,1071983720075288745),(1330,126457260458038),(1331,136903694672041),(1332,3449175),(1333,382838957232504857),(1334,1071986469458731210),(1336,8523364145387386757278),(1337,1724930340168548422),(1338,572013783364026441),(1339,1035941177416278213),(1340,123876739791962463359845468934518691905540),(1341,140204444573918),(1342,572025879401316412),(1343,130857656180934),(1344,188421),(1346,93700532710768609281368114),(1348,1071983720075149383),(1349,129208119943349),(1350,127008761372879),(1351,6789226075724801400982),(1352,25233924151),(1353,25233924149),(1354,1071983720075485385),(1355,1153061706232570032),(1356,130304208838818),(1357,13423149159),(1358,15436677288),(1359,9372067505057135509588),(1360,7010605019008362463400),(1361,126458468302938),(1362,3137847),(1363,1396148323836420134),(1364,112712626946228),(1365,1153048512159940783),(1366,71939757146614470708412578),(1369,8523224525002375504008),(1370,113261375897751),(1371,136355481845859),(1372,945824577319972430578425397254),(1373,208915598770235),(1374,11363577188362316300313),(1375,9408879931715770310831),(1376,70729318639943150436868250),(1377,117659019305046),(1378,206716306628633),(1379,14315015698961427202052),(1380,1396182408629633046),(1381,69823804871354847736512678),(1382,1387175209643450404),(1383,7047484994707095077000),(1384,1441184320042999840),(1385,193520355377177),(1386,1396172513293557801),(1387,11363460092572981239833),(1389,170427993726998),(1390,11363464596172743024660),(1391,12214280245),(1392,1139534964834451639),(1393,11363757330148522106900),(1394,15167824019),(1395,93090424309049696622772249),(1396,136903627710648),(1397,25233924121),(1398,208915598762044),(1399,14351958748145626693636),(1400,138549740404839),(1401,2547993),(1402,16980582584),(1403,1261048030589820948),(1404,25234448505),(1405,127006882062499),(1406,1135020367473262716),(1407,1071983718196240547),(1408,1396148323836420118),(1409,69827109437496),(1410,1396146674501853222),(1411,138551887888487),(1412,1261054628464893974),(1415,959370086870974611),(1417,767592345487607844760214749240),(1418,623959260116193408751896010802),(1419,12617996332616766644249),(1420,1135011022027194517),(1421,2892119),(1422,842274297670394025),(1423,1135023668155760798),(1424,28186763351),(1425,1441220604195168281),(1426,1387141124581662740),(1427,767592345487607775483398602793),(1428,1878095056884686898),(1429,1071983720075174051),(1430,11806753976772442693684),(1431,102265051635863),(1433,837761893560393765),(1434,64079783865098548814463026),(1435,140754603008222),(1436,140204712976606),(1437,23019380823),(1438,71032767728592055201939643),(1439,122060220710935),(1440,102266796671027),(1441,1040453574143418569),(1442,1724932538856038453),(1443,1076469725167837367),(1444,229256563884091),(1445,136903627808916),(1446,16980582616),(1447,15168135351),(1448,231452701007907),(1449,572025879401316411),(1450,9408767321931125080118),(1451,11363464597822077575204),(1452,66524480471071),(1455,139104127262869),(1456,8043757814362546061384),(1457,8707827083075684679856),(1458,126458467663945),(1459,999917328065355935),(1461,8191327264457543295155),(1463,851282596235452572),(1464,140754602647727),(1465,210015244443679),(1466,122060489089183),(1467,1121522764475736245),(1468,8707849605472270713027),(1469,128657827389637),(1471,1144020970262388862),(1472,139649252049017),(1473,1414163272303042586),(1474,8523251547150365376681),(1475,126458065264724),(1476,932355637073445000),(1477,981901272838471763),(1478,9408879922918737764521),(1479,13909097250749998612488),(1480,15200369335909667225608),(1481,1148548761561784510),(1482,8670771448846790983843),(1483,828755249295925287),(1484,13355938164705535516714),(1485,1058450378654703779),(1486,1720444883825385566),(1487,1071983720075436227),(1489,139652607492221),(1490,12618969113984703586329),(1491,11363865418738669363250),(1492,11437233557518980358191),(1493,28412966809694825110355993),(1494,46733204037657),(1495,1540282755714834502),(1496,1540300897656692806),(1497,11437481256048577101871),(1498,1067481766225600674),(1499,117660563202194),(1500,1004406083547447455),(1501,116561655308372),(1502,15532428756830967447588),(1503,572023680512221240),(1504,14647093112288856678418),(1505,210562785607712),(1507,8523224523902394065032),(1508,140752455327920),(1509,1148544913472184495),(1510,138552223965364),(1511,175925887410201),(1512,1053942376752324662),(1513,140203236311206),(1514,8781713147908308115632),(1515,126458199482454),(1516,1441220604195176496),(1517,1396146124611797030),(1518,14228103185),(1519,9408807860376494784662),(1520,136354072600696),(1521,8707921659766834151599),(1522,139652608213087),(1524,11363577186163293044765),(1526,15168102547),(1527,115158154280077014048628786),(1528,139654621102206),(1529,981902378591313972),(1530,119858042708058),(1531,117659019452502),(1532,1121526613773295805),(1534,23623090193),(1535,140754200207561),(1536,1121499123834806441),(1537,572011035054719026),(1538,27918327902),(1539,3456766605433942604918653509387010017104887814),(1540,14131205879983705538667),(1541,1703910586891928834940339568640004),(1542,136354072313897),(1543,15436415097),(1544,1878054926186668085),(1547,17181941995),(1548,1022421581367271574),(1549,572025879535648827),(1550,136351522816052),(1551,1148547113099649225),(1552,4685968444563615531058),(1553,4685954936513512489010),(1554,139653412798505),(1556,3137857),(1557,572004985458827289),(1558,15121652085187000624538223610226065412),(1559,11363460092572981411860),(1560,1878054926790713394),(1561,1878059874593038386),(1562,14647124667723489001476),(1563,210564866203708),(1564,1121514519010205719),(1565,119860995883048),(1566,572017629775437850),(1567,14351949740946371952644),(1568,170978017976361),(1569,116559507824724),(1570,1769961385753706500),(1571,66526762172433),(1572,138555109474428),(1573,14020939695025690132525),(1574,11363577187812761837597),(1575,127248593063336578107744306),(1576,1825538196356770724629394328084501),(1577,756652569845366807),(1578,175925887434783),(1579,1387201049911582773),(1581,1071985918830403743),(1582,14463967798668220964870),(1583,9371999958214516793416),(1584,31133308234820811101757493),(1585,210473382429295761660389146628),(1586,175925820301337),(1588,136355146301539),(1589,170427993727014),(1590,1035941175671111753),(1591,14698496159),(1592,1144031967324389459),(1593,103372529342764646612525138),(1594,1441250840832049204),(1595,117661368910023),(1596,128654940856372),(1598,172627285418010),(1599,9187478468235586347188),(1600,206723622535289),(1601,127008761307302),(1602,10182981049200192692242),(1603,1540282755445907475),(1604,1441220603993825328),(1606,16643334161),(1607,117111142981787),(1608,9150639029325103300719),(1609,12080865429),(1610,954855483939135528),(1611,3121463),(1612,8781690634857772146863),(1613,1071983720075288751),(1614,1121514519010902171),(1615,1022439721631121555),(1616,138549740404857),(1617,130857387614403),(1618,15772115107),(1619,15772082339),(1620,963886879764799528),(1623,113261375897624),(1624,118761551462555),(1625,13624737989),(1626,118761551651016),(1627,968380583385489559),(1628,175925082005529),(1629,109963242799145),(1630,83419239239165634297397269),(1632,2810137),(1633,12654718653737749102600),(1634,69521462848593782441025686),(1635,129208120262822),(1636,126455917781044),(1637,118211795853513),(1638,120409946628250),(1639,9187518980837935972488),(1640,9408979010355669139508),(1641,136351657132089),(1642,98964167139380),(1643,229253677752355),(1644,8634112153374935605300),(1645,999917329072120009),(1646,71637488735172821102379162),(1647,855786745484386458),(1648,139653413142654),(1649,1143983580423577623),(1650,1135020367473262677),(1651,120410080764061),(1652,1121514518205604009),(1653,93701048998870216314601510),(1654,623985860469203586259847725202),(1655,138554371817629),(1656,175930249486361),(1657,9187446939738250322099),(1659,210015244476503),(1660,986407079945781434),(1661,66526829314104),(1662,1540300897656692758),(1663,3121473),(1664,8523413684433464918178),(1665,927841590474686518),(1666,1004406083547381919),(1668,17181941947),(1669,1058472921193439433),(1670,176480005750844),(1671,115463853326510728799469615),(1672,117572721930475793989894150),(1674,1042371205408526861721361580036),(1675,1144045709810909342),(1676,136903627808964),(1677,8670825501388973662362),(1678,8120606749),(1679,1071983718196175017),(1680,1139513522209980564),(1681,69520023853916902279889046),(1682,122060488827027),(1683,1153061708312830135),(1684,120410952949907),(1686,130857722060849),(1687,210015244607591),(1688,1004423127924138158),(1689,1878086260791664695),(1690,14020660531782445146172),(1691,188022595969094),(1692,1540287703517159497),(1693,1387139475112828948),(1694,106665178718262),(1695,918837140670292132),(1696,127008761307339),(1697,210560503709744),(1699,140754199961769),(1700,837769594638147638),(1701,7896134315035445149847),(1702,572011034853433394),(1703,124808261599429),(1704,130307363242181),(1705,120410080764051),(1706,963880284776161431),(1707,1148540514955804839),(1708,7527113854721228750996),(1709,927843789497942074),(1710,8707921669112951423148),(1711,129207314702495),(1712,100066162565269),(1713,131406539481295),(1714,9335124487216131555484),(1715,563009331009093657),(1716,1067454278904684692),(1717,122060489220291),(1718,130306423758996),(1719,9445881496906518421662),(1720,9334971335138765807764),(1721,103915929772194),(1722,1139541563380678826),(1723,1071983718733037726),(1724,14094456525172545388631),(1725,1148544912465666214),(1726,127007486189734),(1727,2089298664070889265111775794298884),(1728,4464553466435654320178),(1729,1724911646591606810),(1730,31133455840301347552960562),(1731,17114833083),(1732,138553096585302),(1733,145655974592827369775372087065332959723524),(1734,1153061707843035311),(1735,117655865049145),(1736,572007184482107417),(1738,17181941941),(1739,6936804533563976655011),(1740,1148544913472151727),(1741,140204444393673),(1742,12214804537),(1743,1121513418693992617),(1744,1121518367436087494),(1745,8191322755908301471890),(1746,8523224525002509721750),(1747,77078356169948674997543032),(1748,71939794188730202393526444),(1749,1148548761762881719),(1750,17114833077),(1752,127008827957394),(1753,1040455771756970130),(1754,69823657405488098287272086),(1755,963883581633183830),(1756,8523364145386782736542),(1757,1040435979809628329),(1758,131407142961303),(1760,131406606360702),(1761,1144027566728003710),(1762,1441220603993825312),(1763,8523418197381021769911),(1764,8781690634858913095846),(1765,1148544912398336158),(1766,9408807860375689478291),(1767,11438116331770387816486),(1769,8523301092793580413097),(1770,1148531167764930743),(1772,1724947380451057689),(1773,1720492719627821140),(1774,1040456320707346486),(1775,9408879927317589729454),(1776,1071983719337238694),(1777,1022418282630906004),(1778,1148547113099706558),(1779,128657558904986),(1780,842270998262964375),(1781,5152311451789907329214400867582106),(1782,1144050659156230239),(1783,15503605923),(1784,1035945570563047519),(1785,1144052858179518559),(1786,138553901514876),(1787,15503679651),(1788,1121499673456353443),(1789,963886880972759098),(1791,1441278337079476326),(1792,1414199006430928922),(1793,4685968450062046216266),(1794,102265185853589),(1795,1148531167496429731),(1796,572025879401316405),(1799,999919527021469868),(1800,4686035996356653686809),(1801,986391134409572499),(1803,138552223965370),(1804,139653412798537),(1805,139653413404798),(1806,572025879401259068),(1807,136351656124469),(1808,9298212981914779746415),(1809,963883583378350277),(1810,193520355377183),(1811,837768498012176421),(1812,76170148892979588765204635),(1813,1053953926456688786),(1814,113812272791734),(1815,1071985919098577069),(1818,8634076146023091626146),(1821,7158196988744320671892),(1822,963872578731434007),(1823,824258248953856148),(1825,1135024768069632083),(1826,1144016572014461054),(1827,113262516879511),(1828,1017932277471527099),(1829,75263712913305982071062686),(1830,1860115304401256575),(1831,8707921672961711890605),(1832,1441290431707381884),(1833,1040456322385199250),(1834,122060489162949),(1837,122608030015637),(1838,210560503709721),(1841,960756323050346804231322861572),(1842,7969961822627082551445),(1843,1724911646591565866),(1844,4685896366076507537434),(1846,131407344656581),(1850,138553901154425),(1851,986394981894971547),(1853,68310876628332994337489059),(1854,1035941175671111801),(1856,106663500767381),(1857,846777347407683748),(1858,14094456499880825438302),(1859,1144013269855313977),(1860,963872583362273338),(1861,138552693702714),(1862,106663500800151),(1863,127008761438415),(1864,11807051242935554474090),(1865,102266662002749),(1866,138553900974165),(1867,138552828133462),(1869,11364230279586041364582),(1870,113811936993429),(1871,1053962722549907605),(1872,8523251547150365376687),(1873,126456320819258),(1875,70729171052474814881349786),(1876,1058450378587398298),(1877,15435874337),(1878,38387342839918694645801010),(1879,8634112146777865838632),(1881,8191340774156578275486),(1882,71335294344902343807885467),(1883,9371950410921632088210),(1884,140204444180655),(1885,129758144454851),(1886,11585690287662357774362),(1888,954862088324022309),(1890,1053944575775580218),(1891,138554169589859),(1893,116560447381558),(1895,15168135349),(1896,15168102581),(1897,1116991672023973949),(1898,1153061707037761695),(1900,126946509272461351865221173),(1901,70729097265500169176367258),(1902,15503646883),(1904,1117010369627881668),(1905,120409879503007),(1906,999919526887252140),(1907,231450889068566),(1910,116561655341128),(1911,136903896236219),(1912,140202430914719),(1913,138552693817416),(1914,21103746045493684438857653879073456132),(1915,1414199006430928938),(1916,117111143178397),(1917,999919528095285428),(1918,8671010170415783207082),(1919,117111143178387),(1920,11275280441),(1922,1441182670641168413),(1923,2576175533388375817046445634142212),(1924,25502392365),(1925,139104060276917),(1926,17114800312),(1927,1062966623806767305),(1929,9150512907099087233144),(1930,21542985822),(1931,8670956121172135600275),(1932,122060489056415),(1933,175925887311897),(1934,1058448728917385385),(1935,9187519004478375608489),(1936,1071985918628880557),(1937,8633995072433504403602),(1938,842274297536159913),(1939,125736255201705019327307829),(1940,11437936187782608642070),(1941,963880279943667784),(1942,1441218405171896368),(1943,172633727918133),(1944,128658297020563),(1945,1153058406019793064),(1946,1053962723623387284),(1947,140754468692181),(1948,1860040527677186101),(1950,846779545692692634),(1952,9335110967619613073595),(1953,140204444541150),(1954,1053962722549858453),(1955,4685954936511230574624),(1956,986405429940093114),(1957,1058467972920918175),(1958,96723363692056064200998937),(1959,1135043461243666541),(1960,70730241040197231972810914),(1961,128658296864874),(1962,206723622551673),(1965,14020660531782445645949),(1966,117661167321174),(1967,1153061708312797359),(1968,17046683681),(1969,84634105495907575980818452),(1970,93700901641122298884218921),(1971,140204713009374),(1973,999919528296767670),(1974,900822192135774280),(1977,846777347407716521),(1978,76473339803783100890833077),(1979,77076917134742696456732758),(1981,93700385060188855241990194),(1982,77078356169948671977439352),(1983,1441268441474826324),(1984,8781587028974920605832),(1985,9371999958213174616116),(1986,8486502193434690511048),(1987,107214598815895),(1988,9187537021075908370600),(1989,109963646402618),(1990,138552693669942),(1991,71939609626716073086017705),(1992,815249400968618132),(1993,58639691468378040452792471),(1994,136352864600167),(1995,1135023666813632636),(1996,1035932929870848162),(1997,1396163717200535577),(1998,109963645870138),(1999,3568263526443506216376050355430193412438188050),(2000,16980582581),(2001,102265856516154),(2002,210560436576281),(2003,139651399876734),(2004,1148548761763143839),(2005,4612077864034320703513),(2007,860290893458129044),(2009,21542985815),(2010,572004985391718425),(2011,9371909876325022335035),(2012,12080062519),(2013,11437945212580626333755),(2014,139654889193557),(2015,139654889898110),(2016,14351972229807048187922),(2017,9298059841390004117690),(2019,1441261844001521723),(2020,139104932520105),(2021,11584825526706189279251),(2022,128658296479850),(2023,1720444883825385559),(2024,139653412798585),(2025,175925887434769),(2026,140202431144138),(2027,14698406047),(2028,1135024768069312595),(2032,1071985917487825005),(2035,42373970151125263975324852650524352670),(2036,14020579440595034406970),(2037,127008828022930),(2038,140203236507838),(2040,25234423929),(2046,8523413686633763471555),(2050,66196252703304158041825426),(2051,74960116241694540401262756),(2053,129207516225743)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2454614 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36b44b38b411b01 0x17ac2f989030b12 0x15945eb85650832 0x3df220cc5651f9a) (w 0x106403786bd1daa 0x15940a1809700b2 0x91e12382288833 0x36b466882591525)) (q (w 0x16449985690976 0x1c4a12cc143012e 0x15a64db89b5074e 0x2a4a2f5c39f136d) (w 0x26dc1d38d5b016a 0x12ec2f58dad19a2 0x16404b81430ad2 0x15944da82590b12))) (q (q (w 0x1ef205ac419012e 0xe9c7038dd5001e 0x3dda12cc9b7136a 0x96405a89b7136a) (w 0x369c20c8143012e 0x35ea05ac0970832 0x247c4d184570396 0x21ec2e985d111a6)) (q (w 0x25c32186b900b2 0x24243a288c684b3 0x2d412c853f0c86 0x96602c80b51d2e) (w 0x190c35c8fa90751 0x9660a1809704b2 0x9640e3c0b5038d 0x19247788b5484b3)))) (q (q (q (w 0xb8c0a180971b56 0x1ff445d43a984b2 0x16449c890f06d2 0x25fa20cc0b50752) (w 0x1ae41d38b8d1fce 0x1ae41d38afd1942 0x9640a180970c86 0x1fea12cc0b50752)) (q (w 0x14fc12c43a98b2e 0x23120e3c1c70832 0x71c12742598622 0x3d9c05ac059016a) (w 0x18f435c41c7812e 0x115e04b80b50833 0x1640e38143163d 0x2d44c084570746))) (q (q (w 0x164c1d3888688af 0x22ea2b2cde50c9a 0x16ea2b4c8e918ca 0x6440ed45eb913e) (w 0x261c0db8f8c83b7 0x6ec7458ff10fa2 0x2d432685930b76 0x86402c81c708ae)) (q (w 0x39f20dbc059038e 0x6dc2b28419074e 0x6de04b8143016a 0x164c4e287dd0bd5) (w 0x402c0db41c788b6 0x2a120dbc0b5012e 0xf3220cc2990e8e 0x1b142c381cb1512))))) (q (q (q (q (w 0x6840618ac71e96 0x14f43f788dd0352 0x164c452886d1062 0xd8c39d82c10586) (w 0xd8c2a084191332 0x164c4a184bb1c3e 0x1ea2061c9070532 0x3dd4310814d0172)) (q (w 0x30c479414d8012 0x14a42218455029a 0x24644a18059126e 0x13340b281610c9a) (w 0x164c2b289071bca 0x258406e82868187 0x159448382990186 0x164c48c89430286))) (q (q (w 0x1640db806f0c9a 0x71c05a8457012e 0x115c0db806f0c9a 0x26da037c059016a) (w 0x3c6d140b5812e 0x30c5ba8fec8187 0x53604b806f0286 0x8620dbc2e30815)) (q (w 0x30c5ba80b5029a 0x16404b806f0286 0x1642878f84816b 0x53679488fc8187) (w 0x71e05a80971369 0xa1e6b18e2d1725 0xf3604b89a300f9 0x25e41e685970b71)))) (q (q (q (w 0x2040a184110cae 0x1bc04b8395016a 0x71c10c43cd80b2 0xa1c10cc3cd00b2) (w 0xa1e04b806f016a 0x204251844d1fa9 0xf3420280c2879b 0x3d6c75e440ba016)) (q (w 0x32043e98a190e6e 0x33bc33781fb05c2 0x42c70287d70256 0x30c21d8527008e) (w 0x3f546e682f3092e 0x50c1ca840b13d6 0x402c1e680590102 0x358c5c98287038e))) (q (q (w 0x86404b806f016a 0x13345ba89b680df 0x26d40378143012e 0x16449b8221012e) (w 0x1cb4276406f80de 0x3c8028460816b 0x1ba061c5270a4a 0xf54209412b8d7e)) (q (w 0x25c0958b368287 0x16603780590416 0xe4a037c64b1ebd 0x1964359409786c2) (w 0x71e32586b28257 0x4c00780110f79 0x8661cf86b683f7 0x2392110c5c51205)))))) (q (q (q (q (q (w 0x1592143c8b70616 0x19b2170cde5074a 0x24da1c9c61f106e 0x54c17341938326) (w 0x1aac356816e82a7 0x23e417488e2872b 0x277c3a4813a879b 0x399c352440b8632)) (q (w 0x1a6c32e869c8833 0x37dc2ca87c08877 0x254413780cf1d9e 0x40c660879a889b) (w 0x18a081c0b9089a 0xb6c69f80d104aa 0x13f449d4457854e 0xc2c46444978d12))) (q (q (w 0x128e25e89508617 0x80a27ec2811971 0x2582287c1af0392 0x12ec49e45298b8a) (w 0x1642bc4565897a 0x19fc1ed45738ae6 0x17ae0b5857287b7 0x760398af30039)) (q (w 0x1d5a039c3770265 0xdd456341338b22 0x14bc49c45918d8a 0x2a7a2f9c729129e) (w 0x258a304c4cf19c6 0x38c3cd46138ba2 0x18be3608a108c2b 0x2040b58a771b41)))) (q (q (q (w 0x140c66289ce8ca3 0x19e618c8c2e8caf 0x238c45a8c6511f1 0x1ab65a082e70d57) (w 0x1abe1b18a4b15a1 0xb9a328c6511ac1 0x1d843a486a51872 0x1f92364c75d13da)) (q (w 0x1cf472886f79682 0x23e2385c6a50fe6 0x1b2439e88e3185e 0x1c2e5a0870b0ec2) (w 0x23dc4858ae312c9 0x1d8439e8f150e27 0x108c2be47458172 0x1c343d187698212))) (q (q (w 0x5e435287f30fee 0x22d23d4c8e71166 0x1ece1618291179e 0x8040dd82ef05c9) (w 0xb141de819b04fe 0x231c48481790522 0x1ea402487b306ee 0xc1c05c87450e26)) (q (w 0xb1631785030d1e 0x1da23a2ccf11169 0x1a9449688c902f2 0x140c34783070172) (w 0x1e8c521873913da 0xfba162c2c50e82 0x136c06983cf00be 0x152c6d089cf0156))))) (q (q (q (q (w 0x140c26e8503058a 0x246c3648c6481a7 0x2594463890911ea 0x1d0605c84dc858b) (w 0x1bda385c5030e16 0x2402356c6ad141a 0x2e435686c90a9e 0x273c06c8b4b18fe)) (q (w 0x1ab65a0870b0a96 0x1bde3528ee70fe5 0x1c2e66f8b1906b1 0x38ea357c2910d5d) (w 0x3c6c46f476989b2 0x15945c547a9918e 0x1ef651487088f67 0x24f23e1cdf31ec6))) (q (q (w 0x18344a547c99086 0x21cc4b247d7929e 0x2a9c71e82ea8fbb 0x1f965e889088fc3) (w 0x24ba41bcfe91235 0x24222b2c7b30aca 0x160c7bd47b39a92 0x218e2ea88d69087)) (q (w 0x1592435cc9715d9 0x25ea439cc7100b2 0x21ee2a98a5f13c2 0x15140de89d30689) (w 0x1cdc36d860d0c32 0x1fe45a984190e92 0x131c2a987f30fe2 0x24bc6ed8369061e)))) (q (q (q (w 0x2284439867b1fb2 0x390c2b285111bf6 0x3e3220ccca91f42 0x297c3f98a690dca) (w 0x47c74b8fbd0aa6 0x159429f88c68acb 0x47e7d08419023e 0x90e77782430be5)) (q (w 0x1fa445d411f823e 0x28e463144198a7e 0x22a43d4837f06ca 0x237c27e8871106a) (w 0x106449c8965118e 0x3bca27ec7610fe6 0x2c0406c89d50baa 0x47c46f8909108e))) (q (q (w 0x164c31d80dc823f 0x1d7c1b48a191a6a 0x47c76584190532 0x3bbc74584fd0e92) (w 0x15d441f803e81bb 0x17ca08fca4d0b26 0x1d2c2f940dd81ba 0x24c227ec0590d7e)) (q (w 0x159645d893b1b22 0x13f627e8fa101b9 0x12746a7826b02f5 0x13f2135c99b08fa) (w 0x3e4424e447d89c2 0x3402135c26b00c2 0x354400c874b879e 0xb2c23e826b101e))))))) (q (q (q (q (q (q (w 0x13f4283868b05aa 0x34041e78db284d7 0xb746f182a909c2 0x259418887c28597) (w 0x1a0223ec8c71212 0x1a1c40182cb05a2 0x38723d4c4fd04d6 0x223c3e0801b0c1a)) (q (w 0x11f43d485950b2e 0x140c7d082cb0172 0x9ac343880306c2 0x643ba42cb89fa) (w 0x94c3fd83a90792 0x1a1c16582d7059e 0x13f4283850304d6 0x9545b18d0084d7))) (q (q (w 0x1dd41e48189049a 0x217c79188168313 0xfbc27080cf0f8a 0x164c2cb81b500c2) (w 0xb4c34041898312 0x165468083cf09c2 0x141c7d081890032 0x2e420c4c4fd0a06)) (q (w 0xc4402180e31452 0x37cc4a2892b02f2 0x231c46f890912ca 0x39464380a88597) (w 0x1b3457780c9053a 0xfdc3748ac70dfe 0x210445c81bd0506 0x1b645fe8ba51162)))) (q (q (q (w 0x1d2453487a30db6 0x1fcc3fb87f90e1a 0x3d74054ca5f0aa6 0x141c28184cf0572) (w 0x23e2064c5430a8a 0x37742a98e111d9e 0x32447f88cd116a 0x32658785031096)) (q (w 0x3e6c48e81030ed5 0x10c0838709130e 0x24b4304884b02f2 0x242c4708a9f1192) (w 0xb2c28384cf0192 0x140c283826b0312 0x25da064c4fd1f42 0x33cc5a580cf1bde))) (q (q (w 0x13f406480e58f9a 0x2404054893c8207 0xaa46f740a992a2 0x6f62ca874a8313) (w 0x47c75b8e351d3d 0x136c0c480cf037a 0x133c15c80a909ba 0x1492054c68f060e)) (q (w 0x47c6f78e2b1d6e 0x136c06782cd07d2 0x40c054868f09ba 0x3242a285430a66) (w 0x29a45d240a989fa 0x9ae35287f30e92 0x2544480893d117e 0x14cc08180a917ca))))) (q (q (q (q (w 0x1d240f382ea8153 0x1c243f983bd020e 0x28a40718a5f0eba 0x25940bc8df3128a) (w 0xa0e4f68a0a8207 0x237c48480e50205 0x1a3c18380a9118e 0x2a627e8fa10192)) (q (w 0x185402180e31985 0x253c495894502f2 0x10e46388df1212 0x1a0c299886316c1) (w 0xc1c508804300b2 0x3c3435f8a351b36 0x13f47d080a900b2 0x15cc7098e528087))) (q (q (w 0xa9c6fc8bb90d02 0x2e941dc8f4d06c2 0x1d242a5831102f2 0x1fe436d87f314d2) (w 0x165440c885e8153 0x3262b882a70d02 0x230c072cebb023d 0xda45a98aed0c16)) (q (w 0x1245e380c9116e 0x231c29f88bb141e 0x2bd43f88a190152 0x219c2b8854b0662) (w 0x2a62a586a50dd6 0x2f1c0648fab1239 0xc4449d8a0f0092 0x25944a388c90a7e)))) (q (q (q (w 0x1bac1988af50152 0x3e6a054c0fd0086 0x24f2064ca5f154a 0x3d34299875f0ad6) (w 0xc4414c80c9128a 0x3f62a9826a8193 0x22fa064c0c91222 0x14cc14c87f10ad6)) (q (w 0x22f446388b714be 0x279448e40c98192 0x3244b289471192 0x10c1988af50dd6) (w 0x37cc13540c98152 0x383c270410392ca 0x14cc07e844d12a2 0x268c00d426b8206))) (q (q (w 0x2514299893d1dca 0x3b944d187968037 0x9ac4638533117e 0xa8c0248bc70036) (w 0x17ca00dc331141e 0x32400d826b9dde 0x1bac1988af50152 0x32cc6a9401b8086)) (q (w 0xa9c3408ddd1dfe 0x182c07287e48153 0x240405488f916a6 0x154c7658533141e) (w 0x6c47f890b1212 0x10c375833115ea 0x1a8c1b28ef48037 0x2a63b087f31022)))))) (q (q (q (q (q (w 0x1b6c6758b970779 0x3263f987f90e92 0x262c2088d291aed 0x8142dd85c10512) (w 0x11744e240e595ea 0x1d24054895d023e 0x3940dd889f05ca 0x324351837f0c56)) (q (w 0xc440bc853d0a82 0x21c4463893912ca 0x12410388a9106a 0x3a2c14c86eb0a0a) (w 0x140c7c685f31dde 0xcc457a89f30036 0x1b6c20c40a98086 0x103c08f40c98fd6))) (q (q (w 0x3247ad80e5949a 0x17cc7778e8b0152 0x27cc57a801b0a06 0x17aa00dc0430662) (w 0x149c29584f30942 0x5c42b40439b4a 0x21bc51081d71f26 0xa941968867149e)) (q (w 0x3bbc71485268153 0xcb41528af50be6 0x28dc18040c98036 0x32405484f30ace) (w 0xa945098e290086 0x2bd42f98eef1e1a 0x13ba021c01b065a 0x2a64a28d7913c2)))) (q (q (q (w 0x21dc61b86a51745 0x2f941b083f30152 0x36f4709835d0b82 0x36405883af0452) (w 0x2f1c0b485931b62 0x7446d280d5040e 0x3c341528dbb1e3e 0x124509850315ea)) (q (w 0x6c19680431462 0xf420688528153 0x26bc180864503ae 0x284c28182a501f2) (w 0xcb402180a91006 0x2e8c4b2403d8036 0xf47f58ed08193 0xcb402180a91006))) (q (q (w 0x2bdc495401b8036 0x3a444e188c711be 0x1fe438687b50db6 0xf635187f30fe2) (w 0x10e46381031211 0x5ea054c3670459 0x2402081c28d00c2 0x154c2a6890b00b2)) (q (w 0x226402c88ac823f 0x1f843a48b20845b 0x165c0cc428d9222 0xb0c10480b91c76) (w 0xd8c149819b0686 0xbb439b873b159a 0x5ac13c429d85e2 0x40c12842a389ea))))) (q (q (q (q (w 0xa64484410388fe 0x2512165cceb1236 0xb3434040438086 0x165c3e242cd8666) (w 0xcca166c2cd0b2a 0xb12166c2cd019e 0xb1648488f50522 0x18543ca874d133d)) (q (w 0x25140218059129e 0x23d41488307118e 0x1bda167c9090662 0x278c5a180d90a96) (w 0x140c51a896501a6 0x242419888f5059e 0x2ad425c8476859f 0x13ec2b385631126))) (q (q (w 0xeb41d842d389ee 0x1f143f68f170446 0x329406982d30802 0x34bc1b0894f12ba) (w 0x1d843f98bcf1416 0x231c4b28dcf0e92 0x23d41848043058a 0x101444b42eb9212)) (q (w 0x3dc32b42ed894a 0x88c3f684db0c6a 0xb4c1768ca515fa 0xeb42b3886881ef) (w 0xb0c05c8b4a85e3 0xd841dc87610e7a 0xa4418482f101ee 0x3de2d5890911ea)))) (q (q (q (w 0xdcc1ba85310dd1 0x28243ab89cd186a 0x21c441a894f1416 0xa4418489651152) (w 0x1a040c7820085e3 0xef4159842904fe 0x1b6c17687c5082a 0x136c3fc82d3079e)) (q (w 0x287c7988d2f06c2 0x70417880f712ba 0x5e416282eb0376 0xc244b288c70086) (w 0x16042d5890911ea 0x255c167868e81ef 0x140c02140f781ee 0x3de4f980f6858b))) (q (q (w 0x37d434782cd09b9 0x37410540f781ee 0x3dc2f9826f1f2e 0x17cc1378f9713e6) (w 0x3de16280dd81ee 0x1ca0dfc1bf1b6d 0x3c2039c3090522 0x4400788a7055a)) (q (w 0x305c0fd42c58026 0x2af439c86f90b12 0x12f429b83630f8a 0xa444d87930efa) (w 0x1646e586bf1ade 0x32bc0098011001e 0x2ad43df89d70d1a 0x3c29787ca859b)))))))) (q (q (q (q (q (q (q (w 0x82c44d80110026 0xc1468483ae859f 0x209c33f898b05a7 0x2ad43df803f059e) (w 0x4c00787cb059a 0x1b0467242cd8022 0x4400787cb059a 0x30a46e242cd8026)) (q (w 0x25dc6db82cf94be 0x3c360868715fa 0x1a3418c80130022 0x5e455a87bf13ae) (w 0xb161628dc3195e 0xb3c3e2880105a5 0x1a3418c8dc3058a 0x36dc55a87bf13ae))) (q (q (w 0x4400982cd100e 0xb166578179001e 0x1624261854d1b09 0x7ec44d87930f4a) (w 0x1646e580291b36 0x1a342b982c514f6 0x36dc55a87bf13ae 0x4400982cd100e)) (q (w 0x14141f842c5801e 0x32bc50b86a8859b 0x1a3406183630a96 0x1df428a862b0532) (w 0x9bc6e185c1149a 0xfc3df80590416 0x3c3e582c51a06 0x5c2061c0110026)))) (q (q (q (w 0xa4437c8caf0f0a 0x16fc28a857f0d1a 0x4c007803f0f7e 0x12f41628d030022) (w 0x1e44061889b18da 0x4400787cb07c6 0x1b0467640c38026 0x44009800f0186)) (q (w 0x5c66e58c6c8187 0x340a167c2910815 0x5c46e182c501fa 0x30c4038db7195e) (w 0x30e00780110026 0x5c60718b3b09c5 0x3c01f80390599 0x30c3d280110026))) (q (q (w 0x164297889a8073 0x32bc0b8803f9b86 0x44009800f0f96 0x5c61628d031b6e) (w 0x366c6e180fd195d 0xb146818db702e2 0xe2061c0c30f4a 0x4400780c3100e)) (q (w 0x188434e40398026 0x152c2a981be8187 0x5c60098011001e 0x6fe01c8af90999) (w 0x3c469e8da51cf9 0x4400787c7037e 0x133434f8ab50026 0x802078ca910072))))) (q (q (q (q (w 0x5c474241bf848a 0x3c43e889ed0d3e 0x4ea078c039099a 0x186c04841718636) (w 0xfe078803e848b 0x132c5e781a114f1 0x1b6c16182c1068a 0x1cec39b87571866)) (q (w 0x160c34287d30fb6 0x361c60b877d03f6 0x16444d875b005e 0x133418d869b06c2) (w 0x365434680290072 0x44007803f0d7a 0x3e0788dc30026 0x226c007853315f9))) (q (q (w 0xc7c0788dc300b2 0x28c2007c039099a 0x12044ec4011865a 0xb6a009c4db09ba) (w 0x20c1d84029865a 0x1ad425486b6805f 0x1fbc46b403f9c5a 0xb0462b8ec081e3)) (q (w 0x1be439c82b906c6 0xe9c00741fb90e6 0x1ecc6a186a2858b 0x2e3400742cd9216) (w 0x302a169c3a5074e 0x1401382c1027a 0x29cc67b413d8342 0x278467e42eb8ab6)))) (q (q (q (w 0xa6447f42ed99ee 0x347c00742f19222 0xc7e2b6856f0812 0x23021fbc59313e1) (w 0x101648a89031f36 0x3a205c593198d 0x102a206c6470c8a 0x214100441583a2)) (q (w 0x10662e8892c810b 0x20ea226c11b0a55 0x1a143c587d10cf6 0x23244a3831501c6) (w 0x1054485896314b2 0x16e41f9840b0376 0x258c20c863b0b26 0x133620c896288fb))) (q (q (w 0x16e227ec45f1499 0x1ec007455b8bde 0xbaa03cc07900fa 0x5b45b3407b8986) (w 0xbae2d784fe80fb 0x156a2c4c54f1259 0x156e2c9847b08be 0x6d213cce8f04f1)) (q (w 0xa8c27b425584aa 0xfa421c45af89f6 0x39ea304c4030873 0x30c20d6c1ad037e) (w 0x89479e41bf8b16 0x18864d180788b17 0x33403c468d8b62 0x1aa62b7800e819b)))))) (q (q (q (q (q (w 0xe861d183a1001d 0x1c64366819f0da1 0x5941d8419f8e2e 0x2bd238bc35d06ae) (w 0x744a3474b8662 0x242c46485050182 0x133c57a832f092e 0x2d3200ec74b11ee)) (q (w 0x7600e893b0a0e 0x125e0408083075d 0x3a3a5c39b1a35 0x1acc35a8b7102da) (w 0x1dae5a286a48eb7 0x23d23bec68709f1 0xa64148891b070a 0x10bc21a83da870b))) (q (q (w 0x10d619982010092 0xba3c2c2a706b9 0x57c182402f8102 0x1904007415f82c2) (w 0x26406341618c7e 0xefa063c1070212 0x9fc57683bf99fe 0x386420a8ab312be)) (q (w 0x24b4024837702f2 0x3f246cf832f12ca 0x165c3ba463f8632 0x12455947918032) (w 0x100c6a3832f0cc6 0x7442ca85bb0b7e 0x16fc201892d0c26 0x1ff23c9c1d10b2a)))) (q (q (q (w 0x2ac46482db06c2 0x6c56589631b62 0x7441958a571b76 0x19ba3cac79316fe) (w 0x3540ff842d1532 0x17046be800f0512 0x6e410141ff83a2 0x7fc24c80491f02)) (q (w 0x36c42cb85c101e6 0x36940b48acb1b7a 0x13320ffc1d1170a 0x2dfc3ca81ff065e) (w 0x2d0c49d44cd8f26 0x3ce426184bd128e 0xd8c4a882c30e72 0x2e448e85270526))) (q (q (w 0x38ec1ce816502da 0x24741b187fc8f2f 0x35f43cb800f0736 0x160c0e88597099a) (w 0xc1c47b841512be 0x7fc19789631192 0x13363c98b7f0f2a 0x38ea14ec3070539)) (q (w 0x8240cd80b90332 0x1ce41a18acd0586 0xa4c37d86f90ea6 0x11c42f3479786c6) (w 0x147428f8495021e 0x2542238cc2d0992 0x84423884958a4e 0xd141a18213041a))))) (q (q (q (q (w 0x1cfc39c87b90e9e 0x160c45688751072 0x136a238c3f312be 0x6b4024842f0852) (w 0x24ec71d81990456 0xb0c1a5819b0172 0xa743cb8471159a 0x59448e829306c6)) (q (w 0x27043158b471b82 0x16fc2dd8c83115e 0x257c2c181d1099a 0x258c18388f7082a) (w 0x2dfc3ca81ff065e 0x2d438d41998f26 0x1e2c2618494816b 0x3d40b1816b128e))) (q (q (w 0x16fc2dd83f3081a 0x2dfc18280d912c6 0x137c439878a835b 0x6e4100842f0852) (w 0x3a9c66f82891aaa 0x2c4055859701b2 0xfcc4b180f3128e 0x36c40778dbd0b82)) (q (w 0x7fc183832f035a 0x66418284150f2a 0x2ae0e8879316fe 0x254429384a50af1) (w 0x247414980b50986 0x36f42e083f30156 0x3cc07780b1128e 0xc1406c81ad1b62)))) (q (q (q (w 0x7fc183832f0332 0x1e4c5bf879511ee 0x10540e8895f0b06 0x2c615a80788157) (w 0x15ca05ac54f14a9 0x39c2b941998952 0x32e065807881cf 0x6b615482ab00f1)) (q (w 0x23da115c16d0ae5 0x23ac5f9855300b2 0x21bc5db89d68553 0x34ec2c882c88557) (w 0x183446d42b5804e 0xdac25485ae8697 0x1a62217c5050812 0x1f8435544718d82))) (q (q (w 0x128e251893a892b 0x17544658c95119d 0xee077803a8953 0x3c077c16d0d69) (w 0x1bc3218b39152e 0x247414988f6899b 0x147e5e489b48a3b 0x26fa0fdc29303f5)) (q (w 0x15e600785730c96 0x164635a816d0d65 0xa1e47c8287121d 0x23b448087c915b5) (w 0x2d0433e874d0a5e 0x1d0c3a682871f76 0x164432187ff0cfa 0x1b0401f8b410af2))))))) (q (q (q (q (q (q (w 0x1a7c15b887300b2 0x16be6a78558856f 0x3182325c4e1101e 0x2454489890d0a9a) (w 0x192a38dc8e51222 0x189430d82b71b36 0x11c434d8b5f06c2 0x1b046ca8d091a8e)) (q (w 0x2d7c312864a856f 0x1a6c6848d471b2a 0x2d9239fc4710d82 0x2234370474f8a5e) (w 0x15943a788e71172 0x19f438887430db2 0x1592388cb410416 0x1c5405085110a5e))) (q (q (w 0x60c13181c50e42 0xb9c17283450686 0x1d0c3a686ab050e 0x1bec33e87530ec2) (w 0x2cd447c40a19682 0x16ac05041839682 0x2af449a40a18e22 0x71663c85831186)) (q (w 0x6ec0b784f10b7d 0x261c17382e501b2 0x22bc00781c50e72 0x2842bf87ff151a) (w 0x4c439f85090306 0x7840a4814506c2 0x1a2c1838d951682 0xadc1d5861b0d12)))) (q (q (q (w 0x1b0434d8d091a8e 0x1be2050c471105e 0x5265a089871086 0x20440c385531179) (w 0x1d7439c8287038a 0x141c00e81830292 0x2d041b080a10a0a 0x1a2c18386891b2a)) (q (w 0x34246a382b70c36 0x7623886c10d36 0x128423085950ab1 0x14e029852b0a4e) (w 0x1e2050cc9f1fd5 0x1a9425140b7816e 0x22640cf81168293 0x14f40ab84bf11da))) (q (q (w 0xa1c5c185650a5e 0x1fcc3f8873d0e6e 0x29401981831682 0xbbc1738a810292) (w 0x60c5a083610262 0x18940a280530946 0xc1c15b801d0c36 0x20bc34d8d470d16)) (q (w 0x1b046848d9508e2 0x22fc5358930814b 0x14c052851311da 0x2d040a283610c4a) (w 0x351c15b861b1b2a 0x20bc360869b1a12 0x192a00ec01d08e2 0x3424312801d17fe))))) (q (q (q (q (w 0x11c434d8b5f1b2a 0x22c200ec6c11a8e 0x3e2c7e385d518ca 0xc1c3fc86db18ea) (w 0x29652f88d480a7 0x1a7c5f280530d49 0x526747810280a7 0x2ce20abc1a70dad)) (q (w 0x257c03786430292 0x5262bf87ff0b06 0xd845ab89a102ad 0x34247c581a70d36) (w 0x2a720abcd951976 0x5ec28f81030c86 0x5240ab88e100de 0x2d7c313861b0c16))) (q (q (w 0x1a241998507060e 0x365434584710d36 0x141c029801d0d82 0x36546848f370a06) (w 0x1a2c00e869b06c2 0x247a029c6c10d12 0x365468484a91eda 0x52602986c1003a)) (q (w 0x257c48e858303f5 0x14bc499415791ee 0x133461d85c91292 0x55c02c806f02f6) (w 0xc1c68486270c36 0x524199850500a6 0x365434584710d12 0xb220abc01d0d82)))) (q (q (q (w 0x22dc2a980c1145e 0xc472890f1666 0x448841838d3e 0x14140ab818311d6) (w 0x1a2418380530292 0x1a6c1b0801d0d16 0x763608d091b2a 0x14e48884c30e35)) (q (w 0x362a0a4c54f1261 0x72c4ee4157888e 0x13ec0b586348307 0x1414200832f09ee) (w 0x67e00c801715d2 0x7163298655001d 0x17ca0fdc56d1365 0x2c6c3724263803a))) (q (q (w 0xe8c00742878afa 0x1adc52d812b056f 0x9e61e782788257 0x52c12982d70721) (w 0x16542cb807884a7 0x118600d820a85af 0x243a238c53f1175 0x9bc7cb853f1f6e)) (q (w 0x128e00e846100b2 0x333c559824d0371 0x2ba476e8049049b 0x28147ad44a9865e) (w 0x16ec3158fbf1f2e 0x740dc81f10b2e 0x164137820b08c2 0x2f6c59641f18516)))))) (q (q (q (q (q (w 0x1fac3a486db0d56 0x6ec7cb8f5b0fce 0x740f88203099b 0x118425184a91682) (w 0x7c602c826f0416 0x12a45a0801d0999 0x9bc10584610946 0x24147ad44cd80b2)) (q (w 0x804183819b1f2e 0x128c254801d040a 0x16413784610416 0x2cb227bc049099a) (w 0x3d6c3f586db1912 0x9fc0f883071f2e 0x12a400e804909ee 0x9bc10584610946))) (q (q (w 0x159c20641f180b2 0x13340f8836b1bc2 0x29620f8c20b0946 0x1564194426f885e) (w 0xca60408d2505ae 0x3c7478d410a49 0x10be71184da86d7 0xdae2dc836b0102)) (q (w 0x2847538e9f09b5 0x19fc0928d2502da 0x33e2050c2d70b2e 0xb5c26d8cb31aa6) (w 0x34a092c1f106d6 0x1a3c19789f300b2 0x4940418f8e86d7 0x212092c1f106d6)))) (q (q (q (w 0xeac26d827d0852 0xb5c43382891346 0x73c68f8de10b76 0x1a3c19789f300b2) (w 0x3a042c12503e2 0x12d421f40a18142 0x9f620385c103ee 0x118603c8ae509bd)) (q (w 0x1fac3a486db0929 0xa3448e44958fce 0x1fb424a8abb079a 0x182c6778399176a) (w 0x37423084250cde 0x100c03c8059003a 0x16e40dd81cb03ea 0x9f4050826f0b76))) (q (q (w 0xc1c4f98125010a 0x2160f8868f065e 0x1034092c16703c9 0x6320f2c1f1010a) (w 0x349403c84db0852 0x10342df81e50d02 0x1a2433086090cc6 0x10fa0c6c1f1010a)) (q (w 0x19840c681f70b6e 0x63604286890d1e 0x136a0f2c1270651 0x794692852d1c56) (w 0x1f744be41e58396 0x4940f241f791ee 0x49421785be824b 0x1914206818d06d6))))) (q (q (q (q (w 0x7c4347832f13e6 0x19140504125810a 0x7c404281250c8e 0x28608f88fe810b) (w 0x47e45980fd11d5 0x80c3c8828b0371 0xc644714125840a 0x38220c6cfb9116a)) (q (w 0x242c3f288e30142 0x183476c41e59212 0x28641bb81f70d2a 0x16458287470e92) (w 0x10c0c681e5003a 0x80e02c801d0a06 0x794101811f11ed 0x744281801d00b2))) (q (q (w 0x79604281f10376 0x1272101c32f0499 0x7e454c81b900c2 0x19941f58b78840b) (w 0x2392126c5bb0eea 0xb3460d8e3d12da 0x1264335427d831a 0x1c5c13e862b0b82)) (q (w 0x164126867f0b2a 0x14aa13ecbcd04fe 0x9f423d8d6d1926 0x9f602482010512) (w 0x75616b8d4f03a9 0x1dd42df8ee30819 0x75603181d50b76 0x124100828b04fa)))) (q (q (q (w 0xa3620685c084fb 0x16542928c6f1362 0x1b6c1618c74859b 0x1fcc3fc86930e7a) (w 0x13842a580b90d4a 0x2d041668cb31df6 0x2f34126867f0e2e 0x63413e860b03aa)) (q (w 0xa2c11480590086 0x12410082890f22 0xddc0bc83be83ab 0x75446488f703ee) (w 0x1a1c102820104fe 0x80c0c68043024a 0x7402c81e50f22 0x21428380490a06))) (q (q (w 0x2302042c01b03e2 0x367c481812581fa 0xd8416c88ee83ab 0x16a4576897d0336) (w 0x1e843cf87ab1432 0x183420f841d0afa 0xdec070848c83cb 0x119c53e86c706f2)) (q (w 0x3c9415581c91ea2 0xab40f28e0911de 0x5e44818f31065e 0x13943ff88c101fa) (w 0x154c3068b53122a 0x7c40ea8c5f010a 0x16431986310c5a 0x756042801d1c42))))))))) (q (q (q (q (q (q (q (q (w 0x25f44818a191e4d 0x1a3c66c8307065e 0x75449f85031482 0x3884306862d03e2) (w 0x386a0eac085003a 0xfb44ec41e580b2 0x81626d84dd1bce 0x2ef2126c16d1381)) (q (w 0xa440d3813b06ee 0x193c445413b861e 0xacc058427d801e 0x20f402b80788163) (w 0x2fb465380788557 0xb5e55d8e8a859b 0xca641f885b00f1 0x231a059c0b301f5))) (q (q (w 0x15344a240fb82f2 0x14dc463436b929e 0x3e21bdc8bb117e 0x5409640f9802a) (w 0x5e00b812c802b 0x1e2096c2b100f1 0x4a403c40ad815a 0x3ce07980788253)) (q (w 0x1e2091c12300f1 0x33c03c411d823a 0x33e157812c80f3 0x1934536412d9ba6) (w 0xefe156874a8563 0xfda1e6c98d0161 0x48c56043f78c76 0x24e3268092883b)))) (q (q (q (w 0x6f220fc1ad1f25 0xc2435741bd8032 0x10be07e8ba28853 0x3d6a230c5530d8d) (w 0xa4451f447b8d22 0x12661498678892b 0x1bca16bc69105ad 0x165c740449d989a)) (q (w 0x171448a44a38b2a 0x124c13086f08953 0x133656288b68927 0x243400d85d11231) (w 0x214299891289ef 0x1f9c3ea84cd1232 0x3e2c27b88e512fa 0x246c2c989170c1a))) (q (q (w 0x244c29b890e899b 0x13de00e891b0416 0x1ab2282ca671d45 0x140c00e89f3031a) (w 0x13dc48a8fa30a13 0x144e00e891b123a 0x140c2e48a67119d 0x144e48a84f70a26)) (q (w 0x13dc28285071f39 0x3f445b4505922a 0x144c48e88f91222 0x284402945058a0a) (w 0x23e435f86eb1b36 0x141402c891309ee 0x1afc6a340539d46 0x14c6cf8f9c8a0b))))) (q (q (q (q (w 0x14e48a84f71d46 0x13de07980f50b49 0x3a2a289c5571c49 0x15ca28fc4cf003a) (w 0x16c422e8e8f18de 0x9e429242cd859a 0xf213ccc6f1e92 0x16e405c85070c56)) (q (w 0xf5427084db12d6 0x33c13c844307a2 0xf600e8681059a 0x141c3d589b909b5) (w 0x389c4be84cd0fce 0x164c04289170c1a 0x14c00d88e50afe 0x14cc489851f121e))) (q (q (w 0x247401e801d1236 0x246c299891300b2 0x147c4878053003a 0x7642058e9e807b) (w 0x2d2c68c8c7f1a62 0x147c487803d0a06 0x14cc48980530036 0x22da01ec01d1236)) (q (w 0x20544448851059e 0x2474472801d1236 0x1ca13cc91111f2 0x222442884dd0172) (w 0x14c00d88e5102a 0x16448e851f121e 0x7448d85331226 0x9e2166c03d11f2)))) (q (q (q (w 0x16401e82cd0a06 0x6c48d85331226 0x147c4878053003a 0x14e2ba8078807b) (w 0x2d0a07cc16901f1 0x157435242798a96 0xf5656582fc859b 0x5a266c09f1909)) (q (w 0x5228fce8d02c6 0x19aa0b1c51f02c6 0x1834461451f896a 0x237c19188c68ab3) (w 0xd2c19185588abb 0x1834493455d8aba 0x16de30689348acb 0x1b9a2dfc60d1281))) (q (q (w 0x4ca31ac60d0c32 0x104427b41338536 0x328c079429b881e 0xc01e44f7881a) (w 0xe9c24d8dca8c97 0x190c7a18a1b0cd6 0x1422327c6bf1b1a 0x28d434787dd065e)) (q (w 0xcec29b85b70a06 0x3e9435246538d22 0x1f5a32ac5530ab2 0x199602c86638a66) (w 0x299c28446798d22 0x1f5c0f8867d8a06 0x1f7432a85bf0ca6 0x7c6348833b0cf2)))))) (q (q (q (q (q (w 0xa329c60d12a5 0x198c0f882b900b2 0x158c00741f18d22 0x10b433746558ace) (w 0x103413680d51a3e 0x2e146d28169001e 0x1ab60e88d7d025a 0x378436185731b31)) (q (w 0x3c20682890cda 0x1ab419781d11afa 0x286414e88368d5f 0x1a1418287d3073a) (w 0x298c2cb85950076 0x3d3c183812d03a2 0xcac31b8377065e 0x1a4430586af0d5a))) (q (q (w 0x3d3c1838b028077 0x18ac30586ad065e 0xec32186910fba 0x4b629f85b68077) (w 0x3d427b429d93c6 0xa762048afb053a 0x37dc09480e70a4d 0x7c401e85330fae)) (q (w 0xa74348801b0c6e 0x39c2e98f4e81cf 0x1594348803b0696 0x13de2e9834a81cf) (w 0x1abe206887f0b81 0x1dfc1db82810c69 0x1f444f686a50abe 0x11d434987db0db6)))) (q (q (q (w 0x199633287dc8abf 0x18ac01d855d177d 0x1f747a7829d0b7e 0x1a4420188530c86) (w 0x141c25686088abb 0x14fc0bc85b70afa 0x7a43fb87a30ab2 0x190c3ee855d0aa6)) (q (w 0x39c20188530c56 0x159414e85bf0d22 0x10fc28385b681cf 0x101c01d80470a7e) (w 0x39e0738565096a 0xec07384f71e9d 0x156201dc6910aca 0x322431b40e7864e))) (q (q (w 0x149c3eb41e994ae 0x7a406c8e8d19fa 0x1a440e885c1094a 0x7a62ca85970c8a) (w 0x7a414ec55f0695 0x1b6c3e88a0304fe 0x3d3c07386850fb6 0x298c14e41e98d22)) (q (w 0x1f444f68b7303d2 0x39c32287dd0d0a 0xd2a0f4c6911e9e 0x17447a7429d8baa) (w 0x3a9a203c6910076 0x14cc3eb81271bee 0x7c401e82ad073a 0x18dc3488647081a))))) (q (q (q (q (w 0x16da203c4070036 0xd2a27bc53f0a06 0x35c64c455d8bae 0x175c7a740d783b2) (w 0xbde33f82f68abf 0x17022ebc55d0075 0x101c2eb860983a2 0x2a84343866c8baf)) (q (w 0x30647c581d909f6 0x17040f880cf01e6 0x6c31b8ca30b72 0x182c34885d71e9e) (w 0x182457f803b0836 0x16542e145d7880e 0x170e57f80f305f6 0x126c33584f70d85))) (q (q (w 0x1a440ec887f1aae 0x170c27d84ff00fa 0x170430584070bae 0x7c431b407d880e) (w 0x3d3c27bc01b007a 0xc1c2e1c691145a 0x33c2a584f50602 0x1f741cd81d9081e)) (q (w 0x13d603e8691074a 0x19b4180877d0d85 0xe9413684f50536 0x101c305869103b2) (w 0x13d603e840f019e 0x149c3eb854f0b85 0x103c0678301060e 0x5941ce816d01ea)))) (q (q (q (w 0x13d400783a70fba 0x170e03e86910822 0x74408184f70d85 0x101c01d841b0b86) (w 0x13d400783a7073a 0xe9e03e86910822 0xc1227ac6910abd 0x103c0678a710536)) (q (w 0xf214dc3a700fa 0x6c31b81f1169e 0xd2c2da803b09ea 0xa6c07a830503a2) (w 0x1f420780cf074e 0x1f445018d3680fb 0x182407383f30d0a 0x1f5c3278f4f0aba))) (q (q (w 0xec305869100b2 0x39e03e85bf080e 0x7a400d832f03fd 0x19fc2ca8b630826) (w 0x106c3058a630c12 0x1f42df84070076 0xa7401d407d81ce 0x127c292403b80fa)) (q (w 0x297c332407d894a 0x2a443e889ed0d22 0x7a632189ac81cf 0xef435182610c69) (w 0x7a43ee848b0efe 0x185c59181791d8a 0x1e8c3e889ed0626 0x2a443ed86db0fb2))))))) (q (q (q (q (q (q (w 0x1f9407385bf029e 0x39e2ac86910076 0x3c5648411167d 0x152c31a825b04ce) (w 0x1dfc3518a390b7e 0x1f7452f837f0d4a 0x27b44c380e70cf2 0xc4c30b8a910fa2)) (q (w 0x39e348803b0fca 0x1afc095849b0eb5 0x7a600d83328257 0x16fc281868f010a) (w 0xec3f2855901fa 0x3d3c09686790fba 0x1a44331869101ce 0x1714073c6530077))) (q (q (w 0x7c62b686a8825b 0x39a133c5c90695 0x2904069429b8b8e 0xa76200843881a7) (w 0x133c10585370fad 0x1a440968f4f0076 0x1f946cf82668077 0x1f7407385bf01fa)) (q (w 0x16dc14d85651b36 0x1a440968f4f0076 0x1a4c3b386a481cf 0x1a3c1838d9b0fba) (w 0x1a440968f4f0a0e 0x3daa133c29b0aca 0x153c3eb854b0a0e 0x1f740bc80e704ce)))) (q (q (q (w 0x159401d85b71b36 0x1a440968f4f0536 0xd2c5098c7e8697 0x99c2a5854f0fae) (w 0x141c3ee817901ce 0x3d3c01d85b71b36 0xa6c2b28691025a 0x1724481403b8ab2)) (q (w 0x172400d890281cf 0x1d12096c333119a 0x238c4be87eb0db6 0x4b6096803b0662) (w 0x240c04285331201 0x4b451888fb0b8e 0x175451888fa84cf 0x4b60968267119a))) (q (q (w 0x2c52133c2b70d6d 0x9ec723429b9d8e 0xade0a5835a84f7 0xd2e1488bef12f9) (w 0x35847c383ef09bd 0x238c07e88f6874f 0x1ca2203cf0d1166 0x7434788f50a06)) (q (w 0xccc20388eb0a22 0xc777803c8827 0xccc34785030873 0x23ac786841311da) (w 0x101e60e8333080e 0x1702014c2a50051 0x102421f82f50cc2 0x3f2c06242f593c6))))) (q (q (q (q (w 0x10fe649870a8827 0x3a245c1271349 0x11dc293852b0942 0x11f44ac448b8916) (w 0x13d63418b810b8a 0x180a065c0cb016d 0x316c00744f78c76 0xcd431d8a8d0caa)) (q (w 0x82c2acc0850b26 0x82c00d84390e52 0x2cf22aec5030e52 0x14ac3b6800f1fae) (w 0x329c3468129077e 0x4ec481455f969e 0x1596432889d1052 0x157e156885b0abd))) (q (q (w 0x15b62ca859700f1 0x2d0a2dacfa51415 0x1e41d445b7863e 0xea633f85970b2a) (w 0x260a2dfc07905b5 0x93431145c3894a 0xb4c6dd424d9306 0x1fc2b98bca8baf)) (q (w 0xe6c00746178106 0xe9a311c357073a 0x140c6d084fb02d6 0xfe45268958874f) (w 0x6c670463587e6 0x191e05886808c6f 0x100c2c986371c8a 0x137a327cfa7149a)))) (q (q (q (w 0x16a416483dd0172 0x1f9c3d5873d0ca7 0x257c3ee81f70b06 0x3e9c0d385070c9e) (w 0x25941bb88e1062e 0x3efc31b88f7003a 0x7de4708c25003a 0x4a42958f410915)) (q (w 0x193e06786808c6f 0x52c226845d016d 0x1a64415869a889b 0x38d45bd852a8cc3) (w 0x1996094835c8cc7 0xa9416e885b00f1 0x12410342dd8366 0xfa402a84de8cf3))) (q (q (w 0x1a6628c87568d27 0x168c56646a98b02 0x1cec50c86c185d2 0x2d2c52f88948d8f) (w 0xb0c18c88788daf 0x1d744f686d70172 0x1cec1b782930776 0x1b1c452808d0116)) (q (w 0x8b2363c53f1122 0x1b1e36386d78a66 0x13da1bdc69106f5 0xdec10584f78b26) (w 0xdbc14984cf157a 0x14cc4e9437b8e76 0x1b645d28c87027a 0xae419d8adf0d56)))))) (q (q (q (q (q (w 0xa4c62586c70e76 0x2bb4700813708ea 0x82401d837b06de 0x25f430587371dee) (w 0x29a43a4870d1432 0x1a943fc86db0fe6 0x37fc2e38fc6827b 0x1b6c09e8d9f0d57)) (q (w 0x2f946c486a50ff2 0x1a7c34882b90676 0x3bdc104803b09ee 0x28644be860b0e6e) (w 0x3a6a09ec33b0cfa 0xae419d80f10d52 0x380409e873b0526 0x3bdc104803b09ee))) (q (q (w 0x28644be860b0e6e 0x4f628386aa81e3 0x1a3c26e8307174d 0x1fe436d813d0cfb) (w 0xdbc15c833b0d4a 0x3bdc10484f70e76 0xa4c13b854b0c16 0x28644be803b01e2)) (q (w 0x1a6449840f18e6e 0x3c4499820b0b02 0x82401d837b09ee 0x25f43058ef71c02) (w 0x3c639b8a190526 0x242a09ec06b022d 0x2a7c0fb863f13ca 0x19f407888c9099e)))) (q (q (q (w 0xdbc149820b06f7 0xdea34cc0590e76 0x16439d836f0526 0x2ac185890a86f7) (w 0xdec49d805903ee 0x1cec1b780590d32 0xdee394830b81e2 0x3c618580f11745)) (q (w 0x1ac42508d190af1 0x5b477b82090c0a 0x366c53d863d0d6a 0x1cdc1bd860b0d7e) (w 0x3c450c82e90076 0x14cc360894c81e3 0x164078873b1432 0x21b441889748617))) (q (q (w 0x1a6610b8ef686f7 0x3bdc700813d0339 0xa4c26980bd0eae 0x28642a382e90e6e) (w 0x1c0439584130a6e 0xdf436886ed0e32 0x8436387370526 0xdbc09f82e908ea)) (q (w 0x1cec1b782c71432 0x161c73140bd8526 0x2f419080bb10da 0x2d5c07886c70eae) (w 0x4fc17484750042 0xa4c1b782c71432 0xdf436840bb8e76 0xba423a86c70e02))))) (q (q (q (q (w 0xc6406240bd9432 0x134c04f80bd027b 0x4fc0108b570176 0x1cec149836f058e) (w 0x45c0358698813f 0xa4c5768345014e 0x1cac36887190e6e 0x11d436380230dda)) (q (w 0x2864174823f06de 0x16843ab8519013e 0x1cdc1498e01026e 0x27e50c82e9013e) (w 0x3efa053c45d0161 0x7944a840bb803a 0x259405d85070a66 0x4de00d80bd803a))) (q (q (w 0x18d42a581bb1755 0x2146fb868d0816 0x242c4f2842f123a 0x23dc00e863f12ca) (w 0x232449680bd026e 0x2ec2678507153e 0x1d7c5e740bb83ee 0x23dc1bb87130e76)) (q (w 0x2e400e896513e6 0x242c0fb80bb0622 0x23242af80bb09ba 0xcc45188678817b) (w 0x18fc214890a826f 0x4dc031419d83ee 0x5e40ce88f701a2 0x247467c84551192)))) (q (q (q (w 0x2ec26e80b9017a 0x2f600e80c903ee 0x1372064c01d0191 0x2f406484db1e8a) (w 0x7dc05d89f30176 0x258a05dc01d1f7e 0x184a05ec0bb09ea 0x342a064c92d0176)) (q (w 0x2ec5f841378b26 0xe4c134817a833b 0x32320bdc6030cda 0xc7443c41e5803a) (w 0x69c046808903de 0x1d8c18b8fd2811b 0x6ec04683770e46 0x22040f288a90816))) (q (q (w 0x3f4a046cc8d0036 0x22041bb83171a1a 0x183400e88a90036 0x12c373801d1152) (w 0x13c032806700d2 0x236646808d009a 0x13c04685c90919 0x19c02680690096)) (q (w 0xddc7e9404b80ca 0x13e2978890809b 0x8b2032c32710f1 0x2ba033c54d0aa6) (w 0x194623406981b2 0x18a057c067011b 0x1a427f41e5823a 0x2343ec854b1486)))))))) (q (q (q (q (q (q (w 0x2bc44a84090d0a 0x223403280890116 0x1962e2889d0ba2 0x225403384c3050d) (w 0xcbc02788851422 0x22a435d868b10f2 0x23c456822d0dae 0x21f403288a50116)) (q (w 0x2f0c52f404f8096 0x19e045808f00ce 0x1a6032801d1149 0x194452850317b9) (w 0x19f444840899152 0xddc3b0873d0a7e 0x22041488309009a 0x22453389f3110a))) (q (q (w 0x12c43e8065114a 0x1252025c0691152 0x19c027404d8612 0x112025c04b112a) (w 0x7e025801f0dc6 0x932027c1f11e85 0x2eaa032c5b90b86 0x14cc46340678a9a)) (q (w 0x164c0328059117e 0x5e402640698c9a 0x22e00d88ec8113 0x14cc3e489010112) (w 0x298c19a804f00b2 0x236034864d0b26 0x16f447a8ecf0079 0xdac48484c300ce)))) (q (q (q (w 0x1a40468945129e 0x6ec2dc83f300b2 0xcd453185bb009e 0x13e2c9864d00ca) (w 0x1c5a032c01d1299 0x19e03f80810c46 0x48c08c845300c5 0xb6a034c225043a)) (q (w 0xcac52b8acb0946 0x23615281d11b76 0x23e555826d1435 0x154c019803709dd) (w 0x21d459d805910ea 0x1714436403780b2 0x742998870815f 0x2bc01bc03710c2))) (q (q (w 0x21c429f885883df 0x2154674884483ef 0x217442485c70b92 0x224426422d83de) (w 0x2114574832f1082 0xcc2e385c910aa 0x7443881ef10ba 0x1a12044c0af045a)) (q (w 0xc40198179171e 0xce03781f08063 0x16542cb80f30665 0x1024574826f09f6) (w 0x6c0f085d510aa 0x2112037c08910ca 0x14cc430806f0ab2 0x1be438808910ca))))) (q (q (q (q (w 0x74037850303ed 0x1bc01b885c80df 0x21b41938030806f 0x32da018c841006e) (w 0x246201bc5950b2e 0x3e417e406f9156 0x174449540898602 0x23642b28956815f)) (q (w 0x171c46040f991de 0x7de07e88b883df 0x1b2a116c04b158d 0x12c374423f8096) (w 0x1460258050849b 0x1b42134c04b0dd9 0x12c038426f8096 0xc437840718062))) (q (q (w 0x12c37a42878096 0x12c4b942e98062 0xc436243118062 0xdae01886cc863b) (w 0x1a1b7c0310d9d 0x12c60340078062 0x12c63144138062 0xc424e44298062)) (q (w 0x12c62244958096 0x13be0188c3e893b 0x16e018804b00b5 0x30d227ac03118b9) (w 0x12c6bf44fb8062 0x12c018810c8a8f 0xc40258d10821b 0xc4025810e8ab3)))) (q (q (q (w 0x12c0188ab8821f 0x12c0188f068acb 0x8d601882348b0f 0x1b822d0c0310e39) (w 0x12c68a45c38096 0x184e0188aee8c1b 0xd2291c04b0a45 0x12c0d540358096)) (q (w 0x12c01882ce8357 0xc40258072859f 0xc4025882280e7 0x12c01881708c6b) (w 0x12c01881a282e3 0x12c01882b48347 0x2a602580a8856b 0x4ee02580310275))) (q (q (w 0x124e02580310925 0xc6025803102ad 0x8b2025c04b06f5 0xc741164157850e) (w 0x36e1ba80da86f7 0x24fa0fbc1f71241 0x3f041164405880a 0x13ec29a824c8c7f)) (q (w 0x1644a646798a42 0x19f64a18ded0a9a 0x2e5234cc1290a55 0xe2458c46a9844a) (w 0x31bc2708d0508a2 0x1aae00c807f0452 0x1154754844d00c5 0x1136093835919be)))))) (q (q (q (q (q (w 0x1a0235dcaed12c1 0xd7c20e8197832e 0x2c478c816d024e 0x5ac2268c6e8d83) (w 0x149c36080b102da 0x17402a444d824e 0x2a4a355c4e10d56 0x23d44b286a513de)) (q (w 0x1b166af844c8d83 0x1134040878d0d55 0x20678c8c6f0d8a 0x5b429683d90d01) (w 0x1b1404082a71d4e 0x1fc093844d0032 0x113609486628103 0x23da25cc16b0971))) (q (q (w 0x282c47046638d4a 0xb161d282c48d57 0x252206eca3501b9 0x1ccc14243a58a66) (w 0x14944a646c580e2 0x3c3a363c54b0a9e 0x16547fe46cb8c4a 0x15cc0e3800e8d9b)) (q (w 0x47e08f88e2838f 0x80e1018d9f0091 0x20c34081751905 0x1b3e03c84dc82eb) (w 0xa72368c1af1c7d 0x34142bb429d8a02 0x1b5e3bb822c8aef 0x26fc081849b04a1)))) (q (q (q (w 0xabc04441038d7e 0xabe32886568113 0x23ec45c89e51241 0x84410680308ca3) (w 0x278c32282a28063 0x15ca151ca591686 0x2c232bc08300fe 0x17144a443db87b6)) (q (w 0x1a0c5b0868e8dc3 0x299c03989008dc7 0x253c05c86bf0176 0x209431785031696) (w 0xcbc2e386e28dcb 0x253c05d82cf1202 0x24f4412801d0d7e 0x3b7410142cf8dca))) (q (q (w 0x1afc217894e8407 0x25241018901003a 0xae4372893d059e 0x1b8c5b2808b059f) (w 0x22e16788ed0662 0xabe68c82af1695 0x5e400e804d129d 0x23b450889010f92)) (q (w 0x2d9404585150406 0x22fc0458bff1246 0x13634180650be6 0x133c2f9408b9546) (w 0x22a167c68300ca 0x265c4a4408b8036 0x13446b82ad0b92 0x209409d89008663))))) (q (q (w 0x194a217c04d11ae 0x17543d5873d16c2 0x1f5c2c18aed0fce 0xddc21783311296) (w 0x22c47681a7062e 0xb3c498804d11ae 0x2ec3418065129e 0xf40458002859f)) (w 0x45c04d059e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,92367500042293),(1,139650057699387),(3,1842008533760098308),(4,139101912670389),(5,1062978720179380399),(6,7932955736791659724959),(7,13825851550),(8,1121513418693992629),(9,1067471873238204571),(10,981874339568910491),(11,981891931754954907),(13,16711999669),(14,2072825),(15,2804229382568962916361),(19,1387139475112747028),(20,1121499673590669460),(21,14362566807),(22,129208120033446),(23,139651869827254),(24,264946674236744958718098243588),(25,1153061707306426551),(26,6287802019077125185722325781594116),(27,1040456322922045591),(28,136903023509662),(29,15704498285),(30,16711630906),(31,1153061706232447158),(33,1144052858179993724),(34,145140367032329),(35,1376393),(36,1638537),(37,614054530138126393590352691218),(38,136903828775002),(39,1148554809949610153),(40,1842014031989407748),(41,1058463023441027221),(42,107214464581781),(43,855785096552456355),(44,2089179),(45,3136257270044453732370),(49,13691617436),(50,139102851629146),(51,9371792768990681841823),(52,8670884048183659585691),(54,14499546182396724600850),(55,1116994974384062515),(56,222656339492894),(57,4686035974915774119940),(58,1585336893124976672),(59,1369127825113989160),(60,959373385405841557),(61,69825095983174),(62,14698537159),(64,120410818961567),(66,1121524965579645097),(67,8781713157805590405283),(68,963871487609323683),(69,139654688620634),(70,1040434880298000553),(71,1153061707843240111),(72,139104060137653),(73,9408897950511386706078),(74,11476992165),(75,11585406517447003357219),(79,229256563482677),(80,117659958763574),(82,1720492716675031080),(83,1058466322579939507),(84,1769956439092584452),(85,1144041311227420798),(86,106663500800149),(87,138551887888505),(88,13020651699),(89,124259176726679),(90,4685954936513311146016),(91,7158138430403755819156),(93,17047691390),(94,17047576702),(95,76171477274741064618967096),(97,139103993036956),(98,10182981046451145187346),(99,5679758057313661730065217503830024),(100,17047289982),(101,58639580774394002482086038),(102,959373384130732181),(103,13020618931),(105,76775976992468691246825641),(106,828762948495548552),(107,71939609554649681814216854),(109,175925618974749),(110,1135044009792028796),(114,129208120172725),(115,126456051449897),(116,10256632915856673923090),(117,10256777031044749778962),(118,1878034033922162714),(119,1153061708313125023),(120,1878137942200246325),(121,968380584794800279),(123,9372081033454042923132),(124,76170812957749643903492198),(125,16912449569),(126,69824827285529),(129,9408961004754393481384),(130,25569517662),(134,980472087971674499862600310788),(135,225328059175747842285173432324),(142,873801142919995547),(143,963870387896049716),(145,873801142920011931),(146,1035897740129394743),(148,986394983572717723),(149,9408961004756474142907),(150,9187532508130364596278),(153,1878059873988960291),(155,129208120172745),(157,4686035974915774291972),(158,83418980863148113956872210),(161,963883583579685063),(164,981901275522916436),(166,11437936188888562958358),(169,11437233557518980227103),(170,210015244001311),(171,23576857594774246886965252),(173,115463853326510728799469599),(174,15827729771202034745366),(175,824256599485063327),(176,16040943774),(177,119857237680279),(184,15495837047796296753156),(186,1040455772629549224),(189,9445804952208749117608),(190,1319068),(193,8523413693780588830883),(195,4685914399168258334775),(196,15503630499),(198,12215287865),(201,1117009269243183173),(203,11946778787),(204,131406606549150),(206,17047027838),(207,1121514518205718697),(209,188186835202940982906828505092),(210,1914088669464338473),(213,188182603630526434778720468996),(214,13020602547),(216,109963646017594),(218,94569275629730),(219,140203236450487),(220,98967590576290),(222,1040439828905640104),(223,1878057675569782834),(226,140203773485214),(227,1153061706702373022),(233,1148518522038804630),(234,75264266333618397846036587),(237,819750801170038951),(238,1035923583082487970),(239,1035927981531652258),(242,7527145383217088184475),(244,1121523313224892584),(247,15435636760),(248,140202699579566),(251,963880279943479351),(253,140754602877135),(255,69822624248208382976475305),(257,9187518997331550044329),(258,8634062633576015929516),(259,828761848849703048),(261,136904634491092),(267,1342130966160039973),(268,1153061707239088311),(272,126456051998774),(277,122609909481663),(278,1747438439814627332),(282,58487938554180660040417698920708382724),(283,1148521271623344298),(284,11807303346649225904173),(286,1058467972921122988),(287,1769956437951479812),(288,1441211807900737568),(289,16711844027),(290,139103993028789),(291,1053937981793280162),(293,17114833131),(294,1783467236833591300),(295,138555109834872),(296,1153052360450621608),(297,103916332425365),(298,130303403532450),(300,136347495374903),(303,1441184869865873447),(305,16711893204),(307,9445881505703886545070),(308,1823999633479925764),(309,138555176943803),(311,1805985234970443780),(315,11585555197811786997810),(316,1040449725718405215),(317,131405465510039),(318,8671010170415716090014),(321,27717001307),(322,1369121227842879528),(323,213860246470686),(326,127006881923230),(333,623992506535463502887097114674),(334,968391031833305283),(337,1040455773166674121),(340,117659824545844),(341,7932973754488771240105),(343,9187514494833447731382),(344,1148547663124029642),(346,6247170344760028166065747717668868),(347,7010605014608973611157),(351,102761830983068566870712357),(354,140201558532279),(357,93701049016916505224740902),(358,210015244476447),(361,9408879919619531792553),(363,1711484419116605548),(366,581896200553249285580478816418),(368,9408897950512796254391),(372,217708537167902),(373,9150625514134081011862),(374,69825095983126),(375,20871897182),(376,963872587053187123),(378,5213151261726556463160351482372232),(379,8781690619464139595955),(385,138553901154377),(389,1878141240735129653),(390,1396182408629755926),(392,215509513912350),(398,1751936541212688388),(399,77077802691065819533222057),(404,1058470169394167970),(410,129208119845033),(421,534855081420124569127595991093),(437,1787965338231652356),(439,1805979736741134340),(440,208915598368813),(445,22972025741072761161400324),(446,208915598319661),(447,25636626463),(450,9298010279799171768371),(452,139101912670395),(457,1153052362262986925),(458,77682892826165798889537686),(460,1135037410910306460),(464,140201558532283),(466,126458467950694),(467,75263565330341245471998134),(468,8523418196279563821224),(469,139650796044470),(470,1121514519010992287),(474,16980475965),(479,1058448729051619482),(481,1540282755446251587),(482,1459212463790161989),(483,30830375736082308503060484),(484,94569275646117),(485,138550545391668),(486,8707921670763829485747),(490,8523413676736950714534),(493,909835989534859443),(498,6826119565521689288866),(499,11953868503918762827842),(503,112163609419970),(504,7969948313477736579208),(507,129208120066204),(510,572013783364026447),(511,7748727318113949533057877208006722),(514,11438017271274445127782),(515,100067639099444),(517,15772475558),(518,16040911006),(521,51509836397080758287290536007091552274),(522,129208119910569),(523,1035945575865450695),(524,139651399532665),(526,8633950029289935356063),(527,7158165462447820128407),(532,3136297798593279148036),(538,36059406915258315545822476846159413412),(539,206722414092372),(540,9372067506162419269800),(541,16980500668),(542,8375794703545371508904),(543,9298014799895232659605),(544,4685896366076239192089),(550,8634062623129380282530),(555,71636714043979869497786549),(556,932356736383549611),(559,119860459299015),(560,69824827408406),(564,3320792278522405650501),(566,7343049350197241128486661276581930),(567,193520355352608),(568,14228103192),(571,846779546229661850),(573,1711496515489841277),(574,9372063011360159899774),(575,1153052360316616880),(580,12988048106798344429600),(581,986391685037965466),(582,569483248557709473859642834972),(583,206723622051942),(584,112162871140533),(585,1751961284318208030),(586,52178446091567276756332043565258965045),(587,139651869827258),(588,1387141124380106772),(590,216059739471876),(593,127008827957397),(596,126456320434234),(597,8781650092566125297735),(599,878304192523108507),(600,1513254010252525640),(603,25234817145),(604,122607761776791),(614,10182981076688318988309),(625,1540300897388240918),(627,98966986522773),(631,1751946989861617668),(634,1765621069173366817),(635,129758144553130),(637,1787979085415464964),(638,1058472920656478411),(642,140204444147881),(644,616559127186074408215764787325),(647,6789226077374068842632),(649,193522569969695),(650,140754199945385),(654,1144016572014116915),(655,1153052362329940169),(657,23576045938027306682605586),(660,138555109113959),(675,255041340828965974745089818628),(684,1751970081485447198),(685,1067482319807004875),(686,1144051209114148989),(687,129207314636983),(690,14093884487747735240734),(692,1441268441071386683),(693,15385584476995954630706),(694,1040456322788008085),(696,139652943790294),(697,122609909481630),(698,15772065955),(699,76775017775283808136290474),(700,1148554808540119198),(707,38388006886666652814245892),(708,1144024262890971208),(709,1058449279075770522),(710,11806880046219618902071),(711,1896074272699867186),(712,140754603065503),(720,25692736060538478311809058),(722,127007418769566),(727,61662596385291913190097076),(728,129207516225731),(730,572007184414973977),(731,77077802691061421352493225),(734,3468379744108913549337),(735,64382458077957500022702242),(737,762655692143438054223627100164),(747,9408879919618994905257),(752,10256777031044749778965),(754,10182981046451346538517),(757,122609909481623),(761,16913219796),(764,1765455589385273416),(765,72241988714110318246510746),(772,1071983718196240553),(774,127242578785220564174970884),(777,1751948089373245444),(778,1540281106178695193),(779,1148544912935313583),(784,999919526820143266),(785,7600905337914900496554),(791,139104932782293),(794,25692219515670119061798916),(795,76473229046734922362273954),(796,14905469169396917846062),(799,222852178285389729306398310404),(803,15168192699),(805,1144051207033487528),(807,15168192695),(808,7896107283537109516347),(810,122610245099694),(811,14967029935),(816,140754468823227),(817,1720514707712622644),(818,66195846807381092850811042),(824,9445804952206936875181),(828,7017946483096730252800011519868932),(830,136353804124255),(838,1058467972921122978),(841,7969952817077162508444),(844,986399382089195682),(852,8670811985641483829411),(853,1720514706907291688),(854,8707903644818099069097),(855,1040444776909365406),(856,1071985917353828522),(861,14020660539472852377660),(864,9372080995514918576222),(866,2877912777172151762974),(867,1117003766786097247),(868,794832768786544435389847232562),(869,1139527817472065737),(870,1040442578087477443),(871,972894630520987810),(872,824258248953847956),(873,9187320822454331687062),(874,1387141674270367780),(875,1490733261054509060),(876,18790940677),(877,3547457),(878,15384854805890759827492),(880,126458467917914),(885,140204444131497),(887,127243058445614023782727747),(891,572008833413980182),(892,227055728476210),(893,231453774987314),(895,3252501),(897,118211795820740),(898,3252503),(902,3449113),(903,100063678734341),(906,3219739),(907,76773726363573865208463530),(911,117661972275286),(914,3186987),(916,14631469181),(918,3514711),(920,3285297),(922,3547451),(923,3416379),(925,3416373),(926,3449141),(928,14497259541),(932,3449143),(936,3416411),(939,229254751731762),(941,1153061708312985787),(947,210560503709728),(948,537330359618640486694688931999),(949,4685914399168258302005),(950,14698537114),(952,3252549),(953,3187015),(961,75262569062031781549850772),(962,846779546430947482),(963,38387342839918694645800982),(964,3449173),(966,128656686538949),(973,188022595969046),(977,3514721),(981,3449189),(982,56221729135171342276321428),(986,3416427),(988,3481963),(990,18858631262),(999,3800299527601094262825),(1002,3449209),(1003,1135035763588440154),(1007,1053968769662468258),(1009,563016481123041336),(1015,169328750534697),(1022,8120664089),(1023,15705358435),(1026,94909827262577444943003674),(1029,119860593516741),(1031,130305551278274),(1032,175925887434777),(1033,1878054926387961875),(1037,11363577187812560371741),(1039,13356519129057466269770),(1047,16980484252),(1049,544989436484976690),(1061,12215189561),(1063,103366442524835),(1065,130857387475139),(1069,15772180658),(1077,170982447603772),(1081,117661972283475),(1085,69824827531334),(1087,113262516822174),(1089,9150409311109021220904),(1097,12215083159),(1101,981897980142665818),(1103,102266125508775),(1105,1148547113099509926),(1111,127008761045161),(1128,13423149177),(1208,37782916629923850497703956),(1212,8523382158137434161310),(1213,1540282755446382662),(1214,208915598770229),(1218,126457260343368),(1219,3383607),(1220,15906726044),(1223,17114833132),(1224,1071985916682657955),(1225,9187406393047214530718),(1227,15772475570),(1230,1139541563380875466),(1237,117111143170203),(1238,1148548761293119647),(1242,140204712902863),(1243,140204712902846),(1245,25637412991),(1247,140204444598494),(1250,129208120066218),(1253,1342104578082299938),(1254,1724911646323154969),(1256,1017936125225369795),(1260,112161730027669),(1261,968391031363518614),(1265,1040449725718405270),(1266,562997786136993817),(1267,1387210943570026501),(1268,14027415752),(1270,3383679),(1273,136903694655657),(1274,3416405),(1275,824258248953872534),(1276,25703686200),(1277,1071985916481134748),(1278,27918278712),(1279,64382531563124441716531250),(1280,1058467972921188506),(1281,3383639),(1283,27649843256),(1284,125736255201705019327307826),(1285,25636626523),(1287,1121513418693976233),(1288,140754200223957),(1289,136903694672053),(1290,136903627808952),(1292,3416445),(1293,140754603008190),(1294,118761551667395),(1298,140754199961781),(1301,25301082206),(1302,69827109306424),(1304,136903493492920),(1305,855787295844245658),(1308,25636626511),(1309,1144036913717887150),(1310,207261968826400),(1313,3514649),(1315,3416421),(1316,28723585080),(1318,15772475590),(1319,1144036913717919918),(1320,777511577262185825677240156188),(1322,4685954936513512472608),(1323,1040432131384615062),(1324,1071983720075550921),(1326,1153061707843297487),(1327,25636626519),(1328,1148521271623344282),(1329,1071983720075288745),(1330,126457260458038),(1331,136903694672041),(1332,3449175),(1338,572013783364026441),(1341,140204444573918),(1342,572025879401316412),(1343,130857656180934),(1344,188421),(1349,129208119943349),(1350,127008761372879),(1351,6789226075724801400982),(1352,25233924151),(1353,25233924149),(1354,1071983720075485385),(1357,13423149159),(1358,15436677288),(1360,7010605019008362463400),(1363,1396148323836420134),(1364,112712626946228),(1366,71939757146614470708412578),(1371,136355481845859),(1373,208915598770235),(1375,9408879931715770310831),(1377,117659019305046),(1378,206716306628633),(1380,1396182408629633046),(1381,69823804871354847736512678),(1382,1387175209643450404),(1383,7047484994707095077000),(1384,1441184320042999840),(1385,193520355377177),(1386,1396172513293557801),(1387,11363460092572981239833),(1389,170427993726998),(1390,11363464596172743024660),(1391,12214280245),(1392,1139534964834451639),(1393,11363757330148522106900),(1395,93090424309049696622772249),(1397,25233924121),(1398,208915598762044),(1400,138549740404839),(1405,127006882062499),(1408,1396148323836420118),(1409,69827109437496),(1411,138551887888487),(1412,1261054628464893974),(1417,767592345487607844760214749240),(1419,12617996332616766644249),(1422,842274297670394025),(1425,1441220604195168281),(1426,1387141124581662740),(1427,767592345487607775483398602793),(1428,1878095056884686898),(1429,1071983720075174051),(1430,11806753976772442693684),(1431,102265051635863),(1436,140204712976606),(1440,102266796671027),(1441,1040453574143418569),(1444,229256563884091),(1445,136903627808916),(1447,15168135351),(1448,231452701007907),(1449,572025879401316411),(1451,11363464597822077575204),(1452,66524480471071),(1455,139104127262869),(1461,8191327264457543295155),(1463,851282596235452572),(1464,140754602647727),(1467,1121522764475736245),(1469,128657827389637),(1472,139649252049017),(1473,1414163272303042586),(1474,8523251547150365376681),(1475,126458065264724),(1476,932355637073445000),(1484,13355938164705535516714),(1485,1058450378654703779),(1486,1720444883825385566),(1487,1071983720075436227),(1492,11437233557518980358191),(1494,46733204037657),(1495,1540282755714834502),(1496,1540300897656692806),(1497,11437481256048577101871),(1498,1067481766225600674),(1500,1004406083547447455),(1501,116561655308372),(1504,14647093112288856678418),(1508,140752455327920),(1510,138552223965364),(1511,175925887410201),(1513,140203236311206),(1514,8781713147908308115632),(1516,1441220604195176496),(1519,9408807860376494784662),(1520,136354072600696),(1521,8707921659766834151599),(1522,139652608213087),(1524,11363577186163293044765),(1530,119858042708058),(1531,117659019452502),(1532,1121526613773295805),(1535,140754200207561),(1536,1121499123834806441),(1537,572011035054719026),(1538,27918327902),(1540,14131205879983705538667),(1542,136354072313897),(1543,15436415097),(1544,1878054926186668085),(1548,1022421581367271574),(1549,572025879535648827),(1551,1148547113099649225),(1552,4685968444563615531058),(1553,4685954936513512489010),(1557,572004985458827289),(1561,1878059874593038386),(1563,210564866203708),(1566,572017629775437850),(1568,170978017976361),(1569,116559507824724),(1572,138555109474428),(1573,14020939695025690132525),(1575,127248593063336578107744306),(1576,1825538196356770724629394328084501),(1577,756652569845366807),(1578,175925887434783),(1583,9371999958214516793416),(1586,175925820301337),(1588,136355146301539),(1589,170427993727014),(1593,103372529342764646612525138),(1595,117661368910023),(1596,128654940856372),(1598,172627285418010),(1602,10182981049200192692242),(1607,117111142981787),(1608,9150639029325103300719),(1609,12080865429),(1612,8781690634857772146863),(1613,1071983720075288751),(1614,1121514519010902171),(1616,138549740404857),(1617,130857387614403),(1618,15772115107),(1619,15772082339),(1624,118761551462555),(1625,13624737989),(1626,118761551651016),(1627,968380583385489559),(1628,175925082005529),(1630,83419239239165634297397269),(1636,126455917781044),(1637,118211795853513),(1638,120409946628250),(1641,136351657132089),(1642,98964167139380),(1643,229253677752355),(1645,999917329072120009),(1646,71637488735172821102379162),(1647,855786745484386458),(1651,120410080764061),(1655,138554371817629),(1659,210015244476503),(1661,66526829314104),(1662,1540300897656692758),(1668,17181941947),(1671,115463853326510728799469615),(1675,1144045709810909342),(1676,136903627808964),(1678,8120606749),(1679,1071983718196175017),(1680,1139513522209980564),(1681,69520023853916902279889046),(1683,1153061708312830135),(1686,130857722060849),(1687,210015244607591),(1689,1878086260791664695),(1692,1540287703517159497),(1693,1387139475112828948),(1696,127008761307339),(1699,140754199961769),(1701,7896134315035445149847),(1702,572011034853433394),(1703,124808261599429),(1704,130307363242181),(1708,7527113854721228750996),(1710,8707921669112951423148),(1714,9335124487216131555484),(1715,563009331009093657),(1716,1067454278904684692),(1717,122060489220291),(1718,130306423758996),(1720,9334971335138765807764),(1721,103915929772194),(1722,1139541563380678826),(1723,1071983718733037726),(1726,127007486189734),(1729,1724911646591606810),(1731,17114833083),(1732,138553096585302),(1735,117655865049145),(1738,17181941941),(1739,6936804533563976655011),(1741,140204444393673),(1742,12214804537),(1743,1121513418693992617),(1746,8523224525002509721750),(1748,71939794188730202393526444),(1749,1148548761762881719),(1750,17114833077),(1754,69823657405488098287272086),(1756,8523364145386782736542),(1757,1040435979809628329),(1763,8523418197381021769911),(1764,8781690634858913095846),(1772,1724947380451057689),(1775,9408879927317589729454),(1776,1071983719337238694),(1780,842270998262964375),(1781,5152311451789907329214400867582106),(1784,1035945570563047519),(1785,1144052858179518559),(1787,15503679651),(1793,4685968450062046216266),(1794,102265185853589),(1803,138552223965370),(1815,1071985919098577069),(1828,1017932277471527099),(1829,75263712913305982071062686),(1830,1860115304401256575),(1831,8707921672961711890605),(1834,122060489162949),(1837,122608030015637),(1838,210560503709721),(1842,7969961822627082551445),(1843,1724911646591565866),(1844,4685896366076507537434),(1846,131407344656581),(1850,138553901154425),(1851,986394981894971547),(1856,106663500767381),(1857,846777347407683748),(1859,1144013269855313977),(1860,963872583362273338),(1862,106663500800151),(1865,102266662002749),(1866,138553900974165),(1870,113811936993429),(1872,8523251547150365376687),(1875,70729171052474814881349786),(1877,15435874337),(1878,38387342839918694645801010),(1879,8634112146777865838632),(1881,8191340774156578275486),(1882,71335294344902343807885467),(1884,140204444180655),(1885,129758144454851),(1891,138554169589859),(1893,116560447381558),(1896,15168102581),(1897,1116991672023973949),(1901,70729097265500169176367258),(1904,1117010369627881668),(1910,116561655341128),(1911,136903896236219),(1916,117111143178397),(1917,999919528095285428),(1918,8671010170415783207082),(1920,11275280441),(1922,1441182670641168413),(1924,25502392365),(1925,139104060276917),(1926,17114800312),(1929,9150512907099087233144),(1930,21542985822),(1934,1058448728917385385),(1936,1071985918628880557),(1938,842274297536159913),(1941,963880279943667784),(1942,1441218405171896368),(1943,172633727918133),(1945,1153058406019793064),(1946,1053962723623387284),(1948,1860040527677186101),(1953,140204444541150),(1955,4685954936511230574624),(1959,1135043461243666541),(1961,128658296864874),(1962,206723622551673),(1968,17046683681),(1970,93700901641122298884218921),(1973,999919528296767670),(1977,846777347407716521),(1983,1441268441474826324),(1985,9371999958213174616116),(1988,9187537021075908370600),(1994,136352864600167),(1996,1035932929870848162),(1999,3568263526443506216376050355430193412438188050),(2007,860290893458129044),(2009,21542985815),(2010,572004985391718425),(2015,139654889898110),(2017,9298059841390004117690),(2022,128658296479850),(2023,1720444883825385559),(2024,139653412798585),(2032,1071985917487825005),(2040,25234423929),(2051,74960116241694540401262756)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2454614 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ca167c145077d 0x248c6cd868300ca 0x13404588d70baa 0x19646b8c0d009b) (w 0x23e321808f04a1 0x9061bc82410fc5 0x48467380a70915 0x261c01a40a78186)) (q (w 0xd63e987d1037e 0x181433289e90ce1 0x187c10e8f21079a 0x20411e8ca502c2) (w 0xe8c32481c6837f 0x1320e3c6b70d66 0x154c2a680bb00b2 0x23521e6c9410663))) (q (q (w 0xcc449f442f8662 0x1926299804c8917 0xcc41548dd91179 0x75435146538142) (w 0x14542ed8d470ca6 0x194e32480590176 0x194c39480590871 0x17547954439944a)) (q (w 0x1924338c0590176 0x10bc21c86890a0e 0xae479944398ca6 0x3caa324c4390ca6) (w 0x37c410585070b9e 0x192415486890036 0x194c21780590176 0x122c4358ad48c93)))) (q (q (q (w 0xda4329842f1e86 0x71c01e84390142 0x71e2a5864917ca 0x1d1c21cc60b1691) (w 0x6ec44f8aa709ee 0xcec2c9840b0726 0x1d1c21c866c8727 0x37c43e78ad504fe)) (q (w 0xda405d830f0726 0x71c1e68a7b0142 0x2c8c2f0430f8a96 0xba403987050662) (w 0x56c51c8a810386 0x1fc46f88b01154e 0x3c41c987470ebe 0x10bc28a82a90612))) (q (q (w 0x2ec0508299061e 0x152c0e383cd14f6 0x28946a3800282b7 0x1fc2174c54b14f6) (w 0xa6431586a30ad6 0x2ec17480a102b6 0xf342a58a7b17ca 0x141c0df415b838e)) (q (w 0x56c01e8eef0d12 0x71c1e68a7b17ca 0x3294346415b8a96 0x302469741bf8a96) (w 0xf340e3c54b0c5a 0xba602c80bb037e 0xec09d802112e1 0x10bc184829106ee))))) (q (q (q (q (w 0x6c04282a90176 0x6fc05082e91be2 0x4a2010c0590176 0xac36981951ad6) (w 0x2042a589930a4e 0x348a09dceef169e 0xab401581290b2a 0x222174c54b0a4e)) (q (w 0x4ec5a782e9032a 0x19c421742e98042 0xc3e2e48df08613 0x1a4c1878df70c41) (w 0xcb4184820500ba 0x10bc2a582e90d0e 0x3bbc0df80210276 0x860ad80590176))) (q (q (w 0x4ee02c81c70175 0x2ec09d80851be1 0x34ba09dc3cd00b2 0x30f20dfcdf1186e) (w 0xaa40858aad0c56 0x193c1528a0108ba 0x16405d854b0d02 0x3bea0e3cca7007a)) (q (w 0xe5c3c142e98572 0xaa41038ef900f2 0x19fc2cc8e5505d2 0x35409d8ca7038e) (w 0x842a58d9f0092 0x21206ac32f0d22 0x35606a820b082a 0x600d80010551)))) (q (q (q (w 0x16405d8021007a 0xf41b481bf01aa 0x4ee02c80bb0042 0x402c8f890005) (w 0xf406a813b079a 0x602c80bb0042 0x1d1c39b854b04ed 0xc00d8df115aa)) (q (w 0xa6402c80bb085e 0x8401e80010142 0xec0ea8c1a81ab 0x4ee02c80bb079a) (w 0x149c72a8e771d65 0x283c09d85750b62 0x82c010803d0a96 0xcc42c6413b81aa))) (q (q (w 0x4ec15480f10ebe 0x40508021007a 0x102c0ea83cc8277 0x1fc463586a30376) (w 0x6c15480f10e8e 0x405080d50276 0x16405d8021007a 0x435f8be48003)) (q (w 0x5140b1402182b6 0x3c635f8a1a81ab 0x7ec2b784f10d5d 0x190c34480f1137e) (w 0x28442f940f18d7e 0x40a09dc6bf00b2 0x40e3218f430cae 0x4ec08185cf12ad)))))) (q (q (q (q (q (w 0xa6a081c8df1256 0x13c28289090522 0x13409d89450986 0x40c37588f500b2) (w 0x17ca027c92b0606 0x1afc027805917fe 0x40e13881da809f 0x24e47778bad0079)) (q (w 0x56e0c480788277 0x80c07bc04f01ed 0x297c4a241bf8036 0x1fe436d8cb8838f) (w 0x1ef408481ed038e 0x7562ac822c838f 0xbd46f98741038d 0x2ffc06e80fb060e))) (q (q (w 0x175449585071462 0x25940df88df008e 0x2bc2027c8c7009e 0x376027895714ce) (w 0x255c06e8507160d 0x1aa2027c0f7009e 0x48c1ac40dd8392 0x13c10585f281ef)) (q (w 0x23d409d85f2837f 0x231c02781bf0036 0x5f209dc01d009f 0x1c54188417d828e) (w 0x2afc0f841bf822e 0x7ec0f88266838f 0x7b635f81db96e2 0x1afc01f80ef0af1)))) (q (q (q (w 0x99e04c82e681df 0x1de20a1cd410285 0x1d04039427786d6 0xa6e21f84dc80e7) (w 0x11dc2bb8e8d09f1 0x399426f42e78cca 0x804337842d0866 0x88c1738d7317f2)) (q (w 0xeb400781610512 0x329414d8f99005e 0x67e0cf80b114ce 0x67c01d834b0259) (w 0xc1c05d82b90a12 0x8063488a670d1e 0x2b8c45a8c2b11fd 0x2e435287f30e7a))) (q (q (w 0x804010837709ba 0x299c34783070176 0x23f40a484408403 0x33320a4c20b1176) (w 0x137426d808b1926 0x2ec0a482b90a66 0x524100853f06ee 0x2ec1bb853f14ce)) (q (w 0x45614b81148117 0x1a920a4c53312ad 0xc4c100c9f919f6 0x93404c8bc08537) (w 0x261c11c830d179e 0xb0c3ed86db0fa2 0xc4c14887d30e76 0x261c0a983b885cf))))) (q (q (q (q (w 0x54e3ed86db0fa2 0x2f4a0e1c1c305c9 0x129416242e98812 0x2ce43218a1b0c12) (w 0xc0e6208f6485eb 0x23f2184c2a5132d 0x2422186c53f1b36 0xc3e47e853f003a)) (q (w 0x74484830d0115 0x2994507850711c6 0x4dc096430d861e 0x14fc47e830d01a6) (w 0x34e34f801d1212 0xc3406980f11215 0x29c34b8eba81a7 0x242c7da88f8814f))) (q (q (w 0x191c1e7897881e3 0x21419a8593149a 0x13402c80f10102 0x238c29f88fd0a66) (w 0x23fc00e801b1212 0x34e45a830d01a6 0x25f478681051215 0x34c47189090666)) (q (w 0x2840a18fe1003a 0x6c1998a151462 0x164c2058a4d0206 0x242429f88fd025a) (w 0x3c6069801d081a 0x40e06983331e19 0x240400e85331211 0x40c001803d0102)))) (q (q (q (w 0x242400d853f11fa 0x3c607880d3003a 0x39a081c05309b9 0x34e06988cd01e2) (w 0x39e6d68d871681 0x198405380b10c6d 0x1db4111800e814f 0x3aec058812906be)) (q (w 0xbec56540f18102 0x152c77d8be4820b 0xc3620484fe825b 0x2532187c327117d) (w 0x2522198c04d0b8a 0x174c2e288d7082a 0x240419ac04d129a 0xb0457682911296))) (q (q (w 0xe4e01d897c8697 0xeb64db89b50589 0x1f6c36d8c65117d 0x25346d688ed1526) (w 0x1c1a1e6c913009a 0x3ae07582850e62 0x2542216cac5117d 0x27b44a786a5079a)) (q (w 0x2a4c3e987d1013e 0x10be489804d129a 0x4e427a809b00d9 0x15841db83b918fa) (w 0x1f444f6873712a2 0x1cec16187db0db6 0x244c14983630fa6 0x1b6026894d0636))))))) (q (q (q (q (q (q (w 0xeda219c72f0509 0x17342a882390d8a 0x24044a481530386 0x152c03683ad1672) (w 0x253418d8293085e 0x261c39d8363009a 0x253c3ed86db0fa2 0x1b648987d3013e)) (q (w 0x253c56883ad1201 0x1f4c3ed809f0db6 0x2534217854b085a 0x27f2216c33b009a) (w 0xc6c1d6894f013e 0x248a21cc04d129a 0x2a4c4a644418ba2 0x3fc075448b809a))) (q (q (w 0xedc12f81e30132 0xb0c5538b010472 0x1cec4c386db159a 0x1f443ed806d02a6) (w 0x10e4480848b0fa6 0x1344a6831b085a 0x1b61b182930676 0xcec036854b085d)) (q (w 0x9740a88c5080db 0x8e41db81eb0272 0xb0c1a18c7d0772 0x1cf439b86db159a) (w 0xc6c3f987f10ff2 0x6fa04cc3630526 0x9940ac809b026a 0x1cdc161834318fa)))) (q (q (q (w 0xa4c3b0875f0e7a 0x5e42f2409b86c6 0xb0c24a8c7d02ee 0x122c3e9873b0e6e) (w 0xedc0aa84930dfa 0x1a9451c809b0772 0x1b44a880990d46 0xa4c026894d0636)) (q (w 0x3541ab406d86c6 0x23b419088be8133 0x22fa04dc04d129a 0x3ae026894d062a) (w 0xb6c6b48b1d072d 0x4146be84a3001e 0x295c0e88cef02d2 0xa9419a86ad1b76))) (q (q (w 0x248c4a480eb1202 0x1344a685d10b8a 0x2fd404d83070d22 0x1b3a04dc04d129a) (w 0x11640f240eb943a 0x874034800f089e 0x3541af40698446 0x2aea06ac2ad0c46)) (q (w 0x190c6d540ff8076 0x134342894c826b 0x228c24f82b08273 0x2aec4a5860b05c2) (w 0x4e43e98a1915da 0x2ce44a7809b06d2 0x1f5a09ac1351226 0x4e64a78abb132e))))) (q (q (q (q (w 0x4d609a81d100c9 0x286a0a8c39f0799 0x5460a881538d7a 0x23b41528a190271) (w 0x26c34287d30616 0x5444a7804d129a 0xe7c6dd80648273 0xd2a032c1391226)) (q (w 0xc140e888d7034e 0x1a143e9873b1432 0x244c1cf82ad0136 0x23b44a783770272) (w 0x1344a6815100ca 0x1f5c20a88d68273 0x13144be82c10346 0x364275867b098e))) (q (q (w 0x20942a285430272 0x280c3e9873b1432 0xddc04d86850fa2 0x54403288ed129e) (w 0x71c49e804d129a 0x1592032c1350a96 0x1f444f689871a1e 0x51400a41358aae)) (q (w 0x36ac11181f0802b 0x10441464139846e 0x56626d85f282a3 0xd5c09182231135) (w 0x68e5cd80b106b2 0x253418d87d70fc5 0x176c1bb8691009a 0x117c5e681a2837f)))) (q (q (q (w 0x9f42dc83a30806 0x164c54a82b10016 0x182c31e83311292 0x122c3e98a1912fa) (w 0x1b448982b91246 0x24020d1c94b0d22 0x20944a4806505ce 0xc6c342837712a2)) (q (w 0x68a032c04d129a 0x194026894d0b96 0x133c0df85450a86 0x244a032c9510e52) (w 0x112a036c06d1b0e 0x1b44a841a384ee 0xf9a032c065129e 0x36b4476406d88e6))) (q (q (w 0x31a0dfc95100ca 0x150c126801f0dfe 0x290c36d82410a8a 0x5e434287d90fb6) (w 0x1344a68825117e 0x17440f0809b099e 0x253c026894d00ca 0x1344a68bf5037e)) (q (w 0x110200fc1bf0be6 0x17144a480659686 0x984188849d1262 0x27b436d86a3077a) (w 0x15ec34287d10fb6 0x152c5f285570aaa 0x8041b2869f104a 0x7c516804d129a)))))) (q (q (q (q (q (w 0x294204dc04d129a 0xecc38a823f0462 0xc3c04d40c789ea 0x99a04dc04d129a) (w 0x5041c0409d813a 0xee4249823b0eb2 0x1a143ed86db077a 0x253419382b90d22)) (q (w 0x161a0dfc179009a 0x1b6c1de82610a86 0x1a1467d87db06f2 0x2534193801f104a) (w 0x253a0e3c179009a 0x1a9435181c7037e 0x7c1bf88bf0136 0x22fc1938a0713da))) (q (q (w 0x253204dc04d129a 0x10a2032c04d00ca 0x2f3c1de837304c2 0x24c40dfc31b02f2) (w 0x194026894d104a 0x28e449e854b117e 0x1b6c52f86a50d46 0x1f444f6837f0fb6)) (q (w 0x7c04d88ed0916 0x3cc6da8304803f 0x265c2cb8595083a 0x1b82032c2ad169e) (w 0x7e026894d003e 0x17e2026c59b010d 0xdd41614087847e 0x26e237822d027e)))) (q (q (q (w 0xb0c0bc81770189 0x282c48e83630772 0x1324265836f0e02 0x27b43e9873b097a) (w 0x3163ed86db0fa2 0x1be42c08a0b12b1 0x3163e889ed018a 0x257c6198531021d)) (q (w 0x282c48e847d18fa 0x6840d386ab018a 0x1f4c39b80230352 0x31634287d113da) (w 0x69e224844506f5 0x24620e3c0bb12c5 0x15427041e3807a 0x8de34083d303cb))) (q (q (w 0x16642fa811d06b9 0x90615689968477 0x115a12fc533003d 0x97c09d42678922) (w 0xf5c725802a84ef 0x15c17f8ea70252 0xab412186810102 0x9f6600832f04ee)) (q (w 0x16a2170c02b0ed9 0x317c4938e0308d2 0x16a42108ad28617 0x3a0c0cd830b03de) (w 0x4a41a682370076 0x1444267876d0242 0x13c00084850afe 0x1a043698195003a))))) (q (q (q (q (w 0x3694726879d0f4e 0xab4040899305c2 0x9dc50a80590176 0x9f41218d9f065e) (w 0x3a9a0cdca9d0003 0xe20f7c2ad1d42 0x7bc01cc39b0eda 0x66c2cb85950252)) (q (w 0xab412186810102 0x66e1218a3104ee 0x204094803919bd 0x81402e8693055a) (w 0xcb4121850704ee 0x139c26e40398336 0x141c102805d0072 0x9dc0cd8243065a))) (q (q (w 0x4a457d8a9c8073 0x1db4090823700fa 0x90c040839b001e 0x9dc01c8001055a) (w 0x2a7203ec19b065a 0xc140ca81290b2a 0x10fc5a580010056 0xe40cd832d00fa)) (q (w 0x7415682430d02 0x1f421f8f3504ee 0xab400e819b065a 0x9dc2af82770486) (w 0x67c1998a308003 0x42b982af0a06 0x3294053808100b2 0x14ac22e86470b26)))) (q (q (q (w 0x164000802f0a4e 0x124422a852a8057 0xec401582730f0a 0xae00080590102) (w 0x13a01cc1c51a2d 0x97c027407d8a66 0xae0158276814f 0xbe01784a1137d)) (q (w 0x1814017880b09c1 0x4740b280391312 0x216c6528129015a 0x4015835306a2) (w 0x138428386b08057 0x324c15b402f89ba 0xac15380b100aa 0x2b41af4039805e))) (q (q (w 0xbc01c819b90b6 0x216a017c02b1322 0x12843b6869906aa 0x874040823d001e) (w 0x264405380398446 0xbe00e802f0056 0xe9a053c57102dd 0x4a0cfc3e9079e)) (q (w 0x2fe41ad898900ba 0x140c017802b0be2 0x2c41e88e4e83df 0x2d2c0cd82378cfe) (w 0x140c015821d09b6 0x3ad20cdc1ef194a 0x2b442d859908a6 0x216c1538054847b)))))))) (q (q (q (q (q (q (q (w 0x191a157cb4b04fb 0xabc15bc0b10bf6 0x66c0318b4b047a 0x7bc652802f0056) (w 0x136c02f819e8337 0x47415b419f8a06 0x4652819b033e 0x1a220cdc02f0056)) (q (w 0x5820cfc1c5072a 0x67e0cf857102de 0x216c1a7869d00f9 0x32943038039003e) (w 0xac01782b70b32 0xe41e884e08073 0xe6015802f056e 0x105c007864d014d))) (q (q (w 0xf6c26d84a70a0e 0xbc15b885b0336 0x13640cf40a78056 0x2cc11185fd014e) (w 0x52c0a3835b01e2 0x32940cd80010072 0xac01782b70b32 0xbc15b827d0073)) (q (w 0x8dc03140a78056 0xe405384e107d6 0xac01782b710b6 0x13840a580548073) (w 0x77c21a868a80ab 0x190432e865f09ba 0x18c0dc814b138a 0xd6c12b805507d6)))) (q (q (q (w 0xa9c01c85f10bde 0xac00082b710b6 0x582015cca5005e 0x2624017802b0232) (w 0xf4415381e48073 0xd542cc80390c0e 0xf44647802b10b6 0x16641aa80390c0e)) (q (w 0x58201cc02b10b6 0x329401580390246 0x19fc11d402b805e 0x74015826a805f) (w 0x2c2ad8efc8057 0x170201cc5930446 0x3c3433984a503ea 0x3ae43ad812b04a2))) (q (q (w 0x1563218f430d7e 0x216015808504ed 0x37aa03ec01d00f9 0x5d433f85950252) (w 0x2140f440a78106 0x6f477d40b38002 0x2cc50a85730036 0xac0428df7014e)) (q (w 0x15403e801f0102 0x15cc31082430002 0x37dc05380b3142a 0xac03e801f0102) (w 0x402a80850486 0x1540f6808a80ab 0x90c317804f0a06 0x110c64e852a80fb))))) (q (q (q (q (w 0x2ec2998e03003e 0x27cc0f688f11f06 0x13c01d85030ffe 0x154121802b0c5e) (w 0x7ac65c407d80fa 0x1b6c1ee88c10b52 0x1fcc3fc8d190f56 0x1f43ff88d90d46)) (q (w 0xec02a81ed0176 0x7402782430056 0x5040c081aa8103 0x1a5478485e90b52) (w 0x1eac50c87b507ba 0x1fc42358d1900e6 0x1a8c70188090fe6 0x1ffc06985c91ea6))) (q (q (w 0x40f680bb00fa 0x140c015803b00aa 0x20400e804f0486 0x1cc2e48eae80e7) (w 0xac0f680bb00aa 0x37c0ae408180fa 0x15142a1810b091a 0x195435284770fee)) (q (w 0x3dac11783830a96 0x14cc0bc801f040a 0x18c41538a9d1182 0x2044a980f90c66) (w 0x15400080d300e6 0x13c0f680bb00fa 0x90c281802b003a 0x15402c83a480e7)))) (q (q (q (w 0x2ea03ec01d009e 0x4069807d024a 0x1f602a8073127e 0x366c54d40818b8e) (w 0x8c2e481aa810b 0xfa422685a902fe 0xde43d584db07ba 0x150c2a2801f06ee)) (q (w 0x14cc53e87f30a0e 0x21405d8a5f130a 0x1f402a87ff0102 0x13c010802b0076) (w 0x47a011c073003a 0x7dc53e8a0f06ee 0xac01d800101a6 0x1cc00e804f0042))) (q (q (w 0xae02c825e8003 0x13c3418001038e 0x1f42e38023003a 0x46cd81c68047) (w 0x1cc34180811242 0x1f40118ac30046 0x600e826b00e6 0x4ea011c18b048d)) (q (w 0x1ac426d40558056 0x1ad428181f104e6 0x29ec35f863d01de 0x314c58940738002) (w 0x34c14c8b271602 0x1ea03ec001007a 0x4325408187f2 0x17a401885e6810b)))))) (q (q (q (q (q (w 0x29e29886788063 0x2dda03ec2ef00f9 0x212c03e40b38036 0x6c7c4807d8176) (w 0xa2077c04f0042 0x357403c84e11f86 0x2d4c299860b003e 0x3bc05982070a1e)) (q (w 0x1afc05d80210092 0xa6000803d009e 0xa432885c70809 0x8435287f30e92) (w 0x13c35f80bb0036 0x2cc50a8001007a 0x3ba059ca110053 0xa605980290a2a))) (q (q (w 0xa43758f8900e5 0x276a014c01d0036 0x6b45b584010972 0x46008802880e7) (w 0x44039885b0205 0x1f2008c0290a0e 0x1ce0278d9b0042 0xa45078011003a)) (q (w 0xa42838a130036 0xa610582628023 0x2822008c01b0022 0x34c03982991692) (w 0x28c401d8307065a 0x2ec5078507009e 0xf402c820b003a 0x9dc008801b0002)))) (q (q (q (w 0x7a00dc01b153a 0x1bac00d407380b2 0x2ce010813a80fb 0x74027803b16a5) (w 0xf403e80bb0166 0x13a008c0110002 0x7437589f30aba 0x214008c0110036)) (q (w 0x27c602401b80aa 0x216000803d00fb 0x312c1a285430c7d 0x286439b80e10a8a) (w 0x14cc33d84c708c2 0x198c53a83f90fe2 0x23bc45988e711d6 0x140c0108085101a))) (q (q (w 0x3a4c01e8a671b3e 0x2ec0088001009e 0x8403e811e810b 0x860088001007a) (w 0x140c364808b1659 0x34c5a0818d0042 0x15405d801b010a 0x7402780110052)) (q (w 0x1424010401b8002 0x2ec000801d009e 0x6e00d80110406 0x23a404f875f0ad1) (w 0x401e80110036 0xc00e804f0a7e 0xac000803d0022 0x29a000c01d009e))))) (q (q (q (q (w 0x1a140e34011821e 0x7618d8cd48037 0x864ab80010a51 0x1802014c0011891) (w 0x3da01ec60300d2 0xa5c0d3404f8162 0xd5c00a835e80ab 0x58a034cde9002b)) (q (w 0x176753822900ba 0x35dc24d8aa10cdd 0x16542d9841d1b56 0xc14340819503ba) (w 0x17ca03ec2ad073e 0xe6416a84911ada 0xbfc02c8bb506ae 0x1f467782ad073e))) (q (q (w 0x36ac32e8218810b 0x64400a835f02ce 0xc1402c807d010a 0x258200ac2ad073e) (w 0x8203ec05917c2 0x74402c801f0a66 0x54156839f060a 0x3a9c02e8098802b)) (q (w 0x840cb80688043 0xab402c839f002a 0x9d432b8daa802b 0x164041839f01aa) (w 0xf4c0ac4021802a 0x840798b4f09e6 0x35413a821f1b56 0x54041839f00b2)))) (q (q (q (w 0x1f7c0a280168043 0x9c40ec835706be 0x1fc010830503a6 0xe7c1568059002a) (w 0x860008338802b 0x241a02ec0011f29 0x1a60008d9d04b2 0x36ac09c82cf03e1)) (q (w 0xe4546800e8107 0x4125807c8073 0x2a5429980ae80fb 0x16403e824b003e) (w 0x334c52440858c7a 0x130c2748a8b0e5a 0x3282045c0011b12 0xbfc1b083070fc6))) (q (q (w 0x22c1568a61082a 0x1ae40b3816b0a96 0xfcc04283a11aee 0x16400f86170b72) (w 0x1f4305824b0c7a 0x92c73a807c810b 0x22e02c801f0a66 0x14cc73a4085810a)) (q (w 0x255c1c280348133 0x1a1441a89451212 0xe846698533090a 0x4741af8491073e) (w 0x16642c985f5005e 0x7c042867f0b36 0x18744c4824b00b2 0x328201ac00100fa))))))) (q (q (q (q (q (q (w 0x12446b98f99200e 0x17d4017811d06be 0x19fc2cd85990b26 0x20c03e861d0496) (w 0x76c334863d1312 0x255a017c001006a 0x16401785c50072 0x18f44d6807d0496)) (q (w 0x164c01c402f806a 0x7c299802e806b 0x1404407402f80b2 0x230201cc4dd09c2) (w 0xdbc38340838b8a 0x2712042c0e907f6 0x22c2ad840b113e 0xbe02c861f005e))) (q (q (w 0x102c44f806109f9 0x18f42c9860300b2 0x16e2045c02f0562 0xca45e640b38286) (w 0xe8422f80b1009e 0x2a542dc80930806 0xac42c9824b00b2 0x22c005863d009a)) (q (w 0x164c15880b3005e 0xd2017c02f0c7a 0x164045802f135a 0xc9c460402f8c7a) (w 0x16404c801e806b 0x92c017807d009f 0x16629988f4805f 0x28b203ec001049d)))) (q (q (q (w 0x44aa408b8626 0x26600088c48127 0x24da059c00111e5 0x44a140bb8002) (w 0x356000850c81a7 0x2582070c0011251 0x436140e98002 0x3c6000890681df)) (q (w 0x142a07bc00112b5 0x441840f98002 0x46600088dc8207 0x2ada08ec001066d) (w 0x4441411f8002 0x49600088048247 0x3b4a095c0011dc1 0x462741398002))) (q (q (w 0x50e0008f128277 0x2fa0a3c0011e9d 0x40c940bf8002 0x576000847c82b3) (w 0x12a0b1c00118d1 0x4175404b8002 0x1be000806e82eb 0x1b1a0c5c0010d75)) (q (w 0x433e41918002 0x65600083028327 0x3120cbc0011921 0xd8c73340018002) (w 0x66e0688038818b 0x7642ca80f30609 0x7fa0cfc67f0b2e 0x182453183d70cfe))))) (q (q (q (q (w 0x6e6296801e8357 0x5720dece87038d 0x165c0c1415d805e 0x71638781028307) (w 0x188a0e9c6450a3d 0x16546e441dd855a 0x37615980dc83bf 0x35620f2cbf701a5)) (q (w 0x9431a41e980c2 0x41617c8104804b 0x7a0f5c455003d 0x158c00f41ed88ba) (w 0x7d622d801e83df 0x7a0fbc567003d 0x49c00f41ff88a2 0x486090801e824f))) (q (q (w 0x7a08dc11b003d 0x39dc00f41298252 0x816293801e8407 0x7a103c525003d) (w 0x14442b8401f8a56 0x4be288812e8417 0x118a10cc51108c9 0x144400b421f8a22)) (q (w 0x4161798104802f 0xf2117c6bd05e9 0x1846b8403d809a 0x8de19582dc80c3) (w 0xa320a8c1d102a1 0xe3c046423b839e 0x1ab46b480630c52 0xf5211ec32b082a)))) (q (q (q (w 0x385a121c59703ae 0xe6c356823d0c4a 0x128c007841f05b6 0x35f408281690b2a) (w 0xa94121830105fa 0x1af401983ac847b 0x90e66480b28067 0x39a123c6850165)) (q (w 0x16435e8a1b058a 0x92e1218073090a 0x2d643cd82810a45 0x23ac46583b70ffa) (w 0xcc11783610542 0x39c34d88e505c6 0x92c03986bd1b0e 0x1f6c36d87d11406))) (q (q (w 0x90c059801d048e 0x2ca02cc07300b2 0x6dc47540e78ba2 0xbc63c87570986) (w 0x27f4121805900e6 0x101a125c0b3003a 0x23a46ef86591a3e 0x91c3e98757097a)) (q (w 0x1cc60f840918f2 0x239c02c80b3003a 0x1d5a073c24301ce 0x1a143e9802f18f2) (w 0x92c07388eb0986 0x164059801d00e6 0x39e2e4811880b3 0x263a121c52f00e5)))))) (q (q (q (q (q (w 0x282a123c1470c16 0x93e0e3824b8fe2 0x31f42ef85191841 0xa4c12787370686) (w 0x71c0f185830166 0xf7c1fa86ee849f 0x44408784fb0622 0xd142f182110426)) (q (w 0x93411f85830686 0xd22087c60f0c22 0xc4408885210cf6 0x177c2ee8535047e) (w 0x1cdc2a786310c66 0x86436542578ea2 0x43c242800901c2 0xd0419f8311049e))) (q (q (w 0x1a7411f83c10222 0x84c29a8011014e 0x160c30585ed0422 0x1d4439b833b028e) (w 0x95c35387f30f6a 0x40c07b860f0c22 0x4612381c70a9e 0x146c34e8361068d)) (q (w 0x182c39b80110bc6 0x71c125814701ee 0xed462a4011848e 0x43e06d823f0622) (w 0x2b7c18b81ab0231 0x43c0d5c0b3060e 0x1b6c04881030166 0x153c30586a50ff2)))) (q (q (q (w 0x78c308860f038e 0x18ac0a380bb0022 0x71c31981970c62 0x1d9a087c0f7048e) (w 0x5cc20686a70356 0x8fc1b08311029e 0x40c29a869d0122 0xc1c5c2414f8a9e)) (q (w 0x53a10cc1190772 0x3dc308860f0c16 0x440f18247038e 0xc5c142414f828e) (w 0xc440b98c550776 0x8fc1b080b30e66 0x14d434e809104d2 0x5cc0ab424b8206))) (q (q (w 0x1b6c125415782ee 0x53c0498b9d0ff2 0x3dc308860f0c16 0x91c0e3854f028e) (w 0x43c05d801103c6 0xb0409e82c6829f 0x85400282950302 0xd8405987010e56)) (q (w 0x1a74048826f04d2 0x1cf43da85ed0a6a 0x111c35087f30fe2 0x160c081860b029e) (w 0x153c07b86110c1e 0x440f18247038e 0x1608781470176 0x13ec05381150df5))))) (q (q (q (q (w 0x1ae03585ed041e 0x145c5a880550df5 0x1c6429a858300d6 0x244137824d0166) (w 0x78c07b81030a6a 0x1fc43da87510fe6 0x140e3854f0d4e 0x183c3058011021e)) (q (w 0x2ec07b82470c22 0x11e44d54005828e 0x1a942a58191040a 0x71c5e7875d13da) (w 0x171c04940118166 0x1ae2cb8e4880ab 0x2cc078818d15b9 0xe240088098814f))) (q (q (w 0x4634e83610122 0x6440858d830d49 0x5145b7410f803e 0x39b41028f0b17aa) (w 0x4565bd84791966 0xea404c83071021 0x1cdc36d812514ae 0x3c43f887f915c2)) (q (w 0x6440f1810f0d4a 0x462087c01f0216 0x12bc087413d8646 0x7c0b38145165e) (w 0x138426e8115040e 0x43e0e3869d06c2 0x2dec3c68e9d0409 0x81c72d801e829f)))) (q (q (q (w 0x1a416882fe82e7 0x30ac40880b3060e 0x1fe436d83610132 0x5b4107c0d314be) (w 0x5ae0e381f702d6 0xbdc180856d0041 0x35c0ec8c990c12 0x1a940348e5c81af)) (q (w 0x13cc278809901ae 0x5ac2068573001e 0xd840e3854b0942 0x324c207815a81af) (w 0x594107815b89fe 0x35c1028e05165e 0x52c0b9814f09b6 0x35e0e3869d021e))) (q (q (w 0x3c414782d505fd 0x2e0c1a2812502ca 0xd840858e05165e 0x29520b2c14b03c6) (w 0x2640bc83bb1a5a 0x1fe436d86570cb6 0x71c07b80931a5e 0x140402e416b8a96)) (q (w 0x59410284a102d6 0xd840b9814f09b6 0x24c69787f10e6e 0x3820b2c1c701ee) (w 0x241f6816b80aa 0x45400f810b024a 0x1cdc0b284e109ba 0x35c0498d2f0fe2))))))))) (q (q (q (q (q (q (q (q (w 0x1434e83610022 0x3dc12381c70c16 0xd22002c1470176 0x3cc0ba41158e6a) (w 0x12c1e08189024b 0x28e42a581930c66 0x59635286a306fe 0x624092c5950249)) (q (w 0x5b62a581930d02 0x295c24b827b0cdd 0xc8c13f81190432 0x12b41b088110776) (w 0x2640bc857d0d3a 0x2cc19d806f051e 0x1e8c36d816d0526 0x71c0b287f70ff2))) (q (q (w 0x1bc150828f099e 0xa4c059829f0676 0x1674368813c82cb 0xd841e080b91022) (w 0x9434e831d09ae 0x1a0404c8541045a 0x1fe43c486db0206 0x19ec14786a30fe6)) (q (w 0xa7c19d806f0542 0x71c0cb82930166 0xc7209ec0f702ca 0x1504116869d012e) (w 0x130425f87f10e6e 0x71c0818c23173a 0x5965d68098812f 0x25c049420f8166)))) (q (q (q (w 0x14305860f027a 0x51c07b8611048e 0x13bc2a0822c812f 0x39a210ac1031842) (w 0xdac116810d06ce 0x40c26084bf09de 0x18c431985df030e 0xd0a086c0f1042a)) (q (w 0x1a943f88737076a 0x160c305810d0426 0x1a92086c6110c1e 0x4340e340c5818a) (w 0x61e2ea80e0821b 0x71c06984bb1805 0xbec5278174842b 0x7bc007421983b2))) (q (q (w 0x42c076424b83ee 0xb5440880b70ebe 0x764180869d06c2 0x165407981750496) (w 0xc8c29786810312 0xa9430581190132 0x77c07940ed899e 0x125c07a827b0b4a)) (q (w 0x93e6dd8a5703a2 0x594059821501da 0xcec2c18097021a 0x51c1238005027a) (w 0x182c07b860f0c22 0x3b6152816c812f 0x16540c48e8d0409 0x5b60ba810d8d02))))) (q (q (q (q (w 0x1d245804215899e 0x18ac35187f300d2 0x103c27f80d91946 0x3b40788215035a) (w 0x64c2a7854b099e 0xd9c36b40ed838e 0x12a10ac34308da 0x130410a82110426)) (q (w 0x1bec2c787370f6a 0x65c69787f30fe2 0x160c08180ed0126 0x155c2a7813d01ee) (w 0x206a109c1c70aaa 0xc44025823f0342 0x110c0dc404b8206 0x8561a485ed0216))) (q (q (w 0x3dc08182110851 0x8541b681d484af 0x1d4c3db82570686 0x75605980f70206) (w 0x1bec2c784c10095 0x12e39e85830c66 0x1c3dc877b08d9 0x206c1a181a10eaa)) (q (w 0x12fc260858306da 0x45c08a87ba842b 0x9bc3bd871908da 0x130425f821500a2) (w 0xc4410886fb0b06 0x75439e804b093a 0x155c2aa82130166 0x4f404b854b0a9e)))) (q (q (q (w 0x183c2c181030c16 0x91c0e381470c22 0x2c22025c00501ee 0x2640ba805181b2) (w 0x9c2774097899e 0x1cf456f86fb09a6 0x169c27784d6822b 0x2fa45738027045a)) (q (w 0x264013c0c10632 0x183c08187890e7a 0x156435141178c22 0x3c120eac37f027b) (w 0x18cc0ab822d0356 0x1a8c51c81d50c56 0xbf20abc0b30206 0x22bc1cd81d90042))) (q (q (w 0x1fcc0ab4021855a 0x183c05981170ec2 0x91c0e380f70c22 0x78c3058091000a) (w 0x77208bc1470096 0x23404a80471712 0x30405983871a42 0x11e20480b90132)) (q (w 0x9c046c0910165 0x183c081860b0132 0x12c0f180f70c22 0x1e2439e8005028e) (w 0x45c0498d2f0fe6 0x9e07b8247038e 0x19e03f802300cd 0xdfc03fca390621)))))) (q (q (q (q (q (w 0x1e1423b8022822f 0x1a8c31981168047 0x12c04681e28357 0x6aa025c60b028e) (w 0x24a046c103093a 0x9426b414781ce 0x30404c41ab8a82 0x2343f987890356)) (q (w 0x18440258295052e 0x1407b8247038e 0xc72002c0270cf6 0xe2434e40278782) (w 0xddc34e80e88097 0x64c756408d86c2 0x4a410240c181a6 0x242400a891a8357))) (q (q (w 0x846090801e83b3 0x81a109c62b1ac9 0x7ac031421583d6 0x81a123c6011c5e) (w 0x34cc00f42578a96 0x97e2cb8b2a84b3 0x98e0f685990c01 0x48413189fb0251)) (q (w 0x9c60f5860684d7 0x19fc2cd85990b7d 0x6b46cb807884e7 0x15fc08f860284eb) (w 0x9de0fa8206823f 0x9ee2a4826f0f31 0xb9a13ec3e90d99 0xc6c3ed86db01b6)))) (q (q (q (w 0x36a408780548503 0x81c0b381990cae 0x246598481003e 0xb6c03084e1070e) (w 0x38403482a5060e 0x4c048406189ca 0x32cc0b9801f1e4a 0xc8c08c80d50256)) (q (w 0x139418380610132 0x1860e382ed0027 0x3cc3b4812f016d 0xc8c08c86d10556) (w 0x1374270809907d6 0xb6c1c38009071e 0xeba087c2a5060e 0xc040fe816904da))) (q (q (w 0x48a02bc1c900ae 0x295c02a41238b8e 0xbf456783ae825f 0xc1c09780f50246) (w 0x2641918119054a 0xe347b9412380d2 0x33740338016825f 0x213c16c80c304ea)) (q (w 0x46409183870122 0x34404c80490646 0x3841528307021e 0x34441740c380d2) (w 0xb6c0b3c69d0247 0x66603482a5060e 0x5cc02b81ff00f1 0x92a02bc2a504a6))))) (q (q (q (q (w 0x3cc1038301039a 0x13843688cb307d6 0x6641c3800900ae 0x1a415283070092) (w 0x46419180988093 0x34c061804900af 0x724044406180c2 0x1866d680608113)) (q (w 0xb6c27083ed0011 0xbb40ff86ca8333 0x332c069808900f2 0xa940cc80d100c6) (w 0x1846d681c7025e 0x15e02b830700d2 0x295c04980810025 0x15c06c83230232))) (q (q (w 0x4e0e380e100d2 0x4c06980c30091 0x1a2009c3230232 0x12cc09540499da2) (w 0x2d40e382c517be 0x3dc0b98483095a 0x1e442d83d707b2 0x306418081cd0392)) (q (w 0x24c08082a50092 0xe1c02b80d914ae 0x2641918119060e 0x2a3c075404980d2) (w 0xc1c5af804909b2 0x46402b80d9054a 0x12603480990646 0x12434e805f105d)))) (q (q (q (w 0x1cc08780d48093 0x1240cc84dd0026 0xc1c0348099054a 0x18c06882da8027) (w 0x46409780130012 0xa9418380990646 0x6cc780401380d2 0xb6c16c80d100c6)) (q (w 0x1a415283070012 0xc9447040498026 0x18606a84dc80af 0xc9c04140818332) (w 0x36942b681048107 0x20404182a5170a 0x1a40098f01054a 0x5846ba4081860e))) (q (q (w 0x174419388b88113 0x1240408ccb016b 0x328c0b540138026 0x20bc333819b053a) (w 0xee41b0869d0876 0x1fe436d809902f2 0x3f404c40499b2a 0x4c024808181a6)) (q (w 0x30e078854b0d4a 0x278c659815b09c1 0x64410280931126 0x1243528a0b1a5e) (w 0x204061801301ee 0x36b40e3404981e2 0x7ac00f40498092 0x27b41a28a0b0216))))))) (q (q (q (q (q (q (w 0x20443af875d0e6e 0x1a7403781e306c2 0x4c04c80911e16 0x36b40e380490c36) (w 0x130c0c985bc8093 0xb7a040c09901a6 0xf92061c85b00a6 0x66c16f82db0032)) (q (w 0x1a74313882f01a2 0x1372075c049054a 0x35434e882f01a2 0x35a075c0eb0203) (w 0x1d7404989ed1416 0x2431288111e8e 0x4c0758361070e 0x36b40e3809902f2))) (q (q (w 0x12ac03d40d781ee 0x1e14090821f0416 0x184c244407b83ba 0x11bc2be822d010e) (w 0x1fdc53481a50f46 0x3ae35287f30fea 0x342421d866700f5 0x34c0c980eb03c6)) (q (w 0x25400c817f0072 0xb6c1958119036a 0x189409880d105be 0x40c34e8627105e) (w 0x5e407b8049054a 0x106c6d681c70132 0x3ecc069401981ae 0xd840048ccb1022)))) (q (q (q (w 0x36b40e380d70032 0x1a7200cc0990026 0x35e00c807b8c36 0x32cc40881911e29) (w 0x216c02984e10132 0x262075c1c7054a 0x36b407541059022 0x71c72e8a5e81d7)) (q (w 0x26466580d306c2 0xd840758dad0012 0x4c024801901ae 0x12609184e08033) (w 0x95a06bc54f1459 0x1f444f686a51416 0xfbc6518fd10d0a 0x124312865d1966))) (q (q (w 0x64009869b0d3a 0x251a024cdad0202 0x214a075c54d0a9e 0x53c26d4101881a) (w 0x20bc048410f82e6 0x4be417869c8247 0x53e00f8b7b0409 0x6bc0f985c10fbd)) (q (w 0x6b416f82db023a 0x137427083e9084e 0x63c2dd8c0e82b7 0xb6c19582550792) (w 0x189c0ad82a505be 0x59c00c869d0876 0x1372024c07b0092 0x15b4340410f821e))))) (q (q (q (q (w 0x59e13f867482b7 0x5e40bb80c7116d 0xedc1dc8f6102aa 0x27b452186db0db2) (w 0x1f443ec87db0e6e 0x1a1423383610fa6 0xe1c00480130032 0x282c7b040098092)) (q (w 0x1f6c4f686db0772 0x6434283610fa2 0x36b402480090026 0x4e64982048013) (w 0x53a00cc14f09c1 0x32d410340499926 0x32cc6a78606818f 0x1384659801e82ab))) (q (q (w 0x52e0a5814502d7 0x78c0b182931a99 0x5ce0e380b301a6 0x5fe090814f0255) (w 0x354649814f09b5 0x63e0e585c0829f 0x282c0308009029d 0x7434287d113da)) (q (w 0x420a7c4190012 0x460a7817f105e 0x264417808d1855 0x2d3c2cb8595019a) (w 0x1dac078806102ff 0x64c02a80110986 0x71c05980d302c6 0x46004814f01c2)))) (q (q (q (w 0x186135812702c1 0x282c0a7c1eb003e 0x7434287d113da 0x25641208c7282c3) (w 0x251c0758d390986 0x1f445018161125a 0x3ae0a7801d0d0a 0x58605382830e71)) (q (w 0x584156899700a9 0x1520b0c00901c2 0x2e42708cb307ee 0x3ac07081c702c2) (w 0xd841c4838b029e 0x24008861b0d3a 0x4406a810e8023 0x9240aa812a81d7))) (q (q (w 0x1a74554814b0722 0x3ac00880090c36 0x4ae00e80d681d7 0x3ac008800902e6) (w 0x556004812a8297 0x2ca408f416181d6 0xd8c3528d4d0fe2 0x34c0f181930526)) (q (w 0x52c30d81610166 0x52e07580110012 0xd8c3e980010db9 0x6f428e891d1526) (w 0x3ac0a588f7038e 0x1382000c0090022 0x8141038c931966 0x3ae00e8a2c8023)))))) (q (q (q (q (q (w 0x52e00480110a96 0x9ea0b0c2910441 0x7ac025417388de 0x22611180890c36) (w 0x5cc1ee81a90b51 0x42405c813f09c2 0xc640bc857d0846 0x1c343d18099099e)) (q (w 0x1a943f987f70f56 0x384059800502c6 0x152c348814b0206 0x440fb824b0112) (w 0x606480010012 0xe740798db909fd 0x2d3c03285950736 0x42e8858880cb))) (q (q (w 0x3ae00480ea8113 0x2ea414340898112 0x1b6c03a809b077a 0xdcc39e87490f46) (w 0x27343f987f70ff2 0x282c14886f701be 0xc642a7810301e2 0x2345e7407582f2)) (q (w 0x42405c84e11aa2 0x1e8c36d857d0846 0x1fcc3fb87f90e1a 0x5e403a8b4f1416) (w 0x2cc07080990632 0x4044854f0012 0x2d3c2cb80648003 0x600080c880cb)))) (q (q (q (w 0x2b5c5ab81a902e5 0x1d843b2873d0f46 0xc640bc836318ca 0x26408180b303c6) (w 0x1a44008854b0296 0x460008009099e 0x26203ac0090256 0x78c05980898b6a)) (q (w 0xc6404c40df8012 0x4403a80de8257 0x4b2000c0c90002 0x484097838907da) (w 0x46004854b040a 0x186c34e814f0711 0x1c6038863880eb 0x3aa064c37302e5))) (q (q (w 0x137206fc0010022 0x1404024c7030092 0x4004807501be 0x64c352407582aa) (w 0x2f3c06d80c881bf 0x1a4404c831902f2 0x240598103099e 0x1b6c3fb87a30326)) (q (w 0x5fc05b40eb8ff2 0xf1c06c85210216 0x130c0818bb119fa 0x2d3c2cb85950b56) (w 0x1d4453481930836 0x3ac2618b510fe2 0x1fcc00480b301a6 0xaec1db412d81be))))) (q (q (q (q (w 0x272c1e285a9057a 0xdac18e87270ede 0x65c2f485e70892 0xcec20d84cf025a) (w 0x1ed43d580050206 0x2d443fc86db0fe2 0xa3c0c9876b01e2 0x3ac26186fb052e)) (q (w 0x37c3f980f701a6 0x40b180090166 0x2f3c04c40eb80ea 0x1a943fc86db011a) (w 0x2cc0c980eb0c36 0x122046c0750012 0x380a024c5010012 0x24c0cb81c1034e))) (q (q (w 0x8e406c84cb13c6 0xa4437b8c6b0ed6 0x40c0c680f101b6 0x153c07b80050166) (w 0x824658835c81b7 0x2d3c6e381970bd2 0x1ed436d80db055a 0x1fc43fc873d0e92)) (q (w 0x1242a786a50fe6 0x2400280f702c6 0x332c1c4850100ea 0xe2403d8001011a) (w 0x126000808d1996 0x5e468e80c9179d 0x133c34880111192 0x71c41c800911ee)))) (q (q (q (w 0x1d6055819c8023 0x1d5c148890b1fa2 0x1ee0e384c30b06 0x4403d80bd12bd) (w 0x1f4c47b8001128e 0x1f6c36d87d90f46 0x2402481bd0036 0x3340358fd08023)) (q (w 0x1c0c26e812f07d2 0x466583890a02 0x4602481c70022 0xaa47448f2f0409) (w 0x12600486a50a96 0x122035c1ed04f9 0x443e889ed0e6e 0x2400e86850fa6))) (q (q (w 0x1a143e889ed1416 0x4a024c009003a 0x12428084dd0012 0x4dc47740138002) (w 0x2c9445b407b8b8a 0x14040878aeb00f6 0x7405c80010022 0x1fcc39e87d50012)) (q (w 0x12428084dd1376 0x198a009c0130002 0x4a024c01d13f2 0x30cc10b407b9416) (w 0x32f437e8725063a 0xd0c0c0811304ba 0x2b3463e8f2d0586 0x2bac45b829306c6)))))))) (q (q (q (q (q (w 0x1f5439b86db13ce 0x1fcc3f887f90e7a 0x12400e84cf00f6 0x2400880130a9e) (w 0x34c61580988027 0x2cc00881e306c6 0x84a024c0090026 0x46c61e859b0436)) (q (w 0x42c70280ad13b2 0x13740878ccb040a 0x1ee38183e90a02 0x1fcc39e84990131) (w 0x2e403d854b0d4a 0x2cc00881e309ba 0x12428080090026 0x319404c40018002))) (q (q (w 0x78c04480008093 0x4400480130166 0x1b6c63288c88003 0x23dc48e801b0fb6) (w 0x440008009037a 0x8aa008cd870003 0x1af450d8b39007e 0x6e00080110027)) (q (w 0x286c162849b011d 0x435e83ad045e 0xfbc4ff401b8036 0x2aa443f82e903be) (w 0x1a6c52e859106c2 0x16435e8a1b0c86 0x40db8b41003a 0xa0201fc0110012)))) (q (q (q (w 0x1ee1b186850a62 0x133200dc03f0035 0xd8c51e403f82ee 0xdbc380803f0d0a) (w 0xb0c26584c90342 0x133c39d8757159a 0x1641b1829300e6 0x1f4c39d89e70952)) (q (w 0xbc02c87ff0d0a 0x2400e80110002 0xa2423f401b8036 0x29740f8831f007f) (w 0x1af459c86430026 0x1cec3f781190113 0x16400d801103c6 0x46411780090002))) (q (q (w 0x440f1873b0fde 0x2400080590036 0x4402481e2811b 0x400480590036) (w 0x16ba046c08d0ebe 0xe426e84e10a02 0x2aa44c78b5f0102 0x78c03986bd0d36)) (q (w 0x400880f10012 0x44463e40398036 0x2042d680308103 0x1d4c3db8131175e) (w 0x1d5c37d882f0f1e 0x152c06984c3131e 0xeb4019800501ee 0x24c2c08039005e))))) (q (q (q (q (w 0x40c0f18293011a 0x1cc02c80110036 0x23a000c0090002 0x4c16982c5096a) (w 0x1254351400982a6 0xef403b83b88023 0x6e20a8c428027 0x27d43ab82bf0b51)) (q (w 0x7144064031948e 0x1de0b281e28073 0xe1c417812119b9 0x1a02040c1890122) (w 0x2360c482a5024a 0x1b6c2e9857b0025 0x156439786850fb6 0x8f2047c5570c66))) (q (q (w 0x5e445e409183a2 0x1f6c36d85d30026 0x1cbc31985530d0a 0x154c6c785570ab2) (w 0x2841838090815b 0x2a4434281e51e56 0x1a8c3f987d50ba2 0x22f2050c553015a)) (q (w 0x20842e885d30b86 0x1f4c39d82a90aa6 0x7434287d91486 0x154c000892f0142) (w 0x2842e28df08143 0x5d2050c5531282 0x261c58080ad81b2 0x43418640b98fa2)))) (q (q (q (w 0x328c48680c9835a 0x32447d40db8ba2 0x36c05c85d11946 0x4046862b0d0a) (w 0x204000808d00d2 0x261c056814c8173 0x3dfa056c0650fa2 0x10dc3ed80ad0db6)) (q (w 0x23c40df88c2815b 0x1f6c36d808f105a 0x2e400e80ad0d0a 0x155c2aa854b0002) (w 0x1f547f8408f8142 0x404686a30fe6 0x2b400e8b02815b 0x23e050854b011e))) (q (q (w 0x1b6c2e98eab0025 0xd439786850fb6 0x3f3431686330ab2 0x1f5424740a18aae) (w 0x28435185c50fe6 0x3fc2047c54f011e 0x23c51540a19456 0x1a040cf824a815b)) (w 0x22e205cc2a5011a 0xc1c00e8f010122 0x2b457585d10d0a 0x47c08f0142)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2072789),(1,139650057699387),(2,15704457325),(3,1842008533760098308),(4,77380661434351572733206714),(5,1062978720179380399),(6,7932955736791659724959),(7,13825851550),(8,520003635101325153530049864368103858044981),(9,11807285332250246578208),(10,1148556459149582519),(11,878288799226093659),(12,1053959421129031770),(13,8671010162717926301780),(14,12080586809),(15,13557252186),(16,8523413678386218172591),(17,70729097265500169579045018),(18,3136257265096450080786),(19,1752007459712679940),(20,16912810108),(21,2089085),(22,129208120033446),(23,2089195),(24,126034501632944510956240949),(25,140204712845495),(26,126451958202425),(27,1040456322922045591),(28,12215287813),(29,15704498285),(30,8781713157805590405275),(31,9445804935713725472937),(33,1144052858179993724),(34,145140367032329),(35,42041521135691380663565934056895586325),(36,175929913991221),(37,139104060276923),(38,1071986469458370723),(39,140204645859449),(40,1261090914496323609),(41,1058463023441027221),(42,15436021833),(43,1144006672785547321),(44,17114234932),(45,3136257270044453732370),(46,13422755943),(48,1062978717226328154),(49,13691617436),(50,1040453574143205559),(51,76775423468534994893578399),(52,1491001),(53,8671010163268890681434),(54,1459212463588810818),(55,102266796179507),(56,4095654622004349616158),(57,2089050),(58,139653480374398),(59,102262635143221),(60,959373385405841557),(61,299608995668777006890549157892),(62,16913170552),(63,1765621069173342238),(64,9335106470615981662298),(65,15436030009),(66,17115575191170116890565914038259302404),(67,24483625881584896529629188),(68,9408979015303672807593),(69,69827109306423),(70,8523395679382817661109),(71,1139539364088373369),(73,15436021862),(74,11476992165),(75,84633330768703418872274997),(76,983064),(77,64474697966348381246653119505979670532),(78,1396146674501591059),(79,229256563482677),(82,1720492716675031080),(83,11364014103501365280788),(84,1769956439092584452),(85,1144041311227420798),(86,1697996163444105337),(87,138551887888505),(88,13020651699),(89,12080578612),(90,13422764089),(91,7158138430403755819156),(92,69823399137564116836065370),(93,14228062292),(94,17047576702),(95,9298212972016288890936),(96,64682217362868169142345778),(97,8670929084730360348836),(98,4685896365526349135914),(99,999917878827876442),(101,58639580774394002482086038),(102,959373384130732181),(103,13020618931),(105,14362280022),(106,14564376776),(107,69827109281848),(110,8670811988390464225443),(111,210021083242616),(112,13422755912),(114,129208120172725),(115,11275272295),(116,16912449656),(118,76775312756508516034453563),(119,17249059068),(120,12214796342),(121,968380584794800279),(123,15704457322),(124,14564376788),(125,16912449569),(126,69824827285529),(127,208922913775675),(128,127006882160798),(129,983045),(130,175929913999416),(134,8523395660688838025306),(138,1042463087829303956478863228932),(139,215529915670574),(140,11275272232),(142,12416630952),(143,1062978716085190755),(144,102814874558554),(145,139100771754140),(147,102815008776282),(148,873801142919979098),(149,8053530677),(153,1878059873988960291),(154,933445176927118654769214185522),(155,129208120172745),(156,98964436090941),(157,15533122346360974778418),(158,1752110270291730462),(161,927846539149631608),(163,15436415096),(164,138553900974171),(167,1062978718434549850),(168,8523364149785433284766),(169,140204712976574),(171,7748672820042188227958286263615532),(172,116561655300165),(173,1040448624059105429),(174,129208119795838),(175,824256599485063327),(176,1035927977973948467),(177,15704457315),(179,140753327751217),(181,959376682128670810),(182,69823657405504042145562714),(184,15495837047796296753156),(186,1040453574143410326),(189,9445804952208749117608),(190,1319061),(193,1040449724912836771),(195,13422755881),(196,15503630499),(197,1711506404919828540),(198,12215287865),(199,1071983718196125859),(201,14362280031),(202,8486321995013232697385),(203,1053968765165699183),(206,17047027838),(207,8523418197379478118575),(209,222852783929093840212819329028),(210,1914088669464338473),(213,999905782454829146),(214,13020602547),(216,109963646017594),(220,122059347935322),(225,11437445227251558137903),(227,17046683768),(233,1153051262482768073),(234,213880648228971),(236,9408974513349151113270),(237,140754602877115),(238,927844889882189994),(241,12483231802),(244,842272647731691668),(245,129206375243866),(246,129206240960602),(247,122609976598618),(250,129206509461594),(251,122609976205402),(253,140754602877135),(255,112713566543962),(256,69827109027896),(257,873787398823305306),(258,14899429466),(259,14899822682),(263,98964100259899),(264,111063225049178),(266,129207516110938),(268,628943363356110744315548328103),(278,1747438439814627332),(279,1148557008704037033),(282,58487938554180660040417698920708382724),(283,71032251039593113505308834),(284,11807303346649225904173),(285,1040440377319170206),(286,8523301086746266476710),(287,1769956437951479812),(289,2089045),(290,139103993028789),(291,71939794188743396600021082),(293,122609976328282),(294,1783467236833591300),(295,76775312909667193155133609),(296,1153052360450621608),(300,15385494334080545153079),(303,130857387237539),(305,1071986469458436186),(307,8744716069821694279861),(308,1823999633479925764),(311,1805985234970443780),(312,8707921672961913077850),(313,8670992148869508694197),(314,64382458077957500022628501),(315,129207516127322),(316,1040449725718405215),(326,127006881923230),(333,69827109027895),(337,1040455773166674121),(340,117659824545844),(346,6247170344760028166065747717668868),(357,93701049016916505224740902),(358,210015244476447),(363,1711484419116605548),(372,1148544913002537126),(376,963872587053187123),(388,129208119910581),(390,1040453574143320214),(399,77077802691065819533222057),(440,208915598368813),(446,208915598319661),(447,25636626463),(452,139101912670395),(457,208922913775669),(468,8523418196279563821224),(469,139650796044470),(479,1058448729051619482),(481,1540282755446251587),(485,138550545391668),(504,7969948313477736579208),(510,572013783364026447),(511,7748727318113949533057877208006722),(517,15772475558),(518,16040911006),(521,51509836397080758287290536007091552274),(522,129208119910569),(524,139651399532665),(537,1747423596542001192),(542,8375794703545371508904),(567,193520355352608),(568,14228103192),(571,846779546229661850),(573,1711496515489841277),(584,112162871140533),(585,1751961284318208030),(587,139651869827258),(593,127008827957397),(596,126456320434234),(600,1513254010252525640),(603,25234817145),(625,1540300897388240918),(649,193522569969695),(675,255041340828965974745089818628),(690,14093884487747735240734),(694,1040456322788008085),(697,122609909481630),(707,38388006886666652814245892),(709,1058449279075770522),(712,140754603065503),(720,25692736060538478311809058),(731,77077802691061421352493225),(737,762655692143438054223627100164),(747,9408879919618994905257),(757,122609909481623),(774,127242578785220564174970884),(777,1751948089373245444),(778,1540281106178695193),(811,14967029935),(855,1040444776909365406),(856,1071985917353828522),(864,9372080995514918576222),(874,1387141674270367780),(876,18790940677),(877,3547457),(892,227055728476210),(893,231453774987314),(902,3449113),(907,76773726363573865208463530),(911,117661972275286),(923,3416379),(925,3416373),(926,3449141),(932,3449143),(939,229254751731762),(952,3252549),(953,3187015),(962,846779546430947482),(963,38387342839918694645800982),(977,3514721),(981,3449189),(982,56221729135171342276321428),(986,3416427),(1002,3449209),(1009,563016481123041336),(1023,15705358435),(1031,130305551278274),(1032,175925887434777),(1033,1878054926387961875),(1039,13356519129057466269770),(1049,544989436484976690),(1069,15772180658),(1081,117661972283475),(1085,69824827531334),(1087,113262516822174),(1097,12215083159),(1103,102266125508775),(1111,127008761045161),(1128,13423149177),(1213,1540282755446382662),(1214,208915598770229),(1219,3383607),(1220,15906726044),(1227,15772475570),(1230,1139541563380875466),(1245,25637412991),(1256,1017936125225369795),(1265,1040449725718405270),(1266,562997786136993817),(1268,14027415752),(1270,3383679),(1275,824258248953872534),(1278,27918278712),(1281,3383639),(1292,3416445),(1301,25301082206),(1302,69827109306424),(1305,855787295844245658),(1308,25636626511),(1309,1144036913717887150),(1313,3514649),(1315,3416421),(1318,15772475590),(1322,4685954936513512472608),(1323,1040432131384615062),(1324,1071983720075550921),(1327,25636626519),(1332,3449175),(1338,572013783364026441),(1343,130857656180934),(1352,25233924151),(1363,1396148323836420134),(1373,208915598770235),(1380,1396182408629633046),(1389,170427993726998),(1397,25233924121),(1408,1396148323836420118),(1419,12617996332616766644249),(1422,842274297670394025),(1425,1441220604195168281),(1431,102265051635863),(1440,102266796671027),(1441,1040453574143418569),(1449,572025879401316411),(1472,139649252049017),(1473,1414163272303042586),(1475,126458065264724),(1484,13355938164705535516714),(1486,1720444883825385566),(1487,1071983720075436227),(1497,11437481256048577101871),(1500,1004406083547447455),(1501,116561655308372),(1508,140752455327920),(1511,175925887410201),(1516,1441220604195176496),(1521,8707921659766834151599),(1524,11363577186163293044765),(1538,27918327902),(1543,15436415097),(1544,1878054926186668085),(1548,1022421581367271574),(1549,572025879535648827),(1593,103372529342764646612525138),(1595,117661368910023),(1602,10182981049200192692242),(1613,1071983720075288751),(1617,130857387614403),(1619,15772082339),(1627,968380583385489559),(1637,118211795853513),(1643,229253677752355),(1645,999917329072120009),(1659,210015244476503),(1671,115463853326510728799469615),(1683,1153061708312830135),(1687,210015244607591),(1693,1387139475112828948),(1701,7896134315035445149847),(1715,563009331009093657),(1750,17114833077),(1756,8523364145386782736542),(1757,1040435979809628329),(1763,8523418197381021769911),(1776,1071983719337238694),(1784,1035945570563047519),(1785,1144052858179518559),(1793,4685968450062046216266),(1850,138553901154425),(1856,106663500767381),(1857,846777347407683748),(1860,963872583362273338),(1866,138553900974165),(1877,15435874337),(1891,138554169589859),(1893,116560447381558),(1896,15168102581),(1901,70729097265500169176367258),(1910,116561655341128),(1920,11275280441),(1924,25502392365),(1925,139104060276917),(1934,1058448728917385385),(1938,842274297536159913),(1942,1441218405171896368),(1948,1860040527677186101),(1955,4685954936511230574624),(1962,206723622551673),(1977,846777347407716521),(1999,3568263526443506216376050355430193412438188050),(2007,860290893458129044),(2015,139654889898110),(2023,1720444883825385559),(2024,139653412798585),(2040,25234423929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2454614 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x23e04780ad096d 0xfcc1f880270dbd 0x41c2768041008a 0x232407c817901c6) (w 0x1f44501883903c2 0x251c43987d91486 0x4cc2e8819d125a 0x242c409831310e6)) (q (w 0x24ec4af85830fa6 0x1062013c001011e 0x247458080d9061a 0x152c3e889870102) (w 0x2322020c90b0626 0x24b420484ff00a2 0x9c02088f70ba2 0x290c000808f1276))) (q (q (w 0x23c03a854b0fb2 0x17442e188c8804f 0x290c3e9873b1072 0x3f42020c5d30fb2) (w 0x251a013c08f004e 0x1f44501887318e6 0x5d40fb828c808b 0x2c0455380d90376)) (q (w 0x1140408409123a 0x1744055892d1216 0x261c000808f033a 0x23c7e880270fa2) (w 0x242c0558fd0804f 0x9c02b8313008b 0x10449d4027811e 0x23c01388f70002)))) (q (q (q (w 0x4047893b0a5e 0x6745488044804f 0x78a013c08f004e 0x405d808101da) (w 0x14f40ab4041804e 0x1d7c3f887390472 0x63414887570df2 0x11605981c701e2)) (q (w 0x2cc022806500ed 0x3dc00080bb0082 0x9c0c9854b02c6 0x3c458b80988083) (w 0x10f2028c0010176 0x1754070868101f2 0xfcc0288a570232 0x138c4bd828f01b2))) (q (q (w 0x1a943f98a690df6 0x34c0e380010176 0xc5c26a82b480a3 0x16c00387b10bb2) (w 0x14f414b83e107c6 0x1cec3ab8cd70062 0x2cc60285410206 0x71c00080bb00a2)) (q (w 0x18c42f440518b56 0x6942ea833d046a 0x27dc18381191022 0x264079825b0602) (w 0x2e42ca824b0432 0x1bc2a08681011a 0x1e8c36d853d051e 0x1fe40f186fb0f6a))))) (q (q (q (q (w 0x1fcc3f887f50fee 0x40c35280810312 0x10402881c70176 0x400280f702c6) (w 0xc6469d4057804e 0x5640128099008e 0x150414b81e307ba 0x1d5c66b8c110062)) (q (w 0x11460280bb0e76 0x71c02880570166 0x3dc00080050176 0x96020802702c6) (w 0x27dc08c8de1030d 0x165443f840d01e6 0x62434081ef03ee 0x10604680b9054a))) (q (q (w 0x6e46518443103d 0x5d40868893035a 0x405d84bb01a6 0x5b2022c7b50a96) (w 0x1a8c3158ca3035a 0x71c2a580450fe2 0x405d84bb01a6 0x79c21185d8808b)) (q (w 0x134c05481090f5e 0x20441de857d08de 0x264034817905ca 0x1b6c078867b0206) (w 0x1fe438687490f46 0x11435287f30fee 0x71c040804103c6 0x16ac0b180f7000a)))) (q (q (q (w 0x2ec01284bb01a6 0x2b6a020c0270002 0x5d438480d9130e 0x34c2a580bb012e) (w 0x11607880bb0976 0x40c0bc81150135 0x1b6c11c80990e7a 0x1fdc3fc873d0f46)) (q (w 0x63402286a50fe6 0x2cc05d867b038e 0x50c0cf8020808b 0x78c03281ef0496) (w 0x34c0208045041e 0x405d80250976 0x68a010c02702c6 0x2e642f383fb030a))) (q (q (w 0x29a43da853d12f6 0xff405187f30fe2 0x64c06087871f9e 0x48a012c10301a6) (w 0xe1c104835d0242 0x1ed4147806f1732 0x1a8c3f987f10df6 0x1a8c0e34041838e)) (q (w 0x11e1c381dc808b 0x78c10685c7010d 0x7bc52a8487008e 0x5e42a082070a96) (w 0x82429e80410206 0x1ed42f384431732 0x24c01280450fe2 0x58c01081970176)))))) (q (q (q (q (q (w 0x71c07b8001000a 0x960138099004e 0x152c7018443040d 0x17241f185c28083) (w 0x1fc4386873d0062 0x40c0208b9d0fe6 0x2ec01280b30132 0x58c07b8001000a)) (q (w 0x71c01081970126 0x8cc2d04025804e 0x172426885a90302 0x2e643f987ab0572) (w 0x9402287f10f6a 0x840cb80930176 0x3dc000800502c6 0x1832012c027038e))) (q (q (w 0x172469787f30b8e 0x9405980990206 0x24c07b80010176 0x8601381c70042) (w 0x4012c52f0175 0x8601380210063 0x4a013c2a90d49 0x153c04540418e5e)) (q (w 0x7ac785404591fa 0x18ec2c9899d008f 0x28b2028c0210c36 0x3d541898299026a) (w 0x15e2e28903122a 0x14401082450bb6 0xd6451d81aa80a3 0x2c02680b10712)))) (q (q (q (w 0x18040f5826300c2 0x8430d863b0b26 0x23e479688e28017 0xdfc2b28bb304c2) (w 0x2c5a0801d0d46 0x27b401085db0b56 0x1f6c36d87d1130e 0x16e028801d0d0a)) (q (w 0x152c131804d0355 0x186c35186a50c56 0x7434287d113da 0x16c02b802100a2) (w 0x8405e80210bb6 0x18c0fa821080a3 0xd741ce821d001e 0xefc156838906b2))) (q (q (w 0x15e30d8061029e 0x105430080470005 0x2e1c30d863b0b26 0x14402b8001121e) (w 0x3aac1de40478042 0x28e41bf807104c2 0x1f6c4f686db0d46 0xd42ed86850fa2)) (q (w 0xd601080510612 0x18ec13180cf132d 0x44352405b8c36 0x16c477891506c6) (w 0x1f4439d873713da 0xd400e86850fa6 0x11c010805100ae 0x4601080bd0b8a))))) (q (q (q (q (w 0x1d2437d8547154d 0x152c10a8f0a806b 0x3c2a028c61b008f 0x152c10a405b8c36) (w 0x1a9412c87f080cb 0x7ac34e836100ca 0x186c12281e300b6 0x4407881c70042)) (q (w 0x19bc145822680cb 0x27a400188af04be 0x4dc301860103c6 0x186c31d85930016) (w 0x18410240038042 0x124c219400b8c36 0xedc35182650462 0x1d4c3b087f30686))) (q (q (w 0x78c0ca8363006a 0xc04985810016 0x152c0c985550aae 0x2ec0e381030042) (w 0x2cc148818d0002 0xe00880f100ca 0x53c010861b0095 0x3e7a005c0210c36)) (q (w 0x2fa411c8b831026 0x1cdc36d811f0daa 0x1fc43fc82090e7a 0xd8c35280c50fe6) (w 0xa44001800b03c6 0x3c403280b3031a 0x71c010861b0bb6 0xe00880010176)))) (q (q (q (w 0x212005c05b0041 0x21ec27582a1053e 0x40c069813b0976 0x1fcc53480930176) (w 0xd8408240358d4a 0x1a943fc86db0d3a 0x840e3861b00a2 0x5e401a404b8022)) (q (w 0x1e0425885130afa 0xa8414f83fb000e 0x12ec43d8a7507fa 0x2ec08180d30276) (w 0x1fdc3d187f30126 0x2f8c60c40078d4a 0x7c340824b165e 0x119c0f58007042a))) (q (q (w 0xc1c023800b00be 0xc2404985810096 0x71c30d8001054a 0xc02b81e305c6) (w 0x78c10780110042 0x4405d800300ae 0x112001c0210002 0x401280bd0a5e)) (q (w 0x2e1a003c0030042 0xc010852f0036 0xc0128001000e 0x1e6d680038002) (w 0x3b6a005c2430005 0x464498e8103d2 0x20ca00dc6bd03b5 0x24d447e85830522))))))) (q (q (q (q (q (q (w 0x7434f88730016 0x4001800700b2 0x1ec00d890e803f 0x1cc000881d11fa) (w 0x1c00e800300b2 0x21fc17488d08043 0x6c04481fb0b22 0x7c35e81530c86)) (q (w 0x5843ab401f8006 0x7434287d30ffe 0x6c5a0402590e6 0x1a143e987ff0eae) (w 0x9401084bd003a 0x1a7c0038059003e 0xbc00180730002 0x2446840078006))) (q (q (w 0xcc321822f1a4e 0x2e1c00180070d7a 0x1cc018800b0002 0x2e7c05840018006) (w 0x814093800e8007 0x2fa003c24b04ee 0x2ba004c93906ee 0x7b40d5400b8002)) (q (w 0x4004401b840e 0x7e00080288013 0x182010c0011ce9 0x2ca012c1211312) (w 0x41e540298256 0x7842e188c68063 0xc420d8835003e 0x1f6452187d30e76)))) (q (q (q (w 0xc629f80010d0a 0x1f5401781711275 0x23a440e86850012 0x7400080311272) (w 0x2429f800a8013 0xc40048bba8063 0xc629f80ba8013 0x26000800900f9)) (q (w 0x9a019caeb1165 0xca013c6a504f2 0x239c01387f30faa 0x9e47b80090ba2) (w 0x33da019c2cd0279 0x152c515403593da 0x25142e8892b1686 0x1a1400087d1006a))) (q (q (w 0x128c26e40358012 0x116151850113c6 0xd2023c9e90c01 0x14cc4b240358a66) (w 0x1b201ac0350002 0x9342a987710786 0x1d5a025c14108e6 0x6842cf82bd0c26)) (q (w 0x19dc2c283fe80a3 0x8b43b980510b52 0x202446a804b0a86 0x280c4f68a470ba6) (w 0x1a540a0837d0fa2 0x174434287d31432 0xdc11d824a8097 0xa8c5a1840913c6))))) (q (q (q (q (w 0x14631d817a806f 0x15e305803b0b26 0x15c025804511a1 0x16ac26780ef003e) (w 0x12e0008009004e 0x401b8df30d81 0xe740af816e80b7 0xab409380f503ee)) (q (w 0x2402d80ae80bf 0xd6000804b006a 0x1a1401c87d502e1 0x16e74486a48073) (w 0x1a143e98a190725 0x3342f580b680c3 0x91c01e804d040a 0x1ac31d859303a6))) (q (q (w 0x54401f800e807b 0xfe0e8805f081a 0xe2023c0470cd5 0x9c01a8061082a) (w 0xe65c080358096 0x9c01c815d00c1 0x9e000803512ca 0x1d5c79c829103b1)) (q (w 0x130c34287d30fa2 0x174449585b7128a 0x190c0178ec7003e 0x9c02c80730012) (w 0xac01340358002 0x37c45164027806a 0x1c01283be806b 0x12e30e814e8073)))) (q (q (q (w 0xa6c01d80391205 0x27c4be89150a66 0x44ab83771432 0x23bc4ac803513fa) (w 0x9c02780270b8a 0x448d40278002 0xe60008396806b 0x24aa026c0011289)) (q (w 0x44b2404f8002 0x17e000893880b3 0x3a2030c001118d 0x448440658002) (w 0x1b600080ee80d7 0xb2a038c00112b9 0x474a40758002 0x1ee0008df280ef))) (q (q (w 0x10a040c0011d8d 0x407d40438002 0x2260008fbe810b 0x52045c0010315) (w 0x40a440158002 0x6000807c811f 0x19404f875f0091 0x18ec2c980468093)) (q (w 0x1f620a817a808f 0x18ec02380030079 0x9410240038b26 0x78c352854b0a9e) (w 0x3da01ec0b30092 0xf6049803d1a5e 0xb241dc82971909 0x9bc2d187010582)))))) (q (q (q (q (q (w 0xdf42a185450d2a 0x1fe439e8a190db6 0x133c01e87f30fe2 0x19409c80b30206) (w 0x1409b8046807b 0x2f3c20940478c16 0x29c3518291013a 0x175408c803f01e2)) (q (w 0x153c2aa8b4301c2 0x1d2436d86a50a96 0x25f43f387eb0e7a 0x139402481e3008e) (w 0x1b403281390166 0xf406f81c706fe 0xfe0048027038e 0x182c29980470005))) (q (q (w 0x22c34a81e301ee 0xfc3f88a19013e 0x71c0598009007a 0x1b401380650272) (w 0xe01380650056 0x32004c5390459 0x74014400d873a 0x51401c40038006)) (q (w 0x9cc0798237016e 0x216c3408ca700a6 0x76001832b054a 0x17144ac83690401) (w 0x1f8a013c0210952 0xec2e2891506d2 0x9e0108027005e 0x1fa014cdc70545)))) (q (q (q (w 0x150c2a28d0f047e 0x23fc178837106fe 0x27b43e98a19128e 0xe634287d1130e) (w 0x1e4215842509bd 0x326c0eb840304a2 0x18ec20a840b149a 0x247201ec0030b26)) (q (w 0xec55d803f80b6 0x1f4450c89ed007a 0x9c01486850fa6 0x286423d404780da) (w 0x9c09b86850fa6 0x164c31d807c8093 0x286416b860b08f6 0x9c02386850fa6))) (q (q (w 0x114013404780da 0x9c02b8aba808b 0x1b434287d31432 0x1a143e889ed007e) (w 0x1b6452f803880a7 0x290c013805302ba 0x1f444f6803f0fb2 0x3fc02380450d0a)) (q (w 0x1f4450c89ed007e 0xe602286850fa6 0x9fc5ec40458092 0x9c23d863b0cda) (w 0xfc3ed86db00da 0xb5c30587d113da 0xfe34287d31432 0xea201cc039008a))))) (q (q (q (q (w 0xac01c4045823a 0x744195823c8073 0xc2400140478006 0x14e07280028093) (w 0x1e40e787ad113d 0x31dc0d6818f005a 0x164c300860304c6 0x16e00180530c76)) (q (w 0x1ac41e7889f0059 0x187c06884e1101e 0xc31d805b1312 0x5bc0be80b6805b) (w 0x6b41258cb70406 0x328c457825f1b72 0xc31d859314fe 0x10541d5802d007e))) (q (q (w 0x234401380730072 0x9c0ae80d70072 0x3bb2016c03911a2 0xda40d8403f8ba2) (w 0xb401d80390fc6 0xe67688002805b 0x7a02dc6330d45 0xdc022407d808e)) (q (w 0x28b201bc0030546 0x16403e803700f6 0x1d203ec02d004e 0x1ec6f081bb011a) (w 0x1a8c352862b0a96 0x1a143e889ed130e 0x1f40168059004e 0x35c02c40758006)))) (q (q (q (w 0xb40058075005a 0xc2eb801e80eb 0x11452c407b8016 0x130c02f804d0b6e) (w 0xc3218073097a 0x2c01780811066 0x1d403d806b0532 0x2e0168035004e)) (q (w 0x2a013c53f11a5 0x93c001402d8106 0xb40058f01006b 0x5a46a586ae808b) (w 0x11c6dd8a57092e 0xb4780805f8006 0xa016c0450016 0x1a400540458196))) (q (q (w 0x175c041402d805a 0x2c01680691e02 0x2e00580b50006 0xc00584910096) (w 0x1d62e28076805b 0x166c248861d04e1 0x91a03bc2250b16 0x17fc0f685f7008a)) (q (w 0xec40dc81690bfa 0x1e1423b8a331476 0x2c01282a7005a 0x2c01280770006) (w 0x6bc06e402d8006 0xcc00440458006 0xce24380868013 0xa03bccf7125d)))))))) (q (q (q (q (q (q (w 0x6bc001407b8656 0x1fe153800280fb 0xa040c2db0005 0x344001408785be) (w 0x23651980028117 0xa048c4910005 0x3c9400140979d06 0x27678e80028137)) (q (w 0xa04fc2670005 0x1e400140a18f0a 0x28e7b9800280f3 0xa053c1890005) (w 0x9d400140a98ada 0x2b613980028157 0xa057c0c30005 0x56c00140238046))) (q (q (w 0xe00880028163 0x3eba008c07f0d01 0x24403183590116 0x1fc04e804b004a) (w 0x27442b9409d8016 0x2ac5dc806307d6 0x204056801b0116 0x1fc03d80450146)) (q (w 0x24423b80068037 0x1e03f804b004a 0x2440508095015d 0x9603f804b004a) (w 0x5aa022c61d013d 0x2c405385950252 0x9204ac07f0022 0x112012c00b013a)))) (q (q (q (w 0x2c01e8051023a 0x4a400c403d8b26 0xe405380a90b2a 0x165404880028033) (w 0x4401489e31996 0xe0058095014e 0x23a014c1ff040d 0x161a01cc0250b8a)) (q (w 0x1a9402d85431e12 0x1714414895912a6 0x1f4c3e88a1913da 0x26ec7e840459fe2) (w 0x8c03380170052 0x1f403c87d113da 0x22c0318685012e 0x20c3f183610102))) (q (q (w 0x26c03f80390076 0x1140058c0f00f6 0x2e1a00bc02b0072 0x5e010801700ea) (w 0x11dc0468a3b0409 0x2a4008402180fe 0x19ca008c0170016 0x21c270843103f2)) (q (w 0x103400884dd0102 0x1f8c1b08021024e 0x5c005807f00da 0xa2c114401180d2) (w 0x12945e48717031e 0x35406386570ae6 0x1034001807f00da 0x9400c8021024e))))) (q (q (q (q (w 0x1f8c1b080170016 0x64034803b0022 0x14cc0058017004a 0x5c20a802c8023) (w 0x49c08081288047 0x2c0c184090042 0x1c7a010c017008e 0x224765847101fa)) (q (w 0x1a43f183610042 0xec00b8011008e 0x86008803f0046 0x1f444f6852f00ed) (w 0x14bc5dd40239fe2 0x57420a8023026e 0x8e01080170022 0x207449d80091269))) (q (q (w 0x14dc29d837913da 0x1a47f887e30fa2 0x14dc5dd40098076 0x840118009008e) (w 0x2601580170022 0x234400b806d0079 0x174c01340118012 0x4600480110043)) (q (w 0x1f444f685d30149 0x67400b80030d0a 0x14cc0048f010022 0xe01580090042) (w 0x1b6c0ea805b0081 0x1c43e887db13da 0x21402181370d0a 0x78402c8061064e)))) (q (q (q (w 0x7c2e8804f008e 0x2b22004c0170006 0xc7c18681bb01b2 0x280c30a804d05d2) (w 0x17443e8804f130e 0x184193801f0d0a 0x1ac00b864300e6 0x2c004802f002a)) (q (w 0x2603280038006 0x45a005c0030205 0x1d244f6823f0386 0x1d7423a86190a8a) (w 0x1a45918d670ec2 0x2640f180f100de 0x4600180090016 0x15f41dd84ad02cd))) (q (q (w 0x1fe430587a30db6 0x64c52f8b530fee 0x5e4008801d01a6 0x71c03683690132) (w 0x46001800903c6 0x71c00281971835 0x39a00ac0030012 0x5404980010022)) (q (w 0x172008c00303c6 0xc4001809319b6 0x3458e800f0496 0x24008807f00f6) (w 0x974009400d8006 0x1b6c39985e9077a 0x1fe42a182690f6a 0x34bc0a083790fe2)))))) (q (q (q (q (w 0x3dc00281971e8e 0x2400581c70126 0x3403480070006 0x5e400880930b02) (w 0x14cc00181e10132 0x1e00181470012 0x3602580910035 0x1ed478480330bcd)) (q (w 0x3f3c52a87f11432 0x3dc002819700aa 0x24c2c08543001a 0xc004800b01a6) (w 0x5e407e854501e2 0x1c06980990326 0x2400181c70022 0x1e001809301ce))) (q (q (w 0x600380030001 0x4003c5330011 0x17a000c0090056 0x12005c001006a) (w 0x27946b380d300a6 0x400580f100d2 0x2400181e30132 0xc8c02b8d66800b)) (q (w 0x4002811900da 0xc00481e30132 0x14cc0248018800b 0x2e00480050002) (w 0x34c29980370129 0x400580f101fa 0x2400281c70132 0x1c03940018006)))) (w 0x2400180310002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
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
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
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
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2454614 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3901,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1000 u116 116),Z1774,(R Z2747 u125 125)⟩,⟨⟨(R u71 Z312 71),Z3983,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u32 Z1168 32),(R u70 Z1950 70),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z533,Z4068,Z533,Z533⟩,(R Z1372 u123 123),Z2251,Z3417⟩,⟨(R u1 Z798 1),Z1506,(R u57 (R u50 Z2490 50) 57),Z3696⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3919,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1043,(R u52 Z1811 52),Z2787⟩,⟨⟨(R u1 Z379 1),Z4005,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1235 57),(R u71 Z1999 71),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z616,Z4103,Z616,Z616⟩,Z1391,(R Z2302 u61 61),Z3500⟩,⟨(R u50 Z854 50),Z1575,(R u50 Z2548 50),Z3760⟩⟩,⟨⟨⟨Z141,(R Z3943 u76 76),Z141,Z141⟩,(R u6 Z1077 6),(R Z1851 u116 116),(R u120 Z2836 120)⟩,⟨⟨Z437,(R Z4026 u76 76),Z437,Z437⟩,(R Z1291 u58 58),(R u57 Z2074 57),(R u120 Z3301 120)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z4127,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1445,(R u48 (R u46 Z2342 46) 48),Z3569⟩,⟨Z913,Z1640,(R (R Z2645 u116 116) u123 123),Z3830⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3961,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1120 7),(R Z1901 u69 69),(R u120 Z2893 120)⟩,⟨⟨Z481,Z4047,Z481,Z481⟩,(R Z1321 u122 122),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3352⟩,⟨⟨(R u71 Z720 71),Z4165,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1481,Z2401,Z3616⟩,⟨Z951,(R u50 Z1701 50),Z2707,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3905,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1004,Z1780,(R Z2752 u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3987,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u120 Z1196 120),(R u7 Z1965 7),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R Z553 u44 44),Z4075,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u32 Z1376 32),(R (R Z2271 u76 76) u112 112),Z3432⟩,⟨(R u65 Z821 65),Z1516,(R u57 Z2499 57),Z3710⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3927,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1053 u69 69),Z1829,(R Z2804 u114 114)⟩,⟨⟨Z391,Z4011,Z391,Z391⟩,(R u121 Z1251 121),(R u71 Z2004 71),(R (R (R Z3237 u31 31) u59 59) u61 61)⟩,⟨⟨Z625,Z4110,Z625,Z625⟩,Z1395,(R (R Z2326 u110 110) u125 125),Z3522⟩,⟨(R u50 Z863 50),(R Z1581 u96 96),(R (R u50 Z2566 50) u58 58),Z3776⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3947,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u70 Z1091 70),Z1869,(R u120 Z2840 120)⟩,⟨⟨Z447,(R Z4031 u76 76),Z447,Z447⟩,(R Z1295 u58 58),(R u57 Z2081 57),Z3319⟩,⟨⟨(R u70 Z673 70),Z4134,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1454 u31 31) u61 61),(R u46 Z2354 46),Z3575⟩,⟨Z926,(R u1 Z1655 1),(R u52 (R u50 Z2651 50) 52),Z3839⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3969,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1139 71),(R u6 Z1912 6),(R u120 Z2900 120)⟩,⟨⟨Z495,Z4052,Z495,Z495⟩,(R Z1346 u59 59),(R (R Z2191 u44 44) u59 59),Z3375⟩,⟨(R u71 Z729 71),(R u32 Z1485 32),Z2422,Z3620⟩,⟨Z963,Z1721,(R Z2722 u61 61),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3909,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1019,Z1789,(R u50 Z2760 50)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3993,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1220 57),(R u7 Z1977 7),Z3158⟩,⟨⟨Z596,Z4080,Z596,Z596⟩,(R u32 Z1381 32),Z2276,Z3439⟩,⟨(R u65 Z830 65),(R Z1528 u96 96),(R u57 Z2506 57),Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3933,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1060 6),Z1836,Z2820⟩,⟨⟨(R u65 Z405 65),(R Z4015 u76 76),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1258 121),(R Z2034 u56 56),Z3257⟩,⟨⟨Z633,Z4114,Z633,Z633⟩,Z1416,(R u48 (R u46 Z2331 46) 48),Z3548⟩,⟨Z876,(R Z1585 u96 96),Z2632,Z3800⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3951,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1099 70),Z1883,Z2845⟩,⟨⟨Z466,Z4036,Z466,Z466⟩,Z1301,(R u46 Z2122 46),Z3327⟩,⟨⟨(R u7 Z688 7),Z4139,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1466,(R u48 Z2387 48),Z3591⟩,⟨Z933,(R u65 Z1673 65),(R u52 (R u50 Z2661 50) 52),Z3858⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3975,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1148 71),(R u6 Z1921 6),(R u120 Z2909 120)⟩,⟨⟨Z513,Z4058,Z513,Z513⟩,Z1353,Z2201,Z3382⟩,⟨(R u48 Z746 48),Z1490,(R Z2429 u112 112),Z3635⟩,⟨Z978,(R Z1744 u114 114),Z2730,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3915,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1034,Z1798,(R u50 Z2771 50)⟩,⟨⟨(R u1 Z370 1),Z3997,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1229 57),(R u71 Z1991 71),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z609,Z4087,Z609,Z609⟩,(R u32 Z1387 32),(R u46 Z2283 46),Z3446⟩,⟨Z840,(R Z1533 u96 96),(R u121 Z2531 121),Z3746⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3937,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1069 6),(R Z1846 u116 116),(R Z2829 u56 56)⟩,⟨⟨Z421,(R Z4020 u76 76),Z421,Z421⟩,Z1269,(R Z2059 u112 112),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u6 Z644 6),Z4121,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1427 u76 76) u96 96),(R u46 Z2337 46),Z3563⟩,⟨(R Z896 u114 114),(R (R u32 (R Z1610 u31 31) 32) u64 64),(R (R Z2641 u116 116) u123 123),Z3806⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3957,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1105,Z1890,Z2850⟩,⟨⟨Z474,Z4042,Z474,Z474⟩,(R Z1317 u122 122),Z2158,Z3337⟩,⟨⟨(R u7 Z701 7),Z4157,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1477 u125 125),Z2393,Z3598⟩,⟨Z942,(R u65 Z1685 65),(R (R u52 Z2672 52) u56 56),Z3863⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3979 u76 76),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1155 71),(R u70 Z1938 70),(R u57 Z2927 57)⟩,⟨⟨(R Z522 u76 76),Z4063,(R Z522 u76 76),(R Z522 u76 76)⟩,Z1360,(R (R Z2219 u105 105) u123 123),Z3388⟩,⟨(R u48 (R u32 Z758 32) 48),(R u32 Z1496 32),(R Z2433 u112 112),Z3665⟩,⟨Z988,Z1754,Z2738,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3902,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1001 u116 116),Z1775,(R Z2748 u125 125)⟩,⟨⟨(R u71 Z313 71),Z3984,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u32 Z1174 32),(R Z1952 u110 110),Z3052⟩,⟨⟨(R Z550 u44 44),Z4071,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1373 u123 123),Z2252,Z3418⟩,⟨(R u1 Z804 1),Z1512,(R u57 (R u50 Z2493 50) 57),Z3701⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3920,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1045,(R u52 Z1818 52),Z2788⟩,⟨⟨(R u1 Z382 1),Z4006,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1237,(R u71 Z2000 71),(R (R (R (R Z3233 u31 31) u59 59) u61 61) u64 64)⟩,⟨⟨Z618,Z4104,Z618,Z618⟩,(R u32 Z1392 32),Z2317,Z3512⟩,⟨Z856,Z1576,(R u52 (R u50 Z2554 50) 52),Z3762⟩⟩,⟨⟨⟨Z161,(R Z3944 u76 76),Z161,Z161⟩,Z1079,Z1852,(R u120 Z2837 120)⟩,⟨⟨Z440,(R Z4027 u76 76),Z440,Z440⟩,(R Z1292 u58 58),(R u57 Z2076 57),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u70 Z664 70),Z4129,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1450 u31 31) u61 61),(R u48 (R u46 Z2343 46) 48),Z3570⟩,⟨Z916,(R u1 Z1644 1),(R Z2646 u123 123),Z3833⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3962,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1122 7),(R Z1903 u69 69),(R u120 Z2894 120)⟩,⟨⟨Z484,Z4048,Z484,Z484⟩,Z1322,(R (R Z2169 u110 110) u122 122),Z3353⟩,⟨⟨(R u71 Z723 71),Z4166,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1482 32),Z2419,Z3617⟩,⟨Z952,(R u50 Z1707 50),Z2710,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3906,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1006,Z1783,Z2753⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3988,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u120 Z1202 120),(R u7 Z1968 7),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z580,Z4076,Z580,Z580⟩,Z1378,(R (R Z2272 u76 76) u112 112),Z3433⟩,⟨(R u65 Z824 65),Z1517,(R u57 Z2502 57),Z3712⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3928,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1054 u69 69),Z1830,Z2806⟩,⟨⟨(R u65 Z396 65),Z4012,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1252 121),Z2005,Z3245⟩,⟨⟨(R Z627 u69 69),Z4111,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1403,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3524⟩,⟨Z866,(R Z1582 u96 96),Z2594,Z3778⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3948,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1093 70),(R Z1874 u5 5),(R u120 Z2841 120)⟩,⟨⟨Z453,Z4032,Z453,Z453⟩,Z1296,(R u57 Z2083 57),Z3320⟩,⟨⟨(R u70 Z676 70),Z4135,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1455,Z2382,Z3578⟩,⟨Z928,(R u1 Z1656 1),(R u52 Z2655 52),Z3840⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3970,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1142 71),(R u46 (R u6 Z1914 6) 46),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z496,Z4053,Z496,Z496⟩,(R (R Z1347 u31 31) u59 59),(R (R Z2193 u44 44) u59 59),Z3376⟩,⟨(R u71 Z730 71),Z1486,Z2424,Z3623⟩,⟨(R u52 Z964 52),Z1724,(R Z2725 u61 61),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3910,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1022,Z1794,Z2761⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3994,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1223 57),(R u7 Z1978 7),(R u46 Z3178 46)⟩,⟨⟨Z599,Z4081,Z599,Z599⟩,(R u32 Z1382 32),(R u46 Z2277 46),Z3441⟩,⟨(R u65 Z832 65),(R Z1529 u96 96),(R u121 Z2525 121),Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3934,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1063 6),Z1838,Z2821⟩,⟨⟨(R u65 Z408 65),(R Z4016 u76 76),(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1260 121),Z2038,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u6 Z635 6),Z4117,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1422 u76 76) u96 96),(R u48 (R u46 Z2332 46) 48),Z3550⟩,⟨Z882,(R u32 Z1601 32),Z2633,Z3801⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3952,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1100 70),Z1884,Z2846⟩,⟨⟨(R Z468 u76 76),Z4037,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1303,(R u46 Z2124 46),Z3331⟩,⟨⟨(R u7 Z691 7),Z4153,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1468,(R u48 Z2388 48),Z3593⟩,⟨Z935,(R u65 Z1676 65),(R u52 (R u50 Z2662 50) 52),Z3859⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3976,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1150 71),(R u46 (R u6 Z1923 6) 46),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z516,Z4060,Z516,Z516⟩,Z1354,Z2203,Z3384⟩,⟨(R u48 (R u32 Z749 32) 48),(R u32 Z1492 32),(R Z2430 u112 112),Z3642⟩,⟨Z979,Z1746,Z2732,Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3916,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1037,Z1799,(R u120 Z2781 120)⟩,⟨⟨(R u1 Z373 1),Z3998,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1231 57),(R u71 Z1993 71),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z610,Z4088,Z610,Z610⟩,(R u32 Z1388 32),(R u46 Z2285 46),Z3465⟩,⟨Z845,Z1571,(R u121 Z2532 121),Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3938,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1071 6),(R Z1848 u116 116),(R u120 Z2833 120)⟩,⟨⟨Z424,(R Z4021 u76 76),Z424,Z424⟩,Z1271,(R u57 Z2067 57),Z3291⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z4122,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1428,(R u46 Z2339 46),Z3564⟩,⟨Z898,(R (R u32 (R Z1611 u31 31) 32) u64 64),(R (R Z2642 u116 116) u123 123),Z3809⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3958,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1110,Z1892,Z2858⟩,⟨⟨Z477,Z4043,Z477,Z477⟩,(R Z1318 u122 122),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3339⟩,⟨⟨(R u7 Z704 7),Z4159,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1478 u125 125),Z2394,Z3613⟩,⟨Z945,(R Z1687 u105 105),Z2700,Z3864⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3980 u76 76),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1156 71),(R u70 Z1941 70),(R u57 Z2928 57)⟩,⟨⟨(R Z524 u76 76),Z4065,(R Z524 u76 76),(R Z524 u76 76)⟩,Z1365,(R (R Z2220 u105 105) u123 123),Z3405⟩,⟨(R (R (R Z790 u76 76) u96 96) u112 112),(R u32 Z1497 32),(R u48 (R u46 Z2439 46) 48),Z3670⟩,⟨Z989,Z1760,Z2739,Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3903 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1002 u116 116),Z1777,(R Z2750 u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3985,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1186 u56 56),Z1958,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z551 u44 44),Z4072,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1374 u123 123),Z2257,Z3425⟩,⟨(R u1 Z809 1),Z1513,(R u57 (R u50 Z2496 50) 57),Z3707⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3921,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1048,Z1826,(R u120 Z2793 120)⟩,⟨⟨(R u1 Z383 1),Z4009,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u121 Z1246 121),(R u71 Z2002 71),(R (R (R (R Z3234 u31 31) u59 59) u61 61) u64 64)⟩,⟨⟨Z619,Z4107,Z619,Z619⟩,(R u32 Z1393 32),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3517⟩,⟨(R u50 Z858 50),Z1578,(R u52 (R u50 Z2557 50) 52),Z3763⟩⟩,⟨⟨⟨Z164,Z3945,Z164,Z164⟩,(R u70 Z1086 70),Z1860,(R u120 Z2838 120)⟩,⟨⟨Z443,(R Z4029 u76 76),Z443,Z443⟩,(R Z1293 u58 58),(R u57 Z2078 57),Z3317⟩,⟨⟨(R u70 Z667 70),Z4130,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1451 u31 31) u61 61),(R u48 (R u46 Z2345 46) 48),Z3572⟩,⟨Z921,(R u1 Z1647 1),(R u52 (R u50 Z2649 50) 52),Z3835⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3967,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1126 7),(R Z1904 u69 69),(R u120 Z2895 120)⟩,⟨⟨Z490,Z4049,Z490,Z490⟩,(R (R Z1344 u31 31) u59 59),Z2170,Z3372⟩,⟨⟨(R u71 Z726 71),Z4167,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1483 32),Z2420,Z3618⟩,⟨(R u52 Z955 52),(R u50 Z1710 50),Z2713,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3907,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1013,Z1784,(R u50 Z2758 50)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3991,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1210 u96 96),(R u7 Z1971 7),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z583,Z4078,Z583,Z583⟩,Z1379,(R (R Z2274 u76 76) u112 112),Z3434⟩,⟨(R u65 Z826 65),Z1525,(R u57 Z2503 57),Z3716⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3929,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1055 u69 69),Z1832,Z2817⟩,⟨⟨(R u65 Z399 65),Z4013,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1255 121),Z2011,Z3246⟩,⟨⟨(R Z628 u69 69),Z4112,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1405,(R (R Z2328 u105 105) u125 125),Z3531⟩,⟨Z872,(R Z1583 u96 96),(R u52 Z2600 52),Z3780⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3949,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1095 70),Z1880,Z2843⟩,⟨⟨Z454,Z4033,Z454,Z454⟩,Z1298,Z2086,Z3321⟩,⟨⟨(R Z682 u110 110),Z4137,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1457,(R u48 Z2383 48),Z3579⟩,⟨Z929,Z1661,(R u52 Z2656 52),Z3841⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3973,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1144 71),(R u6 Z1915 6),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z500,Z4054,Z500,Z500⟩,Z1349,(R (R Z2194 u44 44) u59 59),Z3378⟩,⟨(R u71 Z732 71),Z1487,Z2425,Z3625⟩,⟨(R u52 Z970 52),Z1730,(R Z2726 u61 61),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3911,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1025 u5 5),Z1795,Z2762⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3995,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1225 57),Z1979,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z601 u5 5),Z4084,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1385,(R u46 Z2278 46),Z3443⟩,⟨(R u65 Z834 65),(R Z1530 u96 96),(R u121 Z2528 121),Z3724⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3935,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1065 6),Z1840,Z2823⟩,⟨⟨(R u65 Z411 65),(R Z4017 u76 76),(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1261 121),(R u120 Z2043 120),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u6 Z638 6),Z4118,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1424 u76 76) u96 96),(R u48 (R u46 Z2333 46) 48),Z3557⟩,⟨(R Z894 u114 114),(R u32 (R Z1608 u31 31) 32),Z2636,Z3803⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3955,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1102 70),Z1886,Z2847⟩,⟨⟨(R Z469 u76 76),Z4038,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1307,(R u46 Z2135 46),Z3333⟩,⟨⟨(R u7 Z695 7),Z4155,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1471,(R u48 Z2390 48),Z3594⟩,⟨Z937,(R u65 Z1679 65),(R u52 (R u50 Z2663 50) 52),Z3860⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3977,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1152 71),(R u46 (R u6 Z1925 6) 46),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z519,Z4061,Z519,Z519⟩,Z1356,Z2214,Z3385⟩,⟨(R u32 Z751 32),(R u32 Z1493 32),(R Z2431 u112 112),Z3651⟩,⟨Z982,Z1747,Z2733,Z3884⟩⟩⟩,⟨⟨⟨⟨Z35,Z3917,Z35,Z35⟩,Z1039,(R u52 Z1802 52),(R u120 Z2782 120)⟩,⟨⟨(R u1 Z376 1),Z4003,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1232 57),(R u71 Z1994 71),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z612,Z4089,Z612,Z612⟩,Z1389,Z2289,Z3488⟩,⟨Z847,Z1572,(R Z2537 u114 114),Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3941,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1073 6),(R Z1849 u116 116),(R u120 Z2834 120)⟩,⟨⟨Z431,(R Z4022 u76 76),Z431,Z431⟩,Z1274,(R u57 Z2070 57),(R u120 Z3292 120)⟩,⟨⟨(R u6 Z650 6),Z4123,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1433,(R u48 (R u46 Z2340 46) 48),Z3566⟩,⟨Z900,(R (R u32 (R Z1612 u31 31) 32) u64 64),(R Z2643 u116 116),Z3823⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3959,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1113 7),Z1895,(R u120 Z2887 120)⟩,⟨⟨Z478,Z4045,Z478,Z478⟩,(R Z1319 u122 122),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3341⟩,⟨⟨(R Z709 u31 31),Z4160,(R Z709 u31 31),(R Z709 u31 31)⟩,(R Z1479 u125 125),Z2398,Z3614⟩,⟨Z947,Z1693,Z2703,Z3866⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3981,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1158,(R u70 Z1944 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z525 u76 76),Z4066,(R Z525 u76 76),(R Z525 u76 76)⟩,(R Z1370 u123 123),(R Z2221 u123 123),Z3412⟩,⟨(R (R (R Z791 u76 76) u96 96) u112 112),Z1499,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3682⟩,⟨Z998,Z1763,Z2742,Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3904 u76 76),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1003 u116 116),Z1778,(R Z2751 u125 125)⟩,⟨⟨Z315,Z3986,Z315,Z315⟩,(R u120 Z1193 120),(R u7 Z1962 7),Z3097⟩,⟨⟨(R Z552 u44 44),Z4074,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1375,Z2263,Z3427⟩,⟨(R u1 Z811 1),Z1514,(R u57 (R u50 Z2497 50) 57),Z3708⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3922,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1051 u69 69),Z1827,(R u120 Z2794 120)⟩,⟨⟨(R u1 Z386 1),Z4010,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u121 Z1249 121),(R u71 Z2003 71),(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨⟨Z622,Z4108,Z622,Z622⟩,(R u32 Z1394 32),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3521⟩,⟨(R u50 Z860 50),Z1579,(R u50 Z2560 50),Z3775⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3946,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u70 Z1089 70),Z1866,(R u120 Z2839 120)⟩,⟨⟨Z446,(R Z4030 u76 76),Z446,Z446⟩,(R Z1294 u58 58),(R u57 Z2080 57),Z3318⟩,⟨⟨(R u70 Z670 70),Z4131,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1452 u31 31) u61 61),(R u46 Z2348 46),Z3574⟩,⟨Z925,(R u1 Z1653 1),(R u52 (R u50 Z2650 50) 52),Z3837⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3968,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1129 7),Z1905,(R u120 Z2899 120)⟩,⟨⟨Z493,Z4051,Z493,Z493⟩,(R (R Z1345 u31 31) u59 59),Z2185,Z3373⟩,⟨(R u71 Z727 71),(R u32 Z1484 32),Z2421,Z3619⟩,⟨Z957,Z1715,(R Z2721 u61 61),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3908,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1017,Z1786,(R u50 Z2759 50)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3992,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1216,(R u7 Z1973 7),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z590,Z4079,Z590,Z590⟩,(R u32 Z1380 32),(R (R Z2275 u76 76) u112 112),Z3437⟩,⟨(R u65 Z828 65),Z1526,(R u57 Z2505 57),Z3718⟩⟩,⟨⟨⟨Z88,Z3930,Z88,Z88⟩,Z1057,Z1834,Z2819⟩,⟨⟨(R u65 Z402 65),Z4014,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1257 121),(R u48 Z2016 48),Z3247⟩,⟨⟨(R Z630 u69 69),Z4113,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1410,(R u48 (R u46 Z2330 46) 48),Z3545⟩,⟨Z873,(R Z1584 u96 96),(R u52 Z2601 52),Z3794⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3950,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1097 70),Z1881,Z2844⟩,⟨⟨Z457,Z4034,Z457,Z457⟩,Z1300,Z2117,Z3323⟩,⟨⟨Z686,Z4138,Z686,Z686⟩,Z1459,(R u48 Z2385 48),Z3589⟩,⟨Z931,(R u65 Z1670 65),(R u52 Z2657 52),Z3854⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3974,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1146 71),(R u46 (R u6 Z1920 6) 46),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z512,Z4057,Z512,Z512⟩,Z1350,(R (R Z2195 u44 44) u59 59),Z3380⟩,⟨Z735,Z1488,Z2427,Z3632⟩,⟨Z972,(R Z1742 u114 114),Z2729,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3912,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1027 u5 5),Z1797,(R u50 Z2770 50)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3996,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1226 57),(R u71 Z1988 71),Z3199⟩,⟨⟨(R Z602 u5 5),Z4085,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1386 32),(R u46 Z2281 46),Z3445⟩,⟨(R u65 Z837 65),(R Z1531 u96 96),(R u121 Z2529 121),Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3936,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1067 6),Z1843,Z2824⟩,⟨⟨(R Z417 u105 105),(R Z4018 u76 76),(R Z417 u105 105),(R Z417 u105 105)⟩,Z1263,(R u120 Z2049 120),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z4120,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R (R Z1426 u76 76) u96 96),(R u46 Z2335 46),Z3559⟩,⟨(R Z895 u114 114),(R (R u32 (R Z1609 u31 31) 32) u64 64),Z2639,Z3805⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3956,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1103 70),Z1889,Z2849⟩,⟨⟨(R Z473 u76 76),Z4039,(R Z473 u76 76),(R Z473 u76 76)⟩,Z1312,(R (R Z2141 u44 44) u58 58),Z3335⟩,⟨⟨(R u7 Z697 7),Z4156,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1476 u125 125),(R u48 Z2392 48),Z3596⟩,⟨Z939,(R u65 Z1682 65),(R u52 Z2667 52),Z3861⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3978,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1153 71),(R u70 Z1935 70),(R u57 Z2926 57)⟩,⟨⟨(R Z521 u76 76),Z4062,(R Z521 u76 76),(R Z521 u76 76)⟩,Z1359,(R (R Z2217 u105 105) u123 123),Z3386⟩,⟨(R u48 (R u32 Z755 32) 48),(R u32 Z1494 32),(R Z2432 u112 112),Z3661⟩,⟨Z985,Z1748,Z2736,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3918,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1041,(R u52 Z1805 52),(R u120 Z2783 120)⟩,⟨⟨(R u1 Z377 1),Z4004,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1234 57),(R u71 Z1997 71),Z3211⟩,⟨⟨Z613,Z4102,Z613,Z613⟩,Z1390,Z2294,Z3491⟩,⟨Z850,Z1573,(R u52 (R u50 Z2545 50) 52),Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3942,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1076 6),(R Z1850 u116 116),(R u120 Z2835 120)⟩,⟨⟨Z433,(R Z4023 u76 76),Z433,Z433⟩,Z1277,(R u57 Z2072 57),(R u120 Z3295 120)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z4126,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1436,(R u48 (R u46 Z2341 46) 48),Z3568⟩,⟨Z907,(R (R u32 Z1613 32) u64 64),(R (R Z2644 u116 116) u123 123),Z3824⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3960,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1116 7),(R Z1900 u69 69),(R u120 Z2889 120)⟩,⟨⟨Z480,Z4046,Z480,Z480⟩,(R Z1320 u122 122),(R (R Z2167 u105 105) u122 122),Z3351⟩,⟨⟨(R u71 Z717 71),Z4161,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1480 u125 125),Z2399,Z3615⟩,⟨Z950,(R u50 Z1696 50),Z2704,Z3868⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3982,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1163,(R u70 Z1947 70),(R u121 Z2943 121)⟩,⟨⟨Z528,Z4067,Z528,Z528⟩,(R Z1371 u123 123),(R (R Z2222 u105 105) u123 123),Z3415⟩,⟨Z792,Z1500,Z2488,Z3690⟩,⟨(R Z999 u116 116),Z1769,Z2745,Z3900⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
