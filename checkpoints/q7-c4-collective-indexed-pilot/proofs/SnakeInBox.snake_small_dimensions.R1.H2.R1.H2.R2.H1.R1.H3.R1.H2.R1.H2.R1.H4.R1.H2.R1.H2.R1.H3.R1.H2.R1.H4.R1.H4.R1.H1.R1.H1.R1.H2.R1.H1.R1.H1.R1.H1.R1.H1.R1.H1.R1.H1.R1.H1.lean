import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def sCollective : Store4 := (node (node (node (node (node (node (lf 0x9803d01d00d005801c) (lf 0x6a831016a093) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x28c056027012008e042) (lf 0xfe05f82e815c09e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x348171) (lf 0x1f20ef07683ac1aa0c305f02ec16809a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7e033417a0ba) (lf 0xbf03a81c20d606a832013207f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x1fc07e) (lf 0x8003fc19c0bb) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x26803b01c00d403a019) (lf 0xbe01f40aa04d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3f01da0ea) (lf 0x1f80ec06e02f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5700f806002e816809801c) (lf 0x328131) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0xdc052027) (lf 0x29406a02d013809804b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5a82a414a0a3) (lf 0x2c415e0ab) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xec06803341940c4) (lf 0x8b813805c01e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2680fd070832417405a02a00e006a032) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x2b80dc02e013) (lf 0x17c03e017) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x33015809c) (lf 0x1c60b3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5d02d8168033) (lf 0x17e03f81ac0b6057) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x350157) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x154092045) (lf 0xff077033c1740b6) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xc2013005801c) (lf 0x15403e816c0aa014) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xfc06202f) (lf 0xd70610288132097) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1dc0be05802bc1540a6) (lf 0x3f41d80d5062830c17609c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x7002600c0018) (lf 0x70028413c098) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7e835416807f03c81840be03f01d80d4052019) (lf 0x2e605e02b814806e019) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5a01d) (lf 0xd506402d013005a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3a81b60ce0658308174097) (lf 0x3c81ac0c204f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x17e03f) (lf 0x30414b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xda06b) (lf 0xd5061028813a095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2f413a095) (lf 0x2b806402e013) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3f41d40cb05d02d015809b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x34017f) (lf 0x160030817809201d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5f82ec15609b) (lf 0x5b02d0130039) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x148028012408c008) (lf 0xbf03f81d403e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xea05702b01560a2) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x3ac1c60a3) (lf 0x1d40db06c035418a0ba) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x34a137) (lf 0x5d02d00fa03d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7783b41d60cb) (lf 0x1f20e006b82dc16a099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x30817c0a2021) (lf 0x7502d80da036) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x342165) (lf 0x3c80e406e029) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x9a03e41aa03801a80c8052018) (lf 0x17e06d03580fe06e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x328127) (lf 0xf906a83241700a9) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1f40d803c01c00d4064014) (lf 0xaa016c0aa04d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x13c096047) (lf 0x360179) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xf406202d) (lf 0x5c01d40e006401b80d806a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x38c18e0c3) (lf 0x76835419a094) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x17c03e81b00b803c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x6d01fc0c205f) (lf 0x2ac06102d815c06e019) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x75836c19e0cb) (lf 0x3ac17c0bb05902a8144095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x30a14b) (lf 0x7f02f01760b2056828c13805b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2b41560a5) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x17403a) (lf 0xb404e026012a092) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x26c03e01d80e006e026) (lf 0x28413e097) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7483641920c7) (lf 0x3081740b604d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x340149) (lf 0x7f03c816c09e038) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x26803c01d80e006a024) (lf 0x5c826412a089) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x15c09e047) (lf 0xcc036013) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2f815c0a6047) (lf 0xfc05e02b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5f81fa0f907083600fe05e) (lf 0x3e81740b604d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x7c02a00f0028) (lf 0x1f40da04d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7e02d80f8036) (lf 0x5a02a0130039) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1780b505902a4132094) (lf 0x15c09c0420170088032017) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6702fc1760b7) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x33817d) (lf 0x3b41d40bc05d82d414409a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6d82ec13e09b) (lf 0x15603f816c0ae046) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1b60ca05d0278138092) (lf 0xfd07583841aa0c806282d0138099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xf805c82d81680a8) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))))) (node (node (node (node (lf 0x1b405a) (lf 0x7c835416a099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xa404e023) (lf 0x2f81740b604b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x17c09e047) (lf 0xbe03800fa05b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3a41900a8) (lf 0xfe07e83a81c20d506482ec16c099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x344173) (lf 0x19e04f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbf03f41b60d505a01fc0f206102f00ec06a029) (lf 0xbe050027c134096) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x32c109) (lf 0x5b02a0130039) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x18903081740aa02c) (lf 0x318151) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x7c8364192099) (lf 0x33014b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xb805a82c8148094) (lf 0x610288136097) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6c835c192099) (lf 0xd706102dc144097) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5e01f0038) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x540260050018) (lf 0xb301b808c026) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x36c176093) (lf 0xf907583881ae0d506182fc16c0aa) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6d827c136093) (lf 0xce02d8130079) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1d00d00648318188088) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x7f83bc1d60cf) (lf 0xbe01f40c204d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x352171) (lf 0x7683a81980ac) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x338171) (lf 0x7003500ba05b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5b02a014e0a2) (lf 0x5a026012a05a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x3680fa06101d80e006a029) (lf 0x1d00b80548298148088) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xc4813005801c) (lf 0x10007c838416a099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xfc03e01b) (lf 0x360155) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1bc0be04f) (lf 0x35c18c017) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x6b03500ac054) (lf 0x6d83341960c3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7502d80d4036) (lf 0x7582ec15e0ab) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5a827412a093) (lf 0x334157) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbe05c02dc1520a3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x7f02e80fc03a) (lf 0x1840bc05702a812007603801b80d4050019) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xfa06d) (lf 0x3881840bb) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x33a13b) (lf 0x4d80ae03e01c00dc064019) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xdc066023) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x1c40b2) (lf 0x28413e09b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbf01fc0dc03e) (lf 0x12c08a043) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7783a819c0ae) (lf 0x5c82d4166095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2d80ec036013) (lf 0x26807901a8090032013) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x35a161) (lf 0xf203c01c00d4064014) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7c836c1aa0b404c01fc0c205f) (lf 0x2fc16003f81840b804f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1b605b) (lf 0x1200108078038018) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1a80cc04a015) (lf 0x7902e01540a4044) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x8403a015) (lf 0x7f83ac16e0af) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x25003801800a404c024) (lf 0x610288136095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3b415a0ab) (lf 0x7c02d8130039) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1d60db06702f817609f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x7c83641ae0d5) (lf 0x508278138098) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xe9070836c18a0ba) (lf 0x3f017c0bb05a02c8134095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7503200d4048) (lf 0x3f41d60d806a8324176099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbe05c02dc1640a6) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x2b80dc032017) (lf 0x35418807901e00e006a032) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6c035c16e099) (lf 0xc6013805c01e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2f413a09b) (lf 0xb801b80a002d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3b415a0a5) (lf 0x7582ec15805a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x15c0aa053) (lf 0x10007f833816e0ae) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x308125) (lf 0x5802a80fe07003681900b404c01840b8055) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1da06d) (lf 0xce066032c18405b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3f817c0b6057) (lf 0x3e81e40b803c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x1c80d4052019) (lf 0x7083641ae099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1c40b205502981480a3) (lf 0xf9074035c1aa0b8) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xec07583881940aa) (lf 0x75833419605a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x75836c144092) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x7c038015007d02a80ec06a028) (lf 0x2cc14a0a3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2ec16a0b3) (lf 0x1aa0bc04f8274134099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6a831016a09d) (lf 0x5f826c07f01c00dc06401f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7c02e80f003a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))))) (node (node (node (node (lf 0x7c83841b20c9) (lf 0xf906a832416a0a9) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1c80c4052027) (lf 0x640260090018) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1740a204d) (lf 0x28413a095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2fc15e0a7) (lf 0x508278130095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x34817d) (lf 0x7c03541780b605a82c81500a4) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x46013) (lf 0x1c00b805a82c814209e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2300380100064028008) (lf 0x3f81c00da06a032015009803e81840b805b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x17c0b805b82c815e0a3) (lf 0x31215d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x15402e01540a4044) (lf 0x1480308154092046) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2fe157) (lf 0xeb05f02ec14609a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x14e027) (lf 0x1fe0d705b82c814c09f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x10007c83a01b00b8) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x17302f015c0a4046) (lf 0x2f2157) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xdb06282fc1760a2) (lf 0xf906d03601ac0d5067030c14007f03e81b80d805b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7683ac1c60cb) (lf 0xfd070835c1aa0cd05e82dc16a098) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x10007c8324152099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x8083fc1f20e1) (lf 0x30813809802e0160084038019) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x34213b) (lf 0x7e03680f805a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7f03e00fc078) (lf 0x980420148094038012) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x8003841a00a0) (lf 0xd706a832016805a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x2a814c08a015) (lf 0x7f83b816e0af) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xf203c01d80e006a029) (lf 0x35816c096043) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x33c113) (lf 0x2a806102d815406a019) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xfe06b03500fc053) (lf 0x5602a014e0a5) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x5a02a0068028) (lf 0x1f00e006c83581a8098) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xea06d8314174095) (lf 0x2f41620ae) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7e82f416a09d) (lf 0x1f00e006c8358190098) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2a8130084035016008802a012) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x4001fe0be) (lf 0x2b405e02e016c09401a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xec07582fc15e0a3) (lf 0xf907703b01d60e206b03541860be05b02b815809a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7f82fc16e0af) (lf 0xe106b835416e099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x350155) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x1b609a) (lf 0x70835c1aa0c4) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x18e047) (lf 0x5f40c205e02e015c0aa019) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7f82fc16e09f) (lf 0x2c006102e016c0ae049) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xc405a02b) (lf 0x7e835017c0bb05b82d4164098) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x150028) (lf 0x5a02a00f2039) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1d406a) (lf 0x3e81840ba05b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x31214b) (lf 0x1c80d4066015) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x344165) (lf 0xf206102d8154070014) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x15602f015c0a4046) (lf 0x1800ba05a02a013007a02c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x59808c026) (lf 0x15602b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x35216b) (lf 0x5402600f2039) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xff05d82e016e0a6) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0xf806d81fc0fa06101f80ec06a029) (lf 0x8003fc1fa0f907483841b20b7) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xea074836c18a0ba) (lf 0x3f80fc06e02f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7e03200f8048) (lf 0x7f83f41c20ad) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbe05b82d415e0a9) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x17e05b01fc0dc03b) (lf 0xdb06a83241880b4) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7c83641aa0c9) (lf 0x6c02a013) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7783ac1c60cb) (lf 0x7482a414a089) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x27c07e01f80e805c01e) (lf 0x33c165) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x30817c0b6057) (lf 0x1f00e006c8350190098) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1b405a025) (lf 0xb281fc0d605e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xa6033) (lf 0x14402a012c090045) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x32015f) (lf 0x3a81b40be05d82c815c097) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x8403e017) (lf 0x36213b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7483641920c5) (lf 0x1c80dc06a019) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5a82b41520a5) (lf 0xbf01fc07602f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x33417f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0xf803f81f40c205501f80ec06a029) (lf 0x7c835c1aa094) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1700b00548298148088) (lf 0xe206b02d8130097) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xfe06e0360140076037) (lf 0x34a179) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6c835c1aa0c9) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))))) (node (node (node (node (lf 0x334167) (lf 0x8083fc1de0bf) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2500380148098048008) (lf 0x2a812408a043) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x308151) (lf 0x1f20d5062030c16809b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x35c137) (lf 0x8083841b20d1) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x8003f81c00da03f81f40f003e01d80d806a018) (lf 0xd5064831016a099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3f81840be01f) (lf 0x7e03680c205d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x9a01d) (lf 0x1c00d906b0350190098) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x354149) (lf 0x1700b205500fe079037017c0b6055024811005c01e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x34219f) (lf 0x2a806102b815406a01d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xd606a02e80a603a) (lf 0x7e03601aa0be05d82d0164098) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2ca079) (lf 0xd705b82d414c099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7f02600fc018) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x2a80d402a013) (lf 0x9c03f01d00d805c01e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2c415c0a8) (lf 0x75833c1960c3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x17c05a01f40d803b) (lf 0x6100da01c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3881760b5) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x7f83e41c20be) (lf 0x15602f015c08c016) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x16003081780b8049) (lf 0xcc04a023) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3601aa0c4) (lf 0xf906c032416a0a9) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x30817c0ae01f) (lf 0xea067033019605b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x3c80e406a029) (lf 0x64831c18a089) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x10107f03f01f00e0) (lf 0x16c0a6043) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xd404a023) (lf 0x10107f83e41b406102f0140076035) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7c83641ae099) (lf 0x1700a004c8258128088) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0xc6013005801c) (lf 0x1fe0ee075836c1760ae) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x27807c01e80e805801c) (lf 0xd806a83241580a2) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x8003f41d60b5) (lf 0x6102cc144095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6883381980c8) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0xd686803380fe03081780b605702a014808e03f01d80d4052024) (lf 0x1bc06202f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7f03bc19c0ae) (lf 0x7003441980c8) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x16e037) (lf 0xea06c035417405a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6b02d8136097) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x3801a20cb) (lf 0x6c835c1aa099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3f81bc0be03f) (lf 0x156030816c0ae016) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5a026c130095) (lf 0xda05d0270136092) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x33a15b) (lf 0x5b02a00f2039) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x5900d8024) (lf 0x75830816a092) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbf03a80fe05e) (lf 0x35816c09603b016008803801b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbf01fc0d603e) (lf 0x2e816c0aa01d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x13502a8148088014) (lf 0xe003e81e40d805b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x6d02d00b4034) (lf 0x3e81e40b8038) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x33a137) (lf 0xee075832018a0aa) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xe206503181880c3) (lf 0x1aa0b705a82a0132039) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x10007c836016a099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x26803c01a80c8048014) (lf 0xfc06401f00aa045) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1d40e906d835418a0ba) (lf 0x308144013) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7c835c1aa0c6) (lf 0x3f81780bb05b02c815c0aa) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x388176093) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x75836c19a0cb) (lf 0xd506202d0136098) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5f82c014806401fc0de06102f016c07e03b01600a4038019) (lf 0xda06703301960c2) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5f00fa05c) (lf 0x1c00da06401f40dc06c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5d02a0074028) (lf 0x1f80ec06602b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x338155) (lf 0x1fa0ee075838815409c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x16a035) (lf 0x3a817c0bb05902b814409a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xcc04e023) (lf 0xd505b82d4148099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xf807083200fe05f01d80d4052019) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x5b02a006c028) (lf 0x32813f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7e82f41760ad) (lf 0xd60618278130097) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x708364192099) (lf 0xd506482d4166099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6d82ec136093) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x8083f81f80e0) (lf 0xfd07603341740b4) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbf01fc0a204f) (lf 0xf907603ac1ae0d506182ec15809c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xf905b82d414c096) (lf 0x26803c01c00d4048014) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1d00d8068032418c088) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))))) (node (node (node (node (node (lf 0x340179) (lf 0xfc05e82d015809c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x310147) (lf 0x2020f906d03501780bb05a82c80fe061) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x17409a045) (lf 0x7603ac1aa0c305d82cc138094) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1700b505902a0144094) (lf 0x6b8354132094) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x4001fc0e006d02a00fc07d02a00ec06a029) (lf 0x1aa0c906202d0138092) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x352149) (lf 0x2f80da06a01f40d8061) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7083541920c4) (lf 0x27403c01d80c805401a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x33015d) (lf 0x32414b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x7c82e416e099) (lf 0x2840520250118088043) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xb805b82d4148094) (lf 0x7f83bc1d609e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x70834419a0c9) (lf 0xab04580bc05702300d803c018) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x62426804c01d80d4052019) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x2b80dc03e017) (lf 0x8400a0030009) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6d82ec13a09b) (lf 0x75836c1760a2) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3ac1640a3) (lf 0xbc05b82d41520a4) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1f20b705902a414c096) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x1ac056) (lf 0x3bc19e0c7) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x11c08a043) (lf 0x16502a8148092014) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xfc05e027) (lf 0x1fa0ec075830c17a0bb) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xfe05f82e816c0ae) (lf 0x3b41d60bc05d82c814409d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x7c03800f0060) (lf 0x2a006a025) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3c80e406a019) (lf 0xd806b83441900c5) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1800a204e026012005801c) (lf 0x5200aa050027012406202c0148078038019) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x4001fa0bc) (lf 0x10007e83b01760b5) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x1c00da06b03500be054) (lf 0x3c81b80d6050) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3f817c0ae01f) (lf 0x7e83ac17809c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x70828413a099) (lf 0x2c006102f016c03a019) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2a805c02a814806a019) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x6b02e80ac03a) (lf 0x10107f83e41b406102b80ec06a016) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5f82f417609b) (lf 0x1840b2051026812c094) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xb801b00a0030) (lf 0x3f81d60e106a83341740b605a81e40b6038) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2fc15e0ab) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x67032018e0c2) (lf 0x6b026c130097) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2fc0f906a01fc0c205f01d80d4052018) (lf 0xf905e02dc16a0a4) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7f83f41f20ee) (lf 0x16006401840bc05c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3e80f407601d) (lf 0x1fa0eb05f02ec1640ad) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x342135) (lf 0x7e02600f8018) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1700a404d01fa0f906a81b80c205001c00d406402c0148078038019) (lf 0x8003f41d60bb) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xca813005801c) (lf 0xd081f4076035) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5a01f407a03b) (lf 0xff07e83841760b5) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x134096045) (lf 0xbf05d02d815c09b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xfc03e017) (lf 0xe006402a00a2028) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x186093) (lf 0x17902f016c0ae016) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3bc15e0ab) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x6c0354188094) (lf 0x7c8324152099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x4001fa0ec) (lf 0xf907703ac1aa0be05d82cc154095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbe01f40d603c) (lf 0xed06c035415809b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xd604f026012e092) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x16c036) (lf 0x5d82bc15a0ab) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2fe137) (lf 0x1b00b804c8258128088) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x35c18c096) (lf 0x3081740b601d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2a807d030815c0aa044) (lf 0xc205d828813605a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x34a135) (lf 0x70828413e099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6402d8090036) (lf 0x17e03f81b80b6057) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x13401c00d4046014) (lf 0x16c09804201d80b004401b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2000f803e00ec06a029) (lf 0x3e81740b601d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x34815b) (lf 0x7d03c815406a01d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x17c0b70590298132095) (lf 0x2ac14e0a3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3881640af05502a41480a3) (lf 0x19d03f815c0a404f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x38c1560a3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x3f80fc07601f) (lf 0x7e83b41d60cd) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7582ec15a0ab) (lf 0x2bc1560a7) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6d833c1960c3) (lf 0x6b8354188099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5b02d00f2039) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))))) (node (node (node (node (lf 0x8003841b00d0) (lf 0x3e81840ba04d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x344167) (lf 0x6d02d80b4036) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x340171) (lf 0xca06303101760b3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x26c07f01d80dc04c016) (lf 0x17e06b01fc0dc05b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x34a1a3) (lf 0x2d406e03601ac09402a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2fc0fe07c03801a80b405401fc076035) (lf 0x700284130095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x332197) (lf 0x1fc0dc03e01c00dc064026) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x338149) (lf 0x31a147) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x6b03200ac048) (lf 0xb404a023) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x38c14a0a3) (lf 0xf906a832416e0a9) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1b00d00648318188088) (lf 0x38816e0b5) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5c02a813407e838419207f02f815c07e03b01c00d4058019) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x15408a043) (lf 0x22c03600f006002e012) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbe05e02ec1640aa) (lf 0xfd07583801ac0d506182f01760b605a02a814009a03f81780b603e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6d827c13a09b) (lf 0x5882bc15a0a9) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x358137) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x1de06f) (lf 0xbe01f40b803c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x35017f) (lf 0x3b41a20cd) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x14409a049) (lf 0x35816c0b404c01780b8055) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6b827c12e093) (lf 0x6a833412805a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x4001b607c) (lf 0x1d00b805802a4148088) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1b409a045) (lf 0x17003701b00a0030) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x23405a01d007803801b) (lf 0x362119) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7e83e41c20db) (lf 0x26c07901f00dc06a016) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x6a02a00a8028) (lf 0x7e82f417609d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5b026006c018) (lf 0x5f82ec16e0af) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7482e41520a7) (lf 0x186043) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2dc166093) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x6a02e80a803a) (lf 0x8003fc1fa06102d815c092016) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3f41d80bc) (lf 0x5f82f41760b3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x15c0a6013) (lf 0x7f83f41d80e1) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xdc066013) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x1b60ca) (lf 0xbe02d00fa03b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x340167) (lf 0x16003081700b604f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3bc17e0af) (lf 0xda06b01fc0c205f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x29405a0270130096042) (lf 0x1480280124088008) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x33a17f) (lf 0x5b02d006c034) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7c82e416a099) (lf 0xbf01fc0bc02f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7503500d4054) (lf 0x1c80d4066025) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x17c05d02d00fa05c) (lf 0x7902e01540a4049) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x16003081780b8020) (lf 0x6702fc14e09e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x25006f01c00bc052024) (lf 0xda061827813809b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3b419a0cb) (lf 0x1fa0d505d82e016a099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7f82fc17609f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x1f0078) (lf 0x10007c8360152099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6a83341920c5) (lf 0xeb06a830816a095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7f03a80fc06a) (lf 0x7e83601aa0c905d82d0130095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5b82bc1520a7) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x130018) (lf 0xff075836c19c0bb) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6c8354192099) (lf 0x1b80cc04e017) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2cc136093) (lf 0xbf01fc0bc04f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7e03b41980ac) (lf 0x13006802c014009404401c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x6d03580b4056) (lf 0x10007f83ac16e0af) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xc281540a6022) (lf 0x1f20ea06d835418a0ba03f81b80d6061) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x13a01d) (lf 0x2cc1560a3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbf01fc09e03e) (lf 0x16a03601ac09402a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x1c80dc06a029) (lf 0x2f816c0ae04f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5b02b81500a7) (lf 0x17e03f81b80c2057) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7582b41560a3) (lf 0x8003f41c00c805a81fc0f2038) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2ec166093) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x2e81540a6015) (lf 0x2c415c0ac) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6a82d413a095) (lf 0x3601aa0be04f8274134096) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2e2165) (lf 0x6c035419005a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xdb06c0354168098) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))))) (node (node (node (node (lf 0x190048) (lf 0x7f83ac1b60bb) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xb801b80a0030) (lf 0x6a02600a8018) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x35017d) (lf 0x6a832c186094) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xb805b82c814c096) (lf 0x15a0ab05280fe06a02d815c09c04c01f80e805c012) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x17c03e8170076035) (lf 0x15a02d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x25406a01700b0056022) (lf 0x3a80fa06d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1a8074032015) (lf 0x70035019007d03601800b805b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2dc1660a3) (lf 0x7902a814808801d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x15402e01540a4014) (lf 0x1d606b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7502e80d403a) (lf 0xee07582f81760a3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x162031) (lf 0xbc05c02d4148094) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2ac057029011806e019) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x2ae07f03081780b804b01d0070036012) (lf 0x336079) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x75036c19c0c5) (lf 0x3f81d60e2070035816c0b405502600fe07d02f016c07c03a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x77833817e09e) (lf 0x3801ac0b604c01e40b6038) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x10007c832416e0a9) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x7c83841ae0c6) (lf 0x16003081780a0020) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x35817f) (lf 0x1f40d806102f016c0a404a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2f41620ad) (lf 0x340129) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2fc14209f) (lf 0x4001fa05a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x26803801a80c8048014) (lf 0x6c832418a089) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x26807901d80d405a029) (lf 0x35816c09e04b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xc8813005801c) (lf 0x2480a4032009) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xfd07c83841b60b5) (lf 0xbc05b82d413a099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0xb4052025) (lf 0x5b827c132097) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7e83b41d609c) (lf 0xbb05c02dc15e0a9) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x19a09d) (lf 0x3f41aa0c905c02d4164094) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x15402e0154088014) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x4001fa06d) (lf 0x30817c0b601f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x33815c09e) (lf 0xf907103581aa0c405f02d813e09a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7503580d4056) (lf 0x1c20d806b832418a0a0) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1c00d406401f40ba048) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0xf906b831816c09b) (lf 0x32c1900c5) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6b82dc12e093) (lf 0x338161) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x16a03701b00d604a) (lf 0xd50610288132095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xb4056025) (lf 0xd705f02dc16a099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0xbf04001c00da06b83500fe07803080ec06a029) (lf 0x1f003c01c00d4064014) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xde06b) (lf 0x1f20d506182d016409c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbf01fc06202f) (lf 0x5a01e4072037) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3e41c20b403f81f00be03b) (lf 0x1f40da02d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x33a157) (lf 0xc6816c0a6022) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x362135) (lf 0x3e41da0d706a83201760b7) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6d8274136093) (lf 0x6783341960c3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7f83b81760b7) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0xdb03f81f40c203f01d80e006a029) (lf 0x6d03581a8053) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbe01f40d803c) (lf 0x1f80dc066027) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7e03800f8060) (lf 0x5fc0f2038) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3bc15e0a7) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0xfe06f) (lf 0xff07e03e01dc0e0) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x10107f03e01c007d) (lf 0x11b02100d4066012) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6d833817e0ae) (lf 0x6a82d4132095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x27e10f) (lf 0xb801b80d806b030013009604801d80e4056025) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x7002d00c0034) (lf 0xbf05d02b01560a2) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x148028012408c044) (lf 0x2ca03701a80a4048014) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2f2135) (lf 0x308145) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xc8813805c01e) (lf 0x1b807c032017) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x16003081780b8050) (lf 0x6c02e013) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x36c1900c5) (lf 0x3e80f406a02d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5c82d4152099) (lf 0xce81fc0ae04f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2ac14a0a3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x7c00e406a029) (lf 0xf9074036016a0a9) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x74832418a089) (lf 0x5e82ec1660ab) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x17e03f81b8076037) (lf 0xfd07583601aa0c905d82d0130095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x70034419c0cc) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))))) (node (node (node (node (lf 0x33a19b) (lf 0x3ac1760a3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x840120030009) (lf 0x2a806402a013) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xcc813805c01e) (lf 0x7c83bc1da0eb06b03541940c805d827413606c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x360167) (lf 0x8083841b20a1) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x3e81740b6055) (lf 0x75836c15c09e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1bc05e02b) (lf 0x7e83e41c20d5) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x35a119) (lf 0x10007e83a81740b4) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7f03800fc060) (lf 0x2fc15603f815c0a401f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x3081740b6055) (lf 0x310131) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xb801b80d8030) (lf 0xf906a8308144099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x14a025) (lf 0xff07e83ac1c20b7) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7f83f41f20db) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x2a80d403a015) (lf 0x6b835416e099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x66032018a0c2) (lf 0x32c18a0c3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x31812b) (lf 0x12a03500b8056025) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5602a014a0a2) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0xfd07c83841b60bb) (lf 0x1c80dc052019) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1fc0de04f) (lf 0xbe01f40c205b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x8083e41d20d9) (lf 0x7503200da048) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x4700b803c0100074034014) (lf 0x1fa0eb06c0354176099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x6d02a00b4028) (lf 0x3c80e406e019) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xfd07c836c1aa07f03e01b80c203e01d80d4064029) (lf 0x7f02e816c03f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x15409a045) (lf 0xfe06e02f015c0a4046) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7e036c1a80ba05c02d4164098) (lf 0xb705a8290132094) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x31814b) (lf 0x35c113) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x30813d) (lf 0x5a02a014a0a2) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x74832418e0c5) (lf 0x1d00b805702a414c088) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2f414209d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x1aa055) (lf 0x12408a043) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x15e09f) (lf 0xca06303101860b3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7c82e416e0a9) (lf 0x50826412a089) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5c82dc16a099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x7c82e416a089) (lf 0x7c03a80f006a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3f81840be057) (lf 0xf906c0324152099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x354188094) (lf 0x2f415a0ab) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x16a03701b00d602a) (lf 0x1fc09c04c01f80ec05801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x8003f417806d) (lf 0x68832418a089) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6402e809003a) (lf 0x2d80ec03a01b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1b40d604d) (lf 0x30808403e019) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7c83841b20d5) (lf 0xbe03500fa05b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x7c02d00f0034) (lf 0xbe01f406a02d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x360165) (lf 0x5f82f41760ab) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x75836c1960c3) (lf 0xd505e02dc16a099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x8003e41d00b8) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x3e80f4076035) (lf 0x1aa0bc05d82e016a099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3081760b3) (lf 0xd806a830816a0a2) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7c83841aa0c4) (lf 0x1fc0bc05d82c815409f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5b82bc14e0a3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x6a026c130095) (lf 0x7783a81960c5) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xf806a832417c0b705a02a0130056) (lf 0x3e41780b505902b0144094) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3fc1dc0be) (lf 0x16502e01540a4044) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6a02d80a8036) (lf 0x7501fc0f203e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x334173) (lf 0x1b807c02e013) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x152029) (lf 0x7d0360110078024) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x8003f41d80bc) (lf 0x5c02c015a0ab04d816c06102f016c0ae04c02480ec070018) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x8083f81f80f8) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x9c042017008803c012) (lf 0xca813805c01e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5e82ec15609b) (lf 0x6d82d0130095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1d406d) (lf 0x7c02d816a0b20540288130094) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbc05d82c815409a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x1fa07d) (lf 0x6a833418a0c3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xf405a025) (lf 0x1f20ec07583601ae0d505f02ec15a0a2) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3ac16a0a3) (lf 0x2d015007901e00d4064014) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6b033818e0c2) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))))) (node (node (node (node (node (lf 0xd081f40c205b) (lf 0xb204d0258128093) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xc481540a6022) (lf 0x8003f41760b5) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbe01f40d805c) (lf 0x7c83b01d60d506182ec138095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x61028812e095) (lf 0x7e83ac1c20d806a832416c0b404c81e4070035) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x7f03680fc05a) (lf 0x34816b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x350179) (lf 0xf404201d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xe906d835417409e) (lf 0x1f80f407602b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x17403a015) (lf 0x32a193) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x172039) (lf 0x354143) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xf905b82d4150094) (lf 0x5b827c12e093) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7e833017a0bb) (lf 0x17e03f818407601f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3f817c0b601f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x26c03e01c00dc064016) (lf 0x308109) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3341960c5) (lf 0x7783ac1c60ab) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5f82dc166097) (lf 0x7e82f416a0ad) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x8003fc1760b7) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x1a8054) (lf 0x26c05701f00dc06a019) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xb801b80c204d) (lf 0xc805c02a009) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x28812408e045) (lf 0x7001fc0be05b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xfe05f82e816c09e) (lf 0xeb05e02ec14609a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x7002d80c0036) (lf 0x5b02b814e0a2) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5f82020fe07c03801aa0b405401fc0f206102f80ec06a018) (lf 0x6842000fd01c00d4064024) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xd405a025) (lf 0x30817c0b604f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x8083f41f20e1) (lf 0x3500b6053) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x16c0ae053) (lf 0xf805c82d0150098) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2b807c032017) (lf 0xee068033c1940c6) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbd05d02d015809c) (lf 0x15602d815c03e019) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x34617f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x6d02e80b403a) (lf 0x1fc0bc03b01b80d4032016) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3601aa045) (lf 0xbc05d82c815e09a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6402d0090034) (lf 0x1ac0b604b01700b003c01c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbe05e02ec16a09a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x32c18e0c3) (lf 0x7083601a00a0) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5fc1a803801a80c8052019) (lf 0x17c03e816c0aa03c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2fc13e09b) (lf 0xd806a832416a0a2) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5680c205e02d814807601d) (lf 0x310109) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x3f81840be05b) (lf 0x13e01f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xc205101700b003c01c) (lf 0x7f037016c0ae016) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xcc813005801c) (lf 0xd806a832416e0b3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2a0130089) (lf 0x6b832418c099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x12c08e043) (lf 0x1840be01f40aa03b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1bc09e047) (lf 0xc305a0270130095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x146093) (lf 0x3f81e40bc03e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7f82fc1760af) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x18a045) (lf 0xf906c03241700a9) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x8083fc1fa0f9) (lf 0x1f20ee0758354154094) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbe01f40d605c) (lf 0x1fa0ea06c03541980ac) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x26c12e093) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x1c0060) (lf 0xdb06a832017409e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x17e03f8178076037) (lf 0xd405a027012a092) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x27c136097) (lf 0x2b405e02d814809401a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7c82e416a0a9) (lf 0x5d827c13605a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x34a155) (lf 0x7582bc1560a3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7003200c0048) (lf 0xff07e83e41760b7) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xf205c02a8148070014) (lf 0x16003081700a0020) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x15409b04d01c2099030017c0ac04e02480f807603801a80c805c02c) (lf 0x7d03c81b00b8038) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x2b405e02e016c0a401a) (lf 0xd4066023) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x38c14e0a3) (lf 0xd60518278130097) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7582bc15a0ab) (lf 0xfe07902d815c07c038) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2ec16e0b3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x3f80fc076037) (lf 0x3b419a0c5) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x75836c1760ac) (lf 0x67832418e0c3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x19e09f) (lf 0x14c02e013) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3ac16e0a3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))))) (node (node (node (node (lf 0x70834419e0c9) (lf 0x3e80f406a01d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5980dc026) (lf 0x6d02600b4018) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2a00600288138098048) (lf 0x7783ac1960ab) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbe05c02dc164096) (lf 0x2fe079) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x16c0aa053) (lf 0x30a12b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6240b405602a014c084012) (lf 0x748344192089) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x840120050009) (lf 0x3f81f80f9070036016e0b5) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x30817c0ae04f) (lf 0x17803c80d4066025) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x6b02600ac018) (lf 0xbc04e023) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x17e03f81ac0c2057) (lf 0x7582ec1560a3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1a2051) (lf 0xfd05d82d4148094) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbf83e01680a8) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x14409e047) (lf 0x304117) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5d82b41560a3) (lf 0xff07e83e41d60bb) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2d41660a3) (lf 0x5c826412e095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3bc1a20cf) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x4001fe0ee) (lf 0x3e81840ba01d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x26803b01c00d405a029) (lf 0x7503680d405a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x9803101700b005001c) (lf 0x1b406202d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x8003841b00a0) (lf 0x6c035c16e09f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x6d03500b4054) (lf 0x5a02b014a0a2) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1fc0de02f) (lf 0x310151) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x32011b) (lf 0x6401840bc05c02a814806a019) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3ac1b60cd) (lf 0xda05d0278136092) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x6b02d00ac034) (lf 0xb604f026012e092) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xec066013) (lf 0xd603f81b80b6016) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbc05a82c8148094) (lf 0x1ac0b805b82a4146098) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x980420160088038012) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x7002e80c003a) (lf 0x3f01b40ba03081780a0035) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x36c1a80c5) (lf 0xc205d828813e09b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x15c0a6043) (lf 0xd5066832416a099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x33a16b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x3ac1b60c3) (lf 0x1fe0eb06d833817609f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x146023) (lf 0x2fa161) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6782fc1740b6) (lf 0x10007c83a01ae0d5) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x25403a01700b0056022) (lf 0x7f03c81b80bc038) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x358179) (lf 0x6a8274132095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7c82e4152099) (lf 0x3f80fc06e01f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbf01fc0d605e) (lf 0xce05e02ec16e0aa) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x10007c83a016e0b5) (lf 0x35813008403b0158088038012) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x2b405e02e016c0a404a) (lf 0x7f83f41dc0e1) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbc052027) (lf 0xda051827813809b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7e83b01760b5) (lf 0x3f41aa0cc05b82d40f2039) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7f83b817609f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x2000db05401fc0fa06102a00f8076035) (lf 0xb905b02d0150098) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3e01d20c8) (lf 0x13c092047) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7f03580fc056) (lf 0x354128045) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6d833c144092) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x34a157) (lf 0x7403841b00d5067832c19209b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7c83641aa099) (lf 0x23403a00f0070036012) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x166033) (lf 0x17e05d02d80fe05e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6a832418a0c3) (lf 0x9a02d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x6b02a00ac028) (lf 0x1d00b805802a414c088) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xec06e033) (lf 0x3a80fe06f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbf03a80fe03e) (lf 0x6b835419a0c9) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2680fd07082e813205a02a00e006a032) (lf 0x2e816c0a604b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0xd886b434805e02e016c0ae055029014407603801a809004201e) (lf 0x27403e01e00ec06401a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3881760b7) (lf 0xbf81b80d8050) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3b417a0ad) (lf 0x2b81380920470170088032017) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7e82f41760b5) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x26803c01c00d4064014) (lf 0x25c12a093) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6a82d412a093) (lf 0xe005e027413409403e81b00bc05b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7e03500f8054) (lf 0x1fa0eb0708354176099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7f833817e0b7) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))))) (node (node (node (node (lf 0x5900d8044) (lf 0xdb06102ec14409b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x192049) (lf 0x3e81b40d602d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x14409a045) (lf 0xfe07c83bc1d80eb06b03541940be05d8274134094) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3501700b50590290130097) (lf 0xc401fc0de01e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x1fc0e006d01f80fa05d) (lf 0x7683a81960ac) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x31212b) (lf 0xea07003581a80b604c01f40bc055) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x30808403a019) (lf 0xf906c835c0fa05d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6b82dc13e097) (lf 0x14802a8140092046) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x340137) (lf 0x30c125) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5d02d8074036) (lf 0x7f83581780bb05b82c814c098) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x17e05d02d80fe06e) (lf 0xc205a8288132095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x35a157) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x2100e806a03300f0070036012) (lf 0x75833c19605a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3a41b60d506783141740a3) (lf 0xef07582fc16c09e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x8003fc1d60cf) (lf 0x1bc0da031) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x10007e83b41d60bb) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x3601ae096) (lf 0x2c007d030817809a049) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xc4013805c01e) (lf 0xa38108044012) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xff075036c18a0be) (lf 0x17c03e81b00c205b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7f83bc1d60af) (lf 0x7f03581840bc049) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x7c03680f005a) (lf 0xb605a02a00f2039) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7e03e00f8078) (lf 0x1bc0d604f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x81813005801c) (lf 0x10007c836016e018) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xed05e82e81680a1) (lf 0xb005580c205c02d815c032015) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x1b40d602d) (lf 0xff06702fc16e0ae) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x36c18a0c3) (lf 0x6b032018e0c2) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x30816a0b3) (lf 0xd706182b813c096) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x15402e015406a013) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x7f03f00fc07c) (lf 0x2d807c03a01b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x36c17e09f) (lf 0x5d82cc15609b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1f40da06b) (lf 0x1c20d706a832016e098) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1b00b8050026412c088) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x1d00d80680324188088) (lf 0x7083641ae0d5) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3601ae0c6) (lf 0x1b00b8050026412c094) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x34216b) (lf 0xff07e83e41d00d8) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xac04a023) (lf 0x75832c18605a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x7c03500f0054) (lf 0x7c02600f0018) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x34c167) (lf 0x3f017c0bb05a02c8130095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x29405a0270130096045) (lf 0x32013d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x350173) (lf 0x1d60e306a82f01700b5) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x342155) (lf 0x1b40ba04d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x35c129) (lf 0x1ac0b805b8298146098) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6602b0136095) (lf 0x66832c18605a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7f82fc1760b7) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x70036c0fe07d02a80f8076035) (lf 0x2000ff0708340138098) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2fa165) (lf 0x7f02d815c07c016) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7e03a80f806a) (lf 0x6b83541920c4) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7f03bc1d40ae) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0xbc05c02d4164094) (lf 0xef07503301960c2) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2fe0f8) (lf 0x15602f015c08a043) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2e81540a6045) (lf 0xb705a82a414c096) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x87013805c01e) (lf 0x1c20d706482f816e0b505902600f2039) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x7002a00c0028) (lf 0xee07603ac1940aa) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1840a2049) (lf 0x76838c1900c5) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xd4066013) (lf 0x7903701b00c2049) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3f817c0ae04f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x340161) (lf 0x13806c02e00f006002e012) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x19e0af) (lf 0x3f81f80f907403801ae0d5) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x70835c16e099) (lf 0xfd07582f416a05a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xd404e026012a092) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x4001f20d503f80fc076018) (lf 0xf9074035c152099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5682a414a0a3) (lf 0xf907783ac1ae0d505f02ec14409d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xb705a82a4148094) (lf 0x70835c1aa094) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x34419a0c5) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))))) (node (node (node (node (lf 0x5980dc046) (lf 0x7c835c1aa096) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x31a109) (lf 0x2a8074032015) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x17c07e01f) (lf 0x6a831013a09b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2c415a0a5) (lf 0x5c82c41520a7) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x7003500c0054) (lf 0x36c13e093) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x27403e01d80c805401a) (lf 0x3681a8053) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1b604b) (lf 0x5e82e814a095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7f03500fc054) (lf 0x3c80e406e035) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x7003580c0056) (lf 0x13001880b8058028) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xc405e027) (lf 0x3fc1f20ea071835417c0bb05b82c8144097) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xfd07683ac17a0bb) (lf 0x1f806d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5d0270136097) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x15402e015c0aa014) (lf 0x9c02e0108078038018) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6d833c19a0cb) (lf 0x1f20eb06a830817e0bb05b02d416409a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x27403e01e00ec06402a) (lf 0xac04e023) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2ac1500a5) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x308144092) (lf 0x320130089) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2c006102f015409c02e0160078038018) (lf 0x2b405e02e016c0aa01a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x4001fa0db) (lf 0x26805501e00dc06a019) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x35411d) (lf 0x17c04201f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0xd4052025) (lf 0x9a02d81680a803e80ec070036) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5c02680fd037018407603501900a403c014) (lf 0xfd07c83a01c20d8) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xd001fc0dc05e) (lf 0x34217f0b003f81740b605a02640fe06102f015c0aa05002480ec06e035) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1f40d803b01c00d4064014) (lf 0x3fc1b40bc05d82dc16a099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0xc68108044012) (lf 0x1d8074036013) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xc2813805c01e) (lf 0x17e07f03580dc05b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7083641ae0c9) (lf 0x5b82a414e0a3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6682f41740b4) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x17603b) (lf 0xfa06e03601840b6049) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3b81d80eb06d8330184095) (lf 0x700284138098) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xdb06a831017e0ba) (lf 0x5c8284132095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5e82ec16a0ad) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x7c83a01b00b8) (lf 0x7c03200f0048) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3f81840be04f) (lf 0xbe03a80fa05c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7c02d8168039) (lf 0xfc05e82e815809c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1f80e006a02e80ba03a) (lf 0x3f817c0b604f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x34a165) (lf 0x7903701b00a0038) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x15602f015c0aa016) (lf 0x3580ec056023) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7502d00d4034) (lf 0x22805400e006002a012) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7c83841b2099) (lf 0xd403e81e40b6038) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x6b433807903081780b805b02b8148076035) (lf 0x1e40aa05202200d4066025) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xdc06a033) (lf 0x2680a801e00e006a014) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3ac1c60c3) (lf 0x1fe0fd07082f416a098) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x10007c83601920a9) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x3e81840ba055) (lf 0xda04f0270136092) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x77833814e09e) (lf 0xee070035419e0cc06503181860b3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xeb06a83101840b5) (lf 0xbc05d82b414609a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5d82bc1560a3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x7c82e416e0b5) (lf 0x6a832416a099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbc01e406a019) (lf 0x2fa0d606a02d813005e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5d0278136095) (lf 0x1a003f81b80bc03e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x350135) (lf 0x13807e03a01600ac04401e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x6b02d80ac036) (lf 0x15e02f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x75038c1840a2) (lf 0x8003fc1dc0be) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x8083f81f00e0) (lf 0x19a04d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xf803f81b807c038) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0xdc05e027) (lf 0xb801b00be04f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7503381960c5) (lf 0x6a8310132097) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3ac1b60cf) (lf 0x5a82b414a0a3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2b807c02e013) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x26c0f904c81fc0c205f01d80d4064029) (lf 0x74833018e0c5) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x17407a01d) (lf 0x3e41de0ed075835c1aa0bb) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7e02e80f803a) (lf 0x1fa0d806b83541900bc) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x31c18a0c3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))))) (node (node (node (node (node (lf 0x5e00f2038) (lf 0x6a826412a093) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1540a6043) (lf 0x6d03200b4048) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x18802f813807e02e) (lf 0xef070836019e0a0) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6b833c1920c7) (lf 0x7503601ac0d505d01fc0f2038) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x5c80a4032) (lf 0x7c02d80f0036) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7901d80d405a029) (lf 0xd605b026012e092) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x330145) (lf 0x2d814c09601b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xda04d) (lf 0x7503500da054) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x8003e41b00b8) (lf 0x2f815c08e017) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5b026c130097) (lf 0xc205b8288132097) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3f81e40dc05e) (lf 0xda05d027813809b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x13407e838419205a01d80d4052019) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x6402a0090028) (lf 0xbc056027) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6d83141760a2) (lf 0x3e41d60d505f82ec16c09b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1dc0ec075830815a092) (lf 0x2ac0e006b02600b6037) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x23003800c8058028008) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x3f01d406d) (lf 0x7402fc1740b805b02a413c088) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x34a129) (lf 0x1480248118088008) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x134092045) (lf 0xfd07683ac1760b2) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x75838c1960ab) (lf 0x5d827413605a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x7003680c005a) (lf 0x2c415e0a7) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x17903f81b80c204e01d80b003c01c) (lf 0xfd07c838416e099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x17e03f81b80bc03e) (lf 0x1a80b4052025) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xf905f02dc16a096) (lf 0xff07e83841760b7) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x6a02d00a8034) (lf 0x6b82dc132097) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xc48108044012) (lf 0x75833c19a0cb) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7683ac1960ab) (lf 0x15602f016c0ae016) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbf81b80d8030) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x5d02d0074034) (lf 0x10007c83541920a9) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2f2165) (lf 0xfe05f82d815c09e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x8083e41d20b9) (lf 0x3580ec05e02b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6d830c1760ac) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x33c1960c7) (lf 0x7e02f41740b4) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2fc0d406401fc0c203f01d80d4052019) (lf 0x8403e01b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbf05d02d815c09e) (lf 0xd506102d4144095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2a807402a013) (lf 0x1b408a025) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x2fc16003f81840bc05b02a80ec06a029) (lf 0xba05a02a0074025) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbf03540fe06102f80fc076018) (lf 0x5a0260068018) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1840a204d) (lf 0x90813005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2e015c0aa03c01c00d4064019) (lf 0x79030816c0aa014) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x5c02a013) (lf 0x8083fc1fa0e1) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x26803c01c00d4064024) (lf 0xb40518270130095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5c82dc16a0a9) (lf 0x1c80dc066017) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xff075836c1760af) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x12a015) (lf 0x100070836017e09f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7e83e01d80e906d83141840ba) (lf 0x1fc0e006b032813405f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbe81fc0dc05e) (lf 0x7e83a81b00d5066030817609a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbe05b82c814c096) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x2ac07f030815c0aa016) (lf 0xbe05e02ec16409a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5c02c013407e83601900b805402640dc06102f00d4064029) (lf 0x15402e016c0aa049) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xba04f0270136092) (lf 0x2d80ec03e01b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2d4166093) (lf 0x3ac19e05a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x1f807c) (lf 0x1f80ee07583881980ca) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x24803401600a004a022) (lf 0xe006a03200a8051) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1c2061) (lf 0x2f81740b6053) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2680fd070836c1aa0ba04c80e006a032) (lf 0x17c0aa01f40b605502600e806802c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x16c076036010806c030017) (lf 0x6c035c18c096) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbd05a026012a092) (lf 0x36817c0bd05d82c8154097) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xee07603ac15a0a3) (lf 0x2fe179) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6d83081760a2) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x3f80fc07602f) (lf 0x1d00b00548298148088) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6602f41760b5) (lf 0x1dc0eb07102d014a0a2) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xeb06d83181880c3) (lf 0x4d80de05602700f80700370190078030012) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xe106a8330184094) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))))) (node (node (node (node (lf 0x7f833817e0bb) (lf 0xb281f406a02d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1840a204f) (lf 0x358167) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x30817c0ba051) (lf 0xbe05e02ec15409a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5702a014e0a2) (lf 0x7e83ac1aa0c805d02d013005a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0xec06a033) (lf 0xd5062030816a0a2) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x86023) (lf 0xd605b027812e092) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x288054026012008a042) (lf 0xfc07003681a805d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7f83e41dc0e1) (lf 0x5c02c815403f81e40dc05f02d815409204401f80ec05c01e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x2a80d4032015) (lf 0x15602f015c0aa046) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2ac05e02b814806e019) (lf 0xfc07682f416809c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6482a4132089) (lf 0xfd05f02ec16a09a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1fe07f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x35a155) (lf 0x15602b814808c016) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2ec1660a3) (lf 0xf9070035417e0a1) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5782a414e0a3) (lf 0xbc02d0150079) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x77831c17e09e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x8003fc18e097) (lf 0xbe01f407602d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x26805501d80e006a01d) (lf 0x26807d01d80e006a029) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1880a404e025) (lf 0x13008402c0148094038012) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7483641a20c9) (lf 0x3f41aa0c905e82ec16805a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x590088024) (lf 0xf805c82d8168098) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1e80ec06a01d) (lf 0x35816c09a04b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x4480a403200d0058028013) (lf 0x30816c0aa03801a80c8048019) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x16502a8148088014) (lf 0x7682a014a0a2) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x15602f015c0a4016) (lf 0x1d00d8068032418c0c4) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x8003e41d00d8) (lf 0x29c14a0a3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbc05c02d41640a4) (lf 0xd806a833416a0a2) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1540a6013) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0xfe07003681ac05f) (lf 0x350137) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1b60d406783141740a3) (lf 0x7c835c1aa0c3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xf9070836c1aa0c8) (lf 0xff07e838416e0b4) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1d00b805802a414c0a4) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x2dc16a0b3) (lf 0x7f83f41c20db) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6b832418e0c3) (lf 0x1ae057) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3bc19e0cb) (lf 0x10007c835c1aa0b8) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xc405e02b) (lf 0xe106b832415c09e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x338179) (lf 0x6b827c132097) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xf9074035c170099) (lf 0x17e03f816c0ae03e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3081740aa01d) (lf 0x7902a8148088014) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7d03701b0078030) (lf 0xfd07503801a80bb05a82900c004c0210094038012) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x34215b) (lf 0x340079) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x26c03801b80c804c016) (lf 0x5f82ec16e09f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xfd05f02ec16a0aa) (lf 0xe106a832415809c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x8083e41b20b9) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x10007c81fc0a803f01d80e406a029) (lf 0x10007f83ac17e0b7) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x8083f01f00e0) (lf 0x12408e043) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7f03200fc048) (lf 0xed075035416c0ac03c80f0070035) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbb05902a813e097) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x34817f) (lf 0x3f41d40db06603141740b5) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbf835419006101a80c8052019) (lf 0x74036015) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7e83b01980b5) (lf 0x3801ac0d406401780b6056) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7c83541920c4) (lf 0x17c0a204f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x7c03580f0056) (lf 0x6c832418e089) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x9c04a023) (lf 0x3f41f20ea06a8310168092) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x15402a8148088014) (lf 0x6c035c1920c3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5780c005f02d015809c01e) (lf 0x7f836819c0be05d82dc15e097) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x360173) (lf 0x36017d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7c83a41920a9) (lf 0x2b813c092047) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6b826412e093) (lf 0x15603f816c0ae016) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x17e03f81840ae03e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x34217d) (lf 0x7c835c1aa093) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x352165) (lf 0x6c835418a095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xda02d) (lf 0xbc02d8130079) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6c035c19e0c9) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))))) (node (node (node (node (lf 0x338165) (lf 0xee07583881940ad) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xb805802740fd06401b80c205e02a80f807603201600a4038018) (lf 0x3e80f407602d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x330147) (lf 0x1f20ec07583881aa0c305d82cc15409c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7c835c16e099) (lf 0xec07583881940af) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x7f02a00fc028) (lf 0x5b02600f2039) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1fc0de06b) (lf 0x156030816c0ae046) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7502600d4018) (lf 0x26c07f01d80e006e016) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x8003fc1d60b7) (lf 0x3f41d60d405f02ec16e0b5) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x33c173) (lf 0x312187) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5d0260074018) (lf 0x7183301900c5) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5c82dc152099) (lf 0x1ae0be05c02dc164099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7f02d80fc036) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x7c036017) (lf 0x19405a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1d80bc05802b41540a4) (lf 0xee07583881940aa) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2fc13e097) (lf 0x9c04c01700b003c01c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x17c07003500fa06c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x7c83841b20d7) (lf 0x348161) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5800c205e02e815409202e0160078038018) (lf 0xcc8108044012) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x274136095) (lf 0x1c00c803e81b80d805b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x10007c836016e0b5) (lf 0x1fc0f807003580f005f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x5cc0f2038) (lf 0x2cc14e0a3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7e02a00f8028) (lf 0x16c0a6013) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x810108044012) (lf 0x10007c835c16e099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3801b60d1) (lf 0x54829c14a089) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x29406a0270130096042) (lf 0x1fe0ef075836c1760ae) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5f00fa03c) (lf 0x7e83a817809d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x8083f41da0bd) (lf 0x5f82dc14e097) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5c826412e089) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0xbf01fc0bc03e) (lf 0x308131) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xe906d831417e0ba) (lf 0x3f01dc0eb07103541900c5) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x310127) (lf 0x17e07503580fe05b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x70028413c09c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x3501960c5) (lf 0xdb06a831017409e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x18803f813807e03b) (lf 0x142021) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x19604b) (lf 0x1f80ee075835418a0c3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xb281f40d805c) (lf 0x1c20c905a82a413a099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x2a810007c835c1a806102d80e406a029) (lf 0x75830816e092) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3521a7) (lf 0x7c83841aa094) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbf01fc0c204f) (lf 0x1b407a02d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x16402a813406a029) (lf 0xb805a82c807a025) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x2f0079) (lf 0x1e80d4066025) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3621af) (lf 0x5a02b01500a5) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7e83b41d60ad) (lf 0x70035419a0bd05c02dc16a0b20548294132094) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x36c17609f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x33a17e0b005502680f903f81840b805501f80f007603601a80b805001e) (lf 0x7e83e41d80e1) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xeb06c03541840b5) (lf 0xd605b0278130097) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7503800d4060) (lf 0xa304f027013605b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7f03bc1d40ce) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x7e833017a0b5) (lf 0x1780b605902900f2039) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2fc0da06a81fc0f206102f015007e03b01c00d4052018) (lf 0x7c83a41b20b9) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3e81740aa01d) (lf 0xf906b83241700a9) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xde04f) (lf 0x17e03f81800aa051024011405c01e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x1c00da06b02d00be034) (lf 0xee07603ac1c40ca) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6a03200a8048) (lf 0x6d0270136097) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1a806402a013) (lf 0x13405a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7082dc132056) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x340157) (lf 0x27c07e01f80d805c01e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2f415a0a5) (lf 0x1f20e106d8354168098) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xc405a025) (lf 0x1aa0bc05a82c8148099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3b41d409d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0xda06a01f40c205d) (lf 0x17007501b80c2049) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3e01d20a8) (lf 0x1de0eb06102f817609a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7482a414e0a5) (lf 0x17e07f03f41d60e106b03541920b605a02600fe05b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1d00d80648318188088) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))))) (node (node (node (node (lf 0x15c092047) (lf 0xfa06c01d80e006a014) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xc28108044012) (lf 0x2a807d02a814809a049) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x336171) (lf 0x2a80d404c01700a4035) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2c41580a8) (lf 0x5f81fc0d604c016c07c018) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x10007c835416e099) (lf 0xbc0500274134094) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x13601b) (lf 0x1ac0b604b01d80ac038012) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x15101880b8058028) (lf 0x6c035413a099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7f02d00fc034) (lf 0xfd07582ec15805a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x7003680be057) (lf 0x30a183) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xde02f) (lf 0x1fe0f906a82ec16e096) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1b00b80500264128088) (lf 0x5e82e416a095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x15a09d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0xbf01fc0dc05e) (lf 0x1600308178092020) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1860a3) (lf 0x5f82ec1660ab) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x112009) (lf 0x3f81c00ba05b02600f205b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x19a0ad) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x6b831816e093) (lf 0x38816e093) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x34a149) (lf 0xff05e02ec16e09a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x36c19409a) (lf 0x1a103e81b00c205b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x35a1ab) (lf 0x2d806a033) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x1f2079) (lf 0x3c80e4052019) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3601aa094) (lf 0xfd07c83ac1c20bb) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x24c03601700a004e022) (lf 0x2fc07f030815c076037) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xe005d02d00c0033) (lf 0x3581800b6055028813009604802280ec066022) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0xec066023) (lf 0x2ac06102b814806e01f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xf403a015) (lf 0x1f20d706a82dc16809c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3501700b50590290130092) (lf 0x5e82d414a095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1f80ea07003500d405d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x20007c03c80ec06a029) (lf 0x7c835c1aa0c4) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x1d20db06a831417409e) (lf 0x75836c1760ab) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7e03580f8056) (lf 0x3b41620ad) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbe05d82c815a09a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x7c83641ae0c9) (lf 0x4001fe0af) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x5b01fc07e03b) (lf 0x2ac0d605b02600bc055) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x30816e0b3) (lf 0x5e82d4166095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x2d8076033) (lf 0x1800be05a02b013805c01e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x17a03d) (lf 0xbe05c02dc14c096) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x15c08e043) (lf 0x3580ec05a02b) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x14c08e043) (lf 0x31a115) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x8003f41f20d805d01fc0bc03b01a80a4048018) (lf 0xe003e81e40b6038) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x358173) (lf 0xaa0450160088038012) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7e02d00f8034) (lf 0x38c18a0c3) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xd806b832416a0b3) (lf 0xad01780b605202500fc076033) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xbe05d82c815409a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x35817d) (lf 0xd505c02d4150093) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xee07603ac1c40aa) (lf 0x338135) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6b03381900c7) (lf 0x7083641aa099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x26c12a093) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))) (node (node (node (lf 0x168034) (lf 0xdb065830c15c09e) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x132019) (lf 0xda04c01e80e806801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x7083641aa0c9) (lf 0x1f80ec06e01f) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x15402e015c0aa044) (lf 0x14a02d0138096045) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x26c03e01c00dc064026) (lf 0x2fc1620af) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x38c1960c3) (lf 0x2c415a0ab) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xdb06a8310168098) (lf 0x70835416a099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6c02dc132056) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0xdc04e023) (lf 0x1bc0da051) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x6d82f41760b3) (lf 0xfe07d036017807c03c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x12e017) (lf 0x7f83f41c20bc) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x15403081540a404d) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c))) (node (node (lf 0x2e01600a404d01fa0c803701840bc05501c80d4064029) (lf 0x6b835416a099) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xb801b80d8050) (lf 0x3b01d60cd05d8288136095) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0xea06703301960c2) (lf 0xd806a82d013005a) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)) (node (lf 0x3ac1860b2) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c) (lf 0x9803d01d00d005801c)))))))
set_option maxRecDepth 65536 in
private def progC0 : Prog := (q (q (q (q (q (q (q (q (w 0x1600380050005 0x3c77ac00d0015 0x6277cc0111def 0x3bec00b4efb8036) (w 0x7477e80149dfb 0x8477fc01f1dfb 0x8c78080129e03 0x3c0148027004a)) (q (w 0xba781c02d0056 0xdc01a80330062 0xe47828f029e0b 0xf2781c03b0062) (w 0x3c260208f07807e 0x11c785c0450085 0x1247868f089e1b 0x3c26027804d0096))) (q (q (w 0x12a029c05300a1 0x3c3c0294f0f9e1a 0x3c260298f0880a7 0x16c02c805700a9) (w 0x3c4602f805d0096 0x192784cf111e11 0x18a788c06900ce 0x1bc036806b1e22)) (q (w 0x94011807300e2 0x3c4678880609e23 0x1ec03c807700e9 0x1f402780510096) (q (w 0x22c04480869e27 0x23c78bc08d1e2b 0x24478c80849e33 0x20a042c0950126) (w 0x242041c097010a 0x25604980859e2a 0x27c04e809b011a 0x29c05280a30142))))) (q (q (q (w 0x3c6e05880ae812f 0x21c05b4f1d8166 0x2e478fc08f016f 0x2ec79080b49e43) (w 0x2f47918f1c9e47 0x30c06080bf011e 0x3c9605c80070006 0x3c9e0628f250159)) (q (w 0x32c06480c71e49 0x9400380cf019a 0x3c9a063c0d10172 0x2d478b40c7818e) (w 0x36c06c4f2581aa 0x38406f806f01ba 0x2f406dc06f01c6 0x39479380d69e4f))) (q (q (w 0x35c00440d780de 0x23c06b8f2481af 0x35c06940d780de 0x34c06340d381ce) (w 0x3a479140c781a2 0x3c8407640d381d6 0x3c8206bc0f101de 0x3c9607a80a301e6)) (q (w 0x35e0468f2501ad 0x34e07b80d701a5 0x35e00d80fb010d 0x3fa793c0d701f1) (q (w 0x3ca407e4f298202 0x42408381050206 0x43c010810d0216 0x3c9a795c1130222) (w 0x21a795c1151e56 0x23c796c119022e 0x46c7978f2a9e5f 0x3ac08e808d1e57)))))) (q (q (q (q (w 0x23c090811f01da 0x3dc06940f781ee 0x49479040d38246 0x2b4094812701aa) (w 0x23478f40d58256 0x3b4075812d0172 0x3cbc09840f781de 0x4ce09980d8823f)) (q (w 0x4ec09c8137026a 0x504796813f027a 0x3c7c08f4f1f8182 0x5240a381450286) (w 0x44c0a681110296 0x4ba08fc14f0236 0x54c0648151023e 0xc06780cd02aa))) (q (q (w 0x47e0ad815902ae 0x5720a1c15f010d 0x51e0b080d70286 0x59c0b28f1502c5) (w 0x21a0acc16b02d2 0x5740b6415d82de 0x2340478f150286 0x57c0ac415f817a)) (q (w 0x4bc0b9814b02e2 0x3cba0acc17702ea 0x57c0ac415f811a 0x566046808f0236) (q (w 0x3a408d8159028d 0x51c7914147811e 0x51c08f414781d2 0x3da08fc0e91e4a) (w 0x3dc06a40f7823e 0x2340478f2a81ab 0x3b4075812d023a 0x5fc0be817a81ef))))) (q (q (q (w 0x51e0c18181023f 0x57e0c2814701fd 0x414081815f02f1 0x6240c38109020e) (w 0x44408780210316 0x5cc0c680e90226 0x58e08a8175031e 0x58a0b6c0870321)) (q (w 0x564796814302da 0x1fc08d80e9011e 0x58e004812100ca 0x94090816301ed) (w 0x35607b80d481ef 0x182069c0d501a5 0x3cb40ca40d381a6 0x64a06ac12f032e))) (q (q (w 0x62c0cd819901aa 0x4440ce8165029a 0x67a06ac155029e 0x58e0d080f780e6) (w 0x46c046816301a9 0x6a40d381a50346 0x19206ac1ad0356 0x5660d7802302b2)) (q (w 0x566004815901a1 0x1fa0acc1590049 0x56406a415982b2 0x34a06ac1b1035e) (q (w 0x6cc06c40d381aa 0x6840db81b5017a 0x49406b8f2d002e 0x5b40dc40d5811e) (w 0x6ec06b81431e5a 0x56605e808f024a 0x356068815901a9 0x19206ac0d500fd))))))) (q (q (q (q (q (w 0x35400440d581aa 0x6bc06a802281ab 0x6f406a80d281ab 0x31e06980c681a7) (w 0x3560e381c50385 0x30c05780d50165 0x3540b140d58182 0x23c0e48107020a)) (q (w 0x7020acc1cb017a 0x5640df415982b2 0x34e04080d301a2 0x34e03280d300fd) (w 0x19404080d3018d 0x31e063807e818f 0x2a2055c0c70155 0x2ac0e840a98156))) (q (q (w 0x74c06381ce818f 0x3c6c78a40c78156 0x76c05e81d901ba 0x24c04880e3011e) (w 0x34c0eb40d383ba 0x39407180cb0192 0x24c04881e103be 0x7940f181db03ba)) (q (w 0x34c03240d383ce 0x7b40f580d681a7 0x33c0f780c30126 0x2e404781db0006) (q (w 0x7c405180b9000e 0x5660ac81e882b3 0x34e055815901a5 0x20405580d303a9) (w 0x31e06980c681a7 0x732063c0c701a1 0x31e06980ab018e 0x31e04080c700c9))))) (q (q (q (w 0x34403280c70151 0x34e0fa81f30153 0x24400480251e31 0x34a0acc1f70126) (w 0x5a406380ab02b2 0x34c04b40d38152 0x5ac063808f0156 0x25e05481690172)) (q (w 0x2e40b480970131 0x2a406380ab02d6 0x25c041409781a2 0x1fa041c0ab018e) (w 0x7ec0fc80838106 0x8141018200812f 0x82479680e9040e 0x2a6045820a8133))) (q (q (w 0x2ac0db40ab80de 0x34e039801c818f 0x262063c0d3018d 0x1cc1064099818e) (w 0x83c0638098818f 0x84c10880c68133 0x8540ac809882b3 0x1cc04c81fe8133)) (q (w 0x82410d82188133 0x88409c821f043a 0x2bc111819b0332 0x2f411280d30166) (q (w 0x3740478163842a 0x8ac11480a9044e 0x5be03780e3045a 0x8bc039816f042d) (w 0x1bc071808f045a 0x8ac11481a10462 0x2620b7c2330192 0x814796409982de)))))) (q (q (q (q (w 0x83c11a80c70412 0x8da0acc07302b2 0x8ec0b180130472 0x23c116822f047a) (w 0x5620b1c1e703c6 0x23c0f181e702c6 0x23c0ac809882b3 0x38c11380dd0342)) (q (w 0x8a403780a9047e 0x26611980c90456 0x94035809903f9 0x2660378241011e) (w 0x2620acc0f70485 0x1cc124409982b2 0x58e0ac824682b3 0x45a0b7c1190495))) (q (q (w 0x45c00e411782de 0x934102816f810e 0x94c128824f007a 0x8c02f803504aa) (w 0x97412d825904ae 0x64612f802501ee 0x646047819102b1 0x9120b1c19102c5)) (q (w 0x58e047816902c6 0x39a04cc1630131 0x98c13040998132 0x9940f2816b0202) (q (w 0x58e0b1806282c7 0x64601181251e29 0x6420c9c26b04d1 0x64c13341938326) (w 0x314071810300e6 0x64c0b1419384da 0x23c004806b018a 0x8cc064822b0452))))) (q (q (q (w 0x31407b416380de 0x58a0cac0090327 0x2f406a4163832a 0x5a4047827101ab) (w 0x65c13741978342 0x3cb20cac195011e 0xc0478197824a 0x69413d41a584fa)) (q (w 0x6dc031827f0242 0x69413c41a584ca 0xa0c06482810012 0xc14280cd0186) (w 0x6dc0cf827d050e 0x69413b41a58172 0x6dc14581bb0512 0xa3c1468f2c834b))) (q (q (w 0x8d414a82930522 0xa6406281bb052e 0xa7414d825b04ba 0x8c40478051053e) (w 0xa1c15082490012 0x1c00180c50516 0x20c15241b38546 0x6e40d941b98516)) (q (w 0xaac15441b381a2 0x6e615680af046a 0x6e20dfc0bd01b1 0xa9a0dcc0bd037e) (q (w 0x30415882af0372 0x1c00180c30566 0xa6415b82b50172 0x6e40d941b984ba) (w 0x6ce0d981ca8367 0x69605c81b30349 0x20c15c81a501a1 0x69403241a58396)))))))) (q (q (q (q (q (q (w 0x6960d28274834b 0x20e04181a504e5 0x58a0cac0830329 0x39a0b1c083032a) (w 0x1cc15d416382c6 0xaf20cac083011e 0x9b415f81c700e6 0x5a40f1808f00d6)) (q (w 0x1cc16141a581ce 0x8b40478281058a 0x23c0d982c08367 0x38c07381e703c6) (w 0x8ac114806f047e 0x6e607b82c68367 0x73613f80f70591 0x6ca0dcc1cd0371))) (q (q (w 0x6920d9c0830372 0x8ac07182290366 0x69604181b900de 0x65607381a50329) (w 0x2620b1c19502c5 0x342041c08302c6 0x20c04b40838106 0x20e04180648107)) (q (w 0x1fa041c0830101 0x20c03040838106 0xb3c16682cb012f 0x58e00f801c8133) (q (w 0x654009419585a6 0x69416841a58046 0x6ce12d80f6834b 0xb5c16a41b98456) (w 0x6e60e681b8839b 0x19401181b90349 0x40c02e81090102 0x6b412d81a2839f))))) (q (q (q (w 0x74603782d900e2 0x3f20e9c1010419 0x4a0eac0ed03a6 0x76605481d782c6) (w 0x76605481d903a9 0x74603981d903a1 0x6b20ecc1b902c5 0x7a60d182db03b2)) (q (w 0x7ae17082df028d 0x42c17181eb05b9 0x42c12d82e483d7 0x7ae0f881ea83e3) (w 0x7d617582e905cd 0xbbc17681f51e29 0xbca0fbc01505e2 0x7f417141fd803e))) (q (q (w 0xb8c05280fd05ea 0x7de0fe81f683fb 0x7da0fec021015d 0x8fc06e802103fa) (w 0x8340fb81ea83ef 0x58c17b41eb803a 0x7dc0f541f78252 0x1c4037806d0152)) (q (w 0x7ac0f441eb80e6 0xbec17c808100e6 0x7460f481d083d3 0x7420f5c10900b9) (q (w 0x74604082cb03d6 0x12418082ff05f9 0x1f402783050606 0x17c183803483ef) (w 0x7fe0ff805283ff 0x12c03d81ff03ed 0xc2c18441f780a2 0x12403d82ff05fa)))))) (q (q (q (q (w 0x1f402780510096 0x846188830e83ff 0xc4c12d82110619 0x68c18c8317062a) (w 0xc7418d4211835a 0x734114831f041a 0xc8410b8234842f 0xc94191812e8433)) (q (w 0xc9c10d82188437 0x4fc196832b0652 0xb8416f8f1505da 0x2a4069806d01d2) (w 0x1bc11580250046 0x866040807300e2 0x5210ec3330661 0x8de048822781ba))) (q (q (w 0xce211bc237066d 0xd0419f833d0676 0xd1c05983450686 0xd2c106423d8692) (w 0x90c11e4243869a 0x8341a880ff069e 0xd5c1aa423d86a6 0xd64122823c848b)) (q (w 0x2bc00b835b1df6 0xd740b58101017a 0xadc1b0835f047b 0xd8c1228236848b) (q (w 0xda211bc36706ca 0x8da122c36d06d6 0xdc41b782bf048a 0xdd41b98057004e) (w 0xdf41bd837906ee 0xe0c1c0423786fe 0x12c0288385048b 0xe1c1238236848f))))) (q (q (q (w 0x37c1c4804b00a2 0xe3c1c6838a846f 0xe5a12cc387048e 0x122133c3750732) (w 0x9bc133426f8616 0xe741cd838106de 0xe0c1d0839f0096 0x52133c0510746)) (q (w 0xea41d3826f874a 0xeac0e580e702ae 0xe7c1ce839b06e2 0xeb402883a30096) (w 0xe3c139826684e7 0x9ce133839484cf 0x9ca133c267075d 0x99c1c9426784ce))) (q (q (w 0x99c1da83b30762 0xedc133839084cf 0x966133825884cf 0xef4139c3bb0771) (w 0x12c1e082bf077e 0x9de1e283c284eb 0xeb41e5837104e9 0xf3c0d84279879a)) (q (w 0x9e2143c26704f7 0xf2213cc3d1050e 0x9e41e3427984f2 0x9de13c827684f3) (q (w 0xf5413cc1db07a5 0x1fc1d48287802a 0xf5a144c1c500c2 0xdca145c37107b2) (w 0xa2c144428b8516 0x9da144c0e7075a 0x9dc13a42778512 0xcc41d683cb06e2))))))) (q (q (q (q (q (w 0xdcc1b883ad057e 0x96613a825884eb 0xe2a11bc259046d 0xda401e425987b6) (w 0xf213bc3df07ba 0xa2413b42898082 0xf841c4837f06ee 0x9dc12c427787c6)) (q (w 0x1441f283c107c6 0x96613a82670096 0x99c0e28259046d 0xe2c1c6803c846f) (w 0xfa41e583e70702 0xdcc15f83ed07d6 0x9de1d6827504ce 0x9da144c37106e5))) (q (q (w 0x9dc11b42778512 0xfba11bc275037a 0xa261428277802a 0x9c145c289000d) (w 0x1241b283f1020a 0xfd41e683f3038a 0xfe419e428d87ee 0xffc1fe83fb0442)) (q (w 0x7bc20080d907a6 0x92c05484030182 0x6c0f08404851f 0xa6c069429b8032) (q (w 0xa6c147429b8752 0x101a147c01d1dfa 0xa86154829b8812 0xf4c20183fd07f6) (w 0x7bc06c8015080a 0xa96200840b01ba 0x1014208840f0819 0xa9e00a83ef0826))))) (q (q (q (w 0x1054100825b0819 0xa9a158c4090446 0x106c20c84170562 0x10741d483ff067a) (w 0xac620f8018854f 0x108406382b10635 0xae603983a90846 0xa9e12482b9054d)) (q (w 0x5215dc42507fd 0x8ac06e82290576 0xa8215dc19f00de 0xfec21383fd0572) (w 0x5420283d30492 0x3740f780cb01b2 0xea4200840b0852 0xd0415442a180e6))) (q (q (w 0xf4c15c829b07fa 0x32c2098249080a 0x109400a801707de 0xea41ff831b0856) (w 0xaf415042bd80e6 0xea415082ba8543 0xa8415342a180e6 0x10b2150c19f0812)) (q (w 0xfec201831d07fa 0xa9e20283d30636 0x36215dc42f0635 0xaee06383a90576) (q (w 0x5406382bb054d 0x2a40f7822901b2 0x1bc0d0822b01ba 0xa82153c0730752) (w 0xa92150c073054e 0xae40cf83a90542 0xa8603982a70492 0x107415c82a1051d)))))) (q (q (q (q (w 0x1cc1538249033e 0xa3c15a428f8752 0xa8414642a18862 0xe341c583790866) (w 0xa36133838f048e 0xa32150c38704e9 0x10d213ac2750542 0x99c13a426784ce)) (q (w 0x966133825884cf 0xcd211bc259046d 0x8dc10e4237846e 0xafc0288439086e) (w 0x10fa10ec43d0876 0xf1422183c30882 0x112212cc447088a 0xb422682678896))) (q (q (w 0x9d412c42758362 0x9d6227804a84b3 0xeca146c27504cd 0x6c4228844b0052) (w 0x6c4150828c8543 0x114a150c443078a 0xb4416982a58642 0x115c0ab800308aa)) (q (w 0xa9e153804a854f 0xae622d826b08b1 0x2da15cc2b90871 0xaec01142bb81d2) (q (w 0xaf415c42bd804a 0xd215ec45f08ba 0x1194160c46308c2 0xb0c15e42c380a2) (w 0xb0e2348466857b 0x11b423582c30579 0x12411b83ab08de 0x12c23880790882))))) (q (q (q (w 0x11ca15ec051009a 0x6c4016844b04ea 0xcb409f821e84eb 0xb0e0c584751e5a) (w 0x11dc00082c30441 0x7bc1e9840507f6 0x100c16180248587 0x362161c01504f2)) (q (w 0xb1c16142c78752 0x30423c80610752 0x55a161c00303de 0x112423d42c38586) (w 0xb661dd84450593 0x14423f847d0385 0x14418782d8861f 0xb662408237079e))) (q (q (w 0x12c22082370905 0xc46222847a861f 0xc3a192c051090a 0x1222187c3cf064a) (w 0xc9424343258916 0x88c248848f091a 0x34c15184950926 0x126c24c8497002a)) (q (w 0xa92192c0c1039a 0xc22a8331893a 0xc9619a8324866b 0xc740c6840d093d) (q (w 0xc6c1ff80d3018e 0x8a40e684a10932 0x10540c684a28677 0x541ff80d3094a) (w 0x30411481cd01b2 0xd060398003050a 0xcee14283410675 0x129a192c33b0649))))))))) (q (q (q (q (q (q (q (w 0x12ac03684a900de 0x12ba1a2c4ad00ce 0xd121a5c1190962 0xd1625981810696) (w 0x12e425b84a50969 0xd121a5c4bb0316 0x30406c84a50696 0xd5679784bc868b)) (q (w 0xd7407483550689 0x80425f81990976 0x130409e8299091e 0x88c1628487082e) (w 0x83c26284c30272 0x31c25c84a5063a 0xaac1ff434581a6 0xd6c1a2435b898e))) (q (q (w 0x36400a831b07fe 0xd040608229039a 0xd060398003050a 0xa1406683410649) (w 0x55a192c4c90006 0x132a192c1bb064a 0xd16267840f099a 0x135426984d10535)) (q (w 0x34c07b84d909ae 0x521adc2a50636 0xdae26d83638976 0x734065836b06b5) (q (w 0x30400a435b8452 0x11541bf835a86ff 0xc14280cf0182 0x3cc26e812702ae) (w 0x137c100435b80e6 0x3dc101840909c2 0x13921c3c4e3040a 0xe1a1c8c2a3021e))))) (q (q (q (w 0x94151810f0722 0x73406580d300d6 0xc0618285019e 0xe1c1ad438782ae) (w 0xffc1ad834486b7 0xd0419d82290196 0x1cc17d8285019e 0xd14192434582ae)) (q (w 0x139c0ab833a864b 0x55a19dc4e905f6 0xcea1a2c4dd066a 0xd0219dc073068a) (w 0xccc275807f02ae 0xd0627482fb0992 0xa6e21183270535 0x62c07b829b09d9))) (q (q (w 0x43c27884ee8537 0x9f427981ec86b7 0xe1c1ad4387821e 0xd6c14d435b8546) (w 0x13d40f6429b804a 0xe4414d439189ee 0x13e417783468537 0xa8c1c8829a8723)) (q (w 0x32c06980c700d6 0x33c0aa80c3039a 0x1aa14dc003050a 0xe4400343918546) (q (w 0xa6e1c8829a8723 0xa6a1c8c0df09f5 0xd1427f84fd0722 0xeac06f829a8723) (w 0xa6e0398483068a 0xa6e039829b0721 0x14021c8c4fd0785 0xe421c9c50300f2)))))) (q (q (q (q (w 0xa8c1c343958726 0x23c1c38024870f 0x1414035807f00c2 0xe4424183ab01be) (w 0x8dc1c38394870f 0xe4612d8506870f 0xe4628483910045 0x142a1cac2510039)) (q (w 0x13a400a43a1872a 0x7141d182368747 0x1cc1d783a0875f 0x8a40e683ff0a1a) (w 0x1cc00182850182 0xe861fb850f02ae 0xe421d8c3a10799 0x19416883210762))) (q (q (w 0x14441f8439180e6 0x14521dbc5130763 0x1a1dec0cf0196 0xef60828517077a) (w 0xf1c1db43c780e6 0x8a40e6831b018e 0x55c039850f050a 0xf1e28c80d8876f)) (q (w 0xf241db43c98a36 0x13a428e83cd07ee 0xf4614780e6876f 0xf0c1ebc3d10101) (q (w 0xef428f43d989fa 0xef629285230a42 0x14441f885170a29 0x33c0e680cb018e) (w 0x1cc2198377050a 0x101c1de440782ae 0x8dc1c9850500e6 0x96c01143bd87ae))))) (q (q (q (w 0x101c07b440780ca 0x104606780cb080f 0xb44198441f82ae 0x149c1b4433180e6) (w 0x10dc01e843f0082 0x14bc296852b0a52 0x134299846f0a62 0x362210c04d0a6a)) (q (w 0x10c421044318a36 0x1086299846f09d2 0x14e403b85370725 0x8dc1c983aa8727) (w 0xe4c21043938666 0xf5c0ab80030182 0xcc21c9c3f7079a 0x55c00184550726))) (q (q (w 0xcc6198841e8663 0xe4e1eb84fd0879 0x120a20fc53b04a9 0x14fa210c53d083e) (w 0x10d62a082fd0616 0x11ce2a2854305f9 0x151c12a84730869 0x15241c044358092)) (q (w 0x15341c184758a96 0x92428a81210a9e 0xb4415285510456 0x10d223bc07308ae) (q (w 0xc0401e443588ee 0x154c244852c8913 0x11bc2ab83330aaa 0x1562245c07900ee) (w 0x12362ae855b049e 0x144025848d0915 0x10d2245c53d0abe 0x15542b044358916))))))) (q (q (q (q (q (w 0x127e1e083b88917 0x128e2b285630079 0x127e2b384a3093d 0x128e020856b0ad1) (w 0x151402084a3093d 0x14842b68380893f 0x127a251c3090a5e 0x15bc01a449f8946)) (q (w 0x12a424f44a9807a 0x127e2b8848d0a6a 0x1e403b849f0915 0x14f42af80510096) (w 0x122c23b448b8ae6 0x11de028804b0aea 0x12c02b84770869 0x10d629e855f00a2))) (q (q (w 0xe4a210c4350841 0xf5c1e683f70842 0x72c1c983308727 0x143c19883bc8663) (w 0x1054216439387ee 0xffc0638577063a 0x8a40e680150636 0xf1c00182850182)) (q (w 0xfdc17d807302ae 0x13ec274833309d6 0x15e41d043bd89fa 0x108627483a1879a) (q (w 0xef221ac3d70756 0xe4a1dec3d7086a 0x10841e68579077a 0xe4e1c983d88727) (w 0xf5c1de8393076d 0xe4c1c843938396 0x15ec1d04391879a 0xe4c1c843938726))))) (q (q (q (w 0xe441c343918396 0xe1e1e683d70662 0xf3411b83870535 0xa6e1c8833107ae) (w 0xf5c198829b0681 0xd061fb83cd042a 0x85414d83410675 0xcee1e6833107ee)) (q (w 0x1cc1a2833b0649 0x13a417d84c90682 0x85419883910536 0xa6e0e583f7079a) (w 0xc3a14dc29b0101 0xb62187c3cd0536 0xb661e6829b061e 0xb42187c2d308a5))) (q (q (w 0x55c0018455061e 0x15f4013804b08ae 0xb6619282d8864b 0xb0e07382d90585) (w 0x9d614d82c304e9 0xaf61e682750579 0xb0e0d582bb0345 0x1fc011808f0575)) (q (w 0xb6416142d9804a 0x4840c280628587 0x1604160847b0afe 0x117416c82c285b3) (q (w 0x3a479642c38b02 0x1fc011808f05b3 0xf2192c061004a 0xb0412985850b06) (w 0xdc420f4331891a 0xcc619d83308677 0xc9623d83310649 0x162c2c485870701)))))) (q (q (q (q (w 0x12c2c580790666 0xcc60288485009a 0x55c00183310649 0xc9614d8275079a) (w 0xd6419883250585 0x9d41e68157019e 0xc041b442c38536 0xf41d9858f0b1a)) (q (w 0x1644293858b0aa6 0x12c03c846f0666 0xc96028804d0afa 0x9d613a83250585) (w 0xfda13ac2750579 0x9d4153427584ea 0x9d613a81ca84eb 0x10e2150c2750541))) (q (q (w 0x16542c942bd8676 0xb0478684628587 0xc962cb8445087e 0xb0e01683250585) (w 0x12c22782670361 0xcc6192802c864b 0x10ec0d883310585 0xd0612a8f0e8587)) (q (w 0x9d2161c3410585 0xd1415e43458586 0x10e215ec1c907ae 0x166404880dd075e) (q (w 0x18413a83a904e2 0x4f42cd829286e3 0x16721c3c4b9094a 0xe1a1c8c1db011e) (w 0x167c1d843878722 0x7c2d0851306a2 0xe4e17a85a28723 0x169417a83930721))))) (q (q (q (w 0x2a411f83a901e6 0xb1c28d84130452 0xe1a1c8c09101ba 0x11ec2d381210722) (w 0x16a401582d3005a 0x24406e82c703c2 0x85c2d685ab03ae 0x24420980a91e2a)) (q (w 0x16041d485af0b32 0x10fa0ebc02300c2 0x70c1d9847d0782 0x11ec21d85b108a2) (w 0xffc2d9802b005a 0xb4c2da83fe870f 0xe841c343a185ea 0x104c06e8229075e))) (q (q (w 0x4742cc82f50122 0xac21c3c1a30216 0xac40b142b187fe 0xede23e843e8763) (w 0xefc1e083b70385 0x10ec2d884510766 0xb4c016847b0626 0xedc1d843b78056)) (q (w 0xec616d81ad05ea 0xd441dbc01f0025 0x16ac19385b7097e 0x23c25c8f150b5a) (q (w 0x2a410b82c70722 0x1664048841301ba 0xec21c8c3a905f6 0x16e41d485af0722) (w 0xe441c343918b76 0x16f421d81b0870f 0x16fa1c8c3730872 0x16d422943b1851e)))))))) (q (q (q (q (q (q (w 0x12a1dfc457077b 0x92a1dfc455077e 0xec21ecc163077e 0xa5c00e441f87b2) (w 0x88221ac0ab0843 0x11dc26a44778b82 0x100c1fd83fd0282 0x5223bc5c3077a)) (q (w 0x122c23b448b8b6a 0x127e2da80d888ef 0x171223bc49f08ed 0x127c23b449f8b8e) (w 0x11540f7806f01ba 0x10d223bc19f0342 0x172414b819f08ee 0x7c420f41f183e2))) (q (q (w 0xb4c2e541f180e6 0x107c1ec441f80e6 0x7c21ecc5cf0b9a 0x6e40ca41f187b2) (w 0x6d42df85d50ba6 0xf661ec85d087b3 0x7620f8c3d903e1 0x17242d985d700e6)) (q (w 0x10d40f844358b96 0x3c3c2ec41f18992 0x176c23b81f088ef 0x17820f8c481046e) (q (w 0x127e2f285430bc6 0x127e2f3849f0bbd 0x11dc2f4849f0bb9 0xdbc1b9827506de) (w 0x127c0f8449f84ea 0xffc2f5801483e3 0x12a617a8021093f 0x12ac2e944ab852e))))) (q (q (q (w 0x12ae2ea85d10bda 0xce1288033004e 0xca256c0211df9 0x832019c027095a) (w 0x12b40fa44ad82fe 0x3740548f15015e 0x17cc2f8806f0bde 0x174c176802105ea)) (q (w 0xdc1a041f586c2 0x7d625881f48963 0x17942fb847d0be9 0x3c3402185f9087e) (w 0x157401e803f04a6 0x17ec1b7804f0092 0xfc0fa403f84ea 0x6d403985fd05f2))) (q (q (w 0x7d61b782c2807f 0x1634024830b0a5d 0x17fa258c5a70587 0x12d425844b58c02) (w 0x181430144b18082 0x169c25a84b0896b 0x181c127802f0092 0xb0412a855f0096)) (q (w 0x12c613a860900be 0x7d613a84b103e9 0x174417d81f5007d 0xca01fc27506de) (q (w 0xce1b785d1007e 0xd8201fc1010c15 0x1844307403f807e 0x184c258860c8963) (w 0x14fc30a8545096f 0x1f430b84bd809e 0x146c260803e8983 0xd5c30c403f81b2)))))) (q (q (q (q (w 0x304261803e8987 0x94400e824b0c36 0xb0401382550afe 0x10cc296403f80be) (w 0x134e310861f0c3a 0x135631283bb0c45 0x11c431384d509a5 0xeca238c6290c0a)) (q (w 0x123401e44d38c56 0xb0424684d2891b 0x12c2468470891b 0x1812238c5fb0092) (w 0xc1402484b70aba 0xc1603e85fb009e 0xb0419d830508e1 0x95412786070abe))) (q (q (w 0xcee304827500be 0x182415b833b007d 0x6d403985fd04ea 0xa3c040403f83ea) (w 0xc4146802c88e3 0x11c2146c2750072 0x3bfc011428d851a 0x123600983a90042)) (q (w 0xb4015848d0049 0x134e1b784710062 0x1356318862f0c59 0xb431a84470c66) (q (w 0x11c401c80310c6e 0x135e13a86090022 0x32409781710295 0x18e404881df00da) (w 0x18f431d44db880a 0x191432186410c7e 0x137e32586490c8e 0x13ce328864f0c99))))) (q (q (q (w 0x81419384f309bd 0xb1411a829509a2 0x1954329820f0c9e 0x3641ff831b0316) (w 0x5432b429586d6 0xa5227bc3a909bf 0x3740ef85b509ee 0x78432c82290122)) (q (w 0xc8432d4295877a 0x154427d829489f7 0xa560ee85c50826 0x1974169829509b5) (w 0x68c0d58319035a 0x71c18142958626 0xb1c0ce84db8a36 0x11e404880dd01ca))) (q (q (w 0x148c011452383ba 0x14a603e802500ca 0x3a4295c0850809 0x152e0ee83a90a77) (w 0x19401285518046 0x14a22b1c65f0ac3 0xa52294c2750ac6 0x55214ac0270a52)) (q (w 0x14a417945298cc2 0x160e17a801f0cc6 0x6b40d585830345 0x842c1c2db0bfa) (q (w 0x148a2c2c1ab05b6 0x161c012458780ca 0x161e2c385628b0f 0x164e01081dd09ed) (w 0x47408585930251 0x19942d485868b53 0xdbc2c385848b0f 0x161e18282748b0b))))))) (q (q (q (q (q (w 0x161e03085870ac5 0x161613a85870b09 0xa5607385850529 0x134a26bc29509ad) (w 0x134e14a827509ae 0xa3614a84d30519 0xfa146c28d01cd 0x11c40fa403f851a)) (q (w 0xa5401f4295851a 0x1cc01f8032807f 0x7d414a81b50bda 0x7c2019c275051a) (w 0x10e201fc36f0066 0x7d624081f1846e 0xa3633383ed0a59 0x15b4334828d0079))) (q (q (w 0x8dc1e5866d0cd6 0x7d2146c5fb0cde 0x9d43048271051a 0x7d401f41f58066) (w 0xfc1c8403f84ea 0xcc13a81f506de 0x182401983868067 0xebc2ed403f8b5e)) (q (w 0x92c0dc80c10ba6 0x6d42df801f01a6 0x3420dcc4710ba2 0x24406e81f5837e) (q (w 0x19c2146c3a90b32 0x19dc18f86750ce6 0xd3c07f834300e6 0x5c77d8359041a) (w 0x5ac1ae81bf0202 0xa5418a42958752 0xa540d342958cf2 0x1fc14a828c852b))))) (q (q (q (w 0xdbc1a1c0e7051b 0xfbc33e4345868a 0xe461c38346870f 0x5ac05e8391037d) (w 0x19ea0dfc2ed03b6 0x6ac093812b037e 0xebe047807e8723 0x24401180e91e2a)) (q (w 0xe42269c3a90b32 0xdbc14a83a909a6 0x1a021c8c0e704ea 0x135e34284c50d06) (w 0x19fa26bc4d709dd 0x17bc343815509ae 0x840b18eff0496 0xac01644d781d2))) (q (q (w 0xc42b684d68adb 0x1a2411a458589ce 0x540b182f1063e 0x1a2c0608efb03fa) (w 0xbc634686390cc2 0x8417985290221 0xbc629482f08a53 0x161e00f82f505e5)) (q (w 0x16fc2e985870ba1 0xbc62d782f08b5f 0x1a2a2d7c01f02a1 0x171c17945c782a6) (q (w 0xbd42e385ae8b8f 0x171e074801f0042 0x7c17a85c705e1 0x16fc07485d10042) (w 0xbc42c242f18ba6 0xbc62f685d10b7e 0x3bfa2c2c02b0d1d 0xb6c01085830b0a)))))) (q (q (q (q (w 0x35a2c1c1a30356 0x171e047858581d2 0xbdc08585c70b49 0x177e01080148b8f) (w 0x17842e345e18752 0x166404881e101ba 0x171c01245c78752 0xea42f185828bc7)) (q (w 0x160e1eb82750066 0x9d4264858305e1 0xbc41c842f187ae 0x9403084d285e3) (w 0x1a4c348439181ce 0xecc01e85a70b62 0x954303824f005e 0xb0402f82530d2a))) (q (q (w 0xd0421d869689a7 0xd0421d83308b07 0x178c2c145e384ea 0x160c269458384ea) (w 0x134c1c844d384ea 0xbc21c8c3d70066 0xd12178c0330722 0x9d41eb839105e2)) (q (w 0xbc40dc42f18066 0x6e401f41b984ea 0xfe1d4827505e2 0x1824019803f03ad) (q (w 0x39c13a82f10372 0xbc401f8370807f 0xaf2019c0e70066 0xce13a82f10066) (w 0x1a6201fc0330541 0x6e40a141b98c7e 0xbd400f80e905e6 0x1a7434d808f0042))))) (q (q (q (w 0x6a434f85cd0b9e 0x8c0ec80648373 0x6e20ebc0730026 0xdbc02941b983ae) (w 0x7640f441d984ea 0x11c35041d986de 0x17c0258255008a 0x2ac25341e98582)) (q (w 0xa8615080c68543 0x1cc12f825b0202 0x204011806301a2 0x7a215ec06100ca) (q (w 0x140c00541e9857a 0x1a8c178807685e3 0x7a2178c6a50022 0xbfc25a41e985e2) (w 0x1304160804b0616 0x9d403e86090092 0x1b416e42c1809e 0x832178c06f0afe)))) (q (q (w 0x2ac26c42ff85a6 0x48418582fe8617 0xd162fc86a70a22 0xbc6203834505e1) (w 0x8a134c50904d1 0x18c035825b04d2 0xdc4178437180ca 0x204011802505a2)) (q (w 0x5ea178c27f0b72 0x62c1b8c34d0412 0xa5c1064391865a 0x86c25a8390896b) (q (w 0x544354801c8437 0xe4410d439185c2 0x1b40548f15002a 0x1ba10dc0e901ba) (w 0x1ac20383210436 0x8c01280d105a2 0x437 0x0))))))))))
private def deltaC0 : List (Nat × Nat) := [(2,0x7d03c81840b6038),(25,0x7e03a41b60ba),(31,0xff074836c1740b7),(41,0xf906d835c1900b6),(65,0xfe07002d015003b),(66,0x5f40a4032),(74,0xfa05c02900ec06a032),(75,0xfe07002e81680a8),(76,0x3f81f20e8070035c174099),(84,0x34a167),(85,0x2fe167),(91,0x3c8148070032),(99,0x5980fe026),(105,0x5980fe046),(106,0x6841b00d501c00d4064029),(107,0x6740a4032),(109,0x5fc2000fd01d80e006a024),(123,0x5f80fe05e),(139,0x2e6167),(143,0x9c04201b809c03c012),(153,0xb201b005a029),(161,0x6b00a4032),(163,0xae04e02100dc04e017),(172,0x5f80fe03e),(174,0x6c00a4032),(175,0x9b015c09c04201f00e006e032),(177,0xb301b80ae049),(182,0x5e02b814808c032),(183,0x37014808c032),(200,0xd283580b6032),(201,0xbf01fc0c205b),(202,0xb301ac0ae049),(203,0xd0816c0ae032),(210,0xb303a81ac0c8),(217,0xbf01fc0c2057),(220,0x3f81c00d606a03201740b4),(223,0xfa06c01d80dc06a029),(230,0x352167),(231,0x7f03e41d40e8070035816e099),(232,0x3f81f20ea07403801ac0d405d02d816a099),(233,0xb301b806e029),(234,0x2cc0d605b02a00dc056),(235,0x70035819007f),(236,0x1fc0f907483801b60d405d02d816a0a9),(244,0x3f81fa0f907503a41b60c905d02d816a0a8),(245,0xf90740324170099),(248,0xec074836c1b00d5),(250,0xb202a00d8035),(251,0x3e41d40db06b835016a098),(254,0xb20154092024),(255,0x3e41d40db06a02dc16a098),(264,0xea07003581a80ba05b02600fe03a),(267,0x6a40d802f),(268,0x3f81d40d606a02d813003b),(269,0x7503801ac0d405402600fe03b),(270,0x1fa0f9074836c1aa0ba),(275,0x6940d8044),(283,0x7603a41b60c5),(286,0xf804401d00dc06a029),(289,0x2cc12801c00bc052024),(290,0xdb06602ec15809b),(291,0x6d83141760ac),(300,0x10007f83f41f20db05f82e816c0ae),(307,0x7783a819c0bf),(308,0x6b832416e099),(311,0xb203601aa06c),(313,0x7f03bc19c09f),(314,0x7c03a41b60ba),(315,0x6a40d8044),(316,0x17c03e81b0076035),(317,0xff07e03e01c00be),(323,0x7d0360110076035),(324,0x5e40d8044),(325,0x3c81b0088038),(326,0xba05b02d015007d),(327,0xfe07d),(330,0x1740b605a02a00fa03a),(333,0x7f03e01d20db),(336,0x7f037017807c026),(338,0xb501b80d604a),(339,0x3a81b6079),(344,0xb381b80d8050),(348,0xd5064831016809b),(349,0x7902b8154070032),(350,0x1fc0e006b02e816c0a8),(352,0x74836c1ae0d405d02dc16a0a8),(353,0x5e02e016a0a3),(355,0x5900fa024),(356,0xff075033817c0ae),(364,0xd0815c0aa032),(376,0x1fc0f907503801ac0d406482dc16a099),(383,0x5980d6026),(386,0xf907582dc16a0a8),(389,0xb381fc0d603e),(391,0xb501b00d604a),(392,0x7f83b813e09b),(402,0x10007f83bc1d40db),(408,0x8003fc1d40db),(410,0xbc836c0dc06b),(413,0x7f03ac1d20db06b82e816a0a8),(416,0x6d83601ae0c8),(417,0xfc05d02d81680a8),(418,0x1f20b705a82580fe06b),(421,0xaa04501a8094038012),(426,0xfe06e02f0148076035),(429,0x5500f205502200f006a019),(433,0xb201b00aa04d),(437,0xb201ac0aa04d),(440,0x9c042014809c03c012),(447,0x6840d8044),(451,0x2ca135),(456,0x1660ab015c0a404f),(457,0x1700360184092030),(458,0x59818e06e),(464,0x17003e81ac0c2049),(465,0x5901da044),(471,0x2d0076033),(472,0x7e03580fe056),(475,0x3200ae047),(478,0x16a03e81b80d604a),(479,0x1a106d81f40dc06b),(483,0x1e40d8024),(484,0x2940f206c),(488,0x1f807f),(491,0x1fc0fc),(492,0x3f81f80ea070035819007c),(520,0xbc83801ac07f),(527,0x3f81d406f),(528,0xb301fc0d6046),(536,0x59014a06c),(538,0x1fc0ea070035819006a),(568,0x1fc07d),(569,0x3a81c6093),(570,0x76832c15609c),(571,0xf906d835c1aa0c8),(580,0xc205a82a414a092),(581,0xb201f40d6044),(582,0xd606401f40dc055),(591,0x3701b00a0044),(593,0x1da0cc05c02d41640a4),(596,0x6e03601840aa049),(597,0x7e03a81c00d406401fc0f806c),(598,0xb301b806e023),(600,0x5f82a014e0a2),(602,0xb301fc0d6026),(603,0x1700b705902a0144096),(606,0x3501700b705a82a0148098),(609,0x362137),(618,0x10007483841920a0),(619,0x1f00dc06002d015c0aa049),(621,0xb805b82d404a015),(623,0x3e81b00b8044),(633,0x12a01d00c4056022),(635,0x1f40b8044),(637,0xb501b80d602a),(657,0x2e016e0b503e81840ae055),(660,0xb80550290140092046),(661,0x7d03601700a4032),(669,0xfa06c02e015c0aa032),(677,0x7d030815c0aa032),(680,0xd603e81840aa032),(688,0xe006b03500fa032),(689,0x1c00d606a02d80fa03b),(694,0x4001fe06f),(706,0xce815c0aa032),(707,0x148030815c092044),(713,0x3e81840aa049),(724,0x1c00d606a03200fa056),(727,0x15602f015c0a4049),(739,0x3581a80c805a01f40aa03b),(751,0xb201b00aa049),(752,0xb201f40aa049),(1914,0x100070836019e0c9),(1915,0x4001fe0e106c032417e0bb),(1916,0x4001fe0f9070832417e0bb),(1917,0x33a167),(1918,0x3701b008c044),(1919,0x6e036015c092044),(1920,0x6e036015c0aa049),(1921,0x3fc1f20e106d83501900bb),(1922,0x7f83e41c20d7),(1923,0xd7063030816e0a2),(1924,0x7c83ac1d00e006d835c1a80b5),(1925,0x67032c1900c7),(1926,0x32c1900c7),(1928,0x3801ac0d405d02d813007f),(1929,0x7e83e41d60db06a02dc16a098),(1930,0x6940a4032),(1931,0xd2816c0aa032),(1934,0xb204d00aa05301c00d4064024),(1939,0x5540a4032),(1940,0x26c03e01c00dc064029),(1942,0x6840a4032),(1943,0xd08148076035)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem readyC0 : fits4 (runProg 6 (evenMask 217) (sCollective,get4 sCollective 0) progC0).1 deltaC0 = true := by rfl
private def bankC0 : Store4 := carry4 6 sCollective deltaC0
set_option maxRecDepth 65536 in
private def progC1 : Prog := (q (q (q (q (q (q (q (q (w 0x86e03080810435 0x86e304821b05e1 0x18da10dc21b0581 0x86a160c6a50022) (w 0x9d401986090582 0x1a9418282bc8437 0x9d4019833b0a72 0x86e15e821a857b)) (q (w 0x182415e821b03d1 0x7620f4c2750066 0x12a434d41d983d2 0xc840eb85cf0d3a) (w 0x1aaa10dc41f086a 0x1ab403b421b8436 0x146c35781fc857b 0x8403a852f038e))) (q (q (w 0x1a7417882bc85e3 0xaf602785cf0d62 0xcee29c86a503ad 0x19941b7833b0579) (w 0x10f215ec03304ea 0xcc19dc3410876 0xaf2203c27506de 0x86a15ec1e9080e)) (q (w 0xdbc0198407057a 0x7620f4c27503d2 0xcc13a86b303d2 0xdbc0ec81b883b3) (w 0x135435a83c283d3 0x182404b86a50d46 0x7660ec82750066 0xcec13a81d903d1)))) (q (q (q (w 0x9d40ec836f0066 0x76613a80330d56 0x96201fc1d9007d 0xf140d8844b007e) (w 0xcc13a81d90886 0xcc01f821c807f 0xcc197403384ea 0x4a0ecc037007f)) (q (w 0x17c02a41e98b26 0x1adc10d81e88437 0x158c030421d875a 0xcc12c821c84b3) (w 0x87603e802500b6 0xb8a12cc1dd0a75 0x9d412c427585da 0x9d601084de84b3))) (q (q (w 0xaf412c42bd83ba 0x9661d482db0a46 0xaf617a801f0a51 0x16a407482bd04b1) (w 0x1ae4084802503ba 0xcee02f805c84b3 0x1aea203c33b03d1 0x1af221ac56108da)) (q (w 0x3cc05083a9021e 0x13da079c1ad0d7e 0xea478a86c10162 0x160436180930122) (q (w 0x24e03f81dd00c2 0x2c608185bb0d89 0x17c02a80b10125 0x3ca049c10503d2) (w 0x24e01281050126 0x3ce08185810aa1 0x1ac361808f0d8d 0x414030807f0046)))))) (q (q (q (q (w 0x130407944c183ba 0x24a079c065004a 0xb34146409381e6 0x1940f4428d8c2e) (w 0xcc19d80250983 0xb1c364811289a7 0x69e27883af034e 0x3c5426ac0e90045)) (q (w 0x137e0ee86cb0122 0x39406e84df034d 0x940ee86cb0122 0x69c26941a780ca) (w 0xa360d3828c834f 0xeb435b828d0125 0x24e0d3803301e6 0x101a079c0930869))) (q (q (w 0x3ce012803301e6 0xcc02e80f304b1 0x872079c0650126 0x39c032809301e6) (w 0x3ce04981d88127 0x171c0d18f0105b5 0x69e01580250752 0x17b42e884d70b7d)) (q (w 0xac0ec81a683b3 0x13240d3802c834f 0xcc366809309ce 0xc423841a788e2) (q (w 0x69e0ec81a683b3 0x834047842f0261 0x3740548f15058e 0xea42cc86cf0122) (w 0xac01180e90d86 0x1b4406c421d805a 0xf4a12cc0910116 0x76c05e83a904b2))))) (q (q (q (w 0xa3636a808684b3 0xaa436b83ad87de 0x1b64047822d045e 0x67c11d82570042) (w 0x3c52117c06f036e 0x8ba203c0e9011e 0x5a408780e9080e 0x1ac01280230026)) (q (w 0x1b7436d80370022 0x5a406d86e0845f 0x1b7a06dc0bd0d4a 0x1a940de80bd01b6) (w 0x39c06d822e81b7 0x161401240db8106 0x6f437480090dce 0x8bc372422f811e))) (q (q (w 0x924009806b055a 0x1bbc16c422f8dd6 0x79c0f186f30de2 0xb6637486f5011e) (w 0x6f437482d90dd9 0x1ac04780c309ce 0x101e12f806b0dee 0x32c1168407045d)) (q (w 0x33c0aa80c306b2 0x23c27380070006 0x3da116c6f90396 0x1c117c0cf0196) (q (w 0x10d60f981cb080f 0x1bec0f984350459 0x10d603986fc845b 0x6f437482d90e01) (w 0xc061808f09ce 0xb6437f42d9800e 0x72c03580b90af2 0x2e421a40b984be))))))) (q (q (q (q (q (w 0x2f434380d88173 0x97c11a425f8e06 0x92415687070e0a 0x30406180cb0dd6) (w 0x97e3848003019e 0x95216cc25101a5 0x1c2c011853d05b2 0x30c11481cd0566)) (q (w 0x1c001828502aa 0x97a159c1690396 0x2e20b4c1690566 0x2e637d81f302d2) (w 0x2e20b4c0f70e19 0x8b205cc08302d2 0x1b8a05cc0830172 0x2e406840b98172))) (q (q (w 0x36e05c80da8173 0x2e404180db0da5 0x2e605c80d08173 0x1c3c05cc0b904b1) (w 0x36c1af40db85f6 0x20414785fd056e 0xb2c06d821c81b7 0x36e36e8711059a)) (q (w 0x5a6016802b0919 0xbb40a187150e25 0x173438c8717003e 0x5a210ec6b10b9e) (q (w 0x36a0b4c28f043a 0x94049803302d2 0x4401f81d881b7 0x5a406d41698126) (w 0x69a06dc09303b2 0x1840b4809301b6 0x76406d80f281b7 0x24c07340938126))))) (q (q (q (w 0x86206dc71b0127 0x3cc10840f381b6 0x3ce35280db0102 0x3ca0b4c43d0125) (w 0x7fa079c09302d2 0x17c78540f381e6 0x119c01a84630bca 0x69e390871f0e3a)) (q (w 0x76623584730091 0x14402581d9034d 0xffc2078722834f 0x3cbc06b840b01f2) (w 0x8c074808f06aa 0x94032806b00fe 0x2220ffc57b0102 0xa5c043819f0e4a))) (q (q (w 0xc64189825b0113 0x7fa0d6c1ad0346 0x1114306846d035a 0x1c8438f871d08ce) (w 0x16ec028804b03b2 0x84679681a083ff 0x864011421981d2 0x9410c80708433)) (q (w 0x866040858100c2 0x204039821903fd 0x24c0b486a5012e 0x7fc0d341ff81b6) (q (w 0x69c07941a78126 0x69c07981f681e7 0x69e28781b881e7 0x144c06e843107e1) (w 0x1c9a0dcc06f0a22 0x6e20fbc4cd052e 0x1bc0cf41b983ee 0x22e105808b03ff)))))) (q (q (q (q (w 0x22e14b808b0969 0xc8407b808b0371 0x27409484cb04b6 0x6e40d341b989aa) (w 0x1604038806f1e2a 0x1c60398097059a 0x1a94040807101e5 0x6b406d81690126)) (q (w 0x1a9406d85810102 0x742038c09302d2 0x5a435280f300e2 0x1c6019809301b6) (w 0x36c0198071039d 0x3cc04981690d4a 0x3cc038809880e3 0x24c01981690d4a))) (q (q (w 0x1c4789407181b6 0x25c78840978126 0x26606d8080812f 0xd5204bc099012d) (w 0x194011825b01d2 0x184039802500fe 0x3cc04b40f38132 0x5a616581ea812f)) (q (w 0xcc0798169012d 0x3c2204bc09903ae 0x1ca401e40f3812e 0x1cac129860c82d3) (q (w 0x5a60d38168834f 0x1cbc39641a78242 0x6e626781ad840e 0x1cc20dcc1b91e59) (w 0x4420e7c2070972 0x7f439a8733039e 0x73e01080c102aa 0x23c25c81cf0371))))) (q (q (q (w 0x3740dc81fc8373 0x17bc124806f0342 0x1fc03984a90d0e 0x1340dc81a68373) (w 0x942dd801300ca 0x14204cc0990106 0x2c439b81a7860e 0x12c02c80570436)) (q (w 0x6e602f803500ba 0x18c400883c10e71 0x11a439d832f087e 0x1a8c1e1873d0666) (w 0x6e20e7c6a50d66 0x6e404c41b9839e 0xcc0e780db012e 0x6e204cc09300e2))) (q (q (w 0xcc0e7809700a6 0x26204bc09300e2 0x3ca04bc061012e 0x1c401981cf012e) (w 0x1c478140718126 0x1c401d83d68127 0x1d041df873e8077 0x7412581ef01ce)) (q (w 0x11ea04bc02701be 0x2663a2838b0e86 0xf41c78099012d 0x1d1c23d83890056) (q (w 0x112204bc3b30e8a 0x1d2406dc5e50776 0x3ce2f2874d0e96 0xbc1e280f3012d) (w 0xd41288607049e 0x12a2017c05f04aa 0x25c00940978642 0x940dcc06505a2)))))))) (q (q (q (q (q (q (w 0x9520e8c57d039f 0x10a0ebc7510e9e 0x7ac0eb41eb8a82 0x1d540d8875307ba) (w 0x1d5c0eb81d083af 0x1c43a9836d0056 0x9c14784aa83a3 0x6d42c9869a83af)) (q (w 0x75a0dac69d0b9e 0x75e02f81b5836a 0x3040618f1d1e59 0x866105824a8417) (w 0x86210dc1010969 0xd7405e816b0436 0x34410c82d08433 0x866040806300fe))) (q (q (w 0x86e3ac81090c11 0x86a10ec2cb0eb5 0x86c10c421b843a 0x1d7210ec035034e) (w 0xd2116c1b503f2 0x10cc30f4259834e 0xeca159c38b04bf 0xe3c3af862107c2)) (q (w 0x1d8416c82b285b3 0xd943b183410c0e 0x1d9412a8541007a 0xc2c21042b386da) (q (w 0x1a7416c84ca85b3 0xc2e03981b885b3 0x172a04bc2d3012d 0x25e34d85cf012e) (w 0xb6204bc0970615 0xf43948121012e 0xdbc12a82510a82 0x1d9a16cc5bb00ba))))) (q (q (q (w 0x1da2185c55d0082 0x122189c38f0ed6 0xc4c18543138626 0xdb418582d88617) (w 0xc4e08082fe85b3 0xc66068831300c5 0xb442e280910152 0xefe0ee80e686ab)) (q (w 0x19407383bf06a9 0x1db41e286a286ab 0xd562078354881f 0x6c210c01701b1) (w 0x10c43b744318ee2 0x146c3b9854f0242 0x14bc16587748863 0x10d421844358a5a))) (q (q (w 0xfa42a684e90eee 0x1e421f44318a8a 0x1dea235c77907ce 0x10fa246c76b0ef2) (w 0x12a424644a98c4e 0x1234235448d8ef2 0x11ae2ae8041007a 0x4e411a877d0279)) (q (w 0x826104820c891b 0x832246c2090919 0x12321a6c34d055a 0x44a1a6c067069a) (q (w 0xd32246c19b099e 0x66c089434d891a 0x12ae15486890953 0x17bc25ac4a501b1) (w 0x1dfc26984aa89a7 0x1b5c255834c8957 0x39403680a909a6 0xd3616f82e101ba)))))) (q (q (q (q (w 0xb5616b82d50039 0xd3216bc1510f02 0x7fc12d80e905ae 0x1d943c1434d81a2) (w 0x144426a806289ab 0x19c063857f028e 0x7fa26bc06d0152 0x1c40e541ff89ae)) (q (w 0x2fc26b81fe89af 0x3a416b82df05c2 0x7fe040807304b6 0x5c77d83190f09) (w 0x2f419080d889bf 0x34429184de8a47 0x126c2cf878689bf 0x6143c6878b0f12))) (q (q (w 0x36c3c7812104ce 0x126e0e284430362 0x126a294c6af0029 0xd74034810f0a52) (w 0x1d6c031806b020a 0xf141b787930f22 0xb4c780801301d2 0x126c26f449b85a2)) (q (w 0x13a4012802305a2 0x135c1e283c30f2a 0xd2c00a449b817e 0x39424684df81b2) (q (w 0xea43cb809101ba 0x3a4032856109ea 0x14a60738023004a 0x126a294c52900fd) (w 0x7fa24dc07f0a52 0x8c01280650936 0x96c0ff834c83ff 0x8c040806500e6))))) (q (q (q (w 0x7fe03f80250936 0xd3605f84d70f32 0x135c0ff834d08d5 0x11ac218446b817e) (w 0x2fc26b876d00ca 0x6cc040443183fe 0x77420281e10196 0xa3c2f6449b81ce)) (q (w 0x14a6294869c8a53 0x1a6a24dc5290935 0x126a29dc5d3051e 0x153224dc0270a76) (w 0xe0c21a879b0cd2 0xf9c1f484348aa3 0x1dec3cf871f0f3a 0x1dec3d187a0886b))) (q (q (w 0x10d22b0c3e90f4a 0x154221ac3e90ac2 0x15c43d34435886a 0x158e332852e8aa3) (w 0x1db41f485630aa1 0xbf405f84d703fe 0x10d22a8c46b069a 0x1db41a684730aa2)) (q (w 0x2fc26b81ff07d2 0xd3424d434d88d6 0xd34218434d88d6 0xd36235849b0102) (q (w 0x135c0ff834d06a9 0x1ca21aac46b017e 0x4f42cd44318eaa 0x62c21a84f2886b) (w 0x10d636787ab0f52 0x196a24dc1e10f59 0x126e2e185b50936 0x14ac27b849b0869))))))) (q (q (q (q (q (w 0x10d62eb80a50ba6 0x10d224dc2d30bad 0xb4c16844358936 0x144428987ae8aa3) (w 0x160c18d45838a36 0x2a411482c7041a 0x1d04048841301ba 0x160c2a8458381ce)) (q (w 0xac40ca458386de 0x1752158c2d305ea 0x9d22c2c5d10562 0x9d416842758b6a) (w 0x9d42c242758026 0x199413a858284eb 0xefe03283be84eb 0x9c06f83bf04e9))) (q (q (w 0x7fc235834d081e 0x10d213ac0bf09ae 0x6f406f83bf04ea 0x7fc1a6840f004e) (w 0x3a423580bf09ae 0xefe13a843084eb 0x199421ac3010a5d 0x160c1df45838b1a)) (q (w 0x17440ca85be877f 0x3bec1f782c70baa 0x161608980f90f62 0xbc617885d10f65) (q (w 0x1d40e382f10b09 0x143c08487b485e3 0x16141784585859a 0xf843dc807b0f6e) (w 0x1582178c5610a66 0x15861f383810706 0x146c2b8856105e1 0x9d613a856300ea))))) (q (q (q (w 0x14b429787bb0ee9 0x1c7c3df87bd0ef2 0x1f0a178c7a10f82 0x1f243e385170f8a) (w 0x145c1d945178f96 0x1d7c3e781d90f9a 0x135c3aa86a707d2 0x145c1784517817e)) (q (w 0x135c1f487550fa2 0xbc413a42f1817e 0x135c1a6840f07d2 0x7fc332846b017e) (w 0x9d41df427581d2 0x2fc26b8665004a 0xd5213ac34d03fe 0x1f4c3a942f184ea))) (q (q (w 0x1f43a882750c1e 0x7fc05f84d7069a 0xd561b2804884eb 0x1f43a8835504e9) (w 0x135c0ff834d07d2 0x2fc17840bf817e 0x2fc01140bf804a 0x7fe05f82d8817f)) (q (w 0x7fe05f81ff0565 0x9d63eb83750fa9 0x7fe185827503fd 0xb0a0ffc1ff04b1) (q (w 0x862159c2190eda 0x86415942198596 0x25c12a824f007a 0xdbc04b42198c2e) (w 0xc2c05f82cd059e 0x2fc04b8218812f 0x7fa04bc0250616 0x73a04bc0bf012e)))))) (q (q (q (q (w 0x7fe02f808100e6 0x1f6204bc1ff012d 0x7fc04b41ff88e6 0x8b204bc30b017e) (w 0x87210cc30b012e 0x188210cc5290432 0x1f743ed838b04be 0x181c34a87610766)) (q (w 0x94c127803c843b 0xd41168254845b 0x8b410e422d80be 0x8763b28255006a) (w 0x16ec1b7805f0e21 0x6d412f821c84bf 0x25c0fc8275017e 0x6d410c41b58616))) (q (q (w 0x25c0fc830b017e 0x25c0da81d6836b 0x25e03880bf0616 0x6d605f809703a1) (w 0x14e05f81b500a5 0x25c0388053005d 0xbc01d402f817e 0xbc01d80928077)) (q (w 0xc40298ef880a7 0xec01780710072 0x14e3ef82be8077 0xe5a038c5130425) (q (w 0x1c2049c3f50ad6 0x1c601584410126 0x1c2049c3a30acd 0xa1406082290126) (w 0x1ed400387e10006 0x1f9c3f284590fc6 0x1c60258079009a 0x25e1c0858b00a1))))) (q (q (q (w 0x2fc02540bf80f2 0x119405f8070817f 0x1fa414382b480e3 0x2fe15a83a902b6) (w 0x1f22038c0bf00e1 0x1faa0dac04f00fa 0xf7423d41d1836a 0x75e34a83b30b62)) (q (w 0x7463f681d703a1 0x7420ebc7f10fdd 0x1fd43f941d183ae 0x1fea10cc7f90fee) (w 0x87410c421d8ffa 0x39a12fc57d0433 0xa40074275878a 0x1d241d94287805a))) (q (q (w 0xb3e014847a8567 0xace3a382cf0565 0xfa167c2b3050d 0xdcc2de403f84e2) (w 0x6c416c803e85b3 0xcc401f82ce807f 0x9d601f8274807f 0x13c40087ff0079)) (q (w 0x1e41cd8438859f 0xb6402542d98ab6 0xb3a16cc4ff04da 0xb3e1b987e505b2) (q (w 0x200a16cc5ff0095 0xb62178c5330f3e 0x1f741c7838b05e2 0xb661d9803d0e8a) (w 0x1dac403856f1009 0xc2c16c430b8ef2 0x9640eb824f1012 0x16ac126872c85b3))))))))) (q (q (q (q (q (q (q (w 0xf4406880b05be 0xcc61d680148617 0x13dc77e83310615 0xcc61ea85c28617) (w 0xc2a198c3310915 0x10e40e2866d0662 0x4d609a84b48617 0xc2a198c135101d)) (q (w 0xc2e03f835d0662 0x92a198c0c104dd 0x9c440883190662 0xcc418543318752) (w 0x9c416881ff05a6 0x8c40983a900c6 0x157440a41ff80ca 0x205c1f2430b887e))) (q (q (w 0xcc418543318782 0xacc40c800f0782 0xac4009430b9036 0x1941a68022869b) (w 0xe6e16885b5069b 0xfc018839b0615 0xf1440483428617 0x9b402e82cd007e)) (q (w 0x69c40e43438066 0xe8e0e28014834f 0xefe06e81c70386 0x207a1dfc3bf0121) (q (w 0xea403f8599077e 0x20821dfc81100c2 0x1fe402a821d1046 0xfc01886c50d6e) (w 0xefa10ec2710066 0x9c402e8105043a 0x904412807e843b 0xefe1df8090877f))))) (q (q (q (w 0xcc33283b5104d 0x4841e083be8783 0xf061108828877f 0xf5641686431055) (w 0xf0641783d50781 0xcf423d83c1077d 0x18e4346802b063e 0x6c00c801c877f)) (q (w 0xffc1ea842887ab 0xefa207c01f05ea 0x20b441843bf881e 0xbd411c88351066) (w 0x7bc41b882f0853 0xc7c33b817700da 0x11ce034883888d7 0x7c207847308d5))) (q (q (w 0xefe20783be881f 0xd3a207c10106a1 0x11ac30d446b8986 0x1a4235840e88d7) (w 0x103e00f81011076 0x4c068840f00c5 0xefa207c06b0046 0x1ac41e83a9081e)) (q (w 0xbb4011803100ca 0xfc009806100c6 0xcc1df821c877f 0x87601f83c501ce) (q (w 0xd0a0d3c21d034d 0x69c18541a7834e 0xc410e81fe843b 0x11dc0ffc1a7007e) (w 0x87610e82d8843b 0xecc2ae80290661 0x1d1c16cc81b0ece 0x3cc185821c8617)))))) (q (q (q (q (w 0xf140ff81c90bb2 0xf1407381a7007e 0x3cc16740f3807e 0xfc018839a834f) (w 0x69e0ff81a683ff 0x19bc0d3c1a704e9 0x2c40ff825e83ff 0x164402540b18b4e)) (q (w 0x8dc01e883f043b 0x9c402e84390cda 0x210c3af425f8fca 0xbf43b183650f8e) (w 0x9d63aa836d0eca 0x7fc33682751081 0x7c402e41ff8206 0xf1424081a704e2))) (q (q (w 0x7c40ff41f1807e 0x7c607981a704e2 0x3cc0d381f104bd 0x7c40ff80b083ff) (w 0xfc01881a704e2 0x2c623b803f81e6 0x72440e80b103a1 0xfe079803f0c2e)) (q (w 0x2114286803f00e1 0x11fc0288849108e 0x2c60b181a280e3 0x2c642580b105b5) (q (w 0x3ce2df81630ba1 0x11ec01580f30161 0xc0f7884d088a 0x213c0ab8285039a) (w 0x12c42988508163 0x2c607980b081e7 0x55c14281cd0349 0xfc07981ca81e7))))) (q (q (q (w 0x74642a8254834f 0x12c78681d1034d 0x74601f81ca834f 0x113c3a9885310ad) (w 0x216423283b3060e 0x28a0f8c34108c6 0x2174077885b0562 0x3ca0ffc85b0642)) (q (w 0x7c20ffc03f03fe 0x12c786805103fe 0x217c224802c83e3 0x216407941ff879e) (w 0xf2079c54f10c2 0xe243ee88630f4e 0x1d1412f80f284bf 0x10e442b84370fbe))) (q (q (w 0xdf41dd805108b6 0x7fa079c3750096 0x3ce1ba803f01e6 0x742079c0f303e1) (w 0x3cc0d340f381e6 0x69e432881301e7 0x15f402881a70161 0x162401e40b181e6)) (q (w 0x1340f8805083e3 0x17ec0f8886483e3 0x1d2c16c41ff81e6 0x219c1f1824484eb) (q (w 0x91413a42458716 0xf943de879f07d2 0xeec432424581e6 0x91213ac0f30e8e) (w 0x184425424584ea 0x1f8c434807e84eb 0x214c02487e508da 0xccc02083ab01be))))))) (q (q (q (q (q (w 0x12c432858b03e2 0xb3e07380f300a2 0xeaa16cc02910d5 0xf3a16dc55706f2) (w 0xb6a183c02d007e 0xc2e07983e5060e 0xb66079830b05b1 0x9d2167c2d9059d)) (q (w 0x55c00181ef059e 0x9d4122427585b2 0x9d412281fe848b 0x17ec0ff80b083ff) (w 0x1440d38589007a 0xfc0e580f3009a 0x213405880708163 0x8dc43640718afa))) (q (q (w 0x120c05840f386fa 0x7fe1d48014834f 0x1752122c3210029 0x9d40ff4275848a) (w 0x9d400142758182 0xb3e0e2827582ae 0xb661e582cf10dd 0xb3a185c0b110e1)) (q (w 0x76423342cf8616 0xdf439085e50e3e 0x21ca0ecc0510096 0xcc4025433190ea) (q (w 0x2c41e5866d007e 0xe6e43b828a8687 0x1d542a7887b10f1 0x11d41d543bf8ea6) (w 0xf941df43e586f6 0xefe02580510706 0x13a433483bf0735 0xfa42a6887d048e))))) (q (q (q (w 0x91e1e583e7038a 0xe2a198c87f0661 0xcc212fc25f0e8a 0xcc63cf87bd04be) (w 0x15541ce83cf1101 0x144025845b007e 0xf841cd83308737 0xcc61f4804b00a2)) (q (w 0x221406e83a31105 0xe2422b8383077a 0xad4169804b00a2 0xd6416f815e8737) (w 0x5416980171dfa 0x11720afc12106ba 0xe740af439d85f2 0x1d4c1c580ef110e))) (q (q (w 0xf20afc88903ae 0xe8c0af43a3871e 0xdf443d83e50a0a 0x57e1c181c50cda) (w 0xdf629983cb1105 0x12c1c4837d02bd 0xc8405880510572 0x57e01f815b10b6)) (q (w 0x216c190815f0735 0x1c274828882bf 0xdf428287e30756 0x220c43d8753038a) (q (w 0x2c41c480510706 0x220c0e282750096 0x1441c183890162 0xfc13a815e84eb) (w 0x57c198415f8162 0x19344454275807e 0xba444682d3042e 0x223c1e3824d05ce)))))) (q (q (q (q (w 0xbec22a887f05a2 0x224400182850e8a 0x115c00388930716 0x13a444a85490cd2) (w 0xefc02583e1112e 0x6f4028876d0a9a 0x2c444c83e905f2 0x9d215cc03f02be)) (q (w 0x9d412342758572 0xd0a0afc15f0162 0x57e0e8827502be 0x766185815f03b1) (w 0xfc0e581d9059d 0x57c0ec82d883b3 0x91e06d831083b3 0x57c028824710ad))) (q (q (w 0x2c40af81d882bf 0x57c0d3415f83a2 0x12040d380f2834f 0x11fc028884f0096) (w 0x1c2079c0b102be 0x226a038c84f01e6 0x154c44f415f913a 0x22840d38332834f)) (q (w 0x74613582be834f 0x7640d341d9900e 0xfb4058846f00ee 0x21ca0d3c54503e2) (q (w 0xae601f82758c6a 0x69e07982b9034d 0xae6014889d0765 0x8f633c823d0629) (w 0xc06188a301c1 0x38411e40e182ae 0x229c45242cf80fe 0xb3a16cc8ab1152))))) (q (q (q (w 0xddc45642cf85b2 0x37c17482ce85d3 0x55a167c4e90756 0xa2416742898512) (w 0x22bc0e581fb0fc6 0xafc31a88b31162 0x76424287df1136 0xfc02881f10712)) (q (w 0xc2a0ecc1c501e6 0x7c6079804d0bba 0x151405881f103b1 0xb3e00388b483b3) (w 0xc2e00e8efb019d 0x22a2188c30b059d 0xc4218ac3f5115e 0x22e401588b7062a))) (q (q (w 0x954439804904a2 0x22cc15f43118fe2 0x1a342394315862a 0xd3a198c33d05c2) (w 0xcc21a1c1850846 0xcc603488bb0686 0x6221bec3310781 0x22f408080ed06fa)) (q (w 0x4040524295852a 0xdf61be80f486fb 0xcaa14ac37d0529 0x6221bec179117e) (q (w 0xdf21cdc8bb1182 0xdf414a437d8736 0xa5418a42958b02 0xa8c1408220852b) (w 0xd7c1b08331044a 0x174c2fe85bf1186 0xa0414a42818b02 0x24c015820d0a22)))))))) (q (q (q (q (q (q (w 0x8a40e6835902a6 0x33c06081ef0186 0x7140ab8003050a 0x25c4498033118a) (w 0xa0418842818796 0x71c0e8428190c2 0xc4605e835e852b 0x231c0ed8311056d)) (q (w 0x232a15bc0af1192 0xada098c13103a6 0x30445a85810262 0xb3c14281cd0006) (w 0xac09882948263 0xb3c00180c10126 0x4c61d481be8127 0x1fa4443813102b5))) (q (q (w 0x24a098c2b502c2 0x8641c0850f0262 0x58646681d08127 0x71413581610125) (w 0xd2049c0330796 0x6fc04941bf919e 0x24e426803f04d6 0x1fc11e81cb01c1)) (q (w 0x6fe46881ca81c3 0x22bc3d781bf01c1 0x71c1ce88d281c3 0x86643e807e837f) (q (w 0x6fe0e88219037d 0x12445b81bf01c1 0x160406f843306ee 0xccc02087e50756) (w 0x162c01e80330702 0x209407740e187c2 0xc0ab888711aa 0x11ea0dfc37f022a))))) (q (q (q (w 0x7440df41d18242 0x1fc446b828902b6 0x1fac1d584e90882 0x119a0adc16108d2) (w 0x56a0b0c38105b6 0x714079803f02c2 0x7c405883cb0cda 0x3820adc04b00a2)) (q (w 0x3cc0fd805102b6 0x7c41e5866d038a 0x24a070c03f0162 0x24e01e87e501c2) (w 0xfc07982750765 0x56c049415b81c2 0x3cc05881f10cda 0x2fc04982808127))) (q (q (w 0x1043f280970e3e 0x56c426803d0066 0x19b40e280f301c2 0xfc05881f10796) (w 0x762049c0f30afa 0x25c18340978126 0x24c05f82b8817f 0x9d4079409381e6)) (q (w 0x24a04bc03f012e 0x19b446c8093812e 0x25e07980b103e2 0xf2c0498097034d) (q (w 0x57a049c0b103e2 0x24e07980970126 0x211446d809300e1 0x7141d9803d1092) (w 0xea43f188dc80e3 0x183a04bc0e70262 0x2fc46f40bf8d26 0x2fc04b40bf8c1a)))))) (q (q (q (q (w 0x1fec3fb850f11c2 0x25e28680330056 0x25a05fc8550069 0x1194422847b017e) (w 0xecc42688e3088a 0xfc23f81c308b2 0x25e47283b2807f 0x25e020809707bd)) (q (w 0x19ac2ad80970079 0x104299871f11ce 0x1d1c23340bf807a 0x38405f40e18776) (w 0xfa05fc3bb0c6a 0x213c2be804d017e 0x3cc04980510162 0x11fc01f8070807f))) (q (q (w 0x213c2be804d017e 0x3cc04980510162 0xfe079804d11b2 0x14423f803f00a5) (w 0xea01fc0930162 0x23ac4744053807e 0x3cb4176806080e3 0x3a4049c1570006)) (q (w 0x2c6011802500c6 0x3c32038c0b100e1 0xd4231843f0a7a 0x217c1d98597088a) (q (w 0x15f415340bf8362 0x3ce232805081c3 0xc2c0ab413188c6 0x11ec015825102b7) (w 0xecc0af813082bf 0x23b423788ae8263 0xd20afc50911de 0x6142bf846302be))))) (q (q (q (w 0x57e068846f0fc6 0x3fc0b0c0cf06b1 0x3fe4608101000e 0x18c17680ff02bd) (w 0xcc0ab80cf06b2 0x69e2b7846282bf 0x7ac1a081a711e1 0x69c0af41a7807e)) (q (w 0x104479407980f2 0x23d20afc8f711ea 0x69c0af41a78aca 0x6fc03c41bf8896) (w 0x154c0284079843a 0x1e8c0df88f8837f 0x1e20dfc63508f6 0x168a03cc769037e))) (q (q (w 0x12ec21688fb058a 0x3fc00a84d309be 0x23f4031807f030a 0xd6414282290182) (w 0x1f8c0038003019e 0x1242fd846d00ca 0x25c47c84e909d6 0x22c41dd83750082)) (q (w 0x18d423d87a30242 0x1e60df8078837f 0x1e20dfc03f0049 0x48430888ff037e) (q (w 0x143c413407988f6 0x4140e8889683a3 0x1a3448041d1830a 0x241448141d982a2) (w 0x7c40ec41f18c7e 0x47a0ecc18b0e2a 0x241c0c0835103b2 0x7420ecc63901d2))))))) (q (q (q (q (q (w 0x18e420d890903b2 0x76618f820c83a3 0x7c62f7890b078d 0x86616f82e102f5) (w 0x8320f8c21903e1 0x87a10ec31f121a 0xaa41108235043a 0x60411e81f0847b)) (q (w 0x7620f8c2df0306 0x554074877f03e2 0x55c14281cd0006 0xb8416f8183023e) (w 0x243c0a581490302 0x54c064819d05ba 0xc06780cd02aa 0xb7208fc4cf02ae))) (q (q (w 0xa140e6839103e2 0x33c0a9890f01d2 0x60408f418182ae 0x34408f81d0823f) (w 0x4c23d812101fe 0x47e3bf82ed0722 0x47a0c0c01f1221 0x18403280630302)) (q (w 0x47e48986351162 0xb9a0c1c9171229 0x10b448d89190306 0xc6c2178577123a) (q (w 0x60e190836b05de 0x60a0e8c321078d 0xc0aa80c103a2 0xbfc0ab82850452) (w 0x60c032418385a6 0x55c14281cd11fa 0x766168803f09ae 0xeec26481d9023d))))) (q (q (q (w 0xa0c066803311fa 0x5541ac8285039a 0x55c06781530006 0x7340c1411f89ae) (w 0xb440c1c157050a 0x248448f841883b3 0x248c0f8840c83e3 0xa941b5864a83e3)) (q (w 0xe4413a81f084eb 0x9140c5836b0936 0x8412241f181d2 0x175c13a81f084eb) (w 0x73400184550182 0x55c0678153050a 0x72c0f881d883e3 0x6fc47e84c90e8e))) (q (q (w 0x3a40ec811e83b3 0x8a08fc03f037e 0x76403c41d9823e 0x1e615386351162) (w 0x12aa140c74504f5 0x1fa14ac0c102aa 0x12fc2db8205052a 0x249c492820d05f6)) (q (w 0xc14281cd0046 0xcd40034295800e 0xad615a85d6856b 0xf412682b50529) (q (w 0xe04494804a852b 0x41415a8294856b 0x1d7a14ac92b06f2 0xa5215ac76b0ef2) (w 0x97c3a887c7056a 0x1d9401583dd0e86 0x24b214ac5b90ea6 0xad612a84630a12)))))) (q (q (q (q (w 0x7412882b50371 0xac3a383890776 0x7340ec874508f6 0x6e63f18007050a) (w 0x7661f4876d04bd 0x6e60df81d90371 0x7640df81b90529 0x47c47e83bb06ea)) (q (w 0xa0208fc7450e8e 0x47c03c411f823e 0x47c030407986ea 0x21cc08f8078823f) (w 0x72a03cc2a70c6a 0x1e601f803b00f2 0x4a08fc0790261 0x12c02c8057125e))) (q (q (w 0x14443e389331262 0xac01f8163041a 0x1e41d9413188be 0x1fec0dc81308373) (w 0x11ea098c033009a 0x4c20dcc079126a 0xc8410b41318372 0xb440ab82850306)) (q (w 0x7c404e4183804a 0x60a0dcc03f0992 0x72c011803f0372 0x6e603c89388307) (q (w 0x6e603c81b9126d 0x4c20dcc1b90305 0x55c14281cd0372 0xd5c49d84ae8263) (w 0xaa41938647127a 0x15dc18d41d9840a 0x7620f8c5ef078e 0x51c3bf823503e2))))) (q (q (q (w 0x720a3c20d02fa 0x7640a341d985be 0x1a344874147895a 0x7c40a341f185c2) (w 0x19449f806105da 0xa140e682291282 0x55407480cf02a6 0xac03181570006)) (q (w 0x24c20a3c1b9037e 0x7c449741f18a1e 0x16402b878883e3 0x16412f81f084bf) (w 0x15c068405780ae 0x604176801301fe 0x10fc090806500c2 0x6e401980791286))) (q (q (w 0xfc0ab82850506 0x1340df87fb00c6 0x51a02bc18308f6 0x15c098405780ae) (w 0x15c03c89350306 0x15e0c1857d0046 0x47a02bc0570395 0x1e41d983b500ae)) (q (w 0x72c02b80e080af 0x2fa02bc03f0076 0x1e4038407980ae 0xa038c03f10d6) (q (w 0x1e40ab40799e5a 0x92070c0e9017f 0x47e01f80e181c2 0x87a098c32d01ad) (w 0x4fc098c2eb0262 0x7640a3811e828f 0x33c0f781cd128a 0x8fc003050a))))))))))
private def deltaC1 : List (Nat × Nat) := [(2,0x7d03c81840b6038),(23,0x7c83801b60d4),(25,0x3a41b60ba),(29,0x3e41b60d4),(31,0x3fc1b60d5),(41,0x3fc1f20db),(43,0x3fc1c00db),(56,0x2000ff075836c19c079),(60,0x5e40a4032),(65,0xfe07002d015003b),(66,0x5f40a4032),(68,0x7f03581780a4032),(69,0x3f81ac0bc026),(73,0x5d01e40a4037),(74,0xfa05c02900ec06a032),(75,0x1dc0ec075833814609e),(76,0xff05e02ec1640af),(84,0x34a167),(85,0x2fe167),(88,0xd606a02e816c079),(91,0x3c8148070032),(92,0x3f81680a803f80ec06a029),(95,0x1e40a4032),(99,0x5980fe026),(105,0x5980fe046),(106,0x6841b00d501c00d4064029),(107,0x6740a4032),(109,0x3bc1d409f),(112,0x6a01e40ae032),(121,0x36c13e097),(123,0x5f80fe05e),(127,0x7901f00dc064029),(139,0x2e6167),(143,0x17907f836c0fa079037015c0aa03b),(152,0x33a18502a8108076022),(153,0xb201b005a029),(154,0xb201ac06a02d),(161,0x6b00a4032),(172,0x5f80fe03e),(173,0x1e40dc046),(174,0x6c00a4032),(175,0x3b81d80eb06502fc1740ac),(176,0x2f2137),(177,0xb301b80ae049),(180,0x1ae0c205f02e016e0a9),(182,0x5e02b814808c032),(183,0x37014808c032),(200,0xd283580b6032),(201,0xbf01fc0c205b),(202,0xb301ac0ae049),(203,0xd0816c0ae032),(210,0xb303a81ac0c8),(211,0x1dc0ec075832815e0ad),(214,0xaa05302600b004401c),(217,0xbf01fc0c2057),(218,0xf905f02dc16a0a6),(230,0x352167),(231,0xea070035019006e),(232,0x1e40d6024),(233,0xb301b806e029),(234,0x2cc0d605b02a00dc056),(235,0x6b835419e0c9),(244,0x6401f40c2055),(245,0x7183381900c7),(250,0xb202a00d8035),(251,0x7f03601ac0bc030),(254,0xb20154092024),(255,0x5900fa044),(260,0xb301b8052023),(261,0x34205501c00d4064024),(264,0x5fc0a4032),(267,0x6a40d802f),(268,0xae047017008803c012),(269,0x10007c82d4150099),(270,0x59805e023),(275,0x6940d8044),(278,0xf906b832416e0a2),(279,0x5e40fe05e),(283,0x7603a41b60c5),(286,0xb301380980420160078038012),(289,0x2cc12801c00bc052024),(290,0x5900d6044),(291,0x7f83a813e09b),(300,0xdb06c035c16c098),(303,0x3a01c00d4065832418c088),(307,0x7783a819c0bf),(308,0x6b832416e099),(311,0xb203601aa06c),(313,0x7f03bc19c09f),(314,0xb201ac0aa049),(315,0x6a40d8044),(316,0x17c03e81b0076035),(317,0xff07e03e01c00be),(323,0x10007f83ac17e0bb),(324,0x1e40d8044),(325,0x3c81b0088038),(326,0x6a00a4032),(327,0xfe07d),(333,0x7f03e01d20db),(336,0x7f037017807c026),(338,0xb501b80d604a),(344,0x6c03581840ae049),(345,0xff075836c17c0bb),(349,0x7902b8154070032),(350,0xc205c02b81540a4049),(352,0x1fa0f9070832416e0b5),(353,0x5e02e016a0a3),(355,0x5900fa024),(356,0xff075033817c0ae),(362,0x6a40dc046),(363,0x6e02f015c0a4046),(364,0x3a01700b60548290144088),(372,0x5e82d014a0a2),(376,0x7e033417a0b4),(383,0x5980d6026),(386,0xf907582dc16a0a8),(391,0xb501b00d604a),(393,0xb301ac06e029),(396,0xb302d815006b),(402,0x10007f83bc1d40db),(413,0xf9074035c1920b8),(417,0x26c03801b80c805e016),(418,0x1f20b705a82580fe06b),(421,0xaa04501a8094038012),(422,0xe006b03200d806b),(426,0x2c814e0a3),(429,0x5500f205502200f006a019),(433,0xb201b00aa04d),(437,0xb201ac0aa04d),(440,0x9c042014809c03c012),(447,0x6840d8044),(451,0x2ca135),(457,0x1700360184092030),(458,0x59818e06e),(464,0x17003e81ac0c2049),(470,0x5940a4032),(471,0x2d0076033),(472,0x7e03580fe056),(475,0x3200ae047),(484,0x2940f206c),(488,0x1f807f),(490,0x6740dc046),(491,0x1fc0fc),(492,0x3f81f80ea070035819007c),(515,0x3f81e40bc038),(520,0xbc83801ac07f),(527,0x3f81d406f),(528,0x6700d8024),(532,0x16003e81840bc04e02480b8058019),(536,0x1fe0bb05c02dc1520a3),(538,0x1780b805a82c81520a3),(568,0x1fc07d),(569,0x2ac05e02b811806e019),(580,0xc205a82a414a092),(582,0x2a806102a814806a01d),(591,0x3701b00a0044),(593,0x1da0cc05c02d41640a4),(596,0x2a805c02a814806a01d),(598,0xb301b806e023),(600,0x5f82a014e0a2),(603,0x1700b705902a0144096),(606,0x3501700b705a82a0148098),(608,0x7003200fa055),(617,0x59006a02d),(618,0x1f20bb05b82a414c096),(621,0xb805b82d404a015),(623,0x2c806c02a80d4038012),(633,0x12a01d00c4056022),(635,0x1f40b8044),(637,0xb501b80d602a),(657,0xb201ac06a029),(661,0x7d03601700a4032),(669,0x7f03f01c0060),(677,0x7d030815c0aa032),(680,0x1d406f),(694,0x4001fe06f),(705,0xf905e02d41520a3),(707,0x148030815c092044),(713,0x3e81840aa049),(727,0x15602f015c0a4049),(751,0xb201b00aa049),(752,0xb201f40aa049),(1914,0x100070836019e0c9),(1915,0x4001fe0e106c032417e0bb),(1917,0x33a167),(1918,0x3701b008c044),(1919,0x6e036015c092044),(1922,0x7f83e41c20d7),(1923,0xd7063030816e0a2),(1930,0x6940a4032),(1931,0xd2816c0aa032),(1939,0x5540a4032),(1940,0x26c03e01c00dc064029),(1942,0x6840a4032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem readyC1 : fits4 (runProg 6 (evenMask 217) (bankC0,get4 bankC0 0) progC1).1 deltaC1 = true := by rfl
private def bankC1 : Store4 := carry4 6 sCollective deltaC1
set_option maxRecDepth 65536 in
private def progC2 : Prog := (q (q (q (q (q (q (q (q (w 0x47e0ab802b023d 0x47a0a3c45108f5 0x18401283b3028e 0x47e01f80e70046) (w 0x47a0a3c7550565 0x15c4a48947028e 0x14f40268042823f 0x13602b803508c6)) (q (w 0x1320a3c6950765 0x47a0a3c949028e 0x15bc244411f828e 0x4143f188970f5e) (w 0x1c0b08184828f 0x3440b0814682c3 0x4844a588ff01fe 0x3cc1d9863508f6))) (q (q (w 0x156c2bf806105da 0xcc058804d0096 0xfe031803f10d6 0x1364a689470649) (w 0x136073804d00ad 0x16d422a849d061d 0x15c0264057929e 0xfa026c1cb05a2)) (q (w 0xfc08f403f809a 0xfe026857d009a 0x1654026803f00e1 0xfe0e5804d007e) (w 0x2201fc03f00a5 0x134002404d807e 0x14e4a98138800b 0x12e41fe805312a1)))) (q (q (q (w 0x100c4aa801480a7 0xf4c02b805280af 0x255c1e94053858e 0x3040f78f2d058e) (w 0x256402b805280af 0x7bc4ad80c10752 0x12029c0070006 0x2ba002c1bb00a6)) (q (w 0x2574029c157074e 0xbac05f84f512be 0x258400a40578442 0x1c402b40718976) (w 0x7bc4ad80c112c6 0x3cb202bc1570006 0x13c4105407192ca 0x12e405880708163))) (q (q (w 0xc05880568163 0x25a44b34057800e 0x3cc01140f3924e 0x20207fc251003e) (w 0xb840a8411f809a 0x47a0a3c12512d6 0x25ba0b0c6f5028e 0x6044b6418192e2)) (q (w 0x60604781db04f2 0x25cc073818100c1 0x6064ba8753129a 0x25f44bd897912ed) (q (w 0x60c0c04183883a 0x1cc18f897f0102 0x16840b189810056 0x2020c0c9851306) (w 0xa7412480610eaa 0x14444c3842311be 0xc7c27a89731312 0x26320c1c33d1316)))))) (q (q (q (q (w 0x6e40c141b9923e 0x60c0c041838afe 0x5820c0c9810462 0x7c4c741618302) (w 0x5860c081608303 0x55a0c0c9910b5d 0x6040b041818302 0x60e039808082c3)) (q (w 0x6e6092801d009a 0x32c0a981b902c1 0x33c1148283039a 0x8c0ab8003050a) (w 0x586009806b0aea 0x34a00cc9930031 0x6e404041b98032 0x7661908efc837f))) (q (q (w 0xac01481d905a1 0xea40f0827883b3 0x7c604780d683b7 0x18407381f103b5) (w 0x6e40408753129a 0x7660ed81d883b7 0xb420dfc1d9037d 0x3bf41908997132a)) (q (w 0x494026808100e6 0x7640df41d9838a 0x4944cb41bf838a 0x142c411804703b6) (q (w 0x7640df41d9801a 0x24cc3da41bf8766 0x7640df41d991c6 0x6fe37b85790a1e) (w 0x6e60dc89490101 0x640edc2d30039 0x94400c82d08033 0x1840f8807e8417))))) (q (q (q (w 0xfc0048751024a 0x7c44cc42798102 0x133426c832309c2 0x9e2140c0cb05c2) (w 0x4140ab80cf0502 0xb443e588fd0b72 0xa8c03580f30046 0x944488427980fe)) (q (w 0x118c14080248503 0x2672140c9271336 0x267c18f867702e2 0x20e214ac1631342) (w 0xa7600f81571322 0x47a14ac29d0529 0x8a14ec0f104b6 0xa52153c065053a))) (q (q (w 0xa140e68023054e 0x1940ab80cd0192 0xa0614a8280852b 0x2694040803f1345) (w 0x4c4d48025134e 0xace1868080852b 0xaca15ac3c50361 0x734090822b056a)) (q (w 0xade4d781cc8567 0xc4a15bc2b71e51 0xadc15942b7856e 0x344073816b0632) (q (w 0x26cc4d842b380ca 0x170419e8137136a 0x10b215cc91d136e 0xffc2d185771372) (w 0x15dc16282b8858b 0x26ec1d0831f0cee 0xbd44de8393084e 0x26fc01142b98026))))))) (q (q (q (q (q (w 0x270c031806b1382 0xb3e2dd89c4858b 0xb1601282cf0589 0xb6e29987390015) (w 0xb6e31682db1391 0x2a16dc2db138d 0xb9c16d42e78f1a 0x272c304832e85b7)) (q (w 0xc2e01883078dba 0xb6e347830b05b5 0xc2e2bc88e30c59 0xc2e223830b1399) (w 0xc2a188c9cf0071 0xb9c4a6430b8622 0xb9c13342e7928e 0x16ec4e8875a85cf))) (q (q (w 0xebc00f816e8627 0xb04304416f8026 0xc540b743158d9a 0xfc4e9416f8022) (w 0xc540b743158d62 0x18438780370db6 0x275c3bb89d482df 0x9c4ec8efe864b)) (q (w 0xc92198c5ed0ba2 0x23404343258662 0x9de13b86d48663 0xd7401082770661) (w 0x9de4eb812d09d2 0x1ba198c0e50225 0x234039819f0662 0x71c004811b018a)))) (q (q (q (w 0x276c03a803b004a 0xfac15f43318596 0xd06080808a866b 0xd06068834105a1) (w 0x1a9403280c50666 0xcd21abc3c50102 0x1f43a7806306ae 0x1dec22289dc866b)) (q (w 0xfac1ab854e86af 0x14bc03a89df0f3a 0xcd21abc3e90eda 0x1e842a7433586ae) (w 0x27844ee83bb088a 0xd5e1f683eb13c6 0xdf61f586690701 0xe461f4852f07cd))) (q (q (w 0xfa403a839106f9 0x1d41be835686fb 0xe462b8852e86af 0x19942c1839106ad) (w 0xcd21abc3e90eda 0xcd6004854d06ae 0x9c41a6c34d05a1 0x27941ab843886af)) (q (w 0x1dda1abc37d13c6 0xe461d580490082 0xe4e45b89e913cd 0xeec4f583930721) (q (w 0xe4e4f6892c8723 0xd9c30283930721 0xd9e38f89f113de 0x27bc1c8c86113e1) (w 0x22e41cd83668737 0x10a1b3c66d0bb2 0xe6c2ec439b8ffa 0xe4c15f439d8bca)))))) (q (q (q (q (w 0x7241d0839c8743 0xe8e21c881d0743 0xed41b343b58392 0x7244f9805d0b76) (w 0xc8424f436793ea 0x173c2e582f5083e 0x94417943bd8d36 0x8fc1df85d8877f)) (q (w 0x1944fb82f50802 0xef21dfc0730026 0x206c4fc43bd877e 0xf41df83bc877f) (w 0x201c1c089e513f6 0x26fc4f881c5119a 0x1e7c4fe89be877b 0x7241df8254877f))) (q (q (w 0xf141df83bc877f 0x28021dec9ff0d4a 0x27941ba87290a9a 0x27f43fe839b007a) (w 0x2074129869504aa 0xe6e1e2836f0b4e 0x272a1d1c5bb0745 0xefc1d143bf84da)) (q (w 0xe8e0e489a7020e 0xe6e0e483a30735 0x17644fe85330721 0xdbc40e83a104a6) (q (w 0xe84129839a84a7 0x94e4df836f103a 0xe8c1b782530779 0x2074129836684a7) (w 0x94c1ab4253937e 0xccc1a643578cca 0x1d3c03a436784e2 0xfac299843d00ee))))) (q (q (q (w 0xd9e1c883668723 0xdf41a0807d00c5 0x10e41f589e50666 0xf14040876d057e) (w 0xd041b343418a9a 0x9621a0c02304b6 0x26fc4f2837d00fa 0x9662a6876d0392)) (q (w 0x13a41f482590681 0xec50142598a9a 0xd0412c434187d2 0x1a9403283c50102) (w 0x9641ab42598eda 0x2041a0854d09d2 0x1db43528065078a 0xd0412c833484b3))) (q (q (w 0x20435280650eda 0x9641984259878a 0xfa43b680650102 0x96650283c50d4a) (w 0x3f42df825904ed 0x1b6c08580eb0252 0xc92085c0370022 0x4436e803f0216)) (q (w 0xac3c687550db6 0x1d141d98031005a 0x1712085c0390e96 0x9dc2d942778136) (q (w 0x3ac1928128864b 0xbdc13b8a068663 0xcd650485c484ef 0xd0650680691415) (w 0xcd21a0c34101d5 0xcd600f898f0682 0x16d4187833504ed 0xcd600f871284ef)))))))) (q (q (q (q (q (q (w 0x172424b83350651 0x115419a8276866b 0x9dc198427783de 0x92c50781ef0e2a) (w 0xc4143803884ef 0xdc14381a4850f 0xcc413b43318022 0xc96075832484ef)) (q (w 0x4bc2d780691421 0xcd62d782e28663 0xc92198c3350661 0x283c0f787150662) (w 0x7343c043258496 0x65419a8838866b 0x284a0cac069003e 0x4a433d82f7032a))) (q (q (w 0x65419241958996 0x65413b4195834a 0xc5400886dd007e 0x1d5438780370db6) (w 0x42a0cac039050e 0x5ba085c287032a 0x5be016802b0216 0x65650b8a150e81)) (q (w 0x287450d8a190e59 0x2345108111143e 0x4fc13b819484ef 0x26c0aa81ef1e5a) (w 0x240ca82d0832b 0x6920cac01300d6 0x9dc0ca42778496 0xc5401f802501ce)))) (q (q (q (w 0x4436e80610e1e 0xc4408580370db6 0x15b40b141958062 0x92c13b801284ef) (w 0xbb479680310022 0xc962ef8a2284ef 0x289c0b18a2512fe 0xcd6330824b05e6)) (q (w 0xd062c0853906c1 0xd021abc2750651 0x30479685e106ae 0x263c1a083348683) (w 0xb8c1958021003e 0xcd413b43358cf6 0xbcc4bf801484ef 0xb8c010801f02c6))) (q (q (w 0xbb479642f38cf6 0x1c3c01b86db062a 0xcd60bb810b00c2 0xa0c0e6833505e5) (w 0x440bb87810182 0xbcc13b42f38db6 0xc5408580610062 0x1b7400886db0e1e)) (q (w 0x42c0ca410b806e 0xc40ca816e832b 0x5bc189416f8216 0x8c018810b032a) (q (w 0x42c173410b806e 0x5be0b7830a82df 0xc41438ef504cd 0x65601c868f0216) (w 0x11220b7c19502dd 0x28ac51441958aae 0x9de00585390786 0x275c01682770329)))))) (q (q (q (q (w 0x9de22681b0832b 0x42c31b82770329 0x5ba0cac2590062 0x48401c416f832a) (w 0x9de7968114832b 0x494176827704c1 0x2403180230202 0x9dc0ca427781a2)) (q (w 0x656188803f00c2 0x28ba13bc6370899 0x28b2143c523070e 0x2ea143ca31050e) (w 0x7d205dc125050e 0x2ea0fac0d7002e 0xebc013807f03ea 0x2ec13b40bb8046))) (q (q (w 0x65205dc06104ce 0xe4782803f0176 0xc419740bb8d1e 0x2ea0cac01106de) (w 0x42c0838105032a 0xc401c8ef70062 0x2ec0b740bb8216 0x42c0188107032a)) (q (w 0xe634780390896 0xc4085803905b5 0x11c2018c0310362 0x4dc51940398062) (q (w 0x242411a82d31366 0x42e51a82008177 0xffa0b7c18d0039 0x42a0b7c67702de) (w 0x102c00e84ad02de 0x63405d418d8496 0x12ec51b832702de 0x8a410b87ab0316))))) (q (q (q (w 0x14ac27b8a390152 0x2ee048841303de 0x2420c6c0dd058d 0x2ea0c6ca3b031a) (w 0x28ec2c983a9031a 0x18a05dc08d03ba 0x11c401f80090176 0x19640f08a3a832b)) (q (w 0x290451f829f147a 0x9de28d818c83eb 0xfc00482771485 0xa1c0fa428781be) (w 0x2403281dd01be 0x9da0fac2a7007e 0x63214fc07d097a 0x19403f80d1017a))) (q (q (w 0xb6e238803f0012 0x130416782db053d 0xfc00480650376 0x17c0f4429f8c2e) (w 0x7a414f41e980ca 0x7a40fa41e988e2 0x9dc18141f588e2 0x2440728113038e)) (q (w 0x1f404681dd148a 0x134c11e427780fe 0x5ca14fca49148e 0xa7a16dc403082a) (q (w 0x5340b28a4b05b6 0x3240888735091a 0x37407280a90cb2 0xa7e04881e103be) (w 0xb9e0a5882b1499 0x77452282e7053d 0x7a41538065011a 0x7a6238803f0012))))))) (q (q (q (q (q (w 0x2403281e904ed 0x7d20f4c471007e 0x7a40ca41e983d2 0x294451d4195949e) (w 0xcaa0fac0f10136 0xbb42a541f583ea 0x7d613b81f484ef 0x294a0fac1f500c1)) (q (w 0x9dc11c427782a6 0x3a413b85ae84ef 0xa7e14f8012853f 0x1940ee829f0045) (w 0x295c52a429f854e 0x44c0a5857f038e 0x296c0ea82e794b2 0x297a0eac1090596))) (q (q (w 0xbcc04842f380da 0x7741798a5c85e7 0x32417981d485e7 0x77c072806d0152) (w 0x1940ee8a5d0122 0x11c401f8009011a 0x298c53087b683ab 0x151453242f38a3e)) (q (w 0xb6418182f28607 0xd2c166850f09d6 0x232c391832a85e7 0xc0c17943038cf6) (w 0x1d02179c4f70a36 0xfbc04882c712ae 0x3e43d880e501ae 0xc0c17943038752)))) (q (q (q (w 0xbce1ae84f5031a 0x1940ee83a90a55 0x11c401f8009011a 0x17c18182f28607) (w 0x299c17142f386de 0x2340728f1506ba 0xc0e0488a3a85c7 0xb8e0ee830305c5)) (q (w 0x5e2171c2e305e5 0x14aa0bcc35d017a 0x7741d4818d02f2 0xfc004808d00ca) (w 0xb8a179c1e908e2 0x2340ee81bb05e6 0x19446580ba85c7 0x7a4238803f0012))) (q (q (w 0x24fc53440bb949e 0x29ac06b42f38282 0xc2c4c7430b86a2 0xc2e2788efb02a6) (w 0xbce10b830b05e5 0x1eac3d4818b0279 0xc2e0728f150222 0x28cc036830b05e5)) (q (w 0x152c048841303c2 0xbce4658a3b0752 0x29cc5388a6f14d9 0x23c0ee80948617) (q (w 0x3c5404a830a812b 0x5940a58a7502e2 0x44c331873514b2 0x39403686590192) (w 0x28ec04881e103be 0xbca04ac08d03ba 0xfc0754095812a 0xec42e640eb9476)))))) (q (q (q (q (w 0x16fc17980ea85e7 0x2161ae808481d7 0x3f4096808501d5 0xa9c0428094810b) (w 0x23403281dd03f6 0x7a4238803f0012 0x25604280ba810b 0x7a4042809505c5)) (q (w 0x194238803f0012 0xa9c04281d4810b 0x142a04ac55103d2 0x2ec12f40bb94ee) (w 0x11c0228a788177 0x16407580ba81d7 0x1e7c1f1866911ea 0x1d453d852d00b6))) (q (q (w 0x44c08881c7038a 0x16e072830280b3 0xfc004805b00c9 0x16c02c405b88e2) (w 0x37c53e882a80b3 0x16202dc1bb03ba 0x2a0453f405980b6 0x52a05dca83148a)) (q (w 0x3ac41540eb950a 0x3ae0488837105a 0x39404880eb0175 0x1940ee81bb0226) (q (w 0xbe401f8009011a 0x21423881bd054e 0xb2c52d8603038e 0x2142fd83e90212) (w 0x17ec05d80588177 0x23403281dd0376 0x7a4153803f0012 0x166042847107d2))))) (q (q (q (w 0x2a1a0eac3e314f5 0x97c302425f8a86 0x97e545807b1512 0x16c1c5825f03a9) (w 0x7a415380650176 0x6ec04285fb07d2 0x18d401483b30e96 0x2ee0e3811280b7)) (q (w 0x11b427880bb00e9 0xfcc546850107ce 0x2a3a05dc0e508ae 0x75628f87b513da) (w 0x14ac51981d50175 0x2a4c02e8a910122 0x424165848114ba 0xa9c0f48a948177))) (q (q (w 0x75405d41d58376 0x23403281dd01b6 0x7a4153803f0012 0x7ec042847107d2) (w 0x11c405d805a8177 0x16602d805880b7 0xa7a02cc0590129 0x1640fa405980b2)) (q (w 0x11c401f800903d2 0x324173405980ca 0x2440ef80e500da 0xb2c08484790046) (q (w 0x214153808d03ba 0x194238803f0012 0x16c02c405b8982 0x1640ca40598046) (w 0x16401c405980ca 0x19402c82c480b3 0x16c15c405b8012 0x34403682290cb2))))))))) (q (q (q (q (q (q (q (w 0x24420981e1038a 0x28ec1d484f7017a 0x7c54b405b831a 0x8a04ac277010b) (w 0x72400982a7012a 0x164012806504e2 0x2a6405d805a8177 0xa3c040803f0012)) (q (w 0x16e01c806503f6 0x8c168805b0565 0x23408783248177 0x1fc0ca8024832b) (w 0x13a4004801300d6 0x9644eb843d1536 0x7560478142832b 0x7520eec4ef031d))) (q (q (w 0x94087802103ba 0x1ac0308a9b153a 0x77400941dd80fe 0x786352830683bb) (w 0x7820f4c03107ad 0x7840ee41e183d2 0x7d627d8a9e83bb 0x7d212fc2970549)) (q (w 0x286c50e87ad04be 0x4a0fac325002e 0x9dc0fa427784ea 0x21a0faca9d004a) (w 0xa7c550429f85da 0x1ba414f8062853f 0x1b6c0118637024a 0xae635281e88567)))) (q (q (q (w 0x1b6c4df800b1545 0xae616282b8858b 0xc404082b90565 0xace35281e100d6) (w 0x20419082b303e9 0x240f0806b0026 0x14e416885510062 0x7d40ee41f58d4a)) (q (w 0x92a0eec6ab00c2 0x4041ae80c7154a 0x41c08280bd00c6 0x20403f80d10d4a) (w 0x7d65548aa70062 0x166c20684f31555 0x2abc193813d155a 0x97c27d8ab31562))) (q (q (w 0x5c06087ad0816 0x275c27482970a46 0xace4b284f5011e 0x2acc15ccab508a5) (w 0x824162810a858b 0x2adc77d87ad003a 0x82600b81251572 0x822165c3ad0a45)) (q (w 0x82619085230596 0xa5c3558009042a 0xaca171c0310102 0x204273807f05c6) (q (w 0xc43558009042a 0xacc16842b38582 0x34417682b68567 0x2aec15bc2d100c6) (w 0x96429c806105c7 0x41455e836f139a 0xc43528011020e 0xace17382b285cf)))))) (q (q (q (q (w 0x1c3c17c80b901a1 0x2e605c807e8173 0x18401880b90101 0xb0455e836f157e) (w 0xaca05cc01105ce 0xdbc06880e70172 0x2e60738011157a 0x2af41b780b903e9)) (q (w 0x4607386a50022 0x2e6073801103b9 0x78435280b90329 0xf42008c0e70022) (w 0x161c0c340b984b2 0x3d611f80f501da 0x1bc0c3c0a90419 0x6560398101033e))) (q (q (w 0xb64037819501e9 0x2b0c3a7843b1582 0x52c564899c81eb 0x6844e08acb01d6) (w 0x3c54566817702ea 0x84456740eb9e5a 0x5d40754175824a 0x2841ae8ad1024a)) (q (w 0x3ac56340eb84da 0x2b12075c6db00d2 0x39a075c2f301d6 0x3d2075c08101d6) (q (w 0xac03182e901d6 0xd94569881481d7 0x27c41c188430f8e 0x1cc25340f595aa) (w 0x656113806e82eb 0x7740ba41dd804e 0x27c4153845b038a 0x484028845915ae))))) (q (q (q (w 0x2b620bac03f0102 0x2b740b2814d15b6 0x594279416595be 0x4dc19081f709f6) (w 0x50409e859b0276 0x115451e814d15c2 0x67c27c81a1029e 0x31c03980d31e2a)) (q (w 0x62c25d80a9011a 0x39409d81108277 0x1cc571413b80de 0x2340b2813a82cb) (w 0x8a09dc0c50236 0x77404041dd8276 0x78601d800915ca 0x740a081450215))) (q (q (w 0x53c51e814d15c2 0x1bc0d080a91e2a 0x9408d808d033e 0x2b9c0b9410b849a) (w 0x2ba40fa809c83eb 0x2760408009018a 0x2720fac11b0049 0x8cc07280c903ea)) (q (w 0x19406280f700de 0xec0048ae50102 0x7ec008861704b2 0x42a0fac22d013b) (q (w 0x20403280c503ea 0x8b2085c55115ca 0x7d404e41f59036 0x8540fa810a83eb) (w 0x4401d8009013a 0x78204eca4f03f6 0x440328025013a 0x164012409d83f6))))))) (q (q (q (q (q (w 0x42e08580e68217 0x5d204ec10b0139 0xa920bac103013a 0x78622b81a108aa) (w 0x8c02581e10619 0x1a9403282d1137e 0x10f401f808115da 0x2bb40f08aea83c3)) (q (w 0xfc168808100ca 0x2bc20f0c43d0d4a 0x96c0e281f5848a 0x2bcc29141f78046) (w 0x8da116c063017a 0x1ed41f9823f95ea 0x249c081836d00ba 0x1edc159822c8567))) (q (q (w 0x1440e388cd07c2 0x26fc4f880d10fd6 0x10f435282530392 0x8b6168825900fe) (w 0xfc040822d03ed 0xb4421e86a500ca 0xe240fb8aee83ef 0x7dc0f041f784b2)) (q (w 0x7860f0803a83c3 0xe2a0bac1e102e9 0x11a43d087650eaa 0x2be457b81f78e3e) (w 0x146c1d48afa845b 0xafc0e2843b1156 0xace06f8afd08b6 0xb065808aff13d5)))) (q (q (q (w 0x20f458182c10565 0xace302875f147e 0xaca160cb050079 0x1ffc5848b070582) (w 0x183404e84311616 0x113c53c42b38b76 0xe7c02083df0ad2 0xe2a181c2f105cf)) (q (w 0xc0a183c38f161a 0x1a9c5878b0d060e 0x2c3458184690f9e 0x2c4a181c3071622) (w 0xc2c181430b8eaa 0x183c1788b148607 0x116c1388949162e 0xc1456a8b1913e2))) (q (q (w 0x2b943aa80491636 0x27458f430b8ffe 0x2c8457a845a8623 0x2c92189cb230756) (w 0x116c0158b270fea 0x2ca43af43258766 0xc92195c7651656 0x2cb400443258656)) (q (w 0x181419a8324866b 0x12dc2bf88430582 0x23b459788ac864b 0xcd61bc8b311156) (q (w 0xcd21a0c5bb1665 0xc9219ac2590682 0x20f40408505066a 0x2b0c21d874f04da) (w 0x2cda192c7ff166a 0x96417e8ad31256 0xcd604e87650092 0xc963b283350649)))))) (q (q (q (q (w 0xe2a1abcad305f9 0x23fc1cb436790c6 0xdb41b3436d8f46 0xe5c1b6839886db) (w 0xdb61bc855707c6 0x2ce438f836d06ad 0x96458582711676 0xd5e04e87650092)) (q (w 0x2cf2192c3570649 0xdf659f836d8aa2 0x7d422b81c50a01 0xffc0d7850d08a6) (w 0x115411482531682 0x1fc2918b428707 0x1bc06e8b4107fe 0xe0a1c3c22b0452))) (q (q (w 0x9640d0822b070e 0x154404081fb0022 0xdf21c1c3ab0a0a 0xdf61d5892b0706) (w 0x2d141c1c2fd0091 0xe1c22d4387968e 0x2d221c3c1f5038a 0x11145a643899696)) (q (w 0x70c1c883888723 0x2d445a781c50ef6 0x2d4432d41f583ea 0x14dc1c4838a8713) (q (w 0xe240fa438989d2 0x1d94040826d0cb6 0x6bc29b87770aa2 0x7d60fd801116a6) (w 0x8a45a081f5070d 0xdb40d0822b08aa 0x9643bb8b53035e 0x2040fd80110992))))) (q (q (q (w 0xdf20fac5510eca 0x7d6264825903ea 0xc842d981630b91 0x7d61be81f486fb) (w 0xac0738443083d 0x2741be81f486fb 0x1bc05487e501ce 0x6bc5aa80f7013e)) (q (w 0x7d61298b0b0b76 0x1fa1c3c52305a1 0xda21c4c0d1070e 0x1041cbc38f161a) (w 0xe261cc83888733 0xe221bbc37716ad 0xe5a1bbc0c106ee 0xe262ab804116ae))) (q (q (w 0xe5e5a8865b05a1 0xe2a1c8c3910ef5 0xe441cb43918722 0x7843b283ab09d2) (w 0xe461d587770aa2 0x9641d583910711 0xdda1c4c1a108aa 0x20407b81a10712)) (q (w 0xdde23880e704b2 0xdda1aac76506a9 0x2403280c506aa 0xdde23880110102) (q (w 0x24040837703e9 0x27423880e70022 0x7d419241f586aa 0xc960e4847101ce) (w 0x2d64037802b030d 0x4845ad851102b2 0x16ec307418789aa 0x61a1aac60d0f8e)))))))) (q (q (q (q (q (q (w 0x2c843028b2306aa 0xd041ab82bf0872 0x20404e87650ffe 0x61e23880e703ea) (w 0x1bc071807f16b9 0xd5406f812102b2 0x2c84302832b1646 0x1ffc15f81c708b2)) (q (w 0xdde5af843886ab 0x1241bbc37705f9 0xd521c4c09d0eca 0x1721aacb610712) (w 0xd521c4c10304da 0x2043b286090712 0x7d41ab809d04b2 0x61a1aac47101ce))) (q (q (w 0x7d4024837706aa 0xc920c3c09d0eca 0xc4a0c3c09d030e 0x1ffc1ab8049030e) (w 0x39c3b281f5066a 0xc420c3c09d08e2 0x7d458e41f5830e 0x91c5a641f58092)) (q (w 0x2d8c307431188d2 0x1f1a189c5bb0ebe 0xc4e3b2860d0626 0xe2a188c3130621) (w 0xc42189c8b716c6 0x1a4c3e343118626 0xc42192c5b10fb6 0x2d92188c7c7064a)))) (q (q (q (w 0x36c3a9433593e2 0x2b541aa833486ab 0xcd63a881b50206 0xc4e5b18b670625) (w 0x2743b283130669 0xc4e0c38ae50eaa 0x1d543b283130621 0xc440fa4311830e)) (q (w 0x61c3aa809d0eca 0x1d940fa830a83eb 0xc0a185c09d030e 0x1d9457281f50616) (w 0xaca0fac1870eaa 0x61c3aa876503ea 0x2b940c342b381ce 0xace18182b28607))) (q (q (w 0x10c430682b30459 0x1d540fa85bb0682 0x5d20c3c765030e 0x41a0bac07d030e) (w 0x8b613881f583f2 0x8b2159c2370bb5 0x9c402e84810566 0x2da411f89be8567)) (q (w 0x176c11f805c8607 0xfc14d423f8db6 0xc2e4df82f28537 0x2daa188c28f0ba1) (q (w 0xc42189c2f516da 0x173a189c0730626 0xac42e542b18562 0x9c15883128563) (w 0x14ec189830a8627 0x8dc01f81e10bb6 0x9c4197430b86de 0x10e40e282268627)))))) (q (q (q (q (w 0x10a2197c26d044f 0x1a41a1847316de 0xa3c461433596e2 0xd061a087188683) (w 0xcd61ae83410669 0x1c5a1a0c28f06c1 0xd0419a43418682 0x2dcc19a832e866b)) (q (w 0x1b40f780c9066e 0x1bc0d082330482 0xac412d81b30622 0xbcc29d802707b2) (w 0xc4a0d9c03f03c2 0xec5ba81f90366 0x1a7c147835e8367 0x199412081b28483))) (q (q (w 0x7e43ad41b38b76 0xec36d805c8483 0xfc15882408563 0x9040d9424183c2) (w 0x19945bb81e1007e 0x6ce01d8241059a 0x78424081b30615 0x6cc30441b38076)) (q (w 0x906120829a8483 0xbf45bc82410711 0x1d943e4424186ca 0x48415882408563) (q (w 0x116c5be8b7a8483 0x5428d81c51486 0x2dfc00b80df01b2 0xbce06584ec8563) (w 0x27404082f30561 0x39c01f82a71526 0x902158c18703c2 0xd9425b42418562))))) (q (q (q (w 0x902158cb810c26 0x27402487570562 0x61a120c1870eca 0xac412042b18366) (w 0x124120823e8483 0x8fe04e81870eca 0x274024823f0605 0xaca11fc765030e)) (q (w 0x78404e803f047e 0x8fc0ba423f830e 0x1f40ba80f482eb 0x274024823f0206) (w 0x1440c381e10eca 0x1f945c1409d830e 0x61c07a809c81eb 0xe2c04e80ea813b))) (q (q (w 0x2e2a075c3db170a 0x2a6c5c68081013a 0x2a6c5c681af171e 0x9b41538b9281eb) (w 0x20407381bd0db6 0x5d45c84175813a 0x1794319874b0102 0x15a40158b9509d2)) (q (w 0x10e40ba4187972e 0x4845cd8b99001e 0x2e720bac0510012 0x8fe1f487ff013a) (q (w 0x2e7c2ae823f02e9 0xd740f641758ffe 0x1bc0e3807f01c6 0x2c6c0ac845b1742) (w 0x2e342828081070a 0x38e06f809d00c6 0x39a120c05b00fd 0xace11f82b18482))))))) (q (q (q (q (q (w 0x189c3bd82b301c5 0xbce1588b8c81c7 0xccc5918b5b11e9 0x1045d143039642) (w 0xc0a185c55d1702 0xc0e1d985970616 0x1e8c5d2851d11e9 0xacc18583028617)) (q (w 0x17941ba8ba68567 0x27418182b28607 0x9ca159cba907b6 0x2e543a582738bca) (w 0xc0c1594303813a 0x8fc15982f28567 0x2ea415980e28567 0x38e11f812107b6))) (q (q (w 0x61a0bac0e302e9 0x48404e80e702ea 0x157411f80510012 0x5d607187ff173e) (w 0x24090817501e9 0x2e7c5d5823f00a2 0x2e22028c0e30ffe 0x1ffc2ae8b9f00a2)) (q (w 0x14640d809d01c6 0x14604e8051170d 0x24040805101d5 0x1b6c0d7845b038a) (w 0x2eca071cbad1606 0x2ed45c08051013a 0x1ff422d40eb8766 0x5d60fd8bb681eb)))) (q (q (q (w 0x61e0088bb91649 0x19b44fd818702e9 0x5d61ed8b811776 0x2c940c3ca890765) (w 0x189c5948a9b177a 0xace7968176847f 0xc0c198430386ba 0xa9c011807f024a)) (q (w 0x2c6c15f86db04e2 0x29ec5df800900c6 0xc0e1f189f106f6 0xc2e5e280511785) (w 0x2c4c5e2830b1781 0xc2c181430b80a2 0x2c4c04e87ff1692 0xc0c11f430380a2))) (q (q (w 0x2c8421c8b170fea 0xed459a82bf0c0a 0xd740c8423f9672 0x2f1c07b807f00de) (w 0xf1457e41918102 0x96418881908623 0xc4e5e58bc88323 0x5ea189c3131745)) (q (w 0xd42197cbcf179a 0xcbc009432f865e 0x1ea45e98bd1039a 0x4ba197cbd50f02) (q (w 0xcba159c1250566 0x8c092812f0566 0x11ec040809d00c6 0x2f642bf8bd7118a) (w 0x27413887ff1636 0x2c4c1858bbf0012 0x1b6c0e482a700a2 0xc0c1978312865f)))))) (q (q (q (q (w 0xc4e0288b130ffe 0x72436d83130321 0x189c5df800900c6 0xc0c185809d0092) (w 0x64411f419180a2 0x1ffc58d830b07c6 0x1445898049013a 0x10e459c8b1705e2)) (q (w 0xc0c433819117b6 0xc2c1f187ff0092 0x5d20c8c0511626 0x5d618585270322) (w 0x6441ed817501e9 0xd445ef8efa81eb 0xd740b581010166 0x5d40764175817a))) (q (q (w 0xfc40368be1025a 0x5d607b874f00de 0x8fe5f18b631149 0x20f421c823f02e9) (w 0x18c1288be50ffa 0x23340ba8bdc82eb 0x27ac5e3808117ce 0xc44561833313c6)) (q (w 0x11ec23841759536 0x5d211fc05101ce 0xf8c04e81c7047e 0x2c4c5df80091652) (q (w 0xf6c1f48b8100a2 0xc2c2938191176a 0x3d60ba80f482eb 0xc2c59480f501d5) (w 0xa9c5f640eb8ffa 0x2faa0bac6db17de 0x5d60048bf102ea 0x5d6073817517d1))))) (q (q (q (w 0x2f1c040819501ed 0x2ed40288a9b0622 0x149c5dd81c509d2 0x6560c883db0616) (w 0x27ec1c0819502e9 0x2efc1f1809d1776 0x2fcc1ed8b8100a2 0x149c2748191176a)) (q (w 0xc2c59480f50766 0xf6c07a80ea81eb 0x3ac5d840eb8322 0x14459483e3013a) (w 0x6445da83db1702 0x3ac5d740eb8616 0x38a075c19107b6 0x2fea071c81501d6))) (q (q (w 0x3d640d81c900a2 0x3d20bac0eb17f9 0x3d45fc40f582ea 0x6445fb419182ea) (w 0x3d41c089f117fe 0x5d440d80eb00a2 0x206c07a8bf481eb 0x38a07ac0eb00a2)) (q (w 0xafc138883d01ea 0x301a071cb491752 0x3740ff4175830e 0x30240c880908323) (q (w 0x5d20c8c0e70012 0x5d60e28bef0322 0x1ffc6058823030d 0x64602880eb17ee) (w 0x2ca4606819102e9 0xbac3ab17e2 0x0 0x0))))))))))
private def deltaC2 : List (Nat × Nat) := [(2,0x1fe0d503e81e4070035),(8,0x3e41c207c),(12,0x1e40d6046),(23,0x7c83801b60d4),(24,0x3fc1f20e1),(25,0x3a41b60ba),(28,0x3e41c207d),(29,0x3e41b60d4),(31,0x1fe0db),(38,0x1fe05a),(40,0xf9075835417e0bb),(41,0x1e4088024),(43,0x7d03c8154070035),(44,0x3e40fa055),(45,0x3e40fa035),(56,0xd0814806a023),(60,0x5e40a4032),(65,0xfe07002d015003b),(66,0x156030816c0ae049),(68,0x7f03581780a4032),(69,0x3f81ac0bc026),(73,0x5d01e40a4037),(74,0xc205e02e016c0ae049),(75,0x1dc0ec075833814609e),(76,0xff05e02ec1640af),(78,0x3e41760b7),(84,0x34a167),(85,0x2fe167),(88,0x1a102a80e006a023),(91,0x3c8148070032),(92,0x7c82ec16a07f),(93,0xf907503801ac0b605400dc06a032),(95,0x1e40a4032),(99,0x5980fe026),(105,0x5980fe046),(106,0x6841b00d501c00d4064029),(107,0x6740a4032),(109,0x3bc1d409f),(112,0x6a01e40ae032),(113,0xf907583541840bb05a0288136098),(117,0xf907703ac1aa0bb),(121,0xe106b831816e099),(122,0xf9075835c1aa0bb),(123,0x5f80fe05e),(127,0xe105b8264092047),(133,0x3f01f20d4),(139,0x2e6167),(143,0xfc05a),(152,0x33a18502a8108076022),(153,0xb201b005a029),(154,0xb201ac06a02d),(157,0x7f030816c0ae055),(161,0x6b00a4032),(163,0xab016c0ae04f),(172,0x5f80fe03e),(173,0x1e40dc046),(174,0x6c00a4032),(175,0x3b81d80eb06502fc1740ac),(176,0x1c20c805c02dc0f204601b00d4050018),(177,0xb301b80ae049),(178,0xbf01fc0b6057),(180,0x1ae0c205f02e016e0a9),(182,0x5e02b814808c032),(183,0xb805980d804f),(186,0xf907783b01d60e206d03581aa0be05e02ec16c0ab0500268130095),(188,0xb605400d4066025),(192,0x7902f015c0a4049),(193,0x1fc06f),(195,0x19c0be0570280134096),(198,0x3e81840b6024),(201,0xbf01fc0c205b),(203,0xd0816c0ae032),(210,0xb303a81ac0c8),(211,0x1dc0ec075832815e0ad),(214,0xaa05302600b004401c),(217,0x7c83a81b60a9),(218,0xf905f02dc16a0a6),(220,0xeb05b82bc0f2046),(223,0x1c20c905c02dc15c0a904c81e408c035),(230,0x352167),(231,0xea070035019006e),(232,0x1e40d6024),(233,0xb301b806e029),(234,0xd60148076035),(235,0x6b835419e0c9),(236,0x3841b00b805b827c132088),(237,0x5980d6046),(238,0xd603f81840b6055),(240,0x7e83e41d40db),(244,0x3f01f20e1),(245,0x7183381900c7),(248,0xce8148076035),(250,0x1fc0fc07c83801b00b8),(251,0x7f83a81760b7057028813a09b),(254,0xb20154092024),(260,0x1b80d605b02400d4064029),(261,0x3a818e079),(264,0x5fc0a4032),(267,0x6a40d802f),(268,0xae047017008803c012),(269,0x10007c82d4150099),(270,0x59805e023),(275,0xd283601aa06c),(278,0x3f81f80f907003541920b8),(279,0x5e40fe05e),(283,0x7603a41b60c5),(286,0xb301380980420160078038012),(288,0x3e416807d),(289,0x2cc12801c00bc052024),(290,0x5900d6044),(291,0x7f83a813e09b),(297,0xfd07c835c1aa0a9),(300,0x7e83e41760b5),(303,0xb501fc0d604a),(307,0x7783a819c0bf),(308,0x6b832416e099),(311,0xb203601aa06c),(313,0x3f81de09f),(314,0xb201ac0aa049),(315,0xb203200d6055),(316,0x1d40e106302dc1680af05481e408e039),(317,0xff07e03e01c00be),(320,0xa4038016e09903c8184092018),(323,0x3fc1f20b705a81f40c203d),(324,0x1e40d8044),(325,0x3c81b0088038),(326,0x6a00a4032),(327,0xfe07d),(330,0xf905481840bc05702400ec07003701a80a0032016),(333,0x3e01d20db),(334,0x1840be057),(335,0xbc05702900ec06e019),(336,0x7f037017807c026),(338,0xb501b80d604a),(339,0x3801ac05f),(344,0x3f01f20b4),(345,0x5e02d815c064016),(346,0x7f83f41f20be),(347,0x1d40b605400f8076038),(348,0x16a03601ac09e04a),(349,0x7902b8154070032),(350,0xc205c02b81540a4049),(352,0xc205b828813e097),(353,0x5e02e016a0a3),(354,0x16a03601ac0b604f),(355,0x5900fa024),(356,0xff075033817c0ae),(357,0x6b02900d4064029),(359,0xf906c032416e0a9),(362,0x6a40dc046),(363,0x6e02f015c0a4046),(364,0x3a01700b60548290144088),(365,0x160030817809a045),(369,0x3f81d40ba05b02a0076038),(371,0x1d80eb06d03301540a3),(372,0x5e82d014a0a2),(377,0xff07c83ac1760b4),(383,0x5980d6026),(386,0xf907582dc16a0a8),(387,0xeb05f02f01760a3),(391,0xb501b00d604a),(392,0xff07e83e41dc0be),(394,0x6b03500fc053),(396,0xb302d815006b),(402,0xff05b82bc146096),(405,0xeb05d82dc15e09a),(413,0xf9074035c1920b8),(418,0x1f20b705a82580fe06b),(421,0xaa04501a8094038012),(422,0xea070035819006c),(429,0x5500f205502200f006a019),(433,0xb201b00aa04d),(435,0x17c0bc05d82c815e0ad),(437,0xb201ac0aa04d),(438,0x17e07f03a81ac05b),(440,0x9c042014809c03c012),(446,0x7c83a80f806f),(447,0x6840d8044),(449,0x7503081640a2),(451,0xb203a806a029),(457,0xb604f026012e095),(458,0x59818e06e),(462,0x1f20d706a832018a09f),(474,0x1f20d706a832016c098),(475,0x3200ae047),(479,0x10007c8354152099),(484,0x2940f206c),(488,0x1f807f),(490,0x6740dc046),(491,0x1fc0fc),(515,0x3f81e40bc038),(520,0xbc83801ac07f),(528,0x6700d8024),(538,0x1780b805a82c81520a3),(568,0x1fc07d),(582,0x2a806102a814806a01d),(593,0x1da0cc05c02d41640a4),(596,0x2a805c02a814806a01d),(598,0xb301b806e023),(600,0x5f82a014e0a2),(603,0x1700b705902a0144096),(617,0x59006a02d),(621,0xb805b82d404a015),(623,0x2c806c02a80d4038012),(633,0x12a01d00c4056022),(635,0x1f40b8044),(637,0xb501b80d602a),(657,0xb201ac06a029),(680,0x1d406f),(694,0x4001fe06f),(727,0x15602f015c0a4049),(1923,0xd7063030816e0a2),(1930,0x6940a4032),(1931,0xd2816c0aa032),(1939,0x5540a4032),(1940,0x26c03e01c00dc064029),(1942,0x6840a4032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem readyC2 : fits4 (runProg 6 (evenMask 217) (bankC1,get4 bankC1 0) progC2).1 deltaC2 = true := by rfl
private def bankC2 : Store4 := carry4 6 sCollective deltaC2
set_option maxRecDepth 65536 in
private def progC3 : Prog := (q (q (q (q (q (q (q (q (w 0x30446078b8302e9 0x30520bac521119a 0xbcc07a805101d6 0x3ac5fb87ff07d2) (w 0x644609419180a2 0x64602880eb17ee 0x3d404e819102e9 0x3ac5fb855d1036)) (q (w 0x5d4602417580a2 0x64602880eb17ee 0x1ffc0ba81911805 0x5d602880eb17ee) (w 0x1ffc1f481751801 0x146075805117ee 0x38e58d805101c5 0xccc3ff83e90561))) (q (q (w 0x14407a8c1a82eb 0x3d6075844109d2 0x3d633680f502e9 0xfa402880f51831) (w 0x3d460b40f58ffe 0x1443ff8bb50aba 0x3d42b48b9b183a 0x1443ff855d176a)) (q (w 0x206c07a80e281eb 0x20407180b881c7 0x14407a8bad1606 0x92028c0eb1036) (w 0x4205cc05900a2 0x39c05c40e38172 0x2a7460f807e8173 0x1ba072c0e50076)))) (q (q (q (w 0x39407b40e581ca 0x308435c803481cb 0x308c07580e481d7 0x3c5c00440e584b2) (w 0x309407b806f004a 0xec1e280090102 0x2b0c613846d00a2 0x206c07580e481d7)) (q (w 0x9408d800881cb 0x3d6028803b00ca 0x2e3404080f501c9 0x8e44e1801281cb) (w 0x32401280651856 0x20407b809d0466 0xaa207acac3078a 0xdc411a8349185a))) (q (q (w 0x4cc61741758486 0x6440ba419181b2 0x2ca0bac48d1862 0x5d20c8c4f50332) (w 0x3e425d893f0322 0x5dc12583ef06a6 0x44207cc2e11866 0x5d407c41759e4e)) (q (w 0x3cb4146815d01ae 0xd740b640f9817a 0x3e60bb80f882ef 0x5b62d682df02d9) (q (w 0x5ac1ae816d01f1 0x19407c80d081f3 0x944e980630046 0x27407c807e81f3) (w 0x3e6028803b04b2 0x14401d8b8d035d 0x3e60b680f882db 0x14412c80f901e9)))))) (q (q (q (q (w 0x3d461440f582da 0x3d6028803b0012 0x39602880f501c9 0x19207acb8d0101) (w 0x146028803b0382 0x392028c05101e9 0x14607583ab00a2 0x38a028c0510171)) (q (w 0x14405d405180a2 0xd740b580d48173 0x35605d824a8177 0x34206ac0d503a5) (w 0x39c12c807f01aa 0x3960e289be81c7 0x24406e80e50029 0x11c401f8009186a))) (q (q (w 0x30e461b40e59526 0x39c2a88a930392 0x3ae02881b30012 0x3aa07ac25303d1) (w 0x30ea075c25301ea 0x1ae452d8b4114ce 0x50c24b840b031e 0x3c9c39140f59e5a)) (q (w 0x46c07c80f481f3 0x3d626e85d706ba 0x46c0b6c02102e9 0x23450641758142) (q (w 0x5dc0ba41779426 0x3ea0baca111426 0x6e0438bdf0036 0x6e1ae801b1879) (w 0x2341ae801b02e9 0x1a8c06f807f0012 0x3ee35c89ca8037 0x20200dc0fb0035))))) (q (q (q (w 0x17c3ae40fb878a 0x3ee0ba80fa82eb 0x1c3c1e280fb0035 0xd7461280888037) (w 0x5de12c807e82eb 0x5de02c817701cd 0x234040817702e9 0x164008803b0012)) (q (w 0x6a0bac09d00c6 0xec04e806302ea 0x164073801104b2 0x154400d80f48037) (w 0x164073801104b2 0x14404e8063011a 0x6e012803b0012 0x3ae03f801b01d5))) (q (q (w 0x94c07ac05b01cd 0x6c075401b8036 0x3ae1ae82ca8037 0x1fc16880eb01a1) (w 0xec004808d00a2 0x9402c80e704b2 0x6a075c09d00c6 0x3ac07240eb81d6)) (q (w 0x42072c06500a2 0x4407240118072 0x18c01c80e28073 0x1442a8801b013a) (q (w 0x2e200dc0eb0392 0x92a01cc35d0036 0x2e618c8009187e 0xf42071c30503c1) (w 0x38e03182cf01c6 0x2044068807303a5 0x202072c06f0152 0x5d601f80eb81ee))))))) (q (q (q (q (q (w 0xfc040817501c9 0x39407140e58076 0xec01f808104e2 0x38e07182a681c7) (w 0xd3440880e30171 0x39c02c85b5004a 0xb4403f806504b2 0x4400d8051013a)) (q (w 0x18c05c80388173 0x69201cc011013a 0x3cb4615824b1386 0x2415380251852) (w 0xb5a071c03b13a6 0x4c09282d3003e 0x39601182a705a2 0x1440f081758012))) (q (q (w 0x5de13880110036 0x1aa0c7c0690565 0x2020c7c2cd031e 0xd7408383c50112) (w 0xa9c04e80630172 0x8c09282d10022 0x1440f080090036 0xa9c044818e8113)) (q (w 0x39c0f080090046 0x63e02d80b88113 0x6c028818f0111 0x27403180b906ba) (w 0x2240bb40898022 0x38a044c0b901ea 0xbe400d80510112 0x27403180b906ba)))) (q (q (q (w 0x6c01c401b8022 0x1fc00d89ac8037 0x15fc03380228073 0x144403785f900da) (w 0x22c168405181ee 0x19e033808080cf 0x18c620806700a1 0xbb4132821080a3)) (q (w 0x314033805080cf 0x23407383c50102 0xec004802500b2 0x146008801b00c2) (w 0x142044c01100c9 0x83408b40518112 0x342043c101010e 0x2762b6808b810e))) (q (q (w 0x2aec0628211036d 0xbb400480890102 0x2e600d806100c6 0x18c17680b90139) (w 0x276046801b00c2 0xf1404080c500cd 0x22400d806100c6 0x2e404e40b9811a)) (q (w 0x27601d810b0012 0x38e332836f0eb5 0x42c05c80e30139 0x2e61e2810a813b) (q (w 0x310a08bc0b90d2d 0x5dc11941778192 0x2404080c501ee 0x4461480890076) (w 0x45a0c7c03b0012 0x17ec6224117831e 0x31243ff419184e2 0x2da40ca8c46832b)))))) (q (q (q (q (w 0x94c2fd860913e2 0x6de05481628333 0x1bc0dbc1b70045 0x1cc0e080f68383) (w 0x7060e080128383 0x7a662583730bb9 0x13c3ff81e90381 0x1cc0db41e98102)) (q (w 0x2aec009815900de 0x7a20dbc01b0102 0x6de29c83c5036e 0x4c0448ad10129) (w 0x240118011054e 0x7a61eb80e7007e 0x313c62686650c11 0x1b42d7802283ff))) (q (q (w 0x49411f8836847f 0x90e56880e6847f 0x8fa121c24318a1 0x4c01182a70486) (w 0x15740208c52847f 0xe74581424393e2 0x90a12cc9bf176e 0xed4129824384b2)) (q (w 0x27340ca8bca84b3 0x31545b4824313e2 0x9620cac1c90c12 0x65411f4195832a) (q (w 0x634044423f80fa 0x146c01f800901ce 0x11e40ef8176831b 0x10e20bbc1c9054e) (w 0x206454441df98ae 0x90e1218b028487 0x31620efc24303bd 0x9640ef42598a86))))) (q (q (q (w 0x6545c0853517e2 0x311a0efca430a5e 0x1ffc2518c5b05ce 0x6c3008c5f18ba) (w 0x77a159c3eb007e 0xafc54583eb0566 0x14e20efc0110036 0xacc08542b3878a)) (q (w 0xb5e63089b08567 0x26c44a98c630271 0xb9c16b42e798ca 0x4de484813685af) (w 0x4de51b813705ad 0x2adc55c8c6702f5 0x89416b813685af 0xb54115413798d2))) (q (q (w 0x2f3416a8c6a85ab 0xb5c09b42d78476 0x5f41064137895a 0x5f409b417d863e) (w 0xbda09bcae700e6 0x4da16bca07011a 0x2ae455b808d05ae 0x53c114880900ce)) (q (w 0x1bc0d0822b0152 0xbda09bc06318da 0x1b409d81290b5e 0x31407b8c6f00de) (q (w 0x274c00880890102 0x18cc2cb87b48277 0x147c16b8a9085af 0x1742fb8c710f92) (w 0x31cc2b9830880bb 0x9b4173805c85cf 0x176027810318e6 0x44620805d0275)))))))) (q (q (q (q (q (q (w 0xea02ec0091386 0x4ec02e413b9012 0x31402e813680bb 0x17609d89c30012) (w 0xec4e981af00cd 0x18404080111012 0x19e0468066826f 0x19ea09dc0730541)) (q (w 0x4ea095c12b0202 0x79433d412b8256 0x4ee09d81aa8277 0x19a095c13b0255) (w 0xec00480c50256 0x22462080631012 0x6c03080810022 0x18c033813680cf))) (q (q (w 0x172033c3050036 0x44489808900ce 0x17600d80610102 0x176404805d0565) (w 0x17601f805d03bd 0x2b44008805d02ed 0x39c044803f0012 0x17602e818c80bb)) (q (w 0xfc004805d047d 0x7e202ec0890022 0x7fa02ec01100ba 0x1740f4405d80ba) (w 0x22402e81b680bb 0x174033819880cf 0x17602e819080bb 0x31a033c05d022d)))) (q (q (q (w 0x8a055c1650156 0x15fc63a85110156 0x1b452c80228157 0x45c055411780de) (w 0xf1404081af01ee 0xc12055c3050f26 0x2aa08bc07d18ee 0x224008810b022e)) (q (w 0x2ae02e803b0012 0x272033c0ab00cd 0x5b4009409d80ce 0x45e08d808d0157) (w 0x45a095c05d0049 0xec00480890256 0x19c03182ed00ba 0x272033c01b00c2))) (q (q (w 0x17401d800900ce 0x14202ec05d004a 0x1464e1821b00ba 0x19e2a88011039d) (w 0xc401f855118f1 0xc407340319526 0x31ea04ec2530063 0xc8408bc021002a)) (q (w 0x9454e8c2905a2 0x4ae00880090026 0x319c0a2814102f5 0x4de0a78a3d029a) (q (w 0x4da09dc2d50491 0x4de0d0832d0276 0x4da09dcf2d18f9 0x23f406280f70276) (w 0x182209bca010102 0xf143ad810700be 0x50409b414180fa 0x6d45aa81210b2e)))))) (q (q (q (q (w 0x1514597853e826f 0x9340a68136829b 0x1dd438f879a826f 0x5b4301416d8a7e) (w 0x4da0b6c60313da 0x53425b413782da 0x4da0a6c04f0c26 0xcec0ee4137829a)) (q (w 0xf1404085bb06de 0x39c00480890f26 0x53409b414d80b2 0x282a09bc07d009e) (w 0x96c0788717007e 0x2940a680fc829b 0x17cc0a6819e829b 0xf140a68080829b))) (q (q (w 0x38e33280e318ee 0x17c0e2850d0a15 0xc841ff801504a2 0x6244e080ec829b) (w 0x3b6076814c81db 0x76a0a6c1cd0519 0x534076414d829a 0xdf40e940ed85a2)) (q (w 0x534076414d83f6 0x39c2a880890d8a 0x5c78a840100b2 0x1c5414681cd01ae) (q (w 0x6c03082ed0286 0x5e046805d00c6 0xa1c3a082270121 0xf14073802715a2) (w 0x165c30781b48123 0x13c03e84b70776 0x311c0768b7881db 0x180c07684b681db))))) (q (q (q (w 0x165c2ec8b65009e 0x144412885f9036a 0x1bc054820d003a 0x22404080c501ee) (w 0x3b602e855100fa 0x9c431b80ed0121 0x15fc1a24091804a 0x50e0a18ac48287)) (q (w 0x53626582970d39 0x4a4040814d0285 0x31dc265810b078a 0x1f402e88110f26) (w 0x4a414f867a8287 0x284c4e981230356 0x48e332881118ee 0x320463f8add02f5))) (q (q (w 0x3214176896d1906 0xa9427d82c5190e 0x2ae455b823108aa 0x83404583210496) (w 0xada045c2d10aa2 0x322400d806100ba 0x174094808a8253 0x40400d806105da)) (q (w 0x48a045c0d100c6 0x1324008801b0116 0x48e04581428117 0x22404581230121) (q (w 0x22c00b408b80ba 0x40406840178012 0xa5c0488c8a8123 0x18c55d82ed05a2) (w 0x2044116810500fa 0xfc01781e10102 0x174008801b00c2 0x5e04880168123))))))) (q (q (q (q (q (w 0x3c54037801701c5 0x6c030806305da 0x39c2a8808d0022 0x244004808b00b2) (w 0x5c09b401780ba 0x46c04680e70aa2 0x2404581bb00b2 0x22400d80610122)) (q (w 0x5c095401780ba 0xb8a045c05d0366 0x7246278637020a 0xce01986cc8123) (w 0x845188c8f09ed 0xdc0fd81c9015a 0x29a056c05f140e 0x325402f8c93005e))) (q (q (w 0xbe1d480370392 0xdc64a802f1921 0xbe0e4805f0d72 0x3232017c02f0159) (w 0xbc073402f805e 0xbe0178240805f 0xde03780a90349 0x194062803701ed)) (q (w 0xba01bc0810012 0xca017c1fb006e 0x1a40c4402f805e 0x325c01980228067) (w 0x18403182ed1e52 0x98c63640338036 0x322401b8032806f 0xa9c040801b1576)))) (q (q (q (w 0xcc01740338022 0x6c073805d002e 0x32c529402f83f2 0xcc11c4033833e) (w 0x46c062803380e6 0xec01b8008806f 0x18245b44037804a 0x2040538036814f)) (q (w 0x29c08540378026 0x29c01b40a78282 0xdc072403780fa 0x22400b805d0022) (w 0xa7404a8012806f 0x256011819480fb 0xc4129860918a9 0x252018c0230392))) (q (q (w 0x1f2018c5b90062 0x2456880630062 0x1f60738089007e 0x5c012807d006d) (w 0x39c01f800900b2 0x322402e82e2806f 0x9408d8c4280fb 0x3140cf82330192)) (q (w 0x20204ac0890012 0x32640a08095812a 0xf1404a40a78c6e 0x4404a80a6812b) (q (w 0x1742a881e1002e 0x1b3204ac3c501da 0x252053c0170c12 0x1740f08009014e) (w 0x18404a807c812b 0x99c016407d8036 0xad422682b5078a 0x29c03e40a78036)))))) (q (q (q (q (w 0xda03ec05d012a 0xdc017403780fa 0x242017c01100fa 0x9401b81f9005e) (w 0x174008801b00c2 0xbe03e80e700b2 0x27201bc02f0115 0x7240fa4037806e)) (q (w 0x63a03ec01104a6 0x22c01b408b80fa 0x2a400b81a4806f 0xa9a048c0f700de) (w 0x25404840958022 0xfc0ba40918102 0x25600b805d0022 0x24602e80950121))) (q (q (w 0xbc3328091006d 0x202400bc05d002e 0x1740178066805f 0x5c0178050805f) (w 0xe200bc0171012 0xbd400882a7002e 0x2a7461480aa805f 0xde2c08011004a)) (q (w 0xe61e286971935 0x16407380170036 0x315c020860480a3 0x26fc4f8881d176e) (q (w 0x19e2a8802b00bb 0x26fa033c0671379 0xa431a83b3073a 0x17602e80268123) (w 0x176013805d0121 0x94c073805d00cd 0x85401f80090112 0x19e1e2808280bb))))) (q (q (q (w 0x1fc02d806701cd 0x5c008801b00c2 0x41a048c9c300cf 0x24204ac1030212) (w 0x3e2048c013012a 0x4403580251852 0x5c03f4095811e 0x274c04e8094813b)) (q (w 0x4a04ac03b0012 0x1bc0368023010a 0x312c03680f680db 0x143c429406d8012) (w 0x149411b84331156 0xafc0258333193a 0x2334591404b8872 0x27613681e1057e))) (q (q (w 0xb340f0809d0095 0x1b2025c26d193e 0x1b604081f90096 0x2761df83c501e9) (w 0x494042871503a9 0xfc00480230026 0x22406281c0814f 0x2a465040a98102)) (q (w 0x19a054cb0b002e 0x37c1a34067813e 0x2f40ae86a306a6 0xfc00483c5024a) (q (w 0x440418016813f 0x27a055c01b00c2 0x23c02d80e70156 0x2d84011807f01a2) (w 0x27e00b801b00c2 0x2a2033c09f00cd 0x27c053409f80ce 0x1840338b0b0112))))))))) (q (q (q (q (q (q (q (w 0x27c04e409f8036 0x274036409d80ce 0x224008809f077e 0x6c0338b0b002e) (w 0x252033c01700fe 0x1b600d806100ce 0xaf2036c06d0121 0x1b2048c11b01d2)) (q (w 0xec00480890122 0x19c012802300ce 0x94033805c80cf 0x1b6585801280bb) (w 0x2456883a509ed 0xa3c0d44091807e 0x25404840958106 0x19c0e480890022))) (q (q (w 0xb42048c01b01ce 0x1fa04ac08f0596 0x8241684095812a 0x25204ec07f09e2) (w 0x6c03080d1013a 0xf1434b8551002e 0x19c129803f0012 0x25603382530156)) (q (w 0x24600b80950121 0x1b6012809100d9 0x84a02ec06d00b9 0xa0c651809185ea) (w 0x32944d984950452 0x32a204ac7b1194e 0x274248409d9956 0x27604e8112813b)))) (q (q (q (w 0x32bc656809d0129 0x30a46598cb1021e 0x2d842a88025153a 0x1ac35c8cb4812b) (w 0x25604e8094813b 0x25204ec6091899 0xf1465b8697013a 0xbd4047805b01ce)) (q (w 0x184068801300fe 0xfc00480110036 0x5c04a8088812b 0x20c036821500ce) (w 0x5c008801b00c2 0x176036805c80db 0x16ec033807d0049 0x1b402e406d80da))) (q (q (w 0x20c02e805080bb 0x202028c05f059e 0x32b4508406d812a 0x23406280330b4a) (w 0x185c019806c8067 0x6c04580388067 0x39c03385bb002e 0xca01cc05d00b2)) (q (w 0x46c03380170072 0x2240dd803b0012 0xcc028403380ba 0x4400d806100ce) (q (w 0xcc01b4033802e 0xc440404037802e 0xe6090802b00e6 0x45201cc03901a9) (w 0x14479440518176 0x14401c405186ba 0xe602f805b01ce 0xd7405e80d70841)))))) (q (q (q (q (w 0x39c1e283c309d2 0x9454e80d100b2 0xcc031801700fe 0x94c5ba4051807e) (w 0x4ea02cc01106de 0x3140128073011a 0x1604044803b0012 0x5c01980811576)) (q (w 0x17402c405d8036 0x4400d80610106 0x1640284059802e 0x3ec00b82b080a3) (w 0x14202cc0590e1e 0x14401c405180b2 0x34400b807f02d6 0xe6019806300b2))) (q (q (w 0xec0048039006d 0x39c1298082806f 0x6c030803100b6 0x293c01980630022) (w 0xc601c801700fe 0xc600d8031006d 0xbe0448031005d 0x32e201bc02f1355)) (q (w 0xe600d8061007e 0xfc0048039006d 0x6c03089a50102 0x5c00882a700fe) (q (w 0x1ac019806300d2 0x1cc00f8cba806f 0x2201cc1250dd2 0xe6012804b0072) (w 0x4c17a82a71979 0x5c03f81a11386 0x34409280868077 0xf14016802b0046))))) (q (q (q (w 0x2400b80310b02 0xcc031801b007e 0x12e05580170562 0x8cc064804b0075) (w 0x2e201dc081197e 0x14600987911982 0x30a427480e9022d 0xf141df83c3004a)) (q (w 0x8c0258011005e 0xbe01f80090062 0x12c166802f00a1 0x44017803a805f) (w 0xc4011801b00c2 0xee01980630112 0x270c009803b0071 0x32fc0d08cc301ce))) (q (q (w 0x6c030802f0102 0x12c01980630112 0xc4011801700fe 0x8c0178036805f) (w 0xde04482f50062 0x1ac03480370529 0x8c153802f1742 0xc402582fb00fe)) (q (w 0x22400b803300c6 0x4600d80610022 0xa0200bc01108b9 0xa0c151806b002e) (q (w 0x6e0098157050a 0x298c16b88cd0f6d 0x9ac662860d0f6a 0x33242638cc6805f) (w 0xc60a5817302e2 0x30a448c803105b9 0xba018c065004a 0x134c097857f0062))))))) (q (q (q (q (q (w 0x3040aa81530192 0x55c00180cf019a 0xa6a017c009024a 0xc401740318022) (w 0xc652c811e805f 0xc2019c0730a0d 0x55c06781530066 0x15fc153802300ca)) (q (w 0x94428687888063 0x19fc54b8173038a 0x3340aa81530192 0x30a40788003019e) (w 0xcc040803f0012 0xde135802502ae 0x298c3da8c110f6d 0x179401c80368073))) (q (q (w 0x49423680be806f 0x20401f80090c1a 0x1fb407540398066 0xec01c403b802e) (w 0x4140ab80cf0196 0x1ac13482a70046 0xe600b807f0546 0x1940828039006d)) (q (w 0x9a415380230a1e 0x234400b82a300d6 0xdc018403780fe 0x1fc151806b04d2) (w 0xc40174031802e 0x9a42878023054e 0x1ac4688017020a 0x6a017c07f0546)))) (q (q (q (w 0x6e03f8065005e 0x5c468801b04f1 0xb440178018805f 0x6600c820a8033) (w 0x6600b80190371 0x2fa00cc019037d 0x71403f80531996 0xbe0178438805f)) (q (w 0x4942708033023d 0xbe018802e8063 0x3cc018c0e10045 0x2ca4666403784a2) (w 0x39c16885050766 0xb1c0e88503001a 0x18466781c50a16 0x7640478ccb19a2))) (q (q (w 0x3a42bc81050a1e 0xc0608023004a 0x1ac12880f302ae 0x234400d807f0546) (w 0xe401b4039802e 0x6c03f82a300d6 0xdc0174037802e 0x15e412880f30046)) (q (w 0x6c03f82a300d6 0xbc00c402f802e 0x234400b801b020a 0x6603f82a300d6) (q (w 0xbe151801902c1 0xba01bc01103e5 0x6c00b8cd3006e 0x3fa017c10500fe) (w 0x6c00c8013005e 0x1fc151806b002e 0xbe00c80568033 0x335c19c84b319a9)))))) (q (q (q (q (w 0xde0598347067e 0xe64b284f50279 0xda01cc0390271 0x17bc06c40378072) (w 0x7c401c80368073 0x137a01bc34b0316 0xee06081550e6a 0x1cd4088803b006d)) (q (w 0xde0328c290efe 0xee0468cd90951 0xde046803b006d 0x8f44a9849309c5) (w 0x12e66d8ab714d2 0x3372028ccdf0271 0x138c1a3833f00a2 0x1464b284b90522))) (q (q (w 0x12e10e80510095 0x320c4b68ce10525 0x14409c4051855e 0x23c4a98ce30b36) (w 0x12e028804a80a3 0x14633b8bcd0039 0x52025c0510095 0x12a02bc687084e)) (q (w 0x339c672404b80ae 0x12a02cc2f5133e 0xf2025c01300b2 0xd202dc3b30c56) (q (w 0x18d40d3405b80b6 0x155c02e805a80bb 0x7202dcce91672 0x9545cb82510056) (w 0x1fc4020804919d6 0x75c0268ced19d2 0x75c02e805a80bb 0x33bc0268ced0fe2))))) (q (q (q (w 0x16c025405b8fe2 0x2adc322404b9226 0x87c26284f31366 0x33cc243888d067a) (w 0xc6c02d8cf080b7 0xb4c187865b044a 0x16e18782c51562 0x16a02ec2ef01b1)) (q (w 0xbfc10a821700ba 0x19e2bd801480bf 0x17e2bd806700bd 0xb442bd82d319e9) (w 0x1a402f40698026 0x17e0e6822905a2 0xd1a025c05f0095 0x17e25280d919ae))) (q (q (w 0x734064805f0095 0x2ae4796404b9e5a 0x115402f804a80bf 0x3040618231029e) (w 0x12e0018285019a 0x8a02fc125017d 0x17c025405f80be 0x184032808f000e)) (q (w 0x12e03f804d0376 0xd2036cc25080d 0x116203ec8cf0a12 0x20e67b847d00fa) (q (w 0x116a043c1c5015d 0x21e67c851b010e 0x4c03282a719f5 0x33f43b680610046) (w 0xc0a7804d04fe 0x54c1ac82850452 0x1c06680c9019e 0x3402044c9ff19fe)))))))) (q (q (q (q (q (q (w 0xf54681823b055a 0x55c00f80cf02a6 0x1941538d05197e 0x22e16988dc803f) (w 0x254009409585ea 0xe9c122409585a2 0x2742eb409d800e 0x76c212808a813f)) (q (w 0x27a045c5d705ca 0x22c04a408b8116 0x22e0038285039a 0x25623185e503d5) (w 0x25204fc4c91a0d 0x2545d14095813e 0x1ffc5e580491a12 0x13c298876d0fca))) (q (q (w 0x25604a808a812b 0x1c7c053c15f08f5 0x1d5440c8047013e 0x2a623184450fda) (w 0x2ae3e385470c1d 0x2aa056cb810c19 0x2a2055cd0b015a 0x2f2c6848ba30156)) (q (w 0x3162054c7ff0fca 0x90a055c4c90a8a 0x33a42998bbd0156 0xe7c0208b630ad2) (w 0x343c03d8d0c8173 0x1ec05c407b8f76 0x2cbc307407b8c1e 0x151c05c807a8173)))) (q (q (q (w 0x183203dc6950c1a 0x2ee02789330f76 0x206468880bb00f5 0x344a03dc0291606) (w 0x2ee68a85730ae2 0x13c68c84b11a2d 0x31405d40c58f76 0x316c47a40a7814e)) (q (w 0x2ee05d815e8177 0x23c2053c0bb014d 0x2ec05340bb8022 0x118c01a8607008e) (w 0x1f94024855d1a12 0x11ec3f68753009e 0x29c03d40a79a36 0x346c34b804f009a))) (q (q (w 0x1a5c03d80a880f7 0x15ec03dc04f009a 0x29e03f8d1d09d2 0x27c1d58d1f1745) (w 0x153c47a8ce90a66 0x12da054c7c717c6 0x2a205dc45f1a12 0x1242ae8d090176)) (q (w 0x13c0268635012e 0x16c43e883bb06ea 0x9a05dc57b0153 0x9c05d40279292) (q (w 0x9c053402789d2 0x9c04a402780fe 0x1df410f409599da 0x29c67940a7867a) (w 0xa2410b82db091e 0x55c06680c9050a 0x8f205dc5ef014f 0x3160788d231a42)))))) (q (q (q (q (w 0x21416f80c50175 0x2a5c52c8d25028e 0x2160e681530192 0x21205dc13f01ad) (w 0xa1406780cd0176 0x8c1538007024a 0x6ec035806500c2 0x4fc15380a6810b)) (q (w 0x34a44c940d580be 0x3860708d2681c3 0x38615380e10045 0x8c03080e101a9) (w 0x1d543f6888900ca 0x2de406d847a81ab 0x38c06a40e38c1a 0x85469587ff0af6))) (q (q (w 0x34ba06acd2d188e 0x4469840e59a5a 0x39607580e481d7 0xafa06ac0e501a9) (w 0x352075cd3301d6 0x441e640d581d6 0x20f407688aa81db 0x1f444f583c901e7)) (q (w 0x3e669b8d3481eb 0x3e207dcd390705 0x201207ccd3b01f6 0x165c222803d0e56) (q (w 0x2e8c01e809e807b 0x116c4fd8d0902d2 0x27e18085f4807b 0x14cc027809f0079) (w 0xf601e80f8807b 0x1d422284691a0d 0x34245e58ba30c1a 0xfc2a3804f0ffe))))) (q (q (q (w 0x27c01e409f8bf6 0x1343aa84510b62 0xc0469e88a8807b 0x27c01e409f8a8e) (w 0x2cc201ec10501da 0x3b407988a90f96 0x350469f809f907a 0x4427e40f38786)) (q (w 0x3ce07c80f281f3 0x116a029c1c500a5 0x3ee28d8c9d00a6 0x2c8c28d81d105a1) (w 0x3fe02781050a5e 0x72a080cd430099 0x41e0ab81038022 0x20401181070201))) (q (q (w 0x2aec1538d448203 0x42408041098e1e 0x1346a3805e8203 0x17e4ff808100c6) (w 0x17a085c0111a91 0x40c084405f8216 0x27fc67f81051a96 0x42402f41098216)) (q (w 0x352c02f810080bf 0x33fc4ff82a7020a 0x3fa02fc1030216 0x3fe299810300be) (q (w 0x406081805f1a99 0x27a07fc10101fd 0x40c6a88d4f01fe 0x14cc3cf810500be) (w 0x27c07d409f8202 0x33fc07f876d0206 0x33b404f80f2813f 0x10e442a80f881e7))))))) (q (q (q (q (q (w 0x3fe3518b5f01f7 0x42629a8435188d 0x41403a810901fd 0x3fe02f804f0092) (w 0x22aa079c0ff01e5 0x1a8a07fcd3f1a3e 0x27ac23088ef01fe 0x96207fc55901f2)) (q (w 0x4540c341158992 0x4562998d551aa6 0x34f4623811501fd 0x1f2c46f40ff815a) (w 0x45407f41158a8e 0x38467b40ff91be 0x456299857f0e3a 0x3fe090811501fd))) (q (q (w 0x4561538d450101 0x2ef43cf811501fd 0x3941e584390a66 0x13c04f810101d6) (w 0x17c6ac40e59aa2 0x356c0758d5681d7 0x13c0828cf918e6 0x3ae080809f00be)) (q (w 0x17c08180eb01c9 0x39407940e5820a 0x3ce07c86a281cb 0x45604f80ff8eda) (q (w 0x3ac6a8811501c9 0x404082805f0206 0x20f4072803c81cb 0x354402f810119da) (w 0x3d201ec10301d6 0xbe40138ced007a 0x3ac6a880e50f3e 0x404082805f0206))))) (q (q (q (w 0x13401e80d4807b 0x27c0758d5101ca 0x17c02781030202 0x21201ec1bb020a) (w 0x33f43b68103007a 0x17e6ae804d00ee 0x35840a280d71abd 0x53c0a98a9714b2)) (q (w 0xc06780bb1ac6 0x1c6b281e7024a 0x1940308023054e 0xc32042c08100d6) (w 0x27c003409f9ace 0x20416880650046 0x40c01e89971ad2 0x3e46b5409f99da))) (q (q (w 0x356081803d0102 0x35bc5f080bb1ad9 0x8c6b98d71024a 0x4c040806b00c2) (w 0x3ae6ba81a481cb 0x35dc28d80530385 0x14e639826b1af2 0x14b42b880111af5)) (q (w 0x28a429a852d1afa 0xeac22d83cb0cda 0x4060e2828a81eb 0x40c01e810108b5) (q (w 0xeac59183eb09d2 0xf4274808a822b 0x22e1d58d7f0206 0x2208bc49d04bd) (w 0x8a004cd81022e 0x540e280fb0012 0x33c06084550196 0xeac27480070006)))))) (q (q (q (q (w 0xf404082d10d46 0x2404540098206 0x22e04581148117 0x31207ac08b01e9) (w 0x31616d8a750266 0x3ee33b820f07fd 0x34469280fb0189 0x1ac01182a701c2)) (q (w 0x54c0e6804d002a 0x30406680c9019e 0xa1411480650006 0x13a4081803d000e) (w 0x2c92062c0091afe 0x38c51587ed1032 0x342c51488950a82 0x15c46c140e38212))) (q (q (w 0x3ec07140fb9b0a 0xeac02786a30a8e 0x31607180c481c7 0x36240a9804d1b0d) (w 0x35fc08180e380c6 0x3ec06240fb8012 0x11ea062c0090756 0xe4a07dc0db0b2e)) (q (w 0x42407d4109806a 0xfd443e80771b06 0x163c6c583f081f7 0xeca08bcd8d07ea) (q (w 0x45a03ec1d700fa 0x1f6302850f00fa 0x1f208bc9ed10c1 0x142a03ec035022e) (w 0x70a08dc50f0cda 0x46a08fc66d168a 0x1f208dc24f023e 0x3ea03ec71f0236))))) (q (q (q (w 0x9c080407d80fa 0x2242013c10500aa 0x15401340558022 0x1dc6be82c30d8a) (w 0x9e17c855f18e6 0xc06080d1070d 0x15403f40559b1e 0x1fcc02a802680ab)) (q (w 0x1814676894703ae 0x1fc401a8255049e 0x15600883f6804f 0x9e0818055004d) (w 0x93c302802700f9 0x1fcc3f8803504aa 0x9e676894703ae 0x1fc45148027057d))) (q (q (w 0x9c062402799da 0x2404586a30756 0x9e00480f48013 0x13c2bd83c90a59) (w 0x2403e802680fb 0x2402940098206 0x2608a808b0206 0x392013c00901d5)) (q (w 0x7340658153004e 0x9e0038285019e 0x162029cced1b25 0x15dc06c4059892a) (q (w 0x365403e82a880fb 0xc7c33b823480fb 0x1f6045807c8117 0x7418e8bcd1b2d) (w 0x73410640c5844a 0x39400340e5850a 0x24407280c481cb 0x123))))))))))
private def deltaC3 : List (Nat × Nat) := [(2,0x1fe0d503e81e4070035),(4,0x7e83541780b5),(8,0xf9),(11,0x2d8168039),(12,0x2d00f2039),(13,0x7002d00f2039),(15,0x17e07003580fe07902b8124076018),(19,0x1fc0fd06b03541900ba05a82600f2038),(23,0xb403e81e40aa035),(24,0x6b03500f2032),(25,0x1fc0f205e),(27,0xd086742c815409a03801a807c02d8154070035),(28,0x59005a024),(29,0x15402d815406a01d),(30,0x7e835416a039),(31,0x1fe0db),(37,0x7f83f41c00d505d02d00f2038),(38,0x1fe05a),(40,0x59809e049),(41,0xe006a83341920b604c01e40b6038),(42,0x1d20a8),(43,0x59009a049),(44,0x5800c205b029812403a019),(45,0x1700b505680d806b030816c0a804802280b8058022),(46,0xb201b004e023),(47,0x3fc1fa0d606a82f416a098),(51,0x5901d4044),(52,0x7503200f2061),(54,0xe003f81e40b6038),(56,0xd0814806a023),(60,0x5e40a4032),(61,0x7f83f41d80eb06b82dc16a0ae),(62,0x2c806f02600c403c01c),(65,0x1ae0c905d02d012a05a),(66,0x7f03801ac0ba04c01e40b6038),(67,0x2c80d505b82d4132094),(68,0x3fc1fa0d5066832017a0b605a82640f2038),(69,0x6200de01e),(72,0x2e016603c81b80c204901c00b003c01c),(73,0x5d01e40a4037),(74,0xff07e83801ae0d506682f416e0b503c816c070034),(75,0x1dc0ec075833814609e),(76,0xff05e02ec1640af),(78,0x3c81ac088038),(79,0x7f03f41c00d5066832416a05a),(83,0x1e40d806102f015c0a804e0240108044017),(84,0x7f83f41d80eb06b82dc16a0af),(85,0xba051827013605b),(86,0xe305f02e016e096),(88,0x1a102a80e006a023),(91,0x3c8148070032),(92,0x5702a014e0a5),(93,0xce8148076023),(95,0x1e40a4032),(99,0x5980fe026),(105,0x5980fe046),(106,0x1fc0fd07003541900b5),(107,0x6740a4032),(109,0x3bc1d409f),(112,0xe006b01e40b6016),(113,0x1fe0e006b02d8130079),(114,0x3c81b8070026),(118,0x1d20c8),(121,0x7f03f41c00bc),(123,0x5f80fe05e),(124,0x4041fc0e0),(127,0xfe07e83801760b5),(129,0x78),(131,0x178),(132,0x1b00d705b0278130095),(133,0x2d8130039),(139,0xb404e026012e095),(152,0x33a18502a8108076022),(153,0xb201b005a029),(154,0xb201ac06a02d),(163,0xab016c0ae04f),(172,0x5f80fe03e),(173,0x1e40dc046),(177,0xb301b80ae049),(178,0xbf01fc0b6057),(183,0xb805980d804f),(188,0xb605400d4066025),(190,0x59806e02f),(192,0x7902f015c0a4049),(193,0x1fc06f),(201,0xbf01fc0c205b),(203,0xd0816c0ae032),(214,0xaa05302600b004401c),(230,0x352167),(232,0x1e40d6024),(235,0x6b835419e0c9),(251,0x7f83a81760b7057028813a09b),(254,0xb20154092024),(264,0x5fc0a4032),(267,0x6a40d802f),(268,0xae047017008803c012),(270,0x59805e023),(279,0x5e40fe05e),(290,0x5900d6044),(291,0x7f83a813e09b),(303,0xb501fc0d604a),(311,0xb203601aa06c),(313,0x3f81de09f),(314,0xb201ac0aa049),(315,0xb203200d6055),(317,0xff07e03e01c00be),(324,0x1e40d8044),(338,0xb501b80d604a),(339,0x3801ac05f),(348,0x16a03601ac09e04a),(349,0x7902b8154070032),(352,0xc205b828813e097),(356,0xff075033817c0ae),(364,0x3a01700b60548290144088),(365,0x160030817809a045),(372,0x5e82d014a0a2),(383,0x5980d6026),(387,0xeb05f02f01760a3),(394,0x6b03500fc053),(402,0xff05b82bc146096),(405,0xeb05d82dc15e09a),(429,0x5500f205502200f006a019),(433,0xb201b00aa04d),(435,0x17c0bc05d82c815e0ad),(437,0xb201ac0aa04d),(438,0x17e07f03a81ac05b),(447,0x6840d8044),(449,0x7503081640a2),(458,0x59818e06e),(475,0x3200ae047),(491,0x1fc0fc),(515,0x3f81e40bc038),(520,0xbc83801ac07f),(598,0xb301b806e023),(617,0x59006a02d),(621,0xb805b82d404a015),(623,0x2c806c02a80d4038012),(637,0xb501b80d602a),(657,0xb201ac06a029),(1923,0xd7063030816e0a2),(1930,0x6940a4032),(1942,0x6840a4032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem readyC3 : fits4 (runProg 6 (evenMask 217) (bankC2,get4 bankC2 0) progC3).1 deltaC3 = true := by rfl
private def bankC3 : Store4 := carry4 6 sCollective deltaC3
set_option maxRecDepth 65536 in
private def progC4 : Prog := (q (q (q (q (q (q (q (w 0x24617a8c690121 0x11ea03ec09100f9 0x1f2048c2130056 0xc0608cfd0122) (q (w 0x1c14281cd0452 0x1f402c407d85ea 0x1841768c7f017e 0x19403580630026) (w 0x19442d140598242 0x2ba03ec2211b32 0x223410f8d9b1376 0x2b6c048807c8123))) (q (w 0x25b46ce89870c92 0xbd413082ed0b3a 0x18c009806500c2 0x304489804d19fa) (q (w 0xa1411480030462 0x1f600380cf06b2 0x334064807d00b1 0x37c081803d000e) (w 0x2202cc04d0eda 0x32c6d0407d9aea 0x40c01e8007019e 0x246004876d1576)))) (q (q (w 0x367a03ec09100f9 0x243b6810300fa 0x40c01e8da280fb 0x2446ba80770eda) (q (w 0x24403e40918012 0x16603e805880fb 0x484048c9470361 0x88415c833c818b) (w 0x369c6338adb1b4a 0x36a424b40eb95be 0x3d407540f58b66 0x3ae176859d12da))) (q (q (w 0x11541ac80eb0189 0x1c00180cf0462 0x184005806310aa 0x36ac29c84e91456) (w 0x37c081803d128e 0x2403b8cfd0eda 0x162005c07d009a 0x33b407140598016)) (q (w 0x38e0348064818b 0x1dc08180e30189 0x316005807d0012 0x2403b80c500b1) (w 0x2c02c805280b3 0x40c01e807d009a 0x3642005c00900ee 0x14e00480770016))))) (q (q (q (w 0x40c01e8053004d 0x36146a780090eda 0x352013c0090a62 0x14c04f4053804e) (q (w 0x166013800900ee 0x14c67680590109 0x1db4081803d004e 0x17a013c00900ee) (w 0x252029c009004e 0x9c0268d5d00a6 0x40c01e82f90016 0x33fc005c00900ee))) (q (w 0x32c013801e804f 0x8c0098007019e 0x1db401e808100c2 0x2c4ff8dad04fe) (q (w 0x7e00480770206 0x2c6d6801f0111 0x40c01e800900ee 0x30400480868013) (w 0x2c63980070006 0x20a004c03d0206 0x113c1ee400b8012 0x7e2b483df04e6)))) (q (q (w 0x15ac64e801f06d1 0x7e59183330082 0x36dc03780dd00cd 0x9e0e280811b72) (q (w 0x15201ecd3d07e1 0x36f46dd87f9007a 0x11402385fe807b 0x2114022803c808b) (w 0x19a46df800d132e 0x15246e1400d9b82 0xeac01e8ccc807b 0x371401e800c807b))) (q (q (w 0x37244668c531b8e 0x331428283ab1b96 0x10e433683cb057e 0x34013400d88fe) (w 0x373414440278012 0x1161998521007b 0x36ac6e880171b9d 0x35fc06f800900fe)) (q (w 0x2aec6e984ec808f 0x2742e540539b8e 0x5c02a805280ab 0x375433681c519da) (w 0x36e405580538012 0xdd42ff899680ab 0x37746ed8dd91bae 0xe041ed8505071a)))))) (q (q (q (q (w 0x377c02c805480b3 0x19b462988cd19da 0x27416840559baa 0x378c0e28009002e) (q (w 0x379c6f28f2c80b3 0x79464b8de90d52 0x17e17685f304ca 0x2b3c07e805f0345) (w 0x9fc6f68abb1bd6 0x1cc28a405f9bbe 0x37ba03bc06f0102 0x1f403b407d9be2))) (q (w 0x37d422c80531be6 0x1de0bc8df880a7 0x1da03ec2f91bf5 0x3b416c807f00fa) (q (w 0x37c2908b4705d2 0x37bc00180c31bfa 0x444574077802e 0x2403e807680fb) (w 0x37d442a81c7107a 0x32c0b2802280ef 0x20400b8007019e 0x20e0048ca080fb)))) (q (q (w 0x1f6004808300f9 0x1de081807d00ed 0x2da03ec0771bed 0x1c5c2e6835d024a) (q (w 0x32c00b8db70d3e 0x37fa042cdef019e 0x1dc23f8009010a 0x32c042807c810b) (w 0x2160048dfe80fb 0x1f2043c07708fe 0x246f780cf010e 0x1f4029407d8102))) (q (q (w 0x40c03b847f0012 0x17e029805e80a7 0x32c04080531c01 0x2400b8007019e) (w 0xc03b805e80ef 0x1c06783590196 0x17e0408009002e 0x166029805f00b1)) (q (w 0x378c46680591bc1 0x14c004805f1c06 0x16402a40598206 0x2403f40559c06) (w 0x17e02f8e0480bf 0x1de02c80531c11 0x2400b80771c0d 0x17a03bc0531bbe))))) (q (q (q (w 0x377c004801700ee 0x40c040805900a6 0x14c00b8054802f 0x15602a810280ab) (q (w 0x33a467b827308f9 0xf7c227856880bf 0xf7c03b805e80ef 0xccc020856b0ad2) (w 0x33b41c08ddf1b92 0x37543368c53119a 0x17c02a405f9c06 0x5e02c8053002e))) (q (w 0x112023c017008d 0x36ac2748d7f008e 0x9a00bc103002e 0x9e23f8439002e) (q (w 0x1160398e0d1c15 0x377c6f540478102 0x54c1db8be080a7 0x383a02ac157019e) (w 0x16402a40598012 0x33c065836c80ab 0x20c02c815680b3 0x8c02c805480b3)))) (q (q (w 0x17e708884480ab 0x2b2c70a84d11c25 0x32c3748ae31ac6 0x7b4278802302a6) (q (w 0xee203bc0ad020a 0x1da03ec8f71c2e 0x244c2f288c500fa 0x1dc02f40778242) (w 0x17e21c88530fea 0x2c9c1d98b4f1511 0xeac280850480ef 0xcac03e807680fb))) (q (q (w 0x141422c8bef022e 0x386c70c83ab1256 0x1dc02f40779586 0x2d1408b8b4717b2) (w 0x35bc011405f838e 0x39203bcba30afe 0x279c4558511020a 0x44492407d9c3a)) (q (w 0x1f1c041807c8107 0x2d642b4802b015a 0x1d9441e884306f6 0x2c342b4407d85d2) (w 0x20c03e40838082 0x1f403b407d90a6 0x9246b340778242 0x387c1518073000e))))))) (q (q (q (q (q (w 0x54c03e807680fb 0x4b203bc0ed0eca 0x1da043c69f02ca 0x55c06780cb010e) (q (w 0x116c71088530106 0x1de1d580811256 0x388a01ec4590079 0xf2041c7651c4a) (w 0x13a4199851d0106 0xf602c80170012 0x33da03bc03d00ed 0x20c59140839c4e))) (q (w 0x2267158e288107 0x20a044c0890a09 0x20c03b40838112 0x1de004801700b2) (q (w 0x20403e807700bd 0x37c282892b19fa 0x5c043803d0756 0x32c001814f0186) (w 0x20c0de8157019e 0x15201ec00900b2 0x14a01ec081007a 0xf4023403d807a)))) (q (q (w 0xf4013403d8206 0x353c013801e804f 0x21200fc8cd18a6 0x9c00f4027808a) (q (w 0x19b415f8cc50102 0xf4006847f0872 0x360818009002e 0x7e00b800d1b69) (w 0x384421c801f1b65 0x37d400b88551c5a 0x7c6d8401f801a 0x36ba006c017001a))) (q (q (w 0x360048017001a 0x5e0c9800d00c9 0x7e00480f31c5d 0x34612822f020d) (w 0xf60048e30804f 0x40c040801b080d 0x11a422d8853178e 0x1a8c1e183330a42)) (q (w 0x11e0048c9a808b 0x3e400480470089 0x3e47194045801a 0x33c0658db7001a) (w 0x204004801b000e 0x11e00680f91586 0x38dc078803f0169 0x14e00880a301de))))) (q (q (q (w 0x28a029c0531c69 0x15402940558022 0x156008885a80a7 0x2172029c05500a5) (q (w 0x15402940558022 0x2b0c029804680a7 0x11e00680f90102 0xf2022c0470089) (w 0xf4013403d808a 0x9c00f40278102 0x7c00b401f801a 0x24006801b1ba6))) (q (w 0x2a00bc0810206 0x2e3f882bf002e 0x3400d8411000d 0x5c00540178012) (q (w 0x2c036400b804e 0x40c004800d0036 0x2c025400b8102 0x19b41278c0a802f) (w 0x3c164401f87b6 0xf63a28366804f 0x9e0eb803d004d 0x371471c8027003d)))) (q (q (w 0x14140eb87f1009a 0x155c1d5401f99da 0x1fc440d85051672 0x9c00f402799da) (q (w 0x26cc66d899e803f 0x3392013c2a9046a 0x9a01ecc63092a 0x9e031817d007a) (w 0x1d4a014c0290085 0x206c3ff8f070052 0xa401340298eca 0x38ea013c05700d6))) (q (q (w 0xa4013402990b2 0x1a417a805109a6 0x1fc026801300ca 0xa66318d98804f) (w 0xf60b98e3d19c9 0xc7c4bf803d0469 0xf4014403d8cee 0x29c0728327043e)) (q (w 0x14445ec814705be 0x1d543e387e50ffe 0x38fc03f40298eca 0xf602681251e5a) (w 0x123a014c03d0051 0xf4033403d85b6 0xbf4695821f19e6 0x1d5402487c706ca)))))) (q (q (q (q (w 0x8a410b805a807b 0x12e4252814f08aa 0x7441448003050a 0x10e1948e4102ae) (q (w 0xd7427a80430079 0x3240dd8f2d08da 0x54c52c857f019a 0xc03880c1019e) (w 0x1fc006801b000e 0x2c02681250012 0x1c401e8028807b 0x33406482150376))) (q (w 0x29642bf812502a2 0xa602680cf02a6 0x2ce201ecd610141 0x10c01e404384d6) (q (w 0xf60728e43063e 0xf2021c2ff0bad 0x1f1c28883650086 0xd7405287550092) (w 0x51c16f819708da 0x349c0a880710afe 0xc026811d024a 0x33c0a98285039a)))) (q (q (w 0xf4014403d800e 0xf600682a68053 0x602014c03d0051 0x8c00982a7024a) (q (w 0xf6006800b009a 0xa201ec03d0205 0x1c001807f007a 0x2c00680090036) (w 0x9a014c1030046 0x32414281cd0052 0x1c00180c1019a 0x2c004800d0036))) (q (q (w 0xa4013801e804f 0x5a005c1030016 0x24006801b0016 0x2401240098206) (w 0x30c00580368017 0xc06780c102aa 0x13400481fb000e 0x23c4cc400d80fe)) (q (w 0x106a00bcbd30846 0x80c20b8327043a 0xa640e6801f8402 0x81c074872f0812) (w 0x56c05f8033050a 0x5a013c07302ae 0xa6412e8249004e 0x73406380cf0196))))) (q (q (q (w 0x260a00bc157050a 0x13ba013c6891c8a 0x138c05982eb1c8e 0x1a1c01482208053) (q (w 0xd6c27883fd0bde 0xff44af4029999e 0x138c7238e491bf2 0xa201bc10f0546) (w 0x43c15185ef006e 0x9f400180c302aa 0x392c01480268053 0x4440cd81ac804f))) (q (q (w 0xdfa014c6870e66 0x9a014c1550052 0x129425c82830052 0xa240018285017a) (w 0xa628c81fc804f 0x55c17a8029004d 0x9c00b40278042 0x14e400d807f1c9a)) (q (w 0x24012806500e6 0x7a00bc0f90102 0x13ba00fc1cd0316 0x9c057402789b6) (w 0x7a013c0c102aa 0x1024382832d004e 0x56c05f8003050a 0x18404681570066)))) (q (q (w 0x2d3c5958e4e803f 0xfa47298e50804f 0x9e01480268053 0x7e0398027003d) (q (w 0xd472a87e51a11 0x9c00f4027932e 0x9e1768210803f 0x23403080270a29) (w 0x35a423740278a9a 0xcc0134033932e 0x396472b833300e6 0x2401280630216))) (q (q (w 0x9c00f40278032 0x41401280810032 0x336450e84e4803f 0x9e0468e5d1cb6) (w 0x249c24c802700d5 0xaa46cc8362804f 0x9a019c235067a 0x78c4b38e5f0066)) (q (w 0x8ec204801c804f 0xcc013403398d6 0x1846b880f70492 0xce2118998804f) (w 0x3984124819f083a 0xe2c2258096806b 0x39941d98e6307b6 0x399c72a837907c6)))))))) (q (q (q (q (q (q (w 0x155c4cb8e6919ee 0xdc01a40379cd2 0x1c06780cb037a 0x94401a8026806b) (q (w 0x15dc2178e6a804f 0x17bc06c831b00ba 0xd62508e6d09a6 0x34c0638035004d) (w 0x3cb2013c5b900e6 0xd4063403597a6 0x18401b808d0492 0xc03181830be6))) (q (w 0x33c0658285039a 0x4c420c4035800e 0x62c01b840c806f 0x12e473780cf082a) (q (w 0x23740038e4d013a 0x46473880d8806f 0xda01ec0070006 0x6403f8061007a) (w 0x9457682d10af6 0x39ca01bc21509ce 0x364003825f09f6 0x37c422a822906d6)))) (q (q (w 0x1bc0d0822b01ba 0x237404e8e768087 0x394c0228e74808b 0x35c4027812103c6) (q (w 0x854273851509b2 0x1840228042808b 0x9457682d10af6 0xda021c21509ce) (w 0xde08180810086 0xa021c45509f5 0x1840ab8e790086 0xb4414b8e7b0062))) (q (q (w 0x39f427d40438012 0x136414b897d083a 0x32c09a8045899a 0x30422a80710452) (w 0x2340018285019e 0x3a147414047800e 0x12e0258e808097 0x39fa025c04b1239)) (q (w 0xc6c0b782170096 0x148c190809d08a6 0xa140e6822908aa 0x1c00180c109a6) (w 0x1fc02580468097 0x11e16880730032 0x115411480cb0089 0xa1406784a50972))))) (q (q (q (w 0x64003803d0006 0x12e7438127007b 0x11a025c04b0995 0x11e0de81030096) (q (w 0x14e2068e8b1d11 0x14a02ac2230401 0x34c0b784bb00aa 0x8a40e6801507fe) (w 0x55c00182850182 0x41429740158996 0x37c406c80070a36 0x14e26c806f01ba))) (q (w 0x364003851b10ed 0x196c44280dd1be2 0x4842a7802916a2 0xa63b683e90012) (q (w 0x1db41f4802900a5 0x2401480148053 0x40c527821509ce 0xf4096401580e6) (w 0x1bc02240298b66 0x36201ec8850802 0x3746f88f151d1a 0x1294029803c80a7)))) (q (q (w 0x3a405f81d112ca 0xf601282d100fe 0xa6040803d0051 0x15ec0de80290205) (q (w 0x2d4427d40298012 0x115401e854e807b 0x48401e8002807b 0x2bb41688e7b02ae) (w 0xa201ec1030102 0xa400a4029807a 0x139c0288e5e802b 0x35c414281cd0053))) (q (q (w 0x78c0ab80cf0196 0xf4747403d80c2 0x366421583fe807b 0x3a4c19e8e910d02) (w 0x14e19184a680a3 0x14e12b80530469 0x19fc571805300a1 0xc0aa80e91ae6)) (q (w 0x35c401082850452 0x1460ab80cf0196 0x1cc0cf80510079 0xf60308d7103c6) (w 0x10744cc8423018d 0xfe42048e9480a3 0x14e0298e4c80a7 0x1cc0cf805300a1)))))) (q (q (q (q (w 0x1462dc8e970032 0x67c0b180291d31 0x18c5e88acd00e6 0x8a400181550182) (q (w 0x33c0658285039a 0x24012802102ae 0x33c06581588053 0x14c014405382ae) (w 0x6f401480508053 0x32c14281cd0506 0x240128157019e 0xf2014c0530242))) (q (w 0x7ec01080530052 0xc0aa80c109ce 0x33c06582850452 0x4c004802502ae) (q (w 0xc06082768043 0xa4005402982ae 0x40c01482d08053 0x8601480208053) (w 0x40a010c0210101 0x8400a40218042 0x5402340158af6 0x56040857b0012)))) (q (q (w 0x20408180150085 0x5401480368053 0xd200ac0210012 0x2040048025002a) (q (w 0x20401480268053 0x8a40e680cb004a 0xc14280cf0182 0x293c2738009000e) (w 0xcb401840278a7a 0x35c474d801d0432 0x73406581530176 0x3a40ab8285019e))) (q (q (w 0x1cc012802300c2 0xd7415d40298012 0xc401940319d3a 0xc607482491d36) (w 0x7611d82e10039 0x1fc072801d0061 0x155c74f401d8032 0xc400e40318a9a)) (q (w 0x32c0a9807315c6 0x55c14280cf039a 0x5400480250046 0x74081401d837a) (w 0x40c00e8028803b 0x74013401d8102 0x7a013c021002a 0x293c10a8009004e))))) (q (q (q (w 0x8400a801d0a7a 0x5400b40158206 0x8d410280be802f 0x35c41248e7915ba) (q (w 0x115406584fb1a0a 0x3a840ab8003019e 0x19457682d100c2 0x11200ec081004a) (w 0x8a400184550162 0x129406780cb050a 0x20403f82d103a2 0x6c0de80070036))) (q (q (w 0x7e0de80810096 0x3fa010cea30af6 0x9c00f4027802a 0x7e00a800909d2) (w 0x5407c801f0041 0x7c00e401f8012 0x560818009002a 0x560818015002d)) (q (w 0x3600d80150019 0xa00bcf2d1d49 0x23c0268009002e 0x118a00bcea700c2) (w 0x2e5401583950b2e 0x1e200dc091005a 0x6a00ec007062a 0x2b0a00dc581003a)))) (q (q (w 0x7400d401d928e 0x6e0038285039a 0x33c1ac8eab1d51 0x7600e867a803b) (q (w 0x7200fc1cd0729 0x1a00fc285003e 0x8400f40219d3a 0x23405b401f8cf6) (w 0x1604010801e8043 0x13d472084de803f 0x84796402186ba 0x55400e808d0076))) (q (q (w 0x208c00380030182 0x640268009001e 0x228444f401d80fe 0x13242a28eac804f) (w 0x344401480268053 0x3acc2a38eb11d5e 0x155c19980750a5a 0x2a403d40278a6e)) (q (w 0x1a5c01480268053 0x28f475a8166804f 0xa9c01180e10296 0x3ae475b80b88053) (w 0x71c2bf8ebb0c26 0x5540a9819d025e 0x1eec0278003019e 0x295c01883168063))))))) (q (q (q (q (q (w 0x3c40a540319d6a 0x3c401980308067 0x32406781530346 0xc0aa8113019a) (q (w 0xc40144031811a 0x3af2014c5b91292 0xc47284031807e 0x54004876d0eaa) (w 0xc40144031809e 0x3240678153029e 0xc0aa8113019a 0xa9475f402982ae))) (q (w 0xb4405f8275048a 0x8a405d8ec107fe 0x33c060815508aa 0x2340ab8003050a) (q (w 0x2534015804d004a 0x139c0048ec300c2 0x14e400a8dab09d2 0xa2019c015128e) (w 0x24c03140298066 0x1340048025011a 0x286c4af4035802a 0x133c50e8112806f)))) (q (q (w 0x1ea401e8036807b 0xde2bf806b030a 0xda01ec6071d89 0x181c01c8463007a) (q (w 0x26423d83b30242 0x5240be899c806f 0x8c13f814b127e 0x2340318d93054e) (w 0x33c0a98285039a 0x55c06680c91496 0x1340048c288073 0xe201ec0150066))) (q (q (w 0x71c03a8105007a 0x19400a804d1d8e 0xfa43b6800b0066 0x41401c80368073) (w 0xd6468680750a36 0x33c0e380c102aa 0x55c7648ec70006 0x3b2c03280630026)) (q (w 0x134005808d007a 0x2eb2009cb030066 0x1d2c43383070ffe 0xfa401b8012806f) (w 0x3aea009c0150eda 0xdc0354037838e 0x257a01bc1130a36 0xe60888113143a))))) (q (q (q (w 0x3641968039006d 0x3cb405d84a119b2 0x3b3201bc0c102aa 0x196c09f8ab1155e) (q (w 0xcb43d680d708a6 0xe406740399e5a 0xe401b40398006 0xb4c0468003019e) (w 0x940ab857b00c2 0x2400a82d1009a 0x197c05f40378062 0x1cbc7964039811a))) (q (w 0x10c76740438f56 0x3b4408980a519b2 0x1db46868877038e 0x74428d81551d82) (q (w 0xc06082450316 0x23405f846d02ae 0x2400a804d0016 0x10e16880610066) (w 0x13400580430071 0xe401b4039802a 0x4e01b8012806f 0xa2009c0130069)))) (q (q (w 0x23401e80370026 0xa60058015009a 0xa201ac03300c9 0xa40134029806a) (q (w 0xc0aa8113038e 0xf4005808d02ae 0xcc00a8037009a 0x40c0098031009e) (w 0xb4005801c8017 0x4e0488121128e 0x7601d80d70041 0x8633d835d016d))) (q (q (w 0x3040aa80210039 0x640038003019e 0x1343878009062a 0x76005801500fe) (w 0x4e00a801d0025 0x4840158013003d 0x2400e8091005a 0x1fc00c8947009a)) (q (w 0x6a009c00b002a 0x251c38780090026 0x2600580150032 0x2c03f8009002d) (w 0x2c00c8007002a 0x2400640098206 0x39c004c1030016 0x1fc005802e8017)))))) (q (q (q (q (w 0x40c0068024801b 0x1fc0068004801b 0x3600483d6800b 0x24073800d0009) (q (w 0xbe4002c1030032 0x600980008027 0x200aced30265 0x60de80d1002a) (w 0x1f9a00ac0090c01 0x1ffc76a8bcb002a 0x5e6858004802b 0x302416880170029))) (q (w 0x170c06c8ed6802b 0x6606081ef0b6a 0xc0f780190029 0x13c026810502ae) (q (w 0x3b6200ac00d0216 0x33fc005800d009a 0x66002800b0752 0x7bc0068edb0099) (w 0x6200dc1570006 0x5200cc00b0036 0x3b7402640158032 0x349419e401d801a)))) (q (q (w 0x85c00f8022803f 0x73411483a902de 0x7e0678153050a 0x8642a83a904dd) (q (w 0x3040268021003d 0x20bc110800300d6 0x33fc002401f80c2 0x7e010801e8043) (w 0x2c0068edf0099 0x3b84010801e8043 0xc0f784791dc6 0x1e006804d000e))) (q (q (w 0x1e00580070039 0x1400580070029 0x2003c00b0036 0xf4c7708ee3000e) (w 0x7bc6a883a91dca 0x640ab80030182 0x7bc0098ee68003 0xc66b82ab02aa)) (q (w 0x6f40ab8ee91d92 0x1014046809b000e 0x55c00181ef0136 0x3bac2d94015804a) (w 0x195406b81251dda 0x4c735401b9472 0x6e009801a8027 0x3b4c1e983fb01b1))))) (q (q (q (w 0x36400e801a803b 0x7bc22a8ee31dc2 0x3b9400180cf0182 0x2d2a00dc10b1bde) (q (w 0xe2c3af838308d2 0x7e3e3832517c6 0xdd43aa803f1ddd 0xe0c0fb8b4a8043) (w 0x8e69e8af9048e 0x1f1c02483650c1d 0x8a012c7650eaa 0x1d9401f87c7004a))) (q (q (w 0x8c77840238eaa 0x8e3b2803f0eaa 0x7a010c0230041 0xfc01183bb0042) (w 0x6a00fc7550eca 0x3bcc045401b803e 0x860bf84ad069e 0x49403180210219)) (q (w 0x4c1548a3901ae 0xd6400c80d9003a 0x1347728ee31dc2 0x33c14281cd03de) (w 0x37bc00180c10216 0xb0458140038032 0x1d542ae860d08f6 0x1041b44013802e)))) (q (q (w 0xc041c78d3d161a 0x5c0094017800a 0x5e2a380048027 0x12009c0170025) (q (w 0x5c009401787d2 0x1c00980028027 0x1d32001c3a905f6 0x4c084401381b6) (w 0x2b4403288551bea 0x7c085804d1dca 0x12009c019000e 0x9ea002cdf51796))) (q (q (w 0x165400780090022 0x2400883ce801f 0x26004800e8013 0x1242ae80090009) (w 0x4a002c007002e 0x161d4800d000a 0xe00680050005 0x6400380030035)) (q (w 0x13400283a905f6 0xc00a4003801a 0x2001c00d009a 0x2c006804d0006) (w 0x206 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem readyC4 : (runProg 6 (evenMask 217) (bankC3,get4 bankC3 0) progC4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
open OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h50 h52 h58 h59 h61 h64 h96 h105 h110 h111 h114 h115 h120 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u51 := (R (R (R Z4096 u32 32) u96 96) u115 115)
  have u56 := (R (R (R Z4098 u32 32) u96 96) u120 120)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have rootGroup0 := cCons (R Z1502 u32 32) (cCons Z3602 (cCons (R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8) (cCons Z3376 (cCons Z3823 (cCons (R (R (R Z3179 u58 58) u61 61) u64 64) (cCons Z2332 (cCons (R u56 (R u50 Z2764 50) 56) (cCons Z3874 (cCons Z3875 (cCons (R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72) (cCons Z1575 (cCons Z1576 (cCons Z4160 (cCons (R u56 (R u50 Z2754 50) 56) (cCons (R (R (R Z3258 u111 111) u123 123) u125 125) (cCons (R u71 Z1156 71) (cCons (R u71 Z2003 71) (cCons (R u71 Z729 71) (cCons (R (R (R Z3260 u111 111) u123 123) u125 125) (cCons (R (R (R Z2217 u105 105) u111 111) u123 123) (cCons Z2255 (cCons Z3296 (cCons (R (R Z786 u72 72) u96 96) (cNil f))))))))))))))))))))))))
  have rootGroup1 := cCons Z2268 (cCons (R (R (R Z2326 u110 110) u111 111) u125 125) (cCons Z622 (cCons (R (R Z2482 u110 110) u111 111) (cCons (R (R Z2485 u110 110) u111 111) (cCons (R (R (R Z3205 u110 110) u122 122) u125 125) (cCons (R u70 Z1941 70) (cCons (R u70 Z1947 70) (cCons (R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72) (cCons Z1516 (cCons Z1517 (cCons (R (R (R Z3207 u110 110) u122 122) u125 125) (cCons Z3302 (cCons (R (R (R Z2222 u105 105) u111 111) u123 123) (cCons Z516 (cCons (R (R (R (R Z2323 u105 105) u110 110) u111 111) u125 125) (cCons Z1895 (cCons (R Z521 u67 67) (cCons (R u71 Z723 71) (cCons (R u65 Z405 65) (cCons Z2259 (cCons (R (R Z1744 u66 66) u114 114) (cCons (R u70 Z1938 70) (cCons (R u65 Z1673 65) (cNil f))))))))))))))))))))))))
  have rootGroup2 := cCons (R (R Z2061 u72 72) u120 120) (cCons (R u70 Z1935 70) (cCons (R u71 Z1988 71) (cCons (R (R (R Z188 u66 66) u67 67) u72 72) (cCons Z1417 (cCons Z1416 (cCons (R (R Z2193 u44 44) u59 59) (cCons (R u57 Z2067 57) (cCons Z2388 (cCons Z3719 (cCons Z3861 (cCons (R (R Z4064 u32 32) u96 96) (cCons (R (R (R Z3233 u59 59) u61 61) u64 64) (cCons Z1547 (cCons Z1526 (cCons Z1525 (cCons (R Z469 u66 66) (cCons (R u70 Z664 70) (cCons (R u65 Z399 65) (cCons (R Z1291 u58 58) (cCons Z1488 (cCons (R u57 Z1223 57) (cCons (R u50 Z860 50) (cCons Z3566 (cNil f))))))))))))))))))))))))
  have rootGroup3 := cCons Z3876 (cCons (R (R (R Z3181 u58 58) u61 61) u64 64) (cCons Z4139 (cCons Z4146 (cCons Z4047 (cCons Z4031 (cCons (R (R Z3101 u122 122) u123 123) (cCons Z1411 (cCons Z2265 (cCons Z4166 (cCons Z4076 (cCons Z1389 (cCons Z1390 (cCons Z1377 (cCons Z4122 (cCons Z3873 (cCons Z3880 (cCons Z3881 (cCons Z2335 (cCons (R (R (R Z3234 u59 59) u61 61) u64 64) (cCons Z4115 (cCons Z4124 (cCons Z2394 (cCons Z4132 (cNil f))))))))))))))))))))))))
  have rootGroup4 := cCons Z4123 (cCons Z2385 (cCons Z2383 (cCons Z4131 (cCons Z4024 (cCons Z4144 (cCons Z4069 (cCons Z4114 (cCons Z2341 (cCons Z4023 (cCons Z4068 (cCons Z4137 (cCons (R (R Z4093 u32 32) u96 96) (cCons Z3879 (cCons Z3570 (cCons Z3339 (cCons (R (R Z4100 u32 32) u96 96) (cCons (R u70 Z667 70) (cCons (R u70 Z1103 70) (cCons (R (R (R (R Z2325 u105 105) u110 110) u111 111) u125 125) (cCons Z3858 (cCons Z3833 (cCons (R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64) (cCons Z3776 (cNil f))))))))))))))))))))))))
  have rootGroup5 := cCons Z3564 (cCons Z3737 (cCons Z3710 (cCons (R (R Z2140 u44 44) u58 58) (cCons (R Z2299 u61 61) (cCons (R u6 Z644 6) (cCons (R u6 Z635 6) (cCons (R (R Z760 u8 8) u32 32) (cCons Z3472 (cCons (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) (cCons Z3386 (cCons (R (R (R Z3232 u59 59) u61 61) u64 64) (cCons (R u7 Z1968 7) (cCons (R u7 Z1967 7) (cCons (R (R Z2458 u44 44) u64 64) (cCons (R (R Z2456 u44 44) u64 64) (cCons Z2330 (cCons (R u57 Z2070 57) (cCons (R Z1292 u58 58) (cCons Z1431 (cCons Z3733 (cCons Z3715 (cCons Z3707 (cCons Z437 (cNil f))))))))))))))))))))))))
  have rootGroup6 := cCons Z1550 (cCons Z1549 (cCons Z3762 (cCons Z3763 (cCons Z4020 (cCons (R (R Z2138 u44 44) u58 58) (cCons (R u50 Z1707 50) (cCons Z3708 (cCons Z3759 (cCons Z3569 (cCons Z3713 (cCons (R Z1293 u58 58) (cCons Z2257 (cCons (R (R Z4077 u32 32) u96 96) (cCons (R (R Z4019 u32 32) u96 96) (cCons Z1375 (cCons (R (R Z4091 u32 32) u96 96) (cCons Z1428 (cCons (R (R Z4099 u32 32) u96 96) (cCons Z4021 (cCons (R (R Z3206 u122 122) u125 125) (cCons Z2753 (cCons Z3778 (cCons Z4053 (cNil f))))))))))))))))))))))))
  have rootGroup7 := cCons Z4054 (cCons Z4055 (cCons (R (R Z4094 u32 32) u96 96) (cCons Z4113 (cCons Z3375 (cCons (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) (cCons Z3321 (cCons Z3854 (cCons Z3735 (cCons Z3716 (cCons (R Z495 u3 3) (cCons Z3469 (cCons Z3866 (cCons Z3422 (cCons Z599 (cCons Z590 (cCons (R u7 Z691 7) (cCons Z1379 (cCons Z1391 (cCons Z3739 (cCons Z3722 (cCons Z3758 (cCons Z1486 (cCons (R u6 Z1909 6) (cNil f))))))))))))))))))))))))
  have rootGroup8 := cCons (R Z2297 u61 61) (cCons Z3384 (cCons Z3868 (cCons Z3319 (cCons (R (R Z2191 u44 44) u59 59) (cCons Z3835 (cCons Z3718 (cCons (R Z601 u5 5) (cCons Z3443 (cCons (R u7 Z1130 7) (cCons (R u7 Z1974 7) (cCons (R u7 Z694 7) (cCons Z3885 (cCons Z3445 (cCons (R u57 Z1225 57) (cCons (R (R Z4101 u32 32) u96 96) (cCons (R Z443 u2 2) (cCons (R u1 Z370 1) (cCons (R Z1294 u58 58) (cCons Z3372 (cCons Z2331 (cCons Z2333 (cCons Z3417 (cCons Z3382 (cNil f))))))))))))))))))))))))
  have rootGroup9 := cCons (R u7 Z1977 7) (cCons (R u7 Z703 7) (cCons Z3882 (cCons Z3563 (cCons Z1481 (cCons Z3859 (cCons (R (R Z4035 u32 32) u96 96) (cCons (R u1 Z373 1) (cCons Z3415 (cCons (R u6 Z1067 6) (cCons Z2343 (cCons (R (R (R Z3180 u58 58) u61 61) u64 64) (cCons Z1500 (cCons Z2345 (cCons (R Z1450 u61 61) (cCons (R Z1451 u61 61) (cCons Z3591 (cCons Z3883 (cCons Z4022 (cCons Z2252 (cCons Z4029 (cCons Z4129 (cCons (R (R (R Z2219 u105 105) u111 111) u123 123) (cCons Z510 (cNil f))))))))))))))))))))))))
  have rootGroup10 := cCons Z2253 (cCons Z4074 (cCons (R u6 Z638 6) (cCons Z3589 (cCons (R Z602 u5 5) (cCons (R u7 Z1126 7) (cCons Z424 (cCons Z3446 (cCons Z856 (cCons Z3593 (cCons Z3373 (cCons Z2392 (cCons Z2390 (cCons Z2276 (cCons (R u56 Z2814 56) (cCons (R u50 Z2771 50) (cCons (R Z1453 u61 61) (cCons Z580 (cCons (R u57 Z2074 57) (cCons (R u57 Z2072 57) (cCons (R u1 Z798 1) (cCons Z440 (cCons Z431 (cCons (R u50 Z854 50) (cNil f))))))))))))))))))))))))
  have rootGroup11 := cCons (R Z1400 u32 32) (cCons Z3581 (cCons Z3052 (cCons Z1698 (cCons (R u50 Z863 50) (cCons Z1487 (cCons (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) (cCons Z4045 (cCons Z4040 (cCons Z847 (cCons Z3878 (cCons (R Z1345 u59 59) (cCons Z474 (cCons (R (R Z4092 u32 32) u96 96) (cCons Z2135 (cCons (R (R Z1825 u44 44) u52 52) (cCons (R (R (R Z3209 u110 110) u122 122) u125 125) (cCons Z962 (cCons Z968 (cCons (R (R u56 (R Z2880 u52 52) 56) u64 64) (cCons (R (R u56 (R Z2884 u52 52) 56) u64 64) (cCons (R u56 Z2028 56) (cCons (R (R Z4090 u32 32) u96 96) (cCons (R u7 Z688 7) (cNil f))))))))))))))))))))))))
  have rootGroup12 := cCons (R (R Z2460 u44 44) u64 64) (cCons Z2016 (cCons Z3470 (cCons (R u56 Z1170 56) (cCons Z2340 (cCons Z2342 (cCons Z3353 (cCons Z3317 (cCons (R u56 Z2025 56) (cCons (R u56 (R u50 Z2765 50) 56) (cCons Z3510 (cCons Z3829 (cCons Z3830 (cCons (R Z2459 u64 64) (cCons (R u56 Z2019 56) (cCons Z3654 (cCons Z3575 (cCons (R (R Z2461 u44 44) u64 64) (cCons Z3578 (cCons Z3574 (cCons (R u56 Z2815 56) (cCons Z161 (cCons Z1704 (cCons Z3653 (cNil f))))))))))))))))))))))))
  have rootGroup13 := cCons Z752 (cCons (R u56 Z1176 56) (cCons Z3828 (cCons Z3760 (cCons Z433 (cCons Z3231 (cCons (R (R u56 (R Z2885 u52 52) 56) u64 64) (cCons (R Z977 u52 52) (cCons Z3509 (cCons (R u6 Z1073 6) (cCons (R Z1344 u59 59) (cCons (R u57 Z1229 57) (cCons Z421 (cCons Z579 (cCons Z739 (cCons (R (R (R Z190 u66 66) u67 67) u72 72) (cCons (R (R (R Z2168 u105 105) u110 110) u122 122) (cCons Z1693 (cCons (R Z3313 u96 96) (cCons Z3158 (cCons Z3863 (cCons (R u57 Z2076 57) (cCons Z2022 (cCons (R (R Z1824 u44 44) u52 52) (cNil f))))))))))))))))))))))))
  have rootGroup14 := cCons (R Z1370 u123 123) (cCons Z935 (cCons (R Z1427 u96 96) (cCons (R u121 Z1257 121) (cCons (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) (cCons Z519 (cCons Z1774 (cCons Z1777 (cCons Z2251 (cCons Z3656 (cCons (R (R (R u50 Z2567 50) u52 52) u58 58) (cCons (R u6 Z1925 6) (cCons (R Z468 u66 66) (cCons Z527 (cCons (R (R Z1820 u44 44) u52 52) (cCons (R u6 Z1923 6) (cCons (R u6 Z651 6) (cCons Z2264 (cCons Z2787 (cCons Z2788 (cCons (R Z1901 u69 69) (cCons (R u71 Z312 71) (cCons (R Z627 u69 69) (cCons (R (R (R Z2166 u105 105) u110 110) u122 122) (cNil f))))))))))))))))))))))))
  have rootGroup15 := cCons (R (R (R Z2164 u105 105) u110 110) u122 122) (cCons Z3860 (cCons Z3862 (cCons (R Z973 u52 52) (cCons (R u7 Z1129 7) (cCons (R u7 Z1120 7) (cCons Z3512 (cCons Z425 (cCons Z434 (cCons Z4066 (cCons Z4033 (cCons Z4087 (cCons (R u1 Z795 1) (cCons (R Z496 u3 3) (cCons Z3385 (cCons Z3425 (cCons Z3572 (cCons Z4048 (cCons Z1384 (cCons Z4032 (cCons Z4037 (cCons Z4120 (cCons Z2258 (cCons (R u65 Z1679 65) (cNil f))))))))))))))))))))))))
  have rootGroup16 := cCons Z656 (cCons Z3454 (cCons Z574 (cCons (R Z472 u66 66) (cCons (R u121 Z1258 121) (cCons (R Z1371 u123 123) (cCons Z633 (cCons Z1534 (cCons Z2086 (cCons Z3699 (cCons Z3519 (cCons Z1746 (cCons Z4039 (cCons Z451 (cCons Z460 (cCons Z4015 (cCons Z4038 (cCons (R u1 Z15 1) (cCons (R Z1027 u5 5) (cCons (R u56 Z2808 56) (cCons Z3413 (cCons (R Z1454 u61 61) (cCons Z2117 (cCons Z2354 (cNil f))))))))))))))))))))))))
  have rootGroup17 := cCons Z3749 (cCons Z3380 (cCons Z3613 (cCons Z2263 (cCons Z3884 (cCons (R (R u56 (R Z2881 u52 52) 56) u64 64) (cCons (R (R Z3102 u122 122) u123 123) (cCons (R (R Z4097 u32 32) u96 96) (cCons (R Z1319 u122 122) (cCons (R u121 Z1246 121) (cCons (R (R Z894 u66 66) u114 114) (cCons (R u70 Z1100 70) (cCons (R Z1318 u122 122) (cCons (R u65 Z828 65) (cCons (R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125) (cCons Z1405 (cCons Z484 (cCons Z4079 (cCons Z4080 (cCons (R Z1374 u123 123) (cCons Z556 (cCons (R u70 Z676 70) (cCons (R u121 Z1255 121) (cCons (R (R Z1742 u66 66) u114 114) (cNil f))))))))))))))))))))))))
  have rootGroup18 := cCons Z1460 (cCons Z625 (cCons (R u65 Z1676 65) (cCons Z1466 (cCons Z1839 (cCons (R u65 Z33 65) (cCons Z1880 (cCons (R u65 Z31 65) (cCons (R u70 Z278 70) (cCons (R Z2748 u125 125) (cCons (R u71 Z1150 71) (cCons (R u121 Z2532 121) (cCons (R u71 Z726 71) (cCons Z1037 (cCons Z1216 (cCons Z578 (cCons (R (R Z4050 u32 32) u96 96) (cCons Z2738 (cCons (R u71 Z714 71) (cCons Z1841 (cCons Z1886 (cCons (R (R Z2483 u110 110) u111 111) (cCons Z1837 (cCons Z457 (cNil f))))))))))))))))))))))))
  have rootGroup19 := cCons (R u121 Z1251 121) (cCons (R u121 Z1261 121) (cCons (R u121 Z1260 121) (cCons (R u71 Z1155 71) (cCons Z616 (cCons Z1513 (cCons Z1512 (cCons Z3780 (cCons (R u7 Z706 7) (cCons Z3390 (cCons Z3826 (cCons Z3546 (cCons (R (R Z1184 u8 8) u32 32) (cCons (R u71 Z2000 71) (cCons (R (R (R Z3263 u111 111) u123 123) u125 125) (cCons Z3291 (cCons (R Z1581 u96 96) (cCons (R u71 Z313 71) (cCons Z3803 (cCons (R (R Z2801 u114 114) u120 120) (cCons (R u70 Z279 70) (cCons (R (R Z2800 u114 114) u120 120) (cCons Z2260 (cCons Z3437 (cNil f))))))))))))))))))))))))
  have rootGroup20 := cCons Z1852 (cCons Z3696 (cCons Z3551 (cCons (R Z2033 u8 8) (cCons Z3378 (cCons Z3756 (cCons Z3663 (cCons (R u7 Z1118 7) (cCons (R Z1874 u5 5) (cCons (R u1 Z1647 1) (cCons (R u121 Z1252 121) (cCons (R Z1317 u122 122) (cCons Z1514 (cCons (R Z1476 u125 125) (cCons (R u121 Z1249 121) (cCons Z3806 (cCons Z1415 (cCons Z840 (cCons Z925 (cCons Z2256 (cCons Z1892 (cCons Z4049 (cCons Z4063 (cCons (R u57 Z1220 57) (cNil f))))))))))))))))))))))))
  have rootGroup21 := cCons Z2846 (cCons Z2261 (cCons Z3661 (cCons (R u50 Z2758 50) (cCons (R Z1687 u105 105) (cCons (R u121 Z2531 121) (cCons Z466 (cCons Z3827 (cCons Z1403 (cCons (R Z1372 u123 123) (cCons (R Z1531 u96 96) (cCons (R u65 Z396 65) (cCons (R Z1348 u59 59) (cCons Z4082 (cCons Z4088 (cCons Z3610 (cCons Z1579 (cCons (R (R Z3259 u123 123) u125 125) (cCons Z2847 (cCons Z1578 (cCons Z3712 (cCons (R (R Z2141 u44 44) u58 58) (cCons (R Z1528 u96 96) (cCons (R u70 Z673 70) (cNil f))))))))))))))))))))))))
  have rootGroup22 := cCons (R (R Z3100 u122 122) u123 123) (cCons (R (R Z2060 u72 72) u120 120) (cCons Z2266 (cCons (R (R Z2484 u110 110) u111 111) (cCons (R u50 Z1710 50) (cCons (R u7 Z704 7) (cCons Z2334 (cCons Z2404 (cCons Z3754 (cCons Z2262 (cCons (R u7 Z1978 7) (cCons (R (R Z763 u8 8) u32 32) (cCons (R u7 Z695 7) (cCons (R Z553 u44 44) (cCons (R u56 Z2023 56) (cCons (R Z552 u44 44) (cCons Z2250 (cCons Z2188 (cCons (R u6 Z1924 6) (cCons Z2399 (cCons Z2401 (cCons (R u7 Z1976 7) (cCons Z2435 (cCons (R u6 Z1920 6) (cNil f))))))))))))))))))))))))
  have rootGroup23 := cCons (R (R Z2194 u44 44) u59 59) (cCons (R (R Z2802 u114 114) u120 120) (cCons Z926 (cCons Z4142 (cCons Z4118 (cCons (R Z1480 u125 125) (cCons Z1045 (cCons (R Z2752 u125 125) (cCons Z1048 (cCons (R u71 Z311 71) (cCons Z1573 (cCons (R (R Z3099 u122 122) u123 123) (cCons Z2693 (cCons Z1572 (cCons Z1571 (cCons (R u70 Z277 70) (cCons Z1410 (cCons (R Z3103 u123 123) (cCons Z2269 (cCons Z1421 (cCons (R u65 Z824 65) (cCons (R u70 Z1089 70) (cCons (R Z1477 u125 125) (cCons Z1883 (cNil f))))))))))))))))))))))))
  have rootGroup24 := cCons Z3801 (cCons Z4105 (cCons Z4102 (cCons (R Z526 u67 67) (cCons (R u70 Z1091 70) (cCons Z1889 (cCons Z929 (cCons Z463 (cCons Z1499 (cCons (R u70 Z1093 70) (cCons (R Z2747 u125 125) (cCons Z1378 (cCons Z1002 (cCons (R u71 Z1144 71) (cCons (R u71 Z1153 71) (cCons (R u56 Z2767 56) (cCons Z1490 (cCons Z746 (cCons (R Z522 u67 67) (cCons (R Z1529 u96 96) (cCons (R Z1530 u96 96) (cCons Z3293 (cCons Z564 (cCons (R u70 Z661 70) (cNil f))))))))))))))))))))))))
  have rootGroup25 := cCons Z1850 (cCons (R u71 Z1997 71) (cCons Z2042 (cCons (R Z1320 u122 122) (cCons (R u70 Z1102 70) (cCons (R u65 Z411 65) (cCons (R (R Z3316 u96 96) u120 120) (cCons Z3517 (cCons (R Z1426 u96 96) (cCons (R Z1423 u96 96) (cCons Z1385 (cCons (R (R Z2167 u105 105) u122 122) (cCons Z619 (cCons Z4034 (cCons (R (R Z2805 u114 114) u120 120) (cCons (R Z1051 u69 69) (cCons Z493 (cCons Z2389 (cCons Z1491 (cCons Z2346 (cCons Z2348 (cCons Z3746 (cCons Z2351 (cCons (R u6 Z653 6) (cNil f))))))))))))))))))))))))
  have rootGroup26 := cCons (R u57 Z2083 57) (cCons (R u57 Z2081 57) (cCons Z1277 (cCons (R u50 Z1701 50) (cCons Z3596 (cCons Z3427 (cCons Z3388 (cCons (R Z1555 u32 32) (cCons (R u6 Z648 6) (cCons (R Z551 u44 44) (cCons Z3724 (cCons Z3439 (cCons (R (R (R Z164 u2 2) u3 3) u8 8) (cCons Z2806 (cCons Z3721 (cCons (R u71 Z720 71) (cCons Z3095 (cCons (R u71 Z1994 71) (cCons Z4111 (cCons (R Z1053 u69 69) (cCons (R Z1479 u125 125) (cCons Z1828 (cCons (R u65 Z1670 65) (cCons Z1851 (cNil f))))))))))))))))))))))))
  have rootGroup27 := cCons Z3097 (cCons Z3096 (cCons Z2011 (cCons Z3651 (cCons Z3327 (cCons Z2384 (cCons Z528 (cCons (R u57 Z2078 57) (cCons (R u1 Z1644 1) (cCons (R u6 Z1077 6) (cCons (R (R Z791 u72 72) u96 96) (cCons (R u70 Z670 70) (cCons (R (R Z789 u72 72) u96 96) (cCons Z1013 (cCons Z1022 (cCons Z1860 (cCons Z1869 (cCons (R u71 Z1991 71) (cCons (R u70 Z1944 70) (cCons (R u65 Z32 65) (cCons (R Z1533 u96 96) (cCons Z4051 (cCons Z3775 (cCons Z3783 (cNil f))))))))))))))))))))))))
  have rootGroup28 := cCons (R u70 Z1950 70) (cCons (R Z628 u69 69) (cCons Z503 (cCons Z557 (cCons (R u71 Z1152 71) (cCons Z454 (cCons (R (R (R Z1213 u72 72) u96 96) u120 120) (cCons (R u70 Z1097 70) (cCons Z1730 (cCons Z1721 (cCons Z4108 (cCons Z4036 (cCons Z1724 (cCons (R Z2750 u125 125) (cCons (R Z1295 u58 58) (cCons (R (R Z3314 u96 96) u120 120) (cCons (R Z1585 u96 96) (cCons Z1468 (cCons Z3441 (cCons (R u1 Z379 1) (cCons (R u6 Z1074 6) (cCons Z477 (cCons Z490 (cCons (R Z682 u110 110) (cNil f))))))))))))))))))))))))
  have rootGroup29 := cCons Z1640 (cCons (R (R Z790 u72 72) u96 96) (cCons Z4062 (cCons Z1456 (cCons Z1039 (cCons Z2745 (cCons (R Z417 u105 105) (cCons Z618 (cCons (R Z735 u111 111) (cCons (R Z524 u67 67) (cCons (R u65 Z408 65) (cCons Z1890 (cCons Z1884 (cCons (R u121 Z2943 121) (cCons (R Z1478 u125 125) (cCons Z368 (cCons (R (R Z2063 u72 72) u120 120) (cCons (R Z2005 u111 111) (cCons (R (R Z896 u66 66) u114 114) (cCons Z766 (cCons Z2739 (cCons Z612 (cCons Z507 (cCons (R Z2751 u125 125) (cNil f))))))))))))))))))))))))
  have rootGroup30 := cCons Z1783 (cCons Z2727 (cCons Z1471 (cCons Z2730 (cCons Z1459 (cCons Z609 (cCons Z504 (cCons Z2733 (cCons (R u50 Z849 50) (cCons (R u50 Z858 50) (cCons Z3877 (cCons (R (R Z2221 u111 111) u123 123) (cCons Z1835 (cCons Z987 (cCons Z1404 (cCons Z4103 (cCons (R (R Z3237 u59 59) u61 61) (cCons Z1383 (cCons Z4121 (cCons Z4145 (cCons Z4138 (cCons Z4112 (cCons (R u6 Z647 6) (cCons Z1312 (cNil f))))))))))))))))))))))))
  have rootGroup31 := cCons Z1006 (cCons Z1751 (cCons (R Z1900 u69 69) (cCons (R Z1715 u2 2) (cCons (R u6 Z1912 6) (cCons (R u1 Z383 1) (cCons (R (R Z2195 u44 44) u59 59) (cCons Z450 (cCons Z481 (cCons Z2395 (cCons (R u65 Z402 65) (cCons (R u70 Z1095 70) (cCons Z1001 (cCons Z1395 (cCons Z882 (cCons Z1409 (cCons Z980 (cCons Z873 (cCons (R Z2302 u61 61) (cCons Z1440 (cCons Z478 (cCons Z1748 (cCons (R u56 (R u50 Z2766 50) 56) (cCons (R u6 Z1063 6) (cNil f))))))))))))))))))))))))
  have rootGroup32 := cCons Z1866 (cCons Z1826 (cCons Z1035 (cCons Z1553 (cCons (R Z1875 u5 5) (cCons (R u1 Z1653 1) (cCons (R u6 Z642 6) (cCons (R u7 Z700 7) (cCons (R Z1902 u69 69) (cCons Z4072 (cCons (R u57 Z1226 57) (cCons Z2254 (cCons Z187 (cCons Z778 (cCons Z459 (cCons Z2267 (cCons Z3757 (cCons Z2396 (cCons (R Z866 u2 2) (cCons Z3491 (cCons Z1019 (cCons (R u7 Z1962 7) (cCons Z3689 (cCons (R Z1025 u5 5) (cNil f))))))))))))))))))))))))
  have rootGroup33 := cCons (R u7 Z1124 7) (cCons Z3645 (cCons Z1271 (cCons (R u6 Z1069 6) (cCons Z3743 (cCons (R u56 Z2809 56) (cCons (R u65 Z821 65) (cCons Z3691 (cCons (R u57 Z1235 57) (cCons Z845 (cCons (R u6 Z650 6) (cCons (R u65 Z837 65) (cNil f))))))))))))
  have hBank := cBank f (cAppend (cAppend (cAppend (cAppend (cAppend rootGroup0 rootGroup1) (cAppend rootGroup2 rootGroup3)) (cAppend (cAppend rootGroup4 rootGroup5) (cAppend rootGroup6 rootGroup7))) (cAppend (cAppend (cAppend rootGroup8 rootGroup9) (cAppend rootGroup10 rootGroup11)) (cAppend (cAppend rootGroup12 rootGroup13) (cAppend rootGroup14 (cAppend rootGroup15 rootGroup16))))) (cAppend (cAppend (cAppend (cAppend rootGroup17 rootGroup18) (cAppend rootGroup19 rootGroup20)) (cAppend (cAppend rootGroup21 rootGroup22) (cAppend rootGroup23 rootGroup24))) (cAppend (cAppend (cAppend rootGroup25 rootGroup26) (cAppend rootGroup27 rootGroup28)) (cAppend (cAppend rootGroup29 rootGroup30) (cAppend rootGroup31 (cAppend rootGroup32 rootGroup33))))))
  have good : Claims4 f sCollective := ⟨⟨⟨⟨⟨⟨(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨377, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z1768 u3 3),(R Z1584 u96 96),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3828,(cIdx hBank ⟨667, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨264, by decide⟩),(cIdx hBank ⟨858, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R (R Z4101 u32 32) u96 96),(cIdx hBank ⟨418, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨109, by decide⟩),(cIdx hBank ⟨537, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨197, by decide⟩),Z1545,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2353,Z3550,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R u51 Z907 51),(R Z1876 u5 5),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z873,(R u71 Z1139 71),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z1952 u110 110),(cIdx hBank ⟨755, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨317, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z490,(R u7 Z704 7),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u121 Z2943 121),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨239, by decide⟩),(cIdx hBank ⟨806, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3721,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(R u50 Z1707 50),(cIdx hBank ⟨387, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨79, by decide⟩),(cIdx hBank ⟨511, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u7 Z1118 7),(cIdx hBank ⟨680, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1158,(cIdx hBank ⟨871, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4024,(R (R Z790 u72 72) u96 96),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨116, by decide⟩),(cIdx hBank ⟨548, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u6 Z261 6),(cIdx hBank ⟨725, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨284, by decide⟩),(cIdx hBank ⟨921, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z1534,Z3661,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u56 (R u50 Z2754 50) 56),(cIdx hBank ⟨592, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u70 Z676 70),Z478,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨327, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z3882,(cIdx hBank ⟨477, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1468,(cIdx hBank ⟨634, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z1824 u44 44) u52 52),(cIdx hBank ⟨817, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z1053 u69 69),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(R u121 Z2532 121),(cIdx hBank ⟨395, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨91, by decide⟩),(cIdx hBank ⟨520, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2729,(cIdx hBank ⟨694, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2444,(cIdx hBank ⟨886, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨27, by decide⟩),Z1384,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨124, by decide⟩),(cIdx hBank ⟨556, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3505,(cIdx hBank ⟨737, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨296, by decide⟩),(cIdx hBank ⟨934, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R u7 Z1971 7),Z3864,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u6 Z1071 6),(cIdx hBank ⟨601, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u65 Z1682 65),(cIdx hBank ⟨777, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z3184 u58 58) u64 64),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨60, by decide⟩),(cIdx hBank ⟨486, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1892,(cIdx hBank ⟨645, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨248, by decide⟩),(cIdx hBank ⟨829, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u70 Z1089 70),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(R (R Z4077 u32 32) u96 96),(R Z468 u66 66),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨97, by decide⟩),(R u71 Z717 71),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1833,Z2331,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3653,(cIdx hBank ⟨898, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨36, by decide⟩),Z567,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u51 Z1763 51),(R u1 Z385 1),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2181,(R u7 Z1124 7),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨306, by decide⟩),Z2337,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4045,(R u50 Z2770 50),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4075,(cIdx hBank ⟨612, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨233, by decide⟩),(cIdx hBank ⟨791, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨345, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z3873,(cIdx hBank ⟨499, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z622,(cIdx hBank ⟨655, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨255, by decide⟩),(cIdx hBank ⟨844, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z1423 u96 96),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z4093 u32 32) u96 96),(cIdx hBank ⟨378, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u51 Z902 51),Z2278,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u7 Z1976 7),(cIdx hBank ⟨671, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R (R Z2696 u114 114) u115 115) u120 120),(cIdx hBank ⟨862, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z3837,Z1958,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨112, by decide⟩),(R Z735 u111 111),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3359,(cIdx hBank ⟨714, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨280, by decide⟩),Z3691,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z2269,Z3670,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z1319 u122 122),(cIdx hBank ⟨581, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2258,(cIdx hBank ⟨758, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨320, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4015,(R (R (R u51 Z2619 51) u52 52) u59 59),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨156, by decide⟩),(cIdx hBank ⟨626, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z619,(cIdx hBank ⟨809, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1848,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨Z2846,(cIdx hBank ⟨390, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨82, by decide⟩),(R (R Z2802 u114 114) u120 120),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3826,(cIdx hBank ⟨684, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z948 u67 67) u115 115),(cIdx hBank ⟨875, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨24, by decide⟩),Z1001,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨119, by decide⟩),(cIdx hBank ⟨552, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u7 Z700 7),Z3715,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u7 Z1978 7),(cIdx hBank ⟨925, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4113,Z1883,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4072,Z1045,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z453,Z3716,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨331, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4089,(cIdx hBank ⟨481, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u56 (R u50 Z2764 50) 56),(cIdx hBank ⟨637, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨245, by decide⟩),(cIdx hBank ⟨820, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u57 Z1231 57),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u71 Z714 71),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),(R u1 Z1647 1),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z2855 u115 115) u120 120),Z1298,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z599,(cIdx hBank ⟨888, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨30, by decide⟩),(cIdx hBank ⟨433, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨128, by decide⟩),(cIdx hBank ⟨559, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2276,(R (R Z760 u8 8) u32 32),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1277,(cIdx hBank ⟨938, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R u6 Z644 6),(cIdx hBank ⟨454, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z973 u52 52),(cIdx hBank ⟨605, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u70 Z1093 70),(cIdx hBank ⟨780, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨338, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z2252,(R (R Z786 u72 72) u96 96),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨170, by decide⟩),(cIdx hBank ⟨649, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4108,(cIdx hBank ⟨833, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z1370 u123 123),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨Z484,(cIdx hBank ⟨406, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨101, by decide⟩),(cIdx hBank ⟨531, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u70 Z667 70),(cIdx hBank ⟨705, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u70 Z1102 70),(cIdx hBank ⟨902, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R u57 Z2067 57),(cIdx hBank ⟨440, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3488,(cIdx hBank ⟨569, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2753,(cIdx hBank ⟨746, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2394,(cIdx hBank ⟨951, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z1389,Z2256,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z840,(cIdx hBank ⟨615, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z2751 u125 125),(cIdx hBank ⟨795, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨347, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨67, by decide⟩),(R u65 Z826 65),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u121 Z1249 121),(cIdx hBank ⟨657, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨257, by decide⟩),(cIdx hBank ⟨847, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4087,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩⟩,⟨⟨⟨⟨Z2266,(cIdx hBank ⟨380, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z956,Z4020,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u6 Z1920 6),(R u70 Z670 70),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u71 Z1153 71),(cIdx hBank ⟨866, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z3876,(cIdx hBank ⟨422, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u1 Z15 1),(cIdx hBank ⟨540, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z553 u44 44),(cIdx hBank ⟨718, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨282, by decide⟩),(cIdx hBank ⟨914, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R (R Z2138 u44 44) u58 58),(cIdx hBank ⟨445, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨138, by decide⟩),(cIdx hBank ⟨584, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z898,(cIdx hBank ⟨762, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z3103 u123 123),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨52, by decide⟩),(cIdx hBank ⟨469, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨157, by decide⟩),(cIdx hBank ⟨630, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2732,(cIdx hBank ⟨811, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨354, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨Z3296,(cIdx hBank ⟨392, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨85, by decide⟩),Z4138,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4166,(cIdx hBank ⟨687, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z2485 u110 110) u111 111),(cIdx hBank ⟨879, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z2126,(cIdx hBank ⟨429, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨120, by decide⟩),Z1869,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3403,(cIdx hBank ⟨730, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨289, by decide⟩),(cIdx hBank ⟨928, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4032,Z2272,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨141, by decide⟩),(cIdx hBank ⟨595, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1526,Z2274,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨333, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R (R (R Z3260 u111 111) u123 123) u125 125),(R Z2300 u61 61),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨164, by decide⟩),(cIdx hBank ⟨640, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1578,(cIdx hBank ⟨824, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3712,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z2325 u105 105) u110 110) u111 111) u125 125),(cIdx hBank ⟨401, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1746,(cIdx hBank ⟨525, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1579,(cIdx hBank ⟨701, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u6 Z1060 6),(cIdx hBank ⟨891, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R (R Z4035 u32 32) u96 96),(cIdx hBank ⟨434, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z4097 u32 32) u96 96),Z2332,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨210, by decide⟩),Z1272,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3778,(cIdx hBank ⟨942, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R (R Z2191 u44 44) u59 59),(cIdx hBank ⟨458, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z1004,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨230, by decide⟩),(cIdx hBank ⟨784, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨340, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨63, by decide⟩),(cIdx hBank ⟨492, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨171, by decide⟩),Z1552,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4111,(cIdx hBank ⟨837, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨368, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(cIdx hBank ⟨16, by decide⟩),(cIdx hBank ⟨410, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2263,(R u1 Z373 1),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2738,Z993,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z1558 u32 32),Z3776,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z2383,Z2275,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u6 Z1076 6),(cIdx hBank ⟨573, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u57 Z2928 57),(cIdx hBank ⟨749, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3754,(cIdx hBank ⟨953, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R u7 Z691 7),(cIdx hBank ⟨465, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1839,Z1378,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z882,(cIdx hBank ⟨799, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3880,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨69, by decide⟩),(cIdx hBank ⟨501, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z998,(cIdx hBank ⟨660, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨259, by decide⟩),(cIdx hBank ⟨851, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2251,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩⟩,⟨⟨⟨⟨Z3784,Z3246,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z975 u52 52),Z1695,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3689,(cIdx hBank ⟨676, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3579,Z2478,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨22, by decide⟩),(cIdx hBank ⟨425, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2392,(cIdx hBank ⟨544, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u6 Z262 6),Z2271,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3658,(cIdx hBank ⟨918, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z3875,(cIdx hBank ⟨446, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨139, by decide⟩),(cIdx hBank ⟨588, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨223, by decide⟩),(cIdx hBank ⟨765, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4031,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z431,(cIdx hBank ⟨473, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R (R Z1214 u72 72) u96 96) u120 120),Z1890,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨244, by decide⟩),(cIdx hBank ⟨814, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨358, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(cIdx hBank ⟨6, by decide⟩),(R (R Z2195 u44 44) u59 59),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨88, by decide⟩),(R u1 Z800 1),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R (R Z2164 u105 105) u110 110) u122 122),(cIdx hBank ⟨690, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2389,(cIdx hBank ⟨883, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z1390,Z1829,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z3313 u96 96),(R u57 Z2081 57),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u50 Z854 50),(cIdx hBank ⟨733, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2259,Z574,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨42, by decide⟩),(cIdx hBank ⟨450, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z1505 u32 32),(cIdx hBank ⟨598, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨226, by decide⟩),(cIdx hBank ⟨775, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z2060 u72 72) u120 120),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨58, by decide⟩),(R u7 Z1120 7),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z2857 u115 115) u120 120),(R (R Z2063 u72 72) u120 120),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1322,(cIdx hBank ⟨828, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨364, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(cIdx hBank ⟨12, by decide⟩),Z2253,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3231,(cIdx hBank ⟨526, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨190, by decide⟩),(R Z631 u69 69),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨273, by decide⟩),(cIdx hBank ⟨895, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),(cIdx hBank ⟨437, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨130, by decide⟩),(cIdx hBank ⟨565, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨214, by decide⟩),Z2336,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨304, by decide⟩),(cIdx hBank ⟨945, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4054,(cIdx hBank ⟨460, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨148, by decide⟩),(cIdx hBank ⟨610, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z1687 u105 105),(cIdx hBank ⟨787, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨343, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R Z1294 u58 58),(cIdx hBank ⟨496, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨174, by decide⟩),(cIdx hBank ⟨652, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨252, by decide⟩),(cIdx hBank ⟨841, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨369, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨Z1886,(cIdx hBank ⟨414, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨106, by decide⟩),(R Z1900 u69 69),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨195, by decide⟩),(cIdx hBank ⟨711, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4034,Z1439,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z3707,(cIdx hBank ⟨443, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1269,(cIdx hBank ⟨577, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u1 Z806 1),(cIdx hBank ⟨752, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨314, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4033,Z3611,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1516,(cIdx hBank ⟨620, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2267,(cIdx hBank ⟨803, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z625,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R (R Z3314 u96 96) u120 120),(cIdx hBank ⟨505, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨180, by decide⟩),(cIdx hBank ⟨663, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨262, by decide⟩),(R Z1295 u58 58),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1850,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z3859,(R Z1533 u96 96),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3644,(cIdx hBank ⟨508, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u6 Z1923 6),(cIdx hBank ⟨668, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨265, by decide⟩),(cIdx hBank ⟨859, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨19, by decide⟩),(cIdx hBank ⟨419, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨110, by decide⟩),(cIdx hBank ⟨538, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨198, by decide⟩),(R Z1453 u61 61),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3749,Z3668,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z1411,(R Z1661 u49 49),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨133, by decide⟩),(cIdx hBank ⟨579, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2048,(cIdx hBank ⟨756, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨318, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z493,(R (R (R Z162 u2 2) u3 3) u8 8),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z616,(cIdx hBank ⟨624, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨240, by decide⟩),(cIdx hBank ⟨807, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨351, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(R (R Z4092 u32 32) u96 96),(R u71 Z2003 71),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u1 Z1644 1),(cIdx hBank ⟨512, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u7 Z1127 7),(cIdx hBank ⟨681, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z1582 u96 96),(cIdx hBank ⟨872, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4144,(cIdx hBank ⟨428, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1391,(cIdx hBank ⟨549, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨203, by decide⟩),(cIdx hBank ⟨726, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R (R Z3207 u110 110) u122 122) u125 125),(cIdx hBank ⟨922, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨41, by decide⟩),(cIdx hBank ⟨447, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2401,(cIdx hBank ⟨593, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z778,(cIdx hBank ⟨768, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨328, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4080,(cIdx hBank ⟨478, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1457,(cIdx hBank ⟨635, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R u56 (R Z2885 u52 52) 56) u64 64),(cIdx hBank ⟨818, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u71 Z1150 71),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(R (R Z1795 u67 67) u115 115),(cIdx hBank ⟨396, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨92, by decide⟩),(cIdx hBank ⟨521, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨187, by decide⟩),(cIdx hBank ⟨695, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1491,(cIdx hBank ⟨887, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨28, by decide⟩),Z4030,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨125, by decide⟩),(cIdx hBank ⟨557, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨207, by decide⟩),(cIdx hBank ⟨738, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨297, by decide⟩),(cIdx hBank ⟨935, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R u6 Z1912 6),(cIdx hBank ⟨452, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u7 Z703 7),(cIdx hBank ⟨602, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u65 Z32 65),(cIdx hBank ⟨778, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u71 Z1152 71),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R (R Z2167 u105 105) u122 122),(cIdx hBank ⟨487, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R (R Z3205 u110 110) u122 122) u125 125),(cIdx hBank ⟨646, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨249, by decide⟩),(cIdx hBank ⟨830, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z522 u67 67),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(R (R Z4064 u32 32) u96 96),Z1032,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨98, by decide⟩),Z577,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R (R Z2222 u105 105) u111 111) u123 123),Z2333,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨276, by decide⟩),(cIdx hBank ⟨899, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨37, by decide⟩),Z772,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4065,(cIdx hBank ⟨566, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨215, by decide⟩),(cIdx hBank ⟨745, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨307, by decide⟩),Z2339,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z3737,(cIdx hBank ⟨464, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨149, by decide⟩),(R u65 Z830 65),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨234, by decide⟩),(cIdx hBank ⟨792, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u65 Z837 65),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z1550,Z2787,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1039,(R u71 Z1148 71),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1889,(cIdx hBank ⟨845, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨370, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z2482 u110 110) u111 111),Z2343,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3787,Z4068,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3827,(cIdx hBank ⟨672, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨267, by decide⟩),(cIdx hBank ⟨863, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z3861,(R Z2724 u61 61),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨113, by decide⟩),(cIdx hBank ⟨539, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3613,(cIdx hBank ⟨715, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3652,(cIdx hBank ⟨911, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4103,(R u50 Z852 50),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u65 Z828 65),(cIdx hBank ⟨582, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1847,(cIdx hBank ⟨759, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨321, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R u50 Z1701 50),(R Z495 u3 3),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z1476 u125 125),(cIdx hBank ⟨627, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z610,Z1190,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3578,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨Z2806,(R (R (R Z3181 u58 58) u61 61) u64 64),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3884,(R u70 Z1947 70),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u56 Z2023 56),(cIdx hBank ⟨685, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z513,(cIdx hBank ⟨876, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨25, by decide⟩),Z1003,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u6 Z1924 6),(R u56 (R Z2882 u52 52) 56),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z604 u5 5),(cIdx hBank ⟨727, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨286, by decide⟩),(cIdx hBank ⟨926, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4037,Z1517,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4017,Z1571,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z986,Z1640,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u121 Z1258 121),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4079,(cIdx hBank ⟨482, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R (R Z3209 u110 110) u122 122) u125 125),Z1455,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u57 Z2080 57),(cIdx hBank ⟨821, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u57 Z1232 57),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z2323 u105 105) u110 110) u111 111) u125 125),(cIdx hBank ⟨398, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3786,(cIdx hBank ⟨523, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u71 Z1156 71),(cIdx hBank ⟨698, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z1874 u5 5),(R (R Z1825 u44 44) u52 52),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨31, by decide⟩),Z4048,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1417,(cIdx hBank ⟨560, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4118,Z1271,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨299, by decide⟩),(cIdx hBank ⟨939, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R (R Z2458 u44 44) u64 64),(cIdx hBank ⟨455, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨146, by decide⟩),(cIdx hBank ⟨606, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u70 Z1941 70),(cIdx hBank ⟨781, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1576,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R (R Z4099 u32 32) u96 96),(cIdx hBank ⟨490, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1730,(cIdx hBank ⟨650, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4161,(cIdx hBank ⟨834, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z929,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(R (R Z4019 u32 32) u96 96),(cIdx hBank ⟨407, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2264,Z1336,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u65 Z411 65),(cIdx hBank ⟨706, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z2805 u114 114) u120 120),(cIdx hBank ⟨903, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4123,(cIdx hBank ⟨441, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨132, by decide⟩),(cIdx hBank ⟨570, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z633,(R u65 Z835 65),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨310, by decide⟩),(R (R Z2725 u49 49) u61 61),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z1377,Z2393,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z949 u67 67) u115 115),(cIdx hBank ⟨616, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1037,(cIdx hBank ⟨796, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u121 Z1261 121),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z2124,(R (R (R Z1213 u72 72) u96 96) u120 120),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z466,(cIdx hBank ⟨658, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨258, by decide⟩),(cIdx hBank ⟨848, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨373, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z4090 u32 32) u96 96),(cIdx hBank ⟨381, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4021,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3877,(cIdx hBank ⟨673, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z1372 u123 123),(cIdx hBank ⟨867, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨20, by decide⟩),Z1057,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z1027 u5 5),(cIdx hBank ⟨541, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z433,(cIdx hBank ⟨719, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u121 Z1257 121),(cIdx hBank ⟨915, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R (R Z2140 u44 44) u58 58),Z2700,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4085,(cIdx hBank ⟨585, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1163,(R Z1321 u122 122),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨323, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨53, by decide⟩),(cIdx hBank ⟨470, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨158, by decide⟩),(cIdx hBank ⟨631, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨242, by decide⟩),(cIdx hBank ⟨812, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨355, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(cIdx hBank ⟨5, by decide⟩),(R (R Z2460 u44 44) u64 64),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3885,(cIdx hBank ⟨514, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u70 Z1097 70),Z3509,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u71 Z720 71),(cIdx hBank ⟨880, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R Z1293 u58 58),Z1840,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨121, by decide⟩),Z1866,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨204, by decide⟩),Z161,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨290, by decide⟩),(cIdx hBank ⟨929, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R u50 Z858 50),Z506,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨142, by decide⟩),(cIdx hBank ⟨596, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u70 Z278 70),(cIdx hBank ⟨773, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z2143 u44 44) u58 58),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨57, by decide⟩),Z2386,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(cIdx hBank ⟨641, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4127,(cIdx hBank ⟨825, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨363, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(cIdx hBank ⟨10, by decide⟩),(cIdx hBank ⟨402, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z516,Z3758,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z2721 u49 49) u61 61),(cIdx hBank ⟨702, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u6 Z1063 6),(cIdx hBank ⟨892, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨32, by decide⟩),(cIdx hBank ⟨435, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u56 (R u51 Z2807 51) 56),(cIdx hBank ⟨562, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨211, by decide⟩),(cIdx hBank ⟨743, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨302, by decide⟩),(R u50 Z2771 50),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨45, by decide⟩),(cIdx hBank ⟨459, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨147, by decide⟩),(cIdx hBank ⟨608, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z613,Z1879,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨341, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨64, by decide⟩),(cIdx hBank ⟨493, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R (R Z3180 u58 58) u61 61) u64 64),Z1333,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4145,(cIdx hBank ⟨838, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u71 Z1155 71),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(R u56 (R u51 Z2811 51) 56),(cIdx hBank ⟨411, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨103, by decide⟩),(cIdx hBank ⟨532, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨194, by decide⟩),Z463,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨278, by decide⟩),(cIdx hBank ⟨904, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4055,(cIdx hBank ⟨442, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z1820 u44 44) u52 52),(cIdx hBank ⟨574, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨218, by decide⟩),Z3632,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨312, by decide⟩),Z480,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R (R Z2456 u44 44) u64 64),(R u1 Z379 1),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨152, by decide⟩),Z1499,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1415,(cIdx hBank ⟨800, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u65 Z824 65),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨70, by decide⟩),(cIdx hBank ⟨502, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1841,Z1459,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨260, by decide⟩),(cIdx hBank ⟨852, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z2061 u72 72) u120 120),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩⟩,⟨⟨⟨⟨Z3881,(cIdx hBank ⟨384, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z425,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨182, by decide⟩),(cIdx hBank ⟨677, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3792,Z2480,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z2335,(cIdx hBank ⟨426, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u7 Z1126 7),(cIdx hBank ⟨545, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨200, by decide⟩),(cIdx hBank ⟨722, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4146,(cIdx hBank ⟨919, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z2330,Z3546,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R u56 (R Z2881 u52 52) 56) u64 64),(cIdx hBank ⟨589, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z845,(cIdx hBank ⟨766, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨325, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z440,(cIdx hBank ⟨474, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z1742 u66 66) u114 114),(R u65 Z1673 65),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3521,(cIdx hBank ⟨815, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z894 u66 66) u114 114),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(cIdx hBank ⟨7, by decide⟩),Z1383,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u56 Z2814 56),(cIdx hBank ⟨517, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3095,(cIdx hBank ⟨691, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z656,(cIdx hBank ⟨884, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4039,Z1385,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨122, by decide⟩),(cIdx hBank ⟨553, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u50 Z1710 50),(cIdx hBank ⟨734, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨293, by decide⟩),(cIdx hBank ⟨931, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z3665,Z3410,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3598,(R (R Z895 u66 66) u114 114),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1828,(cIdx hBank ⟨776, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u70 Z673 70),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z2117,(R u50 Z1696 50),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u71 Z311 71),(cIdx hBank ⟨643, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1410,Z564,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1404,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(cIdx hBank ⟨13, by decide⟩),Z4159,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2388,(cIdx hBank ⟨527, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R (R Z2168 u105 105) u110 110) u122 122),(R u70 Z1091 70),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z2722 u49 49) u61 61),(cIdx hBank ⟨896, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨34, by decide⟩),Z1838,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4078,Z590,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u50 Z2759 50),Z746,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2261,(cIdx hBank ⟨946, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4060,(cIdx hBank ⟨461, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3783,Z1456,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1895,(cIdx hBank ⟨788, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z3100 u122 122) u123 123),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z1488,(cIdx hBank ⟨497, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨175, by decide⟩),(cIdx hBank ⟨653, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨253, by decide⟩),(cIdx hBank ⟨842, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z935,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(cIdx hBank ⟨18, by decide⟩),(cIdx hBank ⟨415, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨107, by decide⟩),(cIdx hBank ⟨534, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R (R Z3263 u111 111) u123 123) u125 125),(cIdx hBank ⟨712, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4066,(cIdx hBank ⟨907, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z3833,Z486,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z951,(cIdx hBank ⟨578, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z3210 u110 110) u122 122),(cIdx hBank ⟨753, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z3312 u96 96) u120 120),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨50, by decide⟩),(cIdx hBank ⟨467, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1462,(cIdx hBank ⟨621, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨237, by decide⟩),(cIdx hBank ⟨804, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z1479 u125 125),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z3158,Z1724,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u6 Z1074 6),(cIdx hBank ⟨664, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨263, by decide⟩),(cIdx hBank ⟨855, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z1798 u67 67) u115 115),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(cIdx hBank ⟨1, by decide⟩),(R Z417 u105 105),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨75, by decide⟩),(cIdx hBank ⟨509, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R (R Z3179 u58 58) u61 61) u64 64),(cIdx hBank ⟨669, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨266, by decide⟩),(cIdx hBank ⟨860, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4139,Z3805,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3862,(R u6 Z647 6),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨199, by decide⟩),Z1430,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u6 Z651 6),Z3756,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z1375,Z3629,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨134, by decide⟩),Z512,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨220, by decide⟩),(cIdx hBank ⟨757, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2398,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R Z1345 u59 59),Z3351,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u70 Z1938 70),Z2739,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1360,Z1525,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨352, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(R (R Z4091 u32 32) u96 96),(cIdx hBank ⟨388, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨80, by decide⟩),Z529,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1800,(cIdx hBank ⟨682, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z1583 u96 96),(cIdx hBank ⟨873, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4069,(R (R Z950 u67 67) u115 115),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨117, by decide⟩),(cIdx hBank ⟨550, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u50 Z863 50),Z2384,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3302,(cIdx hBank ⟨923, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R u57 Z2076 57),(R Z1427 u96 96),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z481,(R Z2005 u111 111),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z1528 u96 96),(cIdx hBank ⟨769, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨329, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4081,(cIdx hBank ⟨479, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨160, by decide⟩),(cIdx hBank ⟨636, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4051,(cIdx hBank ⟨819, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨360, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(R u65 Z1679 65),(R (R Z2483 u110 110) u111 111),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨93, by decide⟩),(cIdx hBank ⟨522, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u71 Z726 71),(cIdx hBank ⟨696, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨271, by decide⟩),Z3352,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z2385,Z686,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨126, by decide⟩),(cIdx hBank ⟨558, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨208, by decide⟩),(cIdx hBank ⟨739, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R (R Z188 u66 66) u67 67) u72 72),(cIdx hBank ⟨936, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R u1 Z1653 1),(cIdx hBank ⟨453, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u7 Z1977 7),(cIdx hBank ⟨603, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u65 Z31 65),(cIdx hBank ⟨779, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1575,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z1693,(cIdx hBank ⟨488, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3291,(cIdx hBank ⟨647, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨250, by decide⟩),(cIdx hBank ⟨831, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u65 Z405 65),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(R (R Z4094 u32 32) u96 96),(cIdx hBank ⟨405, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨99, by decide⟩),(R Z472 u66 66),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u71 Z723 71),(R Z2302 u61 61),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1416,(cIdx hBank ⟨900, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨38, by decide⟩),Z1043,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4105,(cIdx hBank ⟨567, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨216, by decide⟩),(R (R Z2461 u44 44) u64 64),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨308, by decide⟩),(cIdx hBank ⟨949, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R Z2299 u61 61),(R u57 Z1225 57),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u65 Z834 65),(cIdx hBank ⟨613, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1034,(cIdx hBank ⟨793, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u121 Z1255 121),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z1547,(R u70 Z1950 70),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨177, by decide⟩),Z1773,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u71 Z312 71),(R u1 Z383 1),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨371, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩⟩,⟨⟨⟨⟨Z2042,Z1500,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z4023,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z2033 u8 8),Z2742,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z1371 u123 123),(cIdx hBank ⟨864, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R u57 Z2070 57),(cIdx hBank ⟨420, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨114, by decide⟩),Z1844,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R (R Z164 u2 2) u3 3) u8 8),(cIdx hBank ⟨716, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2387,(cIdx hBank ⟨912, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4022,(R u51 Z911 51),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨136, by decide⟩),Z1048,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2011,(cIdx hBank ⟨760, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨322, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R u7 Z1965 7),Z3422,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1035,(cIdx hBank ⟨628, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u121 Z1251 121),Z556,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u71 Z1994 71),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(R (R (R Z3258 u111 111) u123 123) u125 125),Z2345,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨83, by decide⟩),Z4135,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨184, by decide⟩),(R u6 Z1073 6),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z2484 u110 110) u111 111),(cIdx hBank ⟨877, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4114,(R (R Z896 u66 66) u114 114),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u51 Z2824 51),Z3690,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3446,(cIdx hBank ⟨728, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨287, by decide⟩),(R Z632 u69 69),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4053,(R Z521 u67 67),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u57 Z1235 57),(cIdx hBank ⟨594, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z1320 u122 122),(cIdx hBank ⟨771, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨332, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4082,(cIdx hBank ⟨483, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨162, by decide⟩),(cIdx hBank ⟨638, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u57 Z2078 57),(cIdx hBank ⟨822, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨362, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(cIdx hBank ⟨9, by decide⟩),(cIdx hBank ⟨399, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z792,(cIdx hBank ⟨524, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨188, by decide⟩),(cIdx hBank ⟨699, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z1025 u5 5),(cIdx hBank ⟨889, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z3863,Z460,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1421,Z1553,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨209, by decide⟩),(cIdx hBank ⟨741, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨300, by decide⟩),(cIdx hBank ⟨940, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R Z2297 u61 61),(cIdx hBank ⟨456, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u51 Z905 51),(cIdx hBank ⟨607, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨228, by decide⟩),(cIdx hBank ⟨782, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨339, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨61, by decide⟩),(R Z1422 u96 96),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R (R Z2694 u114 114) u115 115) u120 120),(R u51 Z1752 51),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4131,(cIdx hBank ⟨835, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨366, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(cIdx hBank ⟨15, by decide⟩),(cIdx hBank ⟨408, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2265,(R Z601 u5 5),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1216,(cIdx hBank ⟨707, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1721,(R u6 Z263 6),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4038,Z1002,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u57 Z1229 57),(cIdx hBank ⟨571, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨217, by decide⟩),(cIdx hBank ⟨747, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨311, by decide⟩),Z2281,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨49, by decide⟩),(R Z1451 u61 61),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨151, by decide⟩),(cIdx hBank ⟨617, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u70 Z1103 70),(cIdx hBank ⟨797, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1514,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R Z1292 u58 58),(R u65 Z396 65),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z457,(cIdx hBank ⟨659, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4121,(cIdx hBank ⟨849, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨374, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),(cIdx hBank ⟨382, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1799,Z2762,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u6 Z1918 6),(cIdx hBank ⟨674, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨268, by decide⟩),(cIdx hBank ⟨868, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨21, by decide⟩),(cIdx hBank ⟨423, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨115, by decide⟩),(cIdx hBank ⟨542, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z752,(cIdx hBank ⟨720, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z519,(cIdx hBank ⟨916, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z3574,Z3489,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4063,(cIdx hBank ⟨586, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨222, by decide⟩),(cIdx hBank ⟨763, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨324, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨54, by decide⟩),(cIdx hBank ⟨471, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨159, by decide⟩),(cIdx hBank ⟨632, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨243, by decide⟩),(R u56 Z2863 56),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨356, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(R (R (R Z2219 u105 105) u111 111) u123 123),(cIdx hBank ⟨393, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨86, by decide⟩),(cIdx hBank ⟨515, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨185, by decide⟩),(cIdx hBank ⟨688, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2847,(cIdx hBank ⟨881, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4137,(cIdx hBank ⟨430, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4165,(R u51 Z2818 51),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨205, by decide⟩),(cIdx hBank ⟨731, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨291, by decide⟩),(cIdx hBank ⟨930, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R u50 Z2760 50),(cIdx hBank ⟨448, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨143, by decide⟩),(R (R Z1796 u67 67) u115 115),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨225, by decide⟩),(cIdx hBank ⟨774, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨334, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4167,Z584,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨165, by decide⟩),Z1471,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u56 Z2755 56),(cIdx hBank ⟨826, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z578,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨Z1851,Z2250,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R (R Z2217 u105 105) u111 111) u123 123),Z576,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨189, by decide⟩),(cIdx hBank ⟨703, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u1 Z798 1),(cIdx hBank ⟨893, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4120,Z4029,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3789,(cIdx hBank ⟨563, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨212, by decide⟩),Z3602,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3839,(cIdx hBank ⟨943, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨46, by decide⟩),(R u6 Z1925 6),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3515,(cIdx hBank ⟨609, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨231, by decide⟩),(cIdx hBank ⟨785, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1573,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨65, by decide⟩),(cIdx hBank ⟨494, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨172, by decide⟩),(cIdx hBank ⟨651, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4160,(cIdx hBank ⟨839, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z2854 u115 115) u120 120),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(R Z1318 u122 122),(cIdx hBank ⟨412, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨104, by decide⟩),(cIdx hBank ⟨533, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2122,(cIdx hBank ⟨709, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(cIdx hBank ⟨905, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4040,(R Z2750 u125 125),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u56 Z2028 56),(cIdx hBank ⟨575, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u57 Z1226 57),(cIdx hBank ⟨750, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2399,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z3759,(cIdx hBank ⟨466, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u71 Z313 71),(cIdx hBank ⟨618, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨236, by decide⟩),(cIdx hBank ⟨801, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z469 u66 66),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨71, by decide⟩),(cIdx hBank ⟨503, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z872,(cIdx hBank ⟨661, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨261, by decide⟩),(cIdx hBank ⟨853, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u70 Z1944 70),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),(cIdx hBank ⟨385, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨77, by decide⟩),Z434,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u7 Z706 7),(cIdx hBank ⟨678, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u70 Z1095 70),Z982,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4115,(cIdx hBank ⟨427, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z1454 u61 61),(cIdx hBank ⟨546, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨201, by decide⟩),(cIdx hBank ⟨723, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4122,Z1379,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4124,(R (R Z1184 u8 8) u32 32),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u7 Z1116 7),(cIdx hBank ⟨590, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨224, by decide⟩),(cIdx hBank ⟨767, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨326, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨55, by decide⟩),(cIdx hBank ⟨475, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1880,(cIdx hBank ⟨633, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z1450 u61 61),(R u1 Z804 1),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨359, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R Z189 u66 66) u67 67) u72 72),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨89, by decide⟩),(cIdx hBank ⟨518, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨186, by decide⟩),(cIdx hBank ⟨692, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3456,(R u7 Z695 7),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R u50 Z860 50),(cIdx hBank ⟨431, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨123, by decide⟩),(cIdx hBank ⟨554, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨206, by decide⟩),(cIdx hBank ⟨735, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨294, by decide⟩),(cIdx hBank ⟨932, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨43, by decide⟩),Z586,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨145, by decide⟩),(cIdx hBank ⟨599, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2254,Z926,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨335, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z1428,(cIdx hBank ⟨484, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨167, by decide⟩),(R (R Z791 u72 72) u96 96),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨247, by decide⟩),Z565,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1512,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(R (R Z3102 u122 122) u123 123),Z4110,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2390,(cIdx hBank ⟨528, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨191, by decide⟩),(R Z1531 u96 96),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨274, by decide⟩),Z2396,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨35, by decide⟩),(cIdx hBank ⟨438, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨131, by decide⟩),Z1022,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4058,(R Z443 u2 2),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2268,(cIdx hBank ⟨947, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨47, by decide⟩),(cIdx hBank ⟨462, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u57 Z1220 57),(cIdx hBank ⟨611, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u121 Z2531 121),(cIdx hBank ⟨789, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨344, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z2341,(R Z628 u69 69),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨176, by decide⟩),(cIdx hBank ⟨654, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨254, by decide⟩),(cIdx hBank ⟨843, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1041,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨Z1405,(cIdx hBank ⟨416, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨108, by decide⟩),(cIdx hBank ⟨535, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨196, by decide⟩),(cIdx hBank ⟨713, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3568,(cIdx hBank ⟨908, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4067,Z1110,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z2537 u114 114) u115 115),(R (R Z3259 u123 123) u125 125),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z3315 u96 96) u120 120),Z1905,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨315, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R u51 Z916 51),(cIdx hBank ⟨468, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨153, by decide⟩),(cIdx hBank ⟨622, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨238, by decide⟩),Z876,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z487,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨73, by decide⟩),(cIdx hBank ⟨506, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u6 Z653 6),(cIdx hBank ⟨665, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4088,(cIdx hBank ⟨856, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u65 Z1670 65),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z451,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u57 Z2072 57),Z4104,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨181, by decide⟩),(cIdx hBank ⟨670, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1777,(cIdx hBank ⟨861, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z4074,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨111, by decide⟩),(R Z524 u67 67),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3641,Z2294,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u56 (R u50 Z2765 50) 56),(cIdx hBank ⟨910, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R (R Z3101 u122 122) u123 123),Z2188,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨135, by decide⟩),(cIdx hBank ⟨580, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨221, by decide⟩),(R Z630 u69 69),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨319, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4036,(R u7 Z1122 7),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨155, by decide⟩),(cIdx hBank ⟨625, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨241, by decide⟩),(cIdx hBank ⟨808, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z551 u44 44),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(cIdx hBank ⟨3, by decide⟩),(cIdx hBank ⟨389, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨81, by decide⟩),(R (R Z1823 u44 44) u52 52),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u50 Z1705 50),(cIdx hBank ⟨683, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2745,(cIdx hBank ⟨874, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4132,(R u71 Z1142 71),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨118, by decide⟩),(cIdx hBank ⟨551, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z3236 u59 59) u64 64),Z856,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨285, by decide⟩),(cIdx hBank ⟨924, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4052,Z510,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨140, by decide⟩),Z1881,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2736,(cIdx hBank ⟨770, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨330, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4049,(cIdx hBank ⟨480, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨161, by decide⟩),(R Z1585 u96 96),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3096,Z1019,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨361, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(R u71 Z1997 71),(cIdx hBank ⟨397, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨94, by decide⟩),(R u7 Z688 7),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z1581 u96 96),(cIdx hBank ⟨697, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z428,(R u50 Z2560 50),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨29, by decide⟩),(cIdx hBank ⟨432, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨127, by decide⟩),Z4016,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u56 Z2025 56),(cIdx hBank ⟨740, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨298, by decide⟩),(cIdx hBank ⟨937, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R u1 Z370 1),Z3293,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z1291 u58 58),(cIdx hBank ⟨604, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1403,Z1325,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨337, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z421,(cIdx hBank ⟨489, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨169, by decide⟩),(cIdx hBank ⟨648, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨251, by decide⟩),(cIdx hBank ⟨832, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z1374 u123 123),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(cIdx hBank ⟨14, by decide⟩),(R Z1477 u125 125),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨100, by decide⟩),(cIdx hBank ⟨530, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z627 u69 69),Z596,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u121 Z1252 121),(cIdx hBank ⟨901, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R (R Z4100 u32 32) u96 96),(cIdx hBank ⟨439, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z866 u2 2),(cIdx hBank ⟨568, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2435,Z2277,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨309, by decide⟩),(cIdx hBank ⟨950, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨48, by decide⟩),(R (R Z2220 u105 105) u123 123),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨150, by decide⟩),(cIdx hBank ⟨614, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨235, by decide⟩),(cIdx hBank ⟨794, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨346, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z1549,Z1000,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨178, by decide⟩),(cIdx hBank ⟨656, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨256, by decide⟩),(cIdx hBank ⟨846, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨372, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩⟩,⟨⟨⟨⟨(cIdx hBank ⟨2, by decide⟩),(cIdx hBank ⟨379, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u56 Z2019 56),Z3791,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2437,(R Z1478 u125 125),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z947 u67 67) u115 115),(cIdx hBank ⟨865, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R u57 Z1223 57),(cIdx hBank ⟨421, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u1 Z17 1),(R Z526 u67 67),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z1715 u2 2),(cIdx hBank ⟨717, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨281, by decide⟩),(cIdx hBank ⟨913, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z437,(cIdx hBank ⟨444, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨137, by decide⟩),(cIdx hBank ⟨583, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z187,(cIdx hBank ⟨761, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3211,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨51, by decide⟩),(R (R Z2194 u44 44) u59 59),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u121 Z1260 121),(cIdx hBank ⟨629, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z925,(cIdx hBank ⟨810, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨353, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(cIdx hBank ⟨4, by decide⟩),(cIdx hBank ⟨391, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨84, by decide⟩),(cIdx hBank ⟨513, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z952,(cIdx hBank ⟨686, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1842,(cIdx hBank ⟨878, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),(R Z1424 u96 96),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1487,Z1860,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z391,(cIdx hBank ⟨729, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨288, by decide⟩),(cIdx hBank ⟨927, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R (R Z2193 u44 44) u59 59),Z1846,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z3099 u122 122) u123 123),(R u65 Z821 65),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z1317 u122 122),(cIdx hBank ⟨772, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u57 Z2074 57),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨56, by decide⟩),Z3577,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨163, by decide⟩),(cIdx hBank ⟨639, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨246, by decide⟩),(cIdx hBank ⟨823, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z999,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(R u121 Z1246 121),(cIdx hBank ⟨400, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1774,Z2170,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u71 Z2000 71),(cIdx hBank ⟨700, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u7 Z1113 7),(cIdx hBank ⟨890, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z3858,Z507,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨129, by decide⟩),(cIdx hBank ⟨561, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2342,(cIdx hBank ⟨742, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨301, by decide⟩),(cIdx hBank ⟨941, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨44, by decide⟩),(cIdx hBank ⟨457, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z1346 u59 59),Z1572,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨229, by decide⟩),(cIdx hBank ⟨783, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3097,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨62, by decide⟩),(cIdx hBank ⟨491, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z3316 u96 96) u120 120),(R u51 Z1749 51),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4112,(cIdx hBank ⟨836, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨367, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨Z3883,(cIdx hBank ⟨409, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨102, by decide⟩),(R u6 Z638 6),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨193, by decide⟩),(cIdx hBank ⟨708, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨277, by decide⟩),(R u7 Z1967 7),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4129,Z1834,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u1 Z795 1),(cIdx hBank ⟨572, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z2141 u44 44) u58 58),(cIdx hBank ⟨748, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2404,(cIdx hBank ⟨952, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z3841,Z3879,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2693,Z1751,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z504,(cIdx hBank ⟨798, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨348, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨68, by decide⟩),(cIdx hBank ⟨500, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨179, by decide⟩),Z2158,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u56 (R u50 Z2766 50) 56),(cIdx hBank ⟨850, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨375, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩⟩,⟨⟨⟨⟨Z3775,(cIdx hBank ⟨383, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨76, by decide⟩),Z1490,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3651,(cIdx hBank ⟨675, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨269, by decide⟩),(cIdx hBank ⟨869, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z4047,(cIdx hBank ⟨424, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u56 Z2808 56),(cIdx hBank ⟨543, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4027,(cIdx hBank ⟨721, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨283, by decide⟩),(cIdx hBank ⟨917, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z3835,Z3868,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4018,(cIdx hBank ⟨587, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1409,(cIdx hBank ⟨764, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4076,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R u7 Z697 7),(cIdx hBank ⟨472, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1105,(R Z2752 u125 125),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u71 Z729 71),(cIdx hBank ⟨813, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨357, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨Z2255,Z3760,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨87, by decide⟩),(cIdx hBank ⟨516, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u70 Z664 70),(cIdx hBank ⟨689, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨270, by decide⟩),(cIdx hBank ⟨882, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨26, by decide⟩),(R u65 Z832 65),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4046,(R u57 Z2083 57),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(cIdx hBank ⟨732, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨292, by decide⟩),Z980,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R Z1875 u5 5),(cIdx hBank ⟨449, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨144, by decide⟩),(cIdx hBank ⟨597, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3199,Z1365,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z561,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R (R (R Z3234 u59 59) u61 61) u64 64),Z3545,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨166, by decide⟩),(cIdx hBank ⟨642, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3500,(cIdx hBank ⟨827, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z789 u72 72) u96 96),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(cIdx hBank ⟨11, by decide⟩),(cIdx hBank ⟨403, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨95, by decide⟩),Z739,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1852,(cIdx hBank ⟨704, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨272, by decide⟩),(cIdx hBank ⟨894, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨33, by decide⟩),(cIdx hBank ⟨436, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3830,(cIdx hBank ⟨564, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨213, by decide⟩),(R u6 Z1077 6),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨303, by decide⟩),(cIdx hBank ⟨944, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z1274,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3339,(R (R Z897 u66 66) u114 114),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2788,(cIdx hBank ⟨786, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨342, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨66, by decide⟩),(cIdx hBank ⟨495, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨173, by decide⟩),(R Z525 u67 67),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4142,(cIdx hBank ⟨840, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z2853 u115 115) u120 120),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(cIdx hBank ⟨17, by decide⟩),(cIdx hBank ⟨413, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨105, by decide⟩),Z3098,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2348,(cIdx hBank ⟨710, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u56 (R u51 Z2812 51) 56),(cIdx hBank ⟨906, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨39, by decide⟩),(R Z2747 u125 125),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4102,(cIdx hBank ⟨576, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z424,(cIdx hBank ⟨751, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨313, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z3718,(R Z1559 u32 32),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u70 Z1100 70),(cIdx hBank ⟨619, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u6 Z1069 6),(cIdx hBank ⟨802, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨349, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨72, by decide⟩),(cIdx hBank ⟨504, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R (R Z2695 u114 114) u115 115) u120 120),(cIdx hBank ⟨662, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z981,(cIdx hBank ⟨854, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z1849,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩⟩,⟨⟨⟨⟨(R u51 Z1754 51),(cIdx hBank ⟨386, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨78, by decide⟩),(cIdx hBank ⟨510, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨183, by decide⟩),(cIdx hBank ⟨679, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R (R Z1215 u72 72) u96 96) u120 120),(cIdx hBank ⟨870, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨23, by decide⟩),(R Z682 u110 110),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z580,(cIdx hBank ⟨547, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨202, by decide⟩),(cIdx hBank ⟨724, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4062,(cIdx hBank ⟨920, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨40, by decide⟩),Z3866,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u56 (R u51 Z2813 51) 56),(cIdx hBank ⟨591, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z579,Z1307,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u70 Z277 70),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R (R (R Z3232 u59 59) u61 61) u64 64),(cIdx hBank ⟨476, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u65 Z33 65),Z1465,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z141,(cIdx hBank ⟨816, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u70 Z279 70),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(cIdx hBank ⟨8, by decide⟩),(cIdx hBank ⟨394, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨90, by decide⟩),(cIdx hBank ⟨519, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R (R Z2326 u110 110) u111 111) u125 125),(cIdx hBank ⟨693, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z3763,(cIdx hBank ⟨885, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z3052,Z1395,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R (R Z2166 u105 105) u110 110) u122 122),(cIdx hBank ⟨555, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z919 u3 3),(cIdx hBank ⟨736, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨295, by decide⟩),(cIdx hBank ⟨933, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R u57 Z1234 57),(cIdx hBank ⟨451, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u6 Z650 6),(cIdx hBank ⟨600, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨227, by decide⟩),Z1312,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨336, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨59, by decide⟩),(cIdx hBank ⟨485, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨168, by decide⟩),(cIdx hBank ⟨644, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4130,(R u70 Z1099 70),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨365, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨Z2257,(cIdx hBank ⟨404, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨96, by decide⟩),(cIdx hBank ⟨529, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨192, by decide⟩),Z1301,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨275, by decide⟩),(cIdx hBank ⟨897, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z1481,(R Z1373 u123 123),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u51 Z1760 51),Z1013,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u1 Z1655 1),(cIdx hBank ⟨744, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨305, by decide⟩),(cIdx hBank ⟨948, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z3840,(cIdx hBank ⟨463, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z4061,(R u65 Z1676 65),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨232, by decide⟩),(cIdx hBank ⟨790, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z1480 u125 125),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨Z3878,(cIdx hBank ⟨498, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z2748 u125 125),Z3563,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R Z1797 u67 67) u115 115),Z2262,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u65 Z399 65),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩,⟨⟨⟨(R (R Z4050 u32 32) u96 96),(cIdx hBank ⟨417, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z527,(cIdx hBank ⟨536, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z2260,Z1546,(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨279, by decide⟩),(cIdx hBank ⟨909, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R Z1344 u59 59),(R u71 Z1144 71),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R u65 Z1685 65),(R u70 Z1086 70),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨219, by decide⟩),(cIdx hBank ⟨754, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨316, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(R u51 Z913 51),(R u56 Z2862 56),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨154, by decide⟩),(cIdx hBank ⟨623, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨Z474,(cIdx hBank ⟨805, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨350, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩,⟨⟨(cIdx hBank ⟨74, by decide⟩),(cIdx hBank ⟨507, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R (R u56 (R Z2880 u52 52) 56) u64 64),(cIdx hBank ⟨666, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(R Z1901 u69 69),(cIdx hBank ⟨857, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩,⟨(cIdx hBank ⟨376, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩),(cIdx hBank ⟨0, by decide⟩)⟩⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checkedC0 : Good4 f bankC0 := spliceBase (depth:=6) (n:=217) (p:=progC0) (a:=deltaC0) baseGood baseGood readyC0
  have checkedC1 : Good4 f bankC1 := spliceBase (depth:=6) (n:=217) (p:=progC1) (a:=deltaC1) baseGood checkedC0 readyC1
  have checkedC2 : Good4 f bankC2 := spliceBase (depth:=6) (n:=217) (p:=progC2) (a:=deltaC2) baseGood checkedC1 readyC2
  have checkedC3 : Good4 f bankC3 := spliceBase (depth:=6) (n:=217) (p:=progC3) (a:=deltaC3) baseGood checkedC2 readyC3
  exact refute (finish_target 6 217 checkedC3 progC4 readyC4)
