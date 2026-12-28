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
private def sCollective : Store4 := (node (node (node (node (node (node (lf 0x1b405a) (lf 0x3681a8053) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2a80d403a015) (lf 0xd706182b813c096) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5c02c013407e83601900b805402640dc06102f00d4064029) (lf 0x74832418e0c5) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xf906b835417e09f) (lf 0x33014b) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x77831c17e097) (lf 0x5b826412e093) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x8003e41d00d8) (lf 0xf906d03601ac0d5067030c14007f03e81b80d805b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x17903f81b80c204e01d80b003c01c) (lf 0xc405a025) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6b831816e093) (lf 0xd705b82d414c099) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x18c056023) (lf 0x5b02d0130039) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7f02e80fc03a) (lf 0xbc0500274134094) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x14409a049) (lf 0x5a01e4072037) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2a8074032015) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x314127) (lf 0xd081f40d805c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x26c0f904c81fc0c205f01d80d4064029) (lf 0x17e05b01fc0bc03b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x19e0af) (lf 0x5d827c13605a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5c82dc152099) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0xb801b80d8050) (lf 0x2cc12e093) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2a80d4032015) (lf 0xda02d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6b835416e099) (lf 0xb801b00be04f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x8003fc19c0bb) (lf 0x310151) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x3fc1de0af) (lf 0x74832418a089) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7002a00c0028) (lf 0x7582ec15e0ab) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x75836c1960c3) (lf 0x7583341960c3) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1480308154092046) (lf 0xd70610288132097) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x34213b) (lf 0xdc066023) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x330147) (lf 0xef070836019e0a0) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xda04d) (lf 0x7183301900c5) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1d606b) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x168034) (lf 0x2c007f03081700ae050) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7c82e416e099) (lf 0x1f20b705902a414c096) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2ec16a0b3) (lf 0xb801b80d806b030013009604801d80e4056025) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xbe01f40c205b) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x7c83641ae0c9) (lf 0xbe02d00fa03b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x338161) (lf 0xfe07d036017807c03c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x352129) (lf 0x1fa0d505d82e016a099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xe906d835417409e) (lf 0xbe05c02dc1520a3) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x3c80e406a029) (lf 0x35216b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x13c096047) (lf 0x5e82ec1660ab) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7c83841b20c9) (lf 0xfd07583841aa0c806282d0138099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6402d0090034) (lf 0x3a81b40be05d82c815c097) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xbf01fc0dc05e) (lf 0x10007c83601920a9) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x340149) (lf 0xfa06e03601840b6049) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1b60d406783141740a3) (lf 0x318131) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x30a183) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x8003f81f20e006d02dc13205f) (lf 0xd4066023) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2dc166093) (lf 0xf906a83241700a9) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xdb06a8310168098) (lf 0x1d80cc05601b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x15602f015c08c016) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x1a8054) (lf 0x5b02a006c028) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xc48108044012) (lf 0x7e82f41760ad) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1bc05e02b) (lf 0x7e833017a0b5) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7483641920c5) (lf 0x2fe179) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xd4052025) (lf 0x7503500da054) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x8403e017) (lf 0x7c83b01d60d506182ec138095) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x15602b814808c016) (lf 0x2f816c0ae04f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5b02d00f2039) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x2500300148098048008) (lf 0x17c05a01f40d803b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xc68108044012) (lf 0x35a1ab) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3881760b5) (lf 0x12601700a004e022) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3e81740aa04d) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x7003500c0054) (lf 0x7c83a41920a9) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2900500248110052019) (lf 0x6b8354132094) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7502d00d4034) (lf 0x1a80cc04a015) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x76838c1900c5) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))))) (node (node (node (node (lf 0x4001fe0ee) (lf 0x3e41ae0d505a0270130095) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x342155) (lf 0x6a03200a8048) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x16006c02e013209404401840bc050) (lf 0xd806a82d013005a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x8003fc18e097) (lf 0x75833c19605a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x1c60c3) (lf 0xba04f026c12a092) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x16003081780a0020) (lf 0x75833c1960c3) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xfd07c836c1aa07f03e01b80c203e01d80d4064029) (lf 0xe106a8330184094) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7e02f41740b4) (lf 0x7483641a20c9) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x17403a01b) (lf 0x2c006102e016c0ae049) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7e03800f8060) (lf 0x17003701b00c2049) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x8083f81f80f8) (lf 0xfe07e83a81c20d506482ec16c099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x4c825c12a089) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x34a129) (lf 0x3f017c0bb05a02c8134095) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7c83641ae099) (lf 0x10007c835c1aa0b8) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xb605702a014e0a2) (lf 0x3f41d60d405f02ec16e0b5) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x26807901a8090032013) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x7503500d4054) (lf 0x10007c836016a099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7c03500f0054) (lf 0x7083601a00a0) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1b807c032017) (lf 0x76835419a094) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2dc16a0b3) (lf 0x30a14b) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x1c40b2) (lf 0xbf03a80fe03e) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x338155) (lf 0x6c835418a095) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1700a404d01fa0f906a81b80c205001c00d406402c0148078038019) (lf 0x6b835419a0c9) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xc6033) (lf 0xac04a023) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x18803f813807e03b) (lf 0x17c03e81b00c205b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x17e03f) (lf 0x318121) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xd283e006a029) (lf 0x75832c18605a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xff075836c19c0bb) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x1ac0c6023) (lf 0x16e037) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x14e027) (lf 0x7f83ac16e0af) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xdc06a033) (lf 0x1f80ec06602b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x156030816c0ae016) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x1ac056) (lf 0x100070836017e09f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x358173) (lf 0x3ac1b60cd) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x10107f03f01f00e0) (lf 0x70035419a0bd05c02dc16a0b20548294132094) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7083541920c4) (lf 0x2e816c0a604b) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xba05a02a0074025) (lf 0x2cc12a093) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6b433807903081780b805b02b8148076035) (lf 0x1f20ec07583601ae0d505f02ec15a0a2) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x8003f41f20d805d01fc0bc03b01a80a4048018) (lf 0x32812b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x28413a09b) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x22805400e006002a012) (lf 0x3fc1f20ea071835417c0bb05b82c8144097) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1ae057) (lf 0x16006401840bc05c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3f01da0ea) (lf 0xd4066013) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5cc0f2038) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x1c80dc06a029) (lf 0x17e06d03580fe06e) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2fc0f906a01fc0c205f01d80d4052018) (lf 0x7582ec1560a3) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x36c13e093) (lf 0x2d8076033) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x10107f83e41b406102b80ec06a016) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x2dc14e0a3) (lf 0x640260090018) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x17e03f81840ae03e) (lf 0x7f037016c0ae016) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3c80e406a019) (lf 0x76832018a0c2) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1aa0c906202d0138092) (lf 0x1800a204e026012005801c) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x27403e01e00ec06401a) (lf 0x10007c838416a099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x35a155) (lf 0xfe07c83bc1d80eb06b03541940be05d8274134094) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x15402e015406a013) (lf 0x5700f806002e815009801c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6b82dc13e097) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x9a02d) (lf 0xfe06a03200fc045) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1b40ba04d) (lf 0x2fe137) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x36c176093) (lf 0x308109) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7f83b81760b7) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x7002d80c0036) (lf 0x3f81c00da06a032015009803e81840b805b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3f81840be01f) (lf 0x16c0a6013) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x166033) (lf 0x3e81840ba01d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x16502a8148092014) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))))) (node (node (node (node (lf 0xbf05d02d815c09b) (lf 0x70835c1aa094) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x342165) (lf 0x2fa135) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x358135) (lf 0x70835416a099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xff077033c1740b6) (lf 0x17c04201f) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x30816e0b3) (lf 0x28413a095) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3081740b601d) (lf 0xee070035419e0cc06503181860b3) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xba04f0270136092) (lf 0x7e83a816a09d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6d8274136093) (lf 0xcc02a013) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xc4813005801c) (lf 0x1bc0d602f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x15402e015c0aa044) (lf 0x2ac0d604c01840b6037) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xf803f81b807c038) (lf 0x6c82e4142099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xb705a82a4148094) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x9a81f40d803c) (lf 0xf906c0324152099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x142021) (lf 0x360165) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1700a004c8258128088) (lf 0x4e807c03c01d80c805401a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7083641ae0d5) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x154092045) (lf 0x3a41c60c7) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x17a03d) (lf 0xbe05e02ec16409a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x8083e41d20b9) (lf 0x5e82e814a095) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6a82d4132095) (lf 0x7e033417a0ba) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x7e83e01d80e906d83141840ba) (lf 0x34419a0c5) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7e03580f8056) (lf 0x3b41620ad) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x350173) (lf 0x3f81d60e106a83341740b605a81e40b6038) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7402fc1740b805b02a413c088) (lf 0x30c13d) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x352171) (lf 0x34617d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6d01fc0c205f) (lf 0x2ac06102b814806e01f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1fe07f) (lf 0x1fc0e006b032813405f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xc405e027) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x1200108078038018) (lf 0x3bc15e0ab) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x35017f) (lf 0x10007c832416e0a9) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x4001fa0db) (lf 0x17803c80d4066025) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x15602f015c08a043) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x334173) (lf 0x5a02a0068028) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x33a157) (lf 0x5f82ec16e0af) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xbc01e406a019) (lf 0xad01780b605202500fc076033) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6a83341920c5) (lf 0x310127) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xc4013805c01e) (lf 0x3b417a0ad) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x16c076036010806c030017) (lf 0x17c07001f40d805b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2000f803e00ec06a029) (lf 0x6c035419005a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2f2157) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x34a1a3) (lf 0x7c83841aa0c4) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xdb03f81f40c203f01d80e006a029) (lf 0xd605f828c130097) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3bc1620af) (lf 0xaa016c0aa04d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2fa079) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x7f03680fc05a) (lf 0x610288136095) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xc2813805c01e) (lf 0x6482a4132089) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x34216b) (lf 0x1780b605902900f2039) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x8003fc1fa06102d815c092016) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x2a0130089) (lf 0x5b02a0130039) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x8003e41b00b8) (lf 0x7c835c1aa0c3) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7c03a41900a8) (lf 0x1fa0cc05a82c815a094) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5b02600f2039) (lf 0x7001f40ba05b) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x34a135) (lf 0xfc06401f00aa045) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x8403a015) (lf 0x1fa0ec075830c17a0bb) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xf807083200fe05f01d80d4052019) (lf 0x1b806402e013) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x15602f015c0aa046) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x3781ac0c602b) (lf 0x6a032018a0c2) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xf803f81f40c205501f80ec06a029) (lf 0x2fc1620af) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1d60db067030c1760ae) (lf 0x2e816c0aa01d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x86013005801c) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x6d03500b4054) (lf 0x5802a80fe07003681900b404c01840b8055) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3081740b604d) (lf 0x308144013) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x354188094) (lf 0x30817c0ba051) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x8003f41760b5) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))))) (node (node (node (node (lf 0x3ac1b60cf) (lf 0x6a01f40ba05b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x338179) (lf 0x6b832418c099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x36015b) (lf 0x1ac0b604b01700b003c01c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xd505c02d4150093) (lf 0xe003e81e40b6038) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xe206503181880c3) (lf 0x1f20ea06d835418a0ba03f81b80d6061) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7c03580f0056) (lf 0x7683ac1960ab) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x32c18a0c3) (lf 0x5a82b414a0a3) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7e03b41980ac) (lf 0x3881640af05502a41480a3) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xbe01f407602d) (lf 0x7c82e4152099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6a02e80a803a) (lf 0xf906a832416a0a9) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x31a109) (lf 0x8003841a00a0) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2ca079) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xbf01fc0bc03e) (lf 0xbf01fc0bc02f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xb805802740fd06401b80c205e02a80f807603201600a4038018) (lf 0x30817c0b604f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x26c12a093) (lf 0x3c80e406e035) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xd405a025) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x19604b) (lf 0x6801b00d701f00e006e032) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2f0079) (lf 0x3f80fc06e01f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1d00d80680324188088) (lf 0x3f81e40bc03e) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5b827c132097) (lf 0xb805a82c807a025) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x2d4166093) (lf 0x7f03a80fc06a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6b03500ac054) (lf 0x8003f41d60bb) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x18c08a043) (lf 0xd806a832416e0b3) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5d02d8168033) (lf 0x2e815408a015) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x3f81bc0be03f) (lf 0x2c415a0a5) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x148028012408c008) (lf 0x348171) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7e02e80f803a) (lf 0xd706a832016805a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2dc07e03781a809c02e) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x308121) (lf 0x2b41560a5) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x160030817809201d) (lf 0x7f02d807e03b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5f82ec16609b) (lf 0x3c81ac0c204f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6c835c192099) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0xec06e033) (lf 0x340137) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7f03f00fc07c) (lf 0xf906a832416e0a9) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2fc0fe07c03801a80b405401fc076035) (lf 0x8003f41c00c805a81fc0f2038) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7502e80d403a) (lf 0x2d406e03601ac09402a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x312187) (lf 0x7e82f416a09d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x360155) (lf 0x75836c1760a2) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1bc0be04f) (lf 0x5f81fc0d605d02d80fe05b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x8083fc1de0bf) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x2b405e02e016c0a401a) (lf 0xd181f40d805c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7c038015007d02a80ec06a028) (lf 0xf9070836c1aa0c8) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5d82cc15609b) (lf 0x15402e015409a043) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3bc19e0c7) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x1fc0e006d01f80fa05d) (lf 0x5f40c205e02e015c0aa019) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x17e05d02d80fe05e) (lf 0x18c08a025) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5c01d40e006401b80d806a) (lf 0xaa0450160088038012) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xdb06102ec14409b) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x3e41d20c9) (lf 0x8003841b00a0) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x31a147) (lf 0xf907583881ae0d506182fc16c0aa) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7e03200f8048) (lf 0x3ac16e0a3) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2bc14e0a3) (lf 0x1f40da02d) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xec06a033) (lf 0x7503680d405a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7902e01540a4044) (lf 0x2ac07f030815c0aa016) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x22c05601b007802e012) (lf 0xeb05e02ec14609a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2fc14209f) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x31212b) (lf 0x33417f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3781ac0c604b) (lf 0x17e03f81b80c2057) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xfd07c83841b60bb) (lf 0x6c035c16e099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x32816f) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x340179) (lf 0x17c03e816c0aa03c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x18e047) (lf 0xff07e838416e0b4) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1d40db06c035418a0ba) (lf 0xbe01f40c204d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7e82f41760b5) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))))) (node (node (node (node (node (lf 0x4001fe0be) (lf 0x2e605e02b814806e019) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x26803c01d80e006a024) (lf 0x2ac14e0a3) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3f41d803d) (lf 0x17c0b70590298132095) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x30816a0b3) (lf 0xcc813005801c) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x74038818c0a6) (lf 0xef07503301960c2) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7c83641aa0c9) (lf 0x3f81d60e2070035816c0b405502600fe07d02f016c07c03a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xf203c01d80e006a029) (lf 0x9c04a023) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x33c1920c7) (lf 0xe003e81e40d805b) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x27403e01e00ec06402a) (lf 0x344165) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x8003e41d00b8) (lf 0x3b41d60e305e02ec14409d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x120030008403c01c) (lf 0xbf03a81c20d606a832013207f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x980420148094038012) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x31a18b) (lf 0xd001fc0dc05e) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2e01600a404d01fa0c803701840bc05501c80d4064029) (lf 0x6100da01c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xfe07783a819c0ae) (lf 0xfd07582ec15805a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xff05d82e016e0a6) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x338171) (lf 0x3ac16a0a3) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x74036015) (lf 0x3e81740aa01d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x134092045) (lf 0x15602d815c03e019) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x75836c144092) (lf 0x12408a043) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x7f82fc1760af) (lf 0xdb06c0354168098) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1c00da06b02d00be034) (lf 0x1aa0bc04f8274134099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1f20db06a82d0130056) (lf 0x3f81c00ba05b02600f205b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xbe01f40d605c) (lf 0x2a807d02a814809a049) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x34217d) (lf 0xdc066013) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xcc813805c01e) (lf 0x508278130095) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x13407e838419205a01d80d4052019) (lf 0x7e83ac1aa0c805d02d013005a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1840be01f40aa03b) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x1fc07e) (lf 0x2fc15603f815c0a401f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x34a137) (lf 0xee07583881940ad) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x15a09d) (lf 0x1c20d706482f816e0b505902600f2039) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xbe01f406a02d) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x1de06f) (lf 0x7f02e816c03f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x338135) (lf 0xbf81b80d8030) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x132019) (lf 0x7c02d8130039) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xdb06a832017409e) (lf 0x5b82a414e0a3) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xb201b0088024) (lf 0x1780ae05501e00dc06a019) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xec066023) (lf 0xf907783ac1ae0d505f02ec14409d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7c83841b20d7) (lf 0x6b8354188099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7503200d4048) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x2b405e02d814809401a) (lf 0x7e83e41c20db) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7c835c1aa094) (lf 0x1c00c803f81b80d805e) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xec07582fc15e0a3) (lf 0x2f2171) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xbe01f40aa04d) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x7f02600fc018) (lf 0x15403e816c0aa014) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xbe05c02dc164096) (lf 0x10007c8324152099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2d41660a3) (lf 0x2d406c035818809402a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3bc1d60cf) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x7f82fc16e09f) (lf 0x5b02d006c034) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5c02a013) (lf 0x2680a801e00e006a014) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x27403e01d80c805401a) (lf 0xbc05a82c8148094) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xea06d8314174095) (lf 0xd403e81e40b6038) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x17c03e01b) (lf 0xbf01fc0d603e) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x15409a045) (lf 0xbe05e02ec15409a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5780c005f02d015809c01e) (lf 0x7f03c816c09e038) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2fc13e097) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x28812408a009) (lf 0x2fe17d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xc6013005801c) (lf 0x354157) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3e41d20a9) (lf 0xc481540a6022) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xf403a015) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x10007c835416e099) (lf 0xca06303101860b3) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x352149) (lf 0xce066032c18405b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xe006402a00a2028) (lf 0x17c03e815406a01d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1a103e81b00c205b) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))))) (node (node (node (node (lf 0x3fc1de0cf) (lf 0x19a09d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7c03680f005a) (lf 0xb081f40c205b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x15c0a6013) (lf 0xd505b82d4148099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x35c19e0c7) (lf 0x308131) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x32418e0c3) (lf 0xd604f026012e092) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xfc03e017) (lf 0x1f20eb06a830817e0bb05b02d416409a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3601aa094) (lf 0xf805c82d8150098) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xf905b82d4150094) (lf 0x34419e0cb) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x1f40da04d) (lf 0x7c835416a099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2100e806a03300f0070036012) (lf 0x350161) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5e01f0038) (lf 0x7603ac1900c505e82e816809c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3501700b50590290130097) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xc6053) (lf 0xfe05f82d815c09e) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6b82dc132097) (lf 0x35c18c017) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1860a3) (lf 0x1fa0eb05f02ec1640ad) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2f203801a80c8052014) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x190048) (lf 0x7c835c16e099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2a810007c835c1a806102d80e406a029) (lf 0x6883381980c8) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xb905b02d0150098) (lf 0x8083f81f00e0) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x10007f833816e0ae) (lf 0x1b409a045) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x1c60a3) (lf 0x6a026c130095) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7503580d4056) (lf 0xe206b02d8130097) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xbf03540fe06102f80fc076018) (lf 0xea05d02b81580ab) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x16502a8148088014) (lf 0xcc04a023) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x14409a045) (lf 0x2ac05e02b814808c016) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2ae07f03081780b804b01d0070036012) (lf 0x146023) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xbf83e01680a8) (lf 0x7f03c81b80bc038) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x26c03e01b80c804c016) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x320121) (lf 0xd081f40c205b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1fc0de06b) (lf 0x35816c09603b016008803801b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1b00b804c8258128088) (lf 0x7501fc0f203e) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x32c117) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0xbe01f40d805c) (lf 0x7f83e41c20be) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x16c0ae053) (lf 0xd603f81b80b6016) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2fc0da06a81fc0f206102f015007e03b01c00d4052018) (lf 0x1aa0b705a82a0132039) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x36c19409a) (lf 0xa404a023) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x5d02a0074028) (lf 0xbc05c02d41640a4) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7502a00d4028) (lf 0x3ac1760a3) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5f81fa0f907083600fe05e) (lf 0x14c02e013) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2b80dc02e013) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x2d80ec03a01b) (lf 0x1fe0f906a82ec16e096) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2000db05401fc0fa06102a00f8076035) (lf 0x1f20e106d8354168098) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x33c1960c7) (lf 0x308145) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7f83b816e0af) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x16c0aa053) (lf 0x3ac1860b2) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x15402a8148088014) (lf 0x5f82ec16e09f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x32c1900c5) (lf 0xfd07503801a80bb05a82900c004c0210094038012) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1fc0bc03b01b80d4032016) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x2dc1660a3) (lf 0x6d03581a8053) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xd686803380fe03081780b605702a014808e03f01d80d4052024) (lf 0xf906a8308144099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5f82020fe07c03801aa0b405401fc0f206102f80ec06a018) (lf 0x6a82d413a095) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xdb06a83241880b4) (lf 0xd806b832416a0b3) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xb201b00c4024) (lf 0x8003f41d60b5) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7e02a00f8028) (lf 0x7783b41d60cb) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x17003f817c0ba04e01f80ec05801c) (lf 0x31215d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6b827c132097) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x46013) (lf 0x17e05d02d80fe06e) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x26803c01c00d4064014) (lf 0x23403a00f0070036012) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1f80ee07583881980ca) (lf 0x75833419605a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x17c0aa01f40b605502600e806802c) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x7003680c005a) (lf 0xe005d02d00c0033) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xbf01fc0dc03e) (lf 0x30814409e04d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xea06703301960c2) (lf 0x5e40fa05c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7e83e41c20d5) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))))) (node (node (node (node (lf 0x3fc1dc0be) (lf 0x7c835c1aa0c4) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3f81840be05b) (lf 0x17c05d02d00fa05c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x13806c02e00f006002e012) (lf 0x6b835416a099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7f83ac1b60bb) (lf 0xfc04201f) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x19e09f) (lf 0xf9074035c170099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x340157) (lf 0x7e83b41d60cd) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6602b0136095) (lf 0xd506482d4166099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6d833c19a0cb) (lf 0x32018a05a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x3e81740b601d) (lf 0x1bc0d604f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x15402e016c0aa049) (lf 0xd605b027812e092) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1e80d404a015) (lf 0x508278138098) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xb705a82a414c096) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x26807d01d80e006a029) (lf 0x5d02d00fa03d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3081740aa01d) (lf 0xeb06d83181880c3) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2bc1520a7) (lf 0xb4056025) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xc6816c0a6022) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x1840a2049) (lf 0x18802f813807e02e) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x34215b) (lf 0x17e03f816c0ae03e) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xbf835419006101a80c8052019) (lf 0xe106a832415809c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2fc13e09b) (lf 0xeb06a830816a095) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xe9070836c18a0ba) (lf 0x1d00d8068032418c088) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7003680be057) (lf 0x1dc0eb07102d014a0a2) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x352165) (lf 0x7e82f416a0ad) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5d0260074018) (lf 0xbc05d82c815e09a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xc405a029) (lf 0x2f80da06a01f40d8061) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x14602b013808e042) (lf 0x15602f015c08c043) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x152029) (lf 0x2f413a09b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x13001880b8058028) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x16003081780b8050) (lf 0xee07603ac1c40ca) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5800c205e02e815409202e0160078038018) (lf 0xc281540a6022) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xee07582f81760a3) (lf 0xfd05f02ec16a0aa) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xb005580c205c02d815c032015) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x33a19b) (lf 0x1c80dc06a019) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1f0078) (lf 0x3b415a0ab) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x350179) (lf 0xfe07902d815c07c038) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3bc1c60a7) (lf 0x30810d) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x810108044012) (lf 0x3b41d409d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x980420160088038012) (lf 0x10007083601a00a0) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x15409b04d01c2099030017c0ac04e02480f807603801a80c805c02c) (lf 0x1fa0eb0708354176099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x15e02f) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x1bc09e04b) (lf 0x7c83841aa094) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x70036c0fe07d02a80f8076035) (lf 0x1a003f81b80bc03e) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x32c18e0c3) (lf 0x7f83f41dc0e1) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5f82ec15609b) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x34a155) (lf 0xfd07c83841b60b5) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3f81840be057) (lf 0x16c09804201d80b004401b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7f83f41c20db) (lf 0xfd05d82d4148094) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3f01b40ba03081780a0035) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x7c8364192099) (lf 0x6c035416a099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x172039) (lf 0xf907703b01d60e206b03541860be05b02b815809a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7483641920c7) (lf 0x1780b505902a4132094) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5e82d4166095) (lf 0x70835c1aa0c4) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x34a165) (lf 0x6d03200b4048) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3f81e40dc05e) (lf 0x350157) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x18c04e023) (lf 0x5f81fc0d604c016c07c018) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x74832418e089) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x14c02a013) (lf 0x5c82a414e089) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1b605b) (lf 0x5a82b41520a5) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x15e09f) (lf 0xc205d828813e09b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1bc0a204f) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xb20188088024) (lf 0xf906b83241700a9) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2c006102f01700a0020) (lf 0x1600308178092020) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6102cc144095) (lf 0xbf01fc06202f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xbc05c02d4164094) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))))) (node (node (node (node (lf 0x2d406e03601ac0c404a) (lf 0x26c07f01d80e006e016) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x150028) (lf 0xea07003581a80b604c01f40bc055) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xee07603ac1c40aa) (lf 0x3580ec05a02b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2a414e0a3) (lf 0x6b833c18e0c3) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x6d833c1960c3) (lf 0x3f41f20ea06a8310168092) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x30817c0b6057) (lf 0x3ac17c0bb05902a8144095) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3341960c5) (lf 0x2ac0e006b02600b6037) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3b419a0cb) (lf 0x3ac19e05a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x17c03e8170076035) (lf 0x61028812e095) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7002e80c003a) (lf 0x3f81f80f907403801ae0d5) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2680fd070836c1aa0c905d00e006a032) (lf 0x8083f41da0bd) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7f82fc17609f) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x5f00fa03c) (lf 0x2fa05e02e016c0a404a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6c035c18c096) (lf 0x2aa135) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6b02d8136097) (lf 0x1800be05a02b013805c01e) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1b40d602d) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x1b60ca) (lf 0xb281f406a02d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x17302f015c0a4046) (lf 0x3e80f407602d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1a2051) (lf 0x310121) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3bc1d20a7) (lf 0xfc05e82e815809c) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x1d60e3) (lf 0x146093) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6a02a00a8028) (lf 0x6a833418a0c3) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2a8134092045) (lf 0xed075035416c0ac03c80f0070035) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5d02d8074036) (lf 0x2e81540a6045) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x3f80fc07601f) (lf 0x1d00b805802a414c088) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2480a4032009) (lf 0x7503200da048) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xdb06282fc1760a2) (lf 0x2b405e02d814809c04a01f80e805c012) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x310131) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x14409e04b) (lf 0xe006d03500fa05d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xab04580bc05702300d803c018) (lf 0x17e05b01fc0dc03b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x36c17609f) (lf 0x10007e83b01760b5) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x154030816c0aa049) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x16c036) (lf 0x6402d8090036) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x338165) (lf 0x7e82f417609d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6240b405602a014c084012) (lf 0x2b81380920470170088032017) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xff075036c18a0be) (lf 0x33c155) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xc6023) (lf 0x7e83b01980b5) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xd886b434805e02e016c0ae055029014407603801a809004201e) (lf 0x7c83bc1da0eb06b03541940c805d827413606c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2680fd070836c1aa0ba04c80e006a032) (lf 0x15a0ab05280fe06a02d815c09c04c01f80e805c012) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5f82dc14e097) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x33a15b) (lf 0x1e80ec06602b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1ac0c6043) (lf 0x2b807c032017) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6d82ec13e09b) (lf 0x18903081740aa02c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5b02a00f2039) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x7f02a00fc028) (lf 0xda04c01e80e806801c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x17e03f8178076037) (lf 0x79030816c0aa014) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7c03a80f006a) (lf 0x7d03c815406a01d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xd605b0278130097) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0xbe05c02dc1640a6) (lf 0x70828413a099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x31810f) (lf 0xfd07583801ac0d506182f01760b605a02a814009a03f81780b603e) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7e03a80f806a) (lf 0x1740a204d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x74833018e0c5) (lf 0x1ac0b805b82a4146098) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x3e80f4076035) (lf 0x358165) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7f02d00fc034) (lf 0x5d827c13a09b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1a806402a013) (lf 0xd506402d013005a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1fe0ef075836c1760ae) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x31211b) (lf 0xbe01f40b803c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xda06a01f40c205d) (lf 0x2ac098030816c0ae037) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xf906b831816c09b) (lf 0x7902a8148088014) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xca813005801c) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x15403081540a404d) (lf 0x2fa161) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1c6063) (lf 0xe106b835416e099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6a832418a0c3) (lf 0xbf01fc0bc04f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1ac0b604b01d80ac038012) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))))) (node (node (node (node (node (lf 0x6d833817e0ae) (lf 0x10007c836016e0b5) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x33c173) (lf 0x2bc1560a7) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xfd07682700fe06f) (lf 0xd50610288132095) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7c835c1aa0c6) (lf 0xbf01fc0c204f) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xb805b82c814c096) (lf 0xfd07603341740b4) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7f03200fc048) (lf 0xef07582fc16c09e) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x33a137) (lf 0xee075832018a0aa) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xea05d02b81560a2) (lf 0xbe03500fa05b) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x34017f) (lf 0x7e03680c205d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7003200c0048) (lf 0x7783b41d60ab) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x62426804c01d80d4052019) (lf 0x7e83ac1c20d806a832416c0b404c81e4070035) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1700b00548298148088) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x30c145) (lf 0x26c05701f00dc06a019) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7c83a01b00b8) (lf 0x5680c205e02d814807601d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3bc15e0a7) (lf 0x17c07e01f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6c0354188094) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x33a16b) (lf 0x3a80fe06f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x15402e01540a4014) (lf 0x7f02b814809e049) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2c006102f016c09a049) (lf 0x3f41aa0c905c02d4164094) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7f833817e0b7) (lf 0xfc05e027) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x3881840bb) (lf 0xf9074036016a0a9) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6b03200ac048) (lf 0x3601aa0be04f8274134096) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5c02680fd037018407603501900a403c014) (lf 0xfd07582f416a05a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1d40e006a01f40d405d) (lf 0x5c82d4152099) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x1c2061) (lf 0x1f40d806102f016c0a404a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1bc07e02f) (lf 0x5a0260068018) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x4d01a803801a80c8052019) (lf 0x6c035c16e09f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7083641ae0c9) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x4001fc0e006d02a00fc07d02a00ec06a029) (lf 0x19d03f815c0a404f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1f20d705b8280132088) (lf 0x2cc1560a3) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3081760b3) (lf 0x17e03f81800aa051024011405c01e) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xd081f4076035) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x3f01d406d) (lf 0xf9074035c152099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x35a157) (lf 0xc405e029) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x10107f03e01c007d) (lf 0x3f41aa0cc05b82d40f2039) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3bc1d20c7) (lf 0x1d00b805802a414c0a4) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xfa06d) (lf 0x6682f41740b4) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x15408a043) (lf 0x1de0eb06102f817609a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7c83841b20d5) (lf 0x4d80de05602700f80700370190078030012) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1640360154092024) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x29406a0270130096042) (lf 0x1f20ec07583881aa0c305d82cc15409c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x12a015) (lf 0x2ac1500a5) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xe906d831417e0ba) (lf 0x2d806a033) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3c80e406e029) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x7f03e00fc078) (lf 0x2ac0d606a02d813005e) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x320117) (lf 0x1b604b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6c835c1aa099) (lf 0x7e835017c0bb05b82d4164098) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x17e03f81ac0c2057) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x308144092) (lf 0x6a02600a8018) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x4001fa0bc) (lf 0x5a02a0130039) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x13601b) (lf 0x5b026c130097) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6d83141760a2) (lf 0xfc05e02b) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xbf01fc09e03e) (lf 0x10007c8360152099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6402a0090028) (lf 0x2f413a095) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x32015f) (lf 0x17e06b01fc0b603e) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6b82dc12e093) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xb801b00a0030) (lf 0x7e036c1a80ba05c02d4164098) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2e81540a6015) (lf 0xeb06c03541840b5) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x77833814e09e) (lf 0x328127) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x17407a01d) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x7002600c0018) (lf 0x3b419a0c5) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x350135) (lf 0x1fa0ee075838815409c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xbc03e01680a8) (lf 0xf406202d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3a80fa06d) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))))) (node (node (node (node (lf 0x8083fc1f20e1) (lf 0x66032018a0c2) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6d02a00b4028) (lf 0x350155) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x86013) (lf 0x5c02c015a0ab04d816c06102f016c0ae04c02480ec070018) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7c835c1aa096) (lf 0x1800ba05a02a013007a02c) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x1c60b3) (lf 0x26c12e093) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2b813c092047) (lf 0x5f82ec1660ab) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7503381960c5) (lf 0x7482e41520a7) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xbf05d02d815c09e) (lf 0x34419a0cb) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x36017f) (lf 0x16502e01540a4044) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7c036017) (lf 0x3521a7) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x360179) (lf 0x708354132094) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5c82dc16a0a9) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x3f80fc076037) (lf 0x17e03f81b80b6057) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x15602f015c0aa016) (lf 0x6102f016c0aa049) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7c83a41b20b9) (lf 0x1700b205500fe079037017c0b6055024811005c01e) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x33c165) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0xb201b00c4044) (lf 0xf9074035c16a099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x8003f417806d) (lf 0xd706102dc144097) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x30813809802e0160084038019) (lf 0x2ac14a0a3) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7f82fc16e0af) (lf 0x1b407a02d) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x2ec1660a3) (lf 0x5c826412e089) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7f83f41f20ee) (lf 0x1d00b805802a4148088) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7c836c1aa0b404c01fc0c205f) (lf 0x2f415a0ab) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xa6033) (lf 0x27803d01d00d005801c) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xbf01fc0a204f) (lf 0x2a807d030815c0aa044) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x17603b) (lf 0x1f20d506182d016409c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1fc09c04c01f80ec05801c) (lf 0x5fc0f2038) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6c02e013) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x31c14b) (lf 0x75830816e092) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2c006102f015409c02e0160078038018) (lf 0x2e015c0aa03c01c00d4064019) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6d82ec13a09b) (lf 0x13807e03a01600ac04401e) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x332197) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x33817d) (lf 0x10007c83a016e0b5) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1aa055) (lf 0xbc05d82c815409a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5f82c014806401fc0de06102f016c07e03b01600a4038019) (lf 0xd505e02dc16a099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xff07e03e01dc0e0) (lf 0x25003801800a4048008) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x7c02a00f0028) (lf 0xbc05c02d4148094) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x15402e015c0aa014) (lf 0x3e41de0ed075835c1aa0bb) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6942000fd01d80e006a024) (lf 0xca813805c01e) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x30817c0ae04f) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x2d80ec036013) (lf 0xc205a8288132095) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x10007c81fc0a803f01d80e406a029) (lf 0x15603f816c0ae016) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3bc19e0cb) (lf 0x1840a204d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7083641ae099) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xfa05c01d80e006a029) (lf 0x5c82d4166095) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x31a117) (lf 0xbb05c02dc15e0a9) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xdb06a831017e0ba) (lf 0x1540a6013) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x10007c83541920a9) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x6d827c136093) (lf 0xfe06b03500fc053) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x130018) (lf 0x3601aa045) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7e03500f8054) (lf 0x7f83f41c20bc) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xbc02d8130079) (lf 0x7c03541780b605a82c81500a4) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x33a17f) (lf 0xb281f40d805c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x22803400e006002a012) (lf 0x7682d014a0a2) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3f817c0ae04f) (lf 0x17409a04b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1b80bc052027) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x320115) (lf 0x1d00b00548298148088) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x26805501d80e006a01d) (lf 0x2b405e02e016c0aa01a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3bc1d60af) (lf 0x1c20c905a82a413a099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xfc06202f) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x3680fa06101d80e006a029) (lf 0x70035019007d03601800b805b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2fc0d406401fc0c203f01d80d4052019) (lf 0x7903701b00c2049) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3f41d40cb05d02d015809b) (lf 0x18803f81bc05c01e) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7e83e41d80e1) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))))) (node (node (node (node (lf 0x3fc1de0eb) (lf 0x2a805c02a8148088014) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2fc16003f81840bc05b02a80ec06a029) (lf 0x5a01f407a03b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xc205101700b003c01c) (lf 0x5602a014e0a5) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x8083e41b20b9) (lf 0x344179) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x3801b60d1) (lf 0x1f20e006b82dc16a099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6d03580b4056) (lf 0xca06303101760b3) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6a826412a093) (lf 0x6c8354192099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5d0278136095) (lf 0xbc05d82d415409a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x3e81740b604d) (lf 0xf9074035c1aa0b8) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6d02e80b403a) (lf 0x28413e097) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x37816809c02b00f0070036012) (lf 0x2f414209d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xec066013) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xbf01fc0d605e) (lf 0x134096045) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x320150089) (lf 0x6401840bc05c02a814806a019) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xd405a027012a092) (lf 0x5a8274132095) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3e80f406a01d) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x1d406a) (lf 0x17c0a204f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x35817f) (lf 0x15402e0154088014) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1da06d) (lf 0x5402600f2039) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x8083f01f00e0) (lf 0x1d60e306a82f01700b5) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x36c1900c5) (lf 0x1d00d80648318188088) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1c00da06b03500be054) (lf 0xbe050027c134096) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x16402a813406a029) (lf 0xd5066832416a099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2ac057029011806e019) (lf 0x1f00d906b0350190098) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x35017d) (lf 0x7c82e416e0b5) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x11c08a043) (lf 0x2b812408e043) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7c02e80f003a) (lf 0x7f03581840bc049) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xb801b80d8030) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x16003081780b8020) (lf 0xec07583881940aa) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xb801b80a0030) (lf 0x3081740aa04d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3ac1b60c3) (lf 0x1f80dc066017) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2c006102e016c0ae050) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x15c0aa053) (lf 0x1c80dc052019) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xfe07003681ac05f) (lf 0x17e07f03580dc05b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7901d80d405a029) (lf 0x66832c18605a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7783a81960c5) (lf 0x29405a0270130096042) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xc6043) (lf 0x7683a81980ac) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x14409a04b) (lf 0x5c8284132095) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x31c103) (lf 0x17e07f03f41d60e106b03541920b605a02600fe05b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7f83bc1d60af) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x1f80ec06601b) (lf 0xbe81fc0dc05e) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x33a17e0b005502680f903f81840b805501f80f007603601a80b805001e) (lf 0x15c09c0420170088032017) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1d80bc05802b41540a4) (lf 0xff07e83841760b5) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1c40b205502981480a3) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x35a161) (lf 0x35816c0b404c01780b8055) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x38816e093) (lf 0x2b405c02d814809401a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xb881f40d803c) (lf 0x3500b6053) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6a82d412a093) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x1d00d8068032418c0c4) (lf 0x2b80dc03e017) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x146027012008e042) (lf 0xf907103581aa0c405f02d813e09a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7e02d80f8036) (lf 0x1aa0bc05a82c8148099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6a831016a093) (lf 0x3f01dc0eb07103541900c5) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x34817d) (lf 0xfc07003681a805d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x34a179) (lf 0x15603f816c0ae046) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2b814c08e017) (lf 0x186043) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x4d80ae03e01c00dc064019) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x23405a00f0070036012) (lf 0x70834419e0c9) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7c00e406a029) (lf 0x7c82e416a089) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x75836c1760ac) (lf 0x1ae0be05c02dc164099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x9803101700b005001c) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x2a814c08a015) (lf 0x8403e01b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1b00a004c8258128088) (lf 0x310147) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2cc14e0a3) (lf 0x314145) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7c82e416a0a9) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))))) (node (node (node (node (lf 0xda06b) (lf 0x26c07f01d80dc04c016) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xbf04001c00da06b83500fe07803080ec06a029) (lf 0xf906c032416a0a9) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7e83b41d609c) (lf 0x3580ec05e02b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1d00b805702a414c088) (lf 0xce05e02ec16e0aa) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x33c18e0c3) (lf 0xb281fc0d605e) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7503800d4060) (lf 0xf907703ac1aa0be05d82cc154095) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3601aa0c4) (lf 0xce02d8130079) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xee07583881940aa) (lf 0x1c00d406401f40ba048) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x3f817c0b604f) (lf 0x5c82dc14e097) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x11a01d0084036017) (lf 0x1c00c803e81b80d805b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6c02dc132056) (lf 0xbf05d02b01560a2) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7f83f41f20db) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x33c17d) (lf 0x7503581a80b604c01f40bc05c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x12e017) (lf 0x30816c0aa03801a80c8048019) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x28413e09b) (lf 0x2a00600288138098048) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xd404a023) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x3601ae0c6) (lf 0x1f806d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x15602f015c0a4016) (lf 0x9c04c01700b003c01c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2500380148098048008) (lf 0x1c80dc066017) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3bc1d20e3) (lf 0x2f415a0a5) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x5e00f2038) (lf 0xf905b82d414c096) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6b02d00ac034) (lf 0x7582ec15a0ab) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x23003800c8058028008) (lf 0x7f83f41c20ad) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1f80e006a02e80ba03a) (lf 0x3f81bc0d604f) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x3f80fc07602f) (lf 0x1d00b80548298148088) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x10007c836016e018) (lf 0x70034419c0cc) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x75036c19c0c5) (lf 0x35816c096043) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3e80f407601d) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x18c096043) (lf 0x6d03580aa053) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x35c18c096) (lf 0x10107f83e41b406102f0140076035) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2cc136093) (lf 0x2a806102b815406a01d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2a80d404c01700a4035) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x1f807c) (lf 0x5b026006c018) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x22c03600f006002e012) (lf 0x3e41da0d706a83201760b7) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x86023) (lf 0xce81fc0ae04f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7703a018c0a6) (lf 0xbf03f81d403e) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x26803c01a80c8048014) (lf 0x4001fa0ec) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x360173) (lf 0x1f20ef07683ac1aa0c305f02ec16809a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3f817c0b6057) (lf 0xc401fc0de01e) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xb604f026012e092) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x31214b) (lf 0x7502d80d4036) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x30a12b) (lf 0x17f02f015c0a4046) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6d82f41760b3) (lf 0x17e03f818407601f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x9803d01d00d005801c) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x8003f81c00da03f81f40f003e01d80d806a018) (lf 0xf403a01b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5fc1a803801a80c8052019) (lf 0x7902e01540a4049) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2d015007901e00d4064014) (lf 0x2a8130084035016008802a012) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xd506102d4144095) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x2dc1520a7) (lf 0x10007e83a81740b4) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1bc09e047) (lf 0xff07e83e41d60bb) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1b40d604d) (lf 0x13006802c014009404401c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x77831c17e09e) (lf 0x5e82d414a095) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x9c042017008803c012) (lf 0x6d02600b4018) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7f03500fc054) (lf 0xfd07683ac17a0bb) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x230038010006402c008) (lf 0x7502d80da036) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1fe0ee075836c1760ae) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xc8813805c01e) (lf 0x6b02d80ac036) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x8083f81f80e0) (lf 0x2fc07f030815c076037) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3881760b7) (lf 0x7582ec15805a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7f83581780bb05b82c814c098) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xc2013005801c) (lf 0x2dc15e0a7) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6c835c1aa0c9) (lf 0x1c20d806b832418a0a0) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6702fc14e09e) (lf 0x3e81e40b8038) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2d406e03601ac0c402a) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))))) (node (node (node (node (node (lf 0x4001fe0af) (lf 0x7c83841ae0c6) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x342135) (lf 0xda06703301960c2) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6a8274132095) (lf 0x17e07503580fe05b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x8083fc1fa0f9) (lf 0x5d82bc1560a3) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x7c82e416e0a9) (lf 0x1b00b80500264128088) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2b806402e013) (lf 0x7f833817e0bb) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7e03e00f8078) (lf 0xda05d0278136092) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2c415c0a8) (lf 0x3c80e4052019) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x1800ba05a02a013005801c) (lf 0x30817c0b601f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x4d02000fd01d80e006a024) (lf 0xfd07683ac1760b2) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x35a119) (lf 0x7503601ac0d505d01fc0f2038) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2f41620ae) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xc6013805c01e) (lf 0x3bc17e0af) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1b00b8050026412c088) (lf 0x1d406d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xd6067032018e0c2) (lf 0x9c03f01d00d805c01e) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7083641aa099) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0xe006a03200a8051) (lf 0x17e03f81b8076037) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3081740b6055) (lf 0xd40518270130095) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x26803b01c00d403a019) (lf 0x1fe0d705b82c814c09f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x38c1960c3) (lf 0x25006f01c00bc052024) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x36c18a0c3) (lf 0x27407f01e00ec06e01a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6b02600ac018) (lf 0xe005e027413409403e81b00bc05b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x9a03e41aa03801a80c8052018) (lf 0x4001fa05a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xbe03a80fa05c) (lf 0x6102ec14405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x1a807402a013) (lf 0x3e81840ba05b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6b02e80ac03a) (lf 0x26c03801b80c804c016) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5c02a813407e838419207f02f815c07e03b01c00d4058019) (lf 0x17e03f81840b603e) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x8083fc1fa0e1) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xc28108044012) (lf 0x5f00fa05c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x26c03e01d80e006e026) (lf 0x3ac1c60a3) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3081740a2021) (lf 0xd705f02dc16a099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7d03c81b00b8038) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x36c17e09f) (lf 0xfd07c83a01c20d8) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x35a15b) (lf 0x75836c19e0cb) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2fe0f8) (lf 0x7e83ac17809c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6d833c144092) (lf 0x6a8310132097) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x5d02d0074034) (lf 0xd404e026012a092) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6d02d00b4034) (lf 0xf907603ac1ae0d506182ec15809c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7c83841b2099) (lf 0xf405a02b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x8083841b20a1) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x17409a045) (lf 0x1f20d5062030c16809b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7c83641ae0d5) (lf 0xb805b82d4148094) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xea074836c18a0ba) (lf 0x3a817c0bb05902b814409a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x26c03e01c00dc04c016) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x7f02d80fc036) (lf 0x6d01fc0be057) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x34a149) (lf 0xc205b8288132097) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x27c136097) (lf 0x3fc1b40bc05d82dc16a099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7c02d8168039) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0xbe05b82c814c096) (lf 0x7f83e41dc0e1) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x34a157) (lf 0x5f82f417609b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7e835416807f03c81840be03f01d80d4052019) (lf 0x6a831016a09d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xd5062030816a0a2) (lf 0x14402a012c090045) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xbf01fc07602f) (lf 0xfd07c838416e099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x540260050018) (lf 0x6a832c186094) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2a805c02a813805c02c0110078038012) (lf 0x7e833017a0bb) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3bc18e0a7) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x288054026012008a042) (lf 0x1fc0dc03e01c00dc064026) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1a80a404a023) (lf 0x17e03f81ac0b6057) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x65831c144092) (lf 0x840120050009) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xbe01f40d603c) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x7c03800f0060) (lf 0x3f81f80f9070036016e0b5) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x26803801a80c8052014) (lf 0x16c0a6043) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1740b605a02cc144092) (lf 0x3e81840ba04d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xbf03a80fe05e) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))))) (node (node (node (node (lf 0x1b609a) (lf 0x31c18a0c3) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1f2079) (lf 0xe006a03200c0045) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1a80b4052025) (lf 0x19a04d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2fc15e0a7) (lf 0x9802c0108078038018) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x3a41920a9) (lf 0xba059827813809b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x340161) (lf 0x5f82f41760b3) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xee07603ac15a0a3) (lf 0xea067033019605b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x33015809c) (lf 0x1e80d4066015) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x36213b) (lf 0x6d01f40c205d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x192049) (lf 0x34c171) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x708364192099) (lf 0x6c8284132097) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xbc05b82d41520a4) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x1c80d4052019) (lf 0x1f40d803c01c00d4064014) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x9c02e0108078038018) (lf 0x36203801a80c8048014) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1c00d906b0350190098) (lf 0x7902a814808801d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7f83b817609f) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x2e2165) (lf 0x16a035) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x34817f) (lf 0xfc07682f416809c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5c82dc1660a7) (lf 0xec07583881940af) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1f00e006c8358190098) (lf 0x3e81e40b803c) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x6d82ec136093) (lf 0x6a033018a0c2) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7003580c0056) (lf 0x2c415c0ac) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3e41c20b403f81f00be03b) (lf 0x13405a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1700b505902a0144094) (lf 0x5700c005d02d015009801c) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x164036011006a029) (lf 0x344155) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x20007c03c80ec06a029) (lf 0x7683a81960ac) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5a02a00f2039) (lf 0x7001fc0be05b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xc405e02b) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x32218f) (lf 0xba05702b01560a2) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x26803b01c00d405a029) (lf 0x2c006102f016c03a019) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x8083e41d20d9) (lf 0x34816b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x28812408e045) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0xb901880a4032) (lf 0x8003fc1fa0f907483841b20b7) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x15602f015c0a4046) (lf 0xea05702b01560a2) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xf806a832417c0b705a02a0130056) (lf 0x1fe0fd07082f416a098) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3f41d40db06603141740b5) (lf 0x30817c03e817007602c) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x7c02d00f0034) (lf 0x3b415a0a5) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x34815b) (lf 0x3b01d60cd05d8288136095) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x8083f41f20e1) (lf 0x5f826c07f01c00dc06401f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x30817c0ae01f) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x344173) (lf 0xdb06a8320168098) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xf806d81fc0fa06101f80ec06a029) (lf 0x2ae03800c8058028008) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2c415e0a7) (lf 0x3581800b6055028813009604802280ec066022) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x186093) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x7f03800fc060) (lf 0x2b80dc032017) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x348161) (lf 0xff07e83ac1c20b7) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1f40da06b) (lf 0xf206102d8154070014) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1840bc05702a812007603801b80d4050019) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x3a81b60ce0658308174097) (lf 0x2ca155) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7c83641aa099) (lf 0x7f82fc1760b7) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3601ae096) (lf 0x5602a014a0a2) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xd5064831016a099) (lf 0xd806a832416a0a2) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x33a13b) (lf 0x7e03680f805a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x10806402e015) (lf 0x6a831013a09b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7082dc132056) (lf 0x26c07901f00dc06a016) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1b80a404e023) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x27403c01d80c805401a) (lf 0x6a03301900c5) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x26807901d80d405a029) (lf 0x6c832418e089) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x388176093) (lf 0x5c02c815403f81e40dc05f02d815409204401f80ec05c01e) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x30c10d) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x4001b607c) (lf 0xf906c835c0fa05d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xc8813005801c) (lf 0x31016f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xdb06a831017409e) (lf 0x17e03f818407c01f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xfd07c83ac1c20bb) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))))) (node (node (node (node (lf 0xff06702fc16e0ae) (lf 0xb805a82c8148094) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x358179) (lf 0x2ac06102d815c06e019) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x15602b) (lf 0x5c82dc16a099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x340171) (lf 0x2a006a025) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x36c1a80c5) (lf 0x7c8324152099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6b02a00ac028) (lf 0x1f80ee075835418a0c3) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5a026c130095) (lf 0x7c02d816a0b20540288130094) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5d0270136097) (lf 0xc205d828813605a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x2f81740b601b) (lf 0xff07e83e41d00d8) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6402e809003a) (lf 0x1c00da06401f40dc06c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x840120030009) (lf 0x8003841b00d0) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x14a025) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xbe01f4076035) (lf 0xfc03e01b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1fc0de02f) (lf 0x5200aa050027012406202c0148078038019) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x274136095) (lf 0x5401e4072037) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1e80d4066025) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x1c0060) (lf 0x3f80fc06e02f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xbc01e406a029) (lf 0x38816e0b5) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x18a045) (lf 0x17902f016c0ae016) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xbe05c02dc14c096) (lf 0xbe03800fa05b) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x75830816a092) (lf 0x38c18a0c3) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6a02d00a8034) (lf 0x3f41d60d806a830c176099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x13502a8148088014) (lf 0x7e83601aa0c905d82d0130095) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7c82e416a099) (lf 0x6b026c130097) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x7d03701b0078030) (lf 0x5a02b014a0a2) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1480280124088008) (lf 0x358171) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7e02d00f8034) (lf 0x1fc0f807003580f005f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1bc05e027) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x15402e01540a4044) (lf 0x3ac1c60c3) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x18c08e043) (lf 0x13401c00d4046014) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xeb05f02ec14609a) (lf 0x3580ec056023) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x156030816c0ae046) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x3e81840ba055) (lf 0x7502600d4018) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x4001fa06d) (lf 0x1f20d706a82dc16809c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xbf03f41b60d505a01fc0f206102f00ec06a029) (lf 0x19405a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2740bd01f00ec06401a) (lf 0x17c09e04b) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x30c103) (lf 0x6d83341960c3) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x362135) (lf 0xc305a0270130095) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3f817c0ae01f) (lf 0x1fa0d806b83541900bc) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2fc15e0ab) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x2b405e02e016c0a404a) (lf 0x1f80ea07003500d405d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2fc16003f81840b804f) (lf 0x7f02d815c07c016) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6d830c1760ac) (lf 0xf205c02a80e006a013) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5a82a414a0a3) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x35817d) (lf 0x1b40c6045) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7703a01c40c6) (lf 0x25003801800a404c024) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7c03200f0048) (lf 0x1e40aa05202200d4066025) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1840b2051026812c094) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x1d00d00648318188088) (lf 0x17e03f81b80bc03e) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x87013805c01e) (lf 0x3e41d60d505f82ec16c09b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7e02600f8018) (lf 0x7682a014a0a2) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7083641aa0c9) (lf 0x2f81740b604b) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0xbe01f40d803c) (lf 0x2a806102d815406a019) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x26803c01c00d4064024) (lf 0x3801ac0d406401780b6056) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x15c0a6043) (lf 0xd5061028813a095) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x13e01f) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x25406a01700b0056022) (lf 0x2ac05e02b814806e019) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x4001f20d503f80fc076018) (lf 0x2c2155) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x19a0ad) (lf 0x6702fc1760b7) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x26c06f01c00dc06402f) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x26803801a80c8048014) (lf 0x16003081700b604f) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1e80ec06a01d) (lf 0x3801ac0b604c01e40b6038) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7c83541920c4) (lf 0x328131) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2020f906d03501780bb05a82c80fe061) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))))) (node (node (node (node (lf 0xd6063) (lf 0x1c80a404e025) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1840108078038018) (lf 0xb4052025) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x13a01d) (lf 0x7903701b00a0038) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x320130089) (lf 0x2ac05e02b814807e01f) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x33815c09e) (lf 0x2ca03701a80a4048014) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7002d00c0034) (lf 0x1f20ee0758354154094) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xf906c83540ac018) (lf 0xfd070835c1aa0cd05e82dc16a098) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xec075838817e0af) (lf 0x1800a204e026012005c01e) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x3f817c0b601f) (lf 0x12c08e043) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x32011b) (lf 0x17007003200dc06c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2680fd070832417405a02a00e006a032) (lf 0xee07603ac18a0c3) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x12a03500b8056025) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x34219f) (lf 0x1bc0da051) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x26c03e01c00dc064016) (lf 0x6c826412e089) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x70028413c09c) (lf 0x308151) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x17c03e817006a01d) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x35c1920c7) (lf 0x9a02d81680a803e80ec070036) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x17e0b0056826807f03081780b6054029011c07e03b01a80a4048017) (lf 0x7d0360110078024) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x77038818c0a6) (lf 0x6a832416a099) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6c82e4132095) (lf 0xd60618278130097) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x2f2165) (lf 0xf905f02dc16a096) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xa38108044012) (lf 0x75836c1760ab) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x344119) (lf 0x7f83f41d80e1) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xd606a02e80a603a) (lf 0x7f836819c0be05d82dc15e097) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x1fc0de04f) (lf 0x26805501e00dc06a019) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5b01fc07e03b) (lf 0x34419e0c7) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3a41b60d506783141740a3) (lf 0x3f41aa0c905e82ec16805a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x30416f) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x2d80ec03e01b) (lf 0xf905e02dc16a0a4) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x35c18e0c3) (lf 0x34217f0b003f81740b605a02640fe06102f015c0aa05002480ec06e035) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7403841b00d5067832c19209b) (lf 0x2c007f030815c0aa04d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7003500ba05b) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x17403a) (lf 0x6a02d80a8036) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x310117) (lf 0xd806a83241580a2) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3f81840be04f) (lf 0x6a833412805a) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6c832418e0c5) (lf 0x2f815c0a6017) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x2a80d402a013) (lf 0xfe06e0360140076037) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x14409e047) (lf 0x7603ac1aa0c305d82cc138094) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2680fd07082e813205a02a00e006a032) (lf 0x15602f016c0ae046) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x6b826412e093) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x312115) (lf 0x10007c83a01b00b8) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x30a11b) (lf 0x358137) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5a02a014a0a2) (lf 0x1f00e006c8350190098) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xf405a025) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x3e81740b6055) (lf 0x1b409a04b) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2a812408a043) (lf 0x354128045) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3f41d80bc) (lf 0x15402e01540a404d) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x10007c83a01ae0d5) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))) (node (node (node (lf 0x7703a01c40a6) (lf 0xfe05f82e815c09e) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x16003081780b8049) (lf 0xf9070035417e0a1) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x3f81bc0d602f) (lf 0x1880a404e025) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xeb06a83101840b5) (lf 0x5f82e416e097) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x6c02a013) (lf 0xfa06c01d80e006a014) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x7f03580fc056) (lf 0xd405a026012a092) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x4600920350148080032014) (lf 0xf203c01c00d4064014) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xb705a8290132094) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x12601b00b804e022) (lf 0x2a805c02a814806a019) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x1fa07d) (lf 0x17c07003500fa06c) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0xdb065830c15c09e) (lf 0x7e83b01980bb) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2ec16e0b3) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a))) (node (node (lf 0x1e80ec06a02d) (lf 0x17006401b80d8061) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x26c03e01c00dc064026) (lf 0x1c20d706a832016e098) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x5f82dc166097) (lf 0x14a02d0138096045) (lf 0x1b405a) (lf 0x1b405a)) (node (lf 0x2a806402a013) (lf 0x1b405a) (lf 0x1b405a) (lf 0x1b405a)))))))
set_option maxRecDepth 65536 in
private def progC0 : Prog := (q (q (q (q (q (q (q (q (w 0x1600380050005 0x12761c00b0011 0x3a002c00d1d86 0x540094ec58022) (w 0x6400bc0171d8f 0x3b1c7648ec49d93 0x7c00e801a9d8b 0x3b2e01280229d93)) (q (w 0x3b22765cecb0041 0x3b2e01480271d96 0xc4010802f0059 0x3b3600e802f8066) (w 0xdc01a8ecd0055 0x3b2a766c035003e 0x3b2e01d80391d9a 0x104767c03f0079))) (q (q (w 0x10c7688eca9da3 0x11c0094ecb808a 0x3b2e7698eca9da7 0x1460298051009d) (w 0x12a76ac0510099 0x15c02a8ed59daa 0x16476b80489daf 0x7c76cc05d00b6)) (q (w 0x18401b803500be 0xc03180451db7 0x1ac03480669dbb 0x1b476f80649dbf) (w 0x3b86770800e9dc3 0x3b82037c06f0075 0x1cc0384ee180de 0x3b8e03c807700ea)))) (q (q (q (w 0x1fa772c07d00f5 0x20604280830102 0x1f404380811dc9 0x2247738ee29dcf) (w 0x3b82774c0790116 0x22c7714ee19dd2 0x23403e80829dd3 0x3bb6047808b1dd7)) (q (w 0x3ba60488eed1dd1 0x3b6c0498ee91dc1 0x262770c097012a 0x25c04dc09d0136) (w 0x4a774c09f00ca 0x28e0518eef8142 0x292774c0a31dd1 0x2ac0544ef18136))) (q (q (w 0x19277ac0ad1de7 0x3c0578ef79dea 0x3bee04780b49df3 0x2da77ec0b90151) (w 0x3bfe05d80b79dfa 0x30c06080bf0179 0x32c06480c7018a 0x35c06a80d28193)) (q (w 0x37206bc0db01b2 0x3c0406b4f0181be 0x3c040684f0181c2 0x3a407380e501c6) (q (w 0x3c407780ed01d6 0x3dc07a804d01e6 0x3ec07c80e1018a 0x38c07f80fc9e07) (w 0x40c074810101aa 0x3c407780eb01ba 0x3dc07a804d01e6 0x39c07280e1018a)))))) (q (q (q (q (w 0x4240834f05820a 0x39a084c0e90216 0x44408780d1021a 0x45c08a811301d2) (w 0x3ec07c811b0232 0x422086c11f023a 0x46c07b8119021a 0x3ec07c81230242)) (q (w 0x4940848f048213 0x3c0a084c0fb01f2 0x49c06b41098212 0x4b409581290222) (w 0x3ac09780dd0042 0x3cc078813101da 0x3d409a804d0266 0x38406280f7026e))) (q (q (w 0x43609c80fb01f2 0x3840628f0101d5 0x3cc09e813b01a2 0x3e407d80f501e2) (w 0x1340768141027e 0x51c0a28142826f 0x5340a581489e03 0x3c067818f009e07)) (q (w 0x53e0a8814f009d 0x3c0e06a80db01f9 0x5540a98f03029d 0x56c0ac8157029a) (w 0x3c020aac0f5009a 0x5560af815d02aa 0x59c0b2816302c1 0x5220b0c1690266)))) (q (q (q (w 0x5ba780c16d02d6 0x5cc07f814f02e2 0x3fc0ba41738292 0x5ec0bc817702de) (w 0x5b478281729e0b 0x3c020b9c17d01a2 0x5820b9c17d02e6 0x49e093817f02e6)) (q (w 0x49a0b0c1830301 0x612093c0d702c2 0x5cc093417381b2 0x3740c480d1030e) (w 0x36c09780f101f2 0x3cc07080eb01aa 0x3440938154824f 0x56c07781350262))) (q (q (w 0x3c407c80dd009a 0x3ac06a818b025e 0x31407a80f301c2 0x4f40c6813b01f6) (w 0x64c0c84127831e 0x49a0aac0fb018a 0x50409f819502aa 0x4da093c04d01da)) (q (w 0x66a093c197024e 0x41209bc19f033a 0x6040cc4181826e 0x3ec0c081268303) (q (w 0x436093810c824f 0x426093810d0211 0x6b2086c1a9034d 0x49c0d54127835e) (w 0x4ac093c1b1028a 0x6060db81b50366 0x6ec0dc81810219 0x6f40da81b30362))))))) (q (q (q (q (q (w 0x5640a5814d037e 0x7140e181c102ae 0x3040c7814f038e 0x732086c1cb0392) (w 0x614086418580ae 0x74c0e881cf01f2 0x754026815b01ea 0x4360ec811b03ae)) (q (w 0x4360ed810d0349 0x5040a9814d1e05 0x56c076815702b2 0x46c07a804d029e) (w 0x7040f081df0396 0x7a40f381e503c6 0x7d40f9418583d6 0x6460fb81898316))) (q (q (w 0x7fc0d381fd03f5 0x35406d820101be 0x13a0c9c1f70406 0x64a0cbc19f040a) (w 0x3e41048207032e 0x2f40c981f88327 0x6a607080c1034b 0x6420d6c20d0416)) (q (w 0x83c07c80e1035a 0x2f40fc82070422 0x7040f841c18182 0x8540e041cd8426) (w 0x86410b80ed03aa 0x86c0608061017a 0x7060e081cc8383 0x8840d381bf043d)))) (q (q (q (w 0x5640da80ff0446 0x73611280d501b6 0x89c10981cd029d 0x736114820b0396) (w 0x414030818b0325 0x3cc11680ea83b3 0x7d40ec41f5845e 0x8bc07882030462)) (q (w 0x76411541d981c2 0x20ecc22f03a6 0x7640e641d983b2 0x8cc11781d301f2) (w 0x73611a81d5020a 0x73602e81cd0439 0x70610d81cd0381 0x7360e2823703b5))) (q (q (w 0x8ea0ecc2390199 0x8fc11e41f5809e 0x9040fd81f483f7 0x91c12280510486) (w 0x816124804e83f7 0x4140cc820503f5 0x38407c824b032e 0x7ec0ec41fb849a)) (q (w 0x3e412580510432 0x8640ec81cc83b3 0x73607c824b00a2 0x6620e6c1cd0001) (q (w 0x754127823d047e 0x81c119825101da 0x2f40fc8219042e 0x93407082530182) (w 0x68c000821b0316 0x7320ecc03704aa 0x68412a803703b2 0x7360e68048839b)))))) (q (q (q (q (w 0x964070825701d5 0x65c12d81050332 0x97c12e41d980a2 0x7240c781bf04c2) (w 0x37410180e904c6 0x48411e82650462 0x8bc08280f104ce 0x38407c824b04d2)) (q (w 0x1740d180db01aa 0x92c0fd81d883f7 0x7d413541d981f2 0x7d60288205032e) (w 0x63c138826f04d9 0x994118820304e6 0x9e20fdc20701c2 0x83c13b420f84f6))) (q (q (w 0x9f41078274841f 0x9fc10ac13d0282 0x1e4140421d8346 0xa14115c283043f) (w 0xa1c0d8422d842a 0xcc0d582610512 0x4f4145817d01a2 0xa340d180db01aa)) (q (w 0x8ec116423b851e 0xa44145810501aa 0x92c149823d049e 0xa2c116821c845b) (w 0xa3c082824f047a 0x87606a824b0526 0x7ee02e821d03f5 0x92c12681fb03e9)))) (q (q (q (w 0x7620fac0e101f2 0x6820ecc21b03ea 0x76401b41d983b2 0x7660ec800083b3) (w 0x76612a81d90091 0x6b20e6c1d90399 0x7660f5829500aa 0xa6c14c81a9052d)) (q (w 0x7d600a829c8353 0x7ec00441fb803e 0x3e405e81f9032e 0xa840f3829f0182) (w 0x72c0fd81a883f7 0xa8c0d481d88353 0x766039821e8353 0xc415381d90549))) (q (q (w 0x87611281b70442 0x7d2116c0510552 0x5415541f58536 0x7c11d81f48477) (w 0x89c0fa822c83eb 0xa5415782ad0396 0xa8c07c82b30562 0xad40fa81a883eb)) (q (w 0x7c00a80288353 0x65c0fa800883eb 0x3e406080bd03f2 0xae415b82290496) (q (w 0x6920fac2bb03e2 0xabc06080e10396 0xa6414b8295057a 0x8b613a82be834b) (w 0x65c161823f8582 0x91e06d823e848b 0xb1413182470489 0x9140db42458062)))))))) (q (q (q (q (q (q (w 0x8cc113822502ae 0x93c124823c8493 0x7e410c820904a2 0x97e06782c70472) (w 0x9ae02882050591 0x9de00f80150595 0x8b213dc2770011 0x6dc166803101be)) (q (w 0x53a151c0db01aa 0x56416781d30546 0xace0e4818f05a2 0xb5415ac1ff05a5) (w 0x55c101814b029a 0xb640ad82d702b2 0x35406d82a30552 0xb2616e804e857f))) (q (q (w 0x53c10282c905b5 0xb2607081cb01f2 0x3840e582c9057d 0xafc15942bf85be) (w 0x6cc0da82df05c2 0xa4c147824f047a 0x6d40dd81268567 0x93c12882410366)) (q (w 0x88406f81bf047e 0x7c01882e30402 0x5640ab80d501b6 0x8cc0cb81b7059a) (w 0x89c0e580f90412 0x89c09382b2824f 0x9ea093c1cb01f2 0x6ec13541bb824e)))) (q (q (q (w 0x1541138127019a 0x6ec0d641bb81f2 0x6b412f41ad80aa 0x6920d6c05503f6) (w 0x6940fa41a5835a 0x14400f823a834b 0x3e4113821d0552 0xaf415782ad0396)) (q (w 0x7620d6c2b1052a 0x88401882e705ca 0xba402a8225036e 0xbac1568277040a) (w 0x89c02a80f9024e 0x6ee00080370342 0x1820d6c1bb0359 0x6b40d241ad835a))) (q (q (w 0x17c0d281a8834b 0x3440af82ec834b 0x9f417880ff05de 0x8940da8159047a) (w 0xaf411381cb049e 0x4f415b829f058e 0x7540ac8199037e 0x824119825101da)) (q (w 0x6a60fc8219042e 0x6a20d6c21305e5 0x89c0e58239035a 0x30415b829f058e) (q (w 0x6b60d480bc8353 0x92415d81ad0451 0x6ee125824f047a 0x6fe14c81ad052d) (w 0x6b20ddc1bf0375 0x6ea0d6c20d0416 0x2f40f341ad835a 0x6a615081e70352)))))) (q (q (q (q (w 0x99c17a81a90359 0x664117810503a6 0x3fc11182b48353 0x89417b815901b6) (w 0x8cc0cb82e3058a 0x7e417c8209040e 0x8e411380c101f2 0x74417d80e10496)) (q (w 0x76c18082ff05fa 0x6b612a81c5039e 0xc0a0d4c1ad0351 0x9cc01882a500f2) (w 0x6b61048193036e 0x72c11381ad0209 0xaf4157819901c2 0x6b617f8297052a))) (q (q (w 0x93c11e81570489 0x99c11981b7059a 0x89c117810503a6 0x6ee17d829f0332) (w 0x6640e7812703b5 0x55c16082a2837f 0x30c12b41d1844e 0xc0c03c83050062)) (q (w 0x844103830704e6 0x7d618482a101c2 0x8cc12781f503a1 0x4140e98267029e) (w 0x74607c8055045e 0x6ea0dfc1d1037d 0x6ee0008055037e 0x18412a81bb0359)))) (q (q (q (w 0x6a60d681a8835b 0x91c18681970615 0x37c0d6c24f047a 0x55c18782c50402) (w 0x6ee18882cd02b2 0xc6418b83150625 0x99c0df81ba837f 0x72c11782090466)) (q (w 0xc3c16282748377 0xc6c11381bf036e 0x74c18c83150396 0xc7c18e8159059e) (w 0xc94191817d0642 0x6640a082df05c2 0x93c11e81b3036a 0x89c149828f020a))) (q (q (w 0xc6418d83150396 0x6640e881ba83a3 0x31c18a8327044e 0x95418d83190602) (w 0x9540dd81a88377 0xca40d481a48353 0x37c0d6832a834b 0x55c18782c50402)) (q (w 0x6fc0db82cd02b2 0x72c0e882090466 0x31c18a8327044e 0x6a618d83190602) (q (w 0x9540248127006d 0x4093821a824f 0x49e0938060824f 0x6a2093c1270341) (w 0x49e0018255024e 0x732093c1270349 0x702093c32d024e 0xcd419941a5824e))))))) (q (q (q (q (q (w 0xce419b82790353 0x4fc19e833b030e 0x50409d813d067e 0x6b61a081050332) (w 0x81c0fb83450685 0x6ec0d641bb84e6 0x87c138802b0066 0x38407c8349068e)) (q (w 0x6b419841ad84a6 0x86c0d6832e835b 0x682093c1a3024e 0x692093c037024e) (w 0x49c0d14127824e 0x49e0938036824f 0x7ba093c1270341 0x49c0f64127824e))) (q (q (w 0x6b6093834e834b 0x49c1a881ad0699 0x35c0c4814e835b 0x37c079835701a2) (w 0x3e407d80e101ba 0x3d4078813d0276 0x75c0ea804d01da 0xd520c4c0570236)) (q (w 0x3c407681d50312 0x3d402681d703a6 0x4ec07d80570236 0xda0c4c13d031a) (w 0x5dc0b741898312 0xd7c1ae835b02ea 0x7f41b1836100a2 0xda41b380df06ca)))) (q (q (q (w 0xdbc101836d06d6 0x81c090811b01ee 0x3ec0fc82190246 0x30405e80c101f2) (w 0x4ec1b9837103ce 0x6ec1ac41bb827a 0x49c0dd81888377 0x49c0c483528313)) (q (w 0x6240d641898346 0x6b60d6821a835b 0x62409381ad0695 0x68c0c480368313) (w 0xdc0c481a48313 0xddc1ba81a58436 0x6f40a58180835b 0x55c0ac815306f2))) (q (q (w 0x4ec07c81cb029e 0x504030821303a6 0x3b40ea80010426 0x3d402681d702b6) (w 0x6b208dc37b0236 0x63c0c481270236 0x46c0c2411b834a 0x3e4093813b027a)) (q (w 0x63c06081c90312 0x46c0ee411b834a 0x49c0e480c1031e 0x46e10d81a50312) (q (w 0x49c0c4811b0219 0x43608681a0821b 0xe1208dc37f06fa 0x606039812780f2) (w 0x6141c1418584e6 0xe2c1c48386830b 0xe3c170838d0092 0x9fc14483930722)))))) (q (q (q (q (w 0x6041ca802b0066 0x626136813f072e 0x72402d81890309 0x3840c9418584e6) (w 0x9a40c481048313 0xe6a0c4c04900aa 0x6220c9c03f0082 0x16c1cf839d0326)) (q (w 0x64e1d081808313 0x6940c441a584da 0x62611783a301f2 0xe920c4c1890731) (w 0xe341cf804900b6 0xcc144839105c2 0x16a0d2c3950056 0xea41d081ad874e))) (q (q (w 0x2ec01a41bb870a 0x6fe02183ab00fe 0x1cc03c81bf0375 0xeb40dd81a48377) (w 0x696136813f072e 0xebc1b681a50311 0x99c1d180f101f2 0x4c40828121045e)) (q (w 0x62611a81d50762 0xaa0c2c1890309 0xeca0c4c0330302 0x9fc1da83930266) (w 0x69613681810056 0x9d20c4c1a50311 0x6ee0cb81a5876e 0xcc14483b90361)))) (q (q (q (w 0xeec0e081ba8383 0xef20ddc04900aa 0x73403241cd877e 0xf0c76f83c103a3) (w 0x7740dd41dd8716 0xc8c1e281ab0642 0x6ee136813f02fa 0xcfc1d081bb0311)) (q (w 0xca409d818d027a 0x6120c4c26d01f2 0x3c408280f90312 0x4c41178267078e) (w 0x9b411a81d50762 0x9b40c28380830b 0x8bc1d180f900c2 0x9d401883ca830b))) (q (q (w 0xc841e6825d01be 0x6261db8323030e 0x53c1c681890775 0x7041e781d304ce) (w 0x6e41e6804900aa 0xf440c383a103ba 0x4fc030826d0056 0x6e60248ed08313)) (q (w 0xf5403241bb87a6 0x1fc1eb80690116 0x10c01a80bb00f2 0x6ea0e0c141032a) (q (w 0x6220ddc33f0382 0xca409d813d0376 0xf6c0cc814107b2 0xf220c4c0f9065a) (w 0x6240c241898312 0xce41ef8332830b 0x6261f283e307c2 0x8840c780f907cd))))))))) (q (q (q (q (q (q (q (w 0xc840e081888383 0xac191833b0066 0x3941f4839700c2 0xfb40cc826907d6) (w 0x6ec13481b88313 0x6260dc81888373 0x3e40c7818907b9 0x6160c481848313)) (q (w 0xfba0c2c18500b9 0xe440b683f307e2 0x98c1fb83f50292 0x3e40fb8203068a) (w 0xac01980e1073a 0xfe41274189872a 0xfec0dc80828373 0x6e6024824b029e))) (q (q (w 0x6ee01f83fd0735 0x99c03c81bb0371 0x6220dcc213045e 0xebc1ce83a90372) (w 0x16c0e4839f07fe 0xa0c0934189867e 0x10020dcc3a1024f 0x101420141b98372)) (q (w 0x101c0e080dc8383 0xac0198409068a 0xe840708127072a 0x7740dc41dd84de) (w 0x9bc10980f10742 0x9bc0dc81888373 0x3e4000826d0426 0x7541d881310746)))) (q (q (q (w 0x93411780f1046a 0xa4c11981428313 0x102c11e41b9828a 0x7740dc41dd84c6) (w 0x3740a4840d029a 0x3760b481ff081e 0xa241db80330429 0x94402881d5049e)) (q (w 0x66409d82430822 0x3760a480dc8293 0x52609d813d0825 0x8cc0ac823d029a) (w 0xf3c14783f104ce 0x105414441b98222 0x7b40dc41ed8362 0x4f40be81ab0252))) (q (q (w 0x3720dcc24b0276 0x6541ed80f90372 0x92c094815d02be 0x4fc0be81ab0362) (w 0x66409d813d0282 0x105c087816e81bb 0x10740ac841b0832 0x107c14883f70296)) (q (w 0x43c06e410f81f2 0x37402440dd8496 0x10c01a84210176 0x84c0a083d9032a) (q (w 0x934196800104da 0xf1c21183e081bb 0x44420a8425079e 0x84c0c78427075e) (w 0xac08780d0821f 0x10ac1cf81270852 0x10b20afc33f00b6 0xac0198289084a)))))) (q (q (q (q (w 0x10bc054416f824e 0x6e605d843100fe 0xeac01a81b902dd 0x84c021813f072e) (w 0xe5c0b7815e82df 0x100c101415f827e 0x63c11780f101c2 0x10dc097416f886a)) (q (w 0x7b6010843b0872 0x8bc07981ed02dd 0xa0c03c83b10262 0x3e40b7843282df) (w 0x1c40b7815e82df 0x75421383af0002 0x8bc11a80f10746 0x5be1d4843e82bf))) (q (q (w 0x3840f6c16f0879 0x11041f1833907f2 0xcec087803307ca 0x2ec0dc81270056) (w 0xd4021813f0252 0x410981950282 0x43e0c7813b027a 0x662087c10f067d)) (q (w 0x6e408741b98662 0x63c087815e821f 0x852087c0f90886 0x92c0cb824f01aa) (w 0x7e40cc813b01f2 0x57e228821904a2 0xca4187815f089d 0xf6c0cc805b0886)))) (q (q (q (w 0x40af844c82bf 0x81c1f181d5084e 0x11540fc8453042e 0x3040cc814108a2) (w 0x115c0af844a82bf 0x57e0cc8459049a 0x1174080845b032d 0x3440bc817702d6)) (q (w 0xfa4109824d0756 0x118c23083d308be 0x48407c800f08ca 0xfac0dc80008373) (w 0x84c22c845508ce 0x6e623480bd03f2 0x7be22c810d08d5 0x6e610d81ef0371))) (q (q (w 0x1fc21f847308e1 0xea40f7846e83df 0x11d41cf83ff073a 0xcec1df81ec83df) (w 0x1ac1e0847700ca 0x3b3a0f6c4790842 0x7d40f641f587fa 0x2a40f681ee83db)) (q (w 0x4420f6c47b0176 0x11fc07580d108fa 0x7bc0f641ef803e 0xfdc24080430272) (q (w 0x84407c80e10906 0x86424284530882 0x2f40fc820706de 0xfa417584870182) (w 0x7b61e982b108be 0x6e20f6c1ed08d9 0x6e622c824d03da 0x57a0dcc1b904a5))))))) (q (q (q (q (q (w 0x86a0afc0c10372 0x57c224415f82be 0x57c129415f821a 0x57e0af803682bf) (w 0x11120afc15f088d 0x43a0afc10d02be 0x372086c10d02be 0x3740c440dd821a)) (q (w 0x17206ec15f021a 0xdac0e040dd81ba 0x7242458345080e 0x3c4136805b04de) (w 0x1074247410d845e 0x194087848c821f 0x125424984910126 0x126c24c8497080e))) (q (q (w 0xec007848b093a 0x432087c269093e 0x1284032410d821e 0xea087c3c100d6) (w 0x43e05d80a9021e 0xeac087c10f0069 0x4360c4810c8313 0x6e61d483f9087d)) (q (w 0xf1c1ff81b90671 0x128a0e0c22f0746 0x7b40e041ed84d2 0x2ec015833b0066) (w 0x16c2158035024e 0x110c0c781890756 0x706021815f01f2 0xcb402181c10219)))) (q (q (q (w 0x1222086c15f01f2 0x4360af80f9021a 0x122c1a281890949 0x3e419f826d04de) (w 0x70602e818f0276 0x109c20a81890951 0x129a0c4c3af01f2 0x4ec07c833f0312)) (q (w 0xf1c078805d027a 0x6261d88131045e 0x43e1ec8195021d 0x12b20f6c10f0955) (w 0x43e1968443021e 0x43e196810f03d9 0x6260af810f0311 0x3c409881890381))) (q (q (w 0x57c087822f0762 0x436087810c821f 0x372086c10d00b9 0x3740c240dd821a) (w 0x46a06ec21b02be 0x37401b40dd81ba 0x43606e81a281bb 0x422086c10d0341)) (q (w 0x12c40274109821a 0x12d406b810f8966 0xdb40fb811101be 0x12dc07080f9075e) (q (w 0x50409f81290062 0xb4a08dc22f0332 0x12ec25c828706ce 0x12f40fb8427075e) (w 0x57e078814f0796 0x57a0c2c151097d 0x63c07c81d3030a 0x57e19d80550442)))))) (q (q (q (q (w 0x88402a815f0235 0x184024802b031e 0x131426184c104da 0x8bc266411b898e) (w 0x63c0af84ca82bf 0x13220afc0e1099e 0x133c19680e102be 0x1740af811a82bf)) (q (w 0x1184231411b821a 0xd8418f818702ea 0x6bc26a80d282bf 0x354069815e81a7) (w 0x15426b805101b6 0x12ec1e580df09b2 0x18402a836d0222 0x1374068800109b6))) (q (q (w 0x34e07c832d09ae 0x9b41cb80d309a5 0x34e07283eb0056 0x13840db84bb04e9) (w 0x9e427284e300aa 0x61c0be811108ba 0x824094814909ce 0x13a409e818d0276)) (q (w 0x81c104836d09d6 0x137a0a4c4dd09da 0x49419684dd0292 0x13bc13680f9040e) (w 0x34a0afc33f04da 0x94407683af02be 0x81c0908131090a 0x7e422982190412)))) (q (q (q (w 0x94c07c8125017a 0xeec27740d389e2 0x11c41eb415f87f2 0x6140af41858176) (w 0x4fc01a817d078a 0xf6409d813d0086 0x6641ed8141032a 0x864136825101da)) (q (w 0x65c279843c82bf 0x93a0c2c4f506ce 0x98427b8197076e 0x6240c24189850e) (w 0x13ec27c41858672 0x62619d84ff09fa 0x140427e81890309 0xcec21385050a06))) (q (q (w 0x6ac10380c101f2 0x4fc094817d078a 0xf6c0a0813b027a 0x94407685070332) (w 0x85c015844107c6 0x2f40fc84530432 0x2f40c2815e830b 0xdd4092832d04a6)) (q (w 0xdd40af80d282bf 0x143428540d38a12 0xe2c0d6415f85ae 0xfc21f839b0752) (q (w 0xd4024850f0176 0x142c10c848504da 0x61628880430756 0x5d4279817708c5) (w 0x3e428980df087a 0xb340a383ca8313 0x4440d581888357 0x38c28a418980a2)))))))) (q (q (q (q (q (q (w 0xdac074810301be 0x6ac0c441ab81f2 0x30407c805506da 0x3440bc817b06de) (w 0x6ae28c85168313 0x1840c381ab0311 0x824090844104a6 0x142c0fc84530432)) (q (w 0xeac1cb80010a36 0x62618780f9065a 0xcb426e81490a3d 0x7e410380f9024a) (w 0x86412884530262 0x52428e4149817a 0x143c0fc820706de 0x94c13680c1017a))) (q (q (w 0x5240c44149867e 0x3ac27d80d68313 0x6ae070852103ee 0x6b406841ad8a0a) (w 0xfac1cb8523023e 0x84410380ed01ca 0x63c07c81f90432 0x7d429241ad8a16)) (q (w 0x4c41b785270092 0x7e42298209040e 0x63c07c8253017a 0x63c0d781ac835f) (w 0x135c0d68188835b 0x14420c4c4dd09da 0x6260d681490312 0x6b40a481890309)))) (q (q (q (w 0xdd40a4815e8293 0x14a411741498a12 0x36c0bf415f8332 0x3ac0bf843c82ff) (w 0x14b40d585210a2e 0xdbc070848307ee 0x58410882070882 0x61c0fc84530a32)) (q (w 0x14bc09f80bd0252 0xc3c07c814104a6 0x4a609e818d0276 0x57a094c1290a55) (w 0x4a40a441298252 0x4a40694129821a 0x34c26840d3821a 0x34e069821a81a7))) (q (q (w 0x12ba08dc0d30235 0x34e069810d0236 0x422069c0d30435 0x14cc29880d381a6) (w 0x46e08480ce8213 0x14d40e2811b0199 0x43406680c8819b 0xbac08485368193)) (q (w 0x322066c53904b2 0x32477f40c9819a 0x14fa064c4371d8e 0x3bd42a041099dea) (q (w 0x42608d81088237 0x27c2a181090a79 0x14ea084c109008e 0x322084c5450212) (w 0x3bea064c5470212 0x32405940c98192 0x2c605980b08167 0x2c2059c0790169)))))) (q (q (q (q (w 0x2c477c40b18166 0x29e05880a68163 0x2c62a480a71de1 0x2ce2a6854b07ad) (w 0x10fa064c0b30075 0x15542a985510a9e 0x156404f85570076 0x426054800f0ab6)) (q (w 0x42208dc55d0151 0x15842af85490236 0x15941eb41098ac6 0x156c2b3811b8106) (w 0x15a4094c03b001e 0x1940a481088293 0x15b42b541098ad2 0x15a403284a1013e))) (q (q (w 0x57e032856e8293 0x5fe2b980930ae1 0x5220afc17f02bd 0x15dc2ba414982be) (w 0x15e40af814882bf 0x57e1df80648293 0x15f4056815f0af5 0x2ac03241858152)) (q (w 0x6120d5c0890313 0x6162b4800f0356 0x1604049857f0075 0x6be0d680a4835b) (w 0x160a0e0c08b0149 0x71604183d70b0a 0x70603c81c50381 0x161c0f6c5530075)))) (q (q (q (w 0x7ee2c2858883df 0x7ea100c08907ad 0x162c04680830402 0x16341fa842a841b) (w 0x9c42c8858e842b 0x85610e8214843b 0x8561ca82150419 0x8762b185930105)) (q (w 0x85604f821d0429 0x8a62cc85970b29 0x156c2cd82290429 0x167c2ce800e842b) (w 0x168411482148453 0x15f4054800f0b46 0x8561be80a50aae 0x8a62a9855b0235))) (q (q (w 0xec00782290b49 0x8ee03c82298152 0x13fa122c5a7066d 0xc40f94245848a) (w 0x6da12bc18b0493 0x91212bc03104ae 0x88419d803104ae 0xba41f283e30966)) (q (w 0x7da122c4110a0e 0x63c11080e1048a 0x86c0d085a9048b 0xdc02d802b04da) (q (w 0x16ac12b806084af 0x16b42cd84310b2a 0x3c11485a10b5e 0x15a42be80a90b62) (w 0x158c1144257872a 0x97e2b481aa8453 0x95a114c25f0451 0x8a411d42298452))))))) (q (q (q (q (q (w 0x8a410a422984be 0x7be10a81ee842b 0x27a0e0c1ef0381 0x7bc2d941ef8ada) (w 0x19210ac5b500ca 0x5fc2ad85690b6e 0x15a40bf821482ff 0x6ac0bf81c082ff)) (q (w 0x5fc0d7417f8ad2 0x5fc0c2417f84be 0x2a42dc800e82ff 0x97c0d7817e835f) (w 0x3bd40bf814882ff 0x15e40a481088293 0x322084cef502fe 0x52405841498212))) (q (q (w 0x4240bf80190af2 0x2c477440b184be 0x3bd42b481ab0ad2 0x42477041098b76) (w 0x5fe05d80a88293 0x16fa0d7c00f0b7a 0x17020e0c48d014e 0x1942e280a90b86)) (q (w 0x6ac1de846f077e 0x172c04f85c90b8e 0x3b1a10ac03b001e 0x27a114c0b50b9a) (w 0x22404d823b8b76 0x95e05a8ef90146 0x94a114c2570451 0x9de0fc826b8472)))) (q (q (q (w 0x6a13dcec908f5 0xd2151c01f0b9e 0xacc13d42b38546 0x9ec13b427b8ba2) (w 0x173400942778086 0x9de15982768567 0x174c01d80390b96 0x3ec2ea8020856b)) (q (w 0x121c29a80cf0066 0xafe11c85d703ce 0x1764160c01f0035 0x7e422985d10262) (w 0x11416382be858f 0xafe2e680130086 0x8c42ee801d0bb5 0x742f042c78bbe))) (q (q (w 0x10d416482c68593 0xb4600f80ea858f 0x178a169c0e1003a 0x176401081a105a6) (w 0x114c108813105af 0xb1a16cc5e503f2 0x17a42f38eeb05b2 0x162c04485530152)) (q (w 0x3b4c2bb85eb0086 0x17b41a285990126 0x17ca163c5f10bde 0x1fc04585f50916) (q (w 0x2ec00a817f07ae 0xa0c2fc85f685b3 0xb762fd806485b7 0x3bd42b482dd0939) (w 0x7240aa42dd8506 0x86c17881a085e3 0xbc602e805f00b6 0xbc2179c56300fd)))))) (q (q (q (q (w 0x18042ff85fd05e6 0x540bf8ec70c06 0x3be2178c06f0176 0xbc2183c605077e) (w 0xefc3048607060e 0xbc630686050c16 0xc1e2b18589087d 0x17d4054430b8c1e)) (q (w 0xc2a189c0ab087e 0x10fa185c3d70626 0xc2a18ac0bb002a 0xc2e2da8587062a) (w 0xc2a18ec00b0c21 0x5405d8ec7063a 0x1734001430b8c26 0x185c010432b8c2a))) (q (q (w 0xa8e01c82a2865f 0xa8e2e882a30075 0xd401982a3065d 0x11402e80370056) (w 0xc00986070086 0x3413842a38b9a 0xcbc151432f898a 0xcbe04480648547)) (q (w 0x3bd42e085610c32 0x2c04e83d68663 0x22419981288667 0x187430d856900ca) (q (w 0xcc2094c0a30ac6 0x1272094c61f0252 0xcc4094433184de 0x2d409482a28253) (w 0xa8e094832a8253 0x1854195cec30c41 0x4a424e41298252 0x4a609482a28253))))) (q (q (q (w 0x4a605a81290939 0x188a094c1290615 0xa151c0bb07aa 0x1854185cec30c4a) (w 0xea198c0b5093a 0xcce31480a90c4e 0x170430c833300c9 0xcd603e861c8667)) (q (w 0x18aa199c3350665 0xcca19ac5af1d86 0x18b47774333866a 0xcce19a8332866b) (w 0xcca19ec06b1de5 0xcce30f849d067a 0x181c2a480a70939 0x78e13781e3070a))) (q (q (w 0x78e05a81e30665 0xa8a0f1c1e30661 0x4a20f1c33d03c6 0x4a4178412983c6) (w 0x78e09482dc8253 0x78e09481e305b5 0xa0c03c81e305b1 0x4a416341298252)) (q (w 0x78e01d85cb001e 0x18ba0f1c1e3057d 0xa8e24e85f10c62 0xe42e582a303c5) (q (w 0x9da0f1c2570076 0x18cc04f42778ba6 0x3b0c15f8002857f 0x179c05442c78c6a) (w 0xb642f542d98b16 0xb6e31c863685b3 0xb7404f42dd80c6 0x2dd8c76))))))))))
private def deltaC0 : List (Nat × Nat) := [(2,0x7f83e41c20db),(11,0xff075833816e0ae),(23,0xdc06c03101840aa049),(40,0xce81880a4032),(55,0x1d40db0670308174097),(64,0x3a01c40bf05c02dc1640a6),(77,0xe206d833c1880c3),(81,0x3fc1760af),(83,0x7603a41b60c5),(88,0xfe07c836c1a80bb),(89,0x74038819e0cb),(91,0x7583881840b5),(100,0x7403881b60cf),(102,0x1fc0fc05d02d015007c),(105,0x3f81680a803f80ec06a029),(107,0x6240c6012),(110,0x3f81c00b405401fc076035),(132,0x7c836c1a80bb),(134,0xfe07002d015003b),(135,0xb281880a4032),(141,0xe8071033818c09e),(147,0x7c83541920b8),(148,0x7f83e41b60d5),(155,0x6840fa03c),(164,0x3f01f20ea070036c1ac0d406482f813e06c),(167,0xd281880a4032),(170,0x7d01d80e006a029),(175,0x6b831c144092),(176,0x31a127),(183,0x77038818c027),(185,0x312145),(191,0x1d60b2),(192,0x7c8324170099),(194,0x7c836c1ae0bb),(196,0x38c184092),(200,0xb204d00aa05301c00d4064024),(201,0x7c832416e099),(203,0xd081880a4032),(210,0x1460318138090047),(212,0x14602b013808e045),(213,0x1c6092),(214,0x36c19e0c3),(215,0x3ac1b6093),(220,0x77038808e027),(221,0x6b8354192096),(223,0x7402980fe06f),(224,0x1d80ea070836c1b00d5065832418a09b),(226,0x1fc0ea074038819c0c6),(230,0x35c186096),(232,0x6b828812c092),(236,0x8003e4192099),(238,0x15602f015c02a013),(241,0xff07c03a81d00e006d83581aa0c8),(246,0x36c18e0c3),(247,0x7783ac19c09e),(250,0x35c1aa0c9),(253,0xef05b02a014e0a2),(256,0x7703a018c0c3),(258,0xd601880a4032),(262,0x1d00c606182d81660a8),(263,0xa3813805c01e),(266,0x1b60d706a83381900ae),(270,0xf9071031815e0a9),(271,0x8003e41b00c9),(276,0xff075836c1aa0c8),(277,0x8003e41aa0c9),(278,0x9c0480238108044012),(285,0x6d83381760ae),(287,0x960480238108044012),(290,0x1840aa04901a80c8052019),(291,0xc604b024011c084012),(292,0x1640310154092024),(299,0x7f836c1900bb),(303,0x38c1b60bb),(309,0x2f00f8),(315,0xff07c03a81c20db06a831017404a),(317,0x1a107e03a80dc04a),(337,0x3e01c00d606a83201880b5),(345,0x1fe0ee06d83541880ba),(346,0x7f83e01d40e106d83541900ba),(351,0x6702fc15c09b),(352,0x16a03701b00d604a),(355,0x1fe0fc07c038015c09b),(356,0x7502d00da034),(360,0xb201b00d6024),(361,0xb201ac06a029),(363,0x1700b203a81c00c805a02a00dc06c),(364,0xea07103381980cb05d02d8168092),(365,0x17c0b805b829813e099),(366,0x7f83bc1d20ce05c02dc15c099),(377,0xf907703881520a6),(387,0x7c83b81d20e206302d815c0a2),(389,0x4001fe0b7),(393,0x3b818c0a3),(394,0x7f83ac18c0a6),(398,0x7f833c1740b6),(405,0x4001fe0bb),(407,0x38c144092),(410,0x3fc16e0af),(414,0x16e0a3),(1889,0x4001fe0cf),(1890,0xff075836c1740ae),(1891,0x3fc1d60be),(1892,0xb501b80d604a),(1893,0xff07e03e41d40e006d835c1a809f),(1894,0xea07003200dc055),(1895,0x3601ae0c9),(1896,0x3e41ae0c9),(1897,0x7f83b81b609f),(1898,0xfa06c03101700a4032),(1899,0x1f40d8062030815c0aa032),(1900,0x7e035816c06c03101840aa03b),(1901,0x7e03a81c00d606a02e816c06c),(1902,0x10007f83f01d40e006b035017409f),(1903,0x5f02dc146096),(1905,0x1f20d006483181880a8),(1906,0xbe05c02dc1640a9),(1907,0x1f20e807102dc1640a9),(1909,0xe806302dc1660a9),(1910,0xc906182dc1660a9),(1911,0x3fc17c0af),(1913,0x1640a3),(1914,0x1760a3),(1915,0x308176092),(1918,0x38816a093),(1921,0x6302700b803c012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem readyC0 : fits4 (runProg 6 (evenMask 217) (sCollective,get4 sCollective 0) progC0).1 deltaC0 = true := by rfl
private def bankC0 : Store4 := carry4 6 sCollective deltaC0
set_option maxRecDepth 65536 in
private def progC1 : Prog := (q (q (q (q (q (q (q (q (w 0xb7619a800b05b9 0x15dc31e82dd05b1 0x18fc2f680930026 0x19042e6862f0b32) (w 0x3c12b849d0be2 0x4a401d85cb0546 0xb1e16c82c685b3 0xb1a16cc5730c81)) (q (w 0x3c094825705b2 0x172c1638276858f 0x4a412b803b0072 0x4a413b81e284ef) (w 0x4a40f182b483c7 0x78c11441e384ae 0x2c0f1821483c7 0x3b4c32142158142))) (q (q (w 0x95e2e383bc8453 0x2c3228257013d 0x3bda12bc2d90566 0x28c2b4855b0afe) (w 0x95a13bc00f0076 0xec00785cb04ee 0x2ac32341e383c6 0x15a42ad809f0166)) (q (w 0x95e051800f0076 0x8a20f1c25703c5 0x78c10a41e383c6 0x123210ac64903c7) (q (w 0x170c0324229863a 0x6ac12b80a884af 0xc7404f425780da 0x192c13b825684ef) (w 0x17ec12b822884af 0x95e050864c8453 0x194432782570451 0x19a114c12903c6))))) (q (q (q (w 0x194c007806f057e 0x193412b800b0112 0x9de31480a90252 0x194432782770451) (w 0x314016422983c6 0x7c00e802c8567 0xafe15a847a856b 0xace10882bf0565)) (q (w 0xfec11c82b303f1 0x1524053843707ae 0x3e432b42b38caa 0xafe21a82c90bbe) (w 0x1782163c01f0059 0x4bc16542d9858e 0xb7416c42dd858e 0x48416c82be85b3))) (q (q (w 0xad215fc1f90422 0x14d216ec0bd017e 0xafa178c65905ba 0x1f429780bd05e2) (w 0x197432d831d0652 0x3c23284370252 0x198c24586610cbe 0xbc62a58312857f)) (q (w 0xec33285eb0a9a 0x199a198c6510bf6 0x2a4199c0ab0112 0x1954178433f8b42) (q (w 0x78c3348665091a 0x3c2d6803b0ad2 0xbc6178833e85e3 0xbc60f182f10661) (w 0x19540f182f1057d 0x19aa15fc03b091a 0xcc415f433183c6 0x152c15f82b2857f)))))) (q (q (q (q (w 0x94c01d8331091a 0xacc11442b38252 0xe4325422985e2 0x18cc15f827a857f) (w 0x18d4336800303f2 0x27c02181e30cde 0x4a431a42bf8016 0xcfc15f433f8012)) (q (w 0xd212bc2570566 0x2f40fc85d10582 0x19cc33885df086a 0x4c05480430c52) (w 0x173433a866f0356 0xec01c85f103c6 0x95a15fc2b305e2 0x9da12bc129057e))) (q (q (w 0xacc17882bf04ae 0x8a612b822884af 0x8a2094c12904a5 0x4a410a41298252) (w 0x152410a81c0842b 0x19dc00785d30076 0x6ba094c1e30252 0x19e421f41af8252)) (q (w 0x70403241c18156 0x1fa10ac67b013e 0x8a608d85fd0cfa 0x6402382290429) (q (w 0x4a476380bb002a 0x78e0f186510bf6 0x4a42da867f0661 0x4a609481e28253) (w 0x522094c129035d 0x1a421f41498252 0x15342a581af8156 0x15fc0f1806483c7))))) (q (q (q (w 0x1a040f1803a83c7 0x24c2c0860b063a 0x78e0f1809e83c7 0x25c04a86831dc5) (w 0x2c341865c812b 0x25212bc07d042b 0x25603c809f04ae 0x1a1c342855f0aa9)) (q (w 0x197213bc68b0d12 0x18b403e809f0a96 0xafe04485868567 0x1fc15fc2bf0cb9) (q (w 0xc74160c0a10b26 0xbc415942f18d1a 0xacc01d42b38026 0x1f404782148567) (w 0x18c10a82b2842b 0x4a408485630026 0x1a3c10a8276842b 0x27c03286930d22)))) (q (q (w 0x424007803b0d2a 0x8560d785490252 0x9de2c3854b0075 0xace044809b013d) (w 0x9de04b82b304ed 0x11bc00785a30d2d 0x1a742d7869b0d32 0x2ec11442f18d3e)) (q (w 0xcc62b985811d8e 0xbc605d833105e1 0xcfe07c80fb01d1 0xc5a19fc33f0341) (q (w 0xd2e18c831b0d42 0xf1c077834b067d 0x1a8a077c0f5009a 0xcfc01b433f80ae) (w 0x1a9c3528061067f 0x3be1a580ee8697 0x12da1a6c6a90491 0xc412481f70316))))))) (q (q (q (q (q (w 0xd3c1a6434f81c2 0x88401886ab01c2 0x1ab41a7c18f069b 0xd4629b82eb08f2) (w 0xbac184824508ed 0x14da122c47908da 0x9141a84245848a 0x3ba122c46d08ee)) (q (w 0x2ac35886af048a 0x1854114861f011a 0x1a541fc85af0712 0x3c1de846f08ca) (w 0x18b4194858100de 0x10fa077c009055a 0x3ba175c08903da 0x424777860f05d6))) (q (q (w 0x4a476885730142 0xd4603c858681df 0xcc619883510629 0x1aca1a8c0611db1) (w 0x6021a9c2670d6a 0xd541a943558d6e 0x3b541a586b901ea 0xc9c29c86bd0d76)) (q (w 0xd4c1a843538d7e 0x19741fd83f9006e 0xcfa1a8c0790452 0x1b0219fc4b3026a) (q (w 0x1b0a1a9c2e501c2 0x173c07543598d8a 0xd941ac4365803e 0xd4e1ac835286b3) (w 0xd4a1b7c0310569 0xd4c19f435386de 0xcfc01a433f808a 0x9163578061048a))))) (q (q (q (w 0x1b242cf86c70011 0xcfe34a85ab0b22 0x10c42de833f0489 0x8a2122c065072a) (w 0x161c32e433f8112 0x4c346831d0c1e 0xc741a9833e86a7 0xcfc122433f8026)) (q (w 0xb062b182c0848b 0x702122c2c10489 0x162c04f85870142 0x18b40e082448383) (w 0x2847778009055a 0x9162b986950b02 0x1bc007824506a1 0xbac15680450c5a))) (q (q (w 0x3bbc30785730212 0x1a8401542458142 0xf8c03082c1806e 0x8e41a8c453067f) (w 0x10fc1fc8049007e 0x4a477780bb0c1e 0xdc606b819686a7 0x1b34365837101a1)) (q (w 0x1b4427043718d9e 0x1541ba823886eb 0x93c1bb837086ef 0xfec21f437187f2) (q (w 0xdde1bb819686ef 0x864128837706e1 0x16c02c823903f2 0x15401b805f04a6) (w 0xdde094806086e3 0x18b4307837706e1 0x1b4c77780a30142 0x1b541b8835286e3)))))) (q (q (q (q (w 0xdee1b7802a86a7 0xe0611c81f90422 0xa721c1c6a10d85 0xe0c01443838706) (w 0xf8c1c183808707 0xfc030823908a6 0xbac03783bd07f2 0x4a477780a10c1e)) (q (w 0x1221c1c0a30b02 0xdc41c1437186e2 0x94c1b8835286e3 0x4a41a9824486a7) (w 0x91419842458b02 0x3bbc30782eb0b02 0x3ba122c3530142 0xbc2077c353048a))) (q (q (w 0xab4004824501de 0x42477780a10dae 0x9da077c12906a6 0x852122c12901de) (w 0x85634686d9048a 0x4a122c00b013d 0x852122c0ef048a 0x25c1598109048a)) (q (w 0x1b6c0d5843e842b 0x15a436e42778d02 0x6b477980648567 0xbae0568646835b) (q (w 0xef436f82eb0359 0xbac15942eb8c16 0x182c1de8093063a 0x1b841a880bc8567) (w 0xef41fc803f016e 0x2ec00b85b50dc6 0xbae04f81291d8e 0xf04178c6e500cd))))) (q (q (q (w 0x3b7c198815e8663 0x1b9c1de4331877a 0xd4419843518dd2 0x2c050809e8663) (w 0xd4c19843538dd2 0xef401f8ecc8663 0x3b2401a437180de 0xe460fc83838ba2)) (q (w 0xe437583910cd9 0x27c1df803b077a 0x1fa1c8c0130086 0xb1407e43998752) (q (w 0x1bb407e83ca81fb 0x1b3410d83450dde 0x1bcc378808f07ea 0x10fc1fc858708e6) (w 0x1bd41d486cb04da 0x16402a83a7073e 0xe9c07e839881fb 0xe9605b86e081fb)))) (q (q (w 0x121412883a501f9 0x8e40fc82190412 0x2ec37b803700be 0x3f62da832900b6) (w 0x3f21d2c6e30d19 0x3f634686f9074a 0x1bea1d2c0ef0df9 0x9b21d2c0ef074a)) (q (w 0xb341a287010dfe 0xb1410d87030726 0x1c2438387048727 0x1c44387870d0e16) (q (w 0x1f438943ad80fa 0x18a41d983ac8767 0x1c541d68392875b 0x11f4171802c8727) (w 0xeb41c943ad803e 0x3e40284393856a 0x17c1db81a0876f 0x65c1dd83928777)))))))) (q (q (q (q (q (q (w 0x7e410c82110412 0x3aa1c9c2390e2e 0x7c00e83bb8e32 0x7c1e28392878b) (w 0xd402f806100aa 0x4a40778049006e 0x16e404f81ac8727 0x3a057c71b015e)) (q (w 0x8ec07740af815e 0xf26009800b035b 0x2be07783c9015d 0x8621c9c0af0725) (w 0xf2411c43c980a2 0x1641e6c01f0793 0x12402d805f00aa 0x2bc1eec061006a))) (q (q (w 0xe4a057c2530252 0xe92057c253015e 0xe4c07e4393815e 0x2bc1bb801301de) (w 0x5a07ec0af002a 0x12405780ef01fa 0x94a057c0af0032 0x2bc1c840af815e)) (q (w 0x3f41b840fd81de 0x4c02181ad06ee 0x3f419840fd815e 0x3bc057809f0026) (q (w 0x3f6077809f008e 0x3bc05780fd05d5 0x2bc07e82b281fb 0xef40d68276835b) (w 0x4a0d6c60b0016 0xacc0d642b38016 0x94a057c0fd015e 0x3f638e80af815e))))) (q (q (q (w 0x2bc07780fd0429 0x6b404a41ad8252 0x4a408480ef0d1a 0x78a04ac245015e) (w 0x3b0c04f4095812a 0x2520f1c0ef035b 0x2bc08480ef03c6 0x2540a440958252)) (q (w 0x52607e80af008a 0x3b320f1ced30129 0x916021821580c2 0xbae094824503c5) (w 0x78c36c82eb0291 0x4240a48edc8293 0x2bc04a80fd0252 0x2540a48eca8293))) (q (q (w 0x25607e8129015e 0x42407780951d89 0x1204ac129015e 0x1c641244005812a) (w 0x1b4c0bb871f0202 0x3c232801108c6 0x18476383290e42 0x4641ae805f0252)) (q (w 0x7e409181210e46 0x18401580590472 0x1c94767401180be 0x4a40578010815f) (q (w 0x254393805c8023 0x1ca4077801081df 0x5d2008c05b012a 0x1caa07ec30d0e5a) (w 0x1cbc080c46301fa 0x52639a87330e62 0x1ce423087370201 0x136413e824e8203)))))) (q (q (q (q (w 0x1640ba810082eb 0x1cec08081488203 0x1cfa080c73d0222 0x52408041498e82) (w 0x4643a180f706be 0x48c09082510e46 0x4060fc82190262 0x4020a4c45304d5)) (q (w 0x15402c82390292 0x8e410c8485018a 0x36c0d341018e8a 0x92636581e381aa) (w 0xdd20dcc1b90e8d 0x9ac0dc426b817a 0x1c8c0dc82488373 0x7e410c8123090a))) (q (q (w 0x13c3a441b9817a 0x122135c0550493 0x9ac129426b84d6 0x16413581b884d7) (w 0x4020dcc04900aa 0x12402f80610372 0x54390853106e6 0x3b1c194805d0176)) (q (w 0xe02080c7270e52 0x4a40308095015e 0xb1425982b48373 0x1c5416181a70292) (q (w 0x9ae1e680348293 0x17c391826b0291 0x7e20a4c12900c2 0xec01c823904f6) (w 0xd213dc74b0086 0xc3610882eb86f6 0x184336830d03f1 0xc36037846f0e9a))))) (q (q (q (w 0x1d3c1df86dd0779 0xefc01e874d0663 0x2bc1ae830c86bb 0x15cc2c080950252) (w 0xf74129430d8146 0x4a405180a10e96 0xc361ae830c86bb 0x254393830d04f5)) (q (w 0x6b2003c00704a6 0x11c001427b800e 0x3bc186827a861b 0x1d44077814881df) (q (w 0x192a0a4c06100aa 0x152c21f427b8ea6 0x1940e0861b0016 0x70413d41c18afe) (w 0x186c3ab808f0eaa 0x1fc3ac80828383 0xc36055861b04f7 0x2c009830d0381)))) (q (q (w 0x15a432380ab015a 0x1b843ad80070126 0xd76047821a8383 0x27a1afc68307ad) (w 0xd7c1ae435f86be 0xb4c3af875c86bb 0xdc41ae4371878a 0xb321aec76105d6)) (q (w 0xd721b8c7650ec6 0xcb43b386a306e2 0x15a432380ab0016 0x82409182110126) (q (w 0x3bc1bb80bd03f2 0x1c11d40ef800e 0x3be00380ee800f 0x2c3b480ef0381) (w 0x1e01a8049000e 0x12409480070291 0x1c0dc4007806a 0x1c1294007806a))))))) (q (q (q (q (q (w 0x2540038100800f 0x4204ac05b0252 0x5a008c007012a 0x4200bcec70c5a) (w 0x1c00c8007002e 0x2600a80088023 0x94c00380090021 0x160038004800f)) (q (w 0xffa003c0050001 0x1cec399876d0e62 0x463b8876f01b2 0x592008c0110e69) (w 0x5c39c40178ee6 0x1dec3bc87770eea 0x4600b8010802f 0x5c02d40178b52))) (q (q (w 0x1e043bf877c802f 0x5a04ac07d0f06 0x1e1200bc21b012a 0x25413640958f0e) (w 0x8da04ac789068a 0x252077c0c10f16 0x1aa40f1843701de 0x1e340754095825e)) (q (w 0x40605e81f9033e 0x252060c0c101c2 0x5a04ac0e10182 0x28c04f4017812a) (q (w 0x182c01e40958f1e 0x4a404a41298f22 0x17c04a8016812b 0x8442988035002a) (w 0x114c09881f9040e 0x7f405e8219090a 0x41a00bc231006e 0x1e540cb83630f26))))) (q (q (q (w 0xda401640958f2e 0x52404a4149828e 0x48c00f86a30ece 0x1e6c3cc82d0812b) (w 0x1e740dc80948373 0x5a04ac21106ca 0x1e7a00bc0f7012a 0x70400b41c18226)) (q (w 0x5e3d287a30f42 0x8de08581150f4d 0x5e0628237002d 0x8ee205872d0479) (w 0x8ee12e823b02b1 0x8ea12ec7ad0f55 0x92c13a832104ba 0x1ebc0db423b85be))) (q (q (w 0x1ec412e823a84bb 0x89c3da423b8f66 0x1ea412e823a84bb 0x6dc112829b0f6e) (w 0x1ea211dc2e1044e 0x8ee02481b50476 0xa6c1e980070345 0xdc1ae804886bb)) (q (w 0x8ee1b4823a86d3 0xdd63dc803f0735 0xddc11d43778716 0x1efc3de87bb0056) (q (w 0x8cc12881d5006e 0x7e410c82170412 0x8ee0d08007017a 0xfe407c831504d5) (w 0x1e0c12587b700be 0xdde0d180050002 0xfe41c8c0bb087d 0xe4e1c987c08727)))))) (q (q (q (q (w 0xe4a1d2c7c303dd 0xe4e1ce8639074a 0x18da1eec3290331 0xe4a1eec07d07ba) (w 0x1f43e2803507ba 0x73404843938092 0xf7e03e808487bb 0xf761c583df07b9)) (q (w 0xdda1c9c3dd0725 0xf7402483690726 0x8e410c80ed04a2 0x11a401b826d00fa) (w 0x1f221bbc2730342 0x1f343e581a3000a 0xe4e01587cf00c2 0x86c1f6c2d30069))) (q (q (w 0x3cc1f982c887e7 0xdc1098141045e 0x2a4779832e8593 0x122a200c7d507eb) (w 0x1f5a201c4c50802 0x101604487db0fb2 0x102604480ab0fb9 0x3bd43ef84090809)) (q (w 0x16343c244058152 0x106630c81aa882b 0x105620484190829 0x1052210c7e1014d) (q (w 0x158c08480a90842 0x101220ac5a100f2 0x101600085bb082a 0x1f9c08287e50fc5) (w 0xc401644158426 0x10a621287e8884b 0x7c216c1cb0442 0x9b40d0803500c2))))) (q (q (q (w 0x1fac21a80010056 0x10be3f787ed0b62 0x1f541fac5a107e9 0x1fd421987f28867) (w 0x185430c83f4887b 0x10ce245843287eb 0x1fda1fac43307e9 0xfd2219c5a10212)) (q (w 0xdc30381a30866 0x10f21fac7f9099e 0x68c21985a107ea 0x1fe426780370c0e) (q (w 0xfd61fa87f087eb 0x1ff2217c3f5085d 0x1fea219c01f003a 0xeac764443d8866) (w 0x94222843c888b 0x10a412d87ff0e02 0x96400806106f6 0x200a027c059009d)))) (q (q (w 0x13c02d404f809e 0x124402824b09ba 0x202c4044429898a 0x201a21ec80f101a) (w 0x111e4098811087a 0x112638b8345102d 0xc436284491029 0x3cc0e9802b1002)) (q (w 0x4242d0804b01ea 0x17440c4449818a 0x113622580008897 0x184084844d0891) (q (w 0xe7423744498d6e 0x1146227881a889f 0x1b1440f844f1039 0x113e03080f30746) (w 0x113e1d1844f08a1 0x208c228c82100c9 0x209423785b50152 0x8bc0258827089a))))))))) (q (q (q (q (q (q (q (w 0x113a22ac05d01ea 0x16c02e80c508aa 0x133c02f802b0436 0x158c41584c31052) (w 0x34c10d444f905a 0x682069c531105e 0x115402f445581a6 0xf222cc1a308af)) (q (w 0x116c052445b877e 0x1b7c1cd44618986 0x1182233c1ab1062 0x20d4419446188ce) (w 0x82235c8370222 0x11aa239c50108fa 0x20e43f3802108e6 0x96c10880ed0c2e))) (q (q (w 0x6e441d446b8f2a 0xd94239846a88e7 0x11ce07a80f688d7 0x3c407586a905ed) (w 0xbdc23942f781e6 0xd417b846a85ef 0x29217bc0e1104a 0x11ce22d846b8176)) (q (w 0x16a410d847305ed 0x16c01581a1107a 0x20fa17bc2730346 0x3d409180f11072) (q (w 0x1ae442180cd1082 0xbda066c27300be 0xe12066c845019a 0x33217bc4c70742) (w 0x211a066c38505ee 0x11cc06644738986 0x212404f40cd8986 0x34050800b1096))))) (q (q (q (w 0x34427884c8143 0x18b403181ac88fb 0x21544298850835b 0xd3602a834c8903) (w 0x1784014834d10ad 0xd3636182cb0556 0x1bd400f819710b1 0xd36241834c8907)) (q (w 0xa5c152834f0571 0xa9c15e42a7854e 0xa9e153834c854f 0x216a153c2a70901) (w 0x218442f885d069e 0xd34153434d90c6 0xd36087802c854f 0x1aca240c03100b2))) (q (q (w 0x74432885d0902 0x54433448190ae 0x7c24488568913 0x21a42478480891f) (w 0x21aa240c4c1098e 0x1202247c86d000a 0x14c426184c5091e 0x1256006832a8903)) (q (w 0x120624484950901 0xc0a153c481054d 0x120415344818ac6 0x12401a8482854f) (q (w 0x120e02d826d00b2 0x123c24fc48300bd 0x131c13983290a62 0x122442584c3098a) (w 0x128c15344a3892a 0x123c26084c7001a 0xca429884c3098a 0x125435c84891096)))))) (q (q (q (q (w 0x3415381ac854f 0x6b423e41ad9096 0x11f643782c6854f 0xc440db81cb0529) (w 0x173c14a847c852b 0x11f402e447d8062 0xac0308035089a 0x122426184c5000a)) (q (w 0x11f4153447d8982 0x123c438849e854f 0x1fd4181447d8a62 0x11f2252c5630947) (w 0x125424481ad094a 0x1314263884b0652 0xa9a006c00d0986 0x34050400d801a))) (q (q (w 0x34066400d90ce 0x1182050c47300ba 0x1162066c4c30142 0x2842b1800d019a) (w 0x119c050844e8143 0x284416800d0346 0x33422440cd8986 0x2842618829099e)) (q (w 0x130c41484cf00ba 0x130c05088730142 0x33605084468143 0x180c4088ef30fb9) (q (w 0x3320d6c4c308b6 0x33421440cd835a 0x6b6136800d0346 0x4fc43a86cb1e05) (w 0x206c02f42a7872e 0x21dc21482a68853 0x90c076848500a2 0x8c402f88430406))))) (q (q (q (w 0x80e01a82650fde 0x43e00f810f05a5 0x92c26e810f0405 0x68402485a901c2) (w 0x80e000805b0436 0x1fb420e887b10f1 0x131c414887c854f 0x7b40414429899e)) (q (w 0x7b62b1807d00ca 0x21fa223c39507aa 0x212023c0470c1e 0x6ac44083c3008e) (q (w 0x11261d08005011a 0x17aa223c449088d 0x8020c4c1890166 0x113c0c4444f8aa6) (w 0x2cc2a9811a8313 0x220c2b981ab089f 0x622230c54d0b06 0x1a6c442418988c2)))) (q (q (w 0xec230818888c3 0x11ce2d7887c88cf 0x22344458889110d 0x1b24447447d8b8e) (w 0x122423e44898b3a 0x22442ca447d801e 0x11f2244c5ab070e 0x11f4239447d8912)) (q (w 0x11ce1d080050162 0xe54244883107a9 0xe6a23ec8951126 0x122423e44898716) (q (w 0x158c422447d8716 0xe24244847c8913 0x11f4239447d8742 0x11f6086805e88e7) (w 0x140588355112e 0x4142e88ec8892b 0x129c3e244a78072 0xd440980490076))))))) (q (q (q (q (q (w 0x68c41284cf006e 0x2262253c5b1000a 0x68c01b8825094e 0x16c42678005006a) (w 0x10dc15a889c894f 0xb4a254c04907a6 0x12ae02d80e1113e 0xe141c388a10841)) (q (w 0xe1e1c583a10afa 0x156c2cf83870955 0x228c0078345080e 0xd1c40983430436) (w 0xd0c01e843c870f 0x7d445284219026 0x10f62b18845068e 0x16c4267843d070d))) (q (q (w 0xe1e01a83f50342 0x140d183870951 0xd42d884cf006e 0x15a41c3889a870f) (w 0xe1c253438787ea 0x12561c38494870f 0x1fca239c49508e5 0x16a253c2310fea)) (q (w 0x414090805f114e 0x12a425344a99152 0x68c00784650b32 0x1abc455800e894f) (q (w 0x15424144a98c2a 0x182241c05f0092 0x120e1c282730906 0xe6c1c288ad00e1) (w 0x22cc45888ae8737 0x12ae45a88b7116a 0xfc02084ab0735 0x1e41cd84828737))))) (q (q (q (w 0xd41d58ecc8737 0xd04108448380c2 0xcec1a083368683 0xcc1a0836e8683) (w 0xd040ed43418062 0xd060e781c3050a 0xd0617e83411171 0xe6a1a0c3410905)) (q (w 0xe1c05888430682 0xd042544341800a 0x11a1a0cefd1176 0x11e00288bf117a) (w 0x11a1cdc88d001d 0x11e00280b10736 0x1d3c30180470681 0x120e46083b08683))) (q (q (w 0x7c00d848307d5 0x68a241c035104a 0x8c42ef84350906 0x9b41e988c28907) (w 0xdc0d181a100b6 0xe1c00280610092 0x210c25484828953 0x11f42b1865d00fa)) (q (w 0x152c007888d077a 0xe423088830bd6 0x180c77944618e9e 0x120e2ef80b1118a) (q (w 0x14254c0b108f9 0x232446344ab870e 0x233c46644ad9196 0x12bc25644af91a2) (w 0x12b425544ad919e 0x234413284cf0862 0x6242b188d511a6 0x12ae1c380050d36)))))) (q (q (q (q (w 0x235c03284ab0905 0x3bcc35744838312 0x236446b88c70c06 0xe1c2b185df11b6) (w 0x11f425588dd0862 0x1fb41c380b10ac6 0x120a23ec4ab000a 0x11f6002838708fa)) (q (w 0x118223ec47d0075 0x141c380b108fa 0xea230c5b1099e 0x11841a0446188c2) (w 0xe1c23e85b1099e 0x210c1a084a68683 0x1d3c2308603008e 0xe1c00280b108fa))) (q (q (w 0x2a40238472808f 0xa21a0c38707aa 0x118446f44618756 0x9e17e802710be) (w 0x9e47080270631 0x238c0d1437b86f6 0x11ce421825b01da 0x125401a847306f5)) (q (w 0x141c380b1008e 0xd061bd834086f7 0x2c41ea834108cd 0x18a41bd8387000a) (q (w 0x1405884490152 0xd061bd8047070e 0xdec19e8341088d 0xe1c00280b1092a) (w 0xd042144341808e 0xe1c00280b1008e 0x131c02382a6808f 0xa9c10142a7899e))))) (q (q (q (w 0x239c472827104e6 0x133c26388e90142 0x6b2101c00d0346 0x23ac01a801f0406) (w 0x6b401241ad899e 0xac0d1801d003e 0x34000820304da 0x6b6025805c804b)) (q (w 0x23b2153c4b3026a 0x15c1a0c0c5005a 0xdec23d437b8062 0xd921c3c0290d86) (q (w 0x10a440b44298e2e 0x6da223c225068a 0x112447744498396 0x1124223444991e2) (w 0x23bc1bd88f2888f 0x11260c581cb03d6 0x111e0468449088d 0x6b60e980f50359)))) (q (q (w 0x23d403081ad088d 0xe1e2238386888f 0xc16182836f0539 0xe1a182c30503c1) (w 0x17821c3c3fb060a 0x111e42b88f911ee 0xa72223c4470051 0xdbc15b4447888e)) (q (w 0x119c22344678d82 0x11dc47b846c88e7 0x12c47783090a6e 0x23ec25982e9026a) (q (w 0x11f4239447d91ea 0x11cc1c34473808a 0x11ce0188868870f 0x6dc110847310c9) (w 0x1842248473844a 0x11447a8449835a 0x6b424183868907 0x14303804511ea)))))))) (q (q (q (q (q (q (w 0x120e41281a2870f 0x130c0208483070d 0xe1e4498303070a 0x125647e822103e1) (w 0x129e47b836f10d1 0x129e03084a70929 0x129a255c8ff00bd 0x68418284470956)) (q (w 0x11f40d6890100ba 0x11447a80910b4a 0x6b624186070152 0xac01988250041) (w 0x4d40798131060a 0x87a1a5c34b01ea 0x111c1a544478082 0x141be81a300ba))) (q (q (w 0x6b21a5c047008a 0x180c05441ad8696 0x12b61df8200894f 0x10c258c4ad094d) (w 0x12de0d18004896b 0x3424144b9904a 0x54448180ea8977 0x12fc02544bf81ea)) (q (w 0x12fe00f80e1018a 0x241402e84bf0341 0x83a25fc0370436 0x6a419b44c9920e) (q (w 0x13220d4c33b0672 0x9b4484827f0352 0x75c48583c703aa 0x1e84019806101ea) (w 0x72c016890c8353 0x6a219bc2270062 0x4015801f066e 0x11402e81a9921e))))) (q (q (q (w 0x244401b83378436 0xce603c85631226 0xd42b18339097d 0xce619c84ba8673) (w 0x68c15683390971 0x12d219cc8250086 0xf1c0d643c78672 0x6b648a84ad0606)) (q (w 0x11f476884670891 0x68a1e3c035008a 0x3425f4449922e 0x246435b8035000a) (w 0x1122233c8250346 0xce4412838908ce 0x23d422483c68893 0x119e48d860c878f))) (q (q (w 0x119e05584670685 0xdc10d85cf0351 0x246c30d842b00ba 0x244c488891d0686) (w 0x340028449006a 0x112615681a28353 0x6a223ec8250086 0xfc1eb41a988fa)) (q (w 0x6a225cc079096b 0x10c256807f0972 0x6a630684830672 0x10c25681a908cd) (q (w 0x6a41e341a98672 0x120c006847d000a 0x4d40258308878f 0xc12233c4b3066e) (w 0x244c4888ed1066e 0x34002847d006a 0xcde3fa81a90906 0x114768833708cd)))))) (q (q (q (q (w 0xd448989110fea 0x11f400281a911ea 0xf1a0d4c483001a 0x6a40d641a98352) (w 0x10c1c484c30972 0x6b41c241ad8672 0xe1a0d6c1a90672 0xce40d48915035a)) (q (w 0x1140d682a6835b 0x120c002860711ea 0x245418183850986 0x1220d4c3390352) (w 0x247c11f41ad8352 0x99c11f824e847f 0x249407a89231242 0x24941bc8ed4854f))) (q (q (w 0xa9a19bc9270496 0x92c14d8929066e 0xd4153805a854f 0xdc18780c50002) (w 0x1741568482866f 0xde419b43798086 0x3bb40484337800a 0x21c1c38ee4870f)) (q (w 0x18c12b809e878f 0x95c1e342578c5a 0xcde12b833684af 0x3b8a1e3c3f91255) (q (w 0x6d421d82ef078e 0x75421b82cd04ba 0x24ba12ec1d304ce 0xf1c49643c79262) (w 0x124233892888cf 0x119c12e446780ba 0x18407a81d704da 0x2414499819306ba))))) (q (q (q (w 0x123c1bf80050002 0x4d4494425d8346 0x1416980010966 0xdf410f44678342) (w 0x24d423e846688fb 0x119e1bf81270506 0x97601a846704b9 0x16c01a830f054d)) (q (w 0x67435142a78002 0x119c1474467833e 0x2414233890888cf 0x401b802b00ba) (q (w 0x120c00282ad006a 0x119c02444678086 0x119c15344678352 0xa9e41284b706f2) (w 0xde410d82a704b9 0xdc41281a908ce 0xcda0d4c379018a 0x68c19c84670352)))) (q (q (w 0x6a40d641a9904a 0x6b600681a28353 0x6a641281ad0351 0x23ac01a81a90049) (w 0x1fac0304025899e 0xd400e801f085a 0x97649c8936835b 0x972153c07d1275)) (q (w 0x21c49e425d854e 0x97219bc56300fa 0x158c043825d866e 0x3b9a216c06b0673) (q (w 0x10b2233c0bb0ac6 0x10b410d442d88ce 0x62c21a802c885b 0x133c01883cb11ba) (w 0xf9425982210056 0x16a1f2c41105d2 0x10441f24411927e 0xf9626782650462))))))) (q (q (q (q (q (w 0x110c417842b04e1 0x104626784c11282 0x10b21f2c41107c9 0x2004030834f07ca) (w 0xf960d0826d0fd6 0x187c0d083e50359 0x4101826d0056 0x17c0d68024835b)) (q (w 0x130410f40259286 0x6b402e41ad899e 0x1740d68024835b 0x133c012842e804b) (w 0x9602e81ad0406 0x6b62dd801903dd 0x7be10d81c907cd 0x2464101c5630709))) (q (q (w 0x7ba1f2c26f043f 0x7be02d81a107ca 0x97e3bf825f0151 0x2244a680ab0d5d) (w 0xa0c4a743e78156 0x125c32a864a8823 0x10ae1f2895312a2 0x10aa216c5631149)) (q (w 0xbdc1be442b885a 0x131c101442f8902 0x120e025895488fb 0xaac23d895707a6) (q (w 0x256449744b3853a 0x12de0628031036e 0x12ec36144bb80aa 0x12ca25fc3ab0556) (w 0x7c4ab8029097e 0x13260918766897f 0x17440a7895b0ff9 0x1322265c22f020a))))) (q (q (q (w 0x13262e781050996 0xc6c14e84c9104d 0x132e1d5829c8993 0x1322265c4cb039d) (w 0x132676b80550996 0xbe00f83ab005d 0x133415544cd803a 0x1322267c2a5055e)) (q (w 0x216a013c027099e 0x132642f81e9099a 0x9a267c4c912b9 0x133418b4027899e) (w 0x132402c83190636 0x257402c8658862f 0xc5e26483168993 0x12fa013c317004d))) (q (q (w 0xc22013c045004e 0x11ec23c846d005e 0xbc013402f808a 0x73c00f837a804f) (w 0xbf445c828504b2 0x9e18b8026862f 0x9a23cc38912bd 0x2c4023837d08f2)) (q (w 0x9c23e4027800a 0x2582013c9190ac6 0x17a23cc3eb12c6 0x209423cc84308f2) (q (w 0x11f60d1804500ba 0xe1425fc4c106f9 0x132604780870606 0xb223ec4c908f9) (w 0x7c01a44c98d56 0x15426684c8899b 0xac01880490442 0x13260d0806104da)))))) (q (q (q (q (w 0x1d642a6809900c9 0xf5c26781c4899f 0x133c2c744cf82be 0x13460458098899f) (w 0x158c04b84d1099d 0x62204bc1ab085a 0xec267c00511ae 0x186c49e403b80ca)) (q (w 0x134c01d44d38eae 0x10b42b184c10c3e 0xec04b403b8fea 0x1d5c40b403b8b16) (w 0x25c03240978fea 0x25c01d40978c06 0x2e44b2403b9156 0x1fd400280b1008e))) (q (q (w 0x14269803a89a7 0x158c4558097099e 0xec325403b89a6 0x202c46380968077) (w 0x158c0028189099e 0x134c04b803a812f 0x11401d84c88077 0xe6c2374097808e)) (q (w 0x259a0c4c34b0986 0xd2e29b83ab10a6 0xe6e29c818d08e9 0x11dc23a839b0695) (q (w 0x7c1a6434b88f6 0x71c02c8969003a 0xd3645c8301091e 0x2c4100808b104a) (w 0x132611081f68737 0x1840d084c904d9 0x8ba269c0f10993 0x134c4b544d389a6))))) (q (q (q (w 0x24ec4b682730e2e 0x134e045861f069a 0x13562a8854f00fd 0x8742c984d509a5) (w 0x1d3c405849089a7 0x192a248c97112de 0x25cc1c244918922 0x1a0c4ba84c11166)) (q (w 0x135424844d584f6 0x2c42c180930136 0x158c26781ab000a 0x10c04d84d28137) (q (w 0xec35c81ab0ac6 0x6ac0f6409b8162 0x26e0f6809a83db 0x124602c801f1da9) (w 0x133e17e805704b1 0x71c12c84cf0921 0x22e40e78301091e 0x134e02782b08923)))) (q (q (w 0x135623680550561 0x11dc23a84d509a5 0x135600f847a89a7 0x134e0cd84d509a5) (w 0x1afc19389770d65 0x136e26d86ba89b7 0x99c09184db09a5 0x1962269c22f020a)) (q (w 0x6544ae44db832a 0x137c26d44df87b6 0x134e26d84d289b7 0xc6a26dc82703d1) (q (w 0xc6e1e984cb09b6 0x1340298979104d 0xae226dc3ab12f6 0xac226fc2af00ae) (w 0x138426d44e189be 0x136e4be82ab064e 0x18dc4db0635 0x0))))))))))
private def deltaC1 : List (Nat × Nat) := [(2,0x1fe0db),(3,0x1fe05a),(4,0x4001fe0eb),(6,0x3fc1f20e1),(8,0xb804d80fc06c035013007003701900b005001c),(11,0x34217c07f83540fa07902d8150070035),(18,0x3e41c207c),(19,0x7c83a81b60d406402d8152099),(23,0x3f01d40e006a03200fe07c),(29,0x3e41d40db06a02d4152098),(35,0x7e83e41d40db),(39,0x1880bc05702900ec06e019),(40,0xce81880a4032),(55,0x1d40db0670308174097),(64,0x3a01c40bf05c02dc1640a6),(74,0x34207d03581800a8035),(75,0x7c83a81b60d606a0320152098),(77,0xfe07c83bc1d40e106d83581a80c30548288130092),(80,0xf9070835c190099),(81,0x3fc1760af),(83,0x7603a41b60c5),(87,0x3841ae0c9),(88,0xfe07c836c1a80bb),(89,0x74038819e0cb),(91,0x7583881840b5),(96,0x79036018806a029),(100,0x7403881b60cf),(102,0xf9070835c1aa0c8),(105,0x5401fc076035),(107,0x6240c6012),(110,0x3f81c00b405401fc076035),(119,0x7901a80c8052014),(126,0x11a02d0070036017),(128,0x790360188070024),(132,0x7c836c1a80bb),(134,0xfe07002d015003b),(135,0x6b02900d4064029),(141,0xe8071033818c09e),(147,0x7c83541920b8),(148,0x70835c1aa0cf),(155,0x6840fa03c),(164,0xb201880ba04d),(167,0xd281880a4032),(170,0x7d01d80e006a029),(175,0x6b831c144092),(176,0x31a127),(183,0x77038818c027),(185,0x312145),(186,0x156037815c0a404f),(191,0x1d60b2),(192,0x7c8324170099),(194,0x7c836c1ae0bb),(196,0x1f20ea06d835c1a8093),(200,0xb204d00aa05301c00d4064024),(201,0x7c832416e099),(203,0xd081880a4032),(210,0x1460318138090047),(212,0x3e41d406f),(213,0x1c6092),(214,0x7783ac1b60bb),(215,0x77031816e0a3),(220,0xb201ac06a02d),(221,0x6b8354192096),(223,0x7402980fe06f),(224,0x17c03e816c06a01d),(226,0x1fc0ea074038819c0c6),(230,0x35c186096),(232,0x6b828812c092),(236,0x8003e4192099),(238,0x15602f015c02a013),(241,0x6140c6012),(246,0x1f20db05b82a4144092),(247,0x9a03e41aa0b605a0264064014),(250,0x35c1aa0c9),(253,0xef05b02a014e0a2),(256,0x7703a018c0c3),(257,0x7c83601700a9),(258,0xd601880a4032),(262,0x1d00c606182d81660a8),(263,0xa3813805c01e),(266,0xea070035019006e),(270,0xf9071031815e0a9),(271,0x7c8360152099),(276,0xe8071033817e09e),(277,0x8003e41aa0c9),(278,0x9c0480238108044012),(283,0x7d03c816c09a038),(285,0x1fe0e006a02dc16807902a8148070036),(287,0x4b024011c044012),(290,0xef07503801a80c8),(291,0xc604b024011c084012),(292,0x790310148070032),(299,0x1fe0f9074032416e0a9),(302,0x7c83a01700b705a02a4144088),(303,0x36c1760b7),(309,0x7501e40a4032),(315,0x1dc0d706302fc16e097),(317,0x74038819e0a6),(330,0x2a80da06b01700aa044),(337,0x3e01c00d606a83201880b5),(339,0x1d00b805b82c0152088),(345,0x3fc19e0be),(346,0x5900d6044),(351,0x3b81d00e306b03381900a6),(352,0x14807003200aa046),(355,0xb201b00d6044),(356,0x7503801680a803f81b80da05b),(360,0xb201b00d6024),(361,0xb201ac06a029),(363,0x1700b203a81c00c805a02a00dc06c),(364,0x2c80ea05a02a00d8044),(365,0x17c0b805b829813e099),(366,0x3c81ac088038),(373,0xb203a8190055),(376,0x1ae0be05b82c814c093),(377,0xf907703881520a6),(379,0xf9074038416e099),(386,0x2c80ea0700350190060),(387,0x7c83b81d20e206302d815c0a2),(389,0x4001fe0b7),(390,0x74033c1520a3),(393,0x3b818c0a3),(394,0x7f83ac18c0a6),(395,0x3f81f80ea070035019007e),(397,0x17e07f03f01d40e006b03501740b603f81f40be03c),(398,0x7f833c1740b6),(405,0x4001fe0bb),(407,0x38c144092),(408,0xd706182d813c098),(409,0x7183541880b5),(410,0x3fc16e0af),(411,0xf905b82a4148088),(412,0x1f20b705a02a4144088),(414,0x16e0a3),(415,0x1a90700350190046),(416,0x3e81880b8044),(421,0x1f80ea05d02d816809803f81f0064026),(422,0x7f03a81ac0d406402e816c07e),(423,0xaa05202480d4052019),(424,0xef06b82dc14e09f),(425,0xff077835c16e097),(426,0x7c832416a099),(428,0x5901d40c803e81b00aa024),(430,0x1840be057),(431,0x1dc0e8071032415c09e),(434,0xb201f40d6024),(436,0x3801ac05f),(439,0xb201ac0aa049),(440,0x15402b815407a01d),(442,0x6b8324132096),(443,0x1c00b705a02a40f2039),(444,0x7c83a80f806f),(445,0x7d03101840aa049),(448,0x6401e40d6055),(449,0xd083a80dc04a),(451,0x6482dc1660a9),(456,0x7703ac18c0a6),(457,0xf905481840bc05702400ec07003701a80a0032016),(460,0x7703a01c4027),(461,0x3f81f20ee07503a01b60d606a030c16c06f),(466,0x3bc1d609e),(470,0xb201ac0aa04d),(473,0x5b82d4152096),(475,0x19d0310148076035),(477,0x3c81b00c4024),(482,0x1e40d6024),(483,0x2fa155),(484,0x3c81880a4032),(486,0x3c81ac0a4032),(494,0xd705c02dc152099),(495,0xb805b82c8152096),(498,0x7c8354152099),(499,0x1c60b805a82c8150099),(502,0xb203a806a029),(505,0xb203a8150035),(506,0x7e83e41760b5),(512,0x6a82d4164095),(513,0xf9070835416a0b2),(514,0x10007c83541760b605a82c813005a),(516,0x71835416a095),(520,0x1f20db06c8354168098),(522,0xea03f81f40c205b),(524,0xe306a82e016a0a8),(528,0x3e41b00d706a8320168098),(530,0x16403601880aa049),(532,0xb202940fa06b),(533,0x7c83bc1d40e106d83601aa0a9),(534,0x7c836016a0a9),(535,0x7f03f01f20e805c02dc152099),(537,0xb501b80d602a),(542,0x7c835c1aa0a9),(546,0xb501fc0d604a),(547,0x8003e41ae0c9),(548,0x7e83e41dc07e),(549,0x7e03500ba05b),(550,0x7e03681a805d),(551,0xe8071032c18609e),(552,0x6102cc144097),(554,0x5a02a00fe03b),(555,0x5d02d015007f),(556,0x7f02e81680a8),(557,0x3601ae0c3),(560,0xea06a01fc0de054),(563,0xf907582dc1640a9),(565,0x3ac1840bb),(569,0xaa035019009802e01540a4035),(572,0x7f02e816c0b403f81f40dc06c),(574,0x7f03f01f20ea06482e81680a9),(576,0x8003e41700a9),(577,0xfe07d03701b00bc05c),(580,0x7c835c152099),(583,0x6b03500fc053),(584,0x1fc0fc07503801ac0d405d02d80fc06c),(586,0x1b40d404c016806a015),(591,0x7503581740b604c014807c038),(593,0x10007c83a016a0a9),(594,0x8003e416a0a9),(595,0x3881840b5),(596,0x3f81f20e006d83501680a8),(597,0x17407d03600e006a014),(598,0x7703a01ae0c3),(599,0xed05c02d415a094),(600,0xee07403881ae0b5),(601,0xfc07503801ac0d403f81b80d806a),(602,0xee07403881ae0c9),(603,0x7d02e01540a4049),(604,0xf907703881ae0c9),(605,0x7d02e015c0aa049),(607,0x2020fe07e03e41b20c9),(612,0x4d01a80b404c00e0064024),(613,0xfe07503800de060),(614,0x1d4063),(615,0x1fc0fc06a01f80c205d),(616,0xe206503241880c3),(617,0x1f80ea06b03501740b604c01fc0bc03c),(618,0x7e03a80f8063),(623,0x1c00d606a01f40ba056),(1891,0x3fc1d60be),(1892,0xb501b80d604a),(1894,0xea07003200dc055),(1896,0x3e41ae0c9),(1898,0xfa06c03101700a4032),(1899,0x1f40d8062030815c0aa032),(1901,0x7e03a81c00d606a02e816c06c),(1903,0x5f02dc146096),(1905,0x1f20d006483181880a8),(1906,0xbe05c02dc1640a9),(1907,0x1f20e807102dc1640a9),(1909,0xe806302dc1660a9),(1911,0x3fc17c0af),(1913,0x1640a3),(1914,0x1760a3),(1918,0x38816a093)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem readyC1 : fits4 (runProg 6 (evenMask 217) (bankC0,get4 bankC0 0) progC1).1 deltaC1 = true := by rfl
private def bankC1 : Store4 := carry4 6 sCollective deltaC1
set_option maxRecDepth 65536 in
private def progC2 : Prog := (q (q (q (q (q (q (q (q (w 0x3dc02680ed0635 0xac41e983088637 0x136c18d44db84b2 0x11418d84d28637) (w 0x11418d84908637 0xa7c76b82bc8637 0xba4102449181f6 0x816102897e840b)) (q (w 0x1acc06386bd0d7e 0x31e0638490818f 0xc62174c0fb056d 0xba406342e985d2) (w 0xc6a063c045003e 0x80a174c6b9018e 0x12441744491810e 0x134e4c0829285d3))) (q (q (w 0x15402b84d3049d 0x134c23d44d387a6 0x1386014829d0556 0x163c01784e105d1) (w 0xbe1fc808b062e 0x260a174c0f9032d 0xac426d805505d2 0xba429b42e984b2)) (q (w 0x31c26a846d0a72 0x3b52063c31b0966 0x22e2174c0570b52 0xc5c17443178b9e) (w 0x73c4368259038e 0xbec45c801f05fa 0x1ae412c80c684b3 0x20c100807d0086)))) (q (q (q (w 0x31c01740c7808a 0x11401d85630162 0x3b7c76d402f8356 0x912063c03f1116) (w 0x9162b1861b00fe 0x24ea063c245018d 0x11bc30f86dd010e 0x23c01f8082848b)) (q (w 0x130c12c824484b3 0x11d44c28476848b 0x258212cc2b10a6e 0xba412c42e980be) (w 0x8bc08283a30246 0x3b7c0d1884307d6 0x10c00280b11116 0x6ac032861b00fe))) (q (q (w 0x96412242598ac6 0x19430d81ab0ac6 0x15cc12280c6848b 0x9164c38582818f) (w 0x160c2a88245018d 0x158c04140c780fe 0x31a12cc0ab0c36 0x194186861b04b2)) (q (w 0xec2b180050162 0x31e0d58047008a 0x11c00280c7005d 0x162c017809a805f) (q (w 0x160c0498330805f 0x12b410e808300fa 0x162c0d5856302be 0x31c04d802e8137) (w 0xbc1cd402f800a 0x1404d858b03da 0x11e210ec563018e 0x11c022803b043a)))))) (q (q (q (q (w 0x158c100808b069a 0x162c017809b03da 0x87600280b1018e 0x1ae4023821d0695) (w 0x6ac17983a90076 0xbc100808b069a 0x26c2c581ed0ac6 0xbe00280b1018e)) (q (w 0x25a017c02f0311 0xbc23e402f805e 0xec00280b1008e 0x9e0178026805f) (w 0x11c0028027085d 0x60401789190ac6 0x10aa013c02f1232 0x1234325402f804e))) (q (q (w 0x1b401d849c8077 0xf5c30d808b00ca 0x17240d5406d80fe 0x26e04b809e812f) (w 0x1b604f809b00d9 0x25cc459897506f9 0x1b204dc6830cba 0x125c01d406d8136)) (q (w 0x16041be895312a2 0x10b41f28047000a 0xee01385630502 0xbca01dc03b00d9) (w 0x1b62c08593057e 0xd40d085cf0955 0x1e141a284971312 0x23404b898b016a)))) (q (q (q (w 0x26e4078586812f 0x2c6049809b0939 0x2c205ac0c9013d 0x25a058c3d7016a) (w 0xf94002805d0162 0x21c1398047085a 0x25e01385630406 0x1082036c09700d9)) (q (w 0x25e21683e5068e 0x158c013809700d9 0x14036803a80db 0x80c02385630502) (w 0xec017403b804e 0xa04023800506fa 0xbc208402f8ac6 0x128a01dc02707ca))) (q (q (w 0x1b401d406d86fa 0x142b1802f098a 0xf9a017c027008e 0x77c025403b805e) (w 0xa9204bc0c500db 0x3b414a898d0062 0x2c607a804d03a6 0x25e0ef80b1012d)) (q (w 0x340d180970001 0x24044c740978142 0x3e41108491018a 0x68a058c99104da) (q (w 0x2c205ac05f01a6 0x2c64c9805f016a 0x31e4ca82c50289 0xd0440a80ff01ad) (w 0x57406480c68193 0x266409f899701a2 0x3d40e981410332 0x314025804d01da))))))) (q (q (q (q (q (w 0x3b40ad819502b2 0x12a063c04b009a 0x32406340c99336 0x13740ef81cb018a) (w 0x31c00040c78092 0x93476880c78212 0x12da064c00d0346 0x6241bd41898316)) (q (w 0x15c0f6802a83db 0x183c2c4421d80f2 0xa562fa8ef284b3 0x1fa12cc29504b1) (w 0x5405d801304b2 0x96601b8057133a 0x93c209840d04e9 0xc8c1908055071a))) (q (q (w 0xafe02b804a852b 0xbbc16642e981ea 0x74c166838c859b 0xb3417442cd84ce) (w 0xf4c4d081b5133e 0x9fc174829485d3 0x269413381d51346 0x266407a804d03ae)) (q (w 0x12dc15c42958282 0xa9415c82b08573 0x269c15c82948573 0x41214ac86b1352) (w 0xba414a42e99356 0xa5622b81090002 0xdfc043837d0901 0xa56174829485d3)))) (q (q (q (w 0xba605d83d51359 0x26d44d989b1135d 0xbbe2c589b70942 0x26e44db84a11369) (w 0xbbe18682ee861b 0xbbe08482ef05d1 0xc3602a85cf0555 0x23ba177c30d05dd)) (q (w 0x892186c9bb044e 0xc3612689bd061a 0xd14112830d05dd 0x24d43f942ef937e) (w 0xc6c177431b8c52 0x12c4bd84350462 0x8bc08281d30246 0xcc60bf882485df))) (q (q (w 0xda40d183310281 0x15c0f6434b8c52 0x53a0f6c02b006e 0x8fa1a6c0db1382) (w 0x270a1a6c0df069a 0xd32036c06d078e 0x24940d084d300da 0x21ac3d080c501ea)) (q (w 0xd3608480490002 0x99c02489c71389 0x1921bdc9c9045e 0x208c1cdc9cb1dfa) (q (w 0x25ac4e688250176 0x24d41c243c7870a 0x13141ea83c687ab 0xf44391806112a6) (w 0xf1e07a822f01ce 0x2a2208c0bb05d5 0x131426080610822 0x20a208c62907aa)))))) (q (q (q (q (w 0x104c40e44138752 0x9b435a89cf07f2 0x1bd2209c385098e 0x9b2210c059031a) (w 0x10ae13986b70842 0x53c1fd842b0825 0x1082209c06100aa 0x242c216826d10e2)) (q (w 0x1992215c05f098a 0x10bc4e8442f8b16 0x254c4a8800f1de6 0x10aa217c5a10212) (w 0x16c1e98037085e 0x16421584128857 0xdc217805f00b6 0x104e13383a307a6))) (q (q (w 0xdc07984130821 0x10441e3441187a6 0x274c02e842f00be 0xf4c27684d7006e) (w 0x27121e3c0490346 0x25ac1178267078e 0xdea1e3c1a30212 0xf521bdc1a3078e)) (q (w 0xdea1e3c84d097e 0xd547688079078e 0x68c1bd833086f7 0xdee045820c8663) (w 0xdee314837b0c05 0xcc603c837b0661 0xf621a6c3310699 0xdec026437b81da)))) (q (q (q (w 0xdee1bd89a686f7 0x15c1b4837b0699 0xdc0d1837f049a 0xda44ea434d861e) (w 0x225c417803700ae 0x65c4eb81b686f7 0xf1e091804b0412 0xf5602c83c70209)) (q (w 0x104635983db10b9 0xf5642e841107a9 0x15c06289d90095 0x15420883d48823) (w 0x3144b182be87ab 0xf5215fc97d07b6 0x3b441b48057057e 0x276a15fc10900be))) (q (q (w 0x12c4bd89df13ba 0x8bc0ac815707b6 0x1ea413382cf01ea 0x1221eac24b139e) (w 0x104136805b07aa 0x225c4f08057114a 0xdc0d180010426 0xf5415f43d58342)) (q (w 0x9340d18037112e 0xafe15f837a857f 0xdfc1bdc37d088d 0xafe1ea82be87ab) (q (w 0xafe76882bf0699 0xd2a15fc2bf03d9 0x48c353434b857e 0xd360d48141020a) (w 0x27941eac07912dd 0x29e20880a68823 0x12841df80a713c5 0x7ee0fd80828823)))))))) (q (q (q (q (q (q (w 0x57c0fdc1fb07ad 0x2e62e186290172 0x2a430180b90821 0x57c1a6415f8176) (w 0x104601b81a300ae 0x3b9a0d5c6e50355 0x158c31483b30356 0x9340d584108357)) (q (w 0xd040c44411857e 0x7c401888ef11ea 0x23cc261837f068e 0x63c1b541898082) (w 0x88414f40fb81f6 0x63c07d418f83ca 0x17c0af89eb053e 0x3ee4f681eb0212))) (q (q (w 0x3d407980410609 0x130c1a389ef0096 0x1040c780fa831f 0xa841c481e503c2) (w 0x27bc02580f501e2 0x3ee06284c3068e 0x130c4f780fb13d1 0x1061a380410712)) (q (w 0x279a020c0410311 0x10420840418082 0x3ee0d48ecc8083 0x68c109800102be) (w 0x27c20c4c1ab006e 0x754415837b0952 0x63e07a81d703a6 0xda182c057134d)))) (q (q (q (w 0xc140c74305860a 0xc1641582be831f 0x27cc19e861f04b9 0x9760d58563010e) (w 0xc1615f825d0609 0x9341bf8305031d 0x63e15f803700ae 0xdfc1bd818f0311)) (q (w 0x1020c4c2bf049a 0x63c1bf81ab0312 0x1041a54041857e 0x15c0c482ee8313) (w 0xafc01b837f049a 0x62414a41898082 0x93415f837f00ae 0x68c03c804106d2))) (q (q (w 0x26641c74189806e 0x12411189f5059a 0xc340ac81b513ee 0x74c076815b03aa) (w 0x269c07a804d03ae 0x115a0c7c00110d6 0x187c19c41ab8662 0x1ae17b806b0c52)) (q (w 0x1aa14ac38708cd 0x2ec2b18ee7052a 0x1204035837c80d7 0x6aa035c087004e) (q (w 0x63a035c10900d6 0xc0a035c58f00d6 0x63c035418f8742 0xda41bf837d0502) (w 0x15c0d182bf0082 0x622020c24d006e 0x10412c40418082 0x6264fd827e80d7)))))) (q (q (q (q (w 0xdc02b818913f1 0x62602080050002 0x64c4c981890055 0x27a0c4c6290efe) (w 0x63c1e1418f8c72 0x6ae4fe807a831f 0x6220c7c1ab031d 0x6260058625031e)) (q (w 0x64c0d487e513fd 0x1e41af418f8176 0x18c0d5802a8357 0x20ac1b4805704fe) (w 0x20d5c041006e 0x3b8a12cc0050f42 0x21a41fc807904ae 0x10dc13382cd0de2))) (q (q (w 0x40e581d3036e 0x10407a8033000a 0x1240d9843b036a 0x15c0eb81d506d2) (w 0x6d412c41b5806e 0x7420dac0370082 0x74600983531dbe 0x22450086db087d)) (q (w 0x182c04f425780ca 0x95e12c825684b3 0x27c005860b087d 0x95a140c0690156) (w 0x18b403186d90502 0x74612b81d084af 0x9620e8c1d10615 0xbc2031c62d00c6)))) (q (q (q (w 0x1a041e080130dce 0x1a0412b806284af 0x18e03181d080c7 0x6d602080630369) (w 0x63a0d5c1b50355 0x75c09881d50356 0xdc02b89a7026a 0x1020c7c1b5066a)) (q (w 0x6ac0c741ab8026 0x63c0c4418f8082 0x20ac1b483a10082 0x6240354189836a) (w 0x3b440f6406b86d2 0x9340c7806a831f 0xfe421d807480d7 0x6cc03a86f080eb))) (q (q (w 0x99c0ea8311086e 0x1d607a81d703a6 0x15c02480750d4d 0x2814501858880eb) (w 0x1a7434d8a068357 0x6d40d541b58836 0x1fc1eb86830116 0x6ae00280bb002a)) (q (w 0x28220e8ca0b1211 0x7460f081f103a2 0x28320ebc3e30581 0x23ca0ebc31103ae) (q (w 0x7c650780310536 0x23ca0ebc1f103ad 0x48c1e7827f0f42 0x7c61498267141e) (w 0xa4a12bc2090621 0x95c378425784ae 0x93c12b81f084af 0x140f881d683e3))))))) (q (q (q (q (q (w 0x2ec00a83d707f2 0x7420ebc531091e 0x74615c800503ae 0x75e23688f104ad) (w 0x23bc184829b0561 0xac40f881d683e3 0x75c0e841d791ea 0x2ec00a83d707f2)) (q (w 0x14c4247800511ea 0xf94156800d0302 0x11cc0e584948303 0xdaa0e8c06103a6) (w 0x75c4bd41d79422 0x7460eb81d083af 0x75e07a8a1300b9 0x28540d081d703a1))) (q (q (w 0x23d4480805d0bd2 0xe2402f80a9016e 0x8a205bc78f0c02 0x182c23780130dc6) (w 0x74405b41d187ae 0x12b425c82591d8e 0xf5c0068005055a 0x60205bc0bb002a)) (q (w 0x1f403f4181816e 0x6020ebc56303a3 0x1fa0c0c0bb03ae 0x2ec2b1856d0b26) (w 0x24640f8818083e3 0xa4a0c0c563002a 0xdc0248a171356 0x7c40eb80b7001a)))) (q (q (q (w 0x9b42b180bb002a 0x5405d81d700b6 0xab402e80050002 0x2dc0c040b7802a) (w 0x60605b81aa816f 0x1cc0c4818100e9 0xdc02081ed00f2 0xfc50c407386d2)) (q (w 0x7b403a807280eb 0x1ae039806a80e7 0x63c1b481891435 0x10405b8073049a) (w 0x106020806a8083 0x10601b80410439 0x2c2035c0410191 0x2874198406b80d6))) (q (q (w 0x1304039806a80e7 0xdfc1268041001a 0x3426080730342 0x1ae1bf824d0082) (w 0xaa039c06b012d 0x1b1204bc0f3084a 0x7f2058ca21143e 0x1ffc0f140c98162)) (q (w 0x3cc0e9802d0796 0x3cc0c080c88303 0x8bc0cc40c981ea 0xf440c0852d09ae) (q (w 0x62602a87230232 0x1d8451181890191 0x32601884bb00aa 0x86c0738055144a) (w 0x8bc015804904da 0x25e0c480968313 0x340d187e507f6 0x42402f80bb005e)))))) (q (q (q (q (w 0xaa0c4c001049a 0x77c0e5806b096e 0x6260c78188831f 0x202c4488a2b1451) (w 0xc6c0d58a268357 0x209c118805b145a 0x6ae07a822f0336 0x216a0f6c36f12b9)) (q (w 0x9cc49a881b03da 0xe8c1ac87170e16 0x340d1824d01e6 0x115a0f6c06b0082) (w 0x314036421d8212 0x1b04110886880db 0x1b612b806c84af 0x40ef81cb096d))) (q (q (w 0x412b806c84af 0x202c2d1869880db 0x28c412b8a2e84af 0x2ec01c84651366) (w 0x55c0ac83290086 0x1374519898d069a 0x134076815b0092 0x77c0e5837f134e)) (q (w 0x68c12681090002 0x95e3bf8041001a 0x340d1825708ad 0x87c05a42578142) (q (w 0xbca05ac4c7001a 0x34a10fc0430752 0x34e1ff8827043e 0x217406282210955) (w 0x41410f80d2843f 0x1ae442187a510b2 0x34e08480bb00be 0x87e11080311469))))) (q (q (q (w 0x87e015821f04d9 0xa060ef80f503a6 0xa02158c44d134d 0xdfc12680010562) (w 0xa04069428180d6 0x3412681a31202 0x34c05a40d38082 0x9c22b40b58342)) (q (w 0x9e0ef80010212 0x3d407982eb00d5 0xa040134281934e 0x10400681a3049a) (w 0x10401380b4804f 0x68c06980a1018e 0x1ac1268041001a 0x95a013c1a1004e))) (q (q (w 0x12440358041004e 0x2d60138041098e 0x1b603580b500d9 0xce2036c06d0439) (w 0x31c01340c7867a 0x9e03580b50c3e 0x68c126802700d9 0x7b2013c041001a)) (q (w 0x1b63f2839d004e 0x2094301806d0355 0x201a036c15f077e 0x2d403640b58c16) (q (w 0x11bc216805f007a 0x2840c780010212 0x28dc013406d8986 0x34e0ee81e28143) (w 0xb41e580d30e45 0x3cc0e982670246 0x154062822f020a 0x135c0cc40d389ae))))))))) (q (q (q (q (q (q (q (w 0x6ac06941ab9472 0x34e51d81fd07a2 0x28fc26b8a1f1479 0x7b406941ed9482) (w 0x290a069ca230ec2 0x7b61cb80e7148a 0x12ec51281ed01a5 0x314015821b0062)) (q (w 0x12403581a300aa 0x34084805f1086 0x80c02d824d0082 0x87625d802a81a7) (w 0x12400081df00d6 0x1adc12b80d284af 0x87402e40d3898e 0x77c10e82b8843b))) (q (q (w 0x127a10ec00110d6 0xbc024887100aa 0x604091872284af 0x25aa0c0c22f020a) (w 0x602140c9c90212 0x32410d41818502 0xac62a985868193 0x15aa15cc2b10ad5)) (q (w 0xafc15c42bf948e 0x158c52480bb07ae 0xe5c15c80c88573 0x10400681a30086) (w 0x934084805f06fe 0x1ac01580c50092 0x289406481808193 0x124062803100aa)))) (q (q (q (w 0x340d1826d0056 0x42402f806b0082 0x32412b40c9849a 0x3412681091086) (w 0x32410e40c98082 0x326035837f049a 0x9c02080c901a5 0x28606480a08193)) (q (w 0x340d180a100d9 0x9c035824d0082 0x1ac036818880db 0x1bc23740a18986) (w 0x1be04480bb016a 0x1f941fd806f012d 0x2ec017800d0346 0x4126810900be))) (q (q (w 0x104035806d031e 0x10403580a080d7 0x104035807280d7 0x234037803a80df) (w 0x9c03586b700da 0x10400681a3104a 0x182013c06d0176 0xec02e403b804e)) (q (w 0xf7c1ce8a4a8083 0xfe403b406b810e 0x10ec03686f080db 0xc4421b81b30092) (q (w 0x8d40e9826703aa 0x124113898d045e 0x94038803700db 0x1aa037c02706f2) (w 0x1e4768825500de 0x94766406b8326 0x1aa037c02706f2 0x1dfc012800100de)))))) (q (q (q (q (w 0x182035c02706f2 0xcaa035c1a300d6 0x1bc035406f8c0e 0x1ae3bf817f0212) (w 0x252a035c06b0081 0x293c526407380d6 0x28c45298a510efe 0x295203bc5df149a)) (q (w 0x28652b80978352 0x4c411780f305ad 0x296430f40b58762 0x2d2064c33d0672) (w 0x2d41f281a90192 0xdfc01283f501a7 0x60405041818352 0x34a050c5df14b6))) (q (q (w 0x941fa8a5d012e 0x28204bc1a906fe 0x7404bc3f5012e 0x286530803514be) (w 0x282069c0bb0af9 0x298a050c00101a6 0x25c21a85df0462 0x32204bca6501a6)) (q (w 0x32404b40c987ca 0xa0c0d083f500d6 0xd144c6822f01e2 0x177c53383c2812f) (w 0x1a3a078c7e10c2a 0x298452d818193ca 0x3c20c4c26511ba 0x17c43eb82830312)))) (q (q (q (w 0x1ac3bf80a90916 0xe74078809681e3 0x25e0248a6b14d2 0x2a40448a2d0c19) (w 0x63e035877f1dea 0xde40d1818f012d 0x2241fa800101a6 0x3bd4035877f0152)) (q (w 0x84c1a6409780ba 0x40698037124e 0x7d4066421d8346 0xae6082819484af) (w 0x8441fd8a6d0059 0xd415f82b8857f 0x3143bf857d02fe 0x13140d1804909ba))) (q (q (w 0xae412b42b980d6 0x87215cc06b0002 0x87404b421d8572 0x3bd404b80a0812f) (w 0x25e10e805d00d6 0x3c424b809700ed 0x1245358a69073a 0x34c0448379031e)) (q (w 0x1741fa8ef50152 0x1ac3bf81a3043a 0x1dc03940778002 0x2a4039894880e7) (q (w 0x29bc035877f1dea 0x1ae3bf817f00ee 0x7ba035c06b04bd 0x1ce2d085e900d6) (w 0x14e02989790281 0x1dc03940778486 0x400681a309ba 0x12403981ac80e7))))))) (q (q (q (q (q (w 0x1de00a837c80e7 0x1ce021807700e5 0x29ea03bc06b14e9 0x1fac53e81a300d6) (w 0x1fac53e825514fe 0x9bc1b48a82812f 0x68c02e832d098a 0x28454040a180d6)) (q (w 0x24c37c871b0346 0x26d40218a85086a 0x127405040f18d3a 0xca424c8a89150e) (w 0x2a2a050c00f0002 0x63e2d089cb00d6 0x2a344db818f0141 0x3c2050c46b1396))) (q (q (w 0xca4035805d0142 0x26dc0c7800f0002 0x28623589cb151a 0x419480a1012d) (w 0x2a34547818f001e 0x29e204bc46b1396 0x272c4db8a8d012e 0x29da04bc06b08d6)) (q (w 0x1da04bc06b012e 0x27c2ac808d012e 0x2a4c04e8a9080ef 0x27454a40a18fd6) (w 0x2a640bf85a5152e 0x2a7c04b8a9c81e3 0x2a7c0c78a9a831f 0x3c20c7c0970b66)))) (q (q (q (w 0x3c405040f1831e 0x63c54c817f0b4a 0x2a8405080768143 0x2a9a03bc80f031e) (w 0x3c62628aa906d2 0x455580f11549 0x1740788aa281e3 0x6b65588aae81e3)) (q (w 0x2acc4d981ad1559 0x16bc0d6820c835b 0x2ad4448848b0c2a 0x2ada0d6caab0c3e) (w 0x7bc0d641ef84de 0x25c2d9806b1572 0x27c2ac85a1011a 0x1a3c2fd8aa10142))) (q (q (w 0x2a6455e89e31576 0x6b60bf85a5031e 0x2aec34781ad01e1 0x2afc55e806b13c6) (w 0x2b042d2808d012e 0x2a6421a817f0ab2 0x63c55080a1013e 0x169405080768143)) (q (w 0x1dc539407782fe 0x25c5508abd00d6 0x5fc2ac85a5011a 0x1dc5384077831e) (q (w 0x1ca03bc17f0b4a 0x25c564407380ee 0x2b32050cacb068e 0x3c405040f180ee) (w 0x3c40508ac68143 0x2b3c0c78ac4831f 0x25c050868f0686 0x2860788acb00ee)))))) (q (q (q (q (w 0x25c56580a11585 0x28403940a180ee 0x13402981a280e7 0x1740008ad10006) (w 0x2b4c2dd83690007 0x1f0c2b68a2b013e 0x10c04b827115aa 0x168456b80a100ee)) (q (w 0x134039404d9396 0x136245834515ae 0x832001cad90005 0x187c30a85af155a) (w 0xda4029800280a7 0x25c03584c504de 0x2b2c05080770086 0xc02640039396))) (q (q (w 0xe20e868f1562 0x27a026c0a115b5 0x2aac5508ab50f86 0x2b94203889115c6) (w 0x25c03b8ae880a7 0x2ec4d940738142 0x3c403940f1802a 0x2b140398ae680e7)) (q (w 0x14a039c09700ee 0x26dc050806b00e6 0x14e04b8077158a 0x1dc562805315c1) (q (w 0x1cc56f4073812e 0x1dc56289cb00a6 0x14c56e4053812e 0x25c56289cb0b42) (w 0x14c026405380ee 0x13603b8aeb086a 0x203c576804d0005 0x16845658abb0bf6))))) (q (q (q (w 0x251a001c4351396 0x272c2d080530006 0x26dc00189448007 0x2bbc02989cb0ab2) (w 0x156400189b50932 0x11ac02989cb136e 0x9c00180608007 0x14e0268024809b)) (q (w 0x2bc2026c05d0099 0xc1c1eb407388d6 0x2bca04bc3bf00ef 0x22c57b8af5067e) (w 0x412a807707f2 0x28404b40a18346 0x25e303810900d6 0x29404b40a18b02))) (q (q (w 0x1b2c06b40979542 0xdc0688af9014b 0x4fc51c80610092 0x53c08282810332) (w 0x50c167823304ce 0x27c43582550da6 0x2b8c2328afb0af6 0x1de2b98076831f)) (q (w 0x1da0d6c5fd087d 0x63a03bc06b035a 0x154c05485e900ee 0x2b2c0da869d0072) (q (w 0x1ac02d841d15fa 0x42400086070346 0x1dc04b40778006 0x28203bcacb0006) (w 0x27944b7407780ee 0x3b4404b89e2812f 0x2bd457b40a1877e 0x7ea0c7c3f90116)))))))) (q (q (q (q (q (q (w 0x278c04b83d5112e 0x25e04b818e812f 0x25a0c7c74f15fd 0x2b8c37c8b01031e) (w 0x8bc04f826715f6 0x2a4c12a82810ada 0x2b2c57e841d1606 0x2bac02180010346)) (q (w 0x2c1c2d287c3160a 0xc08483f50c0e 0x25c050409780d6 0x2c1c2d2800315d6) (w 0x169404b8076812f 0x10745818003160e 0xe55c8acb15fa 0xc2ef800300e5))) (q (q (w 0xe001804c8007 0x1052001c00300a5 0x13602e81a30006 0x2c3c5868b0b0365) (w 0xcc0298b0880a7 0x1f94029802a80a7 0x249c00181a906d2 0x2a4204834280e7)) (q (w 0x1ce03b807280ef 0x1f943f182931621 0x2c4a03bc05b1da2 0x25c2d54097962a) (w 0x1adc13788870c32 0xe2443940978c62 0xe5405080968143 0x25c03b409786aa)))) (q (q (q (w 0x2862d4810e80ef 0x68401a80a10435 0x42400081cb0006 0x184013805d07ea) (w 0x9b2050c06b00b6 0x16a444b801f040a 0x68401a87bf1d9a 0x9408480010396)) (q (w 0x16c00181a907ea 0x184013805d00d6 0x28608480a08213 0x2c5a03bc0a100ed) (w 0x13143f2802f0352 0xfd42168b1900ba 0x2842b18b1a8213 0x63e76880a1019a))) (q (q (w 0x6b60d487e51639 0x6b20dac03f0c09 0x14000800d036a 0x215a0d6c05d0006) (w 0x92c50b814f003e 0x16a413380010092 0x8bc01b81a103df 0xc0d480471392)) (q (w 0x1ac02d86070346 0x4c41158b1e83f7 0x6a40d189c90762 0x2b940c0420d86e6) (q (w 0x60646883431026 0x99421a81810419 0xdfc0128ab911ba 0x11c0c080008303) (w 0x606050832b0006 0x1fac21e818103f5 0x6b20c0c0a107ca 0x1ff42f041ad8302)))))) (q (q (q (q (w 0x8360cb810483f7 0x16a4125820d1465 0x105c10e81fa843b 0x26240248a4d0652) (w 0xfec046848b092e 0x804590811a83f7 0x26c403f4201901e 0x874571421d940a)) (q (w 0x28c210ec5810452 0x1694006806b1316 0x158c114821c8453 0x2c8c10e8200843b) (w 0x273c2d48b248403 0x8a64e7826c843b 0x97e59382290091 0xea4495825f0439))) (q (q (w 0x9ec2c1421d87f2 0x97c10e425f80fe 0x7160498573038a 0x92c26e81c50401) (w 0x122c24e84970092 0xf94480856300b6 0x99c1d18001098a 0x1f9407b8231045e)) (q (w 0x414091818100ba 0xc01741c59392 0x6a410081c48403 0x340d180030142) (w 0xaf450b8b24838b 0x273c0f2421d853e 0x7bc0f282ae83cb 0xfe40f2892a83cb)))) (q (q (q (w 0x92c0a783fb0106 0xda42b185a90092 0x7be1d480f504ce 0x79212fc5a9164d) (w 0x24040d083a304be 0x43f28ad101ea 0xc035805b00ba 0x2b440f281ee83cb)) (q (w 0x17400180010fca 0x16c05083e50302 0x79410e41e580d6 0x1f9456880f504ce) (w 0x60402e80030002 0x2841f2806b00b6 0x712017c003005e 0x7ea0e2c06b005e))) (q (q (w 0x1f9407b8231038a 0x60402e83e500b6 0x17440918001098a 0x6a410089c9020a) (w 0x340d180030142 0x6b2017c06b005e 0x63a0d6c0a1005e 0xbe0c0802f035a)) (q (w 0x284001802f0211 0x1ac0178076805f 0xc002800100ba 0x1ca03bc03707ea) (q (w 0x14000803700ee 0x2841fa805d0b42 0xfd4039804c80e7 0xdc0268404809b) (w 0x25c2d0807306fa 0xfd4035802f0142 0x16840268402809b 0x134164404d8142))))))) (q (q (q (q (q (w 0x11c0008025005e 0x237430381a30352 0x1ce3f2805d086a 0x1de1b08b290361) (w 0x2cb41368a6b1656 0x296c5308b2f152a 0x23740c486cb07f2 0x93c598828904ca)) (q (w 0x2cd45994097847a 0x285c08480968213 0x14c13381d50522 0x92c0198b39166e) (w 0x16a4125810e80a7 0x7a404b829e812f 0x25e0f582a1053a 0x2c2404bc097055d))) (q (q (w 0x14412d80ea8303 0x92c00f85a901c2 0x216c0c486c08313 0x1b0c17282a51676) (w 0x6240c0418991e6 0x6240c080528303 0x952029c0370092 0x60402941818656)) (q (w 0x682029c6070456 0x8bc079821b07da 0xbc0d182550282 0x2540824181809a) (w 0x9344e481a1006a 0x6a40128125009a 0x340d180030142 0x6b677a8664831f)))) (q (q (q (w 0x6b605081ad12a1 0x28412b81ad031d 0x6a40c78180831f 0x6160c280008303) (w 0x4d409881b5163d 0x1be037805d15a2 0xdc10980b50281 0x6a40c7804d005e)) (q (w 0x2d676881a30006 0x6a40c780b500dd 0x612037c0a10006 0x1bc0c0406f80de) (w 0x2cfc59e40b5808e 0x22d409a8438826b 0x3bd42bb80710cca 0x6061be81d8826b))) (q (q (w 0x124a09ac1810269 0x1274245800f0ca2 0x140078134801f 0x4d600f814e801f) (w 0x6842d481350069 0x124568824b01ea 0x134001806b00b6 0x4037818f00ba)) (q (w 0x1e409a800e826b 0x2d0404b400f8506 0x404b8188812f 0x2d0c0d14097800a) (q (w 0x63c1b480030352 0x4d404b413580de 0x6a40c7802f00d6 0x13402e806f0006) (w 0x28404b800e812f 0x2d2007c18f005e 0x14a04bc003001e 0x3c0238001012e)))))) (q (q (q (q (w 0x1ac02d81a900de 0x13401780a10006 0x3c039400f831e 0xc3e940038006) (w 0x80c5a2400f8342 0x2d1c017869c805f 0xf6c1a2803900b6 0x8cc076822502ae)) (q (w 0xf3c147824103a6 0x18411381cb1692 0xc02f81a30426 0x13612b8048805f) (w 0x2c92029c3e51695 0x4141d187a50dea 0x1ae0008a33045e 0x1ae4139806b00a5))) (q (q (w 0x80c1f2805b1086 0x94001805f0192 0x14e262800d0346 0xd141ce8b4f1699) (w 0x1ae19486af117e 0x1a403d88bd16a1 0x1aa037c9350c52 0x2d4a035c62900de)) (q (w 0x1ce06b82c3032e 0x8bc16180db029d 0x2d5c1258a3316aa 0x68c09f8b590002) (q (w 0x25e001805f001a 0x2d54068809700e5 0x2d5c59a828716b6 0x13745ae8a3280e7) (w 0x25c03940978496 0x68c1258a2509ba 0x1ce001805f001a 0x16c49a807300d5))))) (q (q (q (w 0x2d8c5b08b5e80d7 0x164039839e80e7 0x1cc4bb4073831a 0x1aa039c9cf10aa) (w 0x1ae26e824b00e6 0x1aa039cb590001 0x242c136833b00e6 0x86c062845503da)) (q (w 0xcba035c0490056 0x1cc05440738faa 0x1a2a039c629067a 0x28443840a180e6) (w 0x2d422a40b59216 0xc02f800d0346 0x33405a806a816b 0x68c012800300be))) (q (q (w 0x9cc093406b801a 0x3362da8b64816b 0xe6a066c0cd0001 0x10c2d080bb0b66) (w 0x5041ec80350652 0x4d626e8b670332 0xe8c11781350199 0x209a066c421006a)) (q (w 0x21542108b690756 0x9b409a80cc826b 0x16c0fa80490436 0x340d189350d6e) (q (w 0x336262800300be 0x36006800308b1 0x36093800d0199 0x1aa006c00d0169) (w 0x34029400d801a 0x6c00d085a 0x0 0x0))))))))))
private def deltaC2 : List (Nat × Nat) := [(1,0x1f20bb),(2,0x1fe0db),(3,0x1fe05a),(4,0x4001fe0eb),(6,0xf907083601aa057),(7,0x3f01f20da05a01840bc050),(8,0xb804d80fc06c035013007003701900b005001c),(11,0x34217c07f83540fa07902d8150070035),(18,0x3e41c207c),(19,0x3e40fa055),(23,0x7f03e41dc0eb07103601a80c805c02d40c205b),(29,0x3e41a807d),(32,0x3f01f20d4),(35,0x7e83e41d40db),(38,0x7c83841aa056),(39,0x1880bc05702900ec06e019),(40,0xce81880a4032),(49,0x3fc1ae0b7),(54,0x1d00d606482200fe06e03081780b6055),(55,0x1f20d605b82d4146098),(57,0x6a82dc16a095),(58,0x35c192099),(59,0x10804402100f0070030012),(64,0x3a01c40bf05c02dc1640a6),(74,0x34207d03581800a8035),(75,0x7f02d815c08c03e),(77,0xd6067032018e0c5),(80,0xf906a82dc16a0a8),(81,0x3fc1760af),(82,0x189031815c06e017),(83,0xf9074836c1a80c5),(87,0x3841ae0c9),(88,0x16402a812405a029),(89,0x74038819e0cb),(91,0x7f83e41d60a9),(92,0x1d00e206b82d41660a8),(96,0x79036018806a029),(99,0xf905b82d0152088),(100,0xf906a82dc1680a9),(105,0x3ac1760b7),(107,0x6240c6012),(110,0x3f81c00b405401fc076035),(119,0x7901a80c8052014),(120,0x7f83b01d60ca),(125,0xf90750380190055),(126,0x11a02d0070036017),(128,0x790360188070024),(132,0x15602f015c092043),(134,0xfe07002d015003b),(135,0x6b02900d4064029),(141,0xe8071033818c09e),(148,0x70835c1aa0cf),(155,0x6840fa03c),(164,0xb201880ba04d),(167,0xd281880a4032),(170,0x7d01d80e006a029),(175,0x3e41d60db06b835016a0a8),(176,0x31a127),(183,0x77038818c027),(185,0x312145),(186,0x156037815c0a404f),(191,0x1d60b2),(200,0xb204d00aa05301c00d4064024),(201,0x7c832416e099),(203,0xd081880a4032),(210,0x1460318138090047),(212,0x3e41d406f),(213,0x17e03f815c06e01f),(215,0x77031816e0a3),(220,0xb201ac06a02d),(221,0x6b8354192096),(223,0x7402980fe06f),(224,0x17c03e816c06a01d),(230,0x35c186096),(232,0xee074038816e0a9),(235,0xf9077038816e0a9),(238,0x15602f015c02a013),(241,0x6140c6012),(248,0x7c83ac15e0a9),(250,0x35c1aa0c9),(258,0x1880b805502900d4064019),(262,0xbf81880a4032),(263,0xa3813805c01e),(266,0xea070035019006e),(271,0x2a80c804c01700aa035),(276,0x4c015c06e017),(277,0x8003e41aa0c9),(278,0x9c0480238108044012),(283,0x7d03c816c09a038),(285,0x1fe0e006a02dc16807902a8148070036),(287,0x4b024011c044012),(290,0xfe07783a819c0bf),(291,0xc604b024011c084012),(292,0x790310148070032),(300,0x6b831c15c09e),(302,0xf906b82dc152098),(303,0x26c03801b80d404c016),(309,0x7501e40a4032),(315,0x1dc0d706302fc16e097),(330,0xf9075832416e0a9),(337,0x3e01c00d606a83201880b5),(339,0x1d00b805b82c0152088),(344,0xd6067032c1900c7),(345,0x3fc19e0be),(346,0x5900d6044),(355,0xb201b00d6044),(360,0xb201b00d6024),(361,0xb201ac06a029),(364,0x2c80ea05a02a00d8044),(365,0x17c0b805b829813e099),(366,0x3c81ac088038),(372,0x3ac1840b7),(393,0x3b818c0a3),(394,0x7f83ac18c0a6),(395,0xfe07501f80fa06d),(398,0x7f833c1740b6),(405,0x4001fe0bb),(409,0x7183541880b5),(411,0xf905b82a4148088),(423,0xaa05202480d4052019),(424,0xef06b82dc14e09f),(426,0x7c832416a099),(428,0x5901d40c803e81b00aa024),(430,0x1840be057),(434,0xb201f40d6024),(436,0x3801ac05f),(439,0xb201ac0aa049),(440,0x15402b815407a01d),(442,0x6b8324132096),(443,0x1c00b705a02a40f2039),(444,0x7c83a80f806f),(448,0x6401e40d6055),(449,0xd083a80dc04a),(451,0x6482dc1660a9),(456,0x7703ac18c0a6),(457,0xf905481840bc05702400ec07003701a80a0032016),(460,0x7703a01c4027),(461,0xeb07102d41640a2),(466,0x3bc1d609e),(470,0xb201ac0aa04d),(473,0x5b82d4152096),(475,0x19d0310148076035),(477,0x3c81b00c4024),(482,0x1e40d6024),(483,0x34207d02e01540a4032),(484,0x3c81880a4032),(486,0x3c81ac0a4032),(494,0xd705c02dc152099),(495,0xb805b82c8152096),(498,0x7c8354152099),(499,0x1c60b805a82c8150099),(505,0xb203a8150035),(512,0x6a82d4164095),(516,0x71835416a095),(524,0xe306a82e016a0a8),(530,0x16403601880aa049),(532,0xb202940fa06b),(537,0xb501b80d602a),(542,0x7c835c1aa0a9),(546,0xb501fc0d604a),(547,0x8003e41ae0c9),(548,0x7e83e41dc07e),(549,0x7e03500ba05b),(551,0xe8071032c18609e),(552,0x6102cc144097),(554,0x5a02a00fe03b),(557,0x3601ae0c3),(560,0xea06a01fc0de054),(565,0x3ac1840bb),(576,0x8003e41700a9),(577,0xfe07d03701b00bc05c),(580,0x7c835c152099),(583,0x6b03500fc053),(584,0x7c836016e0a9),(594,0x8003e416a0a9),(595,0x3881840b5),(599,0xed05c02d415a094),(600,0xee07403881ae0b5),(602,0xee07403881ae0c9),(604,0xf907703881ae0c9),(612,0x4d01a80b404c00e0064024),(613,0xfe07503800de060),(614,0x1d4063),(615,0x1fc0fc06a01f80c205d),(616,0xe206503241880c3),(623,0x1c00d606a01f40ba056),(1891,0x3fc1d60be),(1892,0xb501b80d604a),(1896,0x3e41ae0c9),(1903,0x5f02dc146096),(1906,0xbe05c02dc1640a9),(1907,0x1f20e807102dc1640a9),(1909,0xe806302dc1660a9),(1911,0x3fc17c0af),(1913,0x1640a3)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem readyC2 : fits4 (runProg 6 (evenMask 217) (bankC1,get4 bankC1 0) progC2).1 deltaC2 = true := by rfl
private def bankC2 : Store4 := carry4 6 sCollective deltaC2
set_option maxRecDepth 65536 in
private def progC3 : Prog := (q (q (q (q (q (q (q (q (w 0x132006c4c50019 0x940138061001a 0xba012c037001b 0x11a017c001004a) (w 0x134017404d82be 0x9fa017c5af0862 0x70c1048213051e 0x84c13f404d836e)) (q (w 0xf8402981da80a7 0x283410483e3051e 0x72c0188033036e 0x1ac026406b844e) (w 0xac223404d8062 0x136035804c80d7 0x132035c3891051 0x129411381cb00d6))) (q (q (w 0x240268060809b 0x1360af8001004a 0x1bc205ac1bd048d 0x8cc066c157016a) (w 0x1641ed820c824f 0x41409a8126826b 0x2d340a0805b0d96 0x2dac1618196824f)) (q (w 0x34418f836101ae 0x88c192817d030e 0x6640a9899701fe 0x72c119815716da) (w 0xb140a9814082a7 0x54c1884153844a 0xa4c1338209045e 0x49e0a9812682a7)))) (q (q (q (w 0x1fd41c28b6f1275 0x261c0be865c82fb 0x6065b88aae82fb 0x2dcc43f818102f9) (w 0x5f603e870b0dc6 0x616314870d1dc9 0x18a41d9818502f9 0x5f652c835513c2)) (q (w 0x181c0d1817d024d 0x5f605d83d6824f 0x5f6021817d06f1 0x2dbc181817d024d) (w 0x13a038cb7500e2 0x9b2027c24b003e 0x13e02d8035009e 0x541564127909a))) (q (q (w 0x181c0c481268313 0xfe40be41278346 0x1b40be824e82fb 0xdfc1ae834902a6) (w 0x1b6012822700f2 0x21ac1ae806d024d 0x6da036c00300be 0x49c3da412796ee)) (q (w 0x49e02a82270062 0xac019812700c1 0x54e0a9802482a7 0x2ec05485b50c05) (q (w 0xec409889fe82fb 0x2de401b418f8456 0x6b40c741ad8092 0x11c02281a906fa) (w 0x3400281a3004a 0xd240c7817c831f 0x6d61338b7a831f 0x68c5be81b5045d)))))) (q (q (q (q (w 0x6d20dec8eb0c0e 0x17449389a701ea 0x16c000890b004a 0x18a4037839a81eb) (w 0x1be05d890b0692 0x16a0dac3b30141 0x249c35141c38452 0x181c0e2805c838b)) (q (w 0x6a401a898d0346 0x17c02741c5894a 0x4012835d0006 0x13c0e2404f8142) (w 0xa4c1338123045e 0x13e00080250f52 0x6d2050c04f0385 0x242c027839d0142))) (q (q (w 0x1be027806e809f 0x6f2050c06f01e9 0x242c012805f0142 0x16c02780010006) (w 0x13c0c7404f80de 0x40278152809f 0x286314817e80df 0x10207ac0a1008d)) (q (w 0x3145bf40f581ea 0x11a0c7c05d02a7 0x5f40c7417d82fa 0xd745c081050246) (w 0xc02f800d004a 0x5f602780050346 0x3d6027817d01e9 0xd54037c0f500dd)))) (q (q (q (w 0x13c0be806c82fb 0x401280790692 0x1b4038406d81ea 0x21ac012835d044e) (w 0xc02f80f50002 0xc3c1a4817d06fe 0x1c65b48b7c80db 0x16c11480711035)) (q (w 0x17c13986b7126a 0x245c0d180250006 0x1c40364071870a 0x184027806f00f2) (w 0x13e0278041009e 0x1b4026406d8092 0x158c026802e809b 0xf41df87dc805f))) (q (q (w 0x170c779406f8686 0xd1c038806e80e3 0x12e4037802e80df 0xbe02181a90176) (w 0x10c0d480bb0961 0xbe07a802e81eb 0x2e140a681e31705 0x84c0e58b6d026a)) (q (w 0x57c0008061044e 0x41138052826b 0x14e02388e11676 0x7544ff80530269) (q (w 0xec411a82330262 0x16c0d18827020a 0xd54244882b0c0e 0x3410a405380d6) (w 0x4d607687e680d7 0x27fa011c1350045 0x534011414d970e 0x9402380010426))))))) (q (q (q (q (q (w 0x181c0d1806d1da2 0x5f64e684008047 0x1b45c4817d0685 0x8e0be802282fb) (w 0x5f641883bf094d 0x1041a3817d0079 0x1fd448a806082fb 0x2ec05c817e831f)) (q (w 0x1f945a0802a8173 0x2e20dac0250352 0x2e60028001036a 0x341be87df00c1) (w 0x2e20dac05d004e 0x1b205cc05d036a 0x6d405c41b59da2 0x9c05c818e8173))) (q (q (w 0x2e40be40b980ba 0x8a027c04f0092 0x116c2534023809e 0x8a05cc3470176) (w 0x1aa011c06d0172 0x1ae0368ed10046 0x8bc1d18b8b1039 0x180c41383a9077e)) (q (w 0x2a402d81a30c3a 0x158c12e80b703e2 0x2e3401540b98fea 0x181c0d1821300c2) (w 0x940af8001009a 0x1b40278ed10046 0x2ec0af80b882bf 0x3b4430f800300be)))) (q (q (q (w 0x2e403540b980da 0x8c035805280d7 0x13c012800300be 0x8c017402380da) (w 0x134303804f00da 0x3d42b181a900de 0x8e027806d0046 0x341b48023001d)) (q (w 0x181c020400f8066 0x1360178008805f 0x1140138b411411 0x21f2027c1a900ba) (w 0x14c02740538c0e 0x3b4401180250006 0x1ae0aa805c809f 0xd0c5c88345171d))) (q (q (w 0x181c00483f301c2 0x86c0e480030d72 0x1b602d80230342 0x9b40d0834f00c1) (w 0xac037821a80df 0x2e4a037c0010396 0x29e05382e9077e 0x1ba053c0a7008d)) (q (w 0x1ba41de406f814e 0xba400c83bf0236 0x6600080470176 0x2e5402182130891) (q (w 0xed41fb8b96814f 0x2e64483813107c6 0x2e6c11240b9881e 0x3d405c40f586d6) (w 0x2e745ca8a0d0066 0x1ef4015821b0442 0xc02f80f904da 0x72c0118a65049a)))))) (q (q (q (q (w 0x29a05cc025044e 0x940e582270172 0x29e768802700ba 0x29a05cc82b04b9) (w 0x2bda053c82b0172 0x16d40008255012e 0x1d642c38329048a 0xf7a04bc63707f2)) (q (w 0x3d604385631dd6 0x31c5cf80f5012d 0x2345cf8ba0812f 0x24e40c040c78b1e) (w 0x21c153808d00f6 0x21e19b81d700fa 0x75c03e8087018d 0x21c04b40878922))) (q (q (w 0x21e2b1807d0922 0x17c00680230219 0x25c04340978006 0x2407d40878346) (w 0x9c02e800d0c0e 0xe840638086818f 0x31e0198126810f 0x402480c70055)) (q (w 0x12440128097000a 0x322063c00d0b1e 0x55410d40c98046 0x17407a81a081eb) (w 0x64c1158a650c0e 0x16bc24e85ca81eb 0x1a745d189ae81f7 0x46e00a810d811a)))) (q (q (q (w 0x3ee004811b01f5 0x49e20d869b0d39 0x162c5d28a070d39 0x57c093415f811a) (w 0x1a72093cba5011a 0x57c093415f8a96 0x2e9c0bf8313174a 0x49c07d4127802a)) (q (w 0x21f207dcba902fe 0x2c7a0afc6070012 0x1140d087a50c2e 0x17c011800d00ba) (w 0x57a022c1a90006 0x1160118003008a 0x14001804501f5 0x2ce05982b0808b))) (q (q (w 0x49c1eb80b30235 0x2ec5d4801502fe 0x2c2a07dc0050006 0x2d2208dcb0f161a) (w 0xda4493814d0236 0x4012800d00ba 0x3ea08dc1a9000a 0x46a07dc6070236)) (q (w 0x8c001800910fa 0x3ee08d80fa8237 0x3d2022c0fb0089 0x8c001805f008a) (q (w 0x1160228096808b 0x31a022c0450191 0xa5404b40c7808a 0x184013805d008e) (w 0x3b9a023c001000a 0x11541c3820507f6 0x3d607c802304da 0x3d207dc0230341)))))))) (q (q (q (q (q (q (w 0xc02f807901f6 0x68c022837310d6 0x2eac01a40798c0e 0x56c0c4815902ae) (w 0xaa40d181ff06ce 0x90207acbad173a 0x46c5d7411b82b6 0x46c07a411b970a)) (q (w 0x9b410d87bd08aa 0x1741b9886b06ba 0x8c53280250076 0x124001805f01f2) (w 0x64c02280fb1762 0x17407a807881eb 0x1840c980450076 0x11400687bf008a))) (q (q (w 0x11401d80468077 0x11e01d80c68077 0xec0118047010d 0x1140308045001a) (w 0x11601d80a68077 0x53459c80f307e5 0x2a2023c1a90342 0x2ec22d80798122)) (q (w 0x21c0234087868e 0x3240fa8023004a 0x112023c0610076 0x11400c4045808e) (w 0xec023802700ba 0x17400c806e8033 0x3b4441580b9004e 0xec0118047049a)))) (q (q (q (w 0x68401d882b04da 0x6403640198046 0x9c0354027812e 0xc02f821b0392) (w 0x8c0d0801900b6 0x9c0274027887a 0x13201dc0050002 0xee04b80270076)) (q (w 0x2ecc0ff836d03f9 0xf2c49f8bb7176a 0x1161548243043e 0x11e4d48bb9074d) (w 0x11a026c3a9037d 0x3b42428bbb009a 0x16c0d1800300be 0x11c02240478032))) (q (q (w 0xac13680310442 0x122448080610342 0x8c0018052808b 0x10601380b70082) (w 0x17c2b180410089 0xc00c805b004a 0x9e0138ed10046 0x3a013c0270075)) (q (w 0x1f42007c025004e 0x145de403b801e 0xea020c00300be 0x68c00280010082) (q (w 0x684001805f0f96 0x273c011800d06d2 0xee136801900b6 0x2efa020c3e500c1) (w 0x225c015803306d2 0x11601181a1020a 0x43c02e81890069 0x86c12581c902aa)))))) (q (q (q (q (w 0x1ae402d81a10092 0x401180270032 0x25c001805f000a 0x7540238044808f) (w 0x1160d18b7d046a 0xac5e18bc1005d 0x181c48c8480805f 0x3e0028047001e)) (q (w 0x11c48c800f005d 0x340078044801f 0x9c024800300be 0x3e00c805b004a) (w 0x3e023800f0081 0x9c024800f0075 0xe4a017c0250066 0x240413689cf005e))) (q (q (w 0x6840248369001e 0x16c01380470a66 0x3401280230032 0x1f1a001c00300be) (w 0x341bb400d8006 0x3c11d400f8a5e 0x18c24740199352 0x8c00c40238a62)) (q (w 0xedc10c80bc8033 0x8c01a4023803e 0x962da80008047 0x238c51980250069) (w 0xca411c821901da 0xb6a013c3df0122 0xbc013402f8f02 0x2f1422240278c72)))) (q (q (q (w 0xbe0178000805f 0x1744076803b96ce 0xd411c81f90432 0x2e9c5e4869c8083) (w 0x2740228bc6808b 0x154c2a58586808b 0x1160238044808f 0x112026cbcb0cf9)) (q (w 0xe92022c09f009a 0x112026c0bb087e 0x1165e683df009a 0x112027c77f1dc9) (w 0x11602f877f009e 0x2441ce8b4d0049 0x1a72027cee50c6e 0x10fa029c2b10ada))) (q (q (w 0x1ac029406b93fa 0x21fc4c380bb0dae 0x24c2c0887e80a7 0x14e036805280db) (w 0x1f41968053009d 0x13c022404f8092 0x1f411c821904a2 0xd45e7805c808b)) (q (w 0xf240fc801f0f4a 0x92c02f80f90472 0x1f400280010f06 0x112027c3dd0092) (q (w 0x9b41ee830f009e 0x102022c27308d2 0x68c1ee8049008a 0x684234826d009e) (w 0x9cc006852f001e 0x1f402080268083 0x13c0d183dd0092 0x3c0d0846904da))))))) (q (q (q (q (q (w 0xac139800d0a5e 0x1060c08ee4804f 0x11649e89391275 0xa9a020c0450081) (w 0x1140204045811e 0x106047807d070e 0x114013404597a2 0x9b4297800d04e6)) (q (w 0x8a013c1a108d2 0x1c0e581a1004e 0x13e00182528047 0x2f540cb80d517a5) (w 0x36c161805080df 0x8cc043806e810f 0x86c01c8bd70266 0x25e3ad804e80df))) (q (q (w 0x1be1d4809700dd 0x25e5028a03135d 0xc5204ec0970d39 0x2e8c05d8015013a) (w 0x1ba04ec0150176 0xe42037c08f013a 0x29c03740a7807e 0x5425a406f807e)) (q (w 0x29c03740a78176 0x29e0ee80cc80df 0x72c1b480a70091 0x54053806e814f) (w 0x2f64119844104a2 0x7e4229821905c6 0x8e417c8bdb0792 0x16c02f802b00b2)))) (q (q (q (w 0x1840e58bdd006e 0xebc1f88bd280df 0xe410d814302ae 0x23403e843e8073) (w 0x2740538038814f 0x65c1fc80d502fe 0x36c4e081968073 0x1edc05b8038816f)) (q (w 0xdc1b480f90496 0x8cc128805f0092 0x2f40fc8219040e 0x2884075403980c6) (w 0x2f7c0f940b98f32 0x31e0fe81a70f3a 0xb205cc0c70171 0x32629080c78846))) (q (q (w 0x81c21380c90171 0xac0fc826d0422 0x1240dd80bd17c2 0x2e62f9845100be) (w 0x1a74405854b17c5 0x1c5d2831317ca 0x3260bf80bb002a 0x2f9c0bf80c90171)) (q (w 0x2e60c58be90496 0x7f45c187990185 0x6ca07acbdf019b 0x3ee5cc83f117d6) (q (w 0x1ddc39c80fb01e9 0x35c5c18bef17da 0xac1db842703c6 0x2f8402f805b04da) (w 0x81c24281d5006e 0x7e410c82170422 0x17cc22881bb017a 0x3d605480c917e2)))))) (q (q (q (q (w 0x93a07dcbf304e9 0x1b34144810f85be 0x2fd409380fa824f 0x110c365807681f7) (w 0xb840248bf700b6 0x35c03b80fa80ef 0x1edc3d48b8501aa 0x1241b483b7010e)) (q (w 0xdc0648bf100be 0x85c119825103aa 0x1c05e81f90432 0x26a064c00f0342) (w 0x3ec03f40fb9802 0x300c0368245035e 0x22460240fb80d2 0x49c07d41278156))) (q (q (w 0x9c05e40fb980a 0x5fc603822f05ea 0xfec21b81f2829b 0x302c38b8a370be2) (w 0xdc1b48c0c82ab 0x1fe402f80490056 0x8cc0038443181e 0x1214229813103f2)) (q (w 0x85c0ea821904a2 0x57e6098c11017a 0x305c0c2807b1829 0xf6419486291816) (w 0x5f601b836904d2 0x6263d8891116a9 0x63e60e8c1b1831 0x6e3fe818f0035)))) (q (q (q (w 0x7c15a801b0311 0x30840878c1e8037 0x944229813102ea 0x43c00d410f8432) (w 0x92c0438b87006a 0x308c0fc85d10422 0x1c05e821904a2 0x46c12887a90142)) (q (w 0xda405e824b0432 0x9b401b805f0092 0x46e001862e8037 0x309408dc11b0915) (w 0xd4461341898812 0x3bbc0c7809e831f 0xef2009c2b30026 0x2c312860b04ee))) (q (q (w 0x2c009400b8c4a 0x30a2009c6290017 0x30aa0c7c8dd0812 0x64c0c741938006) (w 0x30b44dc89ae831f 0x30bc0d489b48353 0x7ca0d4c03507f6 0x6a20d7c239017e)) (q (w 0x126c4f283c5035e 0x1c5c61885f1086e 0x3b940c087048353 0x30cc30f862900fa) (q (w 0x1a0c0c04f186a 0x8e402741b3986e 0x1240da81b2836b 0xda461c41b38346) (w 0x6ca0ddc5311086 0x30ec0d841b38376 0x2e140d88bf28363 0x92c11981d501ae))))))))) (q (q (q (q (q (q (q (w 0x6f612583c88363 0x6c20dec1bd0091 0x30f40fc8217037a 0x17c00388750d96) (w 0xdc02d802b036a 0x30fc22181a30092 0x30441b482731882 0xc62141b19826)) (q (w 0x6c60de81b0837b 0x9cc620804f0375 0x6fe0de8c131822 0x6ca0d8c1bf0361) (w 0xda41398c410362 0x13c0de8c111826 0x9cc0d881808363 0x31120c0c80b0aee))) (q (q (w 0x6020d9c04f0362 0x6040d441818366 0x6063fc81b3009e 0x6a638b83c50069) (w 0x18a413988cb188e 0x6cc405804f0362 0x30440df8180837f 0x2a40c0818e8303)) (q (w 0x63e0d981b10c52 0x4e0d8818f0025 0x4e05480130311 0x31220c4c1b11895) (w 0x302c3188c4d0312 0x6040d8862904e6 0x62400941898366 0x9cc0d886290302)))) (q (q (q (w 0x13c009801a8027 0x6e62780070ff2 0x35c48f805118a1 0x1edc3d4828716aa) (w 0x2694119825101a2 0x92c0fc8219010e 0x2f4629813b027a 0xdc02f804906d2)) (q (w 0x1f7209ec1a304da 0x60662b8c5500e2 0x62632881810be1 0x4c0d1819318b1) (w 0x21c62d418f809e 0x39c1258b4d15ea 0x9b402f804918ba 0x6020d8c02b0346))) (q (q (w 0x30a0c0cc6118be 0x2fe38b80bd017e 0x17ec30180bf18c5 0x13c00985f1086e) (w 0x6ce4db8a36817f 0x2c020dfc8210db9 0x70c0df41c3962a 0x6fc1de41bf98ca)) (q (w 0x17c44db880f0152 0x31a4633411b8236 0x46a0dfc5df188e 0x31b46238c6b037e) (q (w 0x6fc08d81b28237 0x6ce3ac85868237 0x2ac03f81b30105 0x20c63740838b16) (w 0x6ce00184708107 0x20e60a81b30105 0x20a0dfc57718e1 0x18c46394083837e)))))) (q (q (q (q (w 0x20e0df8082837f 0x70e3fc85a118e9 0x18c42d081c30105 0x20c04e40839826) (w 0x177c634880f0b96 0x1c3463c8c768107 0x2763148c630fe6 0x62c16a8c7b17a9)) (q (w 0x32040168c7f18fa 0xc9c4e786b28387 0xe9c0e28746838b 0x70e0e281c2838b) (w 0x3aa0e4c92107fd 0x7220e9c0db1906 0x7240e141c983a6 0x70e39a80210186))) (q (q (w 0x74e0e3898d12f9 0x321402181d30385 0x321a0e1c573135e 0x70a0e9c3730e9e) (w 0x8cc108884303a6 0x3b4229813103f2 0x10dc05e8219090a 0x2c0462b856108ca)) (q (w 0x322436387e10b96 0x322a0e1c48b0be2 0x1fcc3ab81d78006 0x180c6238c6b18c6) (w 0x7640e141d98b16 0x202c0278013105e 0x204421a85a3083e 0x64c6088c4718d6)))) (q (q (q (w 0xa8a0e1c5df11d6 0x2a43f081d98006 0x76e314800b0c52 0x77602182c70bb1) (w 0x10fc1eb8c8d08e1 0x79425741e58006 0x2794634880f0d1e 0x7ae3f0833283cb)) (q (w 0x7962f881eb03c9 0xf455481e503b9 0x77621b8c69101e 0x79634d831d191d) (w 0x26604483bf0131 0x1c43ee809903c9 0x77204cc5f1000e 0x114c10881310132))) (q (q (w 0x76204cc0bd03f2 0xb1c01a41dd886e 0x2f20f2c1f90422 0x7940ee41e583ca) (w 0x31b40278013086a 0xec02441dd8bbe 0x12743c881928077 0x10dc0f2803a83cb)) (q (w 0x8442e880ed005a 0x10d405e81f90432 0xd413285df003e 0xee02780130346) (q (w 0x2620eec03b03b9 0x7ac054409983ba 0x2620eec5df0b42 0x31b4027801303ba) (w 0xec2ef84351922 0x177c04c81da8133 0x70a04cc03b18da 0x70c04e41c38132))))))) (q (q (q (q (q (w 0x2642ef8c4718d6 0x26404e8082813b 0x2746368c1303b2 0x274041811a8107) (w 0x20c05f40838132 0x311c63585df086a 0x27621b81ae8133 0x2a204ec09d0f09)) (q (w 0x2fc04e40bf87f6 0x32546498c750e2e 0xc64b409d8c62 0x318c64c8c6316e6) (w 0x19442fd88d50c06 0x46e04185df0be2 0x327412880071935 0xec636804f00b6))) (q (q (w 0xee04181f500e6 0xeea039c03b0235 0x2e1c63180bf0e2e 0x2fc03940bf8c52) (w 0x27201dc04f0076 0xee041804f0076 0x60201dc03b0131 0x1cc0d840738076)) (q (w 0x2f410c80ed04a2 0x20e301839a80e7 0x208c05d80f11942 0x276652803a8133) (w 0x14c405fc193194d 0x6060d18c068237 0x86407681810235 0xa720d8cca9017a)))) (q (q (q (w 0x70c58f41c3803a 0x3b43f382130996 0x2f422982190262 0x76408d41d98346) (w 0x46c0d8411b8346 0x19cc200411b8346 0x32aa0ecc8110363 0x76c3aa41db995a)) (q (w 0x71434a83a90ae6 0x315402d8caf0fba 0x315c61886730812 0x3b40c041c598be) (w 0x76e05e81818432 0x86424281db0389 0x210c0278013017a 0x71601d8c610ff2))) (q (q (w 0x71601d81c503b1 0xec63081c50235 0x27208dc013009e 0x274651409d8236) (w 0x27601d87f9009e 0x1fe402780131961 0xec08d8ca518c2 0x27608d809c8237)) (q (w 0x266549809d0131 0xb1a04ec1b117bd 0x46c04e411b8e32 0xec0278035170e) (q (w 0x318404e8098813b 0x26464f40998076 0x1ca04ec03b18c2 0x1fe40278013013a) (w 0x23646598c330076 0x1cc0c740738076 0x318404e8188813b 0x46c09e411b8076)))))) (q (q (q (q (w 0x4c039809d1952 0xec63087f9009e 0x264039801a80e7 0x18a4039800b0076) (w 0x1ce608801b8132 0x864076807302f9 0x4c0d18049017a 0x6c6098cb30ff2)) (q (w 0x57a039c03b009e 0x318400d8cb500e6 0xee02780130076 0x7e4108803b02a9) (w 0x13c00d8631017a 0x4c60440138026 0x4c00d814c8037 0x68c01d80fa8077))) (q (q (w 0x1ce093857c8077 0x19dc2458073196d 0x4c04c803a8133 0x3465d403b9972) (w 0x4c0d08cbf197a 0xd204ccc6d0462 0x10dc009800d05ba 0x5ac662409d9986)) (q (w 0x331c0b8817681f7 0x33240cb88a708c6 0x33146668ccb0e5a 0xfaa08dcccf09b2) (w 0x46a093c8370eee 0xf6c0c6881b024e 0x46e0908059104e 0x39402c811b01f5)))) (q (q (q (w 0x25f407d832681f7 0xfac6688a33023e 0x110c669884307b2 0x11ac46240fb8f0e) (w 0x335c5728ad7101a 0x20443c8849d0026 0x4f66508bf08237 0x2ec66d813d1365)) (q (w 0x10c2d9413d82ba 0x5360cc81410652 0xc9466e814d0279 0x263426e89a30086) (w 0x303c19687210496 0x338466f413d8092 0x338c14282ff051a 0x53605e821904a2))) (q (q (w 0x2bf4672814d0279 0x4f466c413d99ce 0x94407681f90466 0x68c00680bd0432) (w 0x5366758ce8827b 0x5560ac8ced0285 0x56466e81550299 0x92c4c684dd1346)) (q (w 0x1b1c58084650092 0x1cb40aa414d8916 0x337406d82610222 0x13745a683c91346) (q (w 0x1d7c024824b131a 0x28c42f4836b03ee 0x9820aac3290342 0x564677415999e2) (w 0x25f408f8cdd176e 0x28cc61c83eb057a 0x5520acc00d19e6 0x33e467b8cf502b2)))))))) (q (q (q (q (q (q (w 0x107c0068345092e 0x9340aa814c82ab 0x3394421841f024a 0xdfc62382650346) (w 0x5560098cfa829b 0xb1a0a6c1550299 0x33fc2d4895d19fa 0xb720acc5df0462)) (q (w 0x33c43185e11a02 0x33c0ac40cf8006 0x2b5c63440cf886e 0x564067415991a6) (w 0x20443c88345093a 0x16a41258248819f 0x22e40e382ff003e 0x3b40068c0705f6))) (q (q (w 0x33a0acc66d0432 0x19b40fc821102b2 0x33e0aa8013001a 0x8cc10380cf0299) (w 0x94424280ed03f2 0x4c00680bd0432 0x5540a6813c829b 0x46a09ec013019e)) (q (w 0x33e02780cf027a 0x302208dc0cf19a9 0x33c33b801302b2 0x3b409e811a827b) (w 0x33c33b801a8237 0x86400d811a8037 0x7d40d180130cda 0x3ea00dc04f019e)))) (q (q (q (w 0x6c68140cf8036 0x2f410c80ed0346 0x33a07dc013001a 0x121407681f901f6) (w 0x4c00680bd0432 0x33c04e40cf8346 0x274660409d8036 0x33c5f08cc3080e)) (q (w 0x13a04ec01b0026 0x33e0fa809d813a 0x341207dc0130341 0x6c68440fb81f6) (w 0x46c683411b813a 0x6c3c38013001a 0x3408d80fa8237 0x27400d87870026))) (q (q (w 0x33a006c04f0346 0x3404c400d801a 0x2639380088037 0x13c00680090035) (w 0x122c006803a801b 0x6e33b849d0bf6 0x342a01dc1810471 0xea04ccc47083a)) (q (w 0x1ca04ccc570132 0x18da039cd0d001a 0x344a04ecd111a1e 0x33c04e40cf9a2a) (q (w 0x15cc5158d191a2e 0x34744d78d1b0b02 0x321468f8ba3012e 0x2762c58d210b96) (w 0x272067c04314a9 0x2762f88c89019e 0x3bc5aa80a705cd 0x6844cc804301b6)))))) (q (q (q (q (w 0x2d344d2819707f2 0x92c57a84dd131a 0x1e42f48cf50092 0x4c006817f0176) (w 0x8640fc825101da 0x4c69140798472 0x1e60538078814f 0x1e201dc1550075)) (q (w 0x34c00640798076 0x3ec03c40fb8076 0x46e1a280798346 0x276462811b0139) (w 0x15cc4d78c85019d 0x1b1c2c58b0103a6 0xd142f8848b1912 0x311c40585a300f2))) (q (q (w 0x8e410c80ed04ca 0x1e601d80fb014e 0x3405380790139 0x4c11c821901da) (w 0x1ca01dc0fb0076 0x1cc04c40738076 0x343424e84070b96 0x13c01d87870026)) (q (w 0x5fc01d801a8077 0x3401d86771972 0x6c5ff401b809e 0xec5fe403b801a) (w 0x1e446928b23093a 0xee00d8811001a 0x3400d803b17f5 0x3400d8bf88037)))) (q (q (q (w 0x34064400d8026 0x162c2f389ca8037 0xec00d403b8e9e 0x61c13c81a48037) (w 0x1edc1258175032e 0x17c02480f90276 0xaba039c037064a 0x1e64c681410426)) (q (w 0xaba039c07900e5 0x1ca04ccd271466 0x1342039c1a10132 0x34a404ec5fb0112) (w 0xf640bf8091014f 0x341b487e68193 0x32606780c8819f 0x33e04483bf087d))) (q (q (w 0x1f40bf80cf0121 0x46e09a821881f7 0x3ee021811b01f5 0x3ea08dc2131a55) (w 0x14c406e40fb8236 0x3ea06ec125105e 0x68402f81b501ba 0x34bc69683d881f7)) (q (w 0x46c07d411b801e 0x340078d2f006e 0x1ac4d740fb8026 0x34ac4218043190a) (q (w 0x13c0d1800f1872 0x3484698858b101e 0x34cc2f885cb101a 0x2314468841d15ca) (w 0x21f2035c26511ba 0x46c035411b8026 0x1ae00681930026 0x3b4603800d017d))))))) (q (q (q (q (q (w 0x4c00780bd0432 0x340c98ab90346 0xa6c002820a817f 0xc0f382991a6e) (w 0x46e08d8d348237 0x46a09ac00303cd 0xc2ed411b826a 0x46e09a811a826b)) (q (w 0x46a09ac0030bad 0x46c05f411b826a 0x340c981a31572 0x1ae05f806a817f) (w 0x2ae205fc06b01f5 0x46e00680fb8326 0x1ae03580131a71 0x1f9a09ac00d1a5e))) (q (q (w 0x340078d2d026a 0x46a09ac04f0026 0x2fa08dc1a3026a 0x68c027806b0236) (w 0xda403580c880d7 0x34ea05fc21901da 0x83a064c40d1a7a 0x9f413a411b82ea)) (q (w 0x4d61e98141049e 0x26644d181350235 0x32208dc24b131a 0x3ec01a824b0236) (w 0xc3c024824b134a 0x7e4119832d00d6 0x1e4192813904a2 0x2f410c80ed0132)))) (q (q (q (w 0xdc0068013001e 0x64c1324079801a 0x4c04c8d3e8133 0x1e2064c00d00d6) (w 0x13c03581f50192 0x1e405f40798346 0x4c006800f017a 0x94405f8072817f)) (q (w 0x2f40fc821901da 0x3c03c806b061e 0x1ac0fa8013001a 0x6a035c1a3009e) (w 0x2e2c12f401b80d6 0x16941df80cf0752 0x1cca039c17f002a 0x1e743c987771a82))) (q (q (w 0x8e46a1816480f3 0x1e605f8078817f 0x1e2064c01d183d 0xf3416981b90192) (w 0x84401a8b87078a 0x2f410c848503f2 0x1e403940798b52 0xac01b805b0066)) (q (w 0x86424281a1000e 0x4c006800f017a 0x3263bf800a80e7 0x9aa039c0c900e5) (q (w 0x8fc0a140c99a8a 0x2246a38bf108ca 0x1dfc2be8a6f1dbe 0x3ec06440fb800e) (w 0x7e4119830f016e 0x1ea41ce824b049e 0x1c05e821904a2 0x2745448a868193)))))) (q (q (q (q (w 0x2760bf8ec70b4a 0x28e051809d0191 0x1ec40878d490459 0xa72064c1c3079a) (w 0x3ec06440fb85ba 0x864128824f053a 0x27405e81f9016e 0x1c157824b061e)) (q (w 0x27604e80a2813b 0x29bc033807d07e5 0xe7403b877f01a6 0x4245f983b9016e) (w 0xdc1b4824b0f52 0x68400380490056 0x86412881f90422 0x1ac05e821703aa))) (q (q (w 0x1de009800d001e 0x27203bc077009d 0xda203bc1a100ee 0x27403b409d801a) (w 0x34009800f00d6 0x1ca03bc04f0092 0x1dc0fa806b00ee 0x1cc00d4073809e)) (q (w 0x352c0b3401b8026 0x1e40d38d4d0066 0xf1402d82dd0f3a 0x2fa45f38037006a) (q (w 0x93400786b904d6 0x18e03181a1000e 0xd203bc01f076d 0x1c125805f00ee) (w 0x864039806b0342 0x4c006800f017a 0x1dc03140778092 0x4c006807300d6))))) (q (q (q (w 0x6e031801a80c7 0x1c298801b01e9 0x1c84006800f0342 0x1ac01d86b90176) (w 0x6e031801300e6 0x1c01d801b0171 0x3400780730342 0x6e03580630026)) (q (w 0x684003801b0071 0x4c006800f00e6 0x13c0358063002a 0x1c00687be801b) (w 0xad47648d4e8027 0x8401a83cd06de 0x174409880871aa2 0x114c10c82110412))) (q (q (w 0x1840e5823903f2 0x17c6a98043000e 0x10d4092800d1aaa 0x1e64264401b997e) (w 0x35646ab83608073 0x61c06881fd1ab6 0x2f40fc820907a2 0xe601d80388077)) (q (w 0xe201dc78107b9 0x6440cb40398076 0x62c3568211040e 0x1e7403180b680c7) (q (w 0xdb4031803880c7 0x81c6ae80dd01f2 0x8e410c80ed03f2 0x39c01cc1a100c2) (w 0x1ae11c821901da 0x1aa039cab900bd 0x6b2035c45f00e6 0x3bc21901da))))))))))
private def deltaC3 : List (Nat × Nat) := [(1,0xf9),(2,0x1fe0db),(3,0x1fe05a),(4,0x7f83f41d60e1),(5,0x7f835c16e0b2),(6,0x1fa0d5),(7,0x7002d00f2039),(8,0xb804d80fc06c035013007003701900b005001c),(9,0x7f83f41c005d),(11,0x34217c07f83540fa07902d8150070035),(12,0x3fc1c00d405b82d00f2055),(13,0x1fe0fd075038416a079),(17,0x1fe0ea05a01e40aa03b),(18,0x3ac18605a),(19,0x2d00f2039),(23,0xb501fc0d605a),(28,0x35c1a80b705a01fc0f206102700ec07002e),(29,0x6b82dc152099),(32,0xc905c02dc152088),(34,0xc905c02dc152099),(35,0x6b032c1900c7),(38,0x75831814c09e),(39,0x78),(40,0xce81880a4032),(41,0x7f03ac1ac0c805f82e816e09e),(49,0x1a102a80e006a023),(53,0x8003f41d60d706a02dc16807f03c81840be038),(54,0x7f033c17e0ba),(55,0xff07583801a80ba05b01e40b805b),(56,0x16a0a3),(57,0x8003f41d603a),(58,0x35c192099),(59,0x17907003580fe06e),(64,0x3a01c40bf05c02dc1640a6),(65,0xeb071030816a0a2),(67,0xce8148076023),(74,0x34207d03581800a8035),(75,0x5d02b01560a7),(76,0x7f03f41c00bc),(77,0xd6067032018e0c5),(80,0x3ac16e0b5),(82,0x189031815c06e017),(83,0xeb06a832418605a),(87,0x3841ae0c9),(88,0x16402a812405a029),(89,0x1d00e206b032c1900c7),(90,0x63025812008e012),(91,0xd0814806a023),(95,0x3c81b00a0030),(96,0x79036018806a029),(99,0x164036018809a049),(102,0x308164026011006a01c),(103,0x77035c1860a6),(107,0x6240c6012),(119,0x7901a80c8052014),(120,0x7f83b01d60ca),(126,0x11a02d0070036017),(128,0x790360188070024),(132,0x15602f015c092043),(134,0x3b81d60ca05d02cc15c0a2),(147,0x5f826c07f01c00dc06402f),(148,0x70835c1aa0cf),(155,0x6840fa03c),(164,0xb201880ba04d),(167,0xd281880a4032),(169,0xbe03801a807d),(176,0x31a127),(183,0x77038818c027),(185,0x312145),(191,0x1d60b2),(194,0x5f02dc16a0a9),(201,0x4041fc0e0),(203,0xd081880a4032),(210,0x1460318138090047),(212,0x3a814a079),(213,0x17e03f815c06e01f),(215,0x3c8188088024),(217,0x3a41900a8),(221,0x1c00d605d02d80fe079),(222,0x2d8130039),(223,0x1aa0bc05a82c8152099),(224,0x17c03e816c06a01d),(228,0x59026c06c01f00e006e023),(230,0x35c186096),(232,0xee074038816e0a9),(235,0x5c82d8150098),(241,0x6140c6012),(250,0x35c1aa0c9),(283,0x7d03c816c09a038),(287,0x4b024011c044012),(290,0xfe07783a819c0bf),(292,0x790310148070032),(300,0x6b831c15c09e),(315,0x1dc0d706302fc16e097),(346,0x5900d6044),(355,0xb201b00d6044),(360,0xb201b00d6024),(364,0x2c80ea05a02a00d8044),(366,0x3c81ac088038),(395,0xfe07501f80fa06d),(405,0x4001fe0bb),(428,0x5901d40c803e81b00aa024),(434,0xb201f40d6024),(436,0x3801ac05f),(440,0x15402b815407a01d),(442,0x6b8324132096),(448,0x6401e40d6055),(449,0xd083a80dc04a),(451,0x6482dc1660a9),(456,0x7703ac18c0a6),(460,0x7703a01c4027),(466,0x3bc1d609e),(470,0xb201ac0aa04d),(473,0x5b82d4152096),(477,0x3c81b00c4024),(482,0x1e40d6024),(483,0x34207d02e01540a4032),(484,0x3c81880a4032),(486,0x3c81ac0a4032),(495,0xb805b82c8152096),(499,0x1c60b805a82c8150099),(512,0x6a82d4164095),(516,0x71835416a095),(524,0xe306a82e016a0a8),(530,0x16403601880aa049),(532,0xb202940fa06b),(537,0xb501b80d602a),(546,0xb501fc0d604a),(549,0x7e03500ba05b),(551,0xe8071032c18609e),(554,0x5a02a00fe03b),(560,0xea06a01fc0de054),(577,0xfe07d03701b00bc05c),(595,0x3881840b5),(614,0x1d4063),(615,0x1fc0fc06a01f80c205d),(623,0x1c00d606a01f40ba056),(1903,0x5f02dc146096),(1906,0xbe05c02dc1640a9),(1913,0x1640a3)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem readyC3 : fits4 (runProg 6 (evenMask 217) (bankC2,get4 bankC2 0) progC3).1 deltaC3 = true := by rfl
private def bankC3 : Store4 := carry4 6 sCollective deltaC3
set_option maxRecDepth 65536 in
private def progC4 : Prog := (q (q (q (q (q (q (q (q (w 0x1aa03bc23900ed 0x64c475800f00ee 0x1de5dd807280d7 0xef4237803f1abd) (w 0x6ca03cc3750006 0x36c6b0409d8a66 0x276051809c8147 0xffa05cc3fb0731)) (q (w 0x27205cc1970172 0x2761ff81970172 0x358c1ce809d00f1 0x33340318cef1aca) (w 0x10c1f4813919ba 0x3c2d48397027e 0x2761ed807280f3 0x1e60d0809d00f1))) (q (q (w 0x12f204ec19311d5 0x68205cc221073a 0x2e66b3826d0172 0x32603e838700cd) (w 0x2e60c280c90171 0x2e2064c7810089 0x115418785330192 0x85c28380a1004e)) (q (w 0x35a400680610472 0x39c4d1832907a2 0x269205cc3eb12d6 0x34c05c40d380aa) (w 0x8e410c80ed04a2 0x184024805f00aa 0x3762bb88da8173 0x10744d98d6b0d1d)))) (q (q (q (w 0x107407a80dc81eb 0x9c3ad81bd1ada 0x18402a83c881bb 0x206c05280f58092) (w 0x864242804900b2 0x29406e40a58472 0x28422a40a580b6 0x3e604781d081bb)) (q (w 0x37605d80f901b9 0x3142052c0dd0149 0x69413a80f5123e 0x15426e8a3315ea) (w 0x7e4119804900c2 0x8e410c825101da 0xc8406e80a481bb 0x9444d18cdd0646))) (q (q (w 0x8e405d821901da 0x17c02a813f072e 0xc3c00680610092 0x34a42de8064814b) (w 0x315c6578c7902fe 0x50406e8d6e81bb 0x6840c2821a81f3 0x3ee29680cd0162)) (q (w 0xaa2087c15b16d9 0x43c0db410f821e 0x3ea087cd710296 0x3746a881cb021e) (q (w 0x84409f813907a2 0xca401881f90412 0x8e410c80ed01ce 0x3ee09d800d00c2) (w 0x39c09d80fb01f1 0x96207cc84300be 0x43e6b980fb93fa 0x246048891d0fad)))))) (q (q (q (q (w 0x3b7c31f8091021d 0x35da048cd7500ce 0x43c048410f8c16 0x1dfc6bc83bd077e) (w 0x24413640918716 0x46e1108d7a821f 0x72c087c11b021d 0x35fa08dc0491afa)) (q (w 0x209acd6b15d6 0x409a40018c96 0x15b43e1809f1b02 0x168c55e8be4826b) (w 0x52e09e8d82827b 0x4d605d814b0269 0x53408d414d931a 0x72c024810e8237))) (q (q (w 0xa2c6c2838c821f 0x52c0aa810e82ab 0x4fc1cb80bb1b0e 0xcb400680610086) (w 0x43c08d410f9352 0x1dfc6c58d890342 0x50409a8d8c821f 0x6846c780cc8237)) (q (w 0x35f42b08d510396 0x4fc05d83d1027a 0x20dc00680610086 0x46a0a5c05b1472) (w 0x16c41b8a390296 0x4c40fc82090422 0x8e410c80ed08a6 0x46e00680610062)))) (q (q (q (w 0x52e3548d931b21 0x30c06d875f18f9 0x5540a54155805a 0x33405884250d8a) (w 0xf4408b81fd1706 0x72c08f8bdd1b1e 0x3a2066c0dd1aa2 0x7f206ec463198e)) (q (w 0x363c1e8811701ba 0x35440e5811f17ba 0x31cc6ca841c81bb 0x6f411886030bbe) (w 0x34a407481a11b2e 0x16a466740e9999e 0x45c07441179b32 0x366a071cc5701c6))) (q (q (w 0x38a074c19901ca 0x1640cc812501d2 0x38c06e40e380b6 0x184018805b00b2) (w 0x3760cc80e5001a 0x33602f80dd0199 0x1ffc5c180d70849 0x3766c780d107a2)) (q (w 0x372071c0311af5 0x72c08f826d01c6 0x35a048c1350122 0x33bc07180d104c6) (q (w 0x16a40e5824881bb 0x52c06e414b9b32 0x35f40d081cb022e 0xe5c05d813d0ac2) (w 0x12140768043027e 0x3403082390432 0x37404840dd80b6 0x12401881f90422))))))) (q (q (q (q (q (w 0x37607f84628123 0x1c7c35480dd01ad 0x17a06ec6c5084a 0x5e409a8b8301ba) (w 0x268c1cb8cdd07a2 0x28cc0718d8f07d6 0x844390805518ba 0x94407681f90242)) (q (w 0x18401882390432 0x37404840dd801a 0x6641f5839701ca 0x18411c821901da) (w 0x2440664091801a 0xfac0728199072e 0x484104821101ba 0x86424280ed03f2))) (q (q (w 0x3403080310472 0x336048811a8123 0x94407680cd021d 0x18401882390432) (w 0x3360488329001a 0xc404880cd01f1 0x4c40fc82090422 0x8e410c80ed08a6)) (q (w 0x246015800d00c2 0xe04066c00d00c1 0x13c06e803481bb 0x68c06e809081bb) (w 0x2440524091809e 0x37638a8050814b 0x3765d980dd034d 0x367206ec0dd1b3d)))) (q (q (q (w 0x86409582c501ba 0x34ac16e879d106a 0x7c0808c1f017a 0x2e1c01381a100be) (w 0x4940308825006a 0x10cc6d040dd861e 0xeb416880bd088a 0x3cc17a85d10262)) (q (w 0x38e11781050762 0x3e660f82dd1b49 0x4ec6d380f91b45 0x238c07386290652) (w 0x3e6187812512d6 0x2e1c02f80f901c5 0x4940308825006a 0x38c06e40e3861e))) (q (q (w 0x10ca06ec04f0346 0x38c0fc40e38ba2 0x3d402f82391b52 0xd41d5801f1b56) (w 0x36b421940e3801a 0x238c1d58c211b0a 0x4c407680f5832a 0x8643cc879d0ba2)) (q (w 0x2f408081f908a6 0x3e415e40f9804e 0x46e00f82aa821f 0x43e155811b021d) (q (w 0x36bc59c822f01e9 0x53c6d880ea8237 0x46a079c0f305ea 0x7c4e0879901e6) (w 0x68402a83cd078a 0x43a079c061006a 0xcb402781a301e6 0x10ca079c00d170e)))))) (q (q (q (q (w 0x43c6d9410f882e 0x43c0fc410f8ba2 0xd46d582390652 0x43e02781a3104a) (w 0x244057810f01e5 0x13c07980e281e7 0x38c06e40e38346 0x376048800d01e6)) (q (w 0x142052c0dd0149 0x38c06840e381ae 0x34c0cc89991b6a 0x9441c686cb01da) (w 0x361a079c05501c7 0x137451989a301e6 0xcb409f8397026a 0x86412880ed00aa))) (q (q (w 0x53400680610472 0x12411c821901da 0x292087c04f01ba 0x2e2052c043021e) (w 0x374048800d014a 0x29402740a5821e 0x24604880af0346 0xf3204ec0910139)) (q (w 0x36a46db80d11ac6 0x10cc6ae80e707d6 0x7e410c85d101da 0xd402f8db90472) (w 0x68c0308037104a 0x174403180f4814b 0x3b4229813103f2 0xd41e287990432)))) (q (q (q (w 0x2f400781a30342 0x3e205cc00f065a 0x37647082b7003e 0x2e206ec0dd0051) (w 0x2e619681a301ba 0x26206ecdbb170e 0x2e204cc0910ff2 0x24400684350132)) (q (w 0x64c04c80dc8133 0x29204cc00d0122 0x26600680910132 0x27204cc099009d) (w 0x27403c409d8132 0x29607681aa80f3 0x12402a80a501c5 0x18411c821906d2))) (q (q (w 0x29604881a3001a 0x64c0d180a500f1 0x121407681f90132 0x3403082390432) (w 0x24401b40798122 0x16c0528078814b 0x68c03c807680f3 0x86407680990326)) (q (w 0x1aa03bc0910472 0xe2035c09900ee 0xe604e800f00e6 0x2f5c4d181331479) (q (w 0x3c0d08dbd01c2 0xea403e821b11d6 0x1bc46df83f90722 0x64c1b4804900aa) (w 0x11040fc82090132 0x86412880ed08a6 0x18411c821703aa 0x10c03b80a5001a)))))))) (q (q (q (q (q (q (w 0x2440d18397027e 0xe5c039803880e7 0x2640c981a3027e 0x1dc0528091001a) (w 0x29401c806a8073 0x50404881a3001a 0x8e410c80ed0072 0x6a01cc04f0346)) (q (w 0xe439388eb0072 0xe400d80128037 0x34009806e8027 0x1edc0244013800e) (w 0x21c38a823f0016 0x370c6e08bd48017 0x174411986ad0d52 0x17c035800a80d7))) (q (q (w 0x65c21280370f7e 0x8440e58b87003e 0x8e40fc821904a2 0xd4003862900c2) (w 0x371a005c00d0072 0x1ac6e2406b800a 0xe400687f914de 0x1ac005406b8c52)) (q (w 0x72c6e483cc8017 0x37340cb406b806a 0x1bc6e5406f9246 0x373c11281e91ae2) (w 0x1fe46e98dd1068a 0x1c5c00f82091aa2 0x84415a82c5078a 0xf342f4823903f2)))) (q (q (q (w 0xe400380cd0396 0xd402f801b001a 0x334037806a80df 0x2a035c039000e) (w 0x4a005c01b00d6 0x4e00d80390016 0x2a00dc0bb0ac1 0x1ac009406b8036)) (q (w 0x13a005c00b0142 0x2c011400b8016 0x1c9c195401380be 0x2401180128047) (w 0x260278039019a 0x4e00580090031 0x1eec3de80750055 0x2d200cc0370f7e))) (q (q (w 0x55a011c6f109d2 0xda402487bb0046 0x65a011c0370f7e 0x1ae05e81f91a8a) (w 0x8cc104806b0045 0x2f410c825103f2 0x82401180188047 0x18400780bd03f2)) (q (w 0x1c6ea81a1000e 0x2c0048039001a 0xe400480128013 0x2602780cd001a) (q (w 0x5a005c00900b9 0x2f40fc81230016 0x375c0d7400d849a 0x2ecc1e48d491bb2) (w 0x42c016400f83fa 0x4c007401385c6 0x48c3d182111bb6 0x7e4031823903f2)))))) (q (q (q (q (w 0x2f646bd400f817a 0x4c0fb40138316 0x6606f8ddc802f 0x377a00bc019002d) (w 0x6400b40198ec2 0x5e0c580db01aa 0xf2a007c017001d 0x5c0f940179bc2)) (q (w 0x1e8c6f18d491bb2 0x8240918063032e 0x7e435486ad0422 0x5c0074017817a) (w 0x82410381230f46 0x2c01380bd03f2 0x3c030400f8342 0x3e007804e801f))) (q (q (w 0x684003800f0019 0x1dd46f280f6801b 0x7e46f48de70246 0x666f58238802f) (w 0x2fc1cb8019002d 0x5e0198bed0472 0x6601b80170055 0x8e20584f7034d)) (q (w 0xa2c4be80230479 0x37b40a0402383a2 0xe651c8dee8067 0xfaa019c0390065) (w 0xca02ec397106e 0xcc011403380ba 0x37c40218cdd0332 0x8e0b287350f3a)))) (q (q (q (w 0x3ac06180d502cd 0x8e01980228067 0x8a031cdf30e65 0x60c6fa402380c6) (w 0x37dc035802280d7 0x1dec1b1811103fa 0x33346fb40239bf2 0xe5c037806280df)) (q (w 0x13b46fd406f9346 0x594039806e80e7 0x1ce062802080df 0xabc0c5807300dd) (w 0x1de63d810680df 0x41a037c07700dd 0x1d9407581490ebe 0x31403c806e80f3))) (q (q (w 0x7d4037802280df 0x14cc126830f011e 0x3dc3ca87a30176 0x8c00c4023818a) (w 0x48c09880ed04a2 0x7e422982190422 0x14cc0628dfd017a 0x8e6ff84448033)) (q (w 0x174410880230569 0x380401180348047 0x3b43d18e051c06 0x7e410c8de90246) (q (w 0x25401a40239bce 0x2f403781f880df 0x2f4037802280df 0x62011c24d1bfa) (w 0x19e404f40198046 0x24670387548047 0x8a048c091013d 0x8e05680ab0122))))))) (q (q (q (q (q (w 0x1bdc5f880231325 0x34a470483d103c6 0x18c38b856b1c16 0x30c0218397027e) (w 0x303c0a3807302ca 0x1e43ca8e0d00ee 0x4c407687a301ee 0x114c10c82110246)) (q (w 0x3146fe80bd03f2 0x2c0d0800f049a 0x383c14440238a66 0x117c1ab812d1bce) (w 0x44404880d08123 0x384c70881988123 0x266404c80908133 0x48c07681d50f46))) (q (q (w 0x86410b8de91bce 0x5441e7409183f2 0x26604c8e148133 0x27611c809917e5) (w 0x8e2048c09d0121 0x24204cc27f0132 0x33741f482390132 0x78c06283ba8123)) (q (w 0x1e8c07081fd0f12 0x2f40fc82070246 0x2fb404c80908133 0x3841724091802e) (w 0x26604c80328133 0xca048c0990121 0x3c126830f1c2e 0x4bc0a3804a8133)))) (q (q (q (w 0x274150409d8216 0x29404c40a59bf2 0x2f40fc82110246 0x1ac04c80908133) (w 0x38343ca83630222 0x3146fe80a501ee 0x3862048c00f049a 0x386c03240998016)) (q (w 0x11bc01e809f0dca 0x4a470e8aa10f22 0xd4024805b0b66 0x47c0cc832900be) (w 0x10c66e86f7022e 0x8c439d80630e6a 0x1b2c13040658222 0x33740528d86814b))) (q (q (w 0x387a052c999169a 0x2b405240ad9b0a 0x13744c68a33016e 0x29626e81090496) (w 0x3dc04a80a500c9 0x3841cb873280cb 0x3674019807302ca 0xd8c6fb8e2100d6)) (q (w 0x37f408a877b0222 0x4c41088ce3018a 0x48c3d181c108a6 0x192035c0bd03f2) (q (w 0x3c12680c500d6 0x114c0988ce3024a 0x864128848501da 0x48c3d181c10f4a) (w 0x8dc0d080bd03f2 0x2182032c5330016 0x3ec03f40ad822e 0x2d605d8d25074a)))))) (q (q (q (q (w 0xf466e80b50159 0x18c14b87350f22 0x3fc08f814280c7 0x2d60778145015b) (w 0x1aa40f180b507a1 0x3540f940b58316 0x2dc05a40b79c46 0x1db47128bd6816b)) (q (w 0x2d205bce2707d6 0x8cc07080c1016e 0x86407684530882 0x38a405e81f90422) (w 0x29405a8062816b 0x28f405680ee80c7 0x62c35481e3028a 0x3840608e23016e))) (q (q (w 0x110411982cb05b2 0x38a410c80ed08a6 0x48c0e0821103fa 0x18a052c0bd03f2) (w 0x4440fe873b014a 0x37f40358115012a 0x338c092824d018a 0x121407684530262)) (q (w 0x7043d2821904a2 0x2f40fc81230f46 0x18e0d0800f0366 0x934187800b00d5) (w 0x1ae09281a1001e 0x18e005806b00c5 0x262031c06300c9 0x18c048406380c6)))) (q (q (q (w 0x7e409187a30422 0x1960d0800b017a 0x3dc10d809d1c19 0x7e410881230f46) (w 0x49406280bd0f4e 0x3c03181a1049a 0x1ac032406b8016 0x494032802280cb)) (q (w 0x93403740238176 0x1ac0d0406b801e 0x8a035c1250016 0x8e004806300d6) (w 0x2c03280230031 0x3e00781a100c6 0x32007c00f0345 0x360278027001e))) (q (q (w 0x3c3b5400f905e 0x38b471582090246 0x8e471782f903f2 0x247184019865a) (w 0x38cc0118c888047 0x32013c9cb1c6a 0x18c0134063946e 0x38e2013ce37006a)) (q (w 0x173c00f876701d6 0x9a032c2110246 0x8e40fc812300ca 0x6f4314800704e6) (q (w 0x39c1e88722804f 0x268c035805e80d7 0x269409180ed04a2 0x8e402a81f90432) (w 0x1be030800b0092 0x1a403dc08100f5 0x2560d980918156 0x2463c288a10121))))))))) (q (q (q (q (q (q (q (w 0x24204cc631110d 0x18a41398c950132 0x38ea048cd150c62 0x26404840998012) (w 0x30d46268c0b1c7a 0xc24340918eb6 0x2761e2847a8133 0x134004809d0131)) (q (w 0x161c71f40998e2e 0x26204ec5730b02 0xc41634099813a 0x27604e8060813b) (w 0x1f9410880350056 0xecc3718052814b 0x14c0064053830a 0x7e402980a480a7))) (q (q (w 0x2b404c40ad8472 0x2dc443f40998e0a 0x390404287050dc6 0x21631487571c86) (w 0x33c30f80851459 0x1c3403e83b30076 0x21404c4085801a 0x23c72240998c3e)) (q (w 0xe1c03d40b58352 0x1ee05d808f00fa 0x1f4139807b0169 0xecc371887f16e2) (w 0x66205ac1bd030a 0x1aa05bc4d70276 0x1ac030406b816e 0x3b4610805f0092)))) (q (q (q (w 0x114c10c81230262 0x8e461c80c503f2 0x1ae00581a31086 0x2ec03880250105) (w 0x242254025801a 0x30605c804a8173 0x48c05280c10049 0x30440dd40c183f2)) (q (w 0x391c00580ac819b 0x27a04dc43f0136 0x26a056c9870dc6 0x6141d9806d015a) (w 0xee01d80c900fa 0x2f1c1ef808d07cd 0x2ac0448629182e 0x34046803a811b))) (q (q (w 0x26e609800c8077 0x370a04dc09b0379 0x21a064ce491b6e 0xf1400f8c7d0192) (w 0x1744299805f1476 0x1c5400f8248810f 0x1e4c06483608193 0xd941638e4b1c46)) (q (w 0x28ec015821b06c6 0x48c07b803500be 0x7e408981150422 0x3263f280bd0f4e) (q (w 0x1684086869b0d31 0x5fa067c0090b86 0x161434e40cf819e 0x25c0674097812e) (w 0x2cc1eb40979746 0x33e07880150167 0x1fc05980cf012d 0x16400840978366)))))) (q (q (q (q (w 0x17c062811900b6 0x2ec390853300c6 0x86424284530262 0x944d381150226) (w 0x287c01940118a62 0x3882059c1730222 0x39340b18d9d0166 0x1d7c09980c302ca)) (q (w 0x110409881f90422 0x4543ae80bd08a6 0x4740a040b38f42 0xf4472740c3827e) (w 0x454089852c819f 0x46406e80ce81bb 0x33c06140cf8276 0x44c08a81108187))) (q (q (w 0x3440678e4e819f 0x664072811f07a2 0x39c0fc81230232 0x30a067c21901da) (w 0x48c07680e7019e 0x2ca061c1f90432 0x3dc3b28ce30186 0x31405e81f90246)) (q (w 0x32a059c00f1bfa 0x1cb40a140cb8166 0x28c1ff8b270272 0x57406b8161028a) (w 0x4b403940a3830e 0x28a039c0d119ba 0x1aa406a8ccf00e6 0xd9408087350316)))) (q (q (q (w 0x844062875f1bca 0x114c09881f90466 0x864076805d090a 0x28e6fe8115017a) (w 0x33e09381c91ac1 0x33a068c18d074d 0x394402c818d01a2 0x7e410881110eba)) (q (w 0x2f410c848501da 0x45406780a2819f 0x48c07b876519c6 0x37f406280bd03f2) (w 0x3c05186ba8147 0x14cc02980bd0186 0x24c591887880a7 0x142468b88b11456))) (q (q (w 0x1272049c0090006 0x1e4460988110126 0x24c0294093801a 0xbf4061831880a7) (w 0x77c04980528127 0x48c0128e37134e 0x394a029c0bd03f2 0x395c3b88e551c52)) (q (w 0x1ff472c835b19da 0x24e4cc847f183a 0x2f2068ce2b0095 0x35672d819f03f2) (q (w 0x34206ac0d50621 0x7e4091876101aa 0x34451e40d1817a 0x35605e8219134a) (w 0x2dc02a80d50125 0x17c51d804900c2 0x7e410c80ed0ba2 0x3da049c765017a))))))) (q (q (q (q (q (w 0x7e205bc19f033a 0x2dc05e40b7816e 0x68c05b8092816f 0x2de05c80350127) (w 0x7e409180b7134d 0x10a463a40b7817a 0x7e411880350422 0x2f409b81f881bb)) (q (w 0x2f406f80dc81bf 0x210c72e40dd9926 0x386336821901da 0xf2206ec0e101b9) (w 0x33743658e5f01ae 0x35e413881b01d2 0x38605e8e6107b5 0x333c0c680e101ad))) (q (q (w 0x86407680e7090a 0x35c0d140d7817a 0x36740b240d780b2 0x3861e88de51b3e) (w 0x94407689a301a9 0x38206ac0bd0432 0x2f2070c0d301aa 0x2d8a071cb61042e)) (q (w 0x21d402a823d01c6 0x38c07040e389ae 0x48c07b84530262 0x864076805d03f2) (w 0xdc44bd40e1817a 0x38c07040e39446 0x1aec19386bf01a2 0xc3c1808319018a)))) (q (q (q (w 0x2f40fc81230412 0x16c06880d681a3 0x352a068cb7f024a 0x30847338e6507a2) (w 0x7401684450866 0xfac0ca8d85003e 0x844126830f0756 0x114c09881f90ba2)) (q (w 0xd200ec21901da 0x3200ec1a3003a 0x28400e40a18142 0x74731401d817a) (w 0x48c049804a81af 0x1f9405e81f9006a 0x7e409181528127 0x38600e80af017a))) (q (q (w 0xed2049c0e10125 0x352071c397148a 0x31ec18840d581c6 0x38c73440e38256) (w 0x34c07180d481c7 0x7e4104821900aa 0x35605e84530262 0x86c02480d500c1)) (q (w 0x494187805f1476 0x1e9c07b876516fe 0x68c05e81f90246 0x1c3403d40d5818a) (q (w 0x38c06a40e3801a 0x24a06ac01d01c2 0x35a00ec01d01aa 0x74068401d803a) (w 0x24e05e81f90246 0x3460f4805710bd 0x35600480d108e9 0x209c1ff804302dd)))))) (q (q (q (q (w 0x35202cc059031a 0x3b424289a700b2 0x2f40fc82190246 0x7405781a300be) (w 0x273c5a640598176 0x35602f832680bf 0x30c35980d50d75 0x68a06ac21904a2)) (q (w 0x30fc00e866d01aa 0x35e1fe8e6a81ab 0x3405d80d70151 0x35606b80d481af) (w 0x3405d80a7094d 0x3405380d4814f 0xfc0538058814f 0x29c01f8092807f))) (q (q (w 0x48c4d380b9018a 0xfe05380bd03f2 0x3400e803f01b9 0x7600e80b6803b) (w 0xda02bc0570f4d 0x2bc0fa806100ae 0x7201bc03f0fca 0x7601f87e5006e)) (q (w 0x1c01bc0b90f4d 0x1f9401f801c807f 0x1a6c0048698807f 0x2d1464c841b0d3a) (w 0x1660018e6c80af 0x3dc118805900ad 0x15e2c58603018a 0x16600686771cdd)))) (q (q (q (w 0x48c71b805900ad 0x20a02bc0bd03f2 0x186c03f40598116 0x1fc02c407f8156) (w 0x1fe04783d680b3 0x2ec00a807f00b1 0x15a02cc00d011e 0x5405d800700b2)) (q (w 0x398c00680a1003a 0xfa02bc01d000e 0x29b4163403f80ae 0x7e401a86770422) (w 0x1f9473887a680b3 0x2f403f805880ff 0x15c3f2801d000e 0x7600e803e803b))) (q (q (w 0x32a01fc01d00a5 0x269c0ef80c3007e 0x9405e81f90246 0xfc008403f8346) (w 0x4605e81f90246 0x2ec00e8011012d 0x39d2008c03f002a 0x14c73940538012)) (q (w 0x38dc05d80c5006e 0x2f40fc8123004a 0x5601f8015003a 0x4600680150021) (q (w 0x5600380110191 0x2c240108e7700ed 0x3dc6f287348043 0x9401040259cf2) (w 0xeac0ca824d0706 0x68c01a80a50056 0x864091813101da 0x1e9c3b281f908a6)))))))) (q (q (q (q (q (q (w 0x1f9400e80df017a 0x8400a40218022 0x540434015803a 0xd40fc8219022a) (w 0x37c05e87a70eca 0x443f28021000e 0x26a008c00b001e 0x5401d40158022)) (q (w 0x68c00a80cc802b 0x30200ac00d0076 0x2c03a80c5002a 0x74035401d8472) (w 0x2d200ac0150076 0x760068011002a 0x21fc5b8801d0131 0xecc03680ad0dc6))) (q (q (w 0x6f4139807d030a 0x315a00ec011002a 0x3b401185eb180e 0x161c10c87f3009a) (w 0x39ec71f82390fba 0x1b405686e3010a 0x8e73e848a8043 0x8a012cb6f0cb9)) (q (w 0x1b41228041004a 0x224055891a8047 0x20401287f2804b 0x1f40c2870d0766) (w 0x9401140258c52 0x3b94388807d00f6 0x17fc36d80808047 0xf7c204808f1cfe)))) (q (q (q (w 0x8a012c6291dca 0x18a4386808f004a 0x8c0104023801a 0x68c03e81850766) (w 0x540de82730c52 0x7200ac00d0022 0x24200ac00d002a 0x760068011002a)) (q (w 0x9cc357801d0129 0x30d43ad86310c52 0x760068011002a 0x760d1801d00dd) (w 0x1a435781cd1299 0x18a460b8e810716 0x30d4010801c8043 0x3400880150eb6))) (q (q (w 0x7600a8026802b 0x2c00a80071d05 0x3400580c51822 0x5474280068043) (w 0x5611c81f90246 0x8600580150041 0x2c00880210039 0x460058015001a)) (q (w 0x72c0ef80110031 0x7e409181df0096 0x6603080158472 0xaea00cc019000d) (q (w 0x7417e401d8166 0xaec7438864803b 0x77c010801c8043 0x86044844e803b) (w 0x3a2c74480210bd5 0x3a3451540219d1a 0x8c01040239d16 0x1b24689402190f2)))))) (q (q (q (q (w 0x8c68c40238b3a 0x240018508804b 0x960138024804f 0x9c62b80250041) (w 0x32ba010ccaf0046 0x8c01040239b02 0x8e00489568043 0x82012c1a3005e)) (q (w 0x78c0cb4021804a 0xf1a012c2ed1d1e 0xac012402b9d22 0x38ac0fe83ef02da) (w 0x12c0db8e2d0ec6 0x48c10481cb13f2 0x82401289c2804b 0x940fc402583be))) (q (q (w 0x960128238804b 0x96221802500c1 0x3da015c75b1c31 0xee11880378ea2) (w 0x442d0803b037d 0xaa01fc0c5001a 0x234006402b807e 0x4401f857c807f)) (q (w 0xae01f802a807f 0x32020c5f11d25 0x14c02040538c62 0x14e61f800c8083) (w 0xaa020c0530081 0xac012402b8082 0x6ac07980608083 0x8e410c836901da)))) (q (q (q (w 0x6c006405389be 0xbc00d86a48037 0x1d6c05e81f90ba2 0x3a5c74a800c805f) (w 0x166694869c80af 0x3a6202bc05900ad 0x16400640598eae 0x8c402c805680b3)) (q (w 0x15e01b8aa10ada 0x3a6c6578d81013d 0x15e02c805680b3 0x27401140698176) (w 0x84409186a71d3a 0x1ae3f2823903f2 0x1a603a806b00d1 0x1a2035c5a10019))) (q (q (w 0x106a034c01100d6 0x1b605d856d1542 0x10d45c3806d00b1 0x1bc034406f8022) (w 0x1a401740698056 0x1c0d18011007e 0xbc029402f8056 0x68c015803f01a2)) (q (w 0x12c3a8402b800e 0x1bc017802a805f 0xae01580408057 0xaa017cc110019) (q (w 0xfc012403f805e 0x2fc1cb8e9e804b 0x4cc73c8734807f 0x4cc020803e8083) (w 0x3c3ae403f8162 0x86c020803e8083 0xac0928011065a 0x34c22981310422))))))) (q (q (q (q (q (w 0x1d0c01b820906e2 0x3b44d181f90246 0x8e410c825100aa 0x14e2d28ef2807f) (w 0x11bc1df80531d41 0xf4008403d807a 0x12201ec02b0e9a 0xf401f403d807a)) (q (w 0xc474f80be807f 0x552029c05d1bca 0x1a40294069801e 0x44196805b0082) (w 0x34c108802b024a 0x1d0c01b820906e2 0x3b44d181f90246 0x15411c821904a2))) (q (q (w 0x18201ec1a3007a 0xaa029c00d1822 0x14c01e405380a6 0xf62998007018a) (w 0x3a8a02ac03102a9 0x42c06340618316 0x18603a806080eb 0x1b0a02ac06100a9)) (q (w 0x18402a40618756 0x15600787e508c2 0xb1a02ac05507d5 0x18418b40619172) (w 0x18402a406192d2 0x3b4025876500b2 0xdc10882090246 0x27a02ac1f90432)))) (q (q (q (w 0x38244d9405980da 0x162030c0bb0f86 0x1645c3405980c2 0x16402a4059886a) (w 0xca45288bcb0472 0x1660c2800c80ab 0x1c022805900a9 0xae299802b005e)) (q (w 0xaa017cea50019 0xf2015c011005e 0xac01f402b8056 0x1c06281a300a6) (w 0x2c01580248057 0x440128020804b 0x42010c6a70ba2 0xac010402b8036))) (q (q (w 0x8611c81f90246 0x7c3cd8a1f01d5 0xbe0178040805f 0x84410d802f0069) (w 0x37c0fc8113022a 0xcb461a80bd0f4e 0xac3f280250022 0x3dc3af80ea805f)) (q (w 0xf43ae403d9cf2 0x1d94008832d0292 0xd4007801f0096 0x6f401a80de806b) (q (w 0x7e409182110fca 0x3a9a01fc0250cda 0x1c400640418112 0x18c0228040808b) (w 0x44020803e8083 0xfc017403f8056 0x39246e182aa805f 0x3aac75480510496)))))) (q (q (q (q (w 0x1160078c7c8083 0x3ac01e80450081 0x7c01ec113022a 0x17440768c071172) (w 0x7e410c82110246 0x1060de866d0f4e 0xee01d87f30019 0xea028c7dd0019)) (q (w 0xee5e58e3f00a2 0x146006870d1cf5 0xee02c80510075 0xea029c3b30019) (w 0x1c34006403b80a6 0x1ac02a803a80ab 0x10201dc0250022 0x1e440e7403b8076))) (q (q (w 0x1d7c0b980328083 0x379c01c80cf00e6 0x277407e4017802e 0x206a019c10308c6) (w 0x5dc756818d0066 0xce6758eaf02d2 0xca01cc0d91d61 0x1cc0bd81790072)) (q (w 0x1aa400f80db199e 0xce3b280c500f2 0x4841088033002d 0x17424284530262) (q (w 0x3dc3b2821901da 0x31405e81f90246 0x5e00780a31bfa 0x940de801700b5) (w 0x5c0204017849a 0x8440348437093a 0x7e40898927022a 0x6f433687a701be))))) (q (q (q (w 0xce032800c802f 0xfac14e80330209 0x249c10984828067 0x10c01c80328073) (w 0x182c09482770346 0xf0a019c329013e 0xca01ccbcb0dd2 0x14c02c8bcd0072)) (q (w 0x1f94008806b00aa 0x5a019c03f0056 0xac3f280250066 0xea00bc533007e) (w 0x1f940128533002e 0xba00bc03f0056 0x5c0104017802e 0x1a9c010801c8043))) (q (q (w 0xd40cd401d8056 0x7e409182110fca 0x1bc02b40218472 0xae05d801100d6) (w 0x9b402d805f0091 0xaa017c0250346 0xbe10c8251005e 0x293a019c8cd0019)) (q (w 0x3a547598c2d1372 0xd601a800c806b 0x66c11880350065 0x12c0ef81e08067) (q (w 0x3140008d171252 0x3ad2000c047167e 0xd400040358006 0x27c75b80e3009a) (w 0x14c02c8bcb179a 0xc02500aa 0x0 0x0))))))))))
private def deltaC4 : List (Nat × Nat) := [(0,0x5f02000eb06b03501760b705482980fa079),(1,0xf9),(2,0x1fe0db),(3,0x1fe05a),(4,0xfd),(5,0x7c),(6,0xb4),(7,0x35),(8,0x174079),(9,0x79031815404a014),(10,0x3e81e40b6055),(11,0x7f03540fa079),(12,0x7f83500fa079),(13,0x1d60bb),(14,0x5f01fc0d405402600fa079),(16,0x3a80fa079),(17,0xea07003500d405d),(18,0x132079),(19,0x2020fe),(21,0xeb05481f40f205a),(23,0xbc83f81d60d605b02a40fa079),(25,0xbe03a81760b8059026812807d),(27,0x3e81e40d803c),(28,0x1ae0bb05c02dc16409f),(30,0xce85f02d416407503580fa06c03101740b6028),(34,0x9802c014009404401c),(39,0x78),(40,0xd605b82a4146098),(41,0x2dc152096),(42,0x2e416e0a9),(44,0x2f816e0a9),(53,0x1760b3),(60,0xb201b00c406002e81680a803d),(81,0x3f81f40f205b01c00dc068028),(87,0x3841ae0c9),(92,0x3500ba05b),(164,0xb201880ba04d),(170,0xb201b009804401e80d005001c),(222,0x2d8130039),(235,0x5c82d8150098),(315,0x1dc0d706302fc16e097),(405,0x4001fe0bb),(428,0x5901d40c803e81b00aa024),(434,0xb201f40d6024),(484,0x3c81880a4032),(512,0x6a82d4164095),(524,0xe306a82e016a0a8),(614,0x1d4063),(615,0x1fc0fc06a01f80c205d)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem readyC4 : fits4 (runProg 6 (evenMask 217) (bankC3,get4 bankC3 0) progC4).1 deltaC4 = true := by rfl
private def bankC4 : Store4 := carry4 6 sCollective deltaC4
set_option maxRecDepth 65536 in
private def progC5 : Prog := (q (q (q (q (w 0x603e80110001 0x38fc48d80010065 0x1640288eb71796 0x44035805500a6) (w 0x40174001804a 0x248c1b04001804e 0x9c1b140279242 0x216c01383c8804f)) (q (w 0xb1475c80130ebe 0xb2009c3590062 0x9e0c5804b1d76 0x1d940aa80270025) (w 0x4e0078761006e 0x1e2013c01f0051 0x9c0094027804e 0x3952009c125015e))) (q (q (w 0x3aa46e187fd1d7a 0x7f40228e2908ba 0xd9400f875f0292 0x2426781ce803f) (w 0x8c013801e804f 0x4a00fc7650fca 0x1f9410885d1003e 0x7e409186a70336)) (q (w 0x1a9c05c80170472 0x3e00780a28027 0x5417e800f10bd 0x6f429980170056) (w 0xfac0d1400f804a 0x27c30582770086 0x1645e680390652 0x44035805500a6)))) (q (q (q (w 0x5611c821901da 0x4a007c015001d 0x7e40918015001e 0x3e29980170472) (w 0x7e4091800f0001 0x82000c0170472 0x400e40018002 0x5c11c81f90246)) (q (w 0x400c4001804a 0x4e20c800c801f 0x14cc0eb80130151 0x844266803c8027) (w 0x8640fc85d10246 0x32003c0070cda 0x34408400d8802 0x1e0068006801b))) (q (q (w 0xe00480030c69 0x400880030655 0x1e9c00180068007 0x19a001c025037a) (w 0x1475f400793fa 0x1da2004c58114de 0x29bc03380a90ca6 0x34760400d8efe)) (q (w 0x163bf800514de 0x1a004c0050011 0x29bc3bf80050012 0x1f940028002800b) (q (w 0x4403580010036 0x1ac00180128007 0x400d8005004a 0x400740018022) (w 0x4f0016 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem readyC5 : (runProg 6 (evenMask 217) (bankC4,get4 bankC4 0) progC5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
open OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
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
  have u51 := (R u115 Z2594 115)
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
  have u56 := (R (R (R Z4098 u32 32) u96 96) u120 120)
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
  have good : Claims4 f sCollective := ⟨⟨⟨⟨⟨⟨(R (R Z4093 u32 32) u96 96),(cIdx hBank ⟨546, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z440,(cIdx hBank ⟨774, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨100, by decide⟩),Z1828,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨993, by decide⟩),Z3670,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨954, by decide⟩),Z503,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R Z3099 u122 122) u123 123),(cIdx hBank ⟨630, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨118, by decide⟩),(R u6 Z1069 6),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨8, by decide⟩),(cIdx hBank ⟨765, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z811 1),(cIdx hBank ⟨634, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4089,(R Z682 u110 110),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u56 Z2023 56),(cIdx hBank ⟨743, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z434,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z3501,(cIdx hBank ⟨1020, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨73, by decide⟩),(cIdx hBank ⟨1048, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u71 Z313 71),(cIdx hBank ⟨900, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1409,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R (R u56 (R Z2880 u52 52) 56) u64 64),(R u65 Z408 65),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z437,(R u56 (R u50 Z2766 50) 56),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨474, by decide⟩),(cIdx hBank ⟨468, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨418, by decide⟩),Z3690,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u115 Z2850 115),Z1841,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4040,Z1045,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1895,Z1884,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨445, by decide⟩),(cIdx hBank ⟨680, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨85, by decide⟩),(R u57 Z1231 57),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3651,(cIdx hBank ⟨670, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u56 (R u50 Z2765 50) 56),(cIdx hBank ⟨587, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2700,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R (R Z4050 u32 32) u96 96),(cIdx hBank ⟨1023, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1411,(cIdx hBank ⟨351, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u121 Z1249 121),(cIdx hBank ⟨904, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨517, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨Z2257,(cIdx hBank ⟨398, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3758,(cIdx hBank ⟨623, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨978, by decide⟩),(cIdx hBank ⟨781, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨199, by decide⟩),(cIdx hBank ⟨331, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z1390,(cIdx hBank ⟨230, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u7 Z1971 7),Z1459,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2266,(cIdx hBank ⟨844, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4051,(cIdx hBank ⟨953, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R (R (R Z3232 u59 59) u61 61) u64 64),(cIdx hBank ⟨344, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3653,(cIdx hBank ⟨484, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨163, by decide⟩),Z3547,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3866,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨961, by decide⟩),(R u57 Z1225 57),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u121 Z1258 121),(cIdx hBank ⟨737, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨219, by decide⟩),Z1445,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z4091 u32 32) u96 96),Z4033,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨140, by decide⟩),Z1516,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u7 Z1126 7),(cIdx hBank ⟨17, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1839,(cIdx hBank ⟨794, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u50 Z860 50),(cIdx hBank ⟨910, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u7 Z691 7),(cIdx hBank ⟨669, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R Z2194 u44 44) u59 59),Z2393,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨370, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R Z974 u52 52),(cIdx hBank ⟨244, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨43, by decide⟩),Z3763,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨358, by decide⟩),(R (R Z921 u3 3) u51 51),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2346,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z4115,Z2693,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨972, by decide⟩),(cIdx hBank ⟨859, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4058,Z1277,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨575, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z3258 u111 111) u123 123) u125 125),(cIdx hBank ⟨1004, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨46, by decide⟩),Z4102,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨976, by decide⟩),(cIdx hBank ⟨857, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨4, by decide⟩),(cIdx hBank ⟨471, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u121 (R u115 Z2528 115) 121),(cIdx hBank ⟨1010, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R Z2460 u44 44) u64 64),Z1890,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨122, by decide⟩),(cIdx hBank ⟨372, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨397, by decide⟩),Z1842,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u6 Z642 6),(cIdx hBank ⟨701, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4145,(cIdx hBank ⟨1038, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R Z3312 u96 96) u120 120),(cIdx hBank ⟨862, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z555,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨81, by decide⟩),(cIdx hBank ⟨649, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2259,(cIdx hBank ⟨700, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z945 u67 67),(cIdx hBank ⟨917, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨888, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨Z4118,(cIdx hBank ⟨343, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4120,(R (R Z2483 u110 110) u111 111),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z480,(cIdx hBank ⟨777, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u121 Z1246 121),(cIdx hBank ⟨248, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(cIdx hBank ⟨217, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3707,Z2158,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨125, by decide⟩),(cIdx hBank ⟨747, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u57 Z2927 57),(R u1 Z798 1),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨95, by decide⟩),(cIdx hBank ⟨688, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1534,Z3471,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨988, by decide⟩),(cIdx hBank ⟨893, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨407, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u57 Z2506 57),Z1322,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z898,(cIdx hBank ⟨454, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u57 Z1220 57),Z1439,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨526, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z4092 u32 32) u96 96),(cIdx hBank ⟨489, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3840,(cIdx hBank ⟨287, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z3313 u96 96),(cIdx hBank ⟨786, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨198, by decide⟩),Z2281,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨432, by decide⟩),(R u65 Z402 65),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨47, by decide⟩),(cIdx hBank ⟨664, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨305, by decide⟩),Z3524,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u70 Z661 70),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R Z443 u2 2),(cIdx hBank ⟨590, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2170,(cIdx hBank ⟨695, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨197, by decide⟩),(R u57 Z1226 57),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨26, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z1377,(cIdx hBank ⟨556, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨92, by decide⟩),Z1048,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨427, by decide⟩),(cIdx hBank ⟨275, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨478, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R u115 Z939 115),Z4020,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨348, by decide⟩),(cIdx hBank ⟨558, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1391,(cIdx hBank ⟨1053, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨419, by decide⟩),(cIdx hBank ⟨203, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R Z1451 u61 61),(cIdx hBank ⟨552, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨51, by decide⟩),(cIdx hBank ⟨674, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨334, by decide⟩),Z2355,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z519,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u6 Z263 6),(cIdx hBank ⟨1019, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u6 Z1925 6),(cIdx hBank ⟨98, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨156, by decide⟩),Z3351,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨341, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z4069,(cIdx hBank ⟨718, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2392,(R u57 Z2083 57),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1216,Z2345,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨512, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(cIdx hBank ⟨452, by decide⟩),(cIdx hBank ⟨853, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨27, by decide⟩),(cIdx hBank ⟨1031, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3569,(cIdx hBank ⟨754, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨387, by decide⟩),(R u7 Z695 7),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨192, by decide⟩),(R u70 Z670 70),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2333,(cIdx hBank ⟨654, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z627 u69 69),(cIdx hBank ⟨1055, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z613,(R u1 Z376 1),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨119, by decide⟩),(R u56 Z2810 56),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨279, by decide⟩),(cIdx hBank ⟨1039, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨315, by decide⟩),Z572,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨261, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨959, by decide⟩),(cIdx hBank ⟨527, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z739,Z3783,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z574,Z1449,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2250,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R u50 Z1707 50),(R u115 Z2623 115),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1481,(R Z1477 u125 125),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3096,(cIdx hBank ⟨723, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z463,(cIdx hBank ⟨264, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨169, by decide⟩),(R u70 Z1944 70),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4130,(R u70 Z1099 70),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3839,(cIdx hBank ⟨818, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨389, by decide⟩),Z3599,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨82, by decide⟩),(cIdx hBank ⟨1015, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨60, by decide⟩),(cIdx hBank ⟨451, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3211,(cIdx hBank ⟨648, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u7 Z1116 7),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R (R Z760 u8 8) u32 32),(R u71 Z1152 71),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3884,(cIdx hBank ⟨355, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨186, by decide⟩),(cIdx hBank ⟨912, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨533, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨Z3833,Z4032,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨45, by decide⟩),Z1571,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨108, by decide⟩),(cIdx hBank ⟨790, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1730,Z3500,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨86, by decide⟩),(R u70 Z1103 70),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨48, by decide⟩),(cIdx hBank ⟨1035, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨307, by decide⟩),(cIdx hBank ⟨848, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨469, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z3861,(cIdx hBank ⟨253, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨64, by decide⟩),(cIdx hBank ⟨1044, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u71 Z1146 71),(cIdx hBank ⟨934, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨998, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z4139,(cIdx hBank ⟨605, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨145, by decide⟩),Z187,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨189, by decide⟩),(cIdx hBank ⟨413, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨482, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(cIdx hBank ⟨714, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R Z3101 u122 122) u123 123),(cIdx hBank ⟨639, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R Z2699 u114 114) u120 120),(cIdx hBank ⟨1054, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨424, by decide⟩),(cIdx hBank ⟨1078, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨37, by decide⟩),(cIdx hBank ⟨496, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u6 Z644 6),(cIdx hBank ⟨681, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨314, by decide⟩),Z477,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨444, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z2713,(R (R Z1743 u66 66) u114 114),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨69, by decide⟩),(R u71 Z1144 71),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨990, by decide⟩),Z2336,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z4114,(cIdx hBank ⟨569, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2331,(cIdx hBank ⟨652, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R (R Z2168 u105 105) u110 110) u122 122),Z2437,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨509, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(cIdx hBank ⟨238, by decide⟩),(cIdx hBank ⟨1005, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3858,(cIdx hBank ⟨936, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3741,(cIdx hBank ⟨819, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨498, by decide⟩),(cIdx hBank ⟨948, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R Z1687 u105 105),(cIdx hBank ⟨570, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4129,Z2736,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u65 Z1673 65),Z876,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R Z2805 u114 114) u120 120),(cIdx hBank ⟨234, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨391, by decide⟩),Z1421,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4079,(cIdx hBank ⟨380, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨77, by decide⟩),(R (R Z2485 u110 110) u111 111),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨223, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R (R (R Z3234 u59 59) u61 61) u64 64),(cIdx hBank ⟨560, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨76, by decide⟩),Z2384,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u65 Z399 65),Z1379,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u50 Z863 50),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨Z1852,(cIdx hBank ⟨1007, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z1553,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1851,(cIdx hBank ⟨779, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z506,(cIdx hBank ⟨944, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u121 Z1252 121),Z4161,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4113,(cIdx hBank ⟨557, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u1 Z1650 1),(cIdx hBank ⟨739, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨239, by decide⟩),Z2135,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z3231,(R u70 Z1095 70),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R Z1824 u44 44) u52 52),Z3828,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4088,(cIdx hBank ⟨879, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z2832 u51 51),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z3469,(R u70 Z1089 70),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨477, by decide⟩),(cIdx hBank ⟨1052, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1466,(cIdx hBank ⟨921, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2258,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R u57 Z1229 57),Z3574,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4167,(cIdx hBank ⟨582, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨113, by decide⟩),(cIdx hBank ⟨796, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4085,(R Z2724 u61 61),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z3320,Z1526,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3715,(cIdx hBank ⟨624, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u7 Z1978 7),(cIdx hBank ⟨1056, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3246,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R Z2299 u61 61),(cIdx hBank ⟨1017, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨67, by decide⟩),(cIdx hBank ⟨246, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1471,(cIdx hBank ⟨1066, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u71 Z2003 71),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨21, by decide⟩),(cIdx hBank ⟨525, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨707, by decide⟩),(R u50 Z2551 50),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨601, by decide⟩),(cIdx hBank ⟨463, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨382, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R u115 Z2681 115),(R (R Z2484 u110 110) u111 111),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨911, by decide⟩),(cIdx hBank ⟨626, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4111,(cIdx hBank ⟨371, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u115 Z937 115),(R u56 Z2768 56),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u57 Z1223 57),Z4135,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨938, by decide⟩),(cIdx hBank ⟨14, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z500 u3 3),(cIdx hBank ⟨873, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u71 Z720 71),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨115, by decide⟩),Z3880,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2712,(cIdx hBank ⟨616, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨7, by decide⟩),(cIdx hBank ⟨101, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3824,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z3859,(cIdx hBank ⟨522, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1746,(cIdx hBank ⟨823, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨395, by decide⟩),(cIdx hBank ⟨390, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1514,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R Z3260 u111 111) u123 123) u125 125),(cIdx hBank ⟨548, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨36, by decide⟩),(R u65 Z830 65),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨974, by decide⟩),(cIdx hBank ⟨149, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨225, by decide⟩),(cIdx hBank ⟨208, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R (R u115 Z2644 115) u123 123),(cIdx hBank ⟨412, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2263,(cIdx hBank ⟨631, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨120, by decide⟩),(R u1 Z795 1),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u115 Z1778 115),(cIdx hBank ⟨945, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R Z1450 u61 61),Z3778,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R Z3100 u122 122) u123 123),(cIdx hBank ⟨1037, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R Z763 u8 8) u32 32),(cIdx hBank ⟨858, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨687, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z3854,(cIdx hBank ⟨206, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨74, by decide⟩),(cIdx hBank ⟨814, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z2856 u120 120),(cIdx hBank ⟨920, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨340, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨Z3826,(cIdx hBank ⟨263, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u6 Z638 6),Z2348,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u50 Z1705 50),(cIdx hBank ⟨769, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨347, by decide⟩),(R u50 Z1696 50),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z1575,(cIdx hBank ⟨373, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨39, by decide⟩),(cIdx hBank ⟨657, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨980, by decide⟩),(cIdx hBank ⟨816, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨250, by decide⟩),(cIdx hBank ⟨510, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨68, by decide⟩),(R u57 Z1232 57),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨182, by decide⟩),(cIdx hBank ⟨866, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨319, by decide⟩),(cIdx hBank ⟨865, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨453, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R (R Z4101 u32 32) u96 96),(cIdx hBank ⟨919, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨91, by decide⟩),(cIdx hBank ⟨383, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u70 Z277 70),(cIdx hBank ⟨905, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨461, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨Z2806,(cIdx hBank ⟨553, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3563,(cIdx hBank ⟨330, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z527,(cIdx hBank ⟨780, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨405, by decide⟩),Z926,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R (R (R u50 Z2567 50) u52 52) u58 58),(cIdx hBank ⟨1013, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u57 Z1234 57),(cIdx hBank ⟨661, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2255,(cIdx hBank ⟨845, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4108,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R Z2302 u61 61),(cIdx hBank ⟨286, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨501, by decide⟩),(cIdx hBank ⟨1042, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨164, by decide⟩),(cIdx hBank ⟨1064, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨537, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z4031,(cIdx hBank ⟨511, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z1371 u123 123),(cIdx hBank ⟨354, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u121 Z1251 121),(R Z2725 u61 61),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u115 Z2844 115),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨Z1579,Z4048,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u1 Z370 1),(cIdx hBank ⟨611, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z1454 u61 61),(R Z1320 u122 122),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨141, by decide⟩),(cIdx hBank ⟨947, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u7 Z701 7),(cIdx hBank ⟨214, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u50 Z1710 50),(R Z1478 u125 125),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2404,(cIdx hBank ⟨898, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u71 Z729 71),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z1812,(cIdx hBank ⟨1018, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨42, by decide⟩),Z3722,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u115 Z2682 115),(cIdx hBank ⟨75, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u6 Z650 6),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨23, by decide⟩),(cIdx hBank ⟨643, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨110, by decide⟩),(cIdx hBank ⟨746, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨602, by decide⟩),(cIdx hBank ⟨1071, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨693, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u115 Z2849 115),(R u70 Z278 70),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4137,(cIdx hBank ⟨1029, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u57 Z2080 57),(cIdx hBank ⟨752, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u115 Z1789 115),Z3545,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u115 Z1775 115),(R Z522 u67 67),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u7 Z703 7),(cIdx hBank ⟨633, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R (R Z2166 u105 105) u110 110) u122 122),(R Z1426 u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨134, by decide⟩),(R u71 Z1988 71),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u56 Z2767 56),(cIdx hBank ⟨378, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨54, by decide⟩),Z3761,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨320, by decide⟩),(cIdx hBank ⟨1059, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨268, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u57 Z2926 57),(R Z1585 u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z510,(cIdx hBank ⟨925, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u65 Z33 65),(cIdx hBank ⟨887, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨1000, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z4090 u32 32) u96 96),(cIdx hBank ⟨269, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨33, by decide⟩),(R (R Z2060 u72 72) u120 120),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z1422 u96 96),(R (R Z3315 u96 96) u120 120),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨440, by decide⟩),(R u6 Z1924 6),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u121 (R u115 Z2529 115) 121),(cIdx hBank ⟨18, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4127,(cIdx hBank ⟨660, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨127, by decide⟩),(R Z1054 u69 69),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨288, by decide⟩),(R u1 Z800 1),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u6 Z1918 6),(R Z2196 u59 59),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨53, by decide⟩),Z792,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨322, by decide⟩),(cIdx hBank ⟨889, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z1348 u59 59),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z3472,(cIdx hBank ⟨1, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u56 Z2808 56),(cIdx hBank ⟨565, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z577,(cIdx hBank ⟨907, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3430,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z3179 u58 58) u61 61) u64 64),(cIdx hBank ⟨6, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u57 Z2076 57),(cIdx hBank ⟨594, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨105, by decide⟩),(cIdx hBank ⟨787, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R (R Z2328 u105 105) u111 111) u125 125),(R u50 Z849 50),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z4034,(R Z1317 u122 122),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4043,(cIdx hBank ⟨384, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨306, by decide⟩),(R u1 Z383 1),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z490,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z590,(cIdx hBank ⟨591, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨61, by decide⟩),(cIdx hBank ⟨619, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u71 Z1997 71),Z3632,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨429, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u57 Z2070 57),(cIdx hBank ⟨376, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R Z2141 u44 44) u58 58),Z1572,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨402, by decide⟩),(cIdx hBank ⟨941, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨479, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R u121 Z1257 121),(cIdx hBank ⟨493, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨58, by decide⟩),(cIdx hBank ⟨589, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨117, by decide⟩),Z466,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨410, by decide⟩),(cIdx hBank ⟨232, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R (R (R u50 Z2563 50) u52 52) u58 58),(cIdx hBank ⟨226, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4046,Z2729,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨983, by decide⟩),(cIdx hBank ⟨914, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z507,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z15 1),(cIdx hBank ⟨222, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z1292 u58 58),(R Z601 u5 5),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨439, by decide⟩),(cIdx hBank ⟨795, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨950, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z4132,(cIdx hBank ⟨295, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),Z2013,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z1901 u69 69),(cIdx hBank ⟨1072, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨545, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z3263 u111 111) u123 123) u125 125),(cIdx hBank ⟨485, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2385,(cIdx hBank ⟨299, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨466, by decide⟩),(cIdx hBank ⟨507, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨381, by decide⟩),(R u7 Z694 7),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u71 Z312 71),(cIdx hBank ⟨129, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3718,Z2787,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨231, by decide⟩),(cIdx hBank ⟨803, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1880,(cIdx hBank ⟨1079, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z2339,(R u56 Z2809 56),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨530, by decide⟩),(R Z526 u67 67),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1286,(R (R Z786 u72 72) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨709, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨513, by decide⟩),(cIdx hBank ⟨520, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2342,(cIdx hBank ⟨256, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u115 Z931 115),(R u6 Z1063 6),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨459, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R u56 Z2028 56),(cIdx hBank ⟨181, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨44, by decide⟩),(cIdx hBank ⟨561, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨102, by decide⟩),(cIdx hBank ⟨783, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u71 Z726 71),(cIdx hBank ⟨650, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨170, by decide⟩),Z1850,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨40, by decide⟩),(cIdx hBank ⟨656, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨179, by decide⟩),Z1525,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4018,(cIdx hBank ⟨636, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u56 Z1176 56),(cIdx hBank ⟨538, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R Z1772 u3 3) u51 51),(cIdx hBank ⟨1041, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z951,(R u70 Z667 70),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R Z1184 u8 8) u32 32),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R (R Z2456 u44 44) u64 64),(R Z2747 u125 125),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨87, by decide⟩),(cIdx hBank ⟨132, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨585, by decide⟩),(cIdx hBank ⟨229, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨930, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨Z3341,Z1378,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R Z4099 u32 32) u96 96),(R u70 Z1093 70),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3862,(cIdx hBank ⟨793, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u115 Z2633 115),Z3372,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(cIdx hBank ⟨349, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨332, by decide⟩),(R Z2487 u110 110),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨308, by decide⟩),(cIdx hBank ⟨849, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1110,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u7 Z1974 7),(cIdx hBank ⟨564, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨65, by decide⟩),(cIdx hBank ⟨713, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u65 Z1679 65),(cIdx hBank ⟨456, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1468,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨38, by decide⟩),(cIdx hBank ⟨290, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2388,(cIdx hBank ⟨745, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨400, by decide⟩),(cIdx hBank ⟨760, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨483, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨Z2269,(cIdx hBank ⟨1009, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1375,(cIdx hBank ⟨640, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1833,(cIdx hBank ⟨233, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1301,(cIdx hBank ⟨401, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨35, by decide⟩),Z4104,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨221, by decide⟩),Z3721,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u1 Z808 1),(cIdx hBank ⟨870, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1835,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z377 1),Z985,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2276,Z882,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u71 Z311 71),(cIdx hBank ⟨638, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u7 Z1968 7),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R (R (R u50 Z2565 50) u52 52) u58 58),(cIdx hBank ⟨710, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z2459 u64 64),(cIdx hBank ⟨476, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨775, by decide⟩),(cIdx hBank ⟨211, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z1318 u122 122),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R Z2721 u61 61),(cIdx hBank ⟨721, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R Z4035 u32 32) u96 96),(cIdx hBank ⟨542, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z2748 u125 125),Z1013,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u115 Z928 115),Z1783,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z1889,(cIdx hBank ⟨572, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2383,(cIdx hBank ⟨645, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u70 Z1938 70),(cIdx hBank ⟨808, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u70 Z1941 70),(cIdx hBank ⟨901, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨20, by decide⟩),(cIdx hBank ⟨266, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4082,(cIdx hBank ⟨618, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨986, by decide⟩),Z3199,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1576,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨144, by decide⟩),(cIdx hBank ⟨1021, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R Z2220 u105 105) u123 123),(cIdx hBank ⟨1051, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨364, by decide⟩),(cIdx hBank ⟨897, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u50 Z2760 50),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z2323 u105 105) u110 110) u111 111) u125 125),(cIdx hBank ⟨379, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨52, by decide⟩),Z1490,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2011,Z3470,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u115 Z2627 115),(R Z1531 u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u121 (R u115 Z2525 115) 121),(R u65 Z31 65),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4037,Z1724,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1704,(cIdx hBank ⟨836, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4063,Z2122,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z1550,Z1002,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z161,(cIdx hBank ⟨691, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨157, by decide⟩),(cIdx hBank ⟨1063, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3546,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u7 Z1962 7),(cIdx hBank ⟨1024, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨756, by decide⟩),(cIdx hBank ⟨16, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨342, by decide⟩),(cIdx hBank ⟨922, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨1003, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z4064 u32 32) u96 96),Z4065,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3775,Z1517,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨114, by decide⟩),(cIdx hBank ⟨797, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨185, by decide⟩),Z3708,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u57 (R u50 Z2497 50) 57),(cIdx hBank ⟨193, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨49, by decide⟩),(cIdx hBank ⟨677, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨309, by decide⟩),(cIdx hBank ⟨867, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1365,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨273, by decide⟩),Z1433,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u57 Z2505 57),Z481,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z622,(cIdx hBank ⟨280, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨895, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z4047,(cIdx hBank ⟨536, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨99, by decide⟩),(cIdx hBank ⟨937, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4159,(cIdx hBank ⟨464, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z525 u67 67),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R Z1370 u123 123),Z778,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3385,(cIdx hBank ⟨627, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4160,(R u6 Z1920 6),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨506, by decide⟩),(cIdx hBank ⟨771, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z1488,Z3782,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4062,Z609,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z424,(cIdx hBank ⟨725, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨449, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨958, by decide⟩),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨72, by decide⟩),(cIdx hBank ⟨1047, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨10, by decide⟩),(cIdx hBank ⟨742, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨207, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨350, by decide⟩),(cIdx hBank ⟨524, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2488,(cIdx hBank ⟨824, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1721,(cIdx hBank ⟨706, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨547, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(cIdx hBank ⟨194, by decide⟩),(cIdx hBank ⟨270, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3835,(R u71 Z1148 71),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨975, by decide⟩),(cIdx hBank ⟨702, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨252, by decide⟩),(cIdx hBank ⟨213, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R Z1372 u123 123),(cIdx hBank ⟨505, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4112,(cIdx hBank ⟨632, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨148, by decide⟩),(cIdx hBank ⟨610, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z1056 u69 69),(cIdx hBank ⟨946, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z3882,(cIdx hBank ⟨544, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4105,Z2730,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨318, by decide⟩),(cIdx hBank ⟨860, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z998,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z3633,(cIdx hBank ⟨388, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R Z3102 u122 122) u123 123),(cIdx hBank ⟨271, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u71 Z1155 71),(R u7 Z706 7),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R Z2169 u110 110) u122 122),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(cIdx hBank ⟨362, by decide⟩),(cIdx hBank ⟨571, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R Z2140 u44 44) u58 58),(cIdx hBank ⟨1032, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨977, by decide⟩),(cIdx hBank ⟨773, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨374, by decide⟩),(R u7 Z1127 7),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨637, by decide⟩),(cIdx hBank ⟨502, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4103,(cIdx hBank ⟨658, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨123, by decide⟩),(cIdx hBank ⟨801, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨996, by decide⟩),Z1415,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z2435,(cIdx hBank ⟨514, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u7 Z1130 7),Z4016,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨987, by decide⟩),(cIdx hBank ⟨877, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2254,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨19, by decide⟩),(cIdx hBank ⟨792, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨970, by decide⟩),(R u65 Z835 65),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨175, by decide⟩),(cIdx hBank ⟨906, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨738, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(cIdx hBank ⟨3, by decide⟩),(cIdx hBank ⟨503, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨324, by decide⟩),(R u56 Z1170 56),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨103, by decide⟩),(cIdx hBank ⟨782, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u115 Z2626 115),Z999,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u56 (R u50 Z2764 50) 56),(cIdx hBank ⟨335, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u50 Z1701 50),(cIdx hBank ⟨662, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2261,(cIdx hBank ⟨846, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨997, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R Z1875 u5 5),(cIdx hBank ⟨675, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z421,(cIdx hBank ⟨359, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨166, by decide⟩),(cIdx hBank ⟨885, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1384,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z4166,(cIdx hBank ⟨1026, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3427,(cIdx hBank ⟨201, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2253,(cIdx hBank ⟨891, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨136, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4021,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R (R Z3207 u110 110) u122 122) u125 125),(cIdx hBank ⟨612, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z580,(cIdx hBank ⟨135, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨155, by decide⟩),(R u7 Z1124 7),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨310, by decide⟩),(cIdx hBank ⟨490, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4036,(R u70 Z676 70),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3754,(cIdx hBank ⟨1058, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z516,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R (R u56 (R Z2885 u52 52) 56) u64 64),(cIdx hBank ⟨293, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2124,(cIdx hBank ⟨173, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨176, by decide⟩),Z3505,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u6 Z653 6),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z4024,(R u70 Z1950 70),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3568,(cIdx hBank ⟨443, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨992, by decide⟩),(R u6 Z1071 6),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨541, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨Z3296,(R (R Z1742 u66 66) u114 114),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4039,Z3712,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u1 Z16 1),(cIdx hBank ⟨753, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨385, by decide⟩),(cIdx hBank ⟨458, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u121 Z2943 121),(R u65 Z405 65),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1751,Z1465,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨153, by decide⟩),Z986,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z1581 u96 96),(R u70 Z1935 70),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z3886,(cIdx hBank ⟨712, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u7 Z697 7),Z3335,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3864,(cIdx hBank ⟨1060, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1403,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z1547,(cIdx hBank ⟨566, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨131, by decide⟩),(cIdx hBank ⟨1049, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3098,(cIdx hBank ⟨918, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3776,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R u50 Z2562 50) u52 52) u58 58),(cIdx hBank ⟨1006, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨34, by decide⟩),(cIdx hBank ⟨758, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨392, by decide⟩),(R u65 Z824 65),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1578,(R u6 Z1077 6),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u121 Z1260 121),Z561,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨187, by decide⟩),Z1003,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨128, by decide⟩),(R u70 Z1091 70),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u57 Z2928 57),(R Z1502 u32 32),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨180, by decide⟩),(cIdx hBank ⟨276, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1428,(cIdx hBank ⟨562, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨896, by decide⟩),(cIdx hBank ⟨838, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u1 Z379 1),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z3666,(cIdx hBank ⟨436, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨89, by decide⟩),(cIdx hBank ⟨298, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z616,(cIdx hBank ⟨908, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3613,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨Z3873,(cIdx hBank ⟨300, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2117,(R Z1479 u125 125),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨106, by decide⟩),(cIdx hBank ⟨788, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨411, by decide⟩),(R Z977 u52 52),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z4045,(R Z1321 u122 122),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨55, by decide⟩),(cIdx hBank ⟨665, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨981, by decide⟩),(cIdx hBank ⟨467, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2387,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z599,(cIdx hBank ⟨763, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨62, by decide⟩),(cIdx hBank ⟨798, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u71 Z2000 71),(R u56 Z2025 56),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2256,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨962, by decide⟩),Z1298,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨971, by decide⟩),(cIdx hBank ⟨596, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨247, by decide⟩),(R u57 Z2074 57),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨480, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨Z619,(cIdx hBank ⟨289, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R Z4019 u32 32) u96 96),(cIdx hBank ⟨160, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4121,(cIdx hBank ⟨805, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨850, by decide⟩),(cIdx hBank ⟨422, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨31, by decide⟩),(cIdx hBank ⟨272, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z442 u2 2),(cIdx hBank ⟨1036, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2399,(R u6 Z1914 6),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z903,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z3417,Z1000,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨84, by decide⟩),(cIdx hBank ⟨518, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u115 Z2845 115),(cIdx hBank ⟨894, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u7 Z1118 7),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨24, by decide⟩),(cIdx hBank ⟨719, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨94, by decide⟩),(cIdx hBank ⟨750, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨327, by decide⟩),(cIdx hBank ⟨1073, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨495, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u115 Z2843 115),(R Z2142 u58 58),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨29, by decide⟩),(cIdx hBank ⟨297, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨126, by decide⟩),(cIdx hBank ⟨928, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3097,Z3860,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨292, by decide⟩),(cIdx hBank ⟨694, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4123,(cIdx hBank ⟨672, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z451,Z2264,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨196, by decide⟩),(cIdx hBank ⟨1080, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z2337,(cIdx hBank ⟨615, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4081,(R u71 Z717 71),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨985, by decide⟩),(R u70 Z673 70),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u57 Z1235 57),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨209, by decide⟩),(R u6 Z1912 6),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R (R Z190 u66 66) u67 67) u72 72),(cIdx hBank ⟨728, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z472 u66 66),Z459,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1500,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z4097 u32 32) u96 96),(R u7 Z1967 7),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3885,(R (R Z2143 u44 44) u58 58),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2753,(cIdx hBank ⟨784, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R Z3316 u96 96) u120 120),(cIdx hBank ⟨943, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨152, by decide⟩),Z1849,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨41, by decide⟩),(R Z735 u111 111),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨303, by decide⟩),(cIdx hBank ⟨822, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨323, by decide⟩),Z2273,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z3877,Z1405,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u1 Z1644 1),Z1748,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4087,(cIdx hBank ⟨881, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R u56 (R Z2881 u52 52) 56) u64 64),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R (R Z2458 u44 44) u64 64),(R Z2751 u125 125),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R u56 (R Z2884 u52 52) 56) u64 64),Z2340,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨9, by decide⟩),Z1334,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨1002, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R u57 Z2067 57),Z1383,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨56, by decide⟩),(cIdx hBank ⟨599, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨111, by decide⟩),(cIdx hBank ⟨785, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨415, by decide⟩),(R Z1874 u5 5),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u57 (R u50 Z2496 50) 57),(R (R Z2802 u114 114) u120 120),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u6 Z1909 6),Z565,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3323,(cIdx hBank ⟨854, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2847,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z1440,(cIdx hBank ⟨251, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨66, by decide⟩),(cIdx hBank ⟨791, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1105,(cIdx hBank ⟨935, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z840,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨30, by decide⟩),(cIdx hBank ⟨685, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨394, by decide⟩),(R Z2301 u61 61),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨991, by decide⟩),(cIdx hBank ⟨923, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z457,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨Z1846,Z493,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R Z1769 u3 3) u51 51),(cIdx hBank ⟨641, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4075,(cIdx hBank ⟨802, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨377, by decide⟩),(cIdx hBank ⟨642, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z3876,(cIdx hBank ⟨717, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨851, by decide⟩),(cIdx hBank ⟨655, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2185,Z1640,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨820, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R Z602 u5 5),Z2042,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨70, by decide⟩),(cIdx hBank ⟨13, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨177, by decide⟩),(cIdx hBank ⟨764, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨184, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z2126,(R u7 Z688 7),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z575,Z3644,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u65 Z832 65),Z3635,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1416,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u56 (R u50 Z2754 50) 56),(cIdx hBank ⟨267, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨32, by decide⟩),(cIdx hBank ⟨690, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨142, by decide⟩),Z1019,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨776, by decide⟩),(cIdx hBank ⟨741, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u115 Z1784 115),(cIdx hBank ⟨573, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4142,(cIdx hBank ⟨646, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R (R Z2164 u105 105) u110 110) u122 122),(cIdx hBank ⟨809, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z2752 u125 125),(cIdx hBank ⟨363, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z2396,Z1356,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨968, by decide⟩),(cIdx hBank ⟨689, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨316, by decide⟩),(cIdx hBank ⟨442, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨325, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z3874,(cIdx hBank ⟨1022, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z474,(cIdx hBank ⟨729, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u71 Z714 71),(R Z2033 u8 8),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u50 Z854 50),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z2217 u105 105) u111 111) u123 123),(cIdx hBank ⟨767, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R Z2193 u44 44) u59 59),(cIdx hBank ⟨813, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z975 u52 52),Z1325,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u115 Z2621 115),(R u70 Z1100 70),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(cIdx hBank ⟨262, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4053,Z1039,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z551 u44 44),(cIdx hBank ⟨837, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨274, by decide⟩),Z2820,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z1549,Z1001,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨731, by decide⟩),(R (R Z2061 u72 72) u120 120),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨158, by decide⟩),Z1869,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1491,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z1659 1),(cIdx hBank ⟨1025, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R (R Z2222 u105 105) u111 111) u123 123),(cIdx hBank ⟨733, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u65 Z411 65),(cIdx hBank ⟨446, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨679, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z4100 u32 32) u96 96),Z4017,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z495 u3 3),(cIdx hBank ⟨608, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u1 Z17 1),(cIdx hBank ⟨800, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R u115 Z2645 115) u123 123),(cIdx hBank ⟨817, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R Z1294 u58 58),(R (R (R Z3205 u110 110) u122 122) u125 125),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3841,(cIdx hBank ⟨667, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2394,(cIdx hBank ⟨868, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z521 u67 67),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨210, by decide⟩),Z4072,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨420, by decide⟩),(cIdx hBank ⟨1045, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨154, by decide⟩),(cIdx hBank ⟨757, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨0, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨22, by decide⟩),(R u6 Z641 6),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨93, by decide⟩),(cIdx hBank ⟨939, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨855, by decide⟩),(cIdx hBank ⟨333, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨697, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R u115 Z933 115),(cIdx hBank ⟨722, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u7 Z1977 7),(cIdx hBank ⟨628, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u50 Z2759 50),(cIdx hBank ⟨903, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨353, by decide⟩),Z1312,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨50, by decide⟩),Z4023,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4122,(cIdx hBank ⟨224, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z552 u44 44),(cIdx hBank ⟨886, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨450, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨312, by decide⟩),Z4067,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R Z3314 u96 96) u120 120),(cIdx hBank ⟨736, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨151, by decide⟩),(cIdx hBank ⟨902, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨586, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨79, by decide⟩),(R u115 Z942 115),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2251,(cIdx hBank ⟨825, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨455, by decide⟩),(cIdx hBank ⟨460, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z2722 u61 61),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(cIdx hBank ⟨404, by decide⟩),(cIdx hBank ⟨5, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨28, by decide⟩),(R Z1900 u69 69),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z460,(cIdx hBank ⟨827, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3291,Z1041,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z1410,Z579,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z478,(cIdx hBank ⟨2, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4165,(R Z632 u69 69),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R (R Z1214 u72 72) u96 96) u120 120),Z1395,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨955, by decide⟩),Z2386,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨967, by decide⟩),(cIdx hBank ⟨683, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨200, by decide⟩),(cIdx hBank ⟨861, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨595, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨531, by decide⟩),(R u71 Z1156 71),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z578,(cIdx hBank ⟨237, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z1794 u67 67),(cIdx hBank ⟨473, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2262,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(cIdx hBank ⟨568, by decide⟩),(cIdx hBank ⟨260, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2330,(cIdx hBank ⟨1033, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨109, by decide⟩),(cIdx hBank ⟨762, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u65 Z1685 65),(cIdx hBank ⟨146, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨143, by decide⟩),(cIdx hBank ⟨1012, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4022,(cIdx hBank ⟨659, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨124, by decide⟩),(cIdx hBank ⟨880, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨528, by decide⟩),(cIdx hBank ⟨1082, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z427,Z2332,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4080,(R Z1346 u59 59),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨321, by decide⟩),(cIdx hBank ⟨1062, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3293,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨78, by decide⟩),(cIdx hBank ⟨195, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨97, by decide⟩),(R u121 Z2532 121),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2450,(cIdx hBank ⟨892, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨949, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(cIdx hBank ⟨165, by decide⟩),(cIdx hBank ⟨554, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨966, by decide⟩),Z1892,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨104, by decide⟩),(cIdx hBank ⟨593, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨366, by decide⟩),(cIdx hBank ⟨622, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z4049,(R Z469 u66 66),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4054,(cIdx hBank ⟨663, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2268,(R u6 Z1065 6),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2480,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u6 Z1923 6),(cIdx hBank ⟨676, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2252,(cIdx hBank ⟨133, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨171, by decide⟩),(cIdx hBank ⟨577, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z1347 u59 59),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z4076,(cIdx hBank ⟨1027, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨90, by decide⟩),(cIdx hBank ⟨580, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u71 Z723 71),(cIdx hBank ⟨932, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨191, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R Z1374 u123 123),(cIdx hBank ⟨281, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨15, by decide⟩),Z1457,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨116, by decide⟩),(cIdx hBank ⟨257, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨421, by decide⟩),(cIdx hBank ⟨749, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨799, by decide⟩),(cIdx hBank ⟨551, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4015,(cIdx hBank ⟨673, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨982, by decide⟩),(cIdx hBank ⟨220, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u115 Z2639 115),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R Z1715 u2 2),(cIdx hBank ⟨715, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z847,(cIdx hBank ⟨806, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨989, by decide⟩),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨249, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z4144,(cIdx hBank ⟨716, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨973, by decide⟩),(R u57 Z2081 57),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1263,Z2343,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨130, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z2325 u105 105) u110 110) u111 111) u125 125),(R u65 Z1670 65),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3052,(cIdx hBank ⟨1030, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z856,Z1905,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u71 Z1153 71),(cIdx hBank ⟨1075, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u115 Z2683 115),(cIdx hBank ⟨1011, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3759,Z1455,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨235, by decide⟩),(cIdx hBank ⟨883, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1275,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨465, by decide⟩),(cIdx hBank ⟨1014, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1799,Z3829,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2267,Z560,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨807, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z1389,(cIdx hBank ⟨296, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨475, by decide⟩),(cIdx hBank ⟨1050, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2271,(cIdx hBank ⟨915, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨339, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(cIdx hBank ⟨258, by decide⟩),Z1269,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3883,(cIdx hBank ⟨583, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1350,(cIdx hBank ⟨869, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2274,(cIdx hBank ⟨951, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z625,(R (R Z1744 u66 66) u114 114),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4124,(R (R (R Z1213 u72 72) u96 96) u120 120),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨302, by decide⟩),(cIdx hBank ⟨751, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨265, by decide⟩),Z2351,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨956, by decide⟩),Z3710,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨59, by decide⟩),(cIdx hBank ⟨423, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨434, by decide⟩),(cIdx hBank ⟨682, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u7 Z1113 7),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z3823,(R Z1051 u69 69),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨83, by decide⟩),(cIdx hBank ⟨768, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3095,Z3805,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1800,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(cIdx hBank ⟨492, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R Z2191 u44 44) u59 59),(R Z1053 u69 69),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨107, by decide⟩),(cIdx hBank ⟨789, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨409, by decide⟩),(cIdx hBank ⟨1077, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z4060,(R u70 Z1102 70),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3737,(cIdx hBank ⟨666, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3302,(cIdx hBank ⟨847, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2389,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z3837,(cIdx hBank ⟨1016, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨63, by decide⟩),(cIdx hBank ⟨1043, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u71 Z1142 71),(cIdx hBank ⟨933, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u65 Z32 65),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z4146,Z484,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3760,(cIdx hBank ⟨766, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u50 Z2758 50),(cIdx hBank ⟨942, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨481, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(cIdx hBank ⟨284, by decide⟩),(cIdx hBank ⟨1008, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2265,Z1573,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R (R Z2219 u105 105) u111 111) u123 123),(R (R Z894 u66 66) u114 114),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨425, by decide⟩),(cIdx hBank ⟨696, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨245, by decide⟩),Z4138,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z528,(cIdx hBank ⟨678, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨313, by decide⟩),(cIdx hBank ⟨926, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z900,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R Z1453 u61 61),(R (R Z1745 u66 66) u114 114),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨121, by decide⟩),Z1834,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨369, by decide⟩),(cIdx hBank ⟨913, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3373,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨25, by decide⟩),(cIdx hBank ⟨720, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨204, by decide⟩),Z3820,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨403, by decide⟩),(cIdx hBank ⟨1074, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨555, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(cIdx hBank ⟨448, by decide⟩),(R Z1319 u122 122),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3863,(cIdx hBank ⟨486, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1004,Z1404,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3827,(cIdx hBank ⟨428, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨162, by decide⟩),(cIdx hBank ⟨487, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4038,(cIdx hBank ⟨704, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨190, by decide⟩),(cIdx hBank ⟨804, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨326, by decide⟩),(cIdx hBank ⟨899, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z2280,(cIdx hBank ⟨703, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4078,(cIdx hBank ⟨711, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R Z2482 u110 110) u111 111),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z845,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨960, by decide⟩),(R u7 Z700 7),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u56 Z2815 56),(cIdx hBank ⟨726, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u70 Z664 70),(cIdx hBank ⟨1068, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1274,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z4094 u32 32) u96 96),Z1552,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨964, by decide⟩),(cIdx hBank ⟨759, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1693,(cIdx hBank ⟨778, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z1373 u123 123),(cIdx hBank ⟨671, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨437, by decide⟩),(R u65 Z1676 65),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4052,(cIdx hBank ⟨1034, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨304, by decide⟩),(cIdx hBank ⟨834, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1417,(cIdx hBank ⟨396, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨301, by decide⟩),(R (R Z896 u66 66) u114 114),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R Z1825 u44 44) u52 52),Z3831,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4061,(cIdx hBank ⟨882, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u7 Z1129 7),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R (R Z2138 u44 44) u58 58),(R u121 Z2531 121),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u1 Z1656 1),(cIdx hBank ⟨215, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨584, by decide⟩),Z1022,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨543, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨Z2341,Z4027,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨57, by decide⟩),(cIdx hBank ⟨600, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨112, by decide⟩),(cIdx hBank ⟨472, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨994, by decide⟩),(R u7 Z1973 7),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z3319,Z1883,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨147, by decide⟩),(cIdx hBank ⟨603, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2401,(cIdx hBank ⟨856, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u71 Z1150 71),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R Z2297 u61 61),(cIdx hBank ⟨336, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨559, by decide⟩),(cIdx hBank ⟨651, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨361, by decide⟩),(cIdx hBank ⟨1065, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z873,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z3878,(R u50 Z2547 50),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R u115 Z2641 115) u123 123),(R Z973 u52 52),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4110,(cIdx hBank ⟨462, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨635, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨Z1848,(R (R Z3237 u59 59) u61 61),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(cIdx hBank ⟨625, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4030,(cIdx hBank ⟨927, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2260,Z2278,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R (R (R Z3180 u58 58) u61 61) u64 64),(cIdx hBank ⟨730, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z1291 u58 58),(cIdx hBank ⟨708, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u57 Z2078 57),(cIdx hBank ⟨592, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z686,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R Z1027 u5 5),(cIdx hBank ⟨137, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨71, by decide⟩),(cIdx hBank ⟨1046, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u70 Z279 70),(cIdx hBank ⟨345, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨999, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R Z1293 u58 58),(cIdx hBank ⟨523, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1487,(cIdx hBank ⟨812, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨277, by decide⟩),Z3550,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨508, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u57 (R u50 Z2493 50) 57),Z953,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨963, by decide⟩),(R u50 Z858 50),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z633,(cIdx hBank ⟨438, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R (R Z189 u66 66) u67 67) u72 72),(cIdx hBank ⟨1076, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(cIdx hBank ⟨574, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4055,(cIdx hBank ⟨647, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨979, by decide⟩),(cIdx hBank ⟨811, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨995, by decide⟩),(cIdx hBank ⟨1081, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z2398,(R u1 Z1653 1),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3446,(cIdx hBank ⟨1040, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨317, by decide⟩),(cIdx hBank ⟨1061, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨815, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z3875,(R u56 Z2862 56),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z1345 u59 59),Z562,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R Z789 u72 72) u96 96),Z3689,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨1001, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R u115 Z1780 115),(cIdx hBank ⟨431, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨965, by decide⟩),(cIdx hBank ⟨578, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R u115 Z2646 115) u123 123),(cIdx hBank ⟨416, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z569,(cIdx hBank ⟨620, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨161, by decide⟩),(cIdx hBank ⟨285, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨515, by decide⟩),(cIdx hBank ⟨644, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3434,(cIdx hBank ⟨821, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨139, by decide⟩),(cIdx hBank ⟨952, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u56 Z2814 56),(cIdx hBank ⟨692, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨96, by decide⟩),(R u71 Z1991 71),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨159, by decide⟩),(cIdx hBank ⟨878, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3818,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z596,(cIdx hBank ⟨521, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u115 Z1786 115),(cIdx hBank ⟨735, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨408, by decide⟩),(cIdx hBank ⟨1069, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨684, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z4077 u32 32) u96 96),Z4066,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3424,(cIdx hBank ⟨598, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2390,(cIdx hBank ⟨876, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1827,Z2183,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z431,(cIdx hBank ⟨259, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u7 Z1965 7),(cIdx hBank ⟨668, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨311, by decide⟩),(cIdx hBank ⟨1057, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z504,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(cIdx hBank ⟨957, by decide⟩),(R Z3103 u123 123),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨969, by decide⟩),Z3578,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R Z895 u66 66) u114 114),Z2275,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u6 Z1074 6),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z2335,(R u6 Z1915 6),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1695,(cIdx hBank ⟨835, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R (R (R Z3209 u110 110) u122 122) u125 125),(cIdx hBank ⟨1070, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨699, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R (R u115 Z2642 115) u123 123),(R Z1584 u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨88, by decide⟩),(cIdx hBank ⟨629, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z2821,Z952,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨254, by decide⟩),Z1354,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z373 1),(cIdx hBank ⟨386, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z4131,(R Z471 u66 66),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨984, by decide⟩),(cIdx hBank ⟨433, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨931, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R (R Z924 u3 3) u51 51),(cIdx hBank ⟨328, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z3158,(cIdx hBank ⟨357, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(cIdx hBank ⟨417, by decide⟩),(cIdx hBank ⟨1067, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u121 Z1255 121),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z1486,(cIdx hBank ⟨1028, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z1344 u59 59),(cIdx hBank ⟨826, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z1360,(cIdx hBank ⟨909, by decide⟩),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩,⟨Z425,(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z4093 u32 32) u96 96)⟩⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checkedC0 : Good4 f bankC0 := spliceBase (depth:=6) (n:=217) (p:=progC0) (a:=deltaC0) baseGood baseGood readyC0
  have checkedC1 : Good4 f bankC1 := spliceBase (depth:=6) (n:=217) (p:=progC1) (a:=deltaC1) baseGood checkedC0 readyC1
  have checkedC2 : Good4 f bankC2 := spliceBase (depth:=6) (n:=217) (p:=progC2) (a:=deltaC2) baseGood checkedC1 readyC2
  have checkedC3 : Good4 f bankC3 := spliceBase (depth:=6) (n:=217) (p:=progC3) (a:=deltaC3) baseGood checkedC2 readyC3
  have checkedC4 : Good4 f bankC4 := spliceBase (depth:=6) (n:=217) (p:=progC4) (a:=deltaC4) baseGood checkedC3 readyC4
  exact refute (finish_target 6 217 checkedC4 progC5 readyC5)
