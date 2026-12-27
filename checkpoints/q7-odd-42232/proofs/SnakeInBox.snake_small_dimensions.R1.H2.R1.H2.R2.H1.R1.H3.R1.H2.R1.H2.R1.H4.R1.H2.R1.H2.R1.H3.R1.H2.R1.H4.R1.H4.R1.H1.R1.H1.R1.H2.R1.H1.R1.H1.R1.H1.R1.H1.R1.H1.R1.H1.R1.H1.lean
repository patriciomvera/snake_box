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
private def s2451806 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (lf 129204361732267) (lf 1477224663142154308) (lf 68726792478765)) (node (node (lf 954862087519248530) (lf 116560447045686) (lf 954862087519248530) (lf 954862087519248530)) (lf 3557187603) (lf 7449731147) (lf 1711436585126035516)) (node (lf 981886983952629915) (lf 101717107875993) (lf 136903762043093) (lf 3162391)) (node (lf 15235113123) (lf 69823216672815) (lf 52232909938767) (lf 3162443))) (node (node (node (lf 368669) (lf 3539325) (lf 368669) (lf 368669)) (lf 7315267629) (lf 128107132035209) (lf 7449960527)) (node (node (lf 118208171548823) (lf 138550948364346) (lf 118208171548823) (lf 118208171548823)) (lf 31339638579237) (lf 6510223437) (lf 17181958382)) (node (lf 12684861595) (lf 34638576115739) (lf 136904298930329) (lf 3227941)) (node (lf 94569275629730) (lf 1144019320927797406) (lf 141302345441489) (lf 3359063))) (node (node (node (lf 1812127763) (lf 123155503644696) (lf 1812127763) (lf 1812127763)) (lf 3288719403) (lf 129206509478091) (lf 7449976913)) (node (node (lf 10330428900450345582600) (lf 136352864600136) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 846776247694688404) (lf 6107586579) (lf 3195139)) (node (lf 10805829783) (lf 855787295844221082) (lf 1794202) (lf 3424565)) (node (lf 95668787273890) (lf 4899512387) (lf 24025546790) (lf 3375457))) (node (node (node (lf 29139004497941) (lf 139649252048936) (lf 29139004497941) (lf 29139004497941)) (lf 12819226791) (lf 6241755205) (lf 25233924152)) (node (node (lf 50031738740763) (lf 123159932829786) (lf 50031738740763) (lf 50031738740763)) (lf 855784546461073558) (lf 14295793812) (lf 3195149)) (node (lf 123156108132504) (lf 139100906021045) (lf 68725987057741) (lf 3277117)) (node (lf 128104447402121) (lf 47834058006599) (lf 130307900137643) (lf 3359083)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (lf 102816082649251) (lf 114912455614661) (lf 8389501005)) (node (node (lf 30238650343447) (lf 128655075131446) (lf 30238650343447) (lf 30238650343447)) (lf 3959840803) (lf 14027448523) (lf 17181941948)) (node (lf 2214830107) (lf 136901614280873) (lf 123709622509721) (lf 3522841)) (node (lf 2751766563) (lf 11732696719070564040734) (lf 69825364451359) (lf 3342667))) (node (node (node (lf 1417373) (lf 3441023) (lf 1417373) (lf 1417373)) (lf 11879686315) (lf 8560262138234951729288) (lf 8523735119)) (node (node (lf 118209782145171) (lf 1753174) (lf 118209782145171) (lf 118209782145171)) (lf 11363464596172608782372) (lf 123709085556937) (lf 141304359002361)) (node (lf 846764701413228692) (lf 11584834533905444192282) (lf 9150593986187843141784) (lf 3424553)) (node (lf 1368103) (lf 5033746499) (lf 140752589619360) (lf 3490135))) (node (node (node (lf 10134659219) (lf 139648178307096) (lf 10134659219) (lf 10134659219)) (lf 3154468903) (lf 120410416439491) (lf 1657385143260282928)) (node (node (lf 88520954912905) (lf 119860995244116) (lf 88520954912905) (lf 88520954912905)) (lf 34638307680295) (lf 51132995624981) (lf 3350935)) (node (lf 12819095703) (lf 1548349) (lf 53332555817045) (lf 3359031)) (node (lf 1384489) (lf 5167980613) (lf 16644907176) (lf 3514795))) (node (node (node (lf 10182981046451145187346) (lf 109963242962996) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1450033) (lf 13758980293) (lf 136904835801273)) (node (node (lf 10404369013426501156891) (lf 139652607492186) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 66524279136309) (lf 52232641372183) (lf 3326221)) (node (lf 2885984291) (lf 139100905971869) (lf 105180088500219139439820828) (lf 3547567)) (node (lf 8560081976655523119240) (lf 5839118407) (lf 129207851638955) (lf 3285391)))) (node (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (lf 837765199746654370) (lf 119310502125705) (lf 139104127639725)) (node (node (lf 47830836371475) (lf 1523770) (lf 47830836371475) (lf 47830836371475)) (lf 12148170915) (lf 16040714443) (lf 2089087)) (node (lf 4093911069) (lf 1116994424628740264) (lf 123709622493385) (lf 3277083)) (node (lf 3020234789) (lf 140200551866543) (lf 1843297) (lf 3342673))) (node (node (node (lf 148439304618014) (lf 98966247473176) (lf 148439304618014) (lf 148439304618014)) (lf 11879686309) (lf 58829979623499) (lf 8523735119)) (node (node (lf 963870386017198226) (lf 2031736) (lf 963870386017198226) (lf 963870386017198226)) (lf 11363464596172608667668) (lf 5839167571) (lf 1157564759124410592)) (node (lf 4228128799) (lf 103916399648939) (lf 52233044189259) (lf 3195179)) (node (lf 3154436131) (lf 13624713411) (lf 128658095751330) (lf 3440987))) (node (node (node (lf 12013723795) (lf 1376296) (lf 12013723795) (lf 12013723795)) (lf 7449468967) (lf 981897982156300482) (lf 24830951474)) (node (node (lf 7969822190145161576596) (lf 138552693194836) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11437233557518980268054) (lf 1531274456545771540) (lf 3514795)) (node (lf 53328528777241) (lf 68723570860077) (lf 51133398294605) (lf 3506487)) (node (lf 31339370061833) (lf 117111478853827) (lf 1630363545496281130) (lf 3457381))) (node (node (node (lf 117108525670547) (lf 123157382692916) (lf 117108525670547) (lf 117108525670547)) (lf 97318524526761) (lf 15906480325) (lf 136904768684216)) (node (node (lf 120407060603027) (lf 139653010145376) (lf 120407060603027) (lf 120407060603027)) (lf 31339638497305) (lf 1540282755446259734) (lf 3260687)) (node (lf 11208532131) (lf 1135011022429847708) (lf 53332690034767) (lf 3211591)) (node (lf 1400875) (lf 118211393167559) (lf 1062978719843958954) (lf 3457393)))) (node (node (node (node (lf 110512261243017) (lf 3416479) (lf 110512261243017) (lf 110512261243017)) (lf 3020251173) (lf 128107668906181) (lf 138554371571884)) (node (node (lf 10256777031044749778962) (lf 119859250413626) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 12282388627) (lf 53331750412361) (lf 210015244501054)) (node (lf 6241624093) (lf 1531963) (lf 119311307448473) (lf 3211553)) (node (lf 95119098552483) (lf 860289795624386718) (lf 1585320401457348640) (lf 3424597))) (node (node (node (lf 13825851550) (lf 109961363914776) (lf 13825851550) (lf 13825851550)) (lf 15906218149) (lf 12175328513094859710530) (lf 139654017663182)) (node (node (lf 18143619768341) (lf 117661166649416) (lf 18143619768341) (lf 18143619768341)) (lf 103915996881045) (lf 6107619411) (lf 141304291852512)) (node (lf 4228112407) (lf 105015911276699) (lf 12765570287955625000986) (lf 3309873)) (node (lf 96218610196643) (lf 15235375299) (lf 23891312676) (lf 3342685))) (node (node (node (lf 29138736029715) (lf 119858042454056) (lf 29138736029715) (lf 29138736029715)) (lf 12819243183) (lf 5436448843) (lf 3080313)) (node (node (lf 1269787) (lf 128657222615126) (lf 1269787) (lf 1269787)) (lf 855785096552530086) (lf 14497259716) (lf 3211529)) (node (lf 123705863954585) (lf 11658617006051033448476) (lf 68725718605853) (lf 3391803)) (node (lf 92919941079177) (lf 116561924366530) (lf 131407546245323) (lf 3424615))) (node (node (node (lf 117110136316053) (lf 139650057355316) (lf 117110136316053) (lf 117110136316053)) (lf 1466419) (lf 5436465223) (lf 208915598770236)) (node (node (lf 120409073901723) (lf 138555109113976) (lf 120409073901723) (lf 120409073901723)) (lf 11511308765289750265880) (lf 118761685827734) (lf 3522835)) (node (lf 11476983971) (lf 34638576148511) (lf 69825498701911) (lf 3408201)) (node (lf 58827831861283) (lf 117661570236615) (lf 8389501035) (lf 3424627))))) (node (node (node (node (node (lf 548899) (lf 3375481) (lf 548899) (lf 548899)) (lf 102815948431523) (lf 1477220814650114056) (lf 1024109)) (node (node (lf 1237015) (lf 117659958689846) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 6375989319) (lf 141304224653501)) (node (lf 981886983818403986) (lf 136901614297257) (lf 119311441764505) (lf 3227927)) (node (lf 8338730055520019054755) (lf 69823216672799) (lf 69825364451415) (lf 3195211))) (node (node (node (lf 630813) (lf 3359103) (lf 630813) (lf 630813)) (lf 4094009381) (lf 8560262142083443769540) (lf 1040495)) (node (node (lf 118209782161559) (lf 139650460008506) (lf 118209782161559) (lf 118209782161559)) (lf 31339638579221) (lf 6510223433) (lf 140754603065534)) (node (lf 10805813397) (lf 11584834534455804051498) (lf 136903761928345) (lf 3211559)) (node (lf 98967322140834) (lf 1597507) (lf 141302345441441) (lf 3408215))) (node (node (node (lf 5570224147) (lf 128653061865496) (lf 5570224147) (lf 5570224147)) (lf 3288719399) (lf 120410282221763) (lf 7449976881)) (node (node (lf 101715094462613) (lf 138551887888456) (lf 101715094462613) (lf 101715094462613)) (lf 846777897163456660) (lf 102157552558725185994768402) (lf 3219847)) (node (lf 12819112095) (lf 855787295844155546) (lf 14698496154) (lf 3473717)) (node (lf 100066833784994) (lf 46734412128323) (lf 196819963920422) (lf 3408225))) (node (node (node (lf 46731190542357) (lf 100067638165556) (lf 46731190542357) (lf 46731190542357)) (lf 16040452263) (lf 7315497029) (lf 141303956185305)) (node (node (lf 50031738707987) (lf 128657491050586) (lf 50031738707987) (lf 50031738707987)) (lf 1515577) (lf 118761551593620) (lf 3244301)) (node (lf 123156108116120) (lf 139100906021037) (lf 68725987057693) (lf 3277119)) (node (lf 128104447385737) (lf 5302198343) (lf 131407411962059) (lf 3391851)))) (node (node (node (node (lf 1597603) (lf 3473785) (lf 1597603) (lf 1597603)) (lf 129204361715875) (lf 128106595147973) (lf 8389501005)) (node (node (lf 47830836387863) (lf 136351656640566) (lf 47830836387863) (lf 47830836387863)) (lf 3959840787) (lf 14027448519) (lf 140754468831420)) (node (lf 1946378261) (lf 136901614280857) (lf 136903762043081) (lf 3162395)) (node (lf 3020202019) (lf 105015911309487) (lf 69825364418639) (lf 3178833))) (node (node (node (lf 1679517) (lf 3473791) (lf 1679517) (lf 1679517)) (lf 11611234469) (lf 8560262142083443769480) (lf 8523735087)) (node (node (lf 118209782210711) (lf 1785946) (lf 118209782210711) (lf 118209782210711)) (lf 11363464596172608782356) (lf 114912791199944) (lf 141304359002337)) (node (lf 1302559) (lf 105016045559987) (lf 9150593986187708924056) (lf 3457321)) (node (lf 2751782947) (lf 5570617411) (lf 140752589553824) (lf 3539287))) (node (node (node (lf 10403094675) (lf 98967321215016) (lf 10403094675) (lf 10403094675)) (lf 4228243499) (lf 129206509461699) (lf 202317522141232)) (node (node (lf 101715631349909) (lf 123159530176596) (lf 101715631349909) (lf 101715631349909)) (lf 30239992635415) (lf 46734814781461) (lf 3416479)) (node (lf 855771900802187414) (lf 33539064504365) (lf 53332555817037) (lf 3408183)) (node (lf 26940786663461) (lf 5704851525) (lf 15638003880) (lf 3375461))) (node (node (node (lf 99516071190675) (lf 116560312827956) (lf 99516071190675) (lf 99516071190675)) (lf 3288719401) (lf 15906480331) (lf 140754200363224)) (node (node (lf 102815008792731) (lf 128657893703776) (lf 102815008792731) (lf 102815008792731)) (lf 31339772715033) (lf 1540282755446358086) (lf 3162383)) (node (lf 3422855203) (lf 851282596235411612) (lf 105181121531399715726917660) (lf 3490115)) (node (lf 8560118005452542083208) (lf 12027664488512367419458) (lf 1071986469458690250) (lf 3375473)))) (node (node (node (node (lf 145138219417609) (lf 3219847) (lf 145138219417609) (lf 145138219417609)) (lf 1053937981860438178) (lf 128106595147913) (lf 138554371817676)) (node (node (lf 47832446984211) (lf 109963645616186) (lf 47832446984211) (lf 47832446984211)) (lf 12148170899) (lf 16040714439) (lf 69826438225983)) (node (lf 6241394717) (lf 1116994424628740248) (lf 136904298930389) (lf 3440925)) (node (lf 3557105701) (lf 140200551866527) (lf 53332690051153) (lf 3195219))) (node (node (node (lf 1433759) (lf 100065759117336) (lf 1433759) (lf 1433759)) (lf 12685025453) (lf 58829979639883) (lf 8523735087)) (node (node (lf 963870386419859607) (lf 2064508) (lf 963870386419859607) (lf 963870386419859607)) (lf 101716973740181) (lf 6107603027) (lf 141304291885304)) (node (lf 6375612447) (lf 103916399648923) (lf 51133398278219) (lf 3244331)) (node (lf 3691307043) (lf 15235326147) (lf 7315431461) (lf 3490139))) (node (node (node (lf 12013756563) (lf 109962437656616) (lf 12013756563) (lf 12013756563)) (lf 7449600047) (lf 1053955576194228418) (lf 1859763)) (node (node (lf 7969822186296669536392) (lf 139652204838996) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11437260579116744491030) (lf 1531270608053633044) (lf 3547567)) (node (lf 1297054836638056472) (lf 68723570860061) (lf 68725718605909) (lf 3522871)) (node (lf 10920724719606218145828) (lf 117111747289283) (lf 13355938164705535279146) (lf 3539301))) (node (node (node (lf 117110136283283) (lf 128654940913716) (lf 117110136283283) (lf 117110136283283)) (lf 11879694508) (lf 1062963875027697860) (lf 1153058409375531192)) (node (node (lf 120409073885339) (lf 136355146301546) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119913) (lf 14497276102) (lf 3293455)) (node (lf 11476967587) (lf 1135011022027194524) (lf 69825498701915) (lf 3227975)) (node (lf 32438747504683) (lf 118211393151171) (lf 1071985919098699946) (lf 3482023)))) (node (node (node (node (lf 11275534473) (lf 3441021) (lf 11275534473) (lf 11275534473)) (lf 7315234859) (lf 119310502109321) (lf 1957999)) (node (node (lf 100615582834835) (lf 123157785346106) (lf 100615582834835) (lf 100615582834835)) (lf 12550824099) (lf 6510223439) (lf 1720444884026638398)) (node (lf 85837127663781805736280084) (lf 34638710399019) (lf 136903762026649) (lf 3277089)) (node (lf 99517145063587) (lf 1144019321196298414) (lf 12986944728738600452128) (lf 3473749))) (node (node (node (lf 1204243) (lf 116558433779736) (lf 1204243) (lf 1204243)) (lf 15906349229) (lf 12175328519692063703115) (lf 139654017663150)) (node (node (lf 13745439023113) (lf 119860189937736) (lf 13745439023113) (lf 13745439023113)) (lf 846777897163571364) (lf 5839151171) (lf 141304157634784)) (node (lf 6375596055) (lf 105015911211163) (lf 12765570287955624935450) (lf 3326257)) (node (lf 100616656707747) (lf 1017924579749298371) (lf 195720318058532) (lf 3277151))) (node (node (node (lf 46730922074131) (lf 123156577386536) (lf 46730922074131) (lf 46730922074131)) (lf 11745452199) (lf 5167996997) (lf 25233924152)) (node (node (lf 50029859676187) (lf 136353804124246) (lf 50029859676187) (lf 50029859676187)) (lf 855785096552530070) (lf 118761551593620) (lf 3227913)) (node (lf 123705863938201) (lf 11658900734477227884572) (lf 53332555767885) (lf 3440955)) (node (lf 128104447402149) (lf 1630279) (lf 131407546245291) (lf 3457383))) (node (node (node (lf 117110136348821) (lf 102266795671606) (lf 117110136348821) (lf 117110136348821)) (lf 3691421747) (lf 6376005711) (lf 208915598639164)) (node (node (lf 120409073868947) (lf 139654620758136) (lf 120409073868947) (lf 120409073868947)) (lf 101717107974313) (lf 14430027926) (lf 3195157)) (node (lf 12013854883) (lf 69823216705591) (lf 53332690001951) (lf 3424585)) (node (lf 10994520702001000833058) (lf 117661570228418) (lf 8389501035) (lf 3473779))))) (node (node (node (node (node (lf 141841429446674) (lf 3408249) (lf 141841429446674) (lf 141841429446674)) (lf 129204227498147) (lf 1477224663142154248) (lf 893005)) (node (node (lf 30238247673875) (lf 119858981978166) (lf 30238247673875) (lf 30238247673875)) (lf 3691405347) (lf 7449731143) (lf 17181941996)) (node (lf 981886983952621714) (lf 136901614297241) (lf 123709622509769) (lf 3277079)) (node (lf 1351717) (lf 11732412989545260630046) (lf 52232909938719) (lf 3244363))) (node (node (node (lf 630829) (lf 3383707) (lf 630829) (lf 630829)) (lf 7315234853) (lf 7969930299079227113608) (lf 909391)) (node (node (lf 100615985488019) (lf 1638472) (lf 100615985488019) (lf 100615985488019)) (lf 33538661834789) (lf 12396644407632502292552) (lf 17181958334)) (node (lf 12684894365) (lf 11584834534455804051482) (lf 8265118743802991411352) (lf 3309863)) (node (lf 98967590576290) (lf 4765294659) (lf 140752589619408) (lf 3424599))) (node (node (node (lf 3422773267) (lf 136349643374616) (lf 3422773267) (lf 3422773267)) (lf 4228259887) (lf 129206375243971) (lf 202317522370640)) (node (node (lf 119307280507029) (lf 139651399532616) (lf 119307280507029) (lf 119307280507029)) (lf 1499191) (lf 1744981) (lf 3227907)) (node (lf 10671579287) (lf 846779546229620890) (lf 14698496154) (lf 3506485)) (node (lf 100067236446375) (lf 5704818755) (lf 136904835670185) (lf 3440993))) (node (node (node (lf 46732801155093) (lf 102266661453876) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 7315628109) (lf 141303956185273)) (node (node (lf 10404224882845128286226) (lf 136354072559706) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772813353) (lf 1761367) (lf 3260685)) (node (lf 1335331) (lf 139100906021021) (lf 68725718556749) (lf 3309887)) (node (lf 6789194545579406164104) (lf 5839069255) (lf 131407411962027) (lf 3441003)))) (node (node (node (node (lf 13020446866) (lf 3506553) (lf 13020446866) (lf 13020446866)) (lf 129205167055019) (lf 110514274869385) (lf 8389500973)) (node (node (lf 47832447000599) (lf 138550679928886) (lf 47832447000599) (lf 47832447000599)) (lf 12282405043) (lf 16040730831) (lf 16980476092)) (node (lf 6241361947) (lf 136901614182553) (lf 119311441666201) (lf 3195163)) (node (lf 3557072931) (lf 105015911309471) (lf 69825364418591) (lf 3211601))) (node (node (node (lf 1679533) (lf 3506559) (lf 1679533) (lf 1679533)) (lf 12684992683) (lf 8560262142083443753096) (lf 8523735147)) (node (node (lf 819742003801809042) (lf 1835104) (lf 819742003801809042) (lf 819742003801809042)) (lf 11363446580124630417428) (lf 123159329751244) (lf 141304358969569)) (node (lf 2214846491) (lf 105016045559979) (lf 1794139) (lf 3522857)) (node (lf 3154452519) (lf 11880072519325024026691) (lf 15772442819) (lf 3359067))) (node (node (node (lf 12013707411) (lf 100066832859176) (lf 12013707411) (lf 12013707411)) (lf 7449468971) (lf 129207314800843) (lf 202317387923504)) (node (node (lf 101715094446217) (lf 128657088397396) (lf 101715094446217) (lf 101715094446217)) (lf 11437260579666835947558) (lf 51132995510293) (lf 3449251)) (node (lf 1318945) (lf 33539064504349) (lf 68725987057755) (lf 3424567)) (node (lf 31339370061863) (lf 5704884293) (lf 1925227) (lf 3391845))) (node (node (node (lf 117108257235091) (lf 117659824472116) (lf 117108257235091) (lf 117108257235091)) (lf 3288703017) (lf 14027432133) (lf 140754200363192)) (node (node (lf 120407194837147) (lf 136354475212896) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136297) (lf 1540282755446358038) (lf 3211535)) (node (lf 2886000675) (lf 1135011022429913260) (lf 105181121517887267174711324) (lf 3178821)) (node (lf 8560118009301034123400) (lf 113812943986883) (lf 1071986469458690218) (lf 3408241)))) (node (node (node (node (lf 145140366901257) (lf 3375485) (lf 145140366901257) (lf 145140366901257)) (lf 1417261) (lf 128107132035269) (lf 138554371817644)) (node (node (lf 47832447049751) (lf 116560715481146) (lf 47832447049751) (lf 47832447049751)) (lf 12550856883) (lf 1071971074416656582) (lf 210015244632158)) (node (lf 4093878293) (lf 1116994424628641944) (lf 123709622493337) (lf 3490077)) (node (lf 3557138469) (lf 140200551833775) (lf 53332689952801) (lf 3375445))) (node (node (node (lf 1695903) (lf 102264782405656) (lf 1695903) (lf 1695903)) (lf 15906250925) (lf 58829979607107) (lf 140203773485263)) (node (node (lf 963870386419851410) (lf 2080894) (lf 963870386419851410) (lf 963870386419851410)) (lf 103915996995733) (lf 5704933443) (lf 1157564759124410592)) (node (lf 2080595991) (lf 103916399583387) (lf 50033349713947) (lf 3178801)) (node (lf 3691372583) (lf 13624729795) (lf 23891640388) (lf 3195229))) (node (node (node (lf 801725406134829203) (lf 116559507521576) (lf 801725406134829203) (lf 801725406134829203)) (lf 11879702699) (lf 1053962173398221003) (lf 1851570)) (node (node (lf 7969822190145161576584) (lf 119861129461846) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015642841239) (lf 1531274456545656852) (lf 3383707)) (node (lf 1297089471455674396) (lf 68723570810925) (lf 51133398294557) (lf 3178809)) (node (lf 10920724715757726105608) (lf 117111747322053) (lf 1630362445917274154) (lf 3359079))) (node (node (node (lf 99516339658901) (lf 136351522422836) (lf 99516339658901) (lf 99516339658901)) (lf 11879694504) (lf 1695823) (lf 2072701)) (node (node (lf 102815008776339) (lf 138554169589866) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119897) (lf 14497276054) (lf 3326223)) (node (lf 12013838499) (lf 1564735) (lf 53332690034719) (lf 3342663)) (node (lf 58827831877675) (lf 113263121064130) (lf 1941613) (lf 3359091)))) (node (node (node (node (lf 13423018121) (lf 3473789) (lf 13423018121) (lf 13423018121)) (lf 3288703013) (lf 128106595131529) (lf 909419)) (node (node (lf 118207768879251) (lf 128655343566906) (lf 118207768879251) (lf 118207768879251)) (lf 12550824083) (lf 53331750395977) (lf 1720444884026638398)) (node (lf 10805813403) (lf 34638710399003) (lf 136904298930377) (lf 3178789)) (node (lf 99517413499043) (lf 1144019321196298398) (lf 1585320401457250336) (lf 3490133))) (node (node (node (lf 1543675923) (lf 117657945423896) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488486564) (lf 113813212455107) (lf 131407344681134)) (node (node (lf 10330428896601853558792) (lf 123158724870216) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 846777897163571348) (lf 5839151123) (lf 3162371)) (node (lf 6375858207) (lf 102816351084699) (lf 12765570287405265141786) (lf 3375413)) (node (lf 100617059377319) (lf 1613893) (lf 24025874502) (lf 3318163))) (node (node (node (lf 46731190509587) (lf 136350717116456) (lf 46731190509587) (lf 46731190509587)) (lf 12819226795) (lf 5436448837) (lf 25233924152)) (node (node (lf 32437539397651) (lf 138552827412566) (lf 32437539397651) (lf 32437539397651)) (lf 828762948696850582) (lf 14497259668) (lf 3326217)) (node (lf 88521290514584) (lf 103916399665325) (lf 68725987057749) (lf 3522875)) (node (lf 101716705222823) (lf 47833655337027) (lf 130307900334283) (lf 3506535))) (node (node (node (lf 810733705035423890) (lf 1490998) (lf 810733705035423890) (lf 810733705035423890)) (lf 3959857203) (lf 7449747535) (lf 1711436585126035516)) (node (node (lf 837756402579759250) (lf 139654889193596) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107974297) (lf 123709622509781) (lf 3227925)) (node (lf 15235080355) (lf 69823216705583) (lf 69825498701903) (lf 3457353)) (node (lf 10994736874783114616866) (lf 1646665) (lf 7315742797) (lf 3506547))))) (node (node (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (lf 129205167038635) (lf 1477224663142137864) (lf 892973)) (node (node (lf 47830433718291) (lf 123157516910646) (lf 47830433718291) (lf 47830433718291)) (lf 3691405331) (lf 7449862223) (lf 140754468831420)) (node (lf 1286173) (lf 101716973658265) (lf 136904298930391) (lf 3490073)) (node (lf 29139809902627) (lf 11732696719070832476190) (lf 69825364451407) (lf 3293515))) (node (node (node (lf 147339658756124) (lf 3408255) (lf 147339658756124) (lf 147339658756124)) (lf 7315365933) (lf 8560226109437932765320) (lf 909359)) (node (node (lf 118208171532435) (lf 1736788) (lf 118208171532435) (lf 118208171532435)) (lf 29140480991253) (lf 123709085573321) (lf 17114710206)) (node (lf 12684861589) (lf 11584825526706189451290) (lf 9150593986187843240088) (lf 3408169)) (node (lf 98967590600869) (lf 5033730115) (lf 123709555343520) (lf 3473751))) (node (node (node (lf 82814444134824463330082835) (lf 138548666662936) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449485359) (lf 129207314784459) (lf 202317522370608)) (node (node (lf 101715094462601) (lf 117661971955796) (lf 101715094462601) (lf 101715094462601)) (lf 31339772796951) (lf 51132995625029) (lf 3326211)) (node (lf 12819095707) (lf 855786745484361882) (lf 14698496154) (lf 3522869)) (node (lf 100067236438178) (lf 46734412161093) (lf 16644907208) (lf 3490145))) (node (node (node (lf 46732801187861) (lf 1474612) (lf 46732801187861) (lf 46732801187861)) (lf 8781505959783715651750) (lf 14027432139) (lf 141303956054201)) (node (node (lf 10404368998033204142098) (lf 138553095848026) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772813337) (lf 52232641470535) (lf 3293453)) (node (lf 2617548835) (lf 139100905971885) (lf 68725718556701) (lf 3350935)) (node (lf 8560118009301034123428) (lf 5839052867) (lf 131407411765419) (lf 3457387)))) (node (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (lf 129205167022243) (lf 128107668906183) (lf 139104127639757)) (node (node (lf 30238650327059) (lf 139650191573046) (lf 30238650327059) (lf 30238650327059)) (lf 12550840499) (lf 13893198023) (lf 140754468831420)) (node (lf 2214830101) (lf 833265998702641304) (lf 136903762043033) (lf 3244315)) (node (lf 29140078370853) (lf 140200551866551) (lf 105784551419033653416149022) (lf 3244369))) (node (node (node (lf 13691617436) (lf 92369177608216) (lf 13691617436) (lf 13691617436)) (lf 15906218155) (lf 1663051) (lf 7449960527)) (node (node (lf 963857191877664914) (lf 1917034) (lf 963857191877664914) (lf 963857191877664914)) (lf 11363464594523139899412) (lf 123159329734856) (lf 141304224751841)) (node (lf 2214846487) (lf 105016045559963) (lf 52233044189267) (lf 3162411)) (node (lf 3691323431) (lf 13356277955) (lf 15772442787) (lf 3391835))) (node (node (node (lf 10403111059) (lf 102265856147496) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 129207314768067) (lf 679987)) (node (node (lf 6789122479188201341064) (lf 136353669906516) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11437260579666835947542) (lf 1531274456545771588) (lf 3482023)) (node (lf 53328528793625) (lf 68723570860085) (lf 53332555816989) (lf 3473719)) (node (lf 31339370061861) (lf 11953868503918762827842) (lf 1630363545496281162) (lf 3424613))) (node (node (node (lf 99516339626131) (lf 119858847760436) (lf 99516339626131) (lf 99516339626131)) (lf 1369121227842879528) (lf 15906513101) (lf 140754200232120)) (node (node (lf 102814874558611) (lf 138553498501216) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136281) (lf 1540278906820018198) (lf 3244303)) (node (lf 3422871587) (lf 1135011022429913244) (lf 53332690034775) (lf 3342661)) (node (lf 8560118009301034107016) (lf 118210990497987) (lf 1071986469458493610) (lf 3441009)))) (node (node (node (node (lf 145140367032329) (lf 3391869) (lf 145140367032329) (lf 145140367032329)) (lf 3288703019) (lf 114912455598217) (lf 130307833036972)) (node (node (lf 10256632915856673923090) (lf 117660227125306) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 12282388643) (lf 1712209) (lf 210015244632126)) (node (lf 6241361941) (lf 1116994424494424216) (lf 136903762026697) (lf 3178785)) (node (lf 10773132750418941878306) (lf 140200551833759) (lf 1585320401457348688) (lf 3391829))) (node (node (node (lf 1695919) (lf 1245208) (lf 1695919) (lf 1695919)) (lf 12684992677) (lf 12175256455500821782594) (lf 140203773485231)) (node (node (lf 1253401) (lf 116561655005256) (lf 1253401) (lf 1253401)) (lf 103916265447573) (lf 5704933395) (lf 141304291885280)) (node (lf 4228112411) (lf 105015911276715) (lf 12765570287955625001034) (lf 3211569)) (node (lf 10846928735012546469922) (lf 15235342531) (lf 23891640356) (lf 3277149))) (node (node (node (lf 1220629) (lf 117659019165736) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 1679437) (lf 2039929)) (node (node (lf 7969822190145161560200) (lf 123159664394326) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015642742935) (lf 119311307415701) (lf 3178761)) (node (lf 88521357631641) (lf 68723570810909) (lf 68725718605901) (lf 3359035)) (node (lf 10920724719606218129416) (lf 112163609419970) (lf 131407546245347) (lf 3408231))) (node (node (node (lf 117108525703317) (lf 138550545711156) (lf 117108525703317) (lf 117108525703317)) (lf 11879678120) (lf 5436465227) (lf 208915598770268)) (node (node (lf 120407194820755) (lf 139653681234026) (lf 120407194820755) (lf 120407194820755)) (lf 66524279021593) (lf 118761685827734) (lf 3391763)) (node (lf 15235063971) (lf 34638576148527) (lf 53332690001999) (lf 3375433)) (node (lf 58827831894059) (lf 117661167575234) (lf 893035) (lf 3391859)))) (node (node (node (node (lf 13423149193) (lf 3506557) (lf 13423149193) (lf 13423149193)) (lf 4094042157) (lf 128107668971721) (lf 8523735147)) (node (node (lf 100615985504407) (lf 136351925076026) (lf 100615985504407) (lf 100615985504407)) (lf 1482805) (lf 5436448841) (lf 141304358887615)) (node (lf 10537361557) (lf 34638576115755) (lf 123709622395033) (lf 3195173)) (node (lf 99517413531813) (lf 1144019321196232862) (lf 1585320401323032608) (lf 3539285))) (node (node (node (lf 1812111379) (lf 119856968712216) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 120410416455883) (lf 139654017433774)) (node (node (lf 10330428900450345598984) (lf 128656283091016) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 828761849185206420) (lf 6107586627) (lf 3187075)) (node (lf 10805829787) (lf 855787295844221098) (lf 1794250) (lf 3391797)) (node (lf 100617059360931) (lf 46734143692867) (lf 24025874470) (lf 3342687))) (node (node (node (lf 46732801122323) (lf 138549740404776) (lf 46732801122323) (lf 46732801122323)) (lf 16040452267) (lf 6241787981) (lf 25233924152)) (node (node (lf 50031738724379) (lf 139652339056726) (lf 50031738724379) (lf 50031738724379)) (lf 855785096552431766) (lf 118761551593620) (lf 3178765)) (node (lf 123156108132508) (lf 103916399665309) (lf 53332555767837) (lf 3178813)) (node (lf 128105521160359) (lf 4899528771) (lf 130307900334251) (lf 3539303))) (node (node (node (lf 954848893111279762) (lf 109963377180726) (lf 954848893111279762) (lf 954848893111279762)) (lf 3557187619) (lf 5302214727) (lf 1711436585126035516)) (node (lf 981871590655615122) (lf 136901614297269) (lf 119311441764553) (lf 3277077)) (node (lf 12013887651) (lf 69823216705567) (lf 69825498701855) (lf 3490121)) (node (lf 102816082665643) (lf 44535120453701) (lf 7315742765) (lf 3539315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x219a47fc11f005d 0x240e43e890185d2 0x137a482c2e30576 0xec42f5490780f2) (w 0x209440149098766 0x242e328865b0fea 0x19dc486c6cd1035 0x24463768030921f)) (q (w 0xc436088130dd9 0x6cc0da8913800a 0x245e1e588bc922b 0x14fa48cc37b0d2d) (w 0x183c017491b889a 0x1f542de491d8c22 0x1e04408878a923f 0x1b5440186589243))) (q (q (w 0x1d22492c7a11247 0x249e4018749904a 0x1b7a494c65f059a 0x24ae01386bd1022) (w 0x24be033892d800a 0x16fa35ec6bd0009 0x1b0c37049318c3a 0x1bb4370c0270d87)) (q (w 0x8ec235802e9267 0x247249ac5ed0be6 0x654495493786ca 0x1b5448f492b800a) (w 0x24e636a8794923f 0x1e8248bc9171195 0x6bc16649399272 0x24f604682ce9277)))) (q (q (q (w 0x16d449fc6cf0fa1 0x15024a1c80b1283 0xe4c353494581f6 0x252602b84d0928f) (w 0x1d3c4a5c7f30fb5 0x25404989148e9f 0x253e40c8804929b 0xef42dc49518f9a)) (q (w 0xe4c1c8803892a7 0xcce199854092ab 0xba4abc46b0d09 0xe24acc46b045e) (w 0x20943f0495b84ca 0x173a4aec8150fc3 0x17dc2e8495f8bf6 0x258e249895a92c3))) (q (q (w 0x13d24b2c24103f5 0x12cc32849678a02 0x25ae1e585b892d3 0x1cf44b6c8250fa9) (w 0xb940d782ad0b82 0xd3c154496f84f6 0xbfc16e497184fa 0x253c39f4973851a)) (q (w 0x13aa4bac65f129f 0x160625c858107d2 0x20a23b9c8010ee5 0x25e63d289779012) (w 0xfa427584870b79 0x1dfe368877e92f7 0xc8c3abc6d50ead 0x25fe1f185bc92fb))))) (q (q (q (q (w 0x260640388090fdd 0x260e2de896d1005 0x200c4c2c8251045 0x188c3308697130f) (w 0x1d0e49f87429313 0x1e5a4c5c3090ce1 0x263e3bc898d9032 0x1e743a2c7c90e89)) (q (w 0x1e6a4c9c2ad1323 0x134c3e8c7d10fe6 0x1b46368879c932b 0xbec16e499789a6) (w 0x261c32e4999851a 0x1d1e36987469337 0x13f427a499d855a 0x26862b98698933f))) (q (q (w 0x19ba4d1c6cb0fad 0x140433849a58a02 0x26a640c8816934f 0xf4c26c49ab900a) (w 0x26be2268546935b 0x194439e88250fe9 0x1b3e367872a9363 0x1cae14682ff05b5)) (q (w 0x26ce405894b0b7d 0x208c36a87eb0c8d 0x26de1b08340936b 0x1a524dcc6290d29) (w 0x16da4ddc4eb090a 0x204c38649bd8c06 0xc407386ed0e1b 0x26fe14783408ddb)))) (q (q (q (w 0x1a5a4e0c3490d11 0x262a4e1c699090e 0x204438549c58b8a 0x271e36688068e17) (w 0x1a5a4e4c3d509b1 0x1f2438349cb92ee 0x273640c87cc8e0f 0x1cfa4e7c99b0d29)) (q (w 0x1d7c1ad49d19032 0x11f623e86948ebf 0x19ba4e9c57d0b3a 0xf6c2de49d585fe) (w 0x27662a6859893af 0x1f024edc2610071 0x208a4eec695130a 0x278634b89df9246))) (q (q (w 0xd024f1c5790d31 0x16fa4f2c295071e 0x188c2de49e78c46 0x27ae486874093d3) (w 0x1f2a4f6c99512d5 0x202439449ef930a 0x1b4e369872c8e53 0x19da396c0fb068d)) (q (w 0xebc1fa49f18c06 0x27d632784d293e7 0x27de3cb88190f85 0x1bd24fcc4a30b39) (w 0x1efc364c0310d92 0x11f623d847c8deb 0x1efe38088110e2d 0x16f24fdc6030cf1)))))) (q (q (q (q (q (w 0x1fa43b149fd87ca 0xc41c287638de2 0x27fe4b687ca870b 0x1e923d0c8250f41) (w 0x25e427547a59012 0x280e40c87269403 0x19b2502c9851029 0xc2c3374a078616)) (q (w 0x282e4c688049413 0x1662506c37b13c5 0x1fcc3be4a0f8ade 0x28464ef86988efb) (w 0x1b2c509c8050cb1 0x285e2698797142b 0x1cfa50cc9510cb1 0x44060473f9406))) (q (q (w 0xa41b64a0385e2 0x11a41ec436d86de 0x20443c0436f8762 0x10d4218892c8f03) (w 0x14e429b80df01c6 0x133a50dc1f503f2 0x1f461e585b50fa2 0x1f3a50aca15102d)) (q (w 0xf2c50ec5b5121e 0x203436884d0943f 0x288e2fd86769443 0x1af2512c3e509d5) (w 0x26542da46bd8d7e 0x289e1e585b48d7f 0x12c4514c06509a1 0x201e48788069457)))) (q (q (q (w 0x9a487c2f50cb9 0x248c3ea46df8dbe 0x28b603082aa9247 0x1faa517c27b059d) (w 0xf942518645123e 0x28ce04684ee9463 0x1b02499c9330061 0x17dc2da46c19026)) (q (w 0xb344e5874c946b 0x28de14186509397 0x16d251cc5fb0cf1 0x17f62fe8a3b879a) (w 0x249e32f8927059d 0x28f625a84b71259 0x6bc2e04a3f8abe 0x290e2fa868c9483))) (q (q (w 0x16d2522c3bd09c1 0x18b42df4a478792 0x292e251864c9493 0xaea526c4a30c89) (w 0x1f3a527c2ff051a 0x72c323490d921a 0x294e4868a3894a3 0x16da52ac5790d29)) (q (w 0x295e40d86cd0f9e 0x16f252cc61f14a9 0x1f2c2db4a5b8c5a 0x297e41186d514bb) (w 0x2652530c5b10ca9 0x14fa4caca270796 0x1f342db4a6388a6 0x1f3632e88050d96))))) (q (q (q (q (w 0x16da532c4b11215 0x12c42684a679432 0x286650c896a94d3 0x1a82535c30305b9) (w 0x187c34a4a6d8c36 0x29c63d0873c94df 0x165a539c1770ca9 0x133a53ac4a30ade)) (q (w 0xd241544a778962 0x29ee1e584ce94f3 0x13b2538ca710555 0x1e844014a7d811a) (w 0x2a060c982ac94ff 0x1fda541c1930561 0x16c2542c7a31032 0x1942543c0070012))) (q (q (w 0x16fa3fac6d50fea 0x288432f4a898366 0x196a546c0651517 0x20243ec4a8f85d2) (w 0x1d32549c8291523 0x2a56414874d9012 0x16fc4d1c9a30fed 0x165a54bc1af0ca2)) (q (w 0x6bc2df4a998946 0x2a7628586709537 0x29ea54fc5f50b69 0x1f0c3cbc6cb0f2e) (w 0x2a8e41486949543 0x1a52366c7d90d9a 0x277c34a47d98c46 0x2a9e2f28346954b)))) (q (q (q (w 0x1952554c1930b6d 0xef426f4aab950e 0xc4403c8314955b 0x2ac603982c0955f) (w 0x1a1a556c0571559 0x18742de4ab38bea 0x2ade18280d4956b 0x19ec55cc9a90f85)) (q (w 0x188c5524abb8b32 0x2afe403865a957b 0x1faa560ca050d29 0x19144118ac3904a) (w 0x196c30188069047 0x1b2c40b8676900f 0x1b5440a86768d97 0x1e843e046d58faa))) (q (q (w 0x2b161a7867a902f 0xb3a563c3310be1 0x25742e84ac98106 0x2b2e1de85b492bb) (w 0x1f243e34acd89be 0x1a6454a82ce8f8f 0x1952567c37b0506 0x1c6c0a94ad1851a)) (q (w 0x2b4e01886f10fd2 0x1f6e3f987db0b79 0xf9456ac4eb0f4e 0x2b664c1865895af) (w 0xc256dc3e509dd 0x253416646ef8dde 0x1e5c4024add859e 0x280434a47978cb2))))))) (q (q (q (q (q (q (w 0x2b7e31183e51403 0xaaa570c5f70b6d 0x133a3a2c79d0e8a 0x10023cec6591416) (w 0x1fc2505c3e50946 0x208c53747f18fe6 0x2a4c34c4ae38c3e 0x25dc3fc4ae593d2)) (q (w 0x13d24bbc6510d2a 0x252c3d34ac99592 0x2ba61e5840095cf 0x180c5134aeb8946) (w 0x2bb602980fc944f 0x16623a9c7690ea5 0x186c2de4aef8222 0x1dee404877a95e3))) (q (q (w 0x1b5630186d513d1 0x25ba579c5e90a8d 0x1f6c415496f8326 0x1f2441686948fb7) (w 0x20243e74af58f52 0x2bde14a86548f9f 0x1fb257cc4e90809 0x1e62365c6450d96)) (q (w 0x1aa435047999012 0x2bf630385b695f7 0x133a57fc1850b6d 0x2c061e58401131e) (w 0xaa2581c4a307ca 0xdd43534b0584fa 0x1bc43f48704960f 0x1a82382c031012e)))) (q (q (q (w 0x2a142754b098d76 0x27fc2da4b0b8ca2 0xec422949ff8b7a 0x2c3e3a182a8961b) (w 0x1baa4a0c9410ff5 0x268c2de46eb9022 0x2c461f289a38ca2 0x28de51b8a8514f9)) (q (w 0x2aa2542c14909f5 0x1a92587c193161e 0x1a92589c039072e 0x25044b44b1592aa) (w 0x140426e49418796 0x9f413d887a92d3 0x2c661ca8038962f 0x29ea58dc121005d))) (q (q (w 0x51c2a04b1d8966 0x1942590c039163f 0xda434447f78fee 0xaec093807e9647) (w 0x17e43224b25857e 0x13d2593c4a30c3a 0xb41b54b298146 0x97c1094b2b8056)) (q (w 0x2cbe3ed8696965b 0x19ea598c8231231 0x206c3e2856315de 0x196453f84f095df) (w 0xcc1cd4b3387ca 0x5244b3439b873a 0x4844ab802e873b 0x150429f823b166b))))) (q (q (q (q (w 0xa430b4b378d12 0x246443e4b398056 0xa0c1bd83249677 0x184c0168614967b) (w 0xcfc09089348c27 0x26a43f64615868e 0x232249ac6470cf2 0x112c1dd4b3f8972)) (q (w 0x1f5656187d49683 0x125c2124ac38c8a 0x7c44b04b43877a 0x2d1e0a6859c968b) (w 0x9a45a4c1a903c9 0x2d361f784f29697 0xcfa5a7c28f067d 0x142c3394b51841e))) (q (q (w 0x1d8c1c34b538b8a 0xe1e31286270062 0x19e23b1c5791549 0x25e453e4aa5940a) (w 0x2d5e2a6867696ab 0x2d6600c852301a9 0x2d6e0bd8179067d 0x19ca5aec1730349)) (q (w 0x23325afc5c50a46 0xeac1f54b618bee 0x9c36187368757 0x1b0400246c384de) (w 0x128c4118a548d83 0x29562a688c89047 0x2d8e2c184b909d5 0x1b9e01387bd0dcd)))) (q (q (q (w 0x1a625b2c1170555 0x9441664b678afe 0xd5c33d4b6984a6 0x8bc1094b6b8ac6) (w 0x1bae375803096db 0x1f8a5b7c207067d 0x20243a047e39032 0x2dc600c80d68e83)) (q (w 0x24f23f3c7f30fcd 0xffc32247f385ce 0x2dd6016837296e7 0x2c32114c22904e5) (w 0x85c4b24b0d88d2 0x2d761158b5c92cb 0x2d624dbc28f136d 0xc345af4b59861a))) (q (q (w 0x2dde30e89fc96bf 0x2aaa546c2f51519 0x188c1c34aab80a6 0x1b163628004870f) (w 0x9a002c6c70009 0x1b8c01346c78dca 0x9e37480268dc7 0xc2372c6f10061)) (q (w 0x1be402340318de6 0x11e37b80468dd3 0x46a378c7130235 0x1dac1d6411b8e2a) (w 0x130e3c984c2875b 0x1942379c7fb0ca1 0x1ff432846f78ff2 0x19463ff86508df3)))))) (q (q (q (q (q (w 0x1eca389c7c90f51 0x1f2408d47158f92 0xeb63e483ac8237 0x1d72384c7690e11) (w 0x1da4374475d8ed2 0x1da641287ac8dd3 0x1eba3acc8190eb1 0x2064023476b9032)) (q (w 0x1e4e40c87f6808f 0x1c0237bc8090ded 0x204439747019022 0x1bee40986fa8e5f) (w 0x1cc238fc8130e3d 0x204c3c147319026 0x1ea640987b48f07 0x1b6a261c8130985))) (q (q (w 0x200437e46db9002 0x1c0e40087028dfb 0x1b12390c8010e41 0x1fa436346c59002) (w 0x1b963f486e48d8f 0xc23c3c7bd0f0d 0x1d9c36e40318f7a 0x1cee3b3873a8dbb)) (q (w 0x9a002c7670009 0x95411440278ece 0x9560c885b68453 0x1d9e2f5822f0be5) (w 0x323d6c44f0775 0x2ca23d7c2970532 0xf5c26c47b38a32 0x6823dac44f088e)))) (q (q (q (w 0x1ef615f82bd046e 0x64c4b847c980e6 0x17ac3b386188fd3 0x1fe64f586788fef) (w 0x1f2600382930f91 0x1fee1d883d30fed 0x323fec0a905b5 0x23444247ff8b5e)) (q (w 0x1fa44314801907e 0x19540bb82ba9013 0x187447548118522 0x20661e884249027) (w 0x1952412c5ad0ca9 0x1a624b8c5af0522 0x17ec2da49eb86f6 0x2dee30e85ce96f3))) (q (q (w 0x21f25bec9eb10f9 0x2df44484b7f86f6 0x227c4f588fa96fb 0x15344744b819116) (w 0xbb44174b8391e2 0xbdc4194b8585de 0x13c25c2cb85109a 0x126c4994b87811a)) (q (w 0x83c30a4b898942 0x2e2e10085ee8c2b 0x23a25c6c2830599 0x2e3e47888df0ade) (w 0x2e462b9857911a9 0x2e44470858311ad 0xba44264b8f971e 0xbcc4314b939096))))) (q (q (q (q (w 0x196c5c9cb9305da 0x21441798866972b 0x274c2ad8932972f 0x12e427649d38b32) (w 0x1c3638689109733 0x14e426887990f61 0x1c6c0a98109021e 0x165c2cc847d0dca)) (q (w 0x54a5cdc4b30a92 0x1e4c4024b9d8e2e 0x21045cd883e973f 0x2e8e0328a809743) (w 0x232c464856f118d 0x21bc2b7886c974b 0xf342674ba790e2 0x1e4a5d5c55b1753))) (q (q (w 0x17d43424bad84fa 0x2ec60028774975f 0x1c6a5d9c4b31759 0x2ede0a98bb58d8e) (w 0x37c22c80650696 0x14e429b8a69160a 0x19443d886d10e8e 0x12cc13e86f70df2)) (q (w 0x1efc04b4bb98326 0x4bc06f80e302a6 0x14e437b87b08f7f 0x2ee417282f10f7e) (w 0x13b42cb8599025e 0x15245d987a30f86 0x2c123d8c4b304fa 0x1ec44564bb39382)))) (q (q (q (w 0x209a5dccb8f1152 0x2ef64f58bbb8f26 0x21425dfc2970381 0x1bba5dcc8ab1772) (w 0x2ee445347038e06 0x10e42ff82549773 0xa2436287850dc6 0x2f064e6847f0f26)) (q (w 0x3925dccbb910cd 0x2f0e09780410212 0x1c3a5e2c8270fb1 0x3945e3c27f0d8a) (w 0x4d627681350f26 0x94c386c70d01c9 0x1a542cc81310902 0x1e8441687c10d32))) (q (q (w 0x19c02f81350e26 0x29a429c8537078a 0x2f144c6876b099e 0x226444b85490966) (w 0x226c44a88a310ca 0x4d63528b8f1772 0x212a240c4b11775 0xea422d8bc1175a)) (q (w 0x133c2cc810f007a 0x1dac2a484d10a6e 0x133626682ae9133 0xb8c1828add1099) (w 0x20bc42985230cde 0x133c03283cb078a 0x165c23c84b109a2 0x2c2c3a587c30da2)))))))) (q (q (q (q (q (q (q (w 0x9f43d887930df2 0x22b443385490962 0x220a5dcc8ab06ea 0x19bc17183051276) (w 0xf2c41e88b90a46 0x2f0626884cf00ca 0x2f045e4c7f50f29 0x2f062a48bad0e96)) (q (w 0x21b446b84b304fa 0xdd45dc885711aa 0x9f44854bb9914e 0x21c45e6c2f31797) (w 0x1efa5e7c85b11da 0x243c276853905d2 0x1c4c38a85990cb6 0x1fd437c87c11006))) (q (q (w 0x12c42a487b110ba 0x2f3447247b184fa 0x12c43d88bd190b2 0x13ac44c84ec8f63) (w 0x20344c687a10f8e 0x21bc32c88051006 0x12c45e787b110ea 0xbcc2598bca8f63)) (q (w 0x236c42b88d510da 0x12e45e647b18f62 0x2324463886b119e 0x1ec65dc87b110aa) (w 0x21be456856f1155 0x235446b84b31781 0x9f41ba886f10ae 0x2f3442b486f974e)))) (q (q (q (w 0x12cc5e7856f11b6 0x23542588bd09133 0x2e944378ba71132 0x148c33747b18f62) (w 0x1ec4448486f860a 0xbc45824135826a 0x1a23d8c31d02a6 0xabc582803d05e2)) (q (w 0x153c2a586df0696 0x37c3d8489984fa 0x1c6c44c85390b32 0x121437286eb0dfe) (w 0x1bfe09c837d0d2a 0x1b8a3d8cbaf0b6d 0x64c3d848998dfa 0x1bfc45a47b191fa))) (q (q (w 0x1c4c38a882709da 0x1e4c58587c10e7a 0x12e426287f50df2 0x1ec25d3c19304fa) (w 0x1e4c3e588270d32 0x2e9c13e84b90fea 0x38c49647b190a2 0x1ec63d88866974f)) (q (w 0x146c5d7c3050cdd 0x7f25e0c8371773 0x22b25e5c6c50e66 0xc1441b47b18f62) (w 0xa0c5dd4bcd8cde 0x1ec63d888aa979f 0x22a205cc0b90b31 0x196a3d8cb8f0f62))))) (q (q (q (q (w 0x194c16d4bd385e6 0xdfc1be893297ab 0xc643d8813497af 0x1ec64138694826b) (w 0xb3a4bbc62d12ed 0x2a545c64bd986f6 0x27ac1bd82e5035e 0x1942a484d097b7)) (q (w 0x205e40b8a9897bb 0x277631189dd1531 0x22fa5efc7810dbd 0x3844894be18946) (w 0x29225f1c4c1097e 0x63c1544be5835e 0x28c16d4be78696 0x2fae24e859697d3))) (q (q (w 0x140c26c4bed8a96 0x6b40d5891297df 0x2fce0a9859e97e3 0x2ca25fac4bf0f25) (w 0x2ab41564bf78a06 0x2ab64e689d10b72 0x2ab2347c3490d1d 0x14043354bf98326)) (q (w 0x17dc2518ae297f7 0x2ff65cb865a95c7 0x19bc1718aad1789 0x22c40c9827d0a02) (w 0x2f162b988aa955b 0x27041544aad955a 0x64c1798bff93a2 0x244423186e09803)))) (q (q (q (w 0x30044594c038b72 0xbcc13e865b100a 0x22d409a8851155a 0x300626086c4955b) (w 0x2ab64568aad10cd 0x30163c984b3114d 0x20a43e78ab30b6d 0x20a43a08b050692)) (q (w 0x29ea603c1931567 0x20ec41c84b30a92 0xbc4337850f0a16 0x20a43cc8c0705c6) (w 0x12d425b86bc94f7 0x29ee53d88aa980f 0x2394604c4b30ded 0x20a413e8a7b119e))) (q (q (w 0x1944c98a2894f7 0x264c5e68b7c9327 0x264a605c66f05c6 0x2a8441c4c0d85e2) (w 0x143c2858c0d1742 0xaaa550c1931816 0x1da43a38539063a 0x19451487950f3e)) (q (w 0x1524259827d05e2 0x12cc2a48aa0863b 0xdfc13e8319114e 0x22ac458869906fa) (w 0x2e861ed89e89543 0x22cc53d8bc51541 0xdfc18e8b9a94f7 0x16e2550c69906fa)))))) (q (q (q (q (q (w 0x302e1568b9b8996 0x195c13e819317a2 0x197440289d1139a 0x1f1c5508bd185e6) (w 0x1974401880d130a 0x2a8642882f3114e 0xbcc5f3c27d17cd 0x157c2ad86e0981b)) (q (w 0x15cc5e888c8981f 0x4d44288a7b1542 0x4d645688b5155a 0x219a53dc5511751) (w 0x2cdc3424135826a 0x1bb612686ec9543 0x15b601387b90ad9 0x4d609a8aa11165))) (q (q (w 0x2c12556c1930b75 0x22c259bc19312ea 0x54c2cd4ba985e6 0x2aa43198c028b37) (w 0x12843224bd18326 0x442034c038c0a 0x244460186e09823 0x202c3f8869706fa)) (q (w 0xd345e88803130a 0x274460689cd166e 0x23e4179865b100a 0x2f462be857f10be) (w 0xc92261c4c30f25 0xaaa609c2ab0216 0x305613e834d00ce 0x13b260bc08d105d)))) (q (q (q (w 0x8142f64c198962 0x9ac5c44c1b8b5e 0x10b260ec6470c8a 0x143c5e64c1f8a16) (w 0x64c4284c21906e 0x2ece3a08bb29847 0x2474612c61f115d 0x30a61e585ba984f)) (q (w 0x22c2615c0d90a81 0x20a44e38c2d8cba 0x30c623e8596985f 0x1c5c38c86eb181e) (w 0x2da438180989867 0xf0c2674099859e 0x17c54543c3896a 0x14344524c35896e))) (q (q (w 0x28c2cf84f5093a 0x19461bc83702a6 0x30d43628187055a 0x1c5c36f8c0f0786) (w 0xdf437586ef1222 0x263413e86971676 0x2f9c60a880d0f8e 0x30e632e880513a2)) (q (w 0x946123825103a5 0x303c0a984a10b3d 0x1bac48887170dbe 0x1a642bf857d04a2) (w 0x261440586cf0d2e 0x305440687c71006 0x2744156806517ce 0x1b3e13e865d100a))))) (q (q (q (q (w 0x274e619815313a5 0x2972619c50f175d 0x12c446f4a5d8fea 0x6ac00a81d49877) (w 0x1b7c37186bd0db6 0x2b2200ac06700be 0x15e43ec41d58e96 0x12d425b86c0987b)) (q (w 0x310625887f4987f 0x1b02621c5791831 0x16c1e1c6df0786 0x30fc5454c4580c6) (w 0x1bac4888c0f188a 0x311e1ed8400988b 0xf0e37583c31221 0xf0c618c57d1861))) (q (q (w 0xaac0c3805f0787 0xd3c5828c1517ce 0x1e641be837f04fa 0x20544c2881b0e82) (w 0x1574562881f0f8e 0x13243fa4c499752 0x26a44e88ac50556 0x9f41a788051006)) (q (w 0x23b4179865b05e6 0x285456244c99892 0x132442d885d0aba 0x31263a087e88993) (w 0x31365628c4b9036 0xabc3e78b9b0ded 0x1d0413e834f0326 0x2e6e2ae8ac51036)))) (q (q (q (w 0x26140c681950785 0x2c1460a82ab00be 0x313e1be837f04fa 0x28a4157818d187d) (w 0x24443aa82f900ca 0x195c13e8c310dd6 0x26143e38b9b189e 0x205440f87990e82)) (q (w 0xd3c2ae8ac51036 0xbe61be837b06fe 0x1bca3aac58b1375 0xbe445649bb9296) (w 0x134217cc1350992 0xf0a264c4b700be 0x143c59443c3830e 0x13440b48c3e9737))) (q (q (w 0x1c440738067055e 0x14b426486e51222 0xc9440d87410f32 0x9f43ab8323049a) (w 0x15f42bf8697069e 0x2b1440a89850d32 0x25f439e4c4f8aba 0x1b7a39ecbe70436)) (q (w 0x31243ad470b8e16 0x9f41a7824d0646 0x1a64624882892fb 0xbe462788ac98a3) (w 0x167217cc8b5026a 0x3032627c47d02a6 0x313c4884c5392ea 0x313e41487c50e32))))))) (q (q (q (q (q (q (w 0x1b1c01f871101cd 0x315613e8be70556 0x1b8462bc6291221 0x24442be8c4e98b3) (w 0x20144e88be70dc2 0x316e1be837f0cba 0x1b8410d8c2b064d 0x9f41a7857d1222)) (q (w 0x3162615c37d06fe 0x20a434a837d06fe 0x15845b58c2b0c1a 0x1d6c1a78679158a) (w 0x20f23adcc4b1892 0x236a615c5010a36 0x1672624c57917ee 0x1c6448881530932))) (q (q (w 0x312e0c782ae8e33 0x316609a8ba90eb5 0x2dfa62ec90d0cf1 0x229c1788bc19782) (w 0xbe409a875b18b2 0x15e45fb88568eb7 0x13ac021809698b3 0x15845f54c5f89e2)) (q (w 0x1d6e3ad885097d7 0x1cf244cc89900d1 0x3154192473d84fa 0x20a441387410eb2) (w 0x1b84488897d0d2e 0x2b1433c85610e7a 0x15f42bf827d069e 0x1a5c02c86ec8e7b)))) (q (q (q (w 0x261415583250646 0x206c40a87410eae 0x15fc13e834f0e7a 0x1d5c60946ed8afa) (w 0x2dac40d88150e82 0x14b439e8c5092fb 0x1bf437680688e7b 0xfc2bf80e70e1e)) (q (w 0x261415583250d32 0x206c40a87410eae 0x14b413e834f0e7a 0x9f41a7897c81cf) (w 0x312442240e781ce 0x30ac33746ed9116 0x1a2376c5790dda 0x1bf40c982af007e))) (q (q (w 0x19e42b0821b0dc6 0x9f41a78ac516d6 0x1d6419283231352 0x1a6441488270e82) (w 0xb9417982f10dda 0xd3c45380e705c6 0x316441740e784fa 0x214210dcb9305ea)) (q (w 0xbe409a875b01ce 0x88439f81d681cf 0x1eda0ebc18f17ce 0x22b217cc5690d8e) (w 0x2122073c8b501ce 0xbc444788fb1772 0x1a622b4c2e505e6 0x15cc376cac5140a))))) (q (q (q (q (w 0x43c5ce46fd8a9a 0x1c3e61885990dd6 0x2b1439ec54d1155 0x4d43f487471042) (w 0x1cfe42888ad01ce 0x2e3a3adc55d14a9 0x9f460447b79866 0x206c45588a712fb)) (q (w 0x1cfa52ac75b158a 0x2ee441f4b6b9752 0x2f045b54b9d910a 0xbc4073813514aa) (w 0x1bdc40d4a558e7e 0x12cc5e0cac516d7 0x21045dc88cb0aa6 0x2954470888711da))) (q (q (w 0xb94073827d026a 0x295639f82f105e6 0x1bb2502ca051589 0x20fc5ce87b70eb6) (w 0x1bb637e888511ca 0x232c34c85531409 0x23b44208bb90f6e 0x295437688e1110e)) (q (w 0x4d417282f305e2 0x1bb6428873f01ce 0x2b1440d897d11d1 0x2e0c62646fd9706) (w 0x1bf4469856910c2 0x4d407386ed10c2 0x4d60d7892881cf 0xd442b4c60d0cf1)))) (q (q (q (w 0x39e07388668ddb 0x95237ec28317b1 0x1214202473f8c1a 0xdf448847b788fa) (w 0x1c5c61b48e986fe 0x15fc47486eb0dc2 0x22c2494c37d0afa 0x1a4c2be857f1872)) (q (w 0x2e245f9497d85c6 0x15e449488a8940b 0x29561798c529253 0x24a63e289291162) (w 0x3642a383b50019 0x204067814d0de2 0x41c16d82970532 0x7c4be80a309f6))) (q (q (w 0xdd405184f50a1a 0x3052378c067069a 0x25f6179865d129e 0x25f442286f111b5) (w 0x2f4c45846f18af2 0x1bc44944b83938e 0x64c36746f19706 0x1bc445886cf85e6)) (q (w 0x24a602b8a808de3 0x274a378c6f1114d 0x274e5e9880d0f8e 0xdf41bf8a5512fa) (w 0x229c458897d8d32 0x1bc642886f11707 0x274415681871889 0x243c52a8805131a)))))) (q (q (q (q (q (w 0x2e7603282f104fa 0x13245f383c30559 0xf0e13e898d13a2 0x20145ecc9d11501) (w 0x194178827d121e 0x28b2609c8b117e7 0x229a516c27d069a 0x30ae4288c139826)) (q (w 0x2e7440687c71861 0xdf41bf88b1121e 0x1bc25cec8a70d32 0x2dfc36746f19856) (w 0xf45404c2b9162 0x27443a48099059e 0x196c4028803007b 0x2204179837b1232))) (q (q (w 0x15fc13e8c2b119e 0x233e60985790afa 0x24441568167187d 0x2e345b480651452) (w 0x26344e887490132 0x246461a88051006 0x21345c9865d06f6 0x15e4467885d10aa)) (q (w 0x233e13e857f0afa 0x21344408b9d12f9 0x1bc446789eb1702 0x23a436746f18632) (w 0x22c42be8a55181e 0x119437046cf914e 0x233e34988e90c8a 0x21424becc0f1221)))) (q (q (q (w 0x29544e946cf8d9e 0x22c434c837d06fe 0xd345b249d38abe 0x304c4e988a69503) (w 0x1b3e37886cf10a2 0x1a6418e8bf311c9 0x2f144288b83114e 0x12c43c9431d8d9e)) (q (w 0x1b943dd858f0d9f 0x1b82378c37d06fe 0x233e47488cf08be 0x22a218ec31d1159) (w 0x21f441b89d397ee 0x2e062bc8b6586f6 0x1b945c1c71b1409 0xc94194834d049a))) (q (q (w 0x15fc13e8b810d2e 0x1f1c3ac8a550afa 0x2e065e98805101a 0x1b941a6834b1705) (w 0x1f1c48c8b69167a 0x203442687590e92 0x19745fb88051006 0x2e0410d8857105e)) (q (w 0x15e42be857f04fa 0x24625c0c54101b2 0x2014401837b007a 0x2fdc1798bd3110a) (w 0x2e045c78859107e 0x15f42bf857304fa 0x9f4540403d8af2 0x61c03482ac9503))))) (q (q (q (q (w 0x1cc430f81fd0002 0xca412689110df6 0x131413e8b650d2e 0x3642bc857d0afe) (w 0x2a043ac8a550a82 0xbcc5e9880513a2 0xd448e845280d3 0x1b41a480fd0d1a)) (q (w 0x2cf41d8846900ee 0x213426c84dd0eb2 0x19745fb8503100a 0xc6410d8857105e) (w 0x150406c853f0af2 0x86e49484dc830f 0x2f62034c069030d 0x2f4c26e880500ae))) (q (q (w 0x216441f850305e6 0x15cc13e8069171e 0xc7407386b1007a 0x1a648e868c807b) (w 0xaac01a834908a6 0x12c07e83b108d2 0x150429f8057023e 0x1f20c3c4d909ba)) (q (w 0x13ec27080a9023e 0x101420383db077a 0x2f5c05b8011093a 0xdec2be88a510fa) (w 0x15e445484ff0a82 0x28b413e8319030e 0x1df42b988ab05ea 0x197440289d11016)))) (q (q (q (w 0x130a358ca5505ea 0x1cc40fe80010006 0x15cc262861f1222 0x9342bc857d0afe) (w 0x9f42a080d90652 0x1ac434b88ab0eb2 0x20142b9831d14aa 0x214401e82f50cba)) (q (w 0x47c270400397a2 0xe00188b0807b 0x1b840a9849d0b39 0x2a0438782aa849b) (w 0xdf41bf827d069a 0x121420044c38d32 0x1c5c2cb86eb08c2 0x316c627824d093a))) (q (q (w 0x61c28c88a50986 0x271c4e8877d0f8e 0x2954402880b101a 0x9f418c88370cba) (w 0x1a641be837f0d2a 0x12c03e424d85e6 0x1194556449d823e 0x2e2447485970dc2)) (q (w 0x18a41de837d06fe 0x1f1c516849d09c2 0x201440689cd13a2 0x93405b890f14aa) (w 0xbcc34a86990a82 0x130e25c8792849b 0x1ac6487880504fa 0xe437dc1bf05b1))))))))) (q (q (q (q (q (q (q (q (w 0x2a40068297062e 0x13d41f883ef0156 0x1ac445484ff09e6 0x1a6443e80b706ea) (w 0x2fb45eb46b193d6 0x1ac445280110f6e 0x1df43e38a2d1156 0x2014405880d13a2)) (q (w 0x1a6434a890f14aa 0x64c37f46b185e6 0x1e843e384eb09da 0x200c40689d10ed6) (w 0x22ac32e84b9100a 0x131412686b116ca 0xbcc0018699063a 0x16646188ad28007))) (q (q (w 0xc765c4859a849b 0x39c35a800310a1 0x37c29c40039162 0x2ab41a48a428b37) (w 0x1bfe2d786548d63 0xc456470f852e 0xc4ef88b08007 0x15b6232856c8007)) (q (w 0x128c54c81130b39 0xef449484e08227 0x1dec3a084a31822 0x2ed23dbc2f11052) (w 0x165c09781530942 0x153c2cd41538b32 0x24a62518c108b37 0x29a2521c2990ca9)))) (q (q (q (w 0x1ad252ac55f00ce 0xe07380030cea 0x150235ac48f08a5 0x2cf64b48a81893a) (w 0x2d961d7840b07ad 0x1f642bc8b3d1151 0x274c59d4b3d816e 0x1f642bc8693106e)) (q (w 0x304445249d3967a 0x13742708517077a 0x1a341a482ab00ae 0x2e243118c1d0bea) (w 0x2cf65f3827d145a 0x2cf441b851b0435 0x22cc1be837f04fa 0x1fc4414877b0e82))) (q (q (w 0x2cf600189d31056 0x2e0613e834b1895 0xd3434685f51839 0x2e040c982af0692) (w 0x146c26e80570c46 0xbc41bf827d106e 0x1d043f88b3d1166 0xc4e988291056)) (q (w 0x2cf61a4868c93a7 0x191210dc2f10435 0x15e42518a990ada 0x140428b88a9114a) (w 0xbc45168be70436 0x86e29684c504fa 0xef40c986b1055d 0x146c26e84d900ae))))) (q (q (q (q (w 0x1fc43e3821b106e 0x20ac41687cf0e82 0x9f431186971052 0x86e45989d30006) (w 0x22ac2b6c5730fb1 0x274e0a789328d63 0xbc413e851717f1 0x1edc4524b81904e)) (q (w 0xc358827d1702 0x2d1e5a380d68f6f 0x2e0645484b90ded 0x17dc45747b38f66) (w 0x64c59e82ae9707 0x19145a385f500ae 0x1ecc00f88a50946 0x15cc3a083050c46))) (q (q (w 0x2f6c43e42af8a36 0x22ac41b8573055e 0x1f1c41587f104fa 0x1edc3588829105a) (w 0x2f9c37042af8006 0x22ca358c2f1145a 0x268a10dc21b055e 0xfbc0068165187e)) (q (w 0x13d427980a907b6 0x1a4c47488a90a16 0x229c3ec857d0af2 0x188c34b42af96fe) (w 0xabe13e82af0f67 0x303c13681d70c99 0x128c3e287ef1532 0x1ede1e38c1083af)))) (q (q (q (w 0x268e3a0877b0d62 0x1a5431488e903ae 0x75e251801105e2 0xf0c37087790f6d) (w 0x9b4607859f02a2 0xbc43e287ef0c96 0x23a44d184a300ca 0x128c0eb857d0d26)) (q (w 0xdfc1be88a7114a 0x229a0ebc2af0f66 0x20a43a0826d9746 0x75e13e82f103ae) (w 0x30543e38c0f1409 0x1c5c4e8875117ce 0x1bac48881d5059e 0x13d431582e50106))) (q (q (w 0x143c5bf8b3b10fa 0x229c41b88a91736 0x15fc2be857904fa 0x1c6c18e41d58fb2) (w 0xabe48886e5181e 0xab42dc83a50029 0xff40c98c0313d2 0x2a646078718802b)) (q (w 0xabc3148015114a 0xdfc13e8be7182a 0x7344f342af86fa 0x30fc3c941cd8c96) (w 0x126c48889e70356 0xdf41578623039a 0x2ada157c27d06fe 0x5218ec0a30a1e)))))) (q (q (q (q (q (w 0x2a4439487cf04fa 0x1d045f3882b0fe2 0xd2419240159052 0x17d438c868d025a) (w 0x192c3228c0f04d6 0x22942518a990b3a 0x2f9c60a8623002a 0x1d64414874104fa)) (q (w 0x1f1c41587f1104e 0x1dc41f54015905a 0x1e4c25884b5187e 0x126c4f38ae50356) (w 0x13320e6c3fd039a 0x17d434684070692 0x192c32281d1039e 0x73445284a31532))) (q (q (w 0x9f415780150c46 0x1d0439487cf104e 0x1fc44148a910ef6 0x5641687c71056) (w 0x21f404182e5059d 0x2e6c28784f516fe 0x20dc00a85791152 0x20a43a6827d114e)) (q (w 0x13aa00ac1d703aa 0x5445941cd8962 0x57a001c0030436 0x5606980d50246) (w 0x27ea001c00310a1 0x1e843bb41d1869e 0x2b1455c859683ab 0x13aa10dc54d03af)))) (q (q (q (w 0x1f6c4dc42af8976 0x39a1e1c63107c6 0xe00186750d6e 0x22b2073c4a310a5) (w 0x140c26e40038006 0x1c5e3588910899b 0x22d238cc4ff09b1 0x118c32240038006)) (q (w 0x4cc2cf47298942 0x75420047b78b2e 0x1b6e36d86e283ab 0x13823edc3e50801) (w 0x28162a089a3893a 0xf5a001c00310cd 0x16fa55bc3b108d2 0x143459441ab8356))) (q (q (w 0x29a405c8c189573 0x2b963cc87a50f8e 0x279c3018a510b6d 0x16742b189d294a3) (w 0x274e2518a9917d6 0x19ea37dc2970df5 0x19da2b1c56306a6 0x158c36f85610c12)) (q (w 0x18142db45638dda 0x22c259ec6b10326 0x1f6441489c717fa 0x162c13e86f0968f) (w 0x2cf448846f18b06 0x2e7613e8c40967b 0x229c5d1c511030d 0x233c4558a2b176b))))) (q (q (q (q (w 0x9f418c858b0b06 0x2e8427948cf945a 0x303446788a90a0a 0x26344e887f11296) (w 0x22c432d88051016 0x2e8c13648cf85e2 0xbc413e83191156 0x9b42c48b3c84db)) (q (w 0x26144e186970c56 0x201440189cd13a2 0x9b617888cf185a 0x160c3788bb51155) (w 0x274413e85910632 0x22a2467c65b100a 0xbcc28f88cf1652 0xbce5bf88b1106e))) (q (q (w 0xbcc3118c2f0d2d 0x2d1c3598ba904da 0x118c608426d8006 0x1a4c5eb849f0c8a) (w 0x127c57c80be85e7 0x244438d86b102aa 0xbcc34b862b0dca 0x445f3858d0b16)) (q (w 0x120c2024693945a 0x4cc38b46b188fa 0x20c20280bf093e 0x13f427984f507b6) (w 0x1c6c0aa40bf8022 0x19450181330dca 0x5562848b288267 0x26143ec47179152)))) (q (q (q (w 0x233e32d871b9006 0xbca501cba91162 0xbce45280110d62 0x22a405f8133114d) (w 0x1a5c31588a50d26 0x2f9c51682f31386 0x1fc43be89850e0e 0x202c401880d13a2)) (q (w 0x22c42c8865b100a 0x14540c340bf9752 0x1bc445588a70267 0x27442c883190b06) (w 0x20dc38b883704fa 0x3104453418796fe 0xc642c188ab0266 0x2b2443e413384fa))) (q (q (w 0x154426742f397ee 0x163c25986e1078e 0x154637289110f76 0x4ec1678b2910f9) (w 0xbcc4538c150aa2 0x18ac09988a90a12 0x270c34b88a5106e 0x1d244c28be7030e)) (q (w 0x2014401898d13a2 0x22c413e85910cb6 0x1acc5d48a03017e 0x2ab205fc00304da) (w 0x1e42099c3cd0c0a 0x1a5a0c3c4a5004e 0x270459b426d8c3e 0x2fc45988b11752))))))) (q (q (q (q (q (q (w 0xbce1e58a34817f 0xdf42a8c62b0d2d 0x11f42418ae88d27 0x1ace3f886448d63) (w 0x4cc372c93f0de5 0x9f45f38c150dc2 0x28d44f78a6e8de3 0x27063c584a48f77)) (q (w 0x134a05fc0bf10a1 0x64c57049919322 0x27be54889fc9387 0x1a1461381250b51) (w 0x2acc35786950d12 0x280e0c986af05e2 0x21f441482e51765 0x64c5018bcd16fa))) (q (q (w 0x1bda501c6af0632 0x1bc2556c4b104fa 0x18a447483cb1322 0x2ab441486990d2a) (w 0x229417880650962 0x147441b88a71152 0x280c29085130a0e 0x1bc605f80031166)) (q (w 0xdaa2c7c6f50b1d 0x264609286f58476 0x280e2d486850d12 0x280a556c5831155) (w 0x12aa501c6af0632 0x4942a185ab0912 0x2cac11d836b0242 0x22a2559c6850d12)))) (q (q (q (w 0x14745598aad955a 0xc643578a030a0e 0x2fc00186f11166 0x1bc635785a8817f) (w 0x208205fc0bf10a1 0x1da429b475d8eba 0x127c3224821902a 0x1eae38487aa9407)) (q (w 0x64c3018a570cf1 0x280205fc0bf069e 0x7f2500c62907c2 0xaaa52bc1690432) (w 0x253e032890f129e 0x1f2559c0bf10a1 0x12cc29c4ac98092 0x2ba61de84d895c3))) (q (q (w 0x2be602c82810555 0x2cde167824f05a1 0x2cf6241813d1221 0x191a5a3c1450159) (w 0x93c12289e70faa 0x1b823eac6230c06 0x1f5459e8119043e 0x207434b86770cf2)) (q (w 0x16d43e5893f130a 0x1914323849f07fe 0x2cf224fc6230c06 0x4643ea8ba18dc2) (w 0x19e434b82230792 0x26142db85b50cee 0x1fb43f587cf1352 0x127c31186030fde))))) (q (q (q (q (w 0x1fc45b985b4893f 0x1a54414882b0f9e 0x127e3118603093e 0x118412181190d85) (w 0x19dc33c86470446 0x16dc2da89e714a2 0x1f3c54889a90fe2 0x180c41488271056)) (q (w 0x15e425247eb8c46 0x120c1d2845d07d6 0x117c2c984a494a3 0x16d449f881d0cee) (w 0x1b243c5877514a2 0x4f430186450dd6 0x120c24f86970faa 0x117e31187eb0d2a))) (q (q (w 0x2e8224fc2ff05b1 0x19e423081190446 0x26a42db85b50cee 0x117c3f787ed0f9e) (w 0x1a5c3ea86950c06 0x1baa22fc6230fd6 0x46411186df08fa 0x1fbc2db86790c8a)) (q (w 0x2a4423089cd1352 0x16f44ff86d50fae 0x1a5409e87d508be 0x180c31187eb0d2e) (w 0x1b5613f879288bf 0x24aa2b4c3550ad1 0x1b942da47d5831a 0x24ae22d83ce8fd7)))) (q (q (q (w 0x1bc2528c38f067d 0x11bc2d246f1824a 0x1a2411d86f1005e 0x1b944e146f18d0a) (w 0x2dce4e687ec8dcb 0x2db25d0cae90b69 0x2db64df834504ba 0x2e8e32289810cb5)) (q (w 0xb441668139070d 0x1f2c4b687490b7e 0xe1e13d8aa9035e 0x2ece1a0822d068d) (w 0x1d2a5dac22f0689 0x15dc5c34bcd8f26 0x2f4e3e785b497a3 0xebc1fd4bd99036))) (q (q (w 0x2f9e079854497b7 0xba5eec4b317b9 0x244a5f6c36706d2 0xaf25f9c3e707d2) (w 0x6542db4c0d80f2 0x305627e84dc9827 0x30760ae81430d49 0x28a2613c1470731)) (q (w 0x24e62588a7d1272 0x30ae1e683c51259 0x2892616c5c50ce1 0x57a617c4b1102e) (w 0x50606b80d30282 0x12c40328a7114f9 0x1be43898a3294e3 0x1fe63fc82aa9863)))))) (q (q (q (q (q (w 0x30d62d586630b4d 0x19ba3d5c7ab0179 0x30e62878c37861a 0x3106603871d032d) (w 0x2a4437b85b91512 0x2cc441486070f9e 0x2cc61e584a31232 0x242a622c1510b3d)) (q (w 0x162c5004c498972 0x18a42be86949403 0x313628684f49897 0x253a627c6ab0d41) (w 0xdfc5b34c5185ea 0x26ce4d9865a96cf 0xd62519c3e51465 0x13b21acc6c70ec2))) (q (q (w 0x1d4c1684c53812a 0x316650a867a98ab 0x19da62dc3a7086d 0x1b1c3b04c618aca) (w 0x3641a0435b86b6 0x15cc34c853906ea 0xb3c09d86988ec3 0x1d145154c638706)) (q (w 0x15bc53e474580ca 0x29f63608b3c9457 0x2892632c3c50d89 0xe441a34a7f94fe) (w 0x9941d04c67841a 0x31ae24185bc98d3 0xcfa636c20d068d 0x128c3254c6f8722)))) (q (q (q (w 0x12cc2a984d098e3 0x31d62a9867a98e7 0x306263bc3610581 0xefc4964c79811a) (w 0xa1c25b8792877f 0x5bc0b382a898f7 0x31fe13081c098fb 0x1a9a640c38f0d4d)) (q (w 0x142427b4c838c6a 0x157453b44f78146 0x12e42b784ec8a13 0x321e2c18698990b) (w 0x109a644c58309d9 0xf042dc4c8b892e 0x322625c8c88991b 0x13aa647c0ab05c1))) (q (q (w 0xf94648c4b90ade 0x32562c18a6e9927 0xab264bc145015d 0x24b264cc18d04fe) (w 0x6460c881898312 0x9460d682510b7d 0x24440e982210dc1 0x9540c44c9b97e2)) (q (w 0x94464d41898b6e 0x29f20c4c1910312 0xf143ea4a7d849e 0x1aac34247d5879a) (w 0x32762bc85969937 0xaf416083090341 0x328609080fc993f 0x1962651c23304e5))))) (q (q (q (q (w 0x146403e4ca5973e 0x32a62c18694994f 0xf5a359c6b31015 0xb941c34cab88e2) (w 0xabe1d282ae870f 0x3272656c12700f9 0x2c2a250c4a10ab6 0x254451a4c9d84f6)) (q (w 0x4444994caf8cb6 0x2fac2cb85990932 0x1266591891c8223 0x1c32591c4b31215) (w 0x14f429b8137021a 0x1c361478c0c821b 0x13625f5c4bf1801 0x3dc2a04c018a02))) (q (q (w 0xc24185801a9963 0x18241a986de9967 0x154265ac6770cf6 0xa740064245848a) (w 0x8ec01745518536 0xd741af802e996f 0x32e614782bb06bf 0xafc15d8127196d)) (q (w 0x32ee10785f0996f 0x32f616e8c7f05b5 0x2d3a65fc5f70b9d 0xc0c3364b4f86c2) (w 0x330e03c84dc9983 0x2d2662c28f0ca9 0x331e06b80d50092 0x1952664c9851371)))) (q (q (q (w 0x2eec643405180a2 0xecc6554ccb8972 0x2c3e1728b0e999b 0x287a667c3b307ad) (w 0x2dcc2da4cd18aba 0x128c1e58b738c8a 0x28763018a1c99a7 0x196266ac5531445)) (q (w 0x335e25c8a7f94fe 0x16da66cc9511741 0x3ec1a24cdb8bf6 0x19644a885b899bb) (w 0x337e2fb89fe92a3 0xfd2670c6ab0d11 0x53c2cc4ce3876e 0x253c03289f499cb))) (q (q (w 0x124592494f85ea 0x17dc53349f5857e 0x33a6032899499cf 0x1912675c44f0a7d) (w 0x1d52676c47b090e 0x13b23aac7a1130a 0xb7a677c08b0b1a 0x133a5dfc2db177e)) (q (w 0x19ea678c565078e 0x4e42764cf38ace 0x9ec1554cf58d32 0x33e61da83f499ef) (w 0x7bc0f681710349 0x33f63d28c1899f7 0x68267fc6070dbd 0x61415d4d0182e2)))))))) (q (q (q (q (q (q (q (w 0x17ec51c85b70692 0x127e146849e9a07 0x1f2682ca930d35 0x9ec3f94d078012) (w 0x34264e685b48fe7 0x1e8a685c18514cd 0x59c2db4d0d8f26 0xf2c2ae8a1c9a1f)) (q (w 0x344e0b88b249a23 0x344a39dc73b04dd 0xfa45e84d13800e 0x180c1c34bd18dd6) (w 0x2060038080870f 0xb0268ac1bb05b1 0x146426e4d1780f2 0x346e5c4864c9a33))) (q (q (w 0x1a3268ec9d70849 0x5cc0d04d1f86c2 0x315662a87de9a43 0x348e4b4804912cd) (w 0xafa692c34f0cf1 0xaaa693c079060e 0x1fe2694c06505ce 0x2b9440f4d2b869e)) (q (w 0x1c65e4ae59036 0x27d61468b2513ea 0x1f24bec62712f9 0xbf416e4d2d800e) (w 0xb62697c28d0146 0x165a698c295071e 0x1e7a699c5730a9a 0x13c64b47098e12)))) (q (q (q (w 0x2d1e0278b468f3f 0x294264bc48f19f1 0xe9c4954a51852a 0x32ee2d78cba9257) (w 0x29c23fdc3b30ff5 0x187456b4a7185ce 0x2ace14f8ab295af 0x18ea05fc691017d)) (q (w 0x1ff231cc639006e 0x17fc609463b8532 0x1ff613d8a708bff 0x2fa538c6911565) (w 0x1d6c33b40bf8392 0x34d605584f49567 0x2c6269bc2630071 0x1ab43504b19872e))) (q (q (w 0x34ee0a489629a73 0x18f269ec25903d9 0x7545124d3f84ca 0x12c41f283cb0946) (w 0x350631b86a283ab 0x35026a1c6350d41 0x5e40e04d41872a 0xdca6a2c303068e)) (q (w 0x6f416c4d47824e 0x26ee4dd8ab49a93 0x14fa6a5c0a109e9 0x119c2564d4d86de) (w 0x122629f84678912 0x24be25a818d125d 0x6140d4826903cd 0x232c2a988e09a9f))))) (q (q (q (q (w 0x34ec350475b8eb6 0x13c07e4d3b8d4a 0x354e0328d2a9aa3 0x213a404c8091099) (w 0xe1c43d4d558326 0x2dac33b4387909e 0x180c6acc4b11aaf 0x35764548d5b8aba)) (q (w 0x218a6afc8ad114e 0x1f426b0c8650506 0xf944ff4d638962 0x46a6b3c3cb1acb) (w 0x1742cd83530b2a 0x1b044b2843701c6 0x24443988783187e 0x86424d82411712))) (q (q (w 0x191432383c502d2 0x17ec50e85fd0b6e 0x1fc440d87cf103e 0x25844af88150ed2) (w 0x1574511881d0fce 0x866217895e8237 0x1a72120cac11445 0x27fa1a9c793104e)) (q (w 0x141c27945958796 0x35a60f885d09583 0xb4a6b5c4ab0b49 0x32169c37b0506) (w 0x149a6b6c039014e 0x126c3224d6f8032 0x35ce1f884f29ae3 0x35426bac12302b9)))) (q (q (q (w 0x240574d51828a 0x35e614d800c9aef 0x1b0402e80dd0dd1 0x3b42a0405d8dc2) (w 0x1ba622380dd805e 0x35ee24783b508a1 0xf945bb8ae709e1 0x252c4158c3c89e3)) (q (w 0x126624c868495cf 0x17bc2d7825d0421 0x34144f342118bd6 0xf5a6bec6231a0b) (w 0x35fe26e84e10a22 0x87c08a86eb0ebd 0xaa415684850272 0xb34168825103a6))) (q (q (w 0x1b4c3a385bf0b82 0x1f2c3e9896d0e92 0xb940d781930b72 0xcfc12f86a68273) (w 0x12405641d38722 0x14fa128c4f5043f 0x110c29f42cd8922 0x14340564485805e)) (q (w 0x17b2056c4f309f6 0x266c64346d3923a 0x36060d788868ebf 0x287a6c1c47109c1) (w 0x8e41604a1f8bf6 0x361e11b81a49b0b 0xaa26c4c19b0019 0x362e0ca85b7044e)))))) (q (q (q (q (q (w 0x81c6c6c0f3005d 0xd626c7c33f0682 0x1b468c4d91844e 0x3656101833e9b27) (w 0x257651c85fb12b9 0x2abe15d8aaf0581 0xba6cbc4311265 0x366e1b28d9986c6)) (q (w 0x36761a2814701fd 0x2932105c20b0071 0x66c15d4d9f8bea 0x18b43668a489b43) (w 0x270c3a187e88d9b 0x20dc177887c8e87 0x145c18186708fd3 0x1aac3524da38b8a))) (q (q (w 0x2dbe1b18b6e9b4b 0x6a6d3c50109e5 0x172a6d4c3050606 0x281e5038a090a46) (w 0x14fc0798447005d 0x15245454dab8a82 0x5d40f44dad8966 0x145426e417582f6)) (q (w 0x36c64d48b569b5f 0x2c9403f80290341 0xa3417d8d489b67 0x7ac11882729b6b) (w 0x34dc3534db783da 0x1a926dcc039072a 0x35a419f4dbb8d76 0x1c8639086e29ad3)))) (q (q (q (w 0xe26dec0a909f5 0x323a6dfc38b071a 0xfcc27d4c8f872e 0x31426c4dc18072) (w 0x6f416f40c589c2 0x37161cb80389b87 0x13626e3c4ff1ae5 0x3e401c4dc98766)) (q (w 0x34943ae83249b97 0xe5c353475d869e 0x373e04e80549b9b 0x4026e8c36f084d) (w 0x37c5d34dd38242 0x375604e84fa974f 0x33b401887650711 0x1b640094031827a))) (q (q (w 0xb0e0cf82c28713 0x1fd236cc5031985 0x25d415547658516 0x375e270805712eb) (w 0x133a63bc28f18ed 0x25ac26484d5125e 0x10043bf86f8925f 0x2d23bfc3e50962)) (q (w 0xd1a05ac145009e 0x22b26ecc149028a 0x376e33b88a70aba 0x222c42287f311b5) (w 0x21163a588050cb2 0x19526eecd9b0d19 0x1ae43424ddf82fa 0x236c2bc88ec9bc3))))) (q (q (q (q (w 0x19643018cd89bc7 0x106434688b11166 0x14fc005843f07ae 0x33666a68541065e) (w 0x2dda0e2c1c50305 0x237447a88ef15ce 0x9d411e4de591fa 0x6bc6824de7806e)) (q (w 0x4e613d81389a0b 0x37a642f888d10ee 0xbc2e28a731bcd 0x2c29f843f07ae) (w 0x150419780f30676 0xaea197c29b19b2 0x37944614a738612 0x37961848da099b3))) (q (q (w 0x22ba6f3c1af0d99 0x37b64c28deb84da 0xac6f7c0fd0a85 0x2c00383d906de) (w 0x13ca1ecc32f006a 0x37c620c840b8816 0x37ce44b84b11129 0xf5a6c0cd8110b5)) (q (w 0x28d447a4df58016 0x37e630185b49bef 0x13726fbc9cd1bee 0x47c6fa8dfb8832) (w 0x14fc2a0843f01fa 0xf641978035000e 0xf660cd8182865f 0x228a6fac11f01f9)))) (q (q (q (w 0x21f26fec00308be 0x9742f64dff8506 0xb8c15d4e0184ca 0x38163f4865a9c07) (w 0x381e30185f711e9 0x38021ebcdfb07ad 0x2342784dfb8b5e 0x3806332881089e3)) (q (w 0x37ec1978b0d0a7d 0xcbe1978b1f0072 0x37ee015802d06e1 0x37de32c8df71009) (w 0x382600683b30ca9 0x23c26fac04b1be9 0x234c46288fd1a22 0x383648188b09c17))) (q (q (w 0x382607d83391c11 0x32707c1af1261 0xec41eb4e1181f6 0xf5e6fa853f08d2) (w 0x384e6a68541028e 0x2ba70ac3070579 0x2a40064e17809e 0x386e039800c9c33)) (q (w 0xafa6aacd5510c9 0x2adc29f4e1d851a 0x1502710c4191c3f 0xec400643d787ae) (w 0xcbc70485409c47 0xdc1cc432f9c26 0x22a45bb88a49c13 0x22dc278883a9c27))))))) (q (q (q (q (q (q (w 0x13c646688c71102 0x21da712ca9314b5 0x2fe450885f017e 0x2d1a713c4af0929) (w 0x38a627d84f30a1e 0x2ac23aec27d0eb9 0x388c29f4ab18526 0x2a4c1364e23928a)) (q (w 0x9945c582109c57 0x23ec22f88f89c5b 0x38c648d80389c5f 0x2514719cceb0019) (w 0x38de4a2800c9c6b 0x22c271cc6b713a9 0x18d401c4e3b972e 0x38fe02a800c9c7b))) (q (q (w 0x32720c34f10cd 0xa6402a4e4392e2 0x1560a48147001a 0x3214cc2fd1c39) (w 0x2ddc46e4e458306 0x3872723c8f51186 0xbf403f4e4985f6 0x32725c2c10576)) (q (w 0x4d2149c2910526 0x113431f413585da 0x393e4a1865a9c9b 0x16bc71f4e519c0e) (w 0x154432a4e538ca6 0x395e10385f09cab 0x396612e82590479 0x22ba72dca991149)))) (q (q (q (w 0xd45864e5d9446 0x398629f83d71cbf 0x3532731c19310ed 0x64c4264e659cc2) (w 0x399e1bd8880909b 0x3258bcb171ac1 0x386c26e407180e2 0x136026800c9ac3)) (q (w 0x12c734cc1b0019 0xba735c54111fe 0x1c40174e699cd2 0x39be1eb8d4c9cdb) (w 0x39a607680f71cd1 0x39c62d782050be1 0x82e2d7820b0bd9 0x2242739c0490019))) (q (q (w 0x12445864e758006 0x39e622f88b29cef 0x14fa73dc19f0575 0x385a73ec6a71cee) (w 0x6f416c82e10602 0x16d44868d249c2f 0x385e70b80389cff 0x32740c32f1b75)) (q (w 0xcc31f4e8381ee 0x13741eb8e6b1d0b 0x1064743c53f089a 0x3a042e38d4d07aa) (w 0x82c0064e659cca 0x3a260dc81829d03 0xe25c5c6371715 0x3a240064e8b8c6e))))) (q (q (q (q (w 0x4fc1eb42018402 0x106420a836f0b4e 0x399470f853f0a82 0x17ac12f85f0882b) (w 0xc5618a87bc9ccb 0x38126e1c2fb1b85 0x16bc7394e899006 0x3a3e4ba88b09d1b)) (q (w 0x35432a82e304f2 0x51424e85e310ce 0x2fb42a08e6b027e 0x111c3468349083a) (w 0x137402b8035161a 0x14fc1b78ab70832 0x1e4a20ac4151cde 0x45c3ce4e6b8506))) (q (q (w 0x1c840cb4e6f942e 0x3a4649888ea8e43 0x3a4e4638a25116d 0x21fa3edc7db10fd) (w 0x7e44894e95944a 0xc94193837706f2 0x220c25187da86ef 0x10023edc87f110e)) (q (w 0x128c1f28509131e 0xc9412581fc931f 0x88432241fd864e 0x34dc72242218c96) (w 0xbec15d43278bda 0x15e444b4e45851a 0x1dc26e4e979136 0x30ee61d88d29d33)))) (q (q (q (w 0x225247dcde311f5 0x378e450889b0aba 0x1502027c04f0019 0x14546614e9b9aa2) (w 0xb6406182e09d3b 0x3a8672088909d3f 0x23744778a0b1185 0x3a96750867a9d47)) (q (w 0x1fa753c6ad0d49 0x3aa616082bb0616 0x226c44a898f112d 0x22ca4c7c8931142) (w 0x3ab64568eab8aba 0x1374757c9711c35 0x1ef2730c4191cc2 0x3874758c65502ee))) (q (q (w 0x387a759c28d05fe 0x180c73f4e619cc2 0x39841de889110ce 0x2192730c8b31a9a) (w 0x1aa43424387870e 0x219a20ace61082a 0xd46fa4a7194e2 0x14fc2a08b0d1cc3)) (q (w 0x212c54d88629d6b 0x106420a8e869d6f 0x137475a8d4d07aa 0x105670f84191a9a) (w 0x3a1e45685791151 0x4e6427813910f5 0x18fe2f58e650c7d 0x2de2427c0f90a85)))))) (q (q (q (q (q (w 0x15744664a5394a6 0xcfc101800c9d73 0xa3c1ea835f005e 0x387c26e807300f6) (w 0x3aee6a68415065e 0x3aea2fdc5fb115d 0x83c1a34e219c42 0x3af613d86e49d77)) (q (w 0x39460f282e31ca1 0x26d2731ce6310bd 0x19524daca6f0c3e 0x11a46c64ebf853a) (w 0x10526c6c53f0a82 0xcbc73e4ec19c46 0x19540be8e509cfb 0x6642e3841d077a))) (q (q (w 0xd8c1198e2f0b92 0xa6c6c68203067e 0x39f420a8ec1065e 0x8dc3ff83269c5f) (w 0x81c07c89450666 0xc9c2a8833e864f 0x15046d5844d040e 0xc9e20a832f0a7e)) (q (w 0xa6c75d47ff9c5e 0x2d4614d8b509c5f 0x2672728c33d0be1 0x1f4e3e9827b05ca) (w 0x36524cec1810ca9 0xcbc7118d8d0536 0x2bdc0e24d95882a 0x39f657389fc838b)))) (q (q (q (w 0x22fc46c88eb0c46 0x2f644fd4ebb91ee 0x32b40be8e9f1bd2 0x10642e284dd038a) (w 0xdc70f836f1c0e 0x2c3419a8363046e 0x15047118d8d0666 0x36541a489450a7e)) (q (w 0x388419783bd064e 0x7163ff84150632 0xbb643e82ed10a1 0x22ba193cc79106d) (w 0xd8c346432f94de 0x1a341e98d988667 0x106630f8cd2882b 0x20a23ffccaf115d))) (q (q (w 0x31e67038bd997a6 0x23ba6caceb911d5 0x23d446188d10832 0x382c703845f0833) (w 0x37a670988ae9b33 0x1062705c7e312c1 0x146c66144199c0e 0x7141d8853e9c27)) (q (w 0x38863eb8de8838b 0x388e42a81af1101 0x3a7e1af828f1d51 0x3ae646584a3116d) (w 0x3b0642b8a9b1105 0xe2761cb7f1169 0x1b143994ec5909e 0xd1412e82129d8f))))) (q (q (q (q (w 0x112401c49bf937e 0x3b2e224800c9d93 0x13ea766c3550cf5 0x107c2d44ecf992e) (w 0x329c26c441f8b56 0x10bc29f4ca789c2 0x3cc221802e9da3 0xeea769c5410a7e)) (q (w 0xa7466e4ed587de 0xd1c1338dca99bb 0x3b2c29f4dcb8536 0x22dc2ae88bc9d97) (w 0x3ec7254ed79186 0x392e0148bb306ba 0xc8a34ec58d0d39 0x150276cc34f04fa))) (q (q (w 0x1ec2704edb81e2 0x13ec20784f49dbb 0x26e04d800c9dbf 0x1b7a483c519120d) (w 0x1f622b2c5670aca 0x2cec4484e879d0e 0x23ac5f086449dc3 0x3b8e03984e097c3)) (q (w 0x3b9605483ef0019 0x8663f182190a7d 0x3b9e27085190939 0xeae24184e70755) (w 0x340e4e689a91a05 0x46423f8bdf18b5 0x28e44af84610446 0x1f3c1208cdb16f2)))) (q (q (q (w 0x209c3f189a91052 0x182c2da42418d2a 0x8ac690460b879a 0xef454f81c49473) (w 0x2f7e28884d896f3 0x11ca66dc35719e5 0x11942da4cf3888e 0x6b431985be88cb)) (q (w 0x1eb62d687ac835b 0x20dc2bc8ab91151 0x1a32690c8ad10fa 0x11e42de4ee997da) (w 0x3bb6036800c9dd7 0x3b52777c12309b9 0x16f276ac5ad089e 0x1852778c63107d2))) (q (q (w 0x150230ac5af0536 0x27427a4ef381f2 0x81411e4ef5801a 0x15744534ef78332) (w 0x3bee55b84e09df3 0x3b4c0064efd823e 0x133c0338a3c9dff 0x263449744d589aa)) (q (w 0x373a497c3cb139a 0x24342b44a3d80da 0x13f426c490d8bfe 0x3c06412800c9b9f) (w 0x373e29f8ab71b9d 0x389268ac2971a29 0x22fc31686950482 0x22e42bc88bc8483)))))))))) (q (q (q (q (q (w 0x226c13e88709c4b 0x3c1630a800c9e07 0x1e4a783c2a7142d 0x9f40c6892f147e) (w 0x28fe5438ebe925f 0x1e4a75fc00700fd 0x302e4e689d11816 0x1d12784c1ff067d)) (q (w 0xf145f8474584fa 0x25ec6778a490516 0x1e9454886f70b6a 0x1fd2524c4b10f9e) (w 0x9741a04bf184fa 0x2f9460587d69e17 0x2f9613d819305ca 0xa62786c29b0689))) (q (q (w 0xa2435e4f0f80ae 0xf1426387930516 0x301c3b286bc898f 0x330e28c8cc28ecb) (w 0x2342788c45f11b9 0x12a42d24f1388be 0x306c1008e4c9e2b 0x32dc00385af1ce2)) (q (w 0x67c76a82931dea 0x39365a682928403 0x39c609181250579 0x60a77ac5af0305) (w 0xba45174f17841e 0x9c3dc856a945f 0x18ec68a800c8f73 0x3c6673c88b48c77)))) (q (q (q (w 0x159c1ac84c70dbd 0x26a433c86770446 0x3ec14e8a3c898f 0x1d9e3b38daa8acf) (w 0x2fb410088ff1c29 0x39342a0853f088e 0x2562100c3070a0a 0xdd45a78d1f01e6)) (q (w 0x1f9c41586971dc2 0x188c21788af197e 0x14fc0aa82010fcf 0x362416042018a82) (w 0x184448e88ff01e2 0x3b542238bed1dd2 0x141472685410a7e 0x16c40bb8b24947b))) (q (q (w 0xbec2798a87076e 0x80451e87e70caa 0x39342a0853f06de 0x102c5ef42018a0a) (w 0x2a82100c2010a0a 0x17241008f190d72 0x33ca100cf190b8e 0x2fb4341840b8952)) (q (w 0x56c5b847e78932 0x28f628f830700ea 0x24740e287e70d19 0x16bc2f081828fcf) (w 0x1bc08f800d0a86 0xda415d82c103be 0xa4c675802b1dd2 0x3ba42fa8aff19d6))))) (q (q (q (q (w 0x20144e687e70056 0x17242e38f190cb2 0x77e7688cbe80df 0x1f8c0378623115e) (w 0x3b82037c659100a 0x3a1a3f3c803130a 0x1964592c803130a 0x1be458820100de)) (q (w 0x10bc41387e3197d 0xc043f3865a8403 0x2de468e47e785c6 0x252c32284970c46) (w 0x201440589cd0fe2 0x172400c86590c46 0x33ce2e3851f16e3 0x3c643468d1d8bea))) (q (q (w 0x2dc65b885c69c2b 0x874121845d0d85 0x16d4323864513ce 0x202c4e687f11296) (w 0x188c32c8a67100a 0x247408385c90392 0x385435c868b0bea 0xc04770468b9e32)) (q (w 0x26144f381a903ca 0x8dc40588031296 0x385632c86230466 0x56c09387e701ad) (w 0x366c3118e1506d6 0x1bc78c81c50816 0x147c34585c90032 0x1f9a0adcd1d0b8e)))) (q (q (q (w 0x1a1478c47e78c46 0x2d2a0adc15b0d72 0x252c32389e70fce 0x188c00c880b0fe2) (w 0x171c2e48d0b0cb2 0x1a2c0ad85f5126e 0x33ca0adc8b11e32 0x792345c15b1706)) (q (w 0x146426c47e78376 0x14343b188a89697 0x22b445785f716e2 0x1a2c2e3815b0c46) (w 0x248c4f4415b9162 0x20143f181de8d17 0x1d8e5d687b083bf 0x1e9409b88290d35))) (q (q (w 0x11c3888c4301d2 0x6543ea86c70126 0x12c43b189cd0b6e 0x71a023c3cd04f6) (w 0x792074c25b02f2 0x6a413487cf15fe 0x1f6436689b51052 0x1bfc00641378bee)) (q (w 0x1c4662888a68d8f 0x1c423d8c2f5106d 0x20dc433889104fa 0x2f7c34683491b36) (w 0x102c6f047119bc2 0x1bc0ad81c50e22 0x205c5c71e32 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1144037462735388731),(2,224854557343762),(10,67707815720608279433494664),(19,224855228514332),(24,111225824470493449666609198),(30,117111142981787),(35,312048047472631414710563104723650218332009606267764756),(38,106664641708181),(39,106663500800151),(40,15167840403),(42,7158196988744320671892),(46,589434359556566214159681816629811368706070),(52,139103993036956),(55,9372063010259843063935),(56,959373384130732181),(64,954862087989067925),(76,421968579764885573702909716409178833223698),(77,873798943896707223),(86,7933005284084074922130),(90,117659959255191),(92,106389051217826611212771349),(95,9297996781647626756220),(98,117111142949015),(110,120410214858911),(115,900812290961055784),(116,12215214247),(134,57491017589530227767376192838092308498),(136,58488567355925535639224927048329166878),(137,1585320401457192989),(141,4612181473216781000734),(153,1603328201755893801),(154,544969643463688233),(155,6789163002237454999646),(156,56221765983595998583668789),(160,67707815720607179921850504),(169,871539107576435609500718923799),(170,123709488029849),(173,9372063010259842834559),(186,8560095491302897246344),(195,29017208394613598349262876),(196,487343506080382692734945417187550313021458),(200,2804202359321729925138),(213,196819963682851),(214,196821104582697),(226,129758010237125),(230,1540282755446382662),(232,208915598368821),(233,1148521271623303343),(234,436900846740611145),(235,37782510954696409239478325),(239,207272639578219),(254,6369414459848786694579663816376346),(256,210570100719723),(261,8781713157804248031390),(264,71939794188730202729169068),(268,1878121449526247531),(269,37782510954695859483664437),(271,819742003801809045),(272,202317522141229),(276,1450155),(288,70729539717111169002717256),(290,210015244132399),(294,63477776521376308217160503456598032408),(296,7969961813828573528213),(298,195720317870121),(310,210015244607550),(329,13020602547),(332,824258248618221716),(343,1540282755446251587),(353,6936804533563641110676),(358,16040812751),(361,11437553315291882373142),(374,100066833408057),(377,195720251088969),(380,29017651170518961221894172),(394,614073272288864169763793993876),(398,9187446923243293974664),(403,12618257545243579293751),(407,210022425419870),(409,139104060137645),(425,4685968442363786805298),(428,2804179850670448672796),(429,4575134837390646280220),(431,112162871140533),(438,138551150198964),(439,14228742341),(443,52174369245524134358627785200623632402),(450,2877975834164675854366),(451,6863008549519456444474),(452,215506963595273),(461,139650796044470),(462,1121514519010992287),(469,1468225710895726663),(470,15827675751098868072515),(479,210472778962622732014591377426),(481,69825297244233),(491,8597169143778255519902),(492,68310987331315434731651235),(517,628948502065710963468729835641),(522,76473265913203121821540508),(524,76170960720871012262994044),(527,1153049612812624032),(559,1040509),(562,195719311499332),(563,15034097867),(574,210015244394575),(576,210562315886642),(578,120409610879132),(580,15034179793),(588,140754468823221),(590,98966449619093),(591,1121500773102297254),(592,12987079838376353505357),(609,229254282010674),(611,1032479775680749674103241605157),(612,1531274456545533971),(614,118211795427476),(618,841827035144198526891679121442),(632,579420623739227658557720346708),(635,1013428126947401881),(644,12544348973408069525572),(680,13020651699),(689,1747605571018432571),(690,1747465381138309164),(691,8080642295315207233683),(692,208915598319661),(694,210015244525659),(704,188022595969103),(711,29017724957496355705962526),(714,495455338343505990),(717,104575662488404121520398365),(765,15704498285),(766,195720251088973),(767,195720250826797),(773,195721459048525),(777,16913375466),(778,1071985916682657955),(796,17047609578),(797,7932973754488771240105),(799,9372008968164296212682),(808,28991701042),(837,8523817030),(839,140754468831293),(841,210015244214319),(846,14093884489945751994399),(856,115464517409318824833572937),(857,207265324695632),(858,1053954476615459010),(862,213859441066002),(863,486435494503677972),(864,216058464321554),(865,2804125800877313556508),(866,218257487577106),(867,129205636841618),(868,224855362748446),(869,563010433809350736),(870,69826169782310),(871,229254013558834),(872,3514709),(873,9335124487216131555484),(874,229253677752355),(876,118211795656857),(877,145690391314460),(878,3350793),(879,213310356422684),(880,216059135492124),(881,217708402933788),(882,481930243662561321),(883,222656205258780),(884,1058466322579816607),(885,213860246470686),(886,208915598368813),(887,217708537167902),(888,1153060609539711192),(889,28454830130),(890,1067457028019355804),(891,28253503538),(892,28723265586),(893,855785096552505507),(894,11437553315291949621270),(895,15772041379),(896,3186967),(897,153387106943006),(898,23576045938027306682605586),(899,3514649),(900,2793753),(901,155585995964444),(902,7859159754946901352601),(903,15772082339),(905,3514711),(906,3514715),(907,123707340300374),(908,118211795820740),(909,25301082206),(911,3219749),(912,22971509232241996432949276),(916,1657385142522060869),(917,1121500773102297238),(918,8080529691030267969683),(919,3186987),(920,3219755),(925,1841999188716781608),(926,119855156830301),(927,195721458720809),(928,3449141),(929,4612167936026868097065),(930,227807264501303329713606271001),(931,3547445),(932,3383607),(934,3449143),(935,2941239),(937,3547447),(938,1860056470931521615),(939,3383611),(940,3416379),(941,1008926177526521949),(942,4612172441275964235802),(943,4686017980310755983416),(944,63477654977974575030106340879084773458),(945,4685968442363786780725),(946,15238762551872810606626),(947,8781708649257691070651),(948,3383643),(949,3416411),(953,3252551),(957,3449161),(958,3481929),(959,3210116318779153088562),(960,3187019),(961,3219787),(963,3318091),(969,27985068082),(971,544986138151632969),(972,3449173),(974,544986138151632964),(975,117658147291287),(976,3383639),(978,3449175),(980,3219805),(981,12654718649889257062408),(982,1058466322244468931),(983,13020618931),(984,83571004350517),(985,25636626494),(986,8670956121723435049160),(987,1585320401323032607),(988,37480242601799905119141916),(989,69826169782340),(990,6789217068525479542932),(991,27505239355246035083657239),(995,3514721),(996,959367887847751827),(998,66527701696548),(999,3449189),(1000,486439342995816521),(1001,13171222995747935125524),(1002,3136257270044453732370),(1004,25636626526),(1005,99140182313624897839464502),(1008,3383659),(1009,3416427),(1011,55617340003330373889319048),(1012,100065759666233),(1013,59379131383858),(1016,3481969),(1017,11437373172956055117849),(1018,27716632626),(1019,9298230999068712730826),(1020,37782916629923850497703956),(1021,9298230999067840258243),(1022,28412966877251568434323481),(1023,128650981179448),(1024,8043600154838470156311),(1027,68727597662264),(1028,762626076966171254961583095862),(1032,103366442524835),(1033,128657893744736),(1035,1544788004811014217),(1036,65289853509024612403929224),(1040,14056842373115293614154),(1041,4685968450061375037513),(1042,15772180658),(1058,125737435788852380123512885),(1062,819747494782476325),(1063,120410080764063),(1079,1153058407294886041),(1100,25390246315180194898550802),(1127,69827109306424),(1140,1765480878152605755),(1149,9372063005311704694879),(1151,112161730027669),(1152,98964167139383),(1153,100067638714425),(1154,6936795524714514554937),(1155,959377234703327385),(1156,1071986469458452675),(1157,66525956866098),(1158,68726657818669),(1159,206716306628633),(1160,215509513912350),(1161,2877989338365145890834),(1162,2877989343313283760146),(1163,1008922878186094661),(1164,1720444884026351671),(1165,15772377295),(1166,139104127639708),(1167,27716862022),(1168,2761035),(1169,2941049),(1170,2809977),(1171,4464391319804625436694),(1172,12101501001654058950681),(1173,1459212463790161989),(1174,2804202360970796040210),(1175,8458004990782845831264619978915877),(1176,24025849894),(1177,2878034374362090684444),(1178,563010433809088560),(1179,1139541013624758459),(1180,28413151353713248679927833),(1181,11437260579666835947561),(1182,93694961032856553415655449),(1183,3481957),(1184,486438793239928882),(1185,25300926532),(1186,14698373267),(1187,140203705983135),(1188,1531305793096949842),(1189,3481959),(1190,3210084785883971903511),(1191,102763159162152673310318617),(1192,8120729636),(1193,23892369444),(1194,140201558532283),(1195,140754468577483),(1196,130305752391836),(1197,131405465510046),(1198,563010433741979690),(1199,1630371791967707210),(1200,199018987479082),(1201,131404995747998),(1202,1342104578082299938),(1203,136903627808918),(1204,136903627808916),(1205,195718774595620),(1206,3383655),(1207,315282214042804244),(1208,15772065955),(1209,1121496924677259414),(1210,4464382312605236477972),(1211,572015982857044018),(1212,3137879),(1213,1612476688926130255),(1214,33551270581537759075598366),(1215,196819963994185),(1216,3088753),(1217,25300942918),(1218,3383679),(1219,3137913),(1220,69827109044280),(1221,1121523865061073065),(1222,3416405),(1223,623989487541891414415278374970),(1224,1067457028019355809),(1225,227806659927695040259314450457),(1226,486435494503718932),(1227,1932090974889607188),(1228,824258248953872534),(1229,25703686200),(1230,11946778787),(1231,123709488275606),(1232,1720444883154198590),(1233,959374484850303128),(1234,1153058408234655928),(1235,1121523864994226360),(1236,3416445),(1237,3121529),(1238,118761551667395),(1239,129207314800794),(1240,20737310770),(1241,66527835914278),(1242,572016533485371440),(1243,1139515171880214682),(1244,210015244501071),(1245,58829375586354),(1246,23891779620),(1247,579412764798977389192006615194),(1248,14315105791298295660616),(1249,195720250826793),(1250,1121515067961417897),(1251,3449209),(1252,118761551667401),(1253,38387453335714659312222246),(1254,3416421),(1255,572023680512278584),(1256,3416373),(1257,7139717694815128799159678312742937),(1258,1153058408301519029),(1259,24026603630),(1260,12987070831177568575520),(1261,113262516822174),(1262,572010485298987081),(1263,3137657),(1264,69827109437502),(1265,1720444883154165822),(1266,1148521271623344282),(1267,24026013734),(1268,24026013766),(1269,1720444882952609847),(1270,3136315827836806266900),(1271,231454580334665),(1272,25502392412),(1273,113263121064133),(1274,64079857665652720261169304),(1275,2892117),(1276,1585320401457192992),(1277,25502392380),(1278,196819964059721),(1279,60480387858500),(1280,572004986935435337),(1281,1657385143260258377),(1282,986405429537308824),(1283,1153058405952585881),(1284,1153058408301502617),(1285,1477234009930539076),(1286,14093884482798926389303),(1287,12986944727639021772832),(1288,69827109306430),(1289,3407993),(1290,3121273),(1291,544982289659494420),(1292,66526158331940),(1293,856686849419560108617013616683),(1294,8389361732),(1295,563008783468109897),(1296,1697907642758479892),(1297,208915598762076),(1298,1540282755446358089),(1299,195721459048521),(1300,12544200348022960726041),(1301,103366736655276494440292377),(1302,11363460092572981239833),(1303,11437526295343385714710),(1304,495455339148927049),(1305,12617964804669790674969),(1306,23891632196),(1307,3468379744108913549337),(1308,11476992165),(1309,195720318197837),(1310,8301940156211544694937),(1311,15705006227),(1312,196817279442985),(1313,15168102547),(1314,14295400517),(1315,195720318132297),(1316,8539208912552276859758279515250713),(1317,1657384043010400304),(1318,1657385143260422217),(1319,1121499673590669476),(1320,1148521271623344298),(1321,68726657941564),(1322,12544222867120810532893),(1323,1342130966160039973),(1324,1720444883825336407),(1325,196821105074246),(1326,59379131236388),(1327,25703579684),(1328,128655881027746),(1329,1053962723154034882),(1330,544983389372350514),(1331,8121057316),(1332,1531274456680013844),(1333,9187302805307043135638),(1334,17181958255),(1335,210015244607582),(1336,98967321829435),(1337,9187325324955051434148),(1338,12986944727639021772873),(1339,1531274456680013892),(1340,11364045560524539576356),(1341,1531273906789957709),(1342,28714607950778122295853074),(1343,544987237797478473),(1344,120408604082325),(1345,11363464596172608708628),(1346,118210789105823),(1347,15705333907),(1348,196819963797539),(1349,4464526443738177142804),(1350,4464526443738177118233),(1351,206716306645045),(1352,3449191),(1353,3137895),(1354,3137847),(1355,495441042678890537),(1356,1585320401457348681),(1357,196819963797545),(1358,1121523864994128056),(1359,23892697156),(1360,17181941979),(1361,230905965559902),(1362,210564866211900),(1363,72241988714110318246510746),(1364,195720317935657),(1365,15704744083),(1366,119861129764959),(1367,614082641722238621718240624804),(1368,959370086870974611),(1369,14020507397294648033377),(1370,24025849926),(1371,13624737989),(1372,118210990366873),(1373,4612122919274463854624),(1374,8523817054),(1375,563016481123303480),(1376,136904298913990),(1377,197369720045648),(1378,1711436584052023349),(1379,71335294344902343942168755),(1380,810733705035440277),(1381,23892369516),(1382,1603400228895096940),(1383,4685896365526550503446),(1384,15168102581),(1385,2877899259225504448536),(1386,495447641896403014),(1387,481936843014291529),(1388,8121073734),(1389,1540278906820042774),(1390,767549121371501735784722391090),(1391,572008835561701449),(1392,12765570287955625025562),(1393,572015983058468937),(1394,115153763410032676890648601),(1395,197370860806231),(1396,14497259589),(1397,1477234009796321350),(1398,837767947586076827),(1399,1891580569482674205),(1400,24026931270),(1401,1058470721700061338),(1402,188574767890526),(1403,15168135351),(1404,11363464596172608577555),(1405,140204713124078),(1406,23891124260),(1408,3394583760616230035526),(1409,3579082729299831832649),(1410,11363464597822077575204),(1411,17114710079),(1412,1148556460089524448),(1413,423386199232135218),(1414,128656686538949),(1415,3984766966139032322089),(1416,495443793270087730),(1417,1153061706165313710),(1418,140754602803387),(1419,102266796671027),(1420,140201558532279),(1421,112162871017627),(1422,1531274456948449353),(1423,14698406047),(1424,120410349232302),(1425,544985588395606066),(1426,207272975974527),(1427,1657393389530521673),(1428,118761685704857),(1429,112712626946228),(1430,1076488965346123938),(1431,69826370912318),(1432,21103725738328001154615532859653767208),(1433,544987237797404694),(1434,9445872488058130366619),(1435,11437233557518980341782),(1436,15906717853),(1437,1720475121737383995),(1438,1765463285496799278),(1439,981901272838471763),(1440,8670987641972017627331),(1441,7969898772228406386757),(1442,199023081144427),(1443,100065961246871),(1444,6789194545579271716903),(1445,117111478845593),(1446,118761685852355),(1447,1139515171880214698),(1448,1058450378654703779),(1449,9445854480257496055977),(1450,14130629346660748550169),(1451,1711436585126076507),(1452,9187383865151929393302),(1453,855787295844130979),(1454,12080996517),(1455,1153058407294771353),(1456,128657088421972),(1457,1540300897656692806),(1458,128106796474565),(1459,1720444883153936415),(1460,11437481256048577101871),(1461,25569148978),(1462,586854307718535750471763902618),(1463,9335110951675620638893),(1465,60480387940420),(1466,1135019818724262044),(1467,196819762733129),(1468,195728707903685),(1469,199018853261386),(1470,1720477324451766366),(1471,100064081469499),(1472,231461559689266),(1473,1917037),(1474,819747501359702073),(1475,12617996332615760011289),(1476,3579033167161190498332),(1477,9408902456310104449197),(1478,11437260581316170539046),(1479,1144037465285902431),(1480,981902375034560607),(1481,819754099503210553),(1482,1693453527530406009),(1483,98967321780281),(1484,1540282755714834454),(1485,136903627563161),(1486,1860034480564559925),(1487,25300713522),(1488,195727567003756),(1489,544996035299770424),(1490,8265123247402617921620),(1491,27505866598602031528951835),(1492,136343267483689),(1493,1531277205324841037),(1494,229253677801525),(1495,1153058408301519001),(1496,179774580604946),(1497,855786745484386458),(1498,8744603470484557111450),(1499,2804103275731411501080),(1500,1153058408100192409),(1501,25703366706),(1502,4685896378171135549490),(1503,7010591510958058045590),(1504,4612100394677042585650),(1505,1270046982970499095),(1506,119855291048031),(1507,1274554981986754578),(1508,22884794418),(1509,32038969397195177791340562),(1510,20871528498),(1511,210561980129335),(1512,963220717300663098372847288345),(1513,28253716548),(1514,1022421581367271574),(1515,38386272807148185243189276),(1516,25703579716),(1517,117661570228421),(1518,12544222869319833788441),(1519,123709353959620),(1520,111229809489688655219753066),(1521,27506124907062259125338139),(1522,4685954926615290355753),(1523,120410080764061),(1524,7932955736791659724953),(1525,218259165700130),(1526,139101912670389),(1527,118211795779737),(1528,227054654545973),(1529,3210053249690054672402),(1530,229254281846834),(1531,118211795673241),(1532,126038486647562444502089769),(1533,1153058409375523029),(1534,206720266993785),(1535,126039962567232326361038884),(1536,136903627808964),(1537,202317522280525),(1538,229262402215986),(1539,213860716535842),(1540,231453305249842),(1541,15384967394231975297060),(1542,7859159753297432559769),(1543,1769967986112372780),(1544,12101424440460393652249),(1545,195720317935661),(1546,123709488275604),(1547,6198790603742216781847),(1548,1540282755446382614),(1549,1071986469458256035),(1550,1153061703145193624),(1551,75264192528649149941842056),(1552,1153058408234410008),(1553,11274723365),(1554,15704514671),(1555,860289795624386715),(1556,1603340846676647972),(1557,3136257265096450080786),(1558,1121515067961442473),(1559,3579091739247999885385),(1560,3210102802481504731161),(1561,1153058408234410137),(1562,1121524415421087904),(1563,1153058408301404313),(1564,1153058408234295449),(1565,1144031967324389459),(1566,210015244525655),(1567,216059739791394),(1568,25692736060538478311809058),(1569,12618144956902162472982),(1570,12986944727638283100185),(1571,1477290084553793604),(1572,544985588529823794),(1573,210015244525647),(1574,118210990121110),(1575,140204713033953),(1577,12617996332616565317663),(1578,13245014476742516326422),(1579,1765480880367058974),(1580,68727597662268),(1581,12175256455500821782597),(1582,196271215050812),(1583,846835010684043062270151082008),(1584,1711436585125978189),(1585,115463853326510728799469599),(1586,1787975785941057554),(1587,9408897926320587399322),(1588,1144045709810909342),(1589,196819964125263),(1590,8670825501388973662362),(1591,9408686257138100986026),(1592,1657385142522028080),(1593,1531292598890307604),(1594,1711436583985127484),(1595,1139513522209980564),(1596,210573390069828),(1597,229253879095315),(1598,11363464596172608692259),(1599,105014636109986),(1600,140203705983159),(1601,140203504820414),(1602,1540284404982276118),(1603,1720444882751512638),(1604,1540300897656692758),(1605,8560194582591139020881),(1606,195717969240100),(1607,9408807852129016660127),(1608,1540284404982276166),(1609,1540284404982276169),(1610,1720444883825287255),(1611,13624737991),(1612,1387139475112747028),(1613,140204713017569),(1614,3468379744109651746869),(1615,75262569062031781549850772),(1616,851282594758877330),(1617,12685025454),(1618,8120844338),(1619,7859218306689590853778),(1620,1720444884026613847),(1621,130305551278274),(1622,851279295821291666),(1623,66527634686008),(1624,14698143891),(1625,136901614280841),(1626,14316384837782664077356),(1627,8744675526429528965284),(1628,918837140670292132),(1629,1062978718233223331),(1630,6789226075724734283926),(1631,199018987479114),(1632,1153058409375260841),(1633,117111478722713),(1634,15168135349),(1635,534854781291855223646099546248),(1636,227057674731599),(1637,572007186294095922),(1638,130307363242181),(1639,124808261599429),(1640,563009333559468105),(1641,495455339148910665),(1642,1711436585058918485),(1643,544987238065954889),(1644,76776087758507574677799036),(1645,1711436583582212125),(1646,986391685037899923),(1647,60480320749636),(1648,140204712927420),(1649,124808395817159),(1650,12986944728738600050713),(1651,8121049124),(1652,3984879570974465761305),(1653,15772377283),(1654,202317388046415),(1655,12618144951404268347417),(1656,12544348966810664149065),(1658,115465033918152339079446559),(1659,11363464596172743024660),(1660,113263322398919),(1661,70124486750212318741995656),(1662,1896067126008651798),(1663,213312571277340),(1664,94569275646117),(1665,15385413319322950934635),(1666,4685968442362444570665),(1667,878300893853974677),(1668,27985281092),(1669,11073953900),(1670,23019012146),(1671,195720317820963),(1672,68725986992201),(1673,64079857656643871671869592),(1674,855785096552456355),(1675,7859159751647963676825),(1676,117111478493332),(1677,911156513490054025686959767580),(1679,139104060137653),(1680,8265046638372344741912),(1681,136903627808915),(1682,1711436585125765173),(1683,7859128224800700661913),(1684,93090424327065194845323289),(1685,37782916625420250870333460),(1686,810737553594581141),(1687,968374537346662553),(1688,1148520721666203814),(1689,12987079853770187432016),(1690,118761685704863),(1691,131405465313438),(1692,140204444598497),(1693,140754602746007),(1694,70124745022643199228035208),(1695,131407344681151),(1696,1153061708111470767),(1697,140754603040975),(1698,5050790465048302566615113711018138),(1699,1135011022027194517),(1700,7010591510958326538409),(1701,118761685508249),(1702,14698578117),(1703,8560118005444689322021),(1704,102265051635863),(1705,309517653954686899411019513881),(1706,837768498012176421),(1707,563009333223899186),(1708,4612172457770517962802),(1709,563003285574426674),(1710,963839046244278322),(1711,1008923978503266354),(1712,972894630520987810),(1713,486439343130058825),(1714,495455338477723716),(1715,495455338477822025),(1716,896326019355865056621791903851),(1717,9445746394416530686152),(1718,7933027799882651680919),(1719,614085967338297850455674658953),(1720,1657385143260422223),(1721,118761685901513),(1722,88521290481813),(1723,963877533245440151),(1724,106665178718354),(1725,119860459299015),(1726,69825297104934),(1727,1013427027838517396),(1728,1008906383364194343),(1729,130306423758996),(1730,8744603467186022228116),(1731,103915929772194),(1732,873797844854939794),(1733,13135468919956313620525),(1734,120409745219756),(1735,71032472495102539003814066),(1736,4021732515179359797276),(1737,117111478493331),(1738,8634085149369223168093),(1739,264946674347497482404600463388),(1740,9372081025208444158152),(1741,139101912670395),(1742,539799590273130441112164728978),(1743,1657454962383003721),(1744,6936804533563976655011),(1745,1121513418693992617),(1746,140204712927422),(1747,136903627808966),(1748,136901614297225),(1749,129207314636972),(1750,4464548965035050205204),(1751,123709353566356),(1752,1878069771338784859),(1753,4300326452619072284963998948040850),(1754,855784546662473897),(1755,8560118008201522495624),(1756,1148531166959427742),(1757,1148556460089409726),(1758,118210789040275),(1759,113262516986039),(1760,968381133946601622),(1761,7010587006258986164374),(1762,1148531167496429742),(1763,118211795869897),(1764,124809067012291),(1765,4827755765672994872631162500858019),(1766,140203705950367),(1767,1013430327111753928),(1768,70125519893996081396629640),(1769,981888635099136155),(1770,118210788794515),(1771,64382531563124441716531250),(1772,842270998262964375),(1773,1711491017931202668),(1774,139104060276923),(1775,11946746019),(1777,9298167936026860560442),(1778,9187325324955051434147),(1779,572015982856822825),(1780,196828286599368),(1781,210022425419838),(1782,227064855650366),(1783,8080583733674698309778),(1784,128107534688453),(1785,963886880972759098),(1786,102265185853589),(1787,138554169565252),(1788,23891779652),(1789,138552223965370),(1790,9371954898027645567101),(1791,12214296627),(1792,9482747978299647369379),(1793,846776247694688313),(1794,206720401080441),(1795,16913350765),(1796,932350138709885086),(1797,229255557242922),(1798,136351657132089),(1799,196819762470953),(1800,986394983572717723),(1801,136903493329049),(1803,529900603504439915668638515355),(1804,968380584794800279),(1805,959373385405841557),(1806,828762948898160788),(1807,14698479813),(1808,228714123804872),(1809,954863187835650087),(1810,8265105225301822791752),(1811,71939351340772744383496390),(1812,1121514518004285595),(1813,197370860888126),(1814,8707921659766834151599),(1815,1058450378587398298),(1816,129207314530462),(1817,129207314432146),(1818,129207314636962),(1819,120409543893154),(1820,76776087826061569222434997),(1821,136351522816057),(1822,1148549312391004318),(1823,7158138430403755819156),(1824,98964435607611),(1825,129205636866194),(1826,846777347407683748),(1827,13209003792539359707260),(1828,824258248953856148),(1829,4442372647207249162317707989065892),(1830,972895730502377651),(1831,66527701794872),(1832,71335294344902343807885467),(1833,8670992138421866250388),(1834,15168192699),(1835,8707921672961711890605),(1836,8707723493685574607012),(1837,1585377026507522140),(1838,208922913775708),(1839,128656485163167),(1840,113811936993429),(1841,1135006073419169829),(1842,1062978719843958959),(1843,7822239212209657339963),(1844,589330793994154389098380648603),(1845,229253677801527),(1846,7859231816388424515733),(1847,544982289659494429),(1848,828761849185181853),(1849,106663500767381),(1850,1144037463138140328),(1851,131407344656581),(1852,2064511),(1853,6936804533563976687785),(1854,572017632325853257),(1855,563009331613098037),(1856,71939794188732401953521810),(1857,986394981894971547),(1858,139654017433759),(1859,210021755043967),(1860,226511610380409),(1861,1148549312391266462),(1862,1058470720022175893),(1863,9149855307327462588436),(1864,1612417324492259366),(1865,103371053738387420599713874),(1866,103370537094387093325103158),(1867,8265105217605241397306),(1868,118761551274137),(1869,120409006768279),(1870,123709353795737),(1871,616558220159672806966648078482),(1872,102266662002749),(1873,99141215376336719637872708),(1874,1711470125062791260),(1875,140204444491966),(1876,616558219569349973360910762130),(1877,138544975421525),(1878,138553498247253),(1879,1058463023441027221),(1880,6789217068525479567508),(1881,1121496924677275796),(1882,1053962722549907605),(1883,13208688510875542077492),(1884,1008922878185996369),(1885,9371999954916922163306),(1886,481930243796803625),(1887,954852741670437013),(1888,13208832627163129561174),(1889,139650191056955),(1890,986401581649322158),(1891,164381417816082),(1892,986399931912011934),(1893,120410416103570),(1894,1711436584051974189),(1895,118211124723862),(1896,1794123),(1897,120409611002028),(1898,8670956121172873871555),(1899,9298167936027800084552),(1900,11585118262331840045098),(1901,14698127507),(1902,117111143178397),(1903,128107534688406),(1904,1720477324451766382),(1905,117111143178387),(1906,7933005284633897877655),(1907,8006846305224648720539),(1908,139104060276917),(1909,196819964010575),(1910,959373384130699413),(1911,118761551306909),(1912,196821104910415),(1913,14698373279),(1914,8670771448846790983843),(1915,71335294173751263377039523),(1916,116556621946973),(1917,117111613096084),(1918,959378334483194011),(1919,986391134275387538),(1920,129204562968722),(1921,1008908583192756275),(1922,8781708631663558746258),(1923,36573142359167619555549221),(1924,7010609527555859275949),(1925,6936818042713390014618),(1926,846779545692692634),(1927,824258248618221589),(1928,138552827437142),(1929,138552693219412),(1930,1153045214162165961),(1931,71032730672951778725888163),(1932,2081020)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451806,get4 s2451806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30fc3ec87710755 0xbd40328a8d1932 0x26144f48837114e 0x274440588031296) (w 0x19621d5c659100a 0x196a388c87303be 0x29f46f547b18f62 0x229c4a783c50fb2)) (q (w 0x20dc17a8c7d15f2 0x252c4c289e913ce 0x202c401898d13a2 0xd243d8c7b1100a) (w 0x188c5ef87110d1a 0x1ae434787b094fb 0x188c53e8711140a 0x1ec60ef865a8d1f))) (q (q (w 0x171c0e2840b0d1d 0x102e0ad806f1e32 0x316c12287831679 0x27a43ec826d1896) (w 0x26142fe8cbf0c8e 0x1f8c68487f11296 0x20144058803139a 0x21c4439886b0cb2)) (q (w 0x61a122c3ab0c46 0x27a40ca845d08f2 0x252c2db85b50c8a 0x201440589cd0fe2) (w 0x17c02341878c46 0x15fc1e783eb036e 0x1dbc3ba87250d8a 0x1b9c37183a51712)))) (q (q (q (w 0x654121849b004e 0x1ca44f489e7031a 0x16dc2da86470c8a 0x61c4e687f11296) (w 0x11e31188051016 0x247408388670cb2 0x102c2fa81c90a5a 0x171c1fe8f1900de)) (q (w 0x1cec3c843ab8b92 0x90c23c84a50d1f 0x191c32289e913ce 0x1fc44a580210046) (w 0x19640c3c80b030e 0x1c442fa81c90b22 0xff420583ab0c46 0x11e62e3806f0b92))) (q (q (w 0x157c2c98a6f1199 0x1fc44c28645048a 0x202c4018047030e 0x91632c86230392) (w 0xf3c00b86dd0edd 0x54403083a50182 0x210c2da89e905ea 0x27344a587070046)) (q (w 0x2034023818703be 0x11e29688051016 0x19620c3ca8109b9 0x11e412284c5008e) (w 0x14b41d586230e22 0x56c20585f50392 0x17242e383fd00de 0x12c43b140479162))))) (q (q (q (q (w 0x16dc3ea85b480df 0x77e49b868882b7 0x1e5432285931451 0x1d8c5d687f50fda) (w 0x1e1c39c424584fa 0x102e5d883ea8757 0x1a145f6846b0a7d 0x11c45a44798d12)) (q (w 0x135630284d4808f 0x189c32087b71221 0x54e0a98c188b27 0xab460385b309a5) (w 0x28b436f46dd9932 0x181436e86de8dcf 0x16fc12186468dbb 0x1c464a587f10c4e))) (q (q (w 0x32392c0771a31 0x274006406b80d6 0x1ce6223853e8e53 0x3372159c2b31049) (w 0x138239dc0fb15e6 0x390433c47639bea 0x1e461c88f048f0f 0x51c2a38edf1d9d)) (q (w 0x29b44fe47b78292 0x231c4fe88b6945b 0x22e45ce886894fb 0x365447a4a8d916e) (w 0x170416587f495e7 0xa0c1a78b0e8597 0x1d9e226876695f3 0x37d23b1c7630a81)))) (q (q (q (w 0x2bfe2a084e1028e 0x15042888df509b5 0x1f8c5bd88ae961f 0x14fc2178659100a) (w 0x1d8a59ec91b1c0e 0x51c3534b7187ae 0x2e762a08b711713 0x14fc2ec81c517bd)) (q (w 0x171c02386bb173a 0x2eb631e86a6973b 0x15045878033028e 0x2e7430981c50d76) (w 0x2c3e59e85c7008e 0x3b7a1ecc29107b1 0x191a59ec541028a 0x2e763038a67043a))) (q (q (w 0x229a1d5c3ab04dd 0x16d46928461098e 0x27c44488603137a 0x131e40289a9139a) (w 0x2ec60a1814901a9 0x22cc58784c70cb1 0xfa41f3894c898f 0x9941668b20961f)) (q (w 0x11c26386a50d42 0x2c861328dc4898f 0x18f2374c6e90a7d 0x114a625c0350066) (w 0x24747344c519bf6 0x33ac29f80ed088e 0x1b1a63ec54116e2 0x3b5476f80a905aa)))))) (q (q (q (q (q (w 0x67c72242d59be2 0xdd4167887c8d8f 0x337676f86a70106 0x3401c81b907b1) (w 0x17742f080ed01e2 0x14fc2238ee9123a 0xf662a08ceb1236 0x219c454827d14c9)) (q (w 0x9f43674cf3914e 0x224445388671152 0x201463e86a705aa 0x11c26385c70cb2) (w 0x1b3e58b8cdc85ab 0x337644a8a65112d 0x34764538a651151 0x38343678cf319b9))) (q (q (w 0x1d2463e82d5162e 0x131c2e386591006 0xb5626383d9008e 0x20ca1ecc46108c9) (w 0x119644088631452 0xe2367ced50019 0x29e76f86cf014e 0x3474367cee709b1)) (q (w 0x328459e87af1c1a 0x1a34774827900a6 0x111c2ec8655038a 0x1504675853f0bc6) (w 0x14e16a85c7098e 0x172216ac2371635 0x187465f405380a6 0x196440287e3115e)))) (q (q (q (w 0x11246f744c7885e 0x1a9a224c0350012 0xd47044b1b872a 0x31f659c868c967b) (w 0x14c263c4c70a7d 0x61467388ae80a7 0x1b1e1b386c69943 0x14fc2488d3f0d49)) (q (w 0x33ce62786ab19bb 0x24f646c893d1085 0x151a68ec49108a5 0x14c4584d959bea) (w 0x35662ae8d5880a7 0x37866758e830a81 0x137a166c2cd1a7d 0x45c3dc4d959b2a))) (q (q (w 0x1ee666e86a0822f 0x2a4466ec9fd1149 0x233431688d29bdf 0x385664b853e9c13) (w 0x3a0e2838e6989e6 0x225208bc11709a5 0x45c53b4e679cce 0x2e6c4fa4117931a)) (q (w 0x3b561de8c009d9f 0x369a120ce250481 0x8643eb4ee79c2a 0x16b47394f0593fa) (w 0xa347598655197a 0x38a42a04f1b92e2 0x3c6e17f8f1a9c53 0x24ca70ace151c51))))) (q (q (q (q (w 0x6bc1694e2987c6 0x15c0c289ec85a7 0x27b61e582bd0576 0x30c2504c5211411) (w 0x14845d74c318506 0x61402b8e1c975f 0x1e644de8a691e3b 0x15744f8881b0f9e)) (q (w 0x14a790c8ad1e3f 0x37fc6af4f239e36 0x3c8e4488f231e4b 0x231a790cf21114d) (w 0x3c9e46b88b91a22 0x3c92794c28310fd 0x3c861848f271e42 0x225444983cb131d))) (q (q (w 0x14c79185c51e42 0x22b478f88a89e43 0x14c79282ff114e 0x33447948d589e47) (w 0x13b4097859899a3 0x206c40f87a50f8e 0x187408d86770af6 0x22546f9889b1bc6)) (q (w 0x381c791889d112e 0x25f208dc8b31e42 0x25ac2da89fd044a 0x1de43bb89cd12da) (w 0x3a8c58085770af6 0xf2c1f284a303aa 0x23bc46e84b11186 0x1dde22f88b483ab)))) (q (q (q (w 0x18dc1cc8143083d 0x3a9c35689d50d42 0x14c2e5851d0eee 0x3594454497d8236) (w 0x2c0645286030796 0x356644b8d671125 0x1a8430d8b01114d 0x25f42e287770d5a)) (q (w 0x1a824bec11b00a6 0x14c75386ad059a 0x3a8e28e89d49bc7 0x46c4be8de30eed) (w 0x181c30281168237 0xf2c4fe8d650fae 0x46c45941178962 0x8c411982c08237))) (q (q (w 0x17a41cd826704ee 0x29c0e18e730bc6 0x3c6c4b886550a7e 0xfc47268edf1be2) (w 0x14c28584f307de 0x37d472440a78b96 0x25cc2a3803503b6 0x36f40548c9707ea)) (q (w 0xa3432a85ad001a 0x70e02989710b8a 0x8c646983cb1189 0x38021cdce730f79) (w 0x19941cd85af18a2 0xfc41f78d3b0caa 0x3b7c2798e4d0a7e 0x178e02985cb0a16))))))) (q (q (q (q (q (q (w 0x1a843db8d4312b5 0x39a433186a50f72 0x14c2f185c50f6f 0x256e08d87770bc7) (w 0x22324bec2ff1d9d 0x16dc0c2897d05a6 0x1f5c3ef89cd0ea6 0x13cc04183db0b7a)) (q (w 0x29c2858edf1c0e 0x228402985cb10be 0x46c2f188fd0c46 0xa0c59842d392b6) (w 0x70c741888d11de 0x23f431188a1053e 0x171446181c90bc6 0x2b0420c41c380a6))) (q (q (w 0x70c703859507b6 0x188c16985c51186 0x178c4ad88fd11a2 0x24c208dc0530236) (w 0x1cac0d483751c56 0x198c3dc41c392e6 0x32169c0531cd2 0x144c26c44199dc6)) (q (w 0x188c30e88f68b2b 0x1d4e28b84d88bc7 0x8ec11c8ab10019 0x7141ea83d10c32) (w 0x34fa3efc9710ea6 0x217e35286a1167a 0x184c4adc1c509b1 0x14c2e585170fbe)))) (q (q (q (w 0x11241fc47df8236 0x3b8c72143f98f5a 0x3b9c76e83f90893 0x171470f80530b8a) (w 0x178c78243f980a6 0x3c423d6c8c511be 0x1eb431182411e0a 0x3b9c2968ebb19b2)) (q (w 0xfe430981c50b2a 0x14c3ef85c50236 0x2bfc33186a48483 0x17141208e1f09b2) (w 0x46e08d80530fbe 0x9065488def1d81 0x23721fcc60315f1 0x1eb646888c3022e))) (q (q (w 0x2fa3efc0351d09 0x3205fc8b508be 0x325c2d78ab19b7a 0x2cc6675853f0caa) (w 0x20543e78a271519 0x2a3630187871036 0x1bdc628c27d10cd 0x1e1c40d88a90962)) (q (w 0x229c4488dbd8c06 0x350c6e24de39166 0x38063528def9a82 0x14c1698e690cc6) (w 0x19941ca86fa85a7 0xfbc69d8039001a 0x2a405584f307e2 0x14c1698edf0a16))))) (q (q (q (q (w 0x180c5468d5885a7 0x186c3d6861b114e 0x9f40e5884a8df7 0x2a4437b89bd0b7e) (w 0x1e1c49a881b0f9e 0x22a42588e410c06 0x46c1698de28f5b 0x186c69c42d39e32)) (q (w 0x2a3654688a69097 0xf2c4c7884b1ac9 0x2a3444b88951126 0x3c64029811b0c06) (w 0x1ab453681169097 0x230c46e81d50b22 0x14c296884b11a2 0x2be444041179e32))) (q (q (w 0x36f444a886b10aa 0x14c2e283870c06 0x46c16981171166 0x7563db8052822f) (w 0x1f3c3dbcaa910a1 0xe1c30187871036 0x263e459884b90ce 0xb4c08b81d50b8a)) (q (w 0x45e08d80531e32 0x1652169ce1f0b29 0x2b9c4e688ef16f2 0x23741f289e90fae) (w 0x45c3bb88c311fa 0x3c5a448fd80a6 0xf9420282690b82 0x21c443484a31496)))) (q (q (q (w 0x1fc4548877b0c06 0x1f3c4de8185103a 0xf944524a8d9036 0x1c8c0db85c11553) (w 0x1bdc25d84bd0d82 0x26f4546827d031a 0x20743e78a910e22 0x180c0e487871036)) (q (w 0xf5c2268d9495f3 0x198c1ca83970072 0x187435086a7113a 0x2b0c4fe43d78c36) (w 0x224c44d84a307ae 0xb1430182d315f2 0x37d44d743d78606 0xe541cb84df0072))) (q (q (w 0x186c35086a70cc6 0x2de4593864511b2 0x206c40e87cf0fe2 0x22e446b87870946) (w 0x172c08d83d7112e 0x14c08b88fd05a6 0x6545e543d78c06 0xdd45468ed9031a)) (q (w 0x187435086a70cca 0x26f440a87570c36 0x12f466e881b0f9e 0x2a4437b87110976) (w 0xb4c3c3881b103a 0x22a44488b170c06 0x23f42e5811b07ae 0xb4e4598053022e)))))) (q (q (q (q (q (w 0x206c3e78b7909b1 0x14c30185170f0e 0x46c08b82d31122 0x37c426c411b9166) (w 0x46c2808f1903aa 0x341208bc053022e 0x21443118b7f0af2 0x22b445a88a910fa)) (q (w 0x1abc78d811b9122 0x14c08b80a70932 0x17dc5248828814f 0x214445788371d0e) (w 0x224445a88a9114e 0x20a40418cfc83ab 0x22bc6908e870386 0xb1445a88a9114e))) (q (q (w 0x7562e581d5016e 0xe6a169c6af1d45 0x3b7c29f81770772 0xbfc2e5865512fa) (w 0xb4c0ea828d00a6 0x29c02981170b96 0x1a2478a8bec83ab 0x3a6a1cdc6af0a3a)) (q (w 0xed424784530056 0x3b7c285853f09e6 0x29c0ea839b0236 0x29e02981170b96) (w 0x46e73486631541 0x75602985c5022e 0x22944548e7d1159 0x1264357839b8c46)))) (q (q (q (w 0x27b439c8bec87af 0xa344628c3b11a6 0x14c18485c507ae 0xf5e05381d5022e) (w 0x23144698cd311e1 0x178c75d85f70736 0x1d5e3578aa08e73 0x45c0ea83d70e72)) (q (w 0x75602980a70b8a 0xf5e02985c51c29 0x59c1418c410ded 0x25ac3ed85b5044a) (w 0x8963bd87cf0796 0x22e443f8b0f1831 0x16f42df82251c4a 0x20a43d28a9114fa))) (q (q (w 0x226a112c6231676 0x89444b88931cfa 0x11e2112c8b50c46 0xa7c11244798d5e) (w 0x17141eb82258392 0x14c23c81d5014e 0x2f2426740a7822e 0x107c4c8868483ab)) (q (w 0x172c73a86af0d12 0xf5e0538053022e 0x9f41e584a30efd 0x237c46288d311e2) (w 0x107e1cd88a310f2 0x14c1eb85c5014e 0xf5c2e281170236 0x14c08b875700a6))))) (q (q (q (q (w 0xcbc59d8e96814f 0x46e31182411052 0x1a941cb82651c79 0xcbe33484248483) (w 0x1aa435282410599 0x29c08b805315f6 0x1a142ec85428483 0xe640a386a915f6)) (q (w 0x1a94132824110be 0x14c0538afb0d52 0xf2c0ea40a7822e 0xb363548aa08483) (w 0x3ad21ebc4b11605 0x136408f81c5123a 0x2a8433184dd0a82 0x14e0298117014e))) (q (q (w 0x1bdc053c4b11151 0x16da08bcea51036 0x252415e4669843a 0x19c239cc2790c9e) (w 0x1f6e287877f861a 0x1fe025811f00fd 0xaf415f8dfb05a9 0x287c45742d580fe)) (q (w 0x2d1c27a485f914a 0x148c33848a38a16 0x23bc22f88f091fb 0x45e2ae81169293) (w 0x21944de82a709a1 0x1f3c08b864f18a2 0x1574752881b0f32 0x229208bc8ad114e)))) (q (q (q (w 0x219645682a79a22 0x45c0298a9d114e 0x20dc7208744822f 0xb8c44888671152) (w 0x2c5c6ae47458aba 0x22b44538745060a 0x1fe42658a1c8e8b 0x2b1440d86030dee)) (q (w 0x15744488b171c82 0x142c2168da910ce 0x212a265c2e3054e 0x1fe608b8b9b061a) (w 0x21c442086031aa5 0xb8c265889b1e06 0x12243fc8745114e 0x45c02987451a9a))) (q (q (w 0x9e416a8540822f 0xa9a16ac1171abe 0x229c02982d5153a 0x224c78f8cd085ab) (w 0x3c9c2588b030c06 0x143c29188a70aba 0x45c029867105aa 0x3c9444842d5915a)) (q (w 0x122460f82a68997 0x32cc02984cb1a9a 0x45c16a82ff114e 0x20da08bc8b3115a) (w 0xf9461842d585ce 0x231446f8849111e 0x14c33544cb9876 0x1fe635687768e8b)))))))) (q (q (q (q (q (q (q (w 0x212e08b851d0e8a 0x2fc350861b0f59 0x2fe339830d0616 0x132c350861b1601) (w 0x148405f44cb88be 0x229c08b80530996 0x2fe08b87f91096 0x1a82265c2ff0cd9)) (q (w 0x45c2c8852d0df6 0x1fe43bb80530996 0x22444258117017e 0x19ce78988d2817f) (w 0x2fc08b85070e89 0x34ea05fc1170ff2 0x141c27a8ac10d5a 0x2fe05f88b2822f))) (q (q (w 0x2f6c2498b3d0d4d 0x25da37dc42b085a 0x2fa3d6c89d0af2 0x17dc66942cd859a) (w 0x212e55080be8ff3 0x231c4668579026d 0x107a053c0a71196 0x20a437b80a70032)) (q (w 0x39d41868b171676 0x143c33840a78c46 0x107e24088a8826f 0x22b445787f91149) (w 0x188c438c8a70903 0x13ca4bec50b116a 0x264628584f51dca 0x46e47e82250235)))) (q (q (q (w 0x2cea112c46b0c2d 0x2c5c44888a7083e 0x4841b5441f916a 0x912235c2250d1a) (w 0x20dc43388a90962 0x91645a88a7115a 0x226c44b8df30f59 0x1eb45c182448f5b)) (q (w 0x3f40a382db04f2 0x2aac23580291aa2 0x107c18185410a7e 0x1abc73a88b50c46) (w 0x91616680bf1096 0x13ec01a850b19f1 0xa46a880fd09ea 0x150429f8aab08d6))) (q (q (w 0x2442122c0bf048a 0x1b0467785f70e22 0xa2414588331112 0xfa41f386f70506) (w 0x2a444f487a50962 0x20a441588a71152 0xb3445a86231676 0x15e45aa8a58883f)) (q (w 0x37cc41a887b113a 0x22d420f889b112e 0x2fc42586af059a 0x16c40bb82be883f) (w 0x14fc32a807f0772 0x107c17f828d0a82 0x228c70a4177848a 0x66c1dc85b0857f))))) (q (q (q (q (w 0xa347598e1d0caa 0x14fc03f82bf05fe 0x5de12281770a82 0x9160468c431159) (w 0x5da15fc3db1915 0x2fc35788b5014e 0x22d43d682cd1096 0x212c35782cd162e)) (q (w 0xc2c08d40a7817e 0x1abc0bb80a7116a 0x14c05f82cd1096 0x22a45738de8814f) (w 0x19c429188b5115a 0xb3402980a7060a 0x5dc05f884b0d5e 0xc341858e74814f))) (q (q (w 0x1abc0bb80a7026e 0xb3405f80531096 0x46e16688b4814f 0x1ba0bbc30b11f9) (w 0x219c45688a90af2 0x46c4488623114e 0x20dc122887c80df 0x188c59d88290f4a)) (q (w 0xaf2122c8a71152 0x14fc03f844717da 0x29c17f828d0a82 0x91444843b9817e) (w 0x5dc037811b0772 0x46c1cd805300de 0x147422684aa80df 0x49433585430b56)))) (q (q (q (w 0x1a14595891d0242 0x5de35784790d12 0x31c122cb470a81 0x119c1b78c1f1b52) (w 0x142c27a86710a7e 0x1bc70a80c782ee 0x2fc053805302ee 0x1f3c497896a8737)) (q (w 0x181c34b8829104e 0x219c3118cd30c0a 0xee41ba863a8773 0xc0c45288ad19d6) (w 0x31c08d8003114e 0x14c0bb82cd00de 0x22441cd80bf014e 0x119c1b7842c818f))) (q (q (w 0x142c338853f1966 0x38541468b308237 0x5dc063806f0236 0x1be05f80a700a6) (w 0x10ea053c4b11949 0x1c4c1d684eb0aee 0x31e3128910817f 0x46e31381b10b7d)) (q (w 0x2f020bbc06f1161 0x1af20d8c27d0aba 0x1b8436f89110236 0xe6e22d8c5a859b) (w 0x37921d6c29f1c19 0x13f427942918522 0x107e31b87908773 0x2db221dc27d1a55)))))) (q (q (q (q (q (w 0xa3c4df445b851e 0x1bc628986f088f3 0x219a3c8c58b1991 0xa0c1bb47ad9986) (w 0x17661f805c86ef 0x394a36ec6070db9 0x1abc378484b8b5a 0x21ee0558db88de3)) (q (w 0x304a44dc6ed1969 0x19c268489d8c0e 0x22743708c0f1147 0x157c26848fd9756) (w 0x5642d4406780ce 0xf9c585492f8a3e 0x13240ad44bb8976 0x26be51b887c92d7))) (q (q (w 0x1fe24dfc5c51981 0x3c409447f98c3a 0x32fc2fe843681e3 0xc242e2866c886f) (w 0x2144707887c943f 0x29f63ec88b49493 0x71a546c79909a1 0x71e0f781eb04ae)) (q (w 0x223212bc2831779 0xc0c0e04ac188be 0xb82562c2db05c2 0x2b9e14a82db1a8a) (w 0x56a57cc27b16d5 0x206c3e7879900ce 0x357c14086031bb6 0x22a445384b1115a)))) (q (q (q (w 0x113c2f94b019166 0x18dc106841f0b5a 0x2c0e2278ec4883f 0x148c3bfc5c50efd) (w 0xcc5818e369617 0x319a581c0f91c5e 0x107e20f829d01f6 0xe4587c3931605)) (q (w 0x2c0658088669663 0x109c383800f0179 0x34fc167848d0ea2 0x1a94625896306ea) (w 0x19435f83bd15f6 0x20dc171827b011a 0x26fc5af866d10fa 0x229425886a90b8a))) (q (q (w 0x3e457861d1ace 0x292405ec38f0d49 0x21444e187cb12da 0x229c45488af001e) (w 0x1aa434281df0bea 0x219c580865702ee 0x128c5618b76801f 0xa5453544278c3a)) (q (w 0x27344c688fc8d7f 0x1d461f28aea8e0f 0x25340d486bf10f9 0x2a4462189e70106) (w 0x5442cc49638f4a 0x5dc4b18aa294d7 0x2b541f383e90cae 0x22d431185790962))))) (q (q (q (q (w 0x22a445388ad001e 0x244404886c492c7 0x310c0d681ab0dc6 0x227409988fd00ce) (w 0x1f3c3cc87a51522 0x12c456a83e707d2 0x258c4288aa30af2 0x22d445686230af2)) (q (w 0x219c453800f1152 0x4ce1f385bc801f 0x84a0d6c29505b1 0x2c0c01c48fd9766) (w 0x11e24b1c41f1906 0x2a8e1af802f01e6 0x23d2561c4271149 0x3a47ac8c3084e))) (q (q (w 0x2b5632b8177198a 0x3ec1af84470a8d 0x16b42d7800d0e76 0x195c0bb800f15aa) (w 0x1cee354849881f7 0x246c580c41f1661 0xa451c8e9e9677 0xa3c23c8345005a)) (q (w 0x1a6e311869a9693 0xa3c539819f1da5 0x195c0bb800f06c2 0x2d5607d8ad50b62) (w 0x3aa40d082391a3d 0x2a1c5aa8b4901e6 0x3c147836115aa 0x2a1e07d865702ee)))) (q (q (q (w 0x20544c28c3d1169 0x19cc459855d0cee 0x2a1c56ace071292 0x297c4f14a8781f6) (w 0x6140b98b4f06ea 0x347c2fa8b391d52 0x22b407d8007051e 0x3c32b817706c2)) (q (w 0x3ec56a88b5150e 0xd84354868882e7 0x2aac7658e1693c7 0x1cac14783471bb2) (w 0x297e32b8177071e 0x297c109822b1c95 0x5dc147838f1b6a 0x217c47a422b8cae))) (q (q (w 0x16fc6a7864690bf 0x1f3c54887f1137a 0x22cc340881b103a 0x297e30e88ae91eb) (w 0xc2442f85c511ea 0x278c70383491d5a 0x5dc00780fb02e6 0x3b1c4b2485f8cae)) (q (w 0x24d41438285078a 0x23bc6ab8a1d12ba 0x217c40988eb110e 0x381c18c83491d5a) (w 0x5dc007817313c6 0x217e25880fb0cae 0x391a47ac9ed1dad 0x1e6c4b6893f137a))))))) (q (q (q (q (q (q (w 0x15c47a84d10f2a 0x1fc0af8b59057a 0x11e401580f9016a 0xaf40c2819f1546) (w 0xa3c115885f14e6 0x195c0bb817313c6 0x12c4007830901f6 0x8ae1c78d14816b)) (q (w 0x229c05a829110be 0x3c32b81770612 0x98c64040b582e6 0xbfc69880b50382) (w 0x3c32b817702e6 0xa3c17f8d311bbe 0x195c0bb800f02e6 0x206c5488a4884c7))) (q (q (w 0x22cc75588af1446 0x3c0b989e3115a 0x2d407d865702ee 0x3192007c8a704c6) (w 0x1bdc2678287050a 0x3c45440b58f32 0x3ee5e48a28801f 0x5ce14d829d1c65)) (q (w 0x19520efc1df0d09 0x8ec1b9417382e6 0xdce2e2866a84c7 0x8dc0d344798a16) (w 0x16b42d78e368caf 0x379c457417382e6 0x1fe447b485f90a2 0x22223fcc8f1118a)))) (q (q (q (w 0x11cc6cd48f58bee 0x188c24049358d1a 0x4dc2e287f98ff2 0x25760b9800f061a) (w 0x219c4288be5115d 0xc2c4f1c8b510fa 0x278c1b0881093db 0x13cc1f7800d13da)) (q (w 0x3c4ae8b9b0ff2 0x296a4aec8a702e6 0xe2c6a449ed9c56 0x27b44664a5b852a) (w 0x34541ba87f911a6 0x13cc1ed83b7001a 0x5cc18186710b8a 0x9da3fcc00f15ee))) (q (q (w 0x372c19f82778466 0x60473483f11b7e 0x13cc1db800d02fa 0x35a24f6caf7052a) (w 0x22ba539c5f50d06 0x1fe44f646cd8d9a 0x1fe60b98639001e 0x1fe44f6c24509e9)) (q (w 0x28fc4be800f12ba 0x2d4a3fcc173001e 0x9dc133495d8606 0xe410481bf067e) (w 0x26441f880ab1b7e 0x257414a84f309ea 0x1adc31c800f1b32 0xdca133c1730ff2))))) (q (q (q (q (w 0x5cc3fc8d990d6e 0x91450389e284ef 0x99c339827709ea 0x1fe435b8173001e) (w 0x99c2858d9884cf 0x1bc00781730ff2 0x99e1818c2c82e7 0x35f209bc30b026d)) (q (w 0x12b213bce671c46 0x18e6215842908da 0xe2339c29b0dfd 0x19cc4c846ff8156) (w 0x257678583448ff3 0x21424beca9516f9 0x142c61649e3835e 0x21e422f8876950f))) (q (q (w 0x34c433384f2952b 0x1a946408d3719c6 0x246c4384aa3871e 0x2bdc30d8ef31546) (w 0x3c0b9806f1902 0xe4c5818c4a9547 0x385256ac035128e 0x2bca551c00f1546)) (q (w 0x26a445986810432 0x381c1a485bd0fae 0x186c006829b03a6 0xe4420f86a7128a) (w 0x34ec3548ad50072 0x13d41ed83f107de 0x1bc551850b09e6 0x572007c00f02e6)))) (q (q (q (w 0x16ac2d2884f0a42 0xd946cd846f12ae 0x5ce35786890d0a 0x37a210ccac1111d) (w 0x34a2340c8291522 0x1a043ec484f84f6 0x255e35781de8d03 0x148461b85cb0cd5)) (q (w 0x8240ff8efe9547 0x8e40d241ff928a 0x22a46b388a4834b 0x1e7c1a34ac1914e) (w 0x2a9434c4af385c2 0xa7614e872c954b 0xc9e454832710f9 0x1fcc433472d8f4a))) (q (q (w 0xd843444b038e9a 0x2d4e22f88469693 0x3c03781731e31 0x296e1818a5a96ab) (w 0x255431a8e071581 0x3a9c08b86a10c36 0x2d5403781730d5a 0x129c2d24173801e)) (q (w 0x14745acc9551583 0x1bc75386ad02e6 0x21f2037cb55001e 0x80c1a2417384f6) (w 0x2dae0158b7496ab 0x2122204c4090b4d 0x237c43c888f0fe6 0x23f647e83468fe7)))))) (q (q (q (q (q (w 0x206a5b6ce7102bd 0xc9c453472d8e5a 0x2dd66d987bc864f 0x29025bbc6af0cd5) (w 0x6bc175808d18aa 0x1bb44e94a4187ca 0x1e8c3d289a90f8a 0x28c45c386270c4a)) (q (w 0x2b0c4544b7987ca 0x22bc2fc8ac3915a 0xdce28b837296ff 0x22ba5dec2650d49) (w 0x2ef43504ac39586 0x2f0666681c4977b 0x22944288a4110f9 0x1a82520c8371152))) (q (q (w 0x2b0a5e4cbbd0c7a 0x146c61b4bcb8a2e 0x2adc66685f297cb 0x2bfa609cab70bde) (w 0x145c3a24aff9c3e 0x25523a2c6a515fe 0x258c57fc6a10c6a 0x27123a2c7b90e8a)) (q (w 0x15c56647b98a2e 0x2adc2a24acd8f9e 0x2b36566881a8a8b 0x2cf41cc89db1a79) (w 0x14c1848b1f183f 0x30c4581881a9863 0x1bac353856306ea 0x15ec2bb861b0c4e)))) (q (q (q (w 0x180c5208b791462 0x1ab44568837003a 0x224443e82831152 0x1bea518c745114a) (w 0x1d14356801b0912 0x10ea244c51700a6 0x180c4338787159a 0xb8c24487b91122)) (q (w 0x14c51885170ce2 0x10ee3a286a91166 0x91621d824512cd 0x1d143548e13131d) (w 0x14c28d8671061a 0x3bbc0af4245848a 0x16b431a87668877 0x3842244ce370072))) (q (q (w 0x11343b385470b5a 0x19cc4b1869f12aa 0x9143a286ad16fe 0x1d9e4e68ba08df7) (w 0x1f5a4c7c7cf1379 0x145c3dc8a490ece 0x59449647678c06 0xd5c2b083e7097a)) (q (w 0x28744ff87eb001a 0x13641de83d114a6 0x1d9c433827b121a 0x145c4578a3f0c3a) (w 0x22a459d860310fa 0x1d1435686fb115a 0x19cc2444357848a 0xd5a25ec41f0913))))) (q (q (q (q (w 0x2dac53145619dce 0xe44104829b067e 0x384c2b38039001a 0x15844f68dc707de) (w 0x14046d38ad5097a 0x9143a286a906ae 0x8263a286a91166 0x9163a286ad16fd)) (q (w 0x14fa1abc38f12c5 0x12f6502851b0f6a 0x12f41468ee31e01 0x9141048e1f0e1e) (w 0x1d1435488b2848b 0x12f63a98245848a 0x91428b895b0ce1 0x15863a286a90c26))) (q (q (w 0x2bca2b3c79f05c1 0xa542d8818102fa 0x13720c0c38f15ee 0x12f41e881811d6a) (w 0x91428b8561060a 0x177429f41818412 0x7140068a430ac3 0x145c33884d907a2)) (q (w 0x82412281810e1e 0x18e65ed86388bbb 0x19946d484bd1236 0x91428b81810bba) (w 0x60610487450d5a 0x127c0c342459dce 0x9146e38b1910f6 0x6045cd850112ce)))) (q (q (q (w 0x2a6443441818412 0x270c073885a8413 0x39e5f0864510ce 0x9164568a4d1149) (w 0x224225ec6bb1629 0x19622eec8b30eba 0x21d2359c5f70d66 0x217444f888b07f2)) (q (w 0x1aac55043f991f2 0x1d165cb89748df7 0x1d4e35081810d75 0x23b23aece1f0ec5) (w 0x230446d88f3084e 0x37a23b3c8f30bee 0x1ed632c880b1296 0x1bd23b3c1810ece))) (q (q (w 0x250c32c46f59672 0x1f428187b48fd7 0x12c1c881ff169e 0x138426c8763023e) (w 0x14fc58680330a82 0x1aec5e4485d806e 0x217601b818110ba 0x21ee19a89590d19)) (q (w 0x12446408ab70ec5 0x140c0a28039168e 0x15043b38e6909f6 0x1d9e42e853f192e) (w 0x217646e89fd1185 0x243646c89fd117d 0xe3c5a78e771345 0x1504079887b1902))))))))) (q (q (q (q (q (q (q (q (w 0x60445849598a7e 0x2e223b3c76712b7 0x1ed445849639896 0x14fc64b83b90302) (w 0xbf416d43b98ece 0x107c019875c8ecf 0x184419947b58772 0xee46d587530667)) (q (w 0x268c31a8b009347 0x375c43349a38772 0x195438782791206 0x16bc3468349156e) (w 0x1d740768de1123a 0x22cc1dc85410a7e 0x180c3c34a319346 0x26a451888910f0f))) (q (q (w 0x268e4d18659100a 0x38a2518c9fd112d 0x26cc60185bd0486 0x90e251822118e2) (w 0xa3c6c783930911 0xee46d5835d005a 0x2f42244c9a30f6a 0xbbe04682ef166e)) (q (w 0xee44b88de10eb9 0xee2244c9a30912 0x224a3aec75d1676 0x186c42e87871462) (w 0x26a458781470d4e 0x1964405894b100a 0x15043ae8dcf0df6 0x25c424483b91236)))) (q (q (q (w 0x15043ae80f7001a 0x60445883b919d6 0xee65658ca681ef 0x329a244c51909b5) (w 0x1a323aec02b07aa 0x175446c47879656 0x118422e85968bab 0x1ed668582c088c3)) (q (w 0x2bb47748bed1b09 0x21767748b390c2e 0x1a3432d85f51285 0xef43ae8d9b1206) (w 0x3cc6538e771902 0x14fc07b89450a82 0x3dc65383bd1bee 0x224e2a080f3128a))) (q (q (w 0x27fc3a483e715b9 0x9ec2da861d0f96 0x236c44583ad06ea 0x11d46e38c81067e) (w 0x39dc43d8d9b1af2 0x3cc1de83d1161a 0x1b3c29f89450eba 0x23cc2fb80f70a82)) (q (w 0xee2367c18110ea 0x3cc4af87e50f9e 0x14fc2a08945085e 0x17dc36788f90c3a) (w 0x3dc0c0889311e6 0x1c440fd85d28773 0x65c38e872f0c3a 0x22bc20c8a6702ca))))) (q (q (q (q (w 0xe440e487e31d92 0xcfc55788051016 0x8e42178661042a 0x1fa42fa8225045e) (w 0x347c4ac853f01f2 0xa7c18c854106c2 0xee407b8907051e 0x10fc25e44198302)) (q (w 0x14fc270818111fe 0x7fc637443f8a82 0x12f668e8b0883ff 0xb41ae81ff1d92) (w 0x14fc2a080f9087e 0x10640c083b9051e 0x10661c88f0886bb 0x8e44ac89051c9d))) (q (q (w 0x347c6618d8d0bea 0xf541af83bd051e 0xee61dc80f706ba 0xf440c084bd0a7d) (w 0xd741dc80f707aa 0x2d2c502435d92b6 0x2aac07e43b981ee 0x2c3423580350052)) (q (w 0xee41ae85410a7e 0x11ae1de8df6887f 0x604458843f0772 0x15044b18762887f) (w 0x397c42e44bd86ba 0x11ac75a85410a7e 0x12f41ae843f07aa 0x3da1aec95b01ee)))) (q (q (q (w 0x137221fc35d17be 0x10ac08e815d0192 0xd4253848f0b4e 0x184c21f8b0d038a) (w 0x14442a086fb0a7e 0x3a0208ec0f706ba 0xa43fb8619089e 0xbbc2b1435d8056)) (q (w 0xcc20f80fc887f 0x33ac22483b888d7 0x18dc58443b9823a 0x1b9a2b1c181097b) (w 0x22341778c0305ea 0x228446e884710ee 0x2112177cb1711de 0x1c3c00645d39a12))) (q (q (w 0x227c73f88f88d9f 0xccc07e46e790ea 0x2c1c2e940fd805e 0x13fc36787eb10ea) (w 0x61c34685f50bb2 0x60407e87250242 0xf541e883bd023a 0x14fc2a083b901ee)) (q (w 0x15c1d68e8e81fb 0x2c12199cd190f5a 0x196440289d11846 0x219c09c88b1075b) (w 0xccc18981e71c76 0x8cc11b865502f6 0x1c3c3468b170692 0x14c017891d0b5e)))))) (q (q (q (q (q (w 0x3f407c80ed001a 0xef408e86750a82 0x3dc1dc83d507a2 0x12f401c40ed8302) (w 0x3f60768181023a 0x398a199ca9f1835 0x16e44ba8d55069e 0x27345c98b171d6e)) (q (w 0x2e54405894b100a 0xd3c02b8d18869f 0x20144e683330c36 0xbc00c83f9172a) (w 0xef428c87250c72 0x7aa1a7c05307aa 0x20ba2e9c1990626 0x20240d78857087e))) (q (q (w 0x2c5c5c28d81070e 0x174c20d84dc870f 0x16fc0d482ef070e 0x1d243d083330c36) (w 0x26a44e887f11296 0x20144058803139a 0x14c09583bd0cb2 0x8561ea80dd042a)) (q (w 0xbbe47c86030dcd 0x60428c8d4b069d 0x3438780ed161e 0x3dc1dc83d101fa) (w 0x260c5ca434f823a 0x103430d817b0ba6 0x13cc584865507b6 0xd3c03e821509fe)))) (q (q (q (w 0x1c3c06e802905de 0x2c3c00680530b5e 0xef408e80ed01fa 0x3dc1dc83d507a2) (w 0x37608e891b0302 0x71c43383ad0271 0x17d434683491b0e 0x22c433a89030fd6)) (q (w 0x180c45940ed8626 0x106c58d80ec81fb 0x12c71884dd0c6e 0x37844a28d9316e2) (w 0xef408e81810a82 0x37400380f70772 0x3b425e811c81db 0x3b43a941398302))) (q (q (w 0x18d4658803881db 0x4e408e80dd01da 0xee41e88e4301bb 0x2472076c11d01ee) (w 0x2fb46c9816101e2 0x378403980f71dd2 0x3b408e8563000e 0x3dc1dc83d501ba)) (q (w 0x3746588e3081bb 0xd7206ec11d01da 0x18dc235800d0b5e 0x240c5d140ed8066) (w 0x2efc45983f90c06 0xfec2148019019a 0x267c24b80530c36 0x51c0a285a70d4e))))) (q (q (q (q (w 0x127401c8b0f02b2 0x3b40c0851109b6 0x3dc37d891b19d6 0x33608e80dd0a82) (w 0x176477b82690c95 0x27343f883330c36 0x196c18888051016 0x1c3c24e890301aa)) (q (w 0x14fc2238ceb1afe 0x60417781450dd2 0x4fc1b685a7092e 0x2c3c07b85110a82) (w 0x37437d811d1236 0x3409f85a7082e 0x144406683bd0072 0x1bec48d8ceb01da))) (q (q (w 0x47406e854101ee 0x33608e8ceb1c86 0x1444066804b09b9 0x33606e80f70a82) (w 0xe540df829705c1 0x3b61098a5081bb 0x7bc0d482e31365 0x52435340f183d2)) (q (w 0x1a2437a868481ef 0x1acc49084a4823b 0x17f4409897b086e 0x4e62588a35078a) (w 0x299a0bdc0cd114d 0xb345f986070316 0x6061f380950126 0x62e4488bf110cd)))) (q (q (q (w 0x252c4bd81811831 0x1e840e684b11016 0x16fa0dfc6591006 0x12c45d581810c4e) (w 0x202c4a58805131a 0xf9c04a89150cb2 0x1664087809307d2 0x1f1c5348c19039a)) (q (w 0x200c406898d0f42 0x1b4a04ac659100a 0x119c6e841819db6 0xa3c1b081fe83d3) (w 0x2fe1e280be842b 0x4e2134c019183d 0x1f8c4e688eb05e6 0x1e84405894b100a))) (q (q (w 0x65a09cc6591006 0x1b0c39b8a550e3e 0x191c0e5821d04de 0x339c2fb85fd02ce) (w 0x1fc4402898d139a 0x187449886591016 0x1964405894b02cf 0x22c409c88af032f)) (q (w 0x5ec11f852d083e 0x8fc0b388ac85df 0x5dc32c880b1296 0x2520b3c8af019a) (w 0x245204ac1bf0abe 0x13a404985c1017e 0x1fa205fc57b0962 0x2fc16782e304d2))))))) (q (q (q (q (q (q (w 0x2542bd86c90f12 0x1a9c1ba813510a2 0x2eac141897b114a 0x2244456887d0ea2) (w 0x59c2e686371636 0x14c11f80330a5a 0x202c4a5877d101a 0x1e84402898d0e92)) (q (w 0xbbc0bb86591006 0x256066817b0962 0x22a205fc57b18a5 0x2b42404167812a) (w 0x251401985bd07b6 0xe44353861b083e 0x1974405894b02ce 0x2b60bd82151206))) (q (q (w 0x219a0bbc7b111d5 0x6dc3918c3f0e0e 0x28c18b85bf0392 0x2014405894b1152) (w 0x340b281770cba 0xd941b182e3090a 0x7fc69882e1053a 0xa5430d8d3704be)) (q (w 0x5ec05682c51902 0x8fc0198037042a 0x2561c8841f012a 0x25604a83911b75) (w 0x2734056c2f31149 0x6020bbc659100a 0x60631b86a704ba 0x119c0f48d6f0845)))) (q (q (q (w 0x3ba418941b786de 0x6fe286841103da 0x346a0f6c0951121 0x56c1e686c3011e) (w 0xb3c09a85b5113a 0x273411f887d10ce 0x200c3a4880b0fe2 0x22b4481865b100a)) (q (w 0x41c32a897104f2 0x16bc10586d30bea 0xdd458d8033006e 0x23e31b86a704ba) (w 0x338c7348dd50a55 0x6fc27a41ff819a 0x240c167808309f6 0xa0c09a88511dd2))) (q (q (w 0x1964401874910fa 0x38b422381ff00a6 0x23c71981810ac2 0xdd4130825902f6) (w 0x18dc58d81670d4e 0x7b401b8095098e 0x23e26386371612 0x22c204ac3db15d5)) (q (w 0x23e066806f011e 0x29920b3c3c71265 0x1884359418184f6 0x7362bb81cc837f) (w 0x1d9a0f6c2890ec9 0x232a0ffc28d013e 0x6d42df41398272 0x7361f481cc842b))))) (q (q (q (q (w 0x4e6066852d0271 0x202c0cb85f70e21 0x4e445388af0cb2 0x4e645888a9019a) (w 0x38c20c0c2e90301 0x2cc20cbc08f128e 0x65e04781970c6a 0x4e2130c08f0071)) (q (w 0x6dc4284197832e 0x1d4414188a5026a 0x151c1ba88ad1122 0x65c029808f184e) (w 0x33432c880b0efa 0x33ac0bd83fb10fa 0x1720dbc1390d4e 0x25345d58911173a))) (q (q (w 0x2a2409985bf036a 0x2fc4488283039a 0x252c3f8880f115a 0x12c440187a11016) (w 0x21f432c8805131a 0x6dc0cb817b0c36 0x23c6e286a680bb 0xdbc21188a482f7)) (q (w 0x27c293853f08ce 0x27f42df81a905c2 0x9843d7861b019a 0x5ec0298ceb07f6) (w 0x1964405894b032e 0x23c6e2813900ba 0x4e448d88a900ba 0x4e6313821480bb)))) (q (q (q (w 0x5ee37685651135 0x313202ec05d1161 0xf6c56c41978142 0x15020dac6a70c36) (w 0x6d427d81b7828a 0x2c7c02e808f0072 0x131a02ec08f0072 0x1bc458805d1236)) (q (w 0xa0c448405d819a 0x23e32c88050f26 0x22a4453887d0962 0x1f8c7688b7a836b) (w 0x1720e6ca130bf2 0x318210ac8b319e6 0xbdc41b42618c12 0x73410a426990a2))) (q (q (w 0xfd20e6c8b1115e 0x13d427d850519d6 0x2746c4421580ba 0xb8c48187e903ce) (w 0x96409a8851124e 0x18dc353837513b6 0x224414181b70072 0x85429f844f0106)) (q (w 0x3345808053036a 0x2c6a04ec1cd10fa 0x1bfc10a41358c6e 0x29c45341b7826a) (w 0x4cc0f680cd014f 0x200c4d4894b02f6 0x196430d88051016 0x224445380391b9a)))))) (q (q (q (q (q (w 0xd5c06688b31152 0x6dc02e81350d56 0x73448d81cd013a 0x151c2828c96813b) (w 0x5240a384f509f6 0x1743528bbd0072 0x6d46a08b1280bb 0x2740668b0100ba)) (q (w 0x73404e8d43039a 0x334037405d9162 0x4bc167405d80ba 0x187c65f409d8262) (w 0x4c631a83f4819b 0x28aa099c69f0295 0x8e4017417b8972 0xa3c15e8cb900f6))) (q (q (w 0x6de3578684836b 0x2a845f686670579 0xafa0e6c07b0056 0x29dc6488597077a) (w 0x20344c687a10f8e 0xab20f3c8051006 0x16617a828100b2 0x7b60cd81bb03d5)) (q (w 0x79a10acf1111bd 0x12c446a41e78ade 0x17402342598966 0xa7632983ba808f) (w 0x2db215fcf1d09a5 0x78c16c80d71762 0x146c693867103b6 0x35e146830500f2)))) (q (q (q (w 0x234200fc413003d 0x1d6c47388ef0a92 0x8740e5872083b7 0x72e2db86471a1e) (w 0x29aa0f1c3a507d5 0xf8c48942e98a9e 0x181467f42ef87be 0xc4610f84dc85ef)) (q (w 0xcce01a89f31b4d 0x259c188c5010622 0x2f94181834f89b2 0xd5e28083730cde) (w 0xac1aec07d12d1 0xc440548da716ca 0xe7a1b6c5c512ce 0x11c401b8d151a3e))) (q (q (w 0x2d941d789f3001a 0x259c05480ab09e6 0xd5c35485c50cca 0x259c188836d0a02) (w 0x2d52054cc010b8a 0x17dc32243118536 0xdbe5e288ac86db 0xe1e0168b651801)) (q (w 0x13ca1d2cb831499 0x369a1c3c501070e 0x128c3f7877b188e 0x188c45288ad074a) (w 0xee63398786875b 0x128c2f185f716e5 0xeb447888c511ee 0x11c41e9800d0772))))) (q (q (q (q (w 0xef403b806d005e 0x1aa41c38c0112d2 0x171405486d90d5e 0x14041a7406d86ae) (w 0xd3e691835c8153 0x1a3432a85af1671 0x87c019827302ea 0x25a46918cad1ce6)) (q (w 0x369c206834f0052 0x19c418180a907a2 0x1b43ed85011316 0x1f2036cc0112ce) (w 0x151445541759a46 0x49409f815e843f 0x2ecc6a38340824b 0xd3e70d82bc827f))) (q (q (w 0x229a060c7090181 0x96459f43578aa6 0xe1e1e588c286bb 0x22421d6c80111a9) (w 0x96446343b99d86 0x30ec02e825986ba 0xc9e3d2832686bb 0xf1e4658917099d)) (q (w 0x22ca1efc77b1821 0x1245ba43e38e7a 0x153445940498f7a 0xf1e25983c687eb) (w 0x2fea1fcc51309b9 0x17444243fb8b96 0x10362bc856f111e 0x173a209c05d1155)))) (q (q (q (w 0x106e21984178c5e 0xf2c47381db1439 0x50c5b641db9192 0xc2c146831d17d2) (w 0x107e03184d0863b 0x2962211c6b70cdd 0x8ec64d4429930e 0x9ec686443799c2)) (q (w 0x12e42c18ade887f 0x32242c18af488d7 0x152425989928903 0x13ac1d48438890b) (w 0x43625c8583021a 0xaa408a822706b5 0x17dc45f435b855a 0x78400f84f8897b))) (q (q (w 0x143c18e8d2f0146 0x180c5ab401f826e 0x7861798888826f 0xc7654c89f71639) (w 0xbfc43e44c78a92 0x1dac4c2876089a7 0x152414787c30f82 0x199c21644db8966)) (q (w 0x15c15e8cb30cca 0x13a626784d1077a 0x1e544c287690ec1 0x136c2cb849709d2) (w 0x15cc25984c7114a 0x1bc45388ab0a92 0xbfc4f644c7851e 0x14046008471036a)))))))) (q (q (q (q (q (q (q (w 0x134a26dcd1f06c2 0x11c448e81b510be 0xd8426e84d900f6 0x134e68f86a9116a) (w 0x73428b891d1585 0x136c454857909a6 0x131c68f85f5051e 0x1abc45686a9116a)) (q (w 0x2f2c26c41cd86c2 0x1b40da860f08e2 0x347c2fa81cd0612 0x22b435488b5098e) (w 0x2d3a0e6c3610d5e 0x3fc01981470426 0x1cc03d860f08b6 0xa4473d82bd036a))) (q (q (w 0x1ce14783610612 0x28e403d8d9d169d 0xd8415d82bd0f92 0x247442f41b5851e) (w 0x22d435788ad0ae6 0x1ec26e42918d52 0xbfc333887d0522 0x22ac68f8073036a)) (q (w 0x22b41b084c7039a 0x1ce35488b50d5e 0x188c34a8a8d1051 0x22ac2a485730966) (w 0xaf403788a700ae 0x22d4039830b0e1a 0x1abc1478361115a 0x23fa039cb490d52)))) (q (q (q (w 0x6d626c84dd08e2 0x4a20e6c0370741 0x2cf4352429182c2 0x134e356866a898f) (w 0x136e251854d0d95 0x94e34a82530d31 0x2262274c4131169 0x464c82a9022a)) (q (w 0x9044524001831a 0x321c4bc8c888553 0x44612981108a4f 0x1a9a2a2c2fd17d1) (w 0x17446a45478422 0x23a434e89108ac3 0x159608c86dc8ac7 0x6822bbceb90b2d))) (q (q (w 0x11bc30b41a18472 0x15ee2d284990d0a 0x174e2a6882116ad 0xefa304c20f1e19) (w 0x133c678806300b6 0x127a1dfc4b318e6 0x32f401981490382 0x34ca310c28d05fe)) (q (w 0x234c46588c91d72 0x18e63d58c188c5f 0xdba332c5731159 0x28a441b436f80de) (w 0x1ace25988aa8d3b 0x1b2e4e6898d12d5 0x28a44c687c31cb5 0x21f449c88368d9f))))) (q (q (q (q (w 0x32a2369c8a910ce 0x30bc45246dd8c46 0xcfc0a383a08dcf 0x117c46143a1868a) (w 0x2ce460e8c348dd3 0x1a945908635091a 0x1bd60db8521189e 0x72a2bbc5771195)) (q (w 0x25920e5c89d0c0e 0x17dc4da89611436 0x1b1439987850872 0x2b8429b804508fe) (w 0x5bc413876b0fc6 0x188c4f486f70d2a 0xf3454884b313ce 0x205c649416f878a))) (q (q (w 0x1bfe1c58c6c8df7 0x1c1e2f684910be1 0x1c261418bcd1719 0x73238ec28f0689) (w 0x3bac32241cd806a 0x464615471f8c4a 0x32642d980590562 0x159202cc06505ea)) (q (w 0x16450b894f0c9e 0x263403282f50c0e 0x166487880513a2 0x1f122b2c6af175d) (w 0xb4c2e543df87be 0x1aa435245b38996 0x1d417e82bc8e47 0x70e04181c280eb)))) (q (q (q (w 0x2202392c02b1ad5 0x1cde44a88c7146e 0x32359c6b3114d 0x152445540a5814a) (w 0x22aa39ec8ad114e 0x12cc41f47518a82 0x12cc45b47539076 0x9f437c475b9176)) (q (w 0x1d862198d968ebb 0x11e623c86a91169 0x3a2a16ac2d510cd 0x1a7445347638c6a) (w 0x1d9e700811c8d3b 0x1c962d4872502b9 0x20dc43382f110a1 0x1e165a9884885e3))) (q (q (w 0x16a639281430b51 0x3042392c48d0b49 0x28120b3c26b02ce 0x2f02135c53f156e) (w 0x2bdc33880d5083a 0x32b463e4787860a 0x28c3c3407d80fa 0x64c3e989c28f0f)) (q (w 0x3e40af878710fa 0x61c2a0805700ee 0x1404600896910a2 0x219c55086af00da) (w 0x1eea0c3c8af00e6 0x61c4548579077a 0x1abc456805d116a 0x1f20c3c8af1542)))))) (q (q (q (q (q (w 0x61c26c84e10a36 0x296203ec073128a 0x3004454853f0402 0x309435788ad115e) (w 0x61e550805d116a 0x128c41587f106d9 0x145c45488a514b2 0x61c75a84dd12d2)) (q (w 0x22bc45a88ad184a 0x1f455086af00ba 0x8dc15c836a80fb 0x109c4624187824e) (w 0x1f603e806e8403 0x8de0158b391dd1 0x220a1b6ca8107f1 0x21f2206c887081a))) (q (q (w 0x31742dd42d585aa 0x16ee2808422884f 0x19c23c3c6b717f5 0x23da3d5c06f0a26) (w 0xf844e942018402 0xb9c0468b37170e 0x86610c827b0f0a 0x1e1626c83bd17a5)) (q (w 0x27ec1aa82190a36 0x1d343d289a90f8e 0x1ba44148827105a 0x33641008579187a) (w 0x1f410a89491c0e 0x1adc336421980ba 0xd5603e805d0f56 0x1adc10c85170cd5)))) (q (q (q (w 0xc2454a806f0f0e 0x1f402e83550606 0xd54186830906da 0x208c374421980de) (w 0x80670382010c46 0x25241008c010429 0x71402e807d0b2a 0x1f430982190b8a)) (q (w 0x145c211420180de 0xd5610085ca8433 0x25942ba84c10b35 0x1cbc37586bd004e) (w 0x1e1a013c76d0ede 0x1aa4335436d80da 0x9ec0c98a5c8847 0x137403b80688cd7))) (q (q (w 0x57a374c51b00fa 0x3540698bb100ee 0xb945fc40d385b6 0x32ac2f5415f84f6) (w 0x19c23b7cab70ff6 0x1e414c47878a36 0xb740be8cbc8f57 0x15cc41f47ad8ca6)) (q (w 0x2bfc75347b19082 0xbac43e47c18d5a 0x22a2175c83710a2 0x20e23e4c7a5144a) (w 0x3a542768a25011a 0x14602880b08fa7 0x20e442087b11531 0xfd61fa8a748f63))))) (q (q (q (q (w 0x313a3d8c7b11091 0x2ba3edc6ab0e4a 0x1c08240af800e 0x1fde00380fe820b) (w 0x2c2003c0070205 0x2407f40b18012 0x26004810281ff 0x3201dc03b0019)) (q (w 0x3d4006404b8096 0x36077800c81eb 0x1bfa077c28d0a89 0xa3403a4103852a) (w 0xd561aa804680eb 0x72a2a2c29f0e89 0x3042684025804a 0x72e35486a28183))) (q (q (w 0x122e255848b09e5 0x302a37fc6ab1c01 0x17c15647458c9e 0x15fc672405f8502) (w 0x20260318a8a9003 0x1b52407cf1b00f9 0x1ba3a2c18d0e8a 0x6455b48139c26)) (q (w 0xdac0e2823303de 0x137429f891d030e 0xc3403e86e909b2 0xf5a119c51b1d32) (w 0x1ab455143d78a92 0x154c57281368dd3 0x5bc26748178ade 0x12cc36e88290f32)))) (q (q (q (w 0x3a9a0b7c5730a92 0x15cc4ee48219bde 0x146c68348238a92 0x122e236848a907f) (w 0x21162898c010b4a 0x19e2423c149015d 0x26a43c989bd054a 0x454639485d939a)) (q (w 0x26ac66d411586b2 0x18c4635485f8cb2 0x51407f48759372 0x5143fb4877809e) (w 0x163467a414590ee 0x21ee1de895090ef 0x213e13d89b1109d 0x1d2a442c2c90f25))) (q (q (w 0x7142ca474b82be 0x222e17e8c0c838b 0x224e6e381970071 0x12e42c2808b09d9) (w 0x225676a85b48b0b 0x134e28e85c509a5 0xefc1a886010cfd 0x26344d487930512)) (q (w 0x28cc44443518aa6 0x23621dfc8bf1086 0x1f4c46a860199aa 0x1f5c3ee89a90e26) (w 0x37a2278cde909e2 0x226628e85070f82 0x13bc1d685311445 0x335445d43ad87ca))))))) (w 0x17e45bd83ad116e 0xeb64d487e3077e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6247190154822971281194417232568344),(1,1144037462735388731),(2,224854557343762),(3,981886984288174235),(4,981891933634003099),(6,873801142919995547),(7,136904231837908),(10,67707815720608279433494664),(15,9187487473233670086809),(18,13578406980193733632028),(19,3858471302541530364795837063407987886681055266),(24,111225824470493449666609198),(29,13020446739),(30,117111142981787),(35,16644907227),(36,524942193923226597285644402839),(37,106663500800149),(38,106664641708181),(39,106663500800151),(40,1017931175744962711),(41,15638159546),(42,7158196988744320671892),(44,4464603009330090254361),(46,2089179),(47,11363577186163292930067),(51,12544222866021097578525),(52,139103993036956),(53,873797844385079445),(54,1139547609352544425),(55,16711901396),(56,959373384130732181),(57,139104932552885),(58,846777347407585433),(62,139104932937947),(63,116558635663509),(64,954862087989067925),(71,102262702227511),(74,1477290085694742601),(76,421968579764885573702909716409178833223698),(77,873798943896707223),(78,11437233557518980227103),(82,873798943896756375),(83,116556353429554),(84,9187446939738652983448),(86,195726492393557),(87,963859941059395735),(88,963877534856052887),(90,15533946489698748350519),(92,106389051217826611212771349),(94,140754602647735),(95,12618009843415447429151),(96,227806659927695028712764506120),(98,117111142949015),(99,215511728504862),(102,199020128329802),(105,4543794605697034579797667990388872),(107,75263897371723026096529561),(110,1148518522038804630),(115,7464808218182211396388038044926060),(116,12215214247),(118,631420149132809441467375648930),(119,968378385771700377),(120,70124191552760944002015342),(122,873801142920011931),(123,140203705753751),(125,3394583760614417907737),(126,2064493),(127,981891931754954907),(129,1058448729051619482),(130,981886984288190619),(134,31608786783903552322944493797692688067226759446546),(136,520009945263184042463947184488336725475358),(137,1585320401457192989),(138,6896328777757587974243245244186668),(139,140204444491991),(141,24025358371),(142,1153060608532758708),(146,123157987205275),(152,9408915967108852539586),(153,77682892826165798889537686),(154,140203504623791),(155,208915598680155),(156,24025423919),(159,76169337240741745947525269),(160,67707815720607179921850504),(162,119857237680279),(169,58492968638809528051769987190646603800),(170,123709488029849),(173,13134568215973757943826),(175,15385557452094957854761),(179,446464590070512387798063428206291318964249),(183,572010485097619541),(185,12214247475),(186,75263565330328048379297941),(187,109959283826773),(189,12618009845614806229017),(192,544983389372342325),(195,103916332425365),(196,487343506080382692734945417187550313021458),(197,227061634859090),(200,2804202359321729925138),(203,118210990170265),(208,130303403532450),(210,130304208838818),(213,196819963682851),(214,855786745887121574),(216,4612122914325990432821),(218,1067471873238204571),(219,139104932954337),(223,66527634784335),(225,9187302806953491521559),(226,9187541526327622066389),(227,70124486759215669169111176),(229,1148557009912447166),(230,139651869827254),(232,208915598368821),(233,1148521271623303343),(234,414377900465750066),(235,37782510954696409239478325),(237,9298167939327140249673),(239,140754468823227),(240,13135135722855268425782),(241,12027664488512367419461),(243,7647042885508448553198579452928085),(244,70125962633868248935350408),(246,70124486763725866201800840),(254,6369414459848786694579663816376346),(255,855784546662342809),(256,136904902926505),(260,106392851634418116744413236),(261,8781713157804248031390),(264,71939794188730202729169068),(266,139654889914454),(268,76776087826061569021255864),(269,37782510954695859483664437),(271,109964384485466),(272,202317522141229),(274,130307833028780),(276,1450155),(277,9408681751889541669027),(280,1144030867007455301),(281,626472923591306703037158203545),(283,139103925870749),(288,414377900465791026),(289,7464813135786007812217464670109724),(290,1657447821597327468),(294,63477776521376308217160503456598032408),(296,7969961813828573528213),(297,210015244501039),(298,195720317870121),(299,572008835225968695),(300,119861130461267),(304,208915598581837),(305,1135037410910306460),(307,1121515067961434281),(308,92369178271801),(309,986405429805744280),(310,210015244607550),(315,64079931448118265894387796),(328,67706782585846011698282644),(329,13020602547),(332,824258248618221716),(334,909835989534924979),(339,109959552180309),(340,900770508713902130),(343,1540282755446251587),(345,1058453127232397461),(351,841854844054084389118438572069),(353,6936804533563641110676),(357,15238622938635363082263),(358,886388644986017123067207319570),(361,9335174021312796876981),(362,100067638968377),(372,12986944728738532925465),(373,100066833662009),(374,100066833408057),(375,2693544415626187227154),(376,98967322034233),(377,195720251088969),(379,26039132188),(380,29017651170518961221894172),(392,846779545894019226),(394,614073272288864169763793993876),(398,3579091739248268320841),(403,15533122396944147349598),(407,616564567167862796102271443080),(409,9187446939738653106335),(423,64382458077957500022702242),(424,8458074322074691276818527331770393),(425,4685968442363786805298),(426,128658498609352),(427,116556621914203),(428,2804179850670448672796),(429,6247289200000490015721345511735332),(430,117661972283475),(431,112162871140533),(438,76775977069035933232963753),(439,1121519466745684063),(441,1153058408100339881),(443,6368941558291520307449680810426386),(450,2877975834164675854366),(451,1135017065582338117),(452,215506963595273),(461,1486237360290619461),(462,1121514519010992287),(464,76773726363573865208463530),(466,1657453313115562057),(469,1490718417781882920),(470,38094200168906127284084881530868762519555178946642),(476,139650460467263),(481,69825297244233),(483,841866934382277266126244896853),(491,436899197473169481),(492,23891517517),(495,13023761644145871233049),(497,138553095626845),(506,12987642788330043269193),(508,136904298897556),(509,9445854480258301493416),(516,8302007721203085123744),(517,25994783138088236209160210),(518,1008923976489754678),(521,2089050),(522,76473265913203121821540508),(523,1630362445917315146),(524,9408686257138100986029),(525,1630362445917413455),(527,12544200348022960529433),(529,1148557009912398040),(531,563009331613106212),(532,1697926885688483927),(539,140204712927405),(541,1008925078082298014),(543,188571747541045),(548,1058463023575351477),(557,71637488735172821102379162),(559,1040509),(560,1585320401457225797),(562,841863306497923736609925775414),(563,15034097867),(565,69825095983177),(572,9335174015815238623358),(574,210015244394575),(576,572017631923200022),(578,240187873819958729394325061657),(580,959377234703098004),(581,972895731039404229),(588,140754468823221),(590,98966449619093),(591,1121500773102297254),(592,12987079838376353505357),(605,51682885525554),(606,128656283115592),(609,229254282010674),(611,1153061706232447158),(612,1531274456545533971),(613,1153058409375260853),(614,118211795427476),(617,1148554809278275753),(618,841832173337226838494251679778),(621,4612181473766536863817),(628,1032282),(632,38884340971904802608688478204340191314),(635,1013428126947401881),(644,12544348973408069525572),(659,572007186294095894),(674,6198650977310227185684),(675,77077802713590413867303084),(680,13020651699),(688,140202094575702),(689,970660447901479771122325479470),(690,1139547610023387289),(691,64684541936387269961408664),(692,208915598319661),(694,210015244525659),(699,106393737222305467727577172),(701,9445872500154570285228),(704,188022595969103),(706,1540281106178498585),(711,29017724957496355705962526),(713,118487717330021039177695310),(714,136904298897604),(717,104575662488404121520398365),(724,77379554463060219112448152),(729,77380587629357578770096296),(733,76776087826061569155571896),(745,37782916796577929981739082),(746,109416420715180136038219818),(750,9297996742058094010394),(753,17047568495),(765,15704498285),(766,195720251088973),(767,195720250826797),(768,114856586903455313508876373),(772,1058449279075770522),(773,195721459048525),(777,16913375466),(778,1071985916682657955),(784,9187302806956243435679),(791,871586562711576488783878529108),(796,232759024658426817720713641992),(797,7932973754488771240105),(799,9372008968164296212682),(808,28991701042),(811,103915929796773),(818,123153825914971),(820,195720317902893),(821,486433843424174121),(825,15772115107),(832,1053959973971681374),(837,8523817030),(839,1517740015546105896),(841,210015244214319),(845,210015244501054),(846,12544740816812556042293),(856,115464517409318824833572937),(857,14631469139),(858,1053954476615459010),(862,213859441066002),(863,9187320822454331687062),(864,216058464321554),(865,2804125800877313556508),(866,218257487577106),(867,1139511323186798761),(868,224855362748446),(869,15385070996816761626652),(870,128651384045606),(871,495205335633680028474997645337),(872,3514709),(873,64684246774956993242955861),(874,229253677752355),(876,118211795656857),(877,145690391314460),(878,210015244476503),(879,213310356422684),(880,216059135492124),(881,217708402933788),(882,481930243662561321),(883,7379134530330896818261),(884,1148554809278267545),(885,213860246470686),(886,208915598368813),(887,217708537167902),(888,139104932864213),(889,28454830130),(890,633902378470289159070693400759),(891,28253503538),(892,28723265586),(893,3579091739248268337225),(894,11437553315291949621270),(895,1148557008972816567),(896,3186967),(897,153387106943006),(898,23576045938027306682605586),(899,1062978719843999914),(900,3025545283704615002150),(901,155585995964444),(902,7859159754946901352601),(903,15772082339),(904,28522151983),(905,3514711),(906,3514715),(907,123707340300374),(908,118211795820740),(909,25301082206),(910,846779546430947482),(911,202334165368911),(912,22971509232241996432949276),(913,140204713124030),(914,1153052911347630287),(916,968380583385440407),(917,1121500773102297238),(918,14057382854552695062613),(919,3186987),(920,3219755),(923,529902416745590835237903548441),(924,102765631471777038054629427),(925,1148557009912422581),(926,123159933780061),(927,195721458720809),(928,3449141),(929,4612167936026868097065),(930,1878047777616207907),(931,3547445),(932,3383607),(933,11474847708468532912169),(934,3449143),(935,2941239),(936,1261658),(937,981901277200539672),(938,1860056470931521615),(939,139104932864219),(940,3416379),(941,981901280421765192),(942,235300991754293),(943,4686017980310755983416),(944,32342123319908009335046172),(945,140203773485214),(946,15238762551872810606626),(947,9445881522744974565556),(948,3383643),(949,3416411),(951,76171108344370895294890181),(953,3252551),(955,2080893),(957,3449161),(958,3481929),(959,1121515067961319577),(960,3187019),(961,3219787),(962,231461694906476),(963,1121523864859771033),(968,227057674674255),(969,27985068082),(971,544986138151632969),(972,3449173),(974,544986138151632964),(975,117658147291287),(976,3383639),(978,3449175),(980,3219805),(981,959367338091905177),(982,1022418282765156502),(983,13020618931),(984,871586562711576482183587266584),(985,25636626494),(986,6936791021113813442668),(987,195724344918069),(988,1121513418693976233),(989,69826169782340),(990,6789217068525479542932),(991,27505239355246035083657239),(992,1148554809949561019),(995,3514721),(996,1896133097176055881),(998,66527701696548),(999,3449189),(1000,486439342995816521),(1001,103370537094418979632111698),(1002,3136257270044453732370),(1004,25636626526),(1005,1148557008301654223),(1007,17047609503),(1008,3383659),(1009,3416427),(1011,55617340003330373889319048),(1012,100065759666233),(1013,8121057348),(1016,3481969),(1017,767599599042507517036168462398),(1018,27716632626),(1019,981874339568910491),(1020,9187537012830779170999),(1021,9298230999067840258243),(1022,28412966877251568434323481),(1023,128650981179448),(1024,12987079838376688607257),(1027,68727597662264),(1028,36573400627103147153924121),(1031,9335174018013054017704),(1032,103366442524835),(1033,136903895982233),(1035,4612122917624861073433),(1036,65289853509024612403929224),(1040,9445881520549239988407),(1041,572010485097603145),(1042,15772180658),(1055,75263639117312591165358229),(1058,9445854485755993956552),(1059,963875334557728919),(1061,1058470717337813140),(1062,819747494782476325),(1063,3136315820689108410393),(1070,1878069771338661941),(1071,563016479579480093),(1074,123158725107797),(1079,1153058407294886041),(1080,1053965472335724654),(1082,210030746918991),(1083,14094852773211485650975),(1085,13221437476),(1090,1878046128818544679),(1093,7859159752747676745881),(1097,968391031363322009),(1098,1603418370971705452),(1100,13209017311585317363899),(1102,23891189805),(1105,12544200348022960726045),(1127,69827109306424),(1146,128655075156022),(1149,9372063005311704694879),(1150,70729171052474814881349786),(1152,98964167139383),(1154,6936795524714514554937),(1156,1071986469458452675),(1157,66525956866098),(1158,13208922716750010499178),(1160,215509513912350),(1161,2877989338365145890834),(1164,1720444884026351671),(1166,139104127639708),(1167,27716862022),(1169,2941049),(1170,2809977),(1172,12101501001654058950681),(1173,1459212463790161989),(1174,2804202360970796040210),(1175,1153045213155156121),(1176,24025849894),(1178,9335115465171859439803),(1179,1139541013624758459),(1180,28413151353713248679927833),(1181,11437260579666835947561),(1182,6288126397753543026389018359554098),(1183,3481957),(1184,486438793239928882),(1187,140203705983135),(1189,3481959),(1192,8120729636),(1193,23892369444),(1194,140201558532283),(1195,1139547610694820027),(1198,846779546229661850),(1200,199018987479082),(1201,140203437318299),(1202,1342104578082299938),(1203,136903627808918),(1204,136903627808916),(1206,3383655),(1207,315282214042804244),(1208,15772065955),(1209,1121496924677259414),(1210,4464382312605236477972),(1211,572015982857044018),(1214,1400721750908461150),(1215,196819963994185),(1216,3088753),(1218,3383679),(1220,69827109044280),(1222,3416405),(1223,28253855780),(1224,1121514518205620386),(1226,486435494503718932),(1227,1932090974889607188),(1228,824258248953872534),(1229,25703686200),(1230,11946778787),(1232,1720444883154198590),(1234,1153058408234655928),(1235,1121523864994226360),(1236,3416445),(1238,118761551667395),(1239,6715038229029508833305),(1241,66527835914278),(1243,1139515171880214682),(1245,58829375586354),(1246,23891779620),(1247,1153058407294886057),(1248,14315105791298295660616),(1249,195720250826793),(1250,1121515067961417897),(1251,3449209),(1252,118761551667401),(1253,38387453335714659312222246),(1254,3416421),(1255,572023680512278584),(1256,3416373),(1258,1153058408301519029),(1259,24026603630),(1260,12987070831177568575520),(1262,572010485298987081),(1263,3137657),(1264,69827109437502),(1265,11274739751),(1266,1148521271623344282),(1267,24026013734),(1268,24026013766),(1269,1720444882952609847),(1271,231454580334665),(1272,25502392412),(1274,64079857665652720261169304),(1276,1585320401457192992),(1278,196819964059721),(1279,60480387858500),(1280,572004986935435337),(1281,1657385143260258377),(1283,1153058405952585881),(1284,1153058408905482393),(1285,1477234009930539076),(1286,14093884482798926389303),(1287,12986944727639021772832),(1288,69827109306430),(1290,3121273),(1291,544982289659494420),(1292,66526158331940),(1294,8389361732),(1295,1153058407294869673),(1296,1697907642758479892),(1299,195721459048521),(1302,1612429421200465993),(1303,11437526295343385714710),(1306,23891632196),(1308,11476992165),(1309,195720318197837),(1310,8301940156211544694937),(1314,14295400517),(1315,195720318132297),(1316,196824796561515),(1317,1657384043010400304),(1318,1657385143260422217),(1319,1121499673590669476),(1322,12544222867120810532893),(1323,1342130966160039973),(1324,1720444883825336407),(1325,1121499123834806441),(1327,1917039),(1328,128655881027746),(1332,1531274456680013844),(1334,17181958255),(1335,210015244607582),(1336,98967321829435),(1337,7342868654175400082033182226890859),(1339,1531274456680013892),(1340,11364045560524539576356),(1341,1531273906789957709),(1342,25637666910),(1343,544987237797478473),(1344,120408604082325),(1345,11363464596172608708628),(1346,118210789105823),(1347,1121514518205628585),(1348,196819963797539),(1351,206716306645045),(1352,3449191),(1353,3137895),(1355,495441042678890537),(1356,1585320401457348681),(1357,196819963797545),(1358,1121523864994128056),(1360,17181941979),(1361,1153058408905638041),(1362,4686036004055584063548),(1363,72241988714110318246510746),(1364,13422485575),(1366,119861129764959),(1367,614082641722238621718240624804),(1368,968382784556425378),(1369,14020507397294648033377),(1370,24025849926),(1371,13624737989),(1372,118210990366873),(1373,4612122919274463854624),(1374,8523817054),(1375,563016481123303480),(1376,1153045214162182345),(1377,1053965472469942380),(1378,75262642858015275777015958),(1379,71335294344902343942168755),(1380,810733705035440277),(1383,4685896365526550503446),(1384,15168102581),(1385,2877899259225504448536),(1387,481936843014291529),(1388,8121073734),(1389,1540278906820042774),(1392,12765570287955625025562),(1393,572015983058468937),(1395,75262642876032423065501846),(1396,14497259589),(1399,1891580569482674205),(1400,24026931270),(1403,15168135351),(1404,209462468468789),(1405,140204713124078),(1406,23891124260),(1413,136902687924377),(1414,128656686538949),(1416,495443793270087730),(1419,102266796671027),(1420,140201558532279),(1422,1531274456948449353),(1425,544985588395606066),(1426,207272975974527),(1427,1657393389530521673),(1428,118761685704857),(1429,112712626946228),(1430,1076488965346123938),(1431,69826370912318),(1433,544987237797404694),(1434,9445872488058130366619),(1436,15906717853),(1438,113812272791734),(1440,8670987641972017627331),(1441,7969898772228406386757),(1442,199023081144427),(1444,140754468430005),(1446,118761685852355),(1447,1139515171880214698),(1448,1058450378654703779),(1451,1711436585126076507),(1452,77380661308242535957127355),(1453,855787295844130979),(1454,12080996517),(1455,1153058407294771353),(1456,128657088421972),(1457,1540300897656692806),(1459,1720444883153936415),(1460,11437481256048577101871),(1461,138552223965364),(1462,8264970106871064305822),(1463,9335110951675620638893),(1467,1139547610493493464),(1469,199018853261386),(1470,1720477324451766366),(1472,231461559689266),(1473,1917037),(1477,9408902456310104449197),(1478,11437260581316170539046),(1479,1144037465285902431),(1480,981902375034560607),(1483,98967321780281),(1484,1540282755714834454),(1485,136903627563161),(1487,25300713522),(1488,195727567003756),(1489,544996035299770424),(1490,8265123247402617921620),(1491,27505866598602031528951835),(1492,136343267483689),(1493,1531277205324841037),(1494,1148546561665908910),(1497,855786745484386458),(1498,8744603470484557111450),(1499,2804103275731411501080),(1500,1153058408100192409),(1501,25703366706),(1504,1049463522445557957),(1505,1270046982970499095),(1507,1274554981986754578),(1511,210561980129335),(1514,1022421581367271574),(1515,38386272807148185243189276),(1516,25703579716),(1518,12544222869319833788441),(1520,111229809489688655219753066),(1521,27506124907062259125338139),(1522,1153058408100077721),(1523,120410080764061),(1524,7932955736791659724953),(1525,218259165700130),(1526,139101912670389),(1527,118211795779737),(1528,227054654545973),(1529,3210053249690054672402),(1530,229254281846834),(1531,118211795673241),(1533,1153058409375523029),(1534,206720266993785),(1535,126039962567232326361038884),(1536,136903627808964),(1537,202317522280525),(1538,229262402215986),(1539,213860716535842),(1540,231453305249842),(1543,1769967986112372780),(1545,1071985917353828522),(1546,123709488275604),(1547,6198790603742216781847),(1550,1153061703145193624),(1552,1153058408234410008),(1554,15704514671),(1556,1603340846676647972),(1557,3136257265096450080786),(1558,1121515067961442473),(1561,1153058408234410137),(1564,1153058408234295449),(1567,216059739791394),(1569,12618144956902162472982),(1570,12986944727638283100185),(1572,544985588529823794),(1573,16040935583),(1575,140204713033953),(1576,12080078899),(1579,1765480880367058974),(1580,68727597662268),(1583,846835010684043062270151082008),(1585,115463853326510728799469599),(1588,1144045709810909342),(1592,1657385142522028080),(1594,1711436583985127484),(1595,1139513522209980564),(1596,210573390069828),(1597,229253879095315),(1598,139103925928093),(1599,105014636109986),(1600,140203705983159),(1602,1540284404982276118),(1603,1720444882751512638),(1604,1540300897656692758),(1606,195717969240100),(1607,9408807852129016660127),(1608,1540284404982276166),(1609,1540284404982276169),(1610,1720444883825287255),(1612,1387139475112747028),(1613,140204713017569),(1614,3468379744109651746869),(1615,75262569062031781549850772),(1616,15704825977),(1617,12685025454),(1618,8120844338),(1620,1720444884026613847),(1621,130305551278274),(1623,66527634686008),(1625,136901614280841),(1627,8744675526429528965284),(1629,1062978718233223331),(1630,6789226075724734283926),(1631,199018987479114),(1633,117111478722713),(1634,15168135349),(1635,534854781291855223646099546248),(1637,572007186294095922),(1638,130307363242181),(1639,124808261599429),(1643,544987238065954889),(1647,60480320749636),(1648,140204712927420),(1649,124808395817159),(1651,8121049124),(1652,3984879570974465761305),(1654,202317388046415),(1659,11363464596172743024660),(1661,70124486750212318741995656),(1664,94569275646117),(1665,15385413319322950934635),(1667,878300893853974677),(1668,27985281092),(1669,11073953900),(1670,23019012146),(1671,195720317820963),(1672,68725986992201),(1673,64079857656643871671869592),(1675,7859159751647963676825),(1679,139104060137653),(1682,1711436585125765173),(1686,810737553594581141),(1687,968374537346662553),(1688,1148520721666203814),(1689,12987079853770187432016),(1690,118761685704863),(1691,131405465313438),(1692,140204444598497),(1695,131407344681151),(1697,140754603040975),(1704,102265051635863),(1707,563009333223899186),(1709,563003285574426674),(1712,972894630520987810),(1713,486439343130058825),(1714,495455338477723716),(1718,7933027799882651680919),(1720,1657385143260422223),(1721,118761685901513),(1722,88521290481813),(1723,963877533245440151),(1725,119860459299015),(1727,1013427027838517396),(1729,130306423758996),(1731,103915929772194),(1733,13135468919956313620525),(1736,4021732515179359797276),(1741,139101912670395),(1743,1657454962383003721),(1744,6936804533563976655011),(1745,1121513418693992617),(1746,140204712927422),(1747,136903627808966),(1749,129207314636972),(1750,4464548965035050205204),(1751,123709353566356),(1752,1878069771338784859),(1754,855784546662473897),(1755,8560118008201522495624),(1757,1148556460089409726),(1759,113262516986039),(1760,968381133946601622),(1761,7010587006258986164374),(1763,118211795869897),(1764,124809067012291),(1769,981888635099136155),(1771,64382531563124441716531250),(1772,842270998262964375),(1774,139104060276923),(1775,11946746019),(1780,196828286599368),(1781,210022425419838),(1782,227064855650366),(1786,102265185853589),(1788,23891779652),(1789,138552223965370),(1790,9371954898027645567101),(1791,12214296627),(1792,140754603040951),(1793,846776247694688313),(1794,206720401080441),(1795,16913350765),(1796,1144042962440544340),(1797,229255557242922),(1798,136351657132089),(1799,196819762470953),(1800,986394983572717723),(1801,136903493329049),(1804,968380584794800279),(1805,959373385405841557),(1806,828762948898160788),(1807,14698479813),(1808,228714123804872),(1811,71939351340772744383496390),(1815,1058450378587398298),(1818,129207314636962),(1820,76776087826061569222434997),(1823,7158138430403755819156),(1826,846777347407683748),(1828,824258248953856148),(1830,972895730502377651),(1831,66527701794872),(1832,71335294344902343807885467),(1834,15168192699),(1835,8707921672961711890605),(1836,8707723493685574607012),(1837,1585377026507522140),(1838,208922913775708),(1840,113811936993429),(1842,1062978719843958959),(1845,229253677801527),(1846,7859231816388424515733),(1847,544982289659494429),(1849,106663500767381),(1852,2064511),(1860,226511610380409),(1862,1058470720022175893),(1864,1612417324492259366),(1865,103371053738387420599713874),(1868,118761551274137),(1870,123709353795737),(1872,102266662002749),(1875,140204444491966),(1879,1058463023441027221),(1880,6789217068525479567508),(1884,1008922878185996369),(1886,481930243796803625),(1887,954852741670437013),(1888,13208832627163129561174),(1894,1711436584051974189),(1896,1794123),(1904,1720477324451766382),(1908,139104060276917),(1910,959373384130699413),(1912,196821104910415),(1913,14698373279),(1914,8670771448846790983843),(1916,116556621946973),(1917,117111613096084),(1918,959378334483194011),(1923,36573142359167619555549221),(1924,7010609527555859275949),(1927,824258248618221589),(1931,71032730672951778725888163),(1932,2081020),(1933,1121525512113922216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeb446a8601118d 0x1f5c3ee89a90e26 0x148402e84f11132 0x141c289835d0a3a) (w 0x3a9c3e0838f0d22 0x17d413d8940875b 0x237403981b710da 0x22e446a88c71106)) (q (w 0xefe283851d0a26 0x230c70383871ac9 0x30742d5438791a2 0xe1c0db8b3909e3) (w 0x1474290805d077e 0x186c246838f0a26 0xe4401c86ad0d42 0x1f041d68ea70726))) (q (q (w 0x144c1ae8e6a870f 0xe1c44886910a0e 0x19042da43918f46 0xf2c1f289fd0802) (w 0x252c1c8888110fe 0x1e8c3d389cd0efa 0x22321c8c5130a3a 0x289c0f08b170932)) (q (w 0x26520f0c9cd0f26 0x100c4fe80bb0c82 0x7843bc87d70802 0x20cc1e583e509de) (w 0x229205dc88110fe 0x1ab428e87d7145a 0xe4405d82830f26 0xd741c388910d5a)))) (q (q (q (w 0x148428e85130d22 0x172c26540bb8a0e 0x22ac1a888ae83c3 0x22cc71088a5106e) (w 0x1a441ae805d114e 0x144c28e85211122 0x1ab441083870a0e 0x314458843518176)) (q (w 0xd7428e85b3114a 0x224434885070a26 0xd44350861b070e 0x19b21c3c0bb0d5a) (w 0xd441c383030dea 0x141c45486ad0176 0xf2c4cb875c8177 0x15ec308863c86a3))) (q (q (w 0x275426381b70d42 0xe1e03986ad0176 0xe46473874311c5 0x1eda1d6c6e5115d) (w 0x21621dfc7f50f96 0x219c1df84b90722 0x12e438443919c0e 0x22ac43e88a9035e)) (q (w 0xdd475343bf90a2 0xefe02e8891077e 0xe464548c510721 0x34fc1c889d51679) (w 0x20841df43919122 0x3a9c08b805d0722 0x19bc17184d31a72 0x3a9c5ac86ad0176))))) (q (q (q (q (w 0x34fa08bc0bb0d5a 0x2ec35687c11582 0x34fa1c8cea71a72 0xc3a1dfc0bb0fb6) (w 0xefc4108399125e 0x134c08b83870722 0x99405d86ad0cde 0xeb208bcd391d4e)) (q (w 0x1c942d4438784fa 0x2ec08b8d390dd2 0x2ee35686a50d5a 0x22d2063c627018d) (w 0x49c1a1411794e2 0xe6605d8f188723 0xeb61cc86af1545 0xefe42286af0731))) (q (q (w 0x3812200c74f1275 0x15347664403938e 0x15bc05c8c84898f 0x134e02e8a7c8173) (w 0x1ee442886231535 0x22d426988291522 0x39e2269c06f00ba 0x134c43e8267101e)) (q (w 0x1bc02e88b50a2e 0x18a42c389ce89a7 0x1b7454989e68a43 0x15ee25c8ca48a63) (w 0x15e62b7857909d1 0x193410e82470d85 0x127409f42478c8a 0x22b42808ef88b53)))) (q (q (q (w 0xf1c46545ab8a0e 0xf1e33b881b0f32 0x142c1e3800f11c1 0x180c28385010b56) (w 0x20042b98110878f 0x44449488608223 0x1ec433d8677044e 0x26143be87c31036)) (q (w 0x1e543cd898d0f32 0x18ba088c4b3099e 0x20ec75c885507be 0x26a409b41118222) (w 0x128c69987c307bf 0xf1c45281110462 0x142c28785070b56 0x14040ed41118a02))) (q (q (w 0x142c45d85070cea 0x1c3c71a41118222 0x8c64e188ae83b7 0xafc2dc43c790a2) (w 0x1e1a15fc9cd131a 0x12e44544507860a 0x22cc57d85e28b57 0x21c48945b38c36)) (q (w 0x57c3eb408b8116 0x16e66df833e82bf 0x45a2f1caad0d29 0x114208bc8910176) (w 0x18062f685f10922 0x17ba314c1470fed 0x3bb426e462f845a 0x1a962e589a68c7b)))))) (q (q (q (q (q (w 0x136403b891d0829 0x263c40d46ad89ba 0x16bc30046c3826e 0x135468446018016) (w 0x126c0df44d5931a 0x1ba614487f4837f 0xb320fec34d03f9 0x165a043c2e9010e)) (q (w 0x137a174c49b0ae2 0x30b224dc3d11a0e 0x31fc5f446f58a2e 0x742384c28d1a5e) (w 0xb9c56741d19352 0xbbe17785c085cf 0x10e406d85750a75 0x9bc39a87810dd6))) (q (q (w 0x197206dc21d048e 0x272401742478542 0x17061e884de84df 0x19642a484b31441) (w 0x1cd61e884d88e4b 0x8bc0da47438f5e 0x1de630e8ba28e9f 0x17b200bc6db002d)) (q (w 0x10e20d2cb5d034a 0x103434a46db8f12 0x16e41d0440d9232 0x3d23c0c033006a) (w 0xe4c1a08b51104a 0x231c2a488d68f0f 0x143628684f28f6f 0xa4c28c80790b81)))) (q (q (q (w 0x94c577824c8b83 0x2640218792849b 0xdec37e8c63090e 0x10e141891913d6) (w 0x172a04cced10199 0xdee336866f0a16 0xb6616e884705b1 0x121e45685791151)) (q (w 0x2a442df44d389a6 0x6bc34a88290cdb 0xadc0f747c18c46 0x5ec12647db8572) (w 0xe0c3d187c3104e 0x12e466587930dee 0x146c420827b0a9a 0xb2e16584ee849b))) (q (q (w 0x14ec5f5854f0dc5 0x17447244ef8a7a 0x23b446d88fb0ade 0x1f761078ef48f87) (w 0xbe2400c27b1099 0xbec0e042f98232 0x203e5688bd505c2 0x1af2410c3d50e31)) (q (w 0x4a2048c6eb0122 0x1bac4e0484580ee 0x213672c8f08908f 0x279242ace991239) (w 0xb0a2b3c38f0ace 0xa3444542c3860e 0x21860cd8e4890b3 0x1a82445c5850dd5))))) (q (q (q (q (w 0x223639186a91a7e 0x383a44cc5f71219 0x18bc10844018802 0x188c0e588b48423) (w 0x1a7c24a462f8c36 0x18846bb489b9632 0x386465e46219c36 0xa5c16c489f8f5e)) (q (w 0xb662a18b8e852f 0x193c4b687a10595 0x150e14e85508597 0x259c3b787fb1d19) (w 0x38e2450cc0112d2 0x81c64f41118222 0x18be1ba862e916f 0x300c32380271255))) (q (q (w 0x9e30e8b7b0ba2 0x158245dc0ff0095 0x158646e8215026e 0xc06180809b05b9) (w 0x2d0245fccaf11ed 0x2443b643f387e6 0x1fac3888461079e 0x196440687c71016)) (q (w 0x230e09081448123 0x1d8a398c7311221 0x2316600876f0666 0x25a42d685af1dd9) (w 0x186c45048c5918a 0x228470348c994be 0xe41998c009143 0x381c45086350c6e)))) (q (q (q (w 0x22861c786148667 0x102a0b8c1710381 0x1fb42de8a890e3e 0x252c4eb48cb8fae) (w 0x9ec3a5893a91a3 0x57e0af8a9a8e97 0x10023eec1bb0fb9 0x22bc43e88510506)) (q (w 0x224446ac3b911a7 0x171418780730932 0x147433782e316ee 0x102a46dc0bb0d5e) (w 0x1f842de81ab0836 0x12e425f84c112da 0x17dc4e186e50f96 0x1d5c45583fd0357))) (q (q (w 0x1b9605d88b50c3e 0x1ccc25289650c91 0x10c436086c50f1a 0x3344b08433086a) (w 0x1f2c4e687e10fda 0x6dc2fa861f1386 0x1b9413f828104fa 0xff445a859110ce)) (q (w 0xb4c05d87571156 0x17144ab81168c93 0x147446d82d316ee 0x236c32488ae822f) (w 0x171442888b3022e 0x45e459851d16ee 0x9ec4f38bff0fad 0xb8c0c9887d035e))))))) (q (q (q (q (q (q (w 0x219c42886af0cde 0x28242b280bb116a 0x14745bb85c5022e 0xd4208bc8b30d5e) (w 0x1bc435988a700ca 0xb4e43388371122 0x22921a8c4b319d1 0x26ba169c3ad05a6)) (q (w 0x22a44ea84b90b06 0x2ec45a83bf0a26 0xefe35783ad106e 0x7e428ec1f51259) (w 0x3344b084350862 0x1f2c02d80630fc2 0x1acc45380ad132a 0x229445a85f7077e))) (q (q (w 0x2ec45583ad106e 0x1abc24c88af14be 0x10d4218851c815b 0x1fd42e785d10512) (w 0x2b416943bf8fc2 0x22cc08b87571122 0x219c1a888a6815b 0x17d445588a5106e)) (q (w 0x1cc0db8aa10de2 0x45c1d686af015a 0x48c0b140ad9166 0x21042a48240822f) (w 0x6de41c883b0ea6 0x19fa120c7650f15 0x24fc40d89bd054a 0x1e543cd87990fea)))) (q (q (q (w 0x2c7443f42a58c06 0xfc08580e485a7 0x15cc5ee8208807f 0x39645a88ab0f62) (w 0x42e456850b054d 0x219c42881930d85 0x1ddc02e88ab115a 0xa9e0c286c28413)) (q (w 0x99c10482ff13ea 0x22ac45684c510ca 0x1ddc0858b9b00ba 0x4b444e82cc8217) (w 0x14e41748461074e 0x133c26480670a6e 0x1e6454887690f8e 0x206c40a881f0f9e))) (q (q (w 0x12cc2ae8c751576 0x22ac0858487115a 0x3872096c77700ba 0x1e642688057054e) (w 0x12cc2ae8c751036 0x22b4096886705fe 0x4b63bb805d1156 0x17445582a7149d)) (q (w 0x205409b42098692 0x279406c8ae10ed2 0x15741a482091d42 0x121c02e88ab115a) (w 0x36609687770216 0x1e64085c81b026d 0xa9e193881a825b 0x364456855d1cba))))) (q (q (q (q (w 0x19c0c44327890e 0x1e541e680bf00be 0x1e8c3eb893f0e8e 0x1fd40ea83e90e4e) (w 0x64c3c986f30ca2 0xb9413d84bb193a 0x21b457c856080bf 0x2f1c01f40679106)) (q (w 0xabc09786f70362 0x132464285390b32 0x1da43e384d10a12 0x205440f87990f4a) (w 0x12cc2ae81371036 0x11fc05f86ee807f 0x1e9405a87110596 0x206c40e88150ba6))) (q (q (w 0x218c09b86031ab6 0x19d42438067007e 0x22ac25988ad0aba 0xfe06c877700ba) (w 0x18742ba84390ba5 0x1c7c46587891222 0xf141e680050d82 0x2a443f88711050e)) (q (w 0x26a46ab8a1d02d6 0x180c361881b103a 0x12cc2ae81371a22 0x22ac456886300cf) (w 0x139406c877700ba 0x20046ab40b5807e 0x22b42ae86030d86 0x1ddc02e88ab0966)))) (q (q (q (w 0x9ec169418981b2 0x42c25987990dee 0x180c6ab410b8aba 0x22ac25988ad0aba) (w 0x5020d8c77700ba 0x6408381c70102 0x61423287d5061a 0xa0436182a5143a)) (q (w 0x171428581b104f6 0x157426281890216 0x36401f80b50966 0x22b43bb805d1156) (w 0x2062628326807f 0x1084239835f0e71 0x331c3cc842f083a 0x2db440d8d570ba6))) (q (q (w 0x184c72e85fb0ce2 0x312c04085230616 0x22ac25988ad0aba 0xa3c06c848700ba) (w 0x20633a803f0eee 0x2acc63a82611b21 0x13443cc881b15de 0x12cc456855d098a)) (q (w 0x121c14f805d1156 0x15c01f87770632 0x148c185877f0f7a 0x2d601f8971051e) (w 0x1fc0a580b11ce5 0xa9c33d40b1822e 0x42e262855d0692 0x42c19f80b1116d)))))) (q (q (q (q (q (w 0x36424388ad016a 0x131401f8971051e 0x18dc31a80390726 0x22b2040c7770102) (w 0x1ddc02e88ab025a 0x35ec19781e88163 0x81c11c85ef08ce 0x327c1608cb3005a)) (q (w 0x133c02b83bd057a 0x2d408580b109a2 0x22b42ae84c512e2 0x121c02e88ab0966) (w 0xfc3bb828f01b2 0x1cb472e40818102 0x53406840b18aba 0x13442cc808300ae))) (q (q (w 0x1dfc76080b5990a 0x1f1c05885230616 0x207c3cc87a51522 0x22b42ae8e5d1036) (w 0x1ddc02e88ab0966 0x297c06c8487007e 0x1b9c45440818102 0x20424388ad0aba)) (q (w 0x2c61418d5a8103 0x2c605888171065 0x1e643d287c70169 0x27c4454881b103e) (w 0x12cc2ae830b0a46 0x174455803f090e 0xfe43288ad0eee 0x36404080b11121)))) (q (q (q (w 0x22b43bb805d1156 0xd1201fc8a9007e 0x19c43e40818c52 0x3643bb805d1156) (w 0xfe456803f09ca 0xfc033c0bb0eed 0x56404f80d4807f 0x2c601f88a6813f)) (q (w 0x2d64b48bf702e9 0x83c5a88b6b0c01 0x121c37d88a881a3 0x22b428b8501114a) (w 0x22a206ac03f114e 0x21f441b817b1802 0xfc45382671616 0x36a06cc8ab115a))) (q (q (w 0xf0459386270c4a 0x128c26d8a4b0792 0x1fc43b480d9114a 0x20541de88510f4a) (w 0x28740c9881b103a 0x35436181370c06 0x22d402e88ab07c6 0x19c456867508be)) (q (w 0x3662d484dc81ab 0x2dec20d8435004d 0x1e4c14583be804f 0x13741ea8e6c81b7) (w 0x124469b410b89b2 0x4b62f885ed0fbe 0x1d344c286990fe5 0x3c5a09bc81b102a))))) (q (q (q (q (w 0x1aac05e41418536 0x5d6461833e82b3 0xe6a0c4c9ad1ac1 0x191c38f87110756) (w 0x270c2fb8caf0b9e 0x202c4a587f10fc6 0x196c40289cd113a 0x75646183468363)) (q (w 0x3bb20f4c2950b72 0x1fc63b42618d5a 0x3582143c2fd136e 0x2ce41b542a58e6a) (w 0x42e39a810a854f 0x2012165c1210fed 0x18942c942d39c16 0xc9e28c810a8617))) (q (q (w 0xe22197c24f0709 0x13542038059181e 0x64c0ca818d0efa 0x28643f588051016) (w 0x1661e586590946 0x1d24517808309f5 0x29540a943519006 0xe2614086c482a7)) (q (w 0xb6a1cdc461079d 0xe3c03a89e5028a 0x35c21d3c28f05fa 0x344c65e43ab8c4a) (w 0x1de21d6c28d05ba 0x98426e43bf8946 0xf062a488a684c3 0xf266968d0714c1)))) (q (q (q (w 0x1fc441487cf01cd 0xf2427040e79056 0x333c1e98caa8793 0x22a21e7cc0115ee) (w 0x297c45a84079952 0x138c31488ba883b 0x7c41c683bd068a 0x146c2e88a730f76)) (q (w 0x2ce452f8295116a 0x2b41e78b8f0d06 0xef41e444218cea 0x1fc45f084210f76) (w 0x1074413882b0fc6 0x1cc59c83cf171e 0x22d433a80ad0a5a 0x11ca1e4ca5f052a))) (q (q (w 0x173c3dd842f077a 0x2f843228b8f092e 0x39c3f187f100da 0x2b403988271056) (w 0x366c52f88b50cea 0x2d420e40e78d1a 0xf24346836501ce 0x22a205ac52d00e6)) (q (w 0xf2641480e793de 0x13821e7c6a90179 0xecc210c4d9107e 0x20419f44318caa) (w 0x7c42e888ae8103 0xa5434685f50102 0x22a2040ca5f00fa 0x5bc45444358902)))))))) (q (q (q (q (q (q (q (w 0xc0c2e28a9d0873 0x343c013445f916a 0x2c605888b288cb 0x119e1b18ca319f5) (w 0x22ac2b980e50aed 0x1e643e383c1116a 0x15cc3ec8829105a 0x22ac1e788b5115a)) (q (w 0x2b45cd807300de 0x341a240e58cea 0x3921e0c5ad0bbe 0x264407244738ff2) (w 0x11fc1d4840a8923 0x2b8429b80450b7a 0x209c54886f70ed6 0x152425986951052))) (q (q (w 0x15cc2488165114e 0x297c1e788b5115a 0x22ac07283fd08e6 0x139433a80ad00de) (w 0x21a43678838808b 0x396259857313ba 0x22e2205c5491159 0x235c46387b7063a)) (q (w 0x5be0b78e92863b 0x22ac1e784391169 0x22b4453804500de 0x1160588675015a) (w 0x22aa088c1111165 0x2d5c4564435886a 0x11ce64488a88873 0x20a43d28c851151)))) (q (q (q (w 0x125e06a88668923 0x22ac45685730d01 0x44424b44bb916a 0x22d2088c6750976) (w 0xa546ef44bb8d9a 0x1a3459c808089ab 0x16bc0d381408103 0x1cc34680810c22)) (q (w 0x502040c8270fc6 0x8c443341418b5e 0x273432b814110a2 0x22d43ec88270102) (w 0x13543bb88b300e6 0x22d445588ad0ae6 0x2d2040c777015a 0x22cc02285b31132))) (q (q (w 0x2ee44148a910e1e 0xc0c5c782970fb2 0x22d4040806d1b46 0x1ddc45980ad1156) (w 0x9d2040c4d5008a 0x1844103823d109a 0x10c42d840b586c6 0x68c0858029016a)) (q (w 0x19540398da30a2e 0x16c205ac045052a 0xa5432a81419b92 0x2a0c42841a3808a) (w 0x1ecc414874110ce 0x1a4562834906ea 0x12740388e730206 0x68c41284dd00ae))))) (q (q (q (q (w 0xa542e5850705e2 0x2d40228073116a 0x68e3bb88b30102 0x304c414861b0cd9) (w 0xdd419681a90f66 0x39cc0348ac50d7e 0x2d426e84d900e2 0x11414a882514b6)) (q (w 0x1ddc4598081116a 0x20432a81410346 0x31f20a0c045052a 0x1cc2d8843106ca) (w 0x68e02282950caa 0x69e0398a5b08cd 0x186c220846d0929 0x10d4081803909c2))) (q (q (w 0x20c3cf80a51ce6 0x22d46cd81a7197a 0x198c333851b003a 0x68c41283f703be) (w 0x22cc04080b5052a 0x1140a085010eee 0x1c466684e08283 0x19540a080690d1a)) (q (w 0x2040d18825016a 0x1143bb88b3052a 0x2f0c22c870a8103 0x12042cc85970212) (w 0x1c5429b85390f8e 0x15cc25c8ca9105a 0x42628d863c816b 0x5060bc81d516b5)))) (q (q (q (w 0x2ba0d1cc4b1901 0xc142d481a312d2 0xa540a08d31093e 0x2041e7838f008a) (w 0x4844b187f68283 0xb8406e8b5b15ce 0x2041c782950282 0x36433380bc8283)) (q (w 0xe3c39582db060a 0x2040228295079e 0x2ecc59686a6817b 0xecc06241a3868e) (w 0x68e0d1804f0f3e 0x68c70c83b31801 0xa540a08655017a 0x2f6040838f008a))) (q (q (w 0x333c0e08b6b0acd 0x25a42708517026a 0x42478d85a901b2 0x20941e7838f0caa) (w 0x1140408295017a 0x1cac13180d081b3 0x83c3b181211bb2 0x3644508b511c5e)) (q (w 0xe3c14a83cf017a 0xf3c04040bd8102 0x614301842681a3 0x13741de866303de) (w 0x8a41a486a309c2 0xd1c4f2801d0ec6 0x13c04d80a51ce6 0x1141158da3104a)))))) (q (q (q (q (q (w 0xa5405e830305b6 0x3444598081071e 0xa409080ec809f 0x13c47e814501a3) (w 0xc0c52d822b05b6 0xa54040838f017a 0x2a02040c201009f 0xef452784e1018a)) (q (w 0xd242db85b5030a 0x22d46f68aa50f96 0x17424385fb008a 0x2f6027807d1166) (w 0x16c46bb83550a0d 0x2f41ba81ad02fa 0x11432a8ef30f5a 0x206040804f052a))) (q (q (w 0x144c2ca8bc10ce1 0x13c14a86550102 0x2f046004081808a 0x11432a8081134e) (w 0x862040c295009e 0x145c3388613038a 0x1f4022805d0102 0x31e434d4081809e)) (q (w 0x25a424384e1077a 0xdd42a0849d07f2 0xc14022805d116a 0x20417f804f00fa) (w 0x5f42188e10817b 0x25a4079879f05c2 0xc1417f80bd0b52 0xa5402286550102)))) (q (q (q (w 0x13c2a0804f00fa 0x1382022c04f03b6 0x17a438e835f08d2 0x2063b18c68809f) (w 0x1c742f78d8306bd 0x81c1968c9e817b 0x5240278081017a 0x19cc6628eaf1c7e)) (q (w 0x13e1478825008a 0x1f7a05ec5130b4d 0x31602280810726 0x13c06cc4971165) (w 0x257449b85ee81db 0xcb42f7414184ba 0x212c038891d00d2 0x3b40a080390292))) (q (q (w 0x39542a88045039a 0x1aa40ef40c5818a 0x3140d1c0d90283 0x1d0467b40c5809e) (w 0xb54414805710ce 0x11a408487b309c2 0x21f40a08d9b116a 0xd140768349008a)) (q (w 0x154472a80c50bd2 0x2d2062c04f06ea 0x219c30d88a9098e 0x17d445685ed0a9a) (w 0x146c24381370872 0x22d445983190a26 0x255426c80ed808a 0x22ac1ba83b10896))))) (q (q (q (q (w 0xcdc2d6804f0a82 0x10e209bc0c5104a 0xf441e984ab017a 0x178c41389a909b2) (w 0x50c1c988b501da 0x186c04085f5006a 0x22cc09b85f30be2 0x15044558375008a)) (q (w 0x209419b85ad009e 0x21441e40bd818a 0x88c37186c50126 0x152c1558c99055a) (w 0xb5445682cf10ce 0x41c094884500ae 0x10ec28d8160810b 0x16ac29b40938286))) (q (q (w 0x2d445440ed885e 0x88c07685f30c36 0x21443382ab055a 0x211402b82d5115a) (w 0x21f418c80690252 0x209413c85ad0746 0x1dac414874d0e82 0x22d40228699104e)) (q (w 0x2e3c04986f10282 0xdd405e86f10282 0xcac02785411156 0x13e0628825066e) (w 0x2042f983b11801 0x16b419b804f073a 0x19cc02280c5104a 0x138428b8c12809f)))) (q (q (q (w 0x12c040808589ba 0xcec0a388250ce6 0x13e022804f0672 0x146c683849d0721) (w 0x15442f983b109b2 0x2140278653051e 0x209402583468127 0x18540428093016b)) (q (w 0x81c6d54085809e 0x12e421f87d28127 0x145c24388a910ce 0x21f408484dd0a26) (w 0xcd464f80931156 0x12c042820712d2 0x13c30a8045104a 0x316757813e817b))) (q (q (w 0x3b625c8d0d09d9 0xe044a582ef1149 0x149c3d382850592 0x22a425c84ed01da) (w 0x1a9c45a804510fa 0xec04180b30256 0x11428b88250212 0x185404280931156)) (q (w 0x144c2808487009e 0x23412688308167 0x31471f41078a26 0x185441280bd0166) (w 0x9ec5c040b3809e 0xb643ec88671052 0x2cc03981cb116a 0x22ac43e85010a26))))))) (q (q (q (q (q (q (w 0x11432a85e90126 0x2ce02780bd010a 0x1254062c14b0071 0x17a410686f102c6) (w 0x1364667846d017a 0xfdc26e8e7300e2 0x81c059810b0152 0x1144128109010a)) (q (w 0x2dac02786150caa 0x358426c810b199e 0x195405e83410166 0x18540428207104a) (w 0x25bc42b4071809e 0x1a9c3bb40b390da 0x2ca05ec04f1166 0x20a40f287a516c6))) (q (q (w 0x136407487d90cce 0xf6c1f683af003a 0xf4425740b390fa 0x1dc059829d092a) (w 0x9cc16c88b5034a 0x72c0ef891d0c1e 0x11402b80bd0de2 0x24c455820d040e)) (q (w 0xa3c329804f0c2a 0x1784038833d0aa2 0x2b471340b3810a 0x2f433a876e817b) (w 0x194c14e83d107a6 0x2142f080710aa2 0x2f41d784e0817b 0x2ce05980710aa2)))) (q (q (q (w 0xb6445a8bd90fb1 0xcf402786f10396 0x178414e83bd0bea 0x2f60388551010a) (w 0x3a63e389d91159 0x4a40a68439103e 0x4de28984d7090e 0x4dc26e81230295)) (q (w 0x211209bc8ab00a2 0x2f4459813702ae 0x11414e83d3005e 0x194c0278093040e) (w 0x1c419e83310aa2 0x2cc01c85e10bea 0x52a05ec085041a 0x144c28d8051022e))) (q (q (w 0x13c02284e109b2 0x2cc01c833d0ca6 0x2f41d78085041a 0x1382059c0710aa2) (w 0x146c028814b0246 0x112c017803909b2 0x2cc2f58909088a 0x13c1068207008a)) (q (w 0x1c419e85510ca6 0xebc6d34085810a 0x214059c50109b2 0x6d2038c0710aa2) (w 0xebc27940858052 0x175c0598e54817b 0xec472b413780e2 0x2d409fc6530aa2))))) (q (q (q (q (w 0x13c10384d912d2 0x2d609b86730a02 0x20942d684451ca1 0x2844b341438096) (w 0xfcc7328d070072 0x16b41e98445051e 0x2d40178969104a 0x2a9c72a40a1826e)) (q (w 0x50c05081578aa2 0x13c05a802f12d2 0x28609b867300e2 0x284059800d02ad) (w 0x36038804f0ce6 0x10e2050c7cf1bf1 0x28440d40b38c06 0x28645988ab0166))) (q (q (w 0x2d610a81070901 0x53434a80e91059 0x2e3c34681291166 0x2094198861b116a) (w 0x144c2f880931156 0x1c40ab85ad09ba 0xa3c0d1800d009e 0x13c0388157104a)) (q (w 0x24c1d884e08127 0x24e027807102ae 0x20942a184930189 0x3a6027807102ae) (w 0x284062848d0b4d 0x179c07483bd09ae 0x38d43468051041a 0x49c03b81230686)))) (q (q (q (w 0x19cc00680450126 0x13c03881570b5a 0x19e03380ac8127 0x16b42f883b109b1) (w 0x81c4d6802e8143 0xa3c683851b0142 0x1c40ab8093104a 0x4fc01740a1809e)) (q (w 0x24c05084e107a6 0x13c0388157104a 0x1364093883e8127 0xf4c30c40a189c2) (w 0xd0c11d89370142 0x209414780930bb6 0x24e038804f02ae 0x20ac050c7f10489))) (q (q (w 0x1d8c45a8b8f0d2a 0x2f9c04280eb0a26 0x17d4049800d0c36 0x362042c0710bb2) (w 0x21448e8825051e 0x47c41f408587a2 0x24c04284e109b2 0x1082042c825051e)) (q (w 0x2142f883b1051e 0x24c412833d0b5a 0x2142f883b1007a 0x24c41285ad067a) (w 0x22d405a88b2807b 0x215c5058852810b 0x20a43e0877b10b6 0x199c33185e3038e)))))) (q (q (q (q (q (w 0x21f46c3808503be 0x179419f80450c36 0x22ac45a804f0aa2 0x144c5c784e1077a) (w 0x384403880f50ec6 0x137428b801d001a 0x424049804b1caa 0x39e2006c673007a)) (q (w 0x1d8c45a800d00e6 0x19cc049803d01ea 0x3024455400d80e2 0x19943ec8829114e) (w 0xf0201ec8ab116a 0x2474025c6550ca6 0xf2027c673126e 0x9e4006806f0d52))) (q (q (w 0x214201ec1df009e 0x21f445488ad00be 0x2e3a027c8a704b2 0x17e006806f0282) (w 0x1cc022804f10cd 0x13e02f800d00de 0x2292038c07310cd 0x22b43698a991616)) (q (w 0x11441687c7114e 0x77c35488b50fb2 0x17c0068073009e 0x17e20588a6809f) (w 0x3403788ab009e 0x34037873c809f 0x24e006836e810b 0x24e04981411169)))) (q (q (q (w 0x16b42228ac70ca9 0x1a7443340b59b36 0x3a63cc806f0d66 0x20a2075c50f09e9) (w 0x1ca407540e981d2 0x3ac07487d881d7 0x19cc01e8073016a 0x13c0a088b5010a)) (q (w 0xf43468093001a 0xfc00688a6807b 0xf601e88b3001b 0x3601e800d0159) (w 0x219c4578ebd10a1 0x1bc45584b3001a 0x229c01f88b300e6 0x207201ec04510fa))) (q (q (w 0x22ac027c4390142 0x5ec42b408594be 0x5ec41b4093905e 0x153445640a19152) (w 0x3a604680ec816b 0x1c601f80711165 0x1c413d866512ed 0x1bc45584b3116a)) (q (w 0x11443e803f015a 0x9ec42781b680e3 0xd2443388ab0966 0x1aa423c8c390d12) (w 0x11443e80710d22 0x22cc056807300de 0x2c7425e4071807e 0x1b44287877f17c2))))) (q (q (q (q (w 0x1e4c37c88430fda 0x23ac13d854901f6 0x1cc52f807110e6 0x12cc01f88b3015a) (w 0x22ac006804510fa 0xe62038c8a700de 0x35445940ad80da 0x3b6038806d01d7)) (q (w 0x17ec28089c5009d 0x80445588b314be 0x1c403680ad001a 0xf4027c0ed10ce) (w 0x206c3e78894807b 0x1ddc02e88ab16ae 0x22b4006803d0bf6 0x57c428407180ce))) (q (q (w 0x1c4459807310ce 0x297c027804510fa 0xf601e8501001a 0x1f5a027c73103f5) (w 0x134c52488ab1b62 0x17e44538ac30f72 0x22b403988b3007e 0x3402288af10ce)) (q (w 0x354038c067007a 0x1aa44bb88b480e7 0x21f4038827b0cde 0x22bc0338487008a) (w 0x22ac01e88a90972 0x20da056c00d00fa 0x121c056830d01d2 0x22cc03e88ab1152)))) (q (q (q (w 0x9ec01e800d00e6 0x19c022887d00e2 0x229425c8ad680e7 0x2b64548487115e) (w 0x3403e80e99156 0x1cc28b8067007a 0x37a2039c07101d6 0x1e4c36987d71616)) (q (w 0x22ac24388a700be 0x34039806f04b2 0x1c413d829f007a 0x1ce033804510fa) (w 0x20ac3918a591169 0x2924200894b06ea 0x22b442888b305ca 0x3445488af01aa))) (q (q (w 0x21f4038827b007a 0x360398067008a 0x17ec05d805d0109 0x1c8c59e888c807b) (w 0xc3c1598eae808b 0x108c4d388c512d2 0x112038c5010b96 0xf44594045801a)) (q (w 0x1b42e58422807b 0x1ce4548501007a 0x1c4054806d1189 0xb1403988a900e3) (w 0x1bf460b88a880e7 0x224443e82831276 0x1aa41bd4085801a 0x1a9405840a985fe))))))))) (q (q (q (q (q (q (q (q (w 0x208c45540bb8152 0x22d435288a700de 0x2ee17f80bb114a 0x1fc43be816718e1) (w 0x63c2b8857502a2 0x121436780c10f36 0x17c0088bdd00ca 0xbc452f88a70d66)) (q (w 0x30cc70083fb1842 0x9f406a88b30d52 0x214445288670946 0x22ac033800d1122) (w 0x1aa4001401180ba 0x3b603388ac8183 0x3d6033806d0b75 0xa343de86211979))) (q (q (w 0x4260338870820f 0x47e277854b0a75 0x1f1c45385491cb5 0x22ac2b98695105a) (w 0x12cc12b412381da 0x1bc455857304ee 0x3b400f887d1c26 0x3444888b500ce)) (q (w 0x9645c782568253 0x22d40338e1300de 0x3443e81291122 0x1e940b741299e36) (w 0x15cc3ec831d1052 0x96403380ed116a 0x2c2c033801f01ae 0x47a06bc8131156)))) (q (q (q (w 0x300c5f180050db6 0x4e454483c30442 0x12cc3ad8eb90c46 0x384c12b84bf0982) (w 0x20ac548876b0fe2 0x21f45be8829104e 0x2c2c455857301ae 0x173407681291026)) (q (w 0x3444888b500ce 0x1439d80b0800b 0x35e35480b0800b 0x386a002ce130009) (w 0x209465b822d0c02 0x346fd82b506e2 0x1d8a08fc07b00ba 0x1fec26c41298266))) (q (q (w 0xa4c02880090252 0x293c15d80710ca6 0x137408b807b023e 0x1740028067001a) (w 0x1463e38e5a800b 0x140424389f1103e 0x22ac2a68067000a 0x1645980ed00ba)) (q (w 0x22ac45986c301d9 0x16002818500ba 0xfd425c87c90f89 0x1c445288a9090e) (w 0x174455800505fe 0x212002c0ed00ce 0x341dc82eb12fa 0x324c4524071916a))))) (q (q (q (q (w 0x21641487a51152 0x1603380050d6d 0x26945fd83090b95 0x153437d4005800a) (w 0x19c24388a501da 0x22cc02e88ab1152 0x121a002c0051e32 0x188c073411780ce)) (q (w 0xee445287b31052 0x1f62073c00d116a 0x112208fc6230792 0x2292099cb911c3e) (w 0x2094099811f823e 0x1aa407388b5051a 0x39e07680050932 0x25a44d382b31c35))) (q (q (w 0x39c03689710b96 0x25c41524005800a 0x1c2002c0050a2e 0x3c6a038c067090e) (w 0x22a2073c2ff150e 0x20c4cc81a90a62 0x22d45c787d90922 0x39c78d89bf0d52)) (q (w 0x22ac07680670162 0x20b2073c00500de 0x22d42b987d900a2 0x17c076806f1156) (w 0x14603788ab00ce 0x1402880d71c01 0x1445340e781ce 0x152425982a88267)))) (q (q (q (w 0x1bc45580ed0266 0x39c43e8283000a 0x95a099c00d1122 0x21f435488b50ae6) (w 0x12cc076800d1122 0x15cc5dd8698826f 0x22ac07688b50772 0x34448887d0506)) (q (w 0x50654b8850827f 0x21f4141813f14da 0x4dc259800d1122 0x287c03780b11156) (w 0x4cc07380b1026e 0x229c002806f1156 0x16cc54d4005800a 0x1446940e78cea))) (q (q (w 0x4ce175800d1122 0x106c29a831b06ed 0x1d643f18cbf12c2 0x17dc3eb84bf0982) (w 0x22bc52f85bf0282 0x224414180050266 0x214443e81af001a 0x9645d287368267)) (q (w 0xc243dc8a871076 0x14b4033800d0266 0x38240e184808267 0x2c435488c7116a) (w 0x1ee44df8a87119a 0x2c609982ff000a 0x5246d380af020d 0x6a41ed8973093e)))))) (q (q (q (q (q (w 0x20a454885bf0b7a 0x3b445a85730fb2 0x2be0028a5f05fe 0x82433e87851035) (w 0x1aa44598e070a9a 0x229c28b89d5015e 0x1407681330162 0x18b44f189ca8163)) (q (w 0x21f41dc8283115e 0x1ee410c82e305fe 0x174007807d116a 0x14033800d1122) (w 0xf6c2858b42801f 0x24c2fb86450b6a 0x6c07388af1376 0xfc4598a5f01da))) (q (q (w 0x1fd43e586f70fde 0x1be438986f31296 0x21f400688910506 0x22ac05884b3000a) (w 0x103445a4093801e 0xc2450f8a870d52 0xa0c37b88290126 0x19c006889110fa)) (q (w 0xfc4598a5f0966 0x1400788ab0162 0x26fc354845e8127 0xfc45988ab01da) (w 0xea423f891281cf 0x1dac570853701c2 0xd4c413828b165e 0x22d411f85730fb2)))) (q (q (q (w 0xdd40a480a9073e 0x594689849f052e 0xa3407383ad0092 0x22cc52f809305fe) (w 0x131401f85490966 0x224400788ab0162 0x3e00280ed001a 0x1aa4024c1231169)) (q (w 0x149405480488127 0x3c033809313aa 0x1260028a5f00fa 0x122049c00f03c1) (w 0x22ac04986a9015e 0x2352024c00500fa 0x224402482eb000a 0x140248045001a))) (q (q (w 0x15e437d88a4808b 0x22ac2a6887d00e6 0x12645980ed00ba 0x1403380bb0159) (w 0x229c02480ed001e 0x174455803f001e 0x132a024c0451166 0x3c038811100a6)) (q (w 0x1adc00688b3000a 0x14e03380450092 0x26944ea82e311a9 0x12435b80530a02) (w 0x19c0068891114e 0x114459803f000a 0x19c02e80e8808b 0x37a2024c00f000a))))) (q (q (q (q (w 0x1f644148a91001e 0x1402488b5022e 0x14607a80508093 0x17c45785f70fa1) (w 0x22ac45288a70d66 0x14100800f00ce 0x1b401e4053808a 0xc24024805100a6)) (q (w 0x3e002800f008a 0x297c084403d9c26 0x22a201ec005007a 0x25cc3d280831886) (w 0x12ec3ec81a91052 0x15cc12b887d003e 0x12cc45986a9116a 0x1bc45588a7007e))) (q (q (w 0x3b4033800d1122 0xf45858a07000a 0x160078e13001e 0x3444880670006) (w 0x1a243a38a78801f 0x1aa425c81930ca2 0x22cc007805d1156 0x219c428827d01aa)) (q (w 0x3444882f11152 0x304459401f800a 0x34448886701aa 0x2ee401ec00500ce) (w 0x86c459401f803e 0x224402e88ab0d52 0x15cc08f4045801a 0x22aa024c8b501da)))) (q (q (q (w 0x14024805384d6 0x1d72024c01f1b46 0x229425c8c930e26 0x12402e88ab1152) (w 0x224400f8da301da 0x1aa40754049801a 0x1c600f804917ca 0x22ac5c880850fb1)) (q (w 0x1c445a86b70466 0x3b4033804917ca 0x3400f8da3000a 0x219a00fc00510ce) (w 0x17c07d4049800a 0x9f40338837114e 0x1bc45582590092 0x1260068891003e))) (q (q (w 0x22944378b0b0079 0x22ac07683d70092 0x229c454801f00de 0x6ac457401f803e) (w 0x219a01ec8670c9e 0x2244428803d070e 0x380452f8005001a 0x1b402e88ab0d52)) (q (w 0x7c036800f003e 0x15345748a1c807b 0x19c6fe805d1156 0x22cc00f850101da) (w 0xf6002803d001a 0x229c01e8da31149 0x1400880ec807b 0xc01e83fd003e))))))) (q (q (q (q (q (q (w 0x14033800d1122 0x7c07a88a68093 0x136a038c0490606 0x1b445983331192) (w 0xff402e88ab01da 0x12401e88a7003e 0x1aa43b3403d80e2 0x1400680510093)) (q (w 0xfc459801f0606 0x4445a4051807a 0x140288b9b01ca 0x1bc4558549003e) (w 0x4601e80ed098a 0x22cc002800d0091 0x99c001803d007e 0x224400f80110a16))) (q (q (w 0x460028067001a 0x229c31184b306a5 0x3b403788ab0ae6 0x4445a83b9162e) (w 0xdb200fc00d000a 0xc00f80670b8a 0x14033800d1122 0x11e400280d8803f)) (q (w 0x19aa01ec01f0d22 0x22cc35486850bea 0x229c3598851007e 0x4443e800510ce) (w 0x7e01e801f00ba 0x22cc3a5862f02bd 0xb9400f850b01aa 0xf4428800510ce)))) (q (q (q (w 0xa00fc01110fa 0x1cc06a88b300da 0x21f4033800d1122 0x1443384e50022) (w 0x17c1544003803e 0x2c5c03388a70d66 0x22ac00f80050022 0xe006800300de)) (q (w 0x22a442884b9152d 0x2c5c35486a10c36 0x17445580050006 0x364008887d001a) (w 0x75a007c00f000a 0x3444888b307c6 0x19c243800510ce 0x7e07680030946))) (q (q (w 0x229c02f85f51ac5 0x7c3548be50d0a 0xc454800f00ce 0x35a01ec05d1156) (w 0xf44528b5f0dea 0xc8a01ec00f061a 0x2edc569834b03e6 0x12c425080bf1402)) (q (w 0x1e941dc80b7162e 0x167408987591052 0x2c2c45284a3090e 0x3c0028867104e) (w 0x22d4506882d0f8e 0x344488067007a 0x21f407680031152 0x11ac455403f8022))))) (q (q (q (q (w 0x229401f88a70466 0x209c0e888b31616 0x224401e88b5141a 0x4443e80ed001a) (w 0x22a40028867001e 0x367c342403d8006 0x1e9c3f886a10c36 0x22ac022801f190a)) (q (w 0x224417388b500ba 0x19c2438867001a 0x4443e808d000a 0xc454803d106e) (w 0x18e200fc0ed0946 0x156c1a5834d002e 0x2343fe893900ca 0x22cc0e887a2802f))) (q (q (w 0x17445586a9190a 0x229c1b982e7116a 0x23400f88a5002e 0x121c01e82d5106e) (w 0x3c0e488671152 0x14008887d0006 0x34448806701da 0x13440318c2a8007)) (q (w 0xb2c1a34005899e 0x512006cdd9067e 0x3e47e82130052 0x702008c0031161) (w 0xe3c170865502fa 0x34407f4017852a 0x6ec47e896314c2 0xa5402e82e1002e)))) (q (q (q (w 0x3c0ba4017871e 0x1e845cc400f91fa 0x2674006401f9006 0x1741c78017001e) (w 0x97c640400d852a 0xdc1c7805d03d2 0x48407f400f801a 0x96c19f834714c2)) (q (w 0xcc00782e101ba 0xe3c14a805d001a 0x3e00186ba801b 0x5e00187e91161) (w 0x1cbc35e8a571919 0xfe2bd88a8807b 0x374a022c3f10a19 0x38fc16d82bd028e))) (q (q (w 0xa344128e191d5e 0x1264b8805d05f6 0x171a028c0030b91 0xc29540638006) (w 0x19e001852880cb 0xc4a036c0031181 0xc479406f8006 0x1ce00186b880e3)) (q (w 0xc5a03ec00311d9 0xc5d440858006 0x24e0018aae811b 0x36ea023c003008d) (w 0xc18a40a98006 0x2be00187c2815b 0x1c0a001c0031c19 0x247c62f86310c66)))))) (q (q (q (q (q (w 0x19641f288030f42 0xc58c8a7c8163 0x12e413c8ca48177 0x22d402e88ab05b6) (w 0x200c4c280bb157a 0x121c45482e30cb2 0x219c17a88371572 0x17c0f340bb8006)) (q (w 0x2af445a805d1156 0x5428c88a70cb2 0x22b417180bb006a 0x2ae424388a90032) (w 0x2e5c00182f5106e 0x3214274401590ce 0x196440187a1157a 0x20c24388a9115a))) (q (q (w 0xbd441b8ab9002a 0x54a00ac00310ce 0x2ee45688a700be 0x2ec28c874301a5) (w 0x1f1c44e84ed0106 0x20344e6898d0f42 0x12e432c88051006 0x121c00a80471156)) (q (w 0xb8c55c80191152 0xbd441b8b970006 0x4bc569401590ce 0x44c4fc86270c4a) (w 0x22a42438b3313fa 0x20343e3880b1296 0x22aa023c8ad0cb2 0x25445340bb8a7e)))) (q (q (q (w 0x11c0518bf709f6 0x1df417a88370006 0x5445286591016 0x22aa00ac867115a) (w 0xe12023cc950132 0x9b42c684e717e2 0x2564c283e914de 0x22ac69884b90315)) (q (w 0x200c04a88b500ba 0x8fc16282e30cb2 0x13dc45488af037a 0x5443382f5106e) (w 0x2ad204ac003172e 0x22bc04a80999246 0xf6c04c88ae812b 0x4d445a4095812a))) (q (q (w 0x25600180950d16 0x16e204cc2fb03d9 0xa6c3ee40c1852a 0x34e17e870881a3) (w 0xe9a06ac7af0601 0x1444137405d80ba 0x36622388aa81af 0x22aa06ec44f1155)) (q (w 0x110c45540e5889a 0x3a607c88aa81cf 0x22aa075c0f31155 0x14b408040ed9c22) (w 0x3d6296845081e7 0x41207cc52d08a9 0x14b43fb40fb8a5a 0x1e296800681ff))))) (q (q (q (q (w 0x2004c52d0011 0x84012400184fe 0x29e05388a8804b 0x366c01c820d0181) (w 0x12a425388b3115e 0xef421289bd19ce 0xa841518891142e 0xb8c00c809f04fa)) (q (w 0x22a445384b10a3e 0x13dc32c8805139a 0x219c17a883707b6 0x4060018b97002a) (w 0x4041ed84f7014d 0x5443382f5106e 0xa8465241018006 0x4161de886712a2))) (q (q (w 0x12e42738abd09d1 0x41c08284d8820f 0xf6c27b88a90202 0x219c17a88370a3e) (w 0x3492080c003002a 0x22cc5f88603102a 0x22d46408c4f1122 0x12e405d41058d16)) (q (w 0x1094249848f020a 0x3944574107894e 0x188c4ff85f70176 0xef425c8413116a) (w 0x18d466f88ae8213 0x22d2082c1050c36 0xef408481050d16 0x6404f8039020e)))) (q (q (q (w 0x40404a87170a3e 0x2e5c001801505c6 0x25643382f5106e 0x104c04fc6231169) (w 0x22d2080c4b90b7a 0xca434b8891071e 0x6a4124824f05be 0x189c14080410b86)) (q (w 0x20c38086eb012e 0x313c02085dc812f 0x22d401887051902 0x186c31186270c82) (w 0x4c20289fd0276 0x4ec3ac80970dae 0x162c2c084e88027 0x40453f8adb0026))) (q (q (w 0x1df44a589850f42 0x201440588030fe2 0x20dc0aa88a90cb2 0x23417a8095114a) (w 0x219c00a80031202 0x13dc454401385c6 0x229400983db07ca 0x20dc0018015012a)) (q (w 0xe2009c86705ea 0x200a018c5051ae6 0x167a020c80501b6 0x23625189f90a5e) (w 0x366c08586110d19 0x25641084ff0ce6 0x1dd4360811b0d91 0xb0a04bc3eb0ee2)))))))) (q (q (q (q (q (w 0x8442a380d300d6 0x13d41f8848f00ca 0x19542d68e1909f6 0x2c64640828d0e1e) (w 0x4a2032c6ff0d4e 0x3d40158163000e 0x2c2d781790be2 0xbec0b881c1050e)) (q (w 0x323c0ff80ab05b6 0x19431a87630d3e 0x1bfc700828d0826 0x3cc01485468017) (w 0x2c641c7869f091e 0x38fc40784fb028e 0x20943878eaf1c32 0xa342098e010016))) (q (q (w 0x3f42fa8b830017 0x4d4703406590ce 0x1a3415b8e3e80d7 0x17bc07a802b01e6) (w 0x227c170825b169e 0x82c32a85ad1c32 0xdc14684130c6e 0xce1ca8db50066)) (q (w 0x1ae2fa806b1706 0x19202dc05b1855 0x5c2032c86700d6 0xa6416e80cf03b2) (w 0x29a427680570106 0x2014401898d0f42 0x1b8a035c2fd051a 0x14644e440d397d6)))) (q (q (q (w 0x2c34730875081b7 0x4062af841e81fb 0xaf416082fb1471 0xd845a789b700fe) (w 0x13e125804e820b 0x1d42083c3b50d69 0x1b143c7410981da 0x15bc0434111894a)) (q (w 0x1fc43888026810f 0x6340ca876b0fc6 0x339c3f588051016 0x1c4423240278cb2) (w 0x15fc4a580968227 0x12d425884b70906 0x2b646528abd1016 0x2ea08bc6230cb2))) (q (q (w 0x39405d411f81b2 0x19644c08a4c81cb 0x4a63158c568247 0x194c2d785ad069d) (w 0xa4c6d08e1a825f 0x2ec59a87508267 0x1cc34286890476 0x4ee77e8068826f)) (q (w 0xbc26e81270d19 0x1360268a60827f 0x2ff440289cd078d 0x126c00c88188283) (w 0x9c40f2414387de 0x224c06181990372 0x13d45648e730032 0x219a00cc0290286))))) (q (q (q (q (w 0xef472740c38282 0xb8c21680650283 0x674408801b0126 0xa7c726807917da) (w 0x1aac6e384ad0186 0x13cc1f78e731042 0x4402884ff09ea 0x94462580f68037)) (q (w 0x6646618bed1c8a 0xfbc739801b0032 0x12b427f84f509e6 0x6641086ab1b8e) (w 0x16d200dc617027d 0x32bc47540939706 0x138423480ba8187 0x4fe24e875081ef))) (q (q (w 0x18944bf40f781ee 0x1bdc12385b68287 0x420a2c7cf138e 0xd8438641478cb2) (w 0xee42438a108293 0x52400881538d22 0x5c36c8e9d05c6 0x104c163803e82ab)) (q (w 0x5c36c88b510fa 0x7c209415582aa 0x54c45a88a9028e 0x121c171814902aa) (w 0x4400b8e9d0db2 0x136427e8072803f 0x4cc34483b30293 0xa3432a82e3057a)))) (q (q (q (w 0x2adc05d4153803e 0x55e0dd829682ab 0xaf427083d517d9 0x7403181ee82bf) (w 0x596039868882c3 0x1ec017819f04d1 0x2fb442c82bd0576 0x4400f828d05c6)) (q (w 0xaec0348ca082cf 0x4400f828d05c6 0x328a0b7c1670056 0x18c0b081eb037a) (w 0x35c0b78171803a 0xb8c00f801104d2 0x5d60b3802b005a 0x6140c3887b09c1))) (q (q (w 0x5bc1b0801102ea 0xb8c758416f9d3a 0x7c3d5828d00f2 0x5e61ea848882eb) (w 0x3520bdc9251731 0x38fc09280cf03b2 0x66c27083d30136 0x1eac03c885902ea)) (w 0x5bc00f828d05c6 0x9b82ce 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,762596454446163486473525157912),(1,12215287865),(2,841827035144225535294028587026),(3,837759151358828635),(4,878304192388882523),(5,631425893301556232406976340142),(6,140203437547703),(7,17249042656),(8,120),(9,12080586809),(10,123157382897721),(11,12215058489),(12,5213210694031706978137464867496085),(13,9335106462371389472940),(15,1139527815928389689),(18,1657520383324430375),(19,299614134452231752484420911157),(24,1013428127148654750),(25,631425893301556232406976340143),(29,13020446739),(30,963224948873010087558943883282),(31,117655865090098),(32,933440039066194784690918350876),(33,8458710684609197477786517288443928),(34,118211393167513),(35,1720574077783859287),(36,631420452360505620345168240809),(37,71637525628660968320155805),(38,128655880896661),(39,23576378033471526839533598),(40,1908904),(41,959376683873534042),(42,7158196988744320671892),(44,544988886930628661),(45,25692219515670119061856277),(46,9408686257138436579481),(47,123159530152027),(49,1908936),(50,1148536114761277492),(51,1008925627905540248),(52,139103993036956),(53,513176219078725772610663153324398211670098),(54,13422755912),(55,101717040857240),(56,15704457322),(57,17249059040),(58,846777347407585433),(62,15033368672),(63,116558635663509),(64,1076489516377096350),(66,101716906541208),(67,3992312524228341587282630956559574516860395543),(69,26297014565956549695709207),(70,12986944727088728973344),(71,102262702227511),(72,164714612135303803259391174949779546587159),(73,23892672580),(74,9335110965421261004987),(75,886391062911470365063982071826),(76,8560113508450185797768),(77,1139527815861051449),(78,11437233557518980227103),(79,2080879),(80,12618536800306984607799),(82,873798943896756375),(83,117661972242482),(84,140204645810366),(86,55012803315553413828378772),(87,123159664590943),(88,314473343452909671517687889944),(89,208922242687067),(90,123153691680859),(92,871613154393567495822409670677),(93,1654874),(94,118761685819587),(95,12618009843415447429151),(96,927844889882189994),(97,8634085099339497635896),(98,7600914337965785956502),(99,26307584030),(102,199020128329802),(104,8670811988390464225443),(105,3357681261968605069340),(107,1013427027637010588),(108,129206375243866),(109,117111747322009),(110,129206240960602),(114,15772278874),(115,112713566543962),(116,102815008776282),(117,102814874558554),(118,873801142919979098),(119,968378385771700377),(120,70124191552760944002015342),(121,837756402579759195),(122,927853687049044059),(123,959379432652603482),(124,1053955576194228315),(125,837759151493046363),(126,8633990565534805172314),(127,734173611150237787),(128,12544222866021097381913),(129,1058448729051619482),(130,626461739957447016202626285720),(131,128656552321223),(132,106665178579034),(133,972894630990676130),(134,31608786783903552322944493797692688067226759446546),(136,237708971168674597678637924370),(137,318056374857782586284080292223446611755157895365623847),(138,6896328777757587974243245244186668),(139,4686017983609156730930),(141,24025358371),(142,1153060608532758708),(143,15772262490),(145,544996035299909705),(148,215512802779166),(150,9372008968164295917735),(151,8670992148869508694197),(152,9408915967108852539586),(153,64382458077957500022628501),(154,140203504623791),(155,139654957105242),(156,24025423919),(157,76473229019718273272873115),(159,98966248267866),(160,108310016393272),(161,24025620553),(162,1896081970824888373),(163,376),(164,1157564756641095876),(169,628950012448123126726033481785),(170,13423386714),(171,7896035226495780937880),(172,1148557008301416631),(173,13134568215973757943826),(175,76472417308925387888541844),(176,7379526388583622803608),(178,139654957105340),(179,1139527817404784697),(183,1139534415078531129),(184,60453264678754269038674072),(185,12214247475),(187,109959283826773),(188,959379434061897876),(189,544987238065954838),(192,544983389372342325),(195,103916332425365),(196,972894631259185314),(200,2804202359321729925138),(203,118210990170265),(208,130303403532450),(216,4464607520626634588213),(223,66527634923599),(227,70124486759215669169111176),(233,1148521271623303343),(239,140754468823227),(241,12027664488512367419461),(254,52178243255080958149180773441946755098),(261,8781713157804248031390),(271,109964384485466),(272,202317522141229),(274,130307833028780),(283,139103925870749),(288,15238528364692187340834),(289,7464813135786007812217464670109724),(296,7969961813828573528213),(297,210015244501039),(298,195720317870121),(304,76473229033234568840495257),(308,92369178271801),(310,210015244607550),(328,67706782585846011698282644),(329,13020602547),(339,8744810637167464710316),(343,1540282755446251587),(351,126037305920902459894153284),(358,886388644986017123067207319570),(361,207265324687402),(364,9371954913422284636255),(372,1585320401323122767),(374,100066833408057),(377,195720251088969),(379,26039132188),(380,29017651170518961222033452),(389,14463832681887333883996),(392,846779545894019226),(403,959377233092559001),(407,2877975834164675797022),(424,113949191490409745657290805),(427,116556621914203),(428,2804179850670448672796),(429,6247289200000490015721345511735332),(430,117661972283475),(450,2877975834164675854366),(452,1787965339506991138),(461,871607714227388233341081264194),(464,76773726363573865208463530),(466,1657453313115562057),(469,202317388062799),(476,139650460467263),(479,4464598513427849748536),(492,23891517517),(495,229256563794011),(513,231459412705401),(515,1720492713923428443),(516,8302007721203085123744),(521,2089050),(522,76473265913203121821540508),(523,1630362445917315146),(524,9408686257138100986029),(526,1720514711337484379),(532,1697926885688483927),(539,140204712927405),(540,1711491012092592219),(557,71637488735172821102379162),(560,1585320401457225797),(569,1540348728828452886),(574,210015244394575),(579,15034138719),(581,972895731039404229),(588,140754468823221),(590,98966449619093),(609,229254282010674),(612,1531274456545533971),(614,118211795427476),(632,9445881507353287950488),(656,572023679237087288),(673,909835989534859443),(674,6198650977310227185684),(680,13020651699),(689,970660447901479771122325479470),(692,208915598319661),(694,210015244525659),(704,188022595969103),(706,1540281106178498585),(711,29017724957496355705962526),(717,104575662488404121520398365),(736,959377233696678041),(746,109416420715180136038219818),(766,195720251088973),(767,195720250826797),(772,1058449279075770522),(773,195721459048525),(797,7932973754488771240105),(799,9372008968164296212682),(818,123153825914971),(820,195720317902893),(825,15772115107),(839,1517740015546105896),(841,210015244214319),(856,115464517409318824833572937),(862,213859441066002),(864,216058464321554),(867,1139511323186798761),(869,15385070996816761626652),(874,229253677752355),(876,118211795656857),(878,210015244476503),(879,213310356422684),(880,216059135492124),(881,217708402933788),(884,227054654545955),(885,213860246470686),(886,208915598368813),(887,217708537167902),(895,1148557008972816567),(899,1062978719843999914),(903,15772082339),(904,28522151983),(908,118211795820740),(909,25301082206),(911,202334165368911),(912,22971509232241996432949276),(914,544988887333380116),(927,195721458720809),(929,972894630990766259),(930,1878047777616207907),(932,3383607),(935,1067471873238196379),(936,1261658),(938,1860056470931521615),(940,3416379),(943,4686017980310755983416),(944,32342123319908009335046172),(945,140203773485214),(949,3416411),(953,3252551),(956,544994935721033784),(958,3481929),(960,9371792768990681841823),(961,3219787),(963,9408897926870947217567),(968,227057674674255),(969,27985068082),(971,544986138151632969),(974,544986138151632964),(975,117658147291287),(976,3383639),(980,3219805),(981,959367338091905177),(985,25636626494),(986,6936791021113813442668),(991,27505239355246035083657239),(995,3514721),(998,66527701696548),(999,3449189),(1002,3136257270044453732370),(1004,25636626526),(1005,70124671222156655263391880),(1007,17047609503),(1009,3416427),(1011,55617340003330373889319048),(1013,8121057348),(1016,3481969),(1018,27716632626),(1023,128650981179448),(1024,819747494715351077),(1027,68727597662264),(1028,36573400627103147153924121),(1040,118211795853513),(1042,15772180658),(1059,29017208394613598349279262),(1066,9335119983615833448601),(1070,1878069771338661941),(1071,563016479579480093),(1072,824258248953847956),(1082,210030746918991),(1083,14094852773211485650975),(1085,13221437476),(1090,1878046128818544679),(1093,117580653940344504654872601),(1101,77682892686577302802784439),(1102,23891189805),(1105,12544200348022960726045),(1119,9371999901034610196536),(1127,69827109306424),(1128,28522897518),(1146,128655075156022),(1154,6936795524714514554937),(1157,66525956866098),(1160,215509513912350),(1164,1720444884026351671),(1166,139104127639708),(1176,24025849894),(1178,9335115465171859439803),(1179,1139541013624758459),(1182,6288126397753543026389018359554098),(1187,140203705983135),(1189,3481959),(1192,8120729636),(1193,23892369444),(1194,140201558532283),(1200,199018987479082),(1208,15772065955),(1210,4464382312605236477972),(1218,3383679),(1220,69827109044280),(1222,3416405),(1229,25703686200),(1232,1720444883154198590),(1236,3416445),(1241,66527835914278),(1246,23891779620),(1251,3449209),(1254,3416421),(1255,572023680512278584),(1256,3416373),(1259,24026603630),(1263,3137657),(1264,69827109437502),(1267,24026013734),(1268,24026013766),(1272,25502392412),(1276,1585320401457192992),(1278,196819964059721),(1281,1657385143260258377),(1286,14093884482798926389303),(1287,12986944727639021772832),(1288,69827109306430),(1290,3121273),(1306,23891632196),(1309,195720318197837),(1310,8301940156211544694937),(1314,14295400517),(1315,195720318132297),(1335,210015244607582),(1339,1531274456680013892),(1341,1531273906789957709),(1346,118210789105823),(1348,196819963797539),(1351,206716306645045),(1364,13422485575),(1368,968382784556425378),(1370,24025849926),(1371,13624737989),(1374,8523817054),(1375,563016481123303480),(1380,810733705035440277),(1384,15168102581),(1385,2877899259225504448536),(1388,8121073734),(1392,12765570287955625025562),(1393,572015983058468937),(1400,24026931270),(1406,23891124260),(1414,128656686538949),(1419,102266796671027),(1420,140201558532279),(1425,544985588395606066),(1426,207272975974527),(1428,118761685704857),(1429,112712626946228),(1442,199023081144427),(1444,140754468430005),(1446,118761685852355),(1447,1139515171880214698),(1456,128657088421972),(1457,1540300897656692806),(1459,1720444883153936415),(1460,11437481256048577101871),(1463,9335110951675620638893),(1473,1917037),(1477,9408902456310104449197),(1478,11437260581316170539046),(1484,1540282755714834454),(1487,25300713522),(1488,195727567003756),(1489,544996035299770424),(1491,27505866598602031528951835),(1493,1531277205324841037),(1494,1148546561665908910),(1498,8744603470484557111450),(1499,2804103275731411501080),(1511,210561980129335),(1514,1022421581367271574),(1515,38386272807148185243189276),(1525,218259165700130),(1526,139101912670389),(1527,118211795779737),(1528,227054654545973),(1529,3210053249690054672402),(1530,229254281846834),(1538,229262402215986),(1539,213860716535842),(1545,1071985917353828522),(1546,123709488275604),(1554,15704514671),(1556,1603340846676647972),(1557,3136257265096450080786),(1567,216059739791394),(1570,12986944727638283100185),(1572,544985588529823794),(1573,16040935583),(1575,140204713033953),(1580,68727597662268),(1594,1711436583985127484),(1595,1139513522209980564),(1597,229253879095315),(1600,140203705983159),(1602,1540284404982276118),(1603,1720444882751512638),(1604,1540300897656692758),(1607,9408807852129016660127),(1608,1540284404982276166),(1609,1540284404982276169),(1610,1720444883825287255),(1612,1387139475112747028),(1613,140204713017569),(1618,8120844338),(1620,1720444884026613847),(1621,130305551278274),(1623,66527634686008),(1629,1062978718233223331),(1631,199018987479114),(1639,124808261599429),(1643,544987238065954889),(1648,140204712927420),(1649,124808395817159),(1651,8121049124),(1654,202317388046415),(1664,94569275646117),(1665,15385413319322950934635),(1667,878300893853974677),(1669,11073953900),(1675,7859159751647963676825),(1679,139104060137653),(1686,810737553594581141),(1690,118761685704863),(1697,140754603040975),(1704,102265051635863),(1718,7933027799882651680919),(1722,88521290481813),(1723,963877533245440151),(1727,1013427027838517396),(1729,130306423758996),(1731,103915929772194),(1733,13135468919956313620525),(1741,139101912670395),(1746,140204712927422),(1750,4464548965035050205204),(1751,123709353566356),(1754,855784546662473897),(1755,8560118008201522495624),(1760,968381133946601622),(1761,7010587006258986164374),(1763,118211795869897),(1771,64382531563124441716531250),(1774,139104060276923),(1780,196828286599368),(1781,210022425419838),(1786,102265185853589),(1789,138552223965370),(1791,12214296627),(1792,140754603040951),(1793,846776247694688313),(1794,206720401080441),(1804,968380584794800279),(1805,959373385405841557),(1823,7158138430403755819156),(1847,544982289659494429),(1860,226511610380409),(1864,1612417324492259366),(1870,123709353795737),(1879,1058463023441027221),(1887,954852741670437013),(1904,1720477324451766382),(1908,139104060276917),(1910,959373384130699413),(1912,196821104910415),(1917,117111613096084),(1923,36573142359167619555549221),(1927,824258248618221589),(1932,2081020)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2451806 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x33e0af806709b9 0x19e03381570311 0x356243817b1151 0x4962438a111169) (w 0x20c6a880d50ea1 0x24062415f8056 0x2601580e7087a 0x103c20887db0d11)) (q (w 0x241dd807304e6 0x370c5ea81bb1c36 0x4941ba815f05be 0x13640158163005a) (w 0x59c067806707aa 0x26c134828d02de 0x26171801f0022 0x5bc062c36102c9))) (q (q (w 0x360c15c817081cf 0x20840b780730d0a 0x9a4073800902a6 0xb8c00f80110136) (w 0x154079400982ce 0xf4c70c863b1c7e 0xac146886109c2 0x13416b8dc08057)) (q (w 0xe54024802b1b6e 0x264209838f072e 0x7400482e300c6 0x9a400f81671042) (w 0x582015c0110136 0xac6da82731a16 0xb414f80651042 0x4404d82690012)))) (q (q (q (w 0xae0b382e3003e 0xb6c6bb8c4b0d4d 0xa242438090805b 0x22a444880d5007e) (w 0xe3c58c8475115a 0xe8c4128b83005a 0x19c0ab8e1b07fa 0x24209802b019e)) (q (w 0x59c0b7809b04d2 0xb8c00f828d0022 0x25545d64009898a 0x62200fcdc70832) (w 0x1372015c4fd12e2 0x208427f86170032 0x1f8c5a28b4e8033 0x2e019800a8093))) (q (q (w 0x22a2019c07902f1 0x16d41de8149008e 0x200c4e687e3130a 0x1a342fa865b100a) (w 0x2445a88af0d12 0x2f465540478022 0x22a2026c4d90d1a 0x107202ac8af192a)) (q (w 0x152033c803130a 0xffc3bc40999336 0x26e47588bd156a 0x30a05ecdff1949) (w 0xefc452409b8136 0x202c4a5809b115e 0x242fa809b8cc2 0x11c3468ce10022))))) (q (q (q (q (w 0x240a084e08187 0x1a403d85f50022 0x30e061807b8d1a 0x674160819f0159) (w 0x187409140ad8582 0x33e45288af1706 0x39e1468b830f69 0x3cc27d803519c5)) (q (w 0xdc22980ba81e7 0xc443c083a101fe 0x3f426c41238406 0x1e0407f40fd8176) (w 0x22b207fc2030622 0x1e8420980a18142 0x44092c87d1d12 0x226a0a0c04719c2))) (q (q (w 0x8941db802d08de 0x1b1c0998ad10c2e 0x1a34146868905f6 0xabc12a8086805b) (w 0x21442c283ab08c2 0x20dc454848701aa 0x1e844a584130b6a 0x273440687c71006)) (q (w 0x202c3f888ad100a 0x17d400880090cc2 0x504016804719c2 0x1a3400c80470d1a) (w 0x6602380c30d12 0xf4430b82930159 0x30c34684e107aa 0x4400c80e70032)))) (q (q (q (w 0x61443d84de8033 0x1e428c85c11a2e 0x1ec06180110032 0x200c3d080a08033) (w 0x22d2016c87d0cc2 0x198440189851bd6 0xd841dc80110012 0x3f426e40478032)) (q (w 0x28608f8bec80f7 0x22d4056cc871151 0xee43308803130a 0xd8400880090056) (w 0x6402380a117da 0x11c05080188057 0x26144d088ac808f 0x22d41dc8e051006))) (q (q (w 0x641b08011008e 0x105c375402b8056 0x38406f87610dbe 0xc9449e81f503ee) (w 0x3692023c2830646 0x1f8c3a4804706ea 0x198440288030eb2 0x22442d2887d09fa)) (q (w 0x326c24c85f508de 0xd2400880090d56 0x645f6845706c2 0x22b2023c02b0826) (w 0x208409240c3819e 0x645f680110186 0x1932061c0470056 0xf436f82f7042e)))))) (q (q (q (q (q (w 0x5b412480e301be 0x2e341418323064a 0x229445688910946 0x1734209845710fa) (w 0x1fc44028759139a 0x198440187491016 0x192c30d86a6807b 0x190c33486e081bf)) (q (w 0x115c06f8243018e 0x252c3f88805139a 0x37e25186611016 0x329406f81510119) (w 0x2294448828306f2 0xdd4456883710fa 0x198440687c7007a 0xd841a480110012))) (q (q (w 0x30c023802b0826 0xb201ec01917da 0x104c023803d1042 0x2fb400880090056) (w 0x321c424402b8032 0x5742d3403d907a 0x13f426c8d3508da 0x645f6802b06d2)) (q (w 0x640508de8808f 0x1ba41ee808a8143 0x1a4c25c8c8916c6 0x20dc44888a90f22) (w 0x1e8405088a5116a 0x202c401894b130a 0x4400480470cc2 0xd9c06b801906c2)))) (q (q (q (w 0x22b2023c01906d2 0x1fc44528c25074a 0x1cc33084991016 0x11c0088009116a) (w 0x38640798e3e8143 0x1c3c4128eaf0caa 0x30e146836906c2 0x22b445484290cb9)) (q (w 0x2ec06c88b5115e 0x28441080110012 0x37e023801917da 0xea43fa83210a79) (w 0x1e846488c850116 0x200c37487550ed6 0x1d7c1be84b9100a 0x224445484870cba))) (q (q (w 0x37c45a8837115a 0x2402380a11042 0x645f683610022 0x326c23784f0808f) (w 0x2865f683690d56 0xf9c04386070121 0x32142c285811926 0x252c3d087c71922)) (q (w 0x202c401880d0dd2 0x22a4243865d0972 0x131441b88ad1122 0x115c1b080110012) (w 0x11c050841317da 0x30c04d40878032 0x284043882100ca 0xa7c01580470826))))) (q (q (q (q (w 0x645f680110012 0x2c2023ce9d0057 0x22b42438b67141a 0x19844018985008e) (w 0x22d444888a9114a 0xcc05b83610012 0x2fb4008802b0db2 0x2da411040478032)) (q (w 0x2741f08ad3176e 0x128c2cd89f90506 0x121c43e84b91922 0x224445488a5115a) (w 0x104c05b845706c2 0x202c3f888050ed6 0x1f1c40187a10e92 0x1b6474e8661101a))) (q (q (w 0x2fb40158033008e 0x6600880090032 0x1eac0c2895309c1 0x198440289cd0032) (w 0x24008802b00f2 0x6602789608013 0x1d42015c0f71b35 0x4ec05d403381d6)) (q (w 0x127477d40478ea2 0x14e0048052809f 0x223c46f827b1891 0x2614001805510f2) (w 0x22a2032ce051006 0xee405640798dba 0x200c4c28078810f 0x14c45a80030cba)))) (q (q (q (w 0x200415840798012 0x18c0e388670a8a 0xd240938d2d1b0e 0x381440289d1009a) (w 0x74004806f0006 0x1e460a84fd00ae 0x4fc26e404d8022 0x1444004806500df)) (q (w 0x240374065809a 0x1e6026851100df 0x1a430480290215 0xd8c696810a8053) (w 0xa624e8029024e 0x134288808709ba 0x200c03c898500ca 0x19645a80091c0a))) (q (q (w 0x154400d8bb50d19 0x266c6f540799b36 0xc45f80790772 0x1c641e883bd1042) (w 0x188c77040878012 0xa42018829116a 0x19460a849d010e 0x4402685110012)) (q (w 0x1960aa84d8809b 0x22d4026851500aa 0xc32d8803130a 0x19cc130409b8012) (w 0x225a050c515013b 0x19464388830086 0x145405b80a10772 0x2614402809b009a))))))) (q (q (q (q (q (q (w 0xc32d88030e92 0x1ffa021c8b50012 0x2fbc1de80090006 0x17c204dc04d0086) (w 0x8b4056cab7199e 0x24740508b2b06d6 0x2fbc03b809b00d2 0x1340048043099a)) (q (w 0xd244ba40438022 0xdc58680ba8137 0x154477683a101fe 0x6c1e8868d045e) (w 0x36c26c80771b36 0x10c02685151b5e 0xdc04c807a806f 0x13428a80090006))) (q (q (w 0x2660048866806f 0x28606d88551bb9 0x15c03b809b00d1 0x2640508b171b5e) (w 0x14540048003006e 0x4445a8043009a 0x15446cd8122806f 0x1c0434099805e)) (q (w 0x208428a809900f6 0x1c641e88eed00ee 0x13401b84cd0086 0x1d443ef8df4800f) (w 0x17c42f6870701ea 0x28448e85af040a 0x1dc410802f0a2a 0x133438c83d11dda)))) (q (q (q (w 0x21c0038010810f 0x1e021804d006e 0x11c443e827b1bad 0x326c21b80030c2e) (w 0x33841a4800910ce 0x29143f54003800e 0xc48e8127006f 0x1c64d85f519c2)) (q (w 0x19c32c40038022 0xcc034400780a6 0x1b74436402b8056 0x1824025403390f2) (w 0x127401b4043852a 0x17d448e89370086 0xde00380030012 0x110401c838d0295))) (q (q (w 0x135c5648103126a 0x1a341b28d9b093a 0xf417a89888087 0x2140ee80f0807b) (w 0x17c430d8bd505c2 0x743cf83351826 0x2adc65d8d87052a 0x38fc0418472803b)) (q (w 0x1e8401e8375003a 0x26140198063052a 0x2adc65d86591006 0x22d41b284e1082a) (w 0x1c01580370d1a 0x10a00ec0090006 0x10e0ef85a30b42 0x94c09487830219))))) (q (q (q (q (w 0x26142c18ca90eaa 0xaac32788a90f42 0x4ac31f8bd505c6 0xd61ba85cd006a) (w 0x11b401a8d750b4d 0xec02184d9156e 0x15c6838ac91a5a 0x115c45a803d003a)) (q (w 0x1a341a48d9b06ca 0x27440018033006e 0x200c4c288050ed6 0x1c01583190cb2) (w 0x87c270401d8012 0x1382015c1270242 0x8b40568033827e 0xac595836b123a))) (q (q (w 0x2d8a015c009008e 0x196440187a11552 0x7445480070056 0x1d3c0604007916a) (w 0x1454032401d8d1a 0x277c2034007800e 0x1c45a802b8c46 0x127403c40078022)) (q (w 0x13641e883d50052 0x10ac3f380508053 0x169c08380cb0192 0x8e411a84a70176) (w 0x1e400d801d01fe 0xa405080771dda 0x13743a18d9b0d1a 0x144426c83d107aa)))) (q (q (q (w 0xa6015806e803b 0x15441487cf0125 0x741de88b500f6 0x144426c80030012) (w 0x4b40c1402b800e 0x24742d78205030e 0x3bb406b802b00d2 0x1d0c45a802900ee)) (q (w 0x144426c83d109ba 0x240018007003a 0x122c2d340078022 0x13f469a8d7509b2) (w 0x760018007182a 0x136400e840909e5 0xc27e8d351aea 0x2ca200ec007182a))) (q (q (w 0xc003801d09fa 0x326c37f82a6800f 0x1c6708159086e 0x2b8a001c0090006) (w 0x1b4038807d015e 0x1540018136800f 0x5432e8803130a 0x1cc0ef88b50012)) (q (w 0x22d40ef80070006 0x472003c00300e6 0x54467401d8012 0x2adc16c8011116a) (w 0x2474093812109c2 0x2400e86890d0a 0x1e003800300e6 0x1d4405d8503009d)))))) (q (q (q (q (q (w 0x1e003800900ca 0xc332871b028d 0x22b2003c8b5000e 0x36c019401d8006) (w 0x240b28d9b07aa 0x72014c003000e 0x544cd80290ada 0x22d400880090006)) (q (w 0x54592865c803b 0x1272014c0090006 0x243a88df5032e 0xa427f84dd003a) (w 0x19944674007800e 0x240018015000e 0x335a003c8b50022 0x104c45488a5090e))) (q (q (w 0x291a00ec003000e 0x7400840298c0a 0xae0018486803b 0x189c193808b1081) (w 0x5f474889b316de 0xe3c32a82e10352 0x130c13c827b110e 0x1b54041858107ce)) (q (w 0x235c25c8b9909d6 0x202c4a588050826 0xce32e88030f42 0x9e44488f5004d) (w 0x1af43b6839b0125 0xb840be85b10746 0xa04013838f0caa 0x13143c9827904f6)))) (q (q (q (w 0x3214041880d0f8e 0x1b544e688030f42 0xc00a865d100a 0x104c25c800910ce) (w 0x5cc4334027800e 0xd620984b90f26 0x1af4185854f05ed 0xf9c04889b30d82)) (q (w 0x20940d4803b0b02 0xa541c782e10e1e 0x131436a8027006a 0x13ac40687c707fa) (w 0x1e8464280830972 0xac01984131006 0x19744028867003a 0x1c0018009002a))) (q (q (w 0x326200ec0111152 0x1bbc1668beb00c2 0x4c464040278982 0xa5433988251562) (w 0xce281809c8057 0x27e201ac54f1889 0x1b844888575029e 0xac43e8139006a)) (q (w 0x22740198029106e 0x22b406784a30286 0x744338413114a 0x20343e3880b1296) (w 0x5432d8805139a 0xae00380090006 0x15441e883ef0a85 0x104c00d80f9003e))))) (q (q (q (q (w 0x20846cd8dc709fe 0x1c00e802b012a 0xf6c578401b8022 0x19540bf84f30be6) (w 0x208407a84ff0b5e 0x13d200ecdc70826 0x42c3088b8b1ada 0x13fc6e3801d01ea)) (q (w 0x13fc5a684131042 0x24c41fe8112803b 0x22bc0678b830126 0x1b8a00fc94b0fe2) (w 0x2fac5d3873303fa 0x53c013402b84fa 0x50c015811b0002 0x74452808d0052))) (q (q (w 0x1f1c6c5801f0b9a 0x1f8c5fa87931296 0x27344e887590ed6 0xfc402880b101a) (w 0x2244456827d0cb6 0x1c4338413098a 0x2400180150036 0x9fc1c440018022)) (q (w 0x3afc03f845a8007 0x33b409e8018800f 0x26537826d0c3e 0x41200cc001114d) (w 0x5dc00c401b81de 0x1fc44c28008803b 0x200c0ca818d0fc6 0x196c3e688051016)))) (q (q (q (w 0x2d84435801f8026 0x4400e88ae804f 0x2f5c2aa8808803b 0x273a014c4b30b0e) (w 0x3ac304402b8d62 0x3746cd802f0212 0x29ea019c0bb01b2 0x1d403440358966)) (q (w 0xde14a8361020a 0x1d4406c80eb005d 0x26143d9402f8176 0x163a01dc6591006) (w 0x30a201ec5910286 0xfe17b8647043a 0x161c73786eb0dbe 0x27f401e80350966))) (q (q (w 0xe041c186230d2a 0x20144c689cd10fa 0x2614405894b0fe2 0x229c1e586591006) (w 0x279a021c03b0002 0xac09e8385049e 0xdc00986230d2a 0x1df418c8043058a)) (q (w 0x200c4c2880b1296 0xdd400088a70cb2 0xbdc501402b8076 0x39bc37587a90ad6) (w 0x1e4453b8ca90ac6 0x1fc4402898d0962 0x261434983cb1016 0xf201bc6591006)))))))) (q (q (q (q (q (q (q (w 0x2614349880b1296 0x22441bf86591006 0x1bac01f8bd6807b 0xd425985871cde) (w 0x188c34a8037007a 0xac448869306fe 0x164433a83cb0076 0x1fc4402898d139a)) (q (w 0x196440189851016 0x744528001114e 0x2ec06c8ee8803b 0x7600e88b48057) (w 0x154419f82650415 0x81c074803901da 0x1d4407280dd06c6 0x4201bc0bb005e))) (q (q (w 0x30944f0401d803a 0xdd402488048077 0x3094457803b0cb2 0x1a01ec011116a) (w 0xa3c63b82bb060e 0x9c466400786c2 0x1fbc4148008804f 0x9fc0ca81450fca)) (q (w 0x219c2588ca519ce 0x21b201fc8a7115e 0x22d401f88d9003e 0x26142ff8008803f) (w 0x27343f186d50fe2 0xfe402880b1006 0x2e0c18c801f0021 0x6a00fc03d0002)))) (q (q (q (w 0x614482401b851e 0x1f3c4e385b70cb6 0x6c0f885d10fca 0xa3c0008375169e) (w 0x614701403d86c2 0x1f3c4e385b70cb6 0xa3c01e826d1052 0x1dcc3c7403d86c2)) (q (w 0x1c7c1e681e3094a 0x252c2da864513d2 0x201440589cd0fe2 0x401e88cd0cb2) (w 0x4427283fd0b22 0x2e0c00e801f0c46 0x263a28008803f 0x32bc23e83cd108d))) (q (q (w 0x12cc01f403d9746 0x4c43381b10cb6 0x4401388af0c46 0x2e0c000801f0632) (w 0xc7c169401f916a 0xec05388910cb2 0x7c00088af0c3e 0xc201dc8b50022)) (q (w 0x9a416d8db50156 0xdfc077803d05c6 0x9b4349828d06ea 0xf61fe85911dc2) (w 0x7d425281cf0d1d 0x1914323847703ee 0x16dc32d80cd12c2 0x271c3f187f10bfa))))) (q (q (q (q (w 0x20a4413882b0f9e 0x22bc5c18891007a 0xff42c888a7184a 0xf1412084a4807b) (w 0x63423d880308ba 0x2e8c32d89cf195e 0x4c43388910f9a 0x229c61288af1706)) (q (w 0x22d401e83fd0b22 0x400f803b0022 0x1844019401f803a 0x60419740339a3e) (w 0x3bc4258869710ee 0xcc00988671366 0x26143d086231952 0x196440588031296))) (q (q (w 0x7c00088a71152 0xbdc51d40338632 0xee48886eb0dc2 0x29a019c0330021) (w 0x21dc2de8bf30516 0x26143d086e90d26 0x196440588031296 0x229c45488910962)) (q (w 0x4401980010c46 0x184401b4033916a 0xe2c018402f805e 0x386200dc01b071a) (w 0x2ec27a80dd0e1e 0x1a5c44289e68063 0x2464448802f0966 0x252c402887d013e)))) (q (q (q (w 0x196c40189851016 0x22d400088a7003e 0x1a5409e832e806f 0xc6401785210d2e) (w 0xbe32d8803130a 0x28c0118029106d 0xdfc27c858f0076 0x1a4c3ec869710ea)) (q (w 0x941ed802f1122 0xb1431189e913ce 0x261445388b5006e 0x200c4e687f11296) (w 0x432d88051016 0xcc28284e50b22 0x3b82011c01d003e 0x347c2598891179e))) (q (q (w 0x28f448e86230056 0x229c43e801705da 0x25a012c0130002 0xa2c15f894b078a) (w 0x201440584830b12 0x196455e8ad9194a 0x188c00d88910966 0x22d400980250062)) (q (w 0x401182e3114e 0xcc28284e507fa 0x6e008801d003e 0x7625985551145) (w 0x312001c0030dc5 0xd84343401f8036 0x20143f180088047 0x200c4c2880b0fe2)))))) (q (q (q (q (q (w 0x219c4578ce7032a 0xc6432e8015116a 0xc6445a8027002a 0x42fa801f0013) (w 0x2e0c004401f8036 0x6c039801f0046 0x30fc65240098002 0x1a5c18f81f91222)) (q (w 0x26144b08b670d26 0x196440288030fc6 0x30944578891037e 0x2445a88a7115a) (w 0x2600880010036 0xb24127827d0709 0x15fc2be8697022e 0x252c4f38803130a))) (q (q (w 0x273c02c86591016 0x188c24c801510ce 0x22d400088a7115a 0x44004801b00e6) (w 0x6e3558b488013 0xa2c1e284330221 0x32941798a35197e 0x1ba401a8645115e)) (q (w 0x27344c687e30fe2 0x1964402880b1006 0x186c20988a70966 0x400d8891189e) (w 0x2464d85f50b22 0x61478788368037 0x16dc145800509a2 0x1e4c37480210aaa)))) (q (q (q (w 0x200c02089cd131a 0x6a002c4b3100a 0x6e00486ab0932 0x347c0c8800710b5) (w 0x221c2aa8c7b046e 0x241402b8dad09a2 0x263401a836118ee 0x28d41e28ce7030a)) (q (w 0x9e432c8805139a 0x104c00c84b3194a 0x224400d80010012 0x12cc05e4007915e) (w 0x242098019000e 0x7e080805a800f 0xd841c7805d0209 0x8614680090002))) (q (q (w 0x2e0c448861d0009 0x22bc20988a70cb2 0x1c01080010012 0x104c000805e800b) (w 0x2b4a003c0090036 0x166405f810f0272 0xb424388a9016e 0x202c4a584b310fa)) (q (w 0x1f1c17488030f42 0xb8c0038659101a 0x104c3928057057a 0x6400d88ad0012) (w 0x7a011c28f06c2 0x20c41b82cf050a 0xfc457e84fb008a 0x74c353803906ea))))) (q (q (q (q (w 0xaf40c282e30046 0x27344c6874918ee 0x1c94402880300ae 0x21f445286590f3a) (w 0x12cc0038797115a 0x1d8c00d84130032 0x241b0828f0f0e 0x23c43e401f800a)) (q (w 0x104c00088a70966 0x22b200fc01f0012 0x1ac41a40238036 0x15bc50780b9029a) (w 0x1f1c40187a1112e 0x20144c684d1101a 0x2e43df40258966 0x22a406a859915c2))) (q (q (w 0xb1409a8025090e 0x200c3d0876b0042 0x2634268880d0f8e 0x7c00d8659100a) (w 0x104c2598007000a 0x8e01180190012 0x68464780fb0521 0xb0403a82fb1a02)) (q (w 0x1a0c308891d057a 0x15c0118e010016 0x1964402898d09a2 0x104c00380190966) (w 0xa3400d8009000a 0x16008801f0042 0x242a003cc4b128d 0x56a005c88104f6)))) (q (q (q (w 0x6e13d828111ea 0x2634005801d0fea 0x197c4028803139a 0x1a44000835d0026) (w 0x1400488670826 0x7e1a888808017 0x12cc00e801b0f25 0x20144e6898d003e)) (q (w 0x44aa84930cbe 0x1443380130826 0x36941ba86ab0d42 0x7a00dc0090016) (w 0x2204547880b11a2 0x186c00d8b171646 0x2c6d286a106ea 0x4c35584130002))) (q (q (w 0x2e002800910ce 0x2e7a00dc6ab03bd 0x2a1200fc65f06ba 0x1a84040861b13ae) (w 0x6c58b801f1b4a 0x2c32f880b1296 0x4c35586910002 0x2012005c0050012)) (q (w 0x9f42098001180a 0x219c00581591122 0x4c32f8009000a 0xd6a005c011000a) (w 0xf145f88afd0006 0x132426786cb0faa 0x74456805f1756 0x26344e880190966))))))) (q (q (q (q (q (w 0x19744028803139a 0x219c20980010cea 0x1400580150012 0xe45980018022) (w 0xa046158f0712a1 0x182c36f8c07194a 0x26a42b489cd10be 0x20143a28659100a)) (q (w 0x219c00180130cc2 0x260008f18800b 0x160088005114d 0x16da005c0b5100d) (w 0x5630686790446 0x63408c80d305f1 0x21744de867907b2 0x15a44e68603100e))) (q (q (w 0x6632d88051352 0x104c32d83df1009 0x219c00284c50032 0x1600088b30012) (w 0x37ea007c001001d 0x405440198002 0x31a000cd4312aa 0x6cc54482d10112)) (q (w 0x4400980048037 0x60078000800b 0x2e82007c29f0009 0x45463a40138c06) (w 0x3a74002401d801e 0x861ab89f0803f 0x8e32d88051352 0xc004800b0825)))) (q (q (q (w 0x4e27e80128017 0x1c7c388888b1151 0x202c4a587f10c06 0x104c00988030f42) (w 0x1b7c4028837139a 0x2c00f88910dda 0x26a44f885590aae 0x24209865b100a)) (q (w 0x2401184128017 0x12005c0030016 0x84209401395a2 0x196440289a90012) (w 0x104c50a8438803f 0x180c74e80030012 0xc00f80050006 0x3abc00c8d7e8043))) (q (q (w 0x22bc0098825025e 0x20144d48d030166 0xa3420982e30cb2 0x2c0108009002e) (w 0xc00f80050006 0x26344d4801c8017 0x140cd80d08033 0x7e17d8004803b)) (q (w 0xd62011c28f0009 0x3c3904025801e 0x30547578004801f 0x8c32a85ad0002) (w 0x1c12840018016 0x153445684fd182a 0x3400b8413157e 0x2400080210016))))) (q (q (q (w 0x2943b140018c06 0xe3c2d682db0d4e 0x8c00f801d0026 0x21f400d883c800b) (w 0x1b840b587f50972 0x842db8015001e 0x2afc2ac85570e92 0x202c4a589a90826)) (q (w 0x20144e680171006 0x2c00280211c0a 0x2400086030392 0x12e429985d4800b) (w 0x3c0b581690fea 0x15642ab85b7002a 0x200c4e689a90fc6 0x5c7028abf100a))) (q (q (w 0x840058005001a 0x104c00086030392 0x118c00c40018012 0x31643ce8805044e) (w 0x154c00583190cb2 0x26a42a986770966 0x44538659100a 0x92000c0090826)) (q (w 0x2c18c88510e7e 0x2afc33c85570ab2 0x27344d482690c06 0x40108659100a) (w 0x4400180090826 0x0 0x0 0x0)))))))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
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
  have good : Claims4 f s2451806 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1034,(R (R Z1820 u44 44) u52 52),Z2762⟩,⟨⟨(R Z472 u66 66),Z4066,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u57 Z1226 57),(R u7 Z1974 7),(R (R Z3184 u58 58) u64 64)⟩,⟨(R Z630 u69 69),Z1409,Z2252,Z3422⟩,⟨(R u65 Z837 65),Z1552,Z2393,Z3661⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3879,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1073 6),Z1844,(R u56 Z2809 56)⟩,⟨⟨Z507,Z4088,Z507,Z507⟩,Z1271,(R u56 Z2025 56),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨(R u70 Z667 70),Z1440,Z2268,Z3491⟩,⟨(R (R Z894 u66 66) u114 114),(R Z1585 u96 96),Z2478,Z3716⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4024,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1113 7),Z1881,(R u56 Z2862 56)⟩,⟨⟨(R Z553 u44 44),Z4110,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1320 u122 122),(R u57 Z2083 57),Z3319⟩,⟨(R u71 Z717 71),(R Z1477 u125 125),(R (R (R (R Z2325 u105 105) u110 110) u111 111) u125 125),Z3566⟩,⟨(R (R Z947 u67 67) u115 115),(R u50 Z1696 50),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z3758⟩⟩,⟨⟨⟨Z433,Z4047,Z433,Z433⟩,(R u71 Z1153 71),(R u6 Z1923 6),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z596,Z4132,Z596,Z596⟩,(R Z1374 u123 123),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3373⟩,⟨(R (R Z790 u72 72) u96 96),Z1514,Z2343,Z3602⟩,⟨Z987,Z1751,Z2736,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1041,Z1826,(R u56 Z2767 56)⟩,⟨⟨Z480,Z4072,Z480,Z480⟩,(R u57 Z1234 57),(R u71 Z1988 71),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨(R u6 Z635 6),Z1416,Z2256,Z3439⟩,⟨(R u50 Z849 50),(R Z1559 u32 32),Z2398,Z3670⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3883,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1086 70),Z1849,(R u56 Z2814 56)⟩,⟨⟨Z516,(R (R Z4092 u32 32) u96 96),Z516,Z516⟩,(R Z1291 u58 58),Z2048,Z3291⟩,⟨(R Z682 u110 110),(R Z1454 u61 61),Z2274,Z3510⟩,⟨Z898,(R u1 Z1653 1),(R (R Z2484 u110 110) u111 111),Z3722⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4031,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1122 7),Z1889,(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨Z564,Z4114,Z564,Z564⟩,Z1333,Z2124,Z3328⟩,⟨(R u71 Z729 71),Z1481,Z2330,Z3572⟩,⟨Z951,(R u50 Z1705 50),(R (R (R Z2695 u114 114) u115 115) u120 120),Z3763⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4051,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1163,(R u70 Z1938 70),Z3098⟩,⟨⟨(R Z604 u5 5),Z4139,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1379,Z2188,Z3380⟩,⟨(R u1 Z798 1),Z1526,Z2351,Z3620⟩,⟨Z1000,(R u51 Z1763 51),Z2745,Z3823⟩⟩⟩,⟨⟨⟨⟨Z161,Z3866,Z161,Z161⟩,(R Z1051 u69 69),Z1834,Z2788⟩,⟨⟨Z487,(R (R Z4077 u32 32) u96 96),Z487,Z487⟩,(R u121 Z1251 121),(R u71 Z2000 71),Z3211⟩,⟨(R u6 Z647 6),(R Z1423 u96 96),Z2260,Z3446⟩,⟨(R u50 Z858 50),Z1575,Z2435,Z3696⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4016,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1095 70),Z1860,(R u51 Z2823 51)⟩,⟨⟨(R Z524 u67 67),(R (R Z4099 u32 32) u96 96),(R Z524 u67 67),(R Z524 u67 67)⟩,(R Z1295 u58 58),(R u57 Z2067 57),(R Z3311 u120 120)⟩,⟨(R u7 Z694 7),Z1459,Z2278,Z3519⟩,⟨(R u51 Z911 51),(R u65 Z1673 65),(R (R Z2537 u114 114) u115 115),Z3737⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R Z4035 u32 32) u96 96),(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1129 7),(R Z1900 u69 69),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z576,Z4121,Z576,Z576⟩,(R Z1346 u59 59),(R (R Z2140 u44 44) u58 58),Z3337⟩,⟨Z752,Z1490,Z2334,Z3578⟩,⟨Z968,Z1721,(R (R Z2722 u49 49) u61 61),Z3780⟩⟩,⟨⟨⟨Z454,Z4055,Z454,Z454⟩,Z1190,(R u70 Z1950 70),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z613,Z4146,Z613,Z613⟩,Z1389,(R (R Z2195 u44 44) u59 59),Z3386⟩,⟨(R u65 Z821 65),(R Z1531 u96 96),Z2384,Z3644⟩,⟨Z1004,Z1777,(R Z2751 u125 125),Z3829⟩⟩⟩,⟨⟨⟨⟨Z187,Z3875,Z187,Z187⟩,(R u6 Z1063 6),Z1839,(R (R Z2805 u114 114) u120 120)⟩,⟨⟨(R Z496 u3 3),Z4081,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u121 Z1258 121),Z2016,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u6 Z653 6),Z1428,Z2264,Z3470⟩,⟨Z872,(R Z1581 u96 96),(R (R Z2458 u44 44) u64 64),Z3710⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4020,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1102 70),(R Z1875 u5 5),(R (R Z2853 u115 115) u120 120)⟩,⟨⟨Z528,Z4103,Z528,Z528⟩,Z1312,(R u57 Z2076 57),(R (R Z3315 u96 96) u120 120)⟩,⟨(R u7 Z703 7),Z1466,(R Z2299 u61 61),Z3550⟩,⟨Z925,(R u65 Z1685 65),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3749⟩⟩,⟨⟨⟨Z424,Z4039,Z424,Z424⟩,(R u71 Z1144 71),(R u6 Z1909 6),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z580,Z4127,Z580,Z580⟩,(R Z1370 u123 123),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3352⟩,⟨Z772,(R Z1502 u32 32),Z2339,Z3591⟩,⟨Z980,(R (R Z1744 u66 66) u114 114),Z2729,Z3787⟩⟩,⟨⟨⟨Z463,Z4062,Z463,Z463⟩,Z1216,(R u7 Z1965 7),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z622,Z4165,Z622,Z622⟩,(R Z1400 u32 32),(R (R Z2221 u111 111) u123 123),Z3410⟩,⟨(R u65 Z830 65),Z1546,Z2388,Z3653⟩,⟨Z1022,(R (R Z1797 u67 67) u115 115),(R u56 Z2755 56),Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1035,(R (R Z1823 u44 44) u52 52),(R u56 (R u50 Z2764 50) 56)⟩,⟨⟨Z474,Z4067,Z474,Z474⟩,(R u57 Z1229 57),(R u7 Z1976 7),Z3199⟩,⟨(R Z631 u69 69),Z1410,Z2253,Z3425⟩,⟨Z840,Z1553,Z2394,Z3663⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3880,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1074 6),Z1846,(R u56 (R u51 Z2811 51) 56)⟩,⟨⟨Z510,Z4089,Z510,Z510⟩,Z1272,(R u56 Z2028 56),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u70 Z670 70),(R Z1450 u61 61),Z2269,Z3500⟩,⟨(R (R Z895 u66 66) u114 114),Z1640,Z2480,Z3718⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4027,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1116 7),Z1883,(R u56 Z2863 56)⟩,⟨⟨Z556,Z4111,Z556,Z556⟩,(R Z1321 u122 122),Z2086,Z3320⟩,⟨(R u71 Z720 71),(R Z1478 u125 125),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3568⟩,⟨(R (R Z948 u67 67) u115 115),Z1698,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3759⟩⟩,⟨⟨⟨Z434,Z4048,Z434,Z434⟩,(R u71 Z1155 71),(R u6 Z1924 6),Z3095⟩,⟨⟨Z599,Z4135,Z599,Z599⟩,Z1375,(R (R Z2169 u110 110) u122 122),Z3375⟩,⟨(R (R Z791 u72 72) u96 96),Z1516,Z2345,Z3610⟩,⟨Z993,(R u51 Z1752 51),Z2738,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3862,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1043,Z1828,(R u50 Z2770 50)⟩,⟨⟨Z481,Z4074,Z481,Z481⟩,(R u57 Z1235 57),(R u71 Z1991 71),(R (R Z3208 u110 110) u125 125)⟩,⟨(R u6 Z638 6),Z1417,Z2257,Z3441⟩,⟨(R u50 Z852 50),Z1571,Z2399,Z3689⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3884,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1089 70),Z1850,(R u56 Z2815 56)⟩,⟨⟨Z519,(R (R Z4093 u32 32) u96 96),Z519,Z519⟩,(R Z1292 u58 58),(R (R Z2060 u72 72) u120 120),Z3293⟩,⟨Z686,Z1455,Z2275,Z3512⟩,⟨(R u51 Z902 51),(R u1 Z1655 1),(R (R Z2485 u110 110) u111 111),Z3724⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4032,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1124 7),Z1890,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z565,Z4115,Z565,Z565⟩,Z1336,Z2126,Z3331⟩,⟨(R Z735 u111 111),Z1486,Z2331,Z3574⟩,⟨Z952,(R u50 Z1707 50),(R (R (R Z2696 u114 114) u115 115) u120 120),Z3775⟩⟩,⟨⟨⟨Z450,Z4052,Z450,Z450⟩,(R u56 Z1170 56),(R u70 Z1941 70),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z609,Z4142,Z609,Z609⟩,Z1383,(R (R Z2191 u44 44) u59 59),Z3382⟩,⟨(R u1 Z800 1),(R Z1528 u96 96),Z2353,Z3629⟩,⟨Z1001,(R Z1768 u3 3),(R Z2747 u125 125),Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3868,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R Z1053 u69 69),Z1835,(R (R Z2800 u114 114) u120 120)⟩,⟨⟨Z490,Z4078,Z490,Z490⟩,(R u121 Z1252 121),(R u71 Z2003 71),Z3231⟩,⟨(R u6 Z648 6),(R Z1424 u96 96),Z2261,Z3454⟩,⟨(R u50 Z860 50),Z1576,Z2437,Z3699⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4017,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1097 70),Z1866,(R u51 Z2824 51)⟩,⟨⟨(R Z525 u67 67),(R (R Z4100 u32 32) u96 96),(R Z525 u67 67),(R Z525 u67 67)⟩,Z1298,(R u57 Z2070 57),(R (R Z3312 u96 96) u120 120)⟩,⟨(R u7 Z695 7),Z1460,Z2281,Z3521⟩,⟨(R u51 Z913 51),(R u65 Z1676 65),(R u50 Z2560 50),Z3739⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4036,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1130 7),(R Z1901 u69 69),(R u121 Z2943 121)⟩,⟨⟨Z577,Z4122,Z577,Z577⟩,(R Z1348 u59 59),(R (R Z2141 u44 44) u58 58),Z3339⟩,⟨(R (R Z760 u8 8) u32 32),Z1491,Z2335,Z3579⟩,⟨(R Z973 u52 52),Z1724,(R Z2724 u61 61),Z3783⟩⟩,⟨⟨⟨Z457,Z4058,Z457,Z457⟩,(R (R (R Z1213 u72 72) u96 96) u120 120),(R Z1952 u110 110),(R Z3103 u123 123)⟩,⟨⟨Z616,Z4159,Z616,Z616⟩,Z1390,(R (R (R Z2217 u105 105) u111 111) u123 123),Z3388⟩,⟨(R u65 Z824 65),(R Z1533 u96 96),Z2385,Z3645⟩,⟨Z1006,Z1783,(R Z2752 u125 125),Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3876,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1067 6),Z1840,Z2806⟩,⟨⟨Z503,Z4082,Z503,Z503⟩,(R u121 Z1260 121),(R u56 Z2019 56),(R (R Z3236 u59 59) u64 64)⟩,⟨Z656,Z1430,Z2265,Z3472⟩,⟨Z873,(R Z1582 u96 96),(R Z2459 u64 64),Z3712⟩⟩,⟨⟨⟨Z368,Z4021,Z368,Z368⟩,(R u70 Z1103 70),(R Z1876 u5 5),(R (R Z2854 u115 115) u120 120)⟩,⟨⟨Z529,Z4104,Z529,Z529⟩,(R Z1317 u122 122),(R u57 Z2078 57),(R (R Z3316 u96 96) u120 120)⟩,⟨(R u7 Z704 7),Z1468,(R Z2300 u61 61),Z3551⟩,⟨Z926,(R Z1687 u105 105),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3754⟩⟩,⟨⟨⟨Z425,Z4040,Z425,Z425⟩,(R u71 Z1148 71),(R u6 Z1912 6),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z584,Z4129,Z584,Z584⟩,(R Z1371 u123 123),(R (R Z2165 u105 105) u110 110),Z3353⟩,⟨Z778,(R Z1505 u32 32),Z2340,Z3593⟩,⟨Z981,Z1746,Z2730,Z3789⟩⟩,⟨⟨⟨Z466,Z4063,Z466,Z466⟩,(R u57 Z1220 57),(R u7 Z1967 7),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z625,Z4166,Z625,Z625⟩,Z1403,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3413⟩,⟨(R u65 Z832 65),Z1547,Z2389,Z3654⟩,⟨(R Z1025 u5 5),(R (R Z1798 u67 67) u115 115),(R u50 Z2758 50),Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3859,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1037,(R (R Z1824 u44 44) u52 52),(R u56 (R u50 Z2765 50) 56)⟩,⟨⟨Z477,Z4068,Z477,Z477⟩,(R u57 Z1231 57),(R u7 Z1977 7),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨(R Z632 u69 69),Z1411,Z2254,Z3427⟩,⟨Z845,(R Z1555 u32 32),Z2395,Z3665⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3881,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1076 6),Z1847,(R u56 (R u51 Z2812 51) 56)⟩,⟨⟨Z512,(R (R Z4090 u32 32) u96 96),Z512,Z512⟩,Z1274,(R Z2033 u8 8),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨(R u70 Z673 70),(R Z1451 u61 61),Z2271,Z3505⟩,⟨(R (R Z896 u66 66) u114 114),(R u1 Z1644 1),(R (R Z2482 u110 110) u111 111),Z3719⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4029,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1118 7),Z1884,(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z557,Z4112,Z557,Z557⟩,Z1322,Z2117,Z3321⟩,⟨(R u71 Z723 71),(R Z1479 u125 125),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3569⟩,⟨(R (R Z949 u67 67) u115 115),(R u50 Z1701 50),Z2693,Z3760⟩⟩,⟨⟨⟨Z437,Z4049,Z437,Z437⟩,(R u71 Z1156 71),(R u6 Z1925 6),Z3096⟩,⟨⟨(R Z601 u5 5),Z4137,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1377,Z2170,Z3376⟩,⟨Z792,Z1517,Z2346,Z3611⟩,⟨Z998,(R u51 Z1754 51),Z2739,Z3805⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3863,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1045,Z1829,(R u50 Z2771 50)⟩,⟨⟨Z484,Z4075,Z484,Z484⟩,(R u121 Z1246 121),(R u71 Z1994 71),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R u6 Z642 6),Z1421,Z2258,Z3443⟩,⟨(R u50 Z854 50),Z1572,Z2401,Z3690⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3885,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1091 70),Z1851,(R u51 Z2817 51)⟩,⟨⟨(R Z521 u67 67),(R (R Z4094 u32 32) u96 96),(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1293 u58 58),(R (R Z2061 u72 72) u120 120),Z3296⟩,⟨(R u7 Z688 7),Z1456,Z2276,Z3515⟩,⟨(R u51 Z905 51),(R Z1661 u49 49),(R u121 Z2531 121),Z3733⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4033,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1126 7),Z1892,(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z567,Z4118,Z567,Z567⟩,(R Z1344 u59 59),Z2135,Z3333⟩,⟨Z739,Z1487,Z2332,Z3575⟩,⟨Z956,(R u50 Z1710 50),Z2700,Z3776⟩⟩,⟨⟨⟨Z451,Z4053,Z451,Z451⟩,(R u56 Z1176 56),(R u70 Z1944 70),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z610,Z4144,Z610,Z610⟩,Z1384,(R (R Z2193 u44 44) u59 59),Z3384⟩,⟨(R u1 Z804 1),(R Z1529 u96 96),Z2354,Z3632⟩,⟨Z1002,Z1773,(R Z2748 u125 125),Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3873,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1057,Z1837,(R (R Z2801 u114 114) u120 120)⟩,⟨⟨Z493,Z4079,Z493,Z493⟩,(R u121 Z1255 121),(R Z2005 u111 111),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u6 Z650 6),(R Z1426 u96 96),Z2262,Z3456⟩,⟨(R u50 Z863 50),Z1578,Z2444,Z3707⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4018,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1099 70),Z1869,Z2846⟩,⟨⟨(R Z526 u67 67),(R (R Z4101 u32 32) u96 96),(R Z526 u67 67),(R Z526 u67 67)⟩,Z1301,(R u57 Z2072 57),(R Z3313 u96 96)⟩,⟨(R u7 Z697 7),Z1462,Z2294,Z3545⟩,⟨(R u51 Z916 51),(R u65 Z1679 65),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3743⟩⟩,⟨⟨⟨(R Z417 u105 105),Z4037,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1139 71),(R Z1902 u69 69),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z578,Z4123,Z578,Z578⟩,Z1360,(R (R Z2143 u44 44) u58 58),Z3341⟩,⟨(R (R Z763 u8 8) u32 32),Z1499,Z2336,Z3581⟩,⟨(R Z975 u52 52),Z1730,(R (R Z2725 u49 49) u61 61),Z3784⟩⟩,⟨⟨⟨Z459,Z4060,Z459,Z459⟩,(R (R (R Z1214 u72 72) u96 96) u120 120),Z1958,Z3158⟩,⟨⟨Z618,Z4160,Z618,Z618⟩,Z1391,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3390⟩,⟨(R u65 Z826 65),Z1534,Z2386,Z3651⟩,⟨Z1013,(R (R Z1795 u67 67) u115 115),Z2753,Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3877,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1069 6),Z1841,(R u56 (R u51 Z2807 51) 56)⟩,⟨⟨Z504,Z4085,Z504,Z504⟩,(R u121 Z1261 121),Z2022,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u70 Z661 70),Z1431,Z2266,Z3488⟩,⟨Z876,(R Z1583 u96 96),(R (R Z2460 u44 44) u64 64),Z3713⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4022,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1105,Z1879,(R (R Z2855 u115 115) u120 120)⟩,⟨⟨(R Z551 u44 44),Z4105,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1318 u122 122),(R u57 Z2080 57),Z3317⟩,⟨(R u7 Z706 7),Z1471,(R Z2302 u61 61),Z3563⟩,⟨Z929,Z1693,(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z3756⟩⟩,⟨⟨⟨Z428,Z4045,Z428,Z428⟩,(R u71 Z1150 71),(R u6 Z1918 6),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z586,Z4130,Z586,Z586⟩,(R Z1372 u123 123),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3359⟩,⟨(R (R Z786 u72 72) u96 96),Z1512,Z2341,Z3596⟩,⟨Z982,Z1748,Z2732,Z3791⟩⟩,⟨⟨⟨(R Z468 u66 66),(R (R Z4064 u32 32) u96 96),(R Z468 u66 66),(R Z468 u66 66)⟩,(R u57 Z1223 57),(R u7 Z1968 7),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z627 u69 69),Z4167,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1404,Z2250,Z3415⟩,⟨(R u65 Z834 65),Z1549,Z2390,Z3656⟩,⟨(R Z1027 u5 5),Z1799,(R u50 Z2759 50),Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1039,(R (R Z1825 u44 44) u52 52),(R u56 (R u50 Z2766 50) 56)⟩,⟨⟨Z478,Z4069,Z478,Z478⟩,(R u57 Z1232 57),(R u7 Z1978 7),(R (R Z3206 u122 122) u125 125)⟩,⟨Z633,Z1415,Z2255,Z3437⟩,⟨Z847,(R Z1558 u32 32),Z2396,Z3668⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3882,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1077 6),Z1848,(R u56 (R u51 Z2813 51) 56)⟩,⟨⟨Z513,(R (R Z4091 u32 32) u96 96),Z513,Z513⟩,Z1277,Z2042,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨(R u70 Z676 70),(R Z1453 u61 61),Z2272,Z3509⟩,⟨(R (R Z897 u66 66) u114 114),(R u1 Z1647 1),(R (R Z2483 u110 110) u111 111),Z3721⟩⟩,⟨⟨⟨Z391,Z4030,Z391,Z391⟩,(R u7 Z1120 7),Z1886,(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z561,Z4113,Z561,Z561⟩,Z1325,Z2122,Z3327⟩,⟨(R u71 Z726 71),(R Z1480 u125 125),(R (R (R Z2328 u105 105) u111 111) u125 125),Z3570⟩,⟨(R (R Z950 u67 67) u115 115),Z1704,(R (R (R Z2694 u114 114) u115 115) u120 120),Z3762⟩⟩,⟨⟨⟨Z440,(R (R Z4050 u32 32) u96 96),Z440,Z440⟩,Z1158,(R u70 Z1935 70),Z3097⟩,⟨⟨(R Z602 u5 5),Z4138,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1378,Z2181,Z3378⟩,⟨(R u1 Z795 1),Z1525,Z2348,Z3613⟩,⟨Z999,(R u51 Z1760 51),Z2742,Z3806⟩⟩⟩,⟨⟨⟨⟨Z141,Z3864,Z141,Z141⟩,Z1048,Z1833,Z2787⟩,⟨⟨Z486,Z4076,Z486,Z486⟩,(R u121 Z1249 121),(R u71 Z1997 71),(R (R Z3210 u110 110) u122 122)⟩,⟨(R u6 Z644 6),(R Z1422 u96 96),Z2259,Z3445⟩,⟨Z856,Z1573,Z2404,Z3691⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4015,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1093 70),Z1852,(R u51 Z2818 51)⟩,⟨⟨(R Z522 u67 67),(R (R Z4097 u32 32) u96 96),(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1294 u58 58),(R (R Z2063 u72 72) u120 120),Z3302⟩,⟨(R u7 Z691 7),Z1457,Z2277,Z3517⟩,⟨(R u51 Z907 51),(R u65 Z1670 65),(R u121 Z2532 121),Z3735⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4034,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1127 7),Z1895,(R u57 Z2928 57)⟩,⟨⟨Z574,Z4120,Z574,Z574⟩,(R Z1345 u59 59),(R (R Z2138 u44 44) u58 58),Z3335⟩,⟨Z746,Z1488,Z2333,Z3577⟩,⟨Z962,(R Z1715 u2 2),(R (R Z2721 u49 49) u61 61),Z3778⟩⟩,⟨⟨⟨Z453,Z4054,Z453,Z453⟩,(R (R Z1184 u8 8) u32 32),(R u70 Z1947 70),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z612,Z4145,Z612,Z612⟩,Z1385,(R (R Z2194 u44 44) u59 59),Z3385⟩,⟨(R u1 Z806 1),(R Z1530 u96 96),Z2383,Z3641⟩,⟨Z1003,Z1774,(R Z2750 u125 125),Z3828⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3874,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u6 Z1060 6),Z1838,(R (R Z2802 u114 114) u120 120)⟩,⟨⟨(R Z495 u3 3),Z4080,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u121 Z1257 121),Z2011,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u6 Z651 6),(R Z1427 u96 96),Z2263,Z3469⟩,⟨(R Z866 u2 2),Z1579,(R (R Z2456 u44 44) u64 64),Z3708⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4019 u32 32) u96 96),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1100 70),(R Z1874 u5 5),Z2847⟩,⟨⟨Z527,Z4102,Z527,Z527⟩,Z1307,(R u57 Z2074 57),(R (R Z3314 u96 96) u120 120)⟩,⟨(R u7 Z700 7),Z1465,(R Z2297 u61 61),Z3546⟩,⟨(R Z919 u3 3),(R u65 Z1682 65),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3746⟩⟩,⟨⟨⟨Z421,Z4038,Z421,Z421⟩,(R u71 Z1142 71),Z1905,Z3052⟩,⟨⟨Z579,Z4124,Z579,Z579⟩,Z1365,Z2158,Z3351⟩,⟨Z766,Z1500,Z2337,Z3589⟩,⟨(R Z977 u52 52),(R (R Z1742 u66 66) u114 114),Z2727,Z3786⟩⟩,⟨⟨⟨Z460,Z4061,Z460,Z460⟩,(R (R (R Z1215 u72 72) u96 96) u120 120),(R u7 Z1962 7),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z619,Z4161,Z619,Z619⟩,Z1395,(R (R Z2220 u105 105) u123 123),Z3403⟩,⟨(R u65 Z828 65),Z1545,Z2387,Z3652⟩,⟨Z1019,(R (R Z1796 u67 67) u115 115),(R u56 (R u50 Z2754 50) 56),Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3878,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1071 6),Z1842,(R u56 Z2808 56)⟩,⟨⟨Z506,Z4087,Z506,Z506⟩,Z1269,(R u56 Z2023 56),Z3246⟩,⟨(R u70 Z664 70),Z1439,Z2267,Z3489⟩,⟨Z882,(R Z1584 u96 96),(R (R Z2461 u44 44) u64 64),Z3715⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4023,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1110,Z1880,(R (R Z2857 u115 115) u120 120)⟩,⟨⟨(R Z552 u44 44),Z4108,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1319 u122 122),(R u57 Z2081 57),Z3318⟩,⟨(R u71 Z714 71),(R Z1476 u125 125),(R (R (R (R Z2323 u105 105) u110 110) u111 111) u125 125),Z3564⟩,⟨Z935,Z1695,(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z3757⟩⟩,⟨⟨⟨Z431,Z4046,Z431,Z431⟩,(R u71 Z1152 71),(R u6 Z1920 6),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z590,Z4131,Z590,Z590⟩,(R Z1373 u123 123),(R (R Z2167 u105 105) u122 122),Z3372⟩,⟨(R (R Z789 u72 72) u96 96),Z1513,Z2342,Z3598⟩,⟨Z986,(R u51 Z1749 51),Z2733,Z3792⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4065,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u57 Z1225 57),(R u7 Z1971 7),(R (R Z3183 u58 58) u61 61)⟩,⟨(R Z628 u69 69),Z1405,Z2251,Z3417⟩,⟨(R u65 Z835 65),Z1550,Z2392,Z3658⟩,⟨Z1032,Z1800,(R u50 Z2760 50),Z3841⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
