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
private def s2451806 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 98966247473176) (lf 286739) (lf 286739)) (lf 4094042157) (lf 120410416455883) (lf 130307833036972)) (node (node (lf 30238247673875) (lf 1917034) (lf 30238247673875) (lf 30238247673875)) (lf 11363464596172608782372) (lf 6107586627) (lf 17114710206)) (node (lf 2214830101) (lf 11584834534455804051498) (lf 12765561280206010400794) (lf 3424553)) (node (lf 3557138469) (lf 13624713411) (lf 1859779) (lf 3539291))) (node (node (node (lf 147339658756124) (lf 1376296) (lf 147339658756124) (lf 147339658756124)) (lf 3288719399) (lf 5436448837) (lf 17114718415)) (node (node (lf 118209782210711) (lf 136353669906516) (lf 118209782210711) (lf 118209782210711)) (lf 11437260579666835947558) (lf 14497259668) (lf 3260675)) (node (lf 2214846487) (lf 846779546229620890) (lf 53332555767885) (lf 3359031)) (node (lf 100617059377319) (lf 117111747289283) (lf 130857454813382) (lf 3457381))) (node (node (node (lf 5570224147) (lf 119858847760436) (lf 5570224147) (lf 5570224147)) (lf 16040583343) (lf 6375989323) (lf 25233924152)) (node (node (lf 119307280507017) (lf 138553498501216) (lf 119307280507017) (lf 119307280507017)) (lf 31339772813353) (lf 118761685827734) (lf 3326221)) (node (lf 1318945) (lf 139100905971885) (lf 53332690001951) (lf 3227973)) (node (lf 10920724719606218129416) (lf 118211393151171) (lf 13355929156955920744490) (lf 3506545))) (node (node (node (lf 46732801187861) (lf 139650191573046) (lf 46732801187861) (lf 46732801187861)) (lf 12282405043) (lf 53331750395977) (lf 208915598639164)) (node (lf 102815008792731) (lf 136901614297241) (lf 119311307448473) (lf 3490073)) (node (lf 6644129827) (lf 140200551866551) (lf 12986944728738600452128) (lf 3375445)) (node (lf 10994520702001000833058) (lf 128106595147913) (lf 8389501035) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 109961363914776) (lf 1335443) (lf 1335443)) (lf 11611234469) (lf 120410416439491) (lf 7449960527)) (node (node (lf 47832447000599) (lf 116561655005256) (lf 47832447000599) (lf 47832447000599)) (lf 11363464596172608667668) (lf 51132995625029) (lf 141304224751841)) (node (lf 6241361941) (lf 105016045559987) (lf 14698496154) (lf 3309867)) (node (lf 99517413531813) (lf 1017924579749298371) (lf 7315677253) (lf 3277151))) (node (node (node (lf 13691617436) (lf 119858042454056) (lf 13691617436) (lf 13691617436)) (lf 7449468971) (lf 7315628109) (lf 202317522370640)) (node (node (lf 963870386419859607) (lf 123159664394326) (lf 963870386419859607) (lf 963870386419859607)) (lf 11437260579116744491030) (lf 1761367) (lf 3449251)) (node (lf 4228112411) (lf 33539064504349) (lf 68725987057693) (lf 3178809)) (node (lf 11745419427) (lf 116561924366530) (lf 130857051930790) (lf 3391851))) (node (node (node (lf 10403111059) (lf 138550545711156) (lf 10403111059) (lf 10403111059)) (lf 11879694508) (lf 7449862223) (lf 141303956185305)) (node (node (lf 119309428072601) (lf 139653681234026) (lf 119309428072601) (lf 119309428072601)) (lf 66524279136297) (lf 136903762043093) (lf 3260687)) (node (lf 1297089471455674396) (lf 1135011022429913244) (lf 69825364451415) (lf 3408201)) (node (lf 128104447402121) (lf 963883583378350274) (lf 130307900334251) (lf 3473779))) (node (node (node (lf 117108257235091) (lf 117660227125306) (lf 117108257235091) (lf 117108257235091)) (lf 12550856883) (lf 12396644407632502292552) (lf 17181941948)) (node (lf 102815008776339) (lf 136901614182553) (lf 136904298930329) (lf 3244315)) (node (lf 11476983971) (lf 140200551833759) (lf 140752589619408) (lf 3490133)) (node (lf 129205167038635) (lf 128107668971721) (lf 7315742765) (lf 3441021)))) (node (node (node (node (lf 40134926082057) (lf 123155503644696) (lf 40134926082057) (lf 40134926082057)) (lf 12685025453) (lf 981897982156300482) (lf 69826438324303)) (node (node (lf 10256777031044749778962) (lf 128656283091016) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 846777897163571364) (lf 1531274456545771588) (lf 141304291885280)) (node (lf 10537361557) (lf 103916399648923) (lf 53332555817037) (lf 3309873)) (node (lf 1368103) (lf 46734412128323) (lf 195719646969892) (lf 3408225))) (node (node (node (lf 1695919) (lf 138549740404776) (lf 1695919) (lf 1695919)) (lf 11879702695) (lf 14027432133) (lf 811091)) (node (node (lf 10330428896601853558792) (lf 139652339056726) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 105015642841239) (lf 1540282755446358086) (lf 3383707)) (node (lf 6375858207) (lf 68723570810925) (lf 105181121517887267174711324) (lf 3522875)) (node (lf 1384489) (lf 47834058006599) (lf 136904835670185) (lf 3211631))) (node (node (node (lf 1220629) (lf 109963377180726) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 13893198023) (lf 140754200363224)) (node (lf 7969822190145161576584) (lf 66524279119897) (lf 123709622509721) (lf 3227925)) (node (lf 123156108132508) (lf 69823216705591) (lf 69825364418639) (lf 3195211)) (node (lf 8560118005452542083208) (lf 1477224663142154308) (lf 129207851638955) (lf 3375481))) (node (node (node (lf 117108525703317) (lf 136351925076026) (lf 117108525703317) (lf 117108525703317)) (lf 12550824083) (lf 123159329734856) (lf 210015244632158)) (node (lf 837756402579759250) (lf 1116994424494424216) (lf 9150593986187843141784) (lf 3211553)) (node (lf 8338730055520019054755) (lf 1597507) (lf 1153045214162190496) (lf 3424599)) (node (lf 837765199746654370) (lf 8560262142083443769480) (lf 8389501005) (lf 3359103)))) (node (node (node (node (lf 11275534473) (lf 139648178307096) (lf 11275534473) (lf 11275534473)) (lf 15906349229) (lf 5436448843) (lf 16040943823)) (node (node (lf 100615985504407) (lf 117661971955796) (lf 100615985504407) (lf 100615985504407)) (lf 846777897163456660) (lf 1531274456545656852) (lf 3187075)) (node (lf 12684861589) (lf 102816351084699) (lf 68725718605909) (lf 3424565)) (node (lf 1324087980348203042) (lf 5704851525) (lf 16040927431) (lf 3514795))) (node (node (node (lf 1812111379) (lf 1474612) (lf 1812111379) (lf 1812111379)) (lf 12819226795) (lf 5436465223) (lf 1859763)) (node (node (lf 101715094462613) (lf 138553095848026) (lf 101715094462613) (lf 101715094462613)) (lf 828762948696850582) (lf 12617996332616565440534) (lf 3195149)) (node (lf 10671579287) (lf 103916399665309) (lf 69825498701915) (lf 3350935)) (node (lf 31339370061833) (lf 13490512067) (lf 61030076801067) (lf 3408241))) (node (node (node (lf 46732801122323) (lf 123157516910646) (lf 46732801122323) (lf 46732801122323)) (lf 3691405347) (lf 1712209) (lf 1153058409375531192)) (node (lf 50031738740763) (lf 101717107974297) (lf 123709622493385) (lf 3227927)) (node (lf 2617548835) (lf 69823216672799) (lf 53332690051153) (lf 3211601)) (node (lf 32438747504683) (lf 119310502125765) (lf 1062978719843958954) (lf 3473785))) (node (node (node (lf 954848893111279762) (lf 1736788) (lf 954848893111279762) (lf 954848893111279762)) (lf 33538661834789) (lf 5704933395) (lf 141304358887615)) (node (lf 2214830107) (lf 34638576115755) (lf 52233044189211) (lf 3211559)) (node (lf 3557072931) (lf 5033746499) (lf 811043) (lf 3359067)) (node (lf 3020251173) (lf 58829979639883) (lf 139104127639757) (lf 3473791))))) (node (node (node (node (node (lf 548883) (lf 100065759117336) (lf 548883) (lf 548883)) (lf 7315267629) (lf 120410282221763) (lf 138554371571884)) (node (node (lf 47830433718291) (lf 2031736) (lf 47830433718291) (lf 47830433718291)) (lf 11363464596172608782356) (lf 6107586579) (lf 141304359002361)) (node (lf 4093911069) (lf 11584834534455804051482) (lf 12765570287405265141786) (lf 3457321)) (node (lf 10773132750418941878306) (lf 15235326147) (lf 1859747) (lf 3195229))) (node (node (node (lf 1417373) (lf 109962437656616) (lf 1417373) (lf 1417373)) (lf 4228259887) (lf 6241787981) (lf 17114718383)) (node (node (lf 819742003801809042) (lf 138552693194836) (lf 819742003801809042) (lf 819742003801809042)) (lf 11437260579666835947542) (lf 118761551593620) (lf 3326211)) (node (lf 4228128799) (lf 855786745484361882) (lf 68725987057749) (lf 3408183)) (node (lf 11745435815) (lf 117111747322053) (lf 130857454813350) (lf 3506533))) (node (node (node (lf 10134659219) (lf 123157382692916) (lf 10134659219) (lf 10134659219)) (lf 3288719401) (lf 7449731147) (lf 25233924152)) (node (node (lf 88520954912905) (lf 139653010145376) (lf 88520954912905) (lf 88520954912905)) (lf 31339772813337) (lf 14430027926) (lf 3162383)) (node (lf 53328528793625) (lf 139100905971869) (lf 69825498701903) (lf 3211591)) (node (lf 92919941079177) (lf 13893165251) (lf 131407546245347) (lf 3359091))) (node (node (node (lf 10182836931263069331474) (lf 1523770) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12550840499) (lf 5436448841) (lf 141304224653501)) (node (lf 102814874558611) (lf 101716973658265) (lf 136903762026649) (lf 3522841)) (node (lf 11208532131) (lf 140200551866543) (lf 1585320401457250336) (lf 3391829)) (node (lf 10994736874783114616866) (lf 128107132035269) (lf 7315742797) (lf 3375485)))) (node (node (node (node (lf 1597587) (lf 116558433779736) (lf 1597587) (lf 1597587)) (lf 12684992683) (lf 129206509461699) (lf 7449960495)) (node (node (lf 47832446984211) (lf 117661166649416) (lf 47832446984211) (lf 47832446984211)) (lf 101716973740181) (lf 51132995624981) (lf 1157564759124410592)) (node (lf 6241624093) (lf 105016045559979) (lf 14698496154) (lf 3178801)) (node (lf 94569275629730) (lf 1613893) (lf 6644342821) (lf 3318163))) (node (node (node (lf 148439304618014) (lf 123156577386536) (lf 148439304618014) (lf 148439304618014)) (lf 4228243495) (lf 14027432139) (lf 202317522370608)) (node (node (lf 963870386419851410) (lf 128657222615126) (lf 963870386419851410) (lf 963870386419851410)) (lf 101717107957927) (lf 52232641470487) (lf 3482023)) (node (lf 6375596059) (lf 68723570860085) (lf 68725718556749) (lf 3359035)) (node (lf 12282290339) (lf 116561924391109) (lf 16712016073) (lf 3441003))) (node (node (node (lf 12013723795) (lf 139650057355316) (lf 12013723795) (lf 12013723795)) (lf 11879694504) (lf 14027448523) (lf 141303956185273)) (node (node (lf 6789122479188201341064) (lf 138555109113976) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136281) (lf 119311441764505) (lf 3293455)) (node (lf 88521357631641) (lf 1135011022429847708) (lf 52232909938719) (lf 3424585)) (node (lf 6789194545579406164104) (lf 1646665) (lf 130307900137643) (lf 3506547))) (node (node (node (lf 117108525670547) (lf 119859250413626) (lf 117108525670547) (lf 117108525670547)) (lf 12282388643) (lf 123709085573321) (lf 16980476092)) (node (lf 120407194820755) (lf 833265998702641304) (lf 136903761928345) (lf 3277083)) (node (lf 12013854883) (lf 860289795624386718) (lf 123709555343520) (lf 3539285)) (node (lf 102816082649251) (lf 8560262142083443769540) (lf 1024109) (lf 3473789)))) (node (node (node (node (lf 145140366901257) (lf 128653061865496) (lf 145140366901257) (lf 145140366901257)) (lf 15906250925) (lf 1053955576194228418) (lf 69826438324271)) (node (node (lf 10256777044239291965458) (lf 136352864600136) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 846777897163571348) (lf 1531274456545771540) (lf 141304291852512)) (node (lf 12684861595) (lf 105015911276715) (lf 68725987057755) (lf 3326257)) (node (lf 30239321546787) (lf 5704818755) (lf 195720318058532) (lf 3440993))) (node (node (node (lf 13825851550) (lf 139649252048936) (lf 13825851550) (lf 13825851550)) (lf 12819243183) (lf 15906513101) (lf 811059)) (node (node (lf 10330428900450345598984) (lf 123159932829786) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 105015642742935) (lf 1540282755446358038) (lf 3178761)) (node (lf 10805829787) (lf 68723570810909) (lf 105181121531399715324264476) (lf 3195197)) (node (lf 26940786663461) (lf 1468216364308684866) (lf 136355079848104) (lf 3285391))) (node (node (node (lf 29138736029715) (lf 116560447045686) (lf 29138736029715) (lf 29138736029715)) (lf 3557187619) (lf 16040714443) (lf 140754200363192)) (node (lf 7969822190145161560200) (lf 66524279021593) (lf 136903762043081) (lf 3277077)) (node (lf 123156108132504) (lf 69823216705583) (lf 69825364418591) (lf 3260747)) (node (lf 8560118009301034123400) (lf 1477224663142154248) (lf 1071986469458690250) (lf 3408249))) (node (node (node (lf 117110136316053) (lf 138550948364346) (lf 117110136316053) (lf 117110136316053)) (lf 6863008549520194945170) (lf 5839167571) (lf 210015244632126)) (node (lf 981871590655615122) (lf 1531963) (lf 9150593986187708924056) (lf 3244321)) (node (lf 1351717) (lf 4765294659) (lf 1859683) (lf 3473751)) (node (lf 1053937981860438178) (lf 8560262142083443753096) (lf 8389500973) (lf 3383707)))) (node (node (node (node (lf 13423018121) (lf 98967321215016) (lf 13423018121) (lf 13423018121)) (lf 8707709976289488486564) (lf 5167996997) (lf 16040943791)) (node (node (lf 118208171548823) (lf 119860995244116) (lf 118208171548823) (lf 118208171548823)) (lf 1499191) (lf 119311307415701) (lf 3195139)) (node (lf 846764701413228692) (lf 855787295844221098) (lf 51133398294557) (lf 3473717)) (node (lf 96218610196643) (lf 5704884293) (lf 16040927399) (lf 3375461))) (node (node (node (lf 3422724115) (lf 109963242962996) (lf 3422724115) (lf 3422724115)) (lf 16040452267) (lf 6376005711) (lf 1851570)) (node (node (lf 119307280507029) (lf 139652607492186) (lf 119307280507029) (lf 119307280507029)) (lf 855785096552431766) (lf 14497276102) (lf 3244301)) (node (lf 12819095707) (lf 139100906021045) (lf 53332690034719) (lf 3547567)) (node (lf 10920724719606218145828) (lf 118211393167559) (lf 13355938164705535475786) (lf 3441009))) (node (node (node (lf 29139004497941) (lf 128655075131446) (lf 29139004497941) (lf 29139004497941)) (lf 3691405331) (lf 53331750412365) (lf 2072701)) (node (lf 50031738707987) (lf 136901614297269) (lf 136904298930389) (lf 3277079)) (node (lf 2885984291) (lf 11732412989545260630046) (lf 53332555735073) (lf 3244369)) (node (lf 58827831877675) (lf 128106595147973) (lf 1071985919098699946) (lf 3506553))) (node (node (node (lf 954862087250813074) (lf 1753174) (lf 954862087250813074) (lf 954862087250813074)) (lf 33538661834773) (lf 6107619411) (lf 17181958382)) (node (lf 1946378261) (lf 34638576115739) (lf 51133398278219) (lf 3227943)) (node (lf 29140078370853) (lf 6644359235) (lf 7181459523) (lf 3391835)) (node (lf 4094009387) (lf 58829979607107) (lf 139104127639725) (lf 3506559))))) (node (node (node (node (node (lf 548899) (lf 102264782405656) (lf 548899) (lf 548899)) (lf 4094009381) (lf 129206375243971) (lf 1957999)) (node (node (lf 30238650343447) (lf 2064508) (lf 30238650343447) (lf 30238650343447)) (lf 11363446580124630417428) (lf 102157552558725185994768402) (lf 141304359002337)) (node (lf 6241394717) (lf 11584825526706189451290) (lf 1794250) (lf 3162411)) (node (lf 99517145063587) (lf 13624729795) (lf 15772442819) (lf 3277149))) (node (node (node (lf 1679517) (lf 116559507521576) (lf 1679517) (lf 1679517)) (lf 7449485359) (lf 6241755205) (lf 1144045712696787118)) (node (node (lf 963857191877664914) (lf 139652204838996) (lf 963857191877664914) (lf 963857191877664914)) (lf 11437233557518980268054) (lf 14295793812) (lf 3350935)) (node (lf 6375612447) (lf 1548349) (lf 53332555767837) (lf 3424567)) (node (lf 12282306727) (lf 112163609419970) (lf 127558517047462) (lf 3539301))) (node (node (node (lf 10403094675) (lf 128654940913716) (lf 10403094675) (lf 10403094675)) (lf 3288703017) (lf 6375989319) (lf 25233924152)) (node (node (lf 101715631349909) (lf 136355146301546) (lf 101715631349909) (lf 101715631349909)) (lf 66524279136309) (lf 123709622509781) (lf 3211535)) (node (lf 53328528777241) (lf 851282596235411612) (lf 69825498701855) (lf 3227975)) (node (lf 101716168335497) (lf 14430036163) (lf 131407546245323) (lf 3391859))) (node (node (node (lf 10182981046451145187346) (lf 109963645616186) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12148170915) (lf 6510223437) (lf 17181941996)) (node (lf 120407060603027) (lf 136901614280873) (lf 136904298930377) (lf 3162395)) (node (lf 11476967587) (lf 140200551866527) (lf 1585320401323032608) (lf 3424597)) (node (lf 102815948431523) (lf 128107668906181) (lf 8389501035) (lf 3391869)))) (node (node (node (node (lf 1597603) (lf 117657945423896) (lf 1597603) (lf 1597603)) (lf 15906218155) (lf 129207314800843) (lf 8523735119)) (node (node (lf 47832447049751) (lf 119860189937736) (lf 47832447049751) (lf 47832447049751)) (lf 103915996995733) (lf 46734814781461) (lf 141304291885304)) (node (lf 85837127663781805736280084) (lf 105016045559963) (lf 14698496154) (lf 3211569)) (node (lf 98967322140834) (lf 46734143692867) (lf 195720318304324) (lf 3342687))) (node (node (node (lf 1433759) (lf 128654135607336) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 13758980293) (lf 202317522141232)) (node (node (lf 1253401) (lf 136353804124246) (lf 1253401) (lf 1253401)) (lf 105015777091735) (lf 47834326425623) (lf 3514795)) (node (lf 4228112407) (lf 68723570860077) (lf 68725718556701) (lf 3391803)) (node (lf 12282355879) (lf 1630279) (lf 16712016041) (lf 3457387))) (node (node (node (lf 12013756563) (lf 102266795671606) (lf 12013756563) (lf 12013756563)) (lf 1466419) (lf 14027448519) (lf 141303956054201)) (node (node (lf 7969714099905612644488) (lf 139654620758136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339638497305) (lf 123709622509769) (lf 3326223)) (node (lf 123705863938201) (lf 1135011022027194524) (lf 69825364451407) (lf 3457353)) (node (lf 8560118009301034123428) (lf 44535120453701) (lf 131407411962059) (lf 3539315))) (node (node (node (lf 117110136283283) (lf 123157785346106) (lf 117110136283283) (lf 117110136283283)) (lf 12282388627) (lf 114912791199944) (lf 2089087)) (node (lf 120409073901723) (lf 1116994424628740264) (lf 8265118743802991411352) (lf 3440925)) (node (lf 12013887651) (lf 1144019321196232862) (lf 140752589619360) (lf 3359063)) (node (lf 129205167055019) (lf 8560226109437932765320) (lf 893005) (lf 3506557)))) (node (node (node (node (lf 145140367032329) (lf 136349643374616) (lf 145140367032329) (lf 145140367032329)) (lf 12684992677) (lf 1053962173398221003) (lf 13503584176538449985582)) (node (node (lf 100615582834835) (lf 138551887888456) (lf 100615582834835) (lf 100615582834835)) (lf 828761849185206420) (lf 1531270608053633044) (lf 141304157634784)) (node (lf 10805813397) (lf 105015911276699) (lf 53332555816989) (lf 3375413)) (node (lf 30239724216359) (lf 46734412161093) (lf 16040927459) (lf 3473761))) (node (node (node (lf 1204243) (lf 100067638165556) (lf 1204243) (lf 1204243)) (lf 16040468655) (lf 15906480325) (lf 679987)) (node (node (lf 10330428900450345582600) (lf 128657491050586) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 855785096552530086) (lf 1540278906820018198) (lf 3227913)) (node (lf 10805829783) (lf 11658617006051033448476) (lf 53332690034775) (lf 3277117)) (node (lf 31338833174565) (lf 1468220762757849154) (lf 1925227) (lf 3309935))) (node (node (node (lf 46730922074131) (lf 117659958689846) (lf 46730922074131) (lf 46730922074131)) (lf 3557187603) (lf 16040714439) (lf 140754200232120)) (node (lf 1269787) (lf 11511308765289750265880) (lf 119311441666201) (lf 3162391)) (node (lf 123156108116120) (lf 69823216705567) (lf 105784551419033653416149022) (lf 3342667)) (node (lf 8560118009301034107016) (lf 1477224663142137864) (lf 1071986469458690218) (lf 3424633))) (node (node (node (lf 117110136348821) (lf 139650460008506) (lf 117110136348821) (lf 117110136348821)) (lf 1482805) (lf 6107603027) (lf 210015244501054)) (node (lf 981886983952621714) (lf 34638710399003) (lf 1794139) (lf 3277089)) (node (lf 29139809902627) (lf 5033730115) (lf 876643) (lf 3490135)) (node (lf 1053944579064430763) (lf 1663051) (lf 8389501005) (lf 3408255)))) (node (node (node (node (lf 13423149193) (lf 100066832859176) (lf 13423149193) (lf 13423149193)) (lf 1433647) (lf 6241755211) (lf 140203773485263)) (node (node (lf 118209782161559) (lf 123159530176596) (lf 118209782161559) (lf 118209782161559)) (lf 31339772796951) (lf 14497259716) (lf 3219847)) (node (lf 1302559) (lf 855787295844221082) (lf 68725718605901) (lf 3506485)) (node (lf 100616656707747) (lf 11953868503918762827842) (lf 16040878247) (lf 3391845))) (node (node (node (lf 5570207763) (lf 116560312827956) (lf 5570207763) (lf 5570207763)) (lf 12819226791) (lf 7449747535) (lf 2039929)) (node (node (lf 119307817394327) (lf 128657893703776) (lf 119307817394327) (lf 119307817394327)) (lf 855784546461073558) (lf 14497276054) (lf 3260685)) (node (lf 12819095703) (lf 139100906021037) (lf 53332690001999) (lf 3178821)) (node (lf 10920688686960707141640) (lf 13893181639) (lf 13355938164705535475754) (lf 3457393))) (node (node (node (lf 46731190542357) (lf 136351656640566) (lf 46731190542357) (lf 46731190542357)) (lf 3959840803) (lf 53331750412361) (lf 208915598770268)) (node (lf 10404224882845128286226) (lf 101717107875993) (lf 123709622493337) (lf 3326231)) (node (lf 3422855203) (lf 105015911309487) (lf 1585320401457348688) (lf 3342673)) (node (lf 58827831894059) (lf 128107668906183) (lf 1941613) (lf 3539321))) (node (node (node (lf 954862087519248530) (lf 1785946) (lf 954862087519248530) (lf 954862087519248530)) (lf 29140480991253) (lf 5839151171) (lf 140754603065534)) (node (lf 4093878299) (lf 32439015923739) (lf 12765570287955625001034) (lf 3309863)) (node (lf 3020234789) (lf 6644392003) (lf 7181459491) (lf 3440987)) (node (lf 7315234859) (lf 12175256455500821782594) (lf 138554371817676) (lf 3539327))))) (node (node (node (node (node (lf 141841429446674) (lf 1245208) (lf 141841429446674) (lf 141841429446674)) (lf 7315365933) (lf 129207314784459) (lf 8523735147)) (node (node (lf 47830836387863) (lf 2080894) (lf 47830836387863) (lf 47830836387863)) (lf 11363464594523139899412) (lf 1744981) (lf 141304358969569)) (node (lf 4093878293) (lf 11584834533905444192282) (lf 1794202) (lf 3195179)) (node (lf 99517413499043) (lf 15235375299) (lf 15772442787) (lf 3342685))) (node (node (node (lf 1679533) (lf 117659019165736) (lf 1679533) (lf 1679533)) (lf 4228243499) (lf 7315497029) (lf 7449976913)) (node (node (lf 963870386017198226) (lf 119861129461846) (lf 963870386017198226) (lf 963870386017198226)) (lf 11437260579666835849238) (lf 118761551593620) (lf 3416479)) (node (lf 2080595991) (lf 33539064504365) (lf 68725987057741) (lf 3506487)) (node (lf 100617059360931) (lf 116561655931074) (lf 130857454583974) (lf 3359083))) (node (node (node (lf 12013707411) (lf 136351522422836) (lf 12013707411) (lf 12013707411)) (lf 1369121227842879528) (lf 7449731143) (lf 25233924152)) (node (node (lf 119309428007061) (lf 138554169589866) (lf 119309428007061) (lf 119309428007061)) (lf 31339772715033) (lf 119311441764553) (lf 3244303)) (node (lf 1297054836638056472) (lf 1135011022429913260) (lf 52232909938767) (lf 3342663)) (node (lf 128105521160359) (lf 14430101703) (lf 131407546245291) (lf 3424627))) (node (node (node (lf 99516071190675) (lf 116560715481146) (lf 99516071190675) (lf 99516071190675)) (lf 12148170899) (lf 6510223433) (lf 140754468831420)) (node (lf 120409073885339) (lf 136901614280857) (lf 123709622395033) (lf 3195163)) (node (lf 15235063971) (lf 140200551833775) (lf 141302345441441) (lf 3473749)) (node (lf 129204227498147) (lf 128106595131529) (lf 7315742797) (lf 3416479)))) (node (node (node (node (lf 13020446866) (lf 119856968712216) (lf 13020446866) (lf 13020446866)) (lf 11879686309) (lf 129207314768067) (lf 8523735087)) (node (node (lf 10256632915856673923090) (lf 123158724870216) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 103915996881045) (lf 51132995510293) (lf 1157564759124410592)) (node (lf 10805813403) (lf 103916399648939) (lf 53332555817045) (lf 3244337)) (node (lf 98967590576290) (lf 4899512387) (lf 195720318304292) (lf 3375457))) (node (node (node (lf 1695903) (lf 136350717116456) (lf 1695903) (lf 1695903)) (lf 7449600047) (lf 15906480331) (lf 202317387923504)) (node (node (lf 18143619768341) (lf 138552827412566) (lf 18143619768341) (lf 18143619768341)) (lf 101717107859607) (lf 52232641372183) (lf 3547567)) (node (lf 6375596055) (lf 68723570860061) (lf 105180088500219139439820828) (lf 3440955)) (node (lf 819750800968704162) (lf 47833655337027) (lf 15638012073) (lf 3162479))) (node (node (node (lf 801725406134829203) (lf 1490998) (lf 801725406134829203) (lf 801725406134829203)) (lf 3691421747) (lf 16040730831) (lf 136904835801273)) (node (node (lf 7969822186296669536392) (lf 139654889193596) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279119913) (lf 136904298930391) (lf 3195157)) (node (lf 88521290514584) (lf 1564735) (lf 69825364451359) (lf 3162443)) (node (lf 8560081976655523119240) (lf 44535120437257) (lf 131407411962027) (lf 3252619))) (node (node (node (lf 99516339658901) (lf 128655343566906) (lf 99516339658901) (lf 99516339658901)) (lf 12550824099) (lf 123159329751244) (lf 69826438225983)) (node (lf 120409073868947) (lf 1116994424628641944) (lf 9150562459341049888920) (lf 3178785)) (node (lf 15235113123) (lf 1144019320927797406) (lf 140752589553824) (lf 3408215)) (node (lf 129205167022243) (lf 8560262138234951729288) (lf 892973) (lf 3539325)))) (node (node (node (node (lf 110512261243017) (lf 138548666662936) (lf 110512261243017) (lf 110512261243017)) (lf 15906218149) (lf 1679437) (lf 17114718443)) (node (node (lf 118207768879251) (lf 139651399532616) (lf 118207768879251) (lf 118207768879251)) (lf 846776247694688404) (lf 12544200348022960848916) (lf 3162371)) (node (lf 12684894365) (lf 105015911211163) (lf 51133398294605) (lf 3391797)) (node (lf 1324083581899038754) (lf 5167980613) (lf 15638225095) (lf 3490145))) (node (node (node (lf 1543675923) (lf 102266661453876) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 5436465227) (lf 203416228479026)) (node (node (lf 84122774184073) (lf 136354072559706) (lf 84122774184073) (lf 84122774184073)) (lf 855785096552530070) (lf 1540282755446259734) (lf 3178765)) (node (lf 12819112095) (lf 103916399665325) (lf 53332690034767) (lf 3277119)) (node (lf 31339370061861) (lf 118210990497987) (lf 61030076801099) (lf 3375473))) (node (node (node (lf 29139004465171) (lf 119858981978166) (lf 29139004465171) (lf 29139004465171)) (lf 3959873587) (lf 1071971074416656582) (lf 136904768684216)) (node (lf 50031738724379) (lf 101717107974313) (lf 136903762043033) (lf 3211543)) (node (lf 1335331) (lf 69823216672815) (lf 1843297) (lf 3178833)) (node (lf 1400875) (lf 114912455614661) (lf 1071986469458493610) (lf 3449251))) (node (node (node (lf 810733705035423890) (lf 1638472) (lf 810733705035423890) (lf 810733705035423890)) (lf 31339638579237) (lf 5704933443) (lf 1720444884026638398)) (node (lf 1286173) (lf 33539064487979) (lf 52233044189259) (lf 3227941)) (node (lf 2751766563) (lf 6644342851) (lf 811075) (lf 3539287)) (node (lf 1053944579064422562) (lf 58829979623499) (lf 8389500973) (lf 3441023)))) (node (node (node (node (lf 630829) (lf 102265856147496) (lf 630829) (lf 630829)) (lf 3288719403) (lf 7315497035) (lf 140203773485231)) (node (node (lf 118209782145171) (lf 128657088397396) (lf 118209782145171) (lf 118209782145171)) (lf 34638307680279) (lf 118761551593620) (lf 3227907)) (node (lf 2214846491) (lf 855787295844155546) (lf 68725718605853) (lf 3522869)) (node (lf 11342766243) (lf 117111478853827) (lf 16040648871) (lf 3424613))) (node (node (node (lf 1812127763) (lf 117659824472116) (lf 1812127763) (lf 1812127763)) (lf 16040452263) (lf 5302214727) (lf 3080313)) (node (node (lf 101715094462601) (lf 136354475212896) (lf 101715094462601) (lf 101715094462601)) (lf 1515577) (lf 118761685827734) (lf 3293453)) (node (lf 855771900802187414) (lf 139100906021021) (lf 69825498701911) (lf 3195205)) (node (lf 10920724715757726105608) (lf 14430052551) (lf 13355938164705535279146) (lf 3482023))) (node (node (node (lf 46732801155093) (lf 138550679928886) (lf 46732801155093) (lf 46732801155093)) (lf 3959840787) (lf 6510223439) (lf 208915598770236)) (node (lf 10404368998033204142098) (lf 136901614297257) (lf 136903762026697) (lf 3424537)) (node (lf 6644097059) (lf 105015911309471) (lf 1585320401457348640) (lf 3195219)) (node (lf 58827831861283) (lf 119310502125705) (lf 893035) (lf 3187075))) (node (node (node (lf 1237015) (lf 1835104) (lf 1237015) (lf 1237015)) (lf 33538661720085) (lf 5839151123) (lf 17181958334)) (node (lf 6241361947) (lf 94902964506261946789871642) (lf 12765570287955625000986) (lf 3408169)) (node (lf 3557105701) (lf 13356277955) (lf 1925347) (lf 3490139)) (node (lf 3288703013) (lf 12175328513094859710530) (lf 138554371817644) (lf 92369177608216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20e2468c1110051 0x235642788d3858a 0x128a46bc2bf0522 0x61414a48d980e6) (w 0x23760d285a491b7 0x174a46fc09d097d 0x1f42470c3830702 0x18dc32087c30fe6)) (q (w 0x239635487e891c7 0x1b1401548e78cba 0x1a6c3f086c491d3 0xe22475c0070056) (w 0xe6444748ed8812 0x23c61df84ba91df 0x2372479c3510ce5 0x103428248dd8c72))) (q (q (w 0x17ec2fc802891eb 0x1ac43e8863e8bf7 0x1c863f9872091ef 0x8434b87df0d6d) (w 0x16403088f9800e 0x161420785d891f7 0x1a5e34b800691fb 0x8447fc69d0d71)) (q (w 0xa2481c6c51203 0x17542ed8219085e 0x241e19f85fa920b 0x18ea484c6b10ec1) (w 0x23bc44e490b8afe 0x2426484876c91df 0x1e82486c0890545 0x3bc283490f8d56)))) (q (q (q (w 0x244e1b286809223 0x2456408805f1085 0x1e7448bc7e70fa5 0x246e1c585909233) (w 0x24761b283630065 0x1992188c3110a0d 0x904019491f885e 0x1e9e3f987a69243)) (q (w 0x248e2ba85e50b75 0x24960cf85ad0b49 0x249e2ba85df0b79 0x2482494c1ef0bb5) (w 0x132425e492188aa 0x1a6c2bb80069257 0xe642c8469d8d3a 0x9441958280925b))) (q (q (w 0xefc26984be925f 0x98416d82b89263 0x245e48b87169267 0x131c25f49358c8a) (w 0x1d163e78744926f 0xefc2d249398d8e 0x24f63eb87f69277 0xefc49b493f8ee2)) (q (w 0x25063e88646926f 0xc04395c6b10e55 0x1bee3e786fa9287 0x25163ea87d70f75) (w 0x1fc24a3c9190c89 0x252e3e889498fe6 0x1d8a4a6c2e50cad 0x1e6438e494f8fce))))) (q (q (q (q (w 0xa144a9c76912a3 0x1e843df876692ab 0x1da24abc4950f43 0xb5c15c49598d5a) (w 0x252c321495b84c2 0x1a9c3e9864292bb 0x1abc38f495f8ec6 0x19d238fc2850d5f)) (q (w 0x132432a49618a72 0x2596264865692c7 0x1f4c4b3c7e70fc9 0x25ae1e284c292d3) (w 0x25b635887f10ce1 0xe8424e496f8e2a 0x1c0e355870292e3 0x25ce13082db056d))) (q (q (w 0x1fc435887b70c55 0x25de19d831c92eb 0x19c24bcc60d0ce1 0x1b9a4bdc4b1088e) (w 0x37c36286e78fc2 0x98c18e46c58056 0x25fe192866892fb 0x260633a84490ce5)) (q (w 0x1b924c1c5b11299 0x1aa43ea46e58fbe 0x261e1d1849c930b 0x19ca4c4c3bf0981) (w 0x1e64370493d927a 0x262e3f3879c8dc3 0x2574338498d8e92 0x26463f38716931f)))) (q (q (q (w 0x1ab635687db0c85 0x158c4c9c43d0ce1 0xb6c32a49958a86 0x2666289855e932f) (w 0xca4cdc6a90f25 0x6944ad499d847a 0x23de47b87f092b7 0xefc2d0499f8ce6)) (q (w 0x268e310867a9343 0xc724d2c53f0ce9 0x168a4d3c26906c2 0x23943b249a9834a) (w 0x26b647287189357 0x1e6a4d7c23d06d9 0x1f5c38049b19292 0x26ce16d86568e03))) (q (q (w 0xf524dac5eb0cb9 0x1f9c3c8455b8ab6 0x26341ea49b78ec6 0x26e62338562931b) (w 0x1b324ddc32b0605 0x1e34352c02b0d4a 0x1e3621d89928d9b 0x1b5636a87df0ddd)) (q (w 0x1cca4c9c5eb0cbd 0x1ecc39b47338fc2 0xd6e015835b0d92 0x1dc239bc7f30ed9) (w 0x24fc258476d8fae 0x1bfe3f386fe8ee3 0x16824dec9490fc5 0xb9c32a49bf8afe)))))) (q (q (q (q (q (w 0x270e0c885a29383 0x253c3e949c58ae6 0x27261a889a4938f 0x16a24e5c3ad0b51) (w 0x1efc3a649cd8322 0x273e47b86748e9b 0x274635387d30c7d 0x18fa4e9c4950ec6)) (q (w 0x1bfc38b49d59232 0x1c5e318892c8dff 0x2d24ebc3bd0b41 0x74a05ac2cd0022) (w 0x12c05149d9834a 0x1ac43f888f293b7 0xd1a4eec6610fc6 0xea21a3c3490046))) (q (q (w 0x1d3a1a4c381085a 0xfdc47c474f8fbe 0x12424efc0db07f6 0x1f924f0c58d0f42) (w 0x278e32e89d193a2 0x27962c688e70f3d 0x279e3ed89590925 0x1f944f4c5e50cb9)) (q (w 0x1a6434b49eb8d4e 0x1a664ab858c8d2f 0x124a4f6c3990b19 0x27c623989ef80be) (w 0x190a4f9c8e70fa9 0x1adc01049f585a2 0x27e62d785a093ef 0xa8a02dc05b0505)))) (q (q (q (w 0x22425a49fb849e 0x240e481802a93fb 0x163234dc7e10d35 0x1c924ffc5750bbe) (w 0x18da49ec2a1127a 0x179432f4a0184ae 0x281602882949407 0x15d42f3839b0b19)) (q (w 0x28262ee866a940f 0x1972505c38b0949 0x11f434b4a0d8a46 0x28461cb858c941f) (w 0xa42509c4670c51 0x1e7a50ac2db04c2 0x14fc33848e591ca 0x1aa43cf858e942f))) (q (q (w 0x181c50b46a98fd2 0x286e3cd858e9433 0x28764f6839912ad 0x163a50fc5750b1d) (w 0x190c3e986a70f3a 0x28860d585a88f3b 0x163a511c47311c5 0x1d3c35b4a2593aa)) (q (w 0x124a35bc02107fa 0xb943294a2788e6 0x28ae4ea892c9453 0x19d2516c2df0571) (w 0xeb41f64a2f869e 0x28ce30386709463 0x157251ac7370e29 0x28e62338a378a6a))))) (q (q (q (q (w 0x124251dc4730921 0x28d41414a3d8732 0x12cc3568774946b 0x28fe04484b28d5b) (w 0xa12520c7370fa1 0x5fc1444a4382fe 0x1f564cd87d48513 0x266e3b787e70f89)) (q (w 0x1ac635887c30c6d 0x1f0e3ba87990e4d 0x1912522c57f0ba5 0x1f5c392464593ce) (w 0x1572523c7f70e4b 0x17c1424a4988ce 0x29243ea863e9497 0x24e649c802a949b))) (q (q (w 0x28f2527c5dd0b19 0x1e443b1c6a70ec6 0x294e47b867094a3 0xc8a52ac4d71381) (w 0x1cc17745cf8b9e 0x1e542ae42ed85da 0x199a355c7bd0d56 0x161c4944a578bba)) (q (w 0x296617080d09253 0x190252dc9670f21 0x26f43384a5d93e6 0x1cc0694a5f8cba) (w 0x1fc43f987b694c3 0x17ac4f947f18c52 0x1972531c64113e7 0x1982353c6a70fca)))) (q (q (q (w 0xc3c2ec4a658656 0x29a603f82a294cf 0xa8a3cbc7990f2d 0xd4412b8675148e) (w 0x29b6130863a94d7 0x1b243d986f5028d 0x27cc31f4a6f8056 0x1b1e363802a93e7)) (q (w 0x1d8e31f87630fa5 0x19c23e1c7c30545 0x177c50f4a718ee2 0x1da44a8828294e7) (w 0x18fc4e384908ed3 0x271e3df87bc92a3 0x28ca53ac3ad0961 0x168a53bc6070fe2))) (q (q (w 0x29a425e4a79833e 0x29ee139863a94d3 0x29f6233839907a1 0x19ea24cc3990931) (w 0x28c2614a7f8c2e 0x3c2540c00b078a 0x17ac3144a83809a 0x2a1e26388f0950b)) (q (w 0x1b7a3a5c7d70e95 0x1fec33846df8fae 0x1e7a544c7750f32 0x1aa432e479f8fae) (w 0x2a2e134863a8d53 0x1ee2257c4af07a5 0x1d92546c6290d4e 0x239e1cc849111ce))))))) (q (q (q (q (q (q (w 0x239a3b2c7d70ec9 0x1a0c33d48e78bd6 0x2a460578a26951f 0xa02549c5ef0b1d) (w 0x1ecc36d4a9584a2 0x2a5e015808f0d92 0x19ea3d7c7df0f5d 0x266c2584a998d2a)) (q (w 0xe042094a9b8c6e 0x1b0e3ef86c2953b 0x266e500899b147d 0x19fa500c00d14f5) (w 0x19fa53dc03306d2 0x13242504a9f923a 0x944127884c9543 0x2a961b380329547))) (q (q (w 0x28f2553c1130051 0x21944358aa988ea 0x4ec2834aab90ce 0x18da557c033155b) (w 0xd0c33447c58f8a 0xe6423a89e09563 0xa4408c807893c3 0x27425e4ab3852a)) (q (w 0x940138344956b 0x2ae621c84b0956f 0x7ca55dc53d0ac6 0xd7c4904abd8476) (w 0x1fc63f888f2957f 0x2b061ac85530ce9 0xa2561c13d1255 0x864562c113123e)))) (q (q (q (w 0x2b1e33485070a0a 0x2b2601280230c01 0x213a565c1ab0579 0xd441814acd91e6) (w 0x69415a4acf84ae 0x164c2bb839c95a3 0x9c2ff4ad38b1e 0x44c48245fd8bfa)) (q (w 0x1ee22ffc3230636 0x18ac482c65f12ce 0x2b5e23d889a95ab 0x249a56cc40b0711) (w 0x5042b14adb83ae 0x2b7e1db84ba95bb 0x294a570c2630635 0x185c3404a538a72))) (q (q (w 0x1f9c3f2865e95c7 0x2b9e4de865e95cb 0x18ba574c5130cb9 0x5940c7443d887a) (w 0x114088807c95d7 0x16c4275865895db 0x2bc62ef889e95df 0xa8239fc7e10e7d)) (q (w 0x1c3412382230442 0x1ae601086b90fc2 0x1c323a0c7cf0e81 0x23fe123802111fe) (w 0x1a579c51313d1 0x2414314469b8d36 0x1ef43df8794920b 0x1ef6289889a8f2b))))) (q (q (q (q (w 0x1f963f387e51325 0x152457ac47b0961 0x843c586be95ef 0x2be608482828d7f) (w 0xeb457dc57f0b51 0x2bfe2a2867495fb 0x8b41504b0186b2 0xccc3304b03845e)) (q (w 0x7ca583c529160b 0x1b0c0154b09841a 0x2c2e0f4831a8d87 0x1ea2572cae50fa5) (w 0x1f5c38c47a98fce 0x2c3600b80d28e33 0x1eb2572cae50c85 0xb0c48647ad8f7e))) (q (q (w 0x2c3e1e385a88f7f 0x2a72588c26915a1 0x8245754a9d885a 0x24962c1892495d7) (w 0x2b2a4bbc26312ed 0xba45774acb84d6 0x2c4e32188be95df 0x1a354c5eb0d51)) (q (w 0x1a84003469f8d3e 0x1e35180068d43 0x82351c6bd0041 0x1b0401046bb8d76) (w 0x1af6364802a8043 0x432015c6cb0055 0x1d7c242410d8dda 0x1b063e48636890b)))) (q (q (q (w 0x18da364c7c70c6d 0x1f3431b46cb8f96 0x1bb63cc87748c6f 0x1b8a3afc7990efd) (w 0x1cec39846e38e76 0x1cee3f987788e63 0x1dea396c7e70e59 0x1f9c3e247758fce)) (q (w 0x1b263eb86c88ef3 0x1b3a382c7df0e09 0x1f8438346cf8fc2 0x1d463f087508e0f) (w 0x12123bdc7e10f05 0x1f3c35a44858fc2 0x1b463e786d08d6b 0x1bda36cc7cf0db1))) (q (q (w 0x1f3c34f46f78f9e 0x1d4e3d987528d3f 0x1a8a350c7b30d41 0x1ecc35e46a38f66) (w 0xae3c5802a8d7b 0x1c4a36ec7390db9 0x1ce400347138e72 0x8639c8020800f)) (q (w 0x1ce62e9820d0bb5 0x3a3bfc40f0711 0x195a3c1c26b04da 0x1e6626f878b8b56) (w 0xa5414982150315 0x24ba3e2c06d0f67 0x1ce430147c782fe 0x9407847c98ba6)))))) (q (q (q (q (q (w 0x1f364d6865e8f97 0x1f3e19585eb0f8e 0x168c2d483dd0b65 0x2413387c48faf) (w 0xe041d087c88f8b 0x1f86133863a8fbf 0x340b684110bb5 0x1fce3e388348fcf)) (q (w 0x18ea497c5810b41 0x99431d4b158b0a 0xd4433a4b178b0e 0x2c6e2ba858c9633) (w 0x28cc42d4b1d9192 0x17944644b1f9632 0x213a58ecb1d1643 0xd444274b239632))) (q (q (w 0x2c9e5918862964b 0x2ca64028b191005 0x2cae2ed873903e1 0x21744388b191199) (w 0x2cbe0d485a8965b 0x2cc646185131175 0x2cce232845f1205 0xa822ffc1ef0bfd)) (q (w 0x14d445d4b3584ae 0x229a59bc8c31162 0x22a259cc5390a7e 0x2cdc59c88b30a92) (w 0x206c162881c966f 0xb2416788349673 0xb3c41c4b399672 0x14844814b3b9042)))) (q (q (q (w 0x12ca4cac55f132a 0x1b3c0314b3d88f6 0x40401c80af11d2 0x157c27f84b3088e) (w 0x143c23a84b10926 0x20f44218841107e 0x2d062bc88ea967f 0x19d406c8353167d)) (q (w 0x1cdc4a4879709fe 0x1f443ed894f0eea 0x11d431f8a530fa6 0x20f442188410a1e) (w 0x1b9c4744a53859e 0x124c3b2877c967f 0x51c07c810109fe 0x157c3c686bd0dea))) (q (q (w 0x2d0e23a850f0aba 0x3645a2c6ef028d 0xe407d805f0d2e 0x15dc2bc84ff0abe) (w 0xc9c47c4b478926 0x15e401c80fb1693 0xe4c249828109fe 0x26443ba87790736)) (q (w 0x9443e98951129e 0x11ec31f850f059e 0x229445d884b02fe 0x230c41988751162) (w 0x203a5a5cb37119a 0x290a5a6c8111686 0x15dc5a04b4f80be 0x2d4637881469683))))) (q (q (q (q (w 0x22f25a9c6171155 0x2d4c29a8b558c2e 0x14d444c4b578aea 0x20fa5acc89d1136) (w 0x2d6e42188410a6a 0x14845aec39b0921 0x164193869713ee 0x2a542bb857900c2)) (q (w 0x253c4c88779050a 0x17743324b5f84a2 0x194a5b1c59316c3 0xafc1cc888b0b56) (w 0x2d964a78b5f0922 0x1e1d980070e8d 0x1d4c37a4b67887e 0x10dc3a9c14707fe))) (q (q (w 0x1cdc3c7855d0abe 0x16406c8b670962 0xe641cd806100be 0x13f42bb85790aea) (w 0x1de42488a2709fe 0x11d4128894f0eea 0x1a8c37a4b698a1e 0x17c1938b6b828e)) (q (w 0x289c54a80d70832 0x256435784ff09fa 0x1b2436586370efa 0x18de0bf847504a2) (w 0x289c1cc8059000d 0x2db62bc85770922 0x35c06d84191691 0x1abc27f84fd152a)))) (q (q (q (w 0x2db43b0876b0e76 0x11d431b85770af2 0x23a31bc43902fe 0x35c06d81470daa) (w 0x2db436446d58242 0x1b5427f877d0eca 0x48431b82c1059a 0x12cc2ae855f0872)) (q (w 0x2da43b787910962 0x18de23a82510a1e 0x2d8a5a4c97f1529 0x194c2d5888f0732) (w 0x262c4c88b49057e 0x21ec31b887e96c7 0x1de43fa4b69966e 0x20825b8cb1916df))) (q (q (w 0x1b1a5b4c87d16d2 0xd4c54b4b738db2 0x2da65b4887896eb 0x2d9a5bbc57916cd) (w 0x2de65bb877904ba 0x194a5b4cb691071 0xe4c1d94b7b85c2 0x143c55584910796)) (q (w 0x219c435847510da 0xfc07c80dc96fb 0x1d945be4b7f8242 0x1bac5bf84ff0efa) (w 0x8bc35286bd0e8e 0x19d433884390242 0x12c4259855d0abe 0x143c3b787910fea)))))))) (q (q (q (q (q (q (q (w 0x219c436886b08ea 0x94c34f86e896fb 0x2ddc093877901ba 0x3725c0c4b10966) (w 0x110c1178b3f967e 0x19d4338855f0246 0x1bb439b87fb0f1e 0xe4c03080591702)) (q (w 0x289c27f84fd0796 0x253c3ba8aab0922 0x21a4287847516fa 0x219c43a883710d6) (w 0x19fc59b8b6910da 0x20ac0bf8b6296d3 0x10fc5b64b639182 0x12c45b1850f09fa))) (q (q (w 0x1d943b686c90eea 0x94423987f70fea 0x230c31b8832887f 0x2de221fc43f0cea) (w 0x2d8e1cc8393006e 0x289c25884b309fa 0x1d943b687750922 0x19d428787f70fea)) (q (w 0x11cc21f884b1086 0x2d943fa443f90fa 0x19d40bf84750a1e 0x209c453883f1152) (w 0x21e459b843f1162 0x18402c8b80887f 0x13fc27e83cb0726 0x1db45558a3b144e)))) (q (q (q (w 0x11d43fb894f0eea 0x21a4287867516fa 0x219c43a883710d6 0x2c4a435cb3710da) (w 0x2aae41588bf14a6 0x22dc529ca530c81 0x9443bc4b139052 0x22b4529882696cb)) (q (w 0x13f45b1849096db 0x2d8e3ba850f0926 0x2d8c4128a531141 0x2db423d84b10966) (w 0x1db44c28aab1626 0x19d43fb87f50eca 0x2cdc435843f1696 0x21ae2ba8b54887f))) (q (q (w 0x1942529c48f050d 0x2c4e2758aab8b56 0x17c1cc87ff1046 0x2d2e23984930922) (w 0x2d562ba86171059 0x2d5436589591695 0x94431b8831151e 0x21fc41c850f08e6)) (q (w 0x2c4c4454b4b90fa 0x124402f8399101a 0x15d45a94b6d8926 0x143c5b687610d62) (w 0x22a4547847504a2 0x2d2c45788a7107e 0x15d430b889e9697 0x2d2e5a5887896a7))))) (q (q (q (q (w 0x1f4c3bc886b0cf5 0x210c16782510c86 0x19ea435c82b117e 0x1b525aac63716aa) (w 0x27d425984ff058a 0x1bb43af855f0c82 0x1ac4365878f0fa2 0x143c31b882f16aa)) (q (w 0x1f4a31bc25108e6 0xb3c36ac64316be 0x20a445b8b5582fe 0x18de239863716f3) (w 0x1cdc2588b630965 0x18fc3e987d1129e 0x21ac31b88471082 0x11d436a463788e6))) (q (q (w 0x20fc45482cf02fe 0x18dc4568827114e 0x1de45a9867a8c6f 0x94416786430fa6) (w 0x226441e88a108f6 0x2d2c31b88251136 0x21fc29a887c8c6f 0x1ac43b08b6c8dab)) (q (w 0x2a3c23a850f16ae 0x1b5445788a71152 0x209a36acb5b04a2 0x21ac29a88ad16aa) (w 0x11cc5bc484188ea 0x2d6c42088b3114e 0x218c31b8b590daa 0x10fe5b4834f087e)))) (q (q (q (w 0x1a6c2b18083028d 0x1af447484670dea 0x15e42bb8353025a 0x18de3c883b1110e) (w 0x19c422389390765 0x137c55546d586a6 0x18dc36a88971083 0x145409687f50aee)) (q (w 0x11ec3b784b30962 0x221c52486d48c6f 0x12c4259812d0c6e 0x11ec3b787910fea) (w 0xfc28146378aee 0x51c1668a9490d7 0x138c4034b4b85ea 0x2a5415f82cd0caa))) (q (q (w 0x26440bf8669064a 0x19231bc8850c6e 0xa1c54a8037059a 0x145428889f7064e) (w 0x35c5a54b5384a2 0x1bd45a984ff0abe 0x111c35e86c30da6 0x2d2e09683530ce2)) (q (w 0x233c0bf8b610b1d 0x12cc5a5888696a7 0x1c54376875f0fea 0x1b2c3bc8a9b0f1e) (w 0x11ec24386370d62 0x23a31bc17f04a2 0xb3406c869b0dae 0x2a5418180370582)))))) (q (q (q (q (q (w 0x12cc3348325050e 0x1fd438c876d0e5a 0x94423d89a50fee 0x221c2bc857702fe) (w 0x19d45a946d7910a 0x1ac43bc879b0fea 0x18dc128847b0dae 0x36c47c46379042)) (q (w 0x18de31b88388daf 0x138c5a9c2e10ca9 0x21fa5abc80716ab 0xb8440346378c6e) (w 0x18dc43e4b598caa 0x2d6e057855e8c6f 0x18de59b863710f5 0x19d25b0cb4b0965))) (q (q (w 0x1e5c25884b31696 0x26443ba87371292 0x19043e987d10fb6 0x121c0bf8883059e) (w 0x221c43e88210c62 0x19025b1c87f166e 0x2d8454d4b69859e 0x1bb435887150f1e)) (q (w 0x1fd433a86cb0ebe 0x5fc128847b0ef2 0x18fc41746ed890e 0x11ec35887d10dda) (w 0x2da441946ed84a2 0x1ac43e886ed119a 0x240a376c25108f6 0x21f254dc35506a6)))) (q (q (q (w 0x2cdc43f8b630dda 0x179c48046ed9072 0x21ea2f3c58f11d2 0xbcc21f86370dda) (w 0x18de121862c887f 0x19c2376c4550791 0xd441514b618fea 0x17c287849296c7)) (q (w 0x2df64db849096db 0xa025c0c4671121 0xada5c1c32702f6 0x11842ae4b85813a) (w 0x12725c4c511170f 0x1b0c39e4b8b8996 0x2e3e0a38564971b 0x19425c8c4cb1569))) (q (q (w 0xd5433a4b938992 0x19044a58b18972b 0x177c2338a769297 0x2e5e59d864094ef) (w 0x264414280511541 0xdcc1da4b99857e 0xf4c1ea87451737 0x18345ac80110d8e)) (q (w 0x19c41aa8353164a 0x2e643a487f50cea 0x2aac32a887708ce 0x5fc12884a90992) (w 0x14e443e4b999106 0xa025cccb99173b 0x5fc167899112fe 0x94432087d3110a))))) (q (q (q (q (w 0x10fc4108b99059e 0x120c34f4b99910e 0x21fc5cc8838973f 0x2e8623a88789733) (w 0x1fdc3cf8a570b1d 0x21e43188b5e94af 0x2a541928a570fea 0x295e0bf87f70e32)) (q (w 0x28f623a850f1479 0x135c269880b1012 0x295c15f82cd0caa 0x1a5a52bc7f70eca) (w 0x21f25d1c47708f2 0x2d1c3644a5794ae 0x22dc23a850f0a72 0x1d941288a571142))) (q (q (w 0x1e5c3fa87750fee 0x25544f74a578ff6 0x2d64593495580be 0x2d1e32a82bf12aa) (w 0x20225d2c2cd12a9 0x134c5d28b4d14a2 0x29460bf8b4709ae 0x1abc27f82f50505)) (q (w 0x27bc3b0876b0e76 0x11d412882cd00be 0x143c52842f58a1e 0x944179887908ea) (w 0x220c33a835306aa 0x221452b8b9d10fa 0xd5417a8b428ed7 0x1642528c67506a6)))) (q (q (q (w 0xa14246c631091a 0x9440bf8b7914af 0x1f4c4c8898b0c7a 0x29445a1c2cf0c86) (w 0x1f443ed89490f2e 0x208416788790c86 0x2d1e1288b8294a3 0x14844804b4d859e)) (q (w 0x2d0c44d4b798a4a 0x20843b58a510a72 0x2d7a21fcb99087e 0x10fc443476b82fe) (w 0x294630388f2887f 0x2d7221fc43f10fd 0x10fc41c4b438a2e 0x2b1e5638664887f))) (q (q (w 0x14c2362c2290d89 0x2212298c0210f0e 0x164a21fc43f158e 0x24d454a478782fe) (w 0xb3c4414b5f82fe 0x2e660a385609707 0x179e2ba86130bcd 0x2e962f684650c51)) (q (w 0x37a5d3c01107a9 0x1c1c0f183050072 0x2e944804ba98dce 0x271c339835311d2) (w 0x2e963e889490fb2 0xf145d5c9cd037d 0x9b440b800f0022 0x2a1c44a8b9104d6))))))) (q (q (q (q (q (q (w 0x6443eb84bc975b 0x217c15182a100fe 0x231c2bf863b175a 0x2e94302866f0bce) (w 0x9440bf8b5f0652 0x1c843ec87031316 0x1f4c4c88b4d0fa2 0x20c446582cf0c82)) (q (w 0x14fc45785430a8a 0x121624287788bcf 0x1f5e14180fb0605 0xa0a2f3c5e71145) (w 0x2e96128832900c2 0x17525d6c4730965 0x17ec0f3c58703ce 0x18a41218b32975f))) (q (q (w 0x5fc4104bb18c56 0x2d2638c8b489767 0x17c24c4bb58fee 0x2ede2ba88aa8933) (w 0x17ec5dcc6071101 0x2ef62698aaa9777 0xe642c94bbf90ee 0x2f0e06a85069783)) (q (w 0x220a5e2c7911491 0x1fdc4c28bc78c86 0x2f2e3c6855c9793 0x1bbc37886c316f2) (w 0x2c0c5b98090979b 0xe4424840918546 0x164322439188ee 0x135443b4b7388f2)))) (q (q (q (w 0x2742b284bd08c2 0x17c5e7c807028e 0x2dcc34f8175050a 0x1bbc4fb8b790722) (w 0xd4c36186c711d2 0x253c1288673159a 0x2d1c5d287db0f2e 0x2f4632187d31322)) (q (w 0x2de41c88b730d3d 0x1b0c36388e913ee 0x37c114830697a7 0x1a8434f86eb0d8e) (w 0x1f4c4a78bd28d43 0x8b40dd4bd38c86 0x1c5c2484225844a 0x1ad400947178732))) (q (q (w 0x51c232856497ab 0x23a437789f716f2 0x15142a182250d86 0x1f6438186730cea) (w 0x1f6c3cb87d11292 0xa1402f8b47174a 0x94432187d31322 0x2f340a3899497af)) (q (w 0xecc1cc8494932b 0x1d1c36c808f00b2 0xca5e6c6a50d8e 0x13544c44bd9878e) (w 0x2d4a5edc09d1313 0x1ac450d4bdd89ae 0x2f7e23988b09437 0x1dae4d2876b0fe9))))) (q (q (q (q (w 0x29a25f0c07f0979 0xd545ba4be38e46 0x2f960b481f096eb 0xe6438b855b0169) (w 0x1d34487805f0022 0x1c7437089590e36 0x11dc23c869a8ab7 0x1c5e30388bc88ef)) (q (w 0x1ac42bc85770d41 0x1a8622484730aa6 0x2f9e51384250929 0x6625f4c53f1759) (w 0x15e434e4beb8af2 0x27dc1c8869a8d3b 0x2fb602e80550723 0x2de45f684770c89))) (q (q (w 0x23a25f6c6c311d2 0x2f2a1c8c6c30722 0x2fbe1c88bcb8a86 0x2d1c141817500b2) (w 0x9441958a95174a 0x1c643b2835306aa 0x1e5c3f189490fd2 0x2e0c2918a650fda)) (q (w 0x37c0f1830497e3 0x1ac437287050af6 0x122c4fb86bb0d3e 0xa0c214817500b2) (w 0x197c5a68a95174a 0x259c4c8872d14ca 0x94419587d30fa2 0x22fc1678641059e)))) (q (q (q (w 0xd4c1aa84f517e2 0x148c4e88a648917 0x122e245882b105e 0x1fa45f8c7190f8d) (w 0x148c5faca6517e7 0x1a7424686c897ef 0x1643cf8bcb11d2 0x944195817f050e)) (q (w 0x1fa438c835306aa 0x1fb43cb87e31292 0x2fba246c52314ca 0x1644a481790302) (w 0x94454a8ba50506 0x11da5fcc35306aa 0x17c4f7828702f2 0x1b0c474872905aa))) (q (q (w 0x2fe431e82511796 0x1c644a48797091a 0x1fa43f187ed0eca 0xd54195852314ca) (w 0x12c216ac35306a2 0x15444bd448d888e 0x122c16a887e8c7b 0x16424942d5887e)) (q (w 0x5d45f7448b88f2 0x25ee26b8ab48e53 0xa1c249815b08ed 0x23a437580df00c2) (w 0x1d9427a848b0d7a 0x8a418187e90e32 0xcac128872b0602 0x19d42a185450ce6)))))) (q (q (q (q (q (w 0x148c53287e31292 0x2fe62dc81e297df 0x2d1c0fe89430e29 0x2fee37289f69287) (w 0x1cba5fec059050d 0xcac114830117e2 0x2fc43fb4bff84a2 0x2fbc43f4c018cea)) (q (w 0xb56443843f05aa 0x2fbe3c681470ac5 0x23a2601c9351699 0x1fdc3c986f117de) (w 0xe437580de97df 0x9445a382830d46 0x301e30688e8980b 0x150c5f74c099202))) (q (q (w 0x26445a3890111d2 0x12ca605c6430fa6 0x23e2606c47f007e 0xd546054c0f82ea) (w 0x2f0c1824c0b86a6 0x150c474890103fa 0xd4c1aa82510656 0xd4c1aa8c089787)) (q (w 0x2f0c2fb87f70ce2 0x197c5328527160e 0x1cbe5f8872f0656 0xe436485b90609) (w 0x1b4c5d48065007a 0x1cba01ec6bd11d2 0x2dac2b145b997e6 0x150c5e5878d0a4e)))) (q (q (q (w 0x1324271880c8e5f 0x14fc5c888ac9753 0x51c22e85629787 0xa1a378c6f111d2) (w 0x2e0c2dc4bf182f6 0x40324bf3887e 0xf635e803d0da6 0x1cbe480872f11d1)) (q (w 0x302601b847f0965 0x2c92608c8e50cbd 0x21e41668b5796ae 0xb5421f85b917e6) (w 0x14fc5c888268b73 0x12c4020808e97e7 0x149c5c34c13896e 0x16e62dc8820970f))) (q (q (w 0xc0a4a1c2511285 0x1fd438c872d180a 0x23a45ff86730fee 0x197c29389431202) (w 0x1514128832b14ca 0x14c36249438a86 0xa0c18183010ce6 0x1f8c38c872b1292)) (q (w 0x94419589430fd2 0x1f5a5ffc5430a8a 0x1fa43f187190e56 0x250c60047d7960e) (w 0x2ffc032494389ea 0x151406f86e90da2 0xa0c18186750072 0x1f8c38c872b1292))))) (q (q (q (q (w 0x94419589430fd2 0xcac3eb46e989ea 0x2052374c6e904a2 0x19523ebc85d1786) (w 0x1f5e29f87d71752 0x5fc143803900c9 0x149c0fe86bb0da2 0xcac5328b070cbe)) (q (w 0xc0c180896704a2 0x1fdc3fa87190e5a 0xb3c16687d70cea 0x21e437482bf0582) (w 0x1ffa0fec2510656 0x1b4659c82d117e6 0x10fc2dc81fd1041 0x1bfc0e041fd85aa))) (q (q (w 0xb560bd8b470406 0x16e629786a30f09 0x7f644381fd10fd 0x49e093803f01bd) (w 0x21844668b551031 0x1ba616082cf059a 0x1bfe53289bd0ce9 0x2d123c2c5130a72)) (q (w 0x2f2c2af86c30202 0x1f5e289887c8203 0x1f1c35787ef14ca 0x208443f81fd087e) (w 0x1ef629187bc8f8f 0x1d4a3f7cbdd166d 0x12442af855d0842 0x16dc1be80d70ea7)))) (q (q (q (w 0x1b2427e84ff0886 0x1d941aa825108ea 0x14e433888790a72 0x1cec4a4879710fa) (w 0x29943f487e30fda 0x2e0c3e3485d8f7a 0x215c5aa880e9287 0x21745ab8942960f)) (q (w 0x1f1c16681fd087e 0x110c06d8b4090bb 0x252427e84ff0ce2 0x1fa43f186c90e76) (w 0x227428c847514ca 0x22fc4088b550fde 0xd4c42e88b310b2 0x7f4128843f06aa))) (q (q (w 0x1f1c16682cf0582 0x250e4de8a6490bb 0x2c1c3f787bd0dfd 0x1e1442b88b7101e) (w 0x19d428c89428dff 0x20445aa87ef113a 0x1bfc4598859117e 0xb0416782cd10ba)) (q (w 0x20843e381fd087e 0x1d4c2be86968dff 0x15740a384370dde 0x36c06c837d0abe) (w 0x1fbc27e84ff01ae 0x1b2443088cd1032 0x11d416082cf059a 0x22ec461825117ee))))))))) (q (q (q (q (q (q (q (q (w 0x1f8c39d87e90eca 0x2cc453287ed0f2e 0x20cc5988bf481b3 0x20cc06c88a50dd2) (w 0x36621f81fd0dfe 0xbec2218b410d91 0x1cec27f84fd01b6 0x197a0fec7e90fc6)) (q (w 0x15f6196843f8bee 0x2d8a06cc0d91071 0x111c1e946e984ae 0xd4c47446ff8f1a) (w 0x183c31b475386aa 0x24043778bce8c6f 0x150c2a287530d86 0x2f44441478586a6))) (q (q (w 0xafc33785430a8a 0x1fbe5998b8e8f8f 0x1e1629f878510f5 0x220c42ec2cf1805) (w 0x3a3c2c7930f0a 0x35428688bb870a 0x1f40658141021a 0x3dc15b826b04da)) (q (w 0x743e3809d0986 0xd3c04e84bd09aa 0x2e92086c0610652 0x1f1e1678643122e) (w 0x1f1c40a810d1159 0x2da4441410d8a7e 0x4343c24815930a 0x5fc5eb410d902a)))) (q (q (q (w 0x4344418785859e 0x245e0288a42821b 0x2652086c10d10f1 0x250e5b487db0f2e) (w 0xd4c1aa885d0f8e 0x25ac00747c78cea 0xadc565826d132b 0x1f1c4414b07813a)) (q (w 0x20840868b3190f2 0xa140ba8bec821b 0x21743e9894f1322 0x17c166825113ea) (w 0x2d1c3948284968b 0x9444a789910916 0x2d5e4c88a428e53 0x9444fa8b638fa6))) (q (q (w 0x220c5c7c05f059a 0x944194805a9787 0x2f0e5e1887880b7 0x1e5c5e54bcf9042) (w 0x220c4fa8b450fb6 0x21e433a835306aa 0x4365e7810c968b 0x2f2e4418b250f09)) (q (w 0x24415180371485 0x1f445e7c9910e42 0xd4447986410fa6 0x2f2c4508853059e) (w 0x14fc2a1854504a2 0x2f2e0f183069143 0x11da450cbc31141 0x27bc474828502b2))))) (q (q (q (q (w 0x24459a8b0300be 0x1f444a789910e42 0xd444798b730fa6 0x209440e8b390c86) (w 0x150c29f88a1105e 0x1f1a450c2510a8a 0x2cb440e8853168a 0xbcc08688a11632)) (q (w 0x2de43a98784821b 0x21e4441854310ba 0x18a421489008f0b 0x20823e3c66f0ea6) (w 0x21744a147858f0a 0x228633a835306aa 0x158c1bd84670da9 0x1cdc35887970962))) (q (q (w 0x19d41aa87150e3a 0x2cb634e87789287 0x228629288a11105 0x2ce60a38b330ac5) (w 0x21e257cc32915f1 0x1e144108bc31142 0x2e3c45b410d821a 0x2cc443c867505ea)) (q (w 0x4360868b9d1042 0x12d424883950765 0x1d143c4855508e6 0x1b1c35e8901000a) (w 0x253c3a98b750722 0xbd61a9835106aa 0x1d4c3e384231201 0x16409586c48723)))) (q (q (q (w 0x94414183030602 0x1e165b18b688d8b 0x21fa3e3c37b1799 0x2e4443d410d821a) (w 0xd4442788071143 0x1fba5a2c53f1663 0x8a435e8b638dea 0x19cc18183070652)) (q (w 0x150c2a28251168a 0x1f6c3cb872d10ba 0x2d8a5a2cb690fa6 0x2b3c35e8329064e) (w 0x1c843cb88f31606 0x1f443ed881d0e5a 0x1ffc3218b910fa6 0x9445a286d1104e))) (q (q (w 0x35429f85430a8a 0x2f3c4794b458a0e 0x215c3e987d106a2 0x203c5c882cf16d2) (w 0x9445a28b371052 0x14fc2a185450a72 0x2be61288af890af 0x40ba80650509)) (q (w 0x1b3c383860703c6 0x19cc183822911d2 0x151424382511662 0x141c06a853f0a86) (w 0x264457c872d10ba 0x2d161678b690fa6 0x19ac01785fb0825 0x1c4034832501e2)))))) (q (q (q (q (q (w 0x1cb45678381085a 0x1f4c40e849d0942 0x1ffc3218b910996 0x14fc17986d1104e) (w 0x1b4628380d50a0a 0x1b425b1c9170941 0x1445ab46d1968a 0xb3c5b484a10fa6)) (q (w 0x2cdc414880f0996 0x215c29c82510da2 0x1a2e08680d90d16 0x104c368c5fb0cd5) (w 0x10b4141802f064a 0x44402280f10702 0x1284283850500a2 0x44403b4829893a))) (q (q (w 0xe2c26184a5013e 0x11841e983d5075a 0x213c54d80ad0022 0x141c1a8854310ee) (w 0x20a429f887b098e 0xb4402d825105e6 0x1f643a6853910fa 0xb4432187d31322)) (q (w 0x584242485790ba 0x1c1c0f18001000a 0x14e4243860711d2 0x8a429f85430a8a) (w 0x94428380d5060e 0x2e6c1ea44858e5a 0x21f25a2c01107a6 0x217442b8673090a)))) (q (q (q (w 0x190c3e98539021a 0x179c410868b05a2 0x1292242c10d090e 0x121444145e78222) (w 0x51c2308562890b 0x404141468b9202 0xd54128832915f2 0xf42080c67506a6)) (q (w 0x15743618425088e 0x2fbc34584610dde 0x138443b81011816 0x26443a687971052) (w 0x1f4c3ec87db130a 0xbcc403864310ba 0xd4c1aa867104a2 0x1da080c2cf0cea))) (q (q (w 0x1e1a1e8c111008a 0x1d4c2ae89010852 0xe2c1a983551666 0x16c1e884a50c1a) (w 0x1f6c4c589910f2e 0x2b44fa885d0fa6 0x19c433a85070202 0x15dc36a4101859e)) (q (w 0x94423d87790962 0x1cdc3e9867506aa 0xad2230c9f50fa2 0x9ac1788033034e) (w 0xedc050809f001e 0x131c25d84bd0776 0xd3c1e5846110f6 0x2c6433a884f015a))))) (q (q (q (q (w 0x1bfc5c48a9a834f 0x21f40d388770022 0x26443a6879700b6 0x21743e987d90fb6) (w 0xb3c33a867113ea 0x12cc0bf8b4a834f 0x1dd439b87970962 0x1f4c3e887db1322)) (q (w 0x2cc443e864308f6 0x4342438101034e 0x40616784850cea 0x11f43bc837b0961) (w 0x2c2086c0830d36 0x6b42d441a780fe 0x9ac207800e85e3 0x2ccc5cc43b784da))) (q (q (w 0x406080882088c3 0x1a3a242c1911395 0x1412080c0d90202 0xede2bf863b076e) (w 0x13fc25980db16e9 0x1e44288876d0eea 0x1d4c59c89010f26 0xd541a986bd0dea)) (q (w 0x1cc4182468b88f6 0x13fc2ea878103ae 0x145419480d70bf6 0x140a182c25101ee) (w 0x30241ff876f0eea 0xa1c032800301b6 0x250c00f832702f6 0x28cc58c82510d16)))) (q (q (q (w 0x11ec3a987510d9e 0x183435e86f5028e 0x19d41aa83530ce2 0x1b561ff85028d17) (w 0xc1623d83050d15 0x140a080c1011105 0x13fa345c4ff083a 0xc9450446ff81ae)) (q (w 0x186c01947818f0e 0x16a442ec61910af 0x2cc02980929287 0x18ea049c011016a) (w 0x27d613589cb8b0e 0x178e23185e30c51 0x2432080c10110fd 0x23dc4414a0986a2))) (q (q (w 0x10a429841018202 0x292408285628a63 0x245c252410588ce 0x1c642338ba70716) (w 0x23de16687f70e96 0x2e9a37fc5150dfd 0x9b431d491788ce 0x14940308a2695f3)) (q (w 0x40432d868e80c3 0xedc440410181b2 0x1a3e5938a33076f 0x2a84598c3d10a0d) (w 0xdfc1ed83a49673 0x2ce659c887a9697 0xbcc056868f0a7e 0x201c4508acc96af))))))) (q (q (q (q (q (q (w 0x2d5c347853f0cde 0x181c1db468f85e6 0xe2c5d38876876f 0x14425084a509be) (w 0x177433583250506 0x16c59983b71762 0x2d8a450cb4704a2 0x2c94450880709c6)) (q (w 0x22141a9835504a2 0x271c3fb874b0e32 0x2286080868f0ff2 0x2d5e128832717e1) (w 0xca433585dd1761 0x2d5c0bf8287064a 0x138c2508051076e 0xd541288b25100e))) (q (q (w 0x271c4508885059a 0x1a3c3fb87f90e32 0x269459c468f8202 0xa8424283d29143) (w 0x22843fb87250e96 0x15fc43b801108ce 0x213c17588810f32 0x2b416683b70c0e)) (q (w 0x2286302810104a2 0xbc0078baf1539 0x1c403488d101e2 0x1274216838107a2) (w 0x2ea428285070942 0xc943354b39934a 0xa0c5b4cbbb16af 0xb04250805100e2)))) (q (q (q (w 0x1c64403884f09c6 0x22841db8b390fee 0x40412882f30c0a 0x22861668b62876f) (w 0x119c52485310c51 0x137c43d88770a7e 0x16c5a388a10992 0x13d42438251059a)) (q (w 0x5fc3c082868a63 0x128424e80510716 0x1e5c298880709c6 0x1fec3cf8719138e) (w 0xedc33987f70ff2 0xede347810104a2 0x2212298c039060d 0xaac31d43b7876e))) (q (q (w 0xaae2bf864b0b46 0x1e4c3a58397174d 0x2d1c4808b331712 0xe5e29c82cd00b6) (w 0xf4c1d6817f1755 0x119c38d87030e9a 0x1e6443b8011072e 0x18343a9857f0556)) (q (w 0x28cc33888810c0a 0xd541a9887d0a72 0x2e7433a468f859a 0x1e043478b248f03) (w 0x1e06226846e8d1f 0x158c5c481431205 0xaac3cc887708ce 0x183430786071102))))) (q (q (q (q (w 0x2a52155c5390c0a 0x1fdc38c817f16ae 0xe2c3c348a1859a 0x2cce314845907e6) (w 0x1e7c59985dd1141 0x16ac3fc89c70fee 0x23dc43b48a189be 0x23a2450c2511142)) (q (w 0x1e640428877072e 0x2c9442782eb0546 0x2284306860f0556 0x16c5a3887d0032) (w 0x1fec38c87250f2e 0x2b4166868f0fee 0x21606c810104a2 0x2e442bf830510f5))) (q (q (w 0x2c9c51986051102 0x21f440385390ce2 0xaae042848705e6 0xa1a182cadd01a5) (w 0xc14028807116d2 0x1e6400e887708ce 0xe5e27182e102fe 0x2202347c2e10f31)) (q (w 0x2d5c14348a18bbe 0xc142ee805102fe 0x7443b84670c52 0x1c6417083970d1e) (w 0x1692182c4e30a72 0x11ec364857314ea 0x1db42d5893710f6 0x22021cbc5390fee)))) (q (q (q (w 0x181430385a30afe 0x158428886a28d1f 0x33403281410da6 0x2a5402880370652) (w 0x5fc03f8251050a 0xe5c00e887708ce 0xa845a3807f0322 0x2c9442782c10546)) (q (w 0x201c29c84e3060a 0x271c392825110fa 0x1c643fd87970ff2 0x21415584870fee) (w 0x2d1c48040858202 0x1e3a155c2cd00b6 0x21444243058e76 0x2be40074085876e))) (q (q (w 0x168c2d081ab0772 0x1814440857f0b56 0x23c21cbc6711466 0x158643d83b789a6) (w 0xe5e59283970a7e 0x15861cb89a50ac1 0x2de412282d50c5d 0x119c3c987bb1492)) (q (w 0x23de1ca8ba685ab 0x29d638c874b0556 0x19c4306875305aa 0xb562338011059a) (w 0x1ca4480874911ed 0x9145bc8565028a 0xb343c987bb0c5a 0x1d4c53a846700be)))))) (q (q (q (q (q (w 0x119c16a85430cde 0xd541a9887910ee 0xb341288a4285ab 0xe341da456580be) (w 0x1c6c3a68ba707a6 0x4423387470aca 0x183c43c88770d4a 0x269433989810a8a)) (q (w 0xb562b082d50cea 0x1c641c6cb4f10f1 0x94416682d50fee 0x158c082814685ab) (w 0x1f1c60943b588ce 0x1d943b686c9175a 0x21ec23983b50f26 0xb8458386ef0db2))) (q (q (w 0x201c43b86c30d8e 0xd4c1cb860d10f2 0x19c4593834f06aa 0x9441798b190cea) (w 0x1e5c5bc87ee872f 0x26443938b47174a 0x23a45f182a30dde 0x183c160807f0d86)) (q (w 0x2c94566884f097a 0x201c43d897b09ae 0x150c29f825110f2 0x11821cbc3970a8a) (w 0x23a435e8b790dea 0x1586275878a88c3 0x1b66403856585c2 0xeca377cb790de1)))) (q (q (q (w 0xed43bc837b86f6 0x2c1c43d84731826 0x1a9436d86f50e8e 0xed6403860d0d7a) (w 0x18b429282450ddd 0x201c2b088771492 0x119c2b088768ddf 0x2c9417083b50dde)) (q (w 0xd3c1aa835106a6 0x213a1dac80704a2 0x64417086ef966a 0x13ac2d5868f0cae) (w 0x27426b8a588e4f 0xa8c43d884f0e53 0x158c0a08121175a 0x1c9c00e887708ce))) (q (q (w 0x201c306860f08c2 0x21ec239876a88c3 0x213c151807f1262 0x1fdc39282510db2) (w 0x1c9e19283028db3 0x1774378866b023e 0x18b43148b790486 0x21dc2338a490ac6)) (q (w 0x2d1c5d284610db2 0x1db4392871904a2 0x271c3fa872d0fee 0x11863fd87970ff2) (w 0x21ec04e84d701a1 0x5045378121175a 0x119c52485630a4a 0x183c2b0801d10ee))))) (q (q (q (q (w 0x158236cc8070c1a 0xc9452946f1857e 0x6dc2ee866b07aa 0x292431686290372) (w 0x1b64378887708ce 0x118415f82c1109e 0x1c643fa8251076a 0x271c3fb876d0e96)) (q (w 0x201c3fd87970ff2 0x1fc16082a28373 0x135c25e8b25109e 0x6e429f887b12f6) (w 0x1c941288879100e 0x6e616a83970fee 0x12c216ac5ab1341 0x6e4442439788e6))) (q (q (w 0x2164108101010a 0x1572080c32b1325 0x144c0dcca6514b6 0x9142f9862a876b) (w 0x118623e84b087ab 0x21432d869101b1 0x3664d68282810b 0x208a23ec7e50fe9)) (q (w 0x2ff434e46d988ce 0x21443f46f182fe 0x11f623e8674810b 0x23a23a4c4cb0941) (w 0x131c24e476b8556 0x1f1e1d784608f17 0x12423f7c085110d 0x1ad435d48f788ea)))) (q (q (q (w 0x141c1e884a49263 0x1fbe3f78838935b 0x1cfc480817d15a5 0xe0421683a494a7) (w 0x2eb253ac49d14b3 0x1db43cb8a2716b6 0x148c4da4add8eca 0x1d945488bac960f)) (q (w 0x17c432e4a918eda 0x14c34e4b338a4e 0x5fc2f682850b1e 0x6fa5a7c2ab1673) (w 0x17b4009858f17d6 0x2d7c1948a9b1672 0x26443818b4d02fe 0x1f6435a86fb1316))) (q (q (w 0x19043a986c70fa6 0x19c44418b3b0c1a 0xd441aa83cb04a2 0x2e5c441401386a6) (w 0x4c3fb89850d6b 0x19d440a87f68027 0x133447840138026 0xe4424582f4902b)) (q (w 0x15444c8894f174a 0x2d3c47442f58a92 0x37c0af8bca91e3 0x94413f8059037e) (w 0x1b14358890117ce 0xb3c1288473174a 0x23a438386e7169a 0x9fe26c882881bf)))))))) (q (q (q (q (q (q (q (w 0x21f44f886c590f2 0xbcc2a885490722 0xe321c8c05b04a2 0x2d341c8887b150e) (w 0x1f644a78991138e 0x94444186410fa6 0x9fc1c64391859a 0xb3412882f310fa)) (q (w 0xe342a788f0871b 0x25244c086730c1e 0x1f4c3e8898b1322 0xe445e382cd04a2) (w 0x1b1443e438d859a 0x155c179854905ea 0x271c3e9899104a2 0x19043e887370fb2))) (q (q (w 0xe4455a887a8723 0x139c3e98991169a 0x220c40382cf0c82 0x2f5406f4391964a) (w 0x1c0c44188790d8e 0x1f643e8894f0e5a 0x21f413f8bc70fa6 0x94417986070c1e)) (q (w 0x154c1c683910796 0x19ca06fc5490aa2 0xe4406f827f9792 0x27437740df871a) (w 0xefc2d484c10322 0x220443d84e70afe 0x2f1c3e88721100e 0x37c13f86050c0e)))) (q (q (q (w 0x2f1a06fc38d0722 0x2e0c06f86af0fba 0x4e3f780130d1a 0x5d43bc815f037d) (w 0x24c1e9810d095a 0xaac0a484630166 0xb3c128801100b6 0x16cc2d040939322)) (q (w 0x18a42138ba681bf 0x4363378a9b08c6 0x52423184af0165 0x1af447486f50556) (w 0x154408686730c1e 0x16c0088b470aa6 0x1e3422283d282bf 0x118c092876a837f))) (q (q (w 0xeb403f83d30166 0x4426284bb097a 0x1af437a81488167 0x2d602f80b5024a) (w 0x1af436d86f50125 0xd541a9860d0ea6 0x1b8433a8b190ce2 0x1c0c3a687371292)) (q (w 0x1f643e887db10ee 0x37a049c6410fa6 0x134455a40df8afe 0xeb4609814990f6) (w 0x220435e86db01be 0xd541a986050c1a 0x2c643388a33164e 0x201c39b89490cea))))) (q (q (q (q (w 0x220c32080930fa2 0x24e5c1855705e6 0x21dc00881bf0219 0x2cc05a887881bf) (w 0x183c43b815f10f6 0x16c06f89810ce6 0x1d344a486e1168e 0x1f443ed8991138e)) (q (w 0x155c32087d30fb2 0x20a2059cb831106 0x21f443c80b589ba 0x155c179854905ea) (w 0x52440382511322 0x1a8206fcb25100e 0x24041ca849500b2 0x2d443c8473174a))) (q (q (w 0x154c2a488e910fa 0x213a05ac25105e6 0x1242086cb9114d2 0x11d448083950a2e) (w 0x1af447487890aaa 0xa8c55a884e8293 0x21e45d28149025e 0x2d443d84d1021a)) (q (w 0x19cc43b88070c1e 0x25245a380df1302 0x1cb44e387210e6e 0x1f643e8894f1322) (w 0x9442ab86410fa6 0x2e0c04980b31106 0x4e3f780130d1a 0x1e1a049c7f51465)))) (q (q (q (w 0x1d72059c39b0bda 0x19ca05ac4690042 0x1ee431440df8c0e 0x2e0c4bf8b5e821b) (w 0x4e00988851106 0x19ca0a4c39913fd 0x6fe1a9815f8c1e 0x1b0213fc9c70c51)) (q (w 0x2cc34e82ab921e 0x2e94142890100b2 0x2ce0bf8251168e 0x28ca17ac5750d91) (w 0x11a21c6c9ff1362 0x4c41043918eae 0xf4e4a984948027 0x15b2222c17f14e5))) (q (q (w 0x19a43328bbb022e 0xb345da86890ce2 0x2d22231c17f0d12 0x2c9c42787f70582) (w 0xbcc0bf846316b2 0x11441e444638d12 0x20c60744ad870a 0x16c5a3839506ee)) (q (w 0x1b2424a80b1050a 0x9443b286df0e32 0x44239805f059a 0xe641e980b286ef) (w 0x19d4338860d0ea6 0x17c23983770fee 0x21e443d8877059a 0x136c26784e5100e)))))) (q (q (q (q (q (w 0x1fbc442846309d2 0x1a7435840b38026 0x118e366855486ef 0xd121bbc37711d1) (w 0x19a408b84af8432 0x21f228bc56d0cca 0xbcc28b45558a92 0x112c23645178d12)) (q (w 0x44c08b85090ade 0x19a455b8219068a 0x155443d46a18cca 0x133c27286a10d5f) (w 0x221417986890a2e 0x4e00987ef0166 0x1b2a059c6890ad9 0x4c410451792b2))) (q (q (w 0x36c06b80648027 0x1f8c39d84fc80cb 0x147428f8a9a8d43 0x23a43fe81be8d83) (w 0x147c18189010e62 0x29942be84f90a3a 0x153c2a6832b04a2 0x18bc1e781bc8d8b)) (q (w 0xf400f8245073a 0x1a7437d80570332 0x1c0447486c70e7e 0x1e1c38c8251050e) (w 0x5fc2c785770af2 0x109436a403d8f3e 0x1b3c3a881fd00ca 0x1fac4e388e9007a)))) (q (q (q (w 0xa1c3f1873b0e56 0x18c43c3871904a2 0x1e7c0bf858f0aee 0xd5419585eb0fd2) (w 0x1f3c166835306a2 0x2524338860d1466 0x1bc42c7403d8fc6 0xd54474817f0bd6)) (q (w 0x1fa438c879f06a6 0x19c430682510656 0x40401e87e31292 0x1dda01ec32b08fa) (w 0x15c34e40658dc6 0x1e3421087531202 0x163c3c382870c52 0x1e7c38c89c71292))) (q (q (w 0x1fa43f587e3048a 0x5fc2f5865f15aa 0xf4337832b04a2 0x17c407f85b880af) (w 0x197c2be86c50606 0x9444b3872d14ca 0xe447541998656 0xc0c0b085770256)) (q (w 0x1cac2c782870602 0x1fa43f1879f0e32 0x26040bf85eb0cbe 0x155c0cc87f5037e) (w 0x23a20ccc32b04a2 0x6fc4c0812b0de2 0x1cac4a4858f0606 0x1fa43f1879f0e32))))) (q (q (q (q (w 0x9440bf85eb0cbe 0xf402b81990656 0x1ab2009c0130fde 0xec4538403d88e6) (w 0x7e40f140578c1a 0x4c410419982b6 0x7f623a84fe837b 0x1272143c54d0ce1)) (q (w 0x18e4595447d8716 0x69416f81d08d5b 0x1b2e09888e88d8b 0x1604366c583001d) (w 0x1b5609c80a28d9f 0x124a36dc6210d01 0x1de236fc28312a6 0x10fa371c57904a6))) (q (q (w 0x94c364443f8662 0xaac2c646ef8af2 0x1bd620d839c8de3 0x15a2059c1170165) (w 0x86405980290866 0xa02059c6650cd2 0x1e7c38c858f0c66 0x11a452987588503)) (q (w 0x15d415584448e03 0x1cc64c587b88557 0x1d4e2b9847d0b19 0x25f419082391611) (w 0x18a44a286408ed7 0xc7410583228eef 0x1f7610683208f13 0x142a3fec7790e45)))) (q (q (q (w 0x11d45b6482981ce 0x254e21a802891e3 0x19a4332833d067e 0xd041a1802892fb) (w 0x26c6039829292ff 0x1282529c181143d 0x4dc33f4a65898a 0x4ec1b54a69829e)) (q (w 0x544099850694e3 0x28fc48489ee94e7 0x1ac43f1490988e6 0xe6c1c988f895ab) (w 0x2cae2d886569613 0xfca59cc5ab0791 0x28fa3c0c3ef0f02 0x28d6239805f146a))) (q (q (w 0xa0a5a4c7e90cbd 0x19242b547cd8f9a 0x1940584b4d8ade 0x2c6174865480cb) (w 0x24b4142863107a5 0xa121e9c17f0732 0x1a5a2adc17f0ab6 0x2c9a5a7c5770af2)) (q (w 0x5fc3ce4b5792ba 0x1de42c4849096b3 0x16264b3865d129e 0x17525afc47b11c5) (w 0x2c0c3394b6383da 0x274432f4b6986ae 0x15e2a8805696db 0x19c25b9c39311d5))))))) (q (q (q (q (q (q (w 0x289a5bac60d0a86 0x28ea5bcc10b020e 0x19ea5c1c4210846 0xd5457f4b898d0a) (w 0x2e3e35887d095ff 0xcd25cbc5730c75 0x12ca39ac6a30e6a 0x15d44714b99811a)) (q (w 0x2e764e886609737 0x19725d4c37507f9 0x35418e4bab8a56 0x14e433a84ff069e) (w 0x12d652084b4975f 0x109432e4a418c86 0x19d25d8c5f50f0e 0x4be1ac82a3025e))) (q (q (w 0x16a25dac4510b51 0x5fc3544bbb835e 0x156e02f855a8d53 0x1da602f876913e1) (w 0x118a4f8c535147d 0x195a231c6751302 0x4d40554bc38b5a 0x2f260f98320978f)) (q (w 0x2f2e0f683630645 0x124a5e6c24106dd 0x19825e7c4750a32 0xcec14b4bd18a32) (w 0x2f5e0448bac97ab 0x11e612d84790ef1 0x9225eec3610d01 0x49433a4be78466)))) (q (q (q (w 0x2f9c0e541258246 0x1b125f5c1a515a2 0x148c51d46c58b5a 0x11ec29a84b297db) (w 0x2fc62a4867497df 0x2fce26d86870ca9 0x16425fac5490965 0x24b25fbc38f0aee)) (q (w 0xf4e0bf83d30c66 0xaf2496c47b17e9 0x14d42584bf58142 0x255c1e94bfd88f6) (w 0x152451943d38732 0x2ffe09c80a492af 0x2d8e2bf861b16c5 0xf4a600c0a1056d))) (q (q (w 0x300e23983d380be 0xa12602c4e51555 0x23e2605c17904a6 0x1992607c17d02ee) (w 0x14fc2ae4c138d0a 0xa5c172818a982b 0x185c2d44c178526 0x10ec3654c198afe)) (q (w 0x306e10481f08d97 0x18fa108c2110491 0x138403b4b8f971e 0x307e2ba8b8e983b) (w 0x1f62610c5490ce1 0x10d41d2427f84fe 0xdce1b984609847 0x3052230c11900ed))))) (q (q (q (q (w 0x2732612c4650a42 0xd4447982a10c0a 0x190448c89fe939b 0x1ab42178602984f) (w 0x240a614c26504c6 0x15742af845d0206 0x17d45084103970e 0x2e1e0d185a288bb)) (q (w 0x238a558cab10bf5 0x3fc59f48e388ea 0x3fe28184fd0252 0x1a7406e825d0ef1) (w 0x1b1c47486eb0d3e 0xe407d822f0d7a 0x7f433a84430252 0x26c206ec77509fa))) (q (q (w 0x12045cf444384c6 0x1bae264849c8d7b 0x6259fc0eb0a0d 0x27da5cfc2e505ce) (w 0x197433085f1065e 0x30b62d6894c9857 0x3a0afc22302bd 0xeca617c26f04e2)) (q (w 0x14fc33884b1088e 0xcdc19c8028888f 0xce62ef85ba866f 0x194a570c33b15c1) (w 0x1cc2504c3185be 0x30d6131863a9867 0x25e261bc1910b49 0x12c31d4c399292)))) (q (q (q (w 0x11ec5b78bf09877 0x30f61c18c2296df 0x163261fc3830749 0x119c1cc86290e62) (w 0x310629189e88e63 0x2792621c5190cb9 0x17942c749e58bd6 0x18fc48c8590988b)) (q (w 0x31263428668988f 0x2aca0a1c1430abd 0x2892559c2950086 0x71c2d94c4b8bbe) (w 0x28720e3c5a90b42 0x103c2824c4d80be 0x10ec2248628989f 0x1cdc4a4863c98a3))) (q (q (w 0x1236224848c8c7b 0x17cc32f82010c55 0x183c1ab86728be7 0x3156234862e98a7) (w 0x124262bc2e10cad 0x198262cc52b072a 0x1a9c3b74c5b8a5a 0x317609684b28d4f)) (q (w 0x14744804c5f8cea 0x17bc4fb4c618a3e 0x58e0b1818a98c7 0x5cc1484c65856a) (w 0x15d4501858f064a 0x1a9c2584c678bca 0x1a9e29f84730a46 0x1efa634c00b00ed)))))) (q (q (q (q (w 0x5cc51247bf849e 0x312e2ba8c4a98d7 0x5662bc81590b1d 0x31b61cc852313c9) (w 0x91a637c24f0549 0x67415a47138e26 0x31ce039829698e3 0x19aa63ac32516d9)) (q (w 0x5940c54c778676 0x31ee23988e698f3 0x31f655080431255 0x31fe02f82c30505) (w 0x1b2a640c32b0f99 0x2b743f646cb9202 0x148c52e4add8fd2 0x321600480769907))) (q (q (w 0x98404e82d90571 0x9a41b082b4990f 0x322e4a78a3a9913 0x323629c85130ab9) (w 0x2ffa647c3511669 0x275c0194bff8092 0x3246310803293af 0x306a36ac0490da9)) (q (w 0x8dc5f24c1b82ca 0xdd61ba86f497cb 0x2dda37ac583165d 0xde45b3437d86fa) (w 0xce62ba8338965f 0x1f7a3f3c6390fcd 0xb0c51a47df8706 0x2d661678b58946b)))) (q (q (q (w 0x6f2042c66d0109 0x19b400941bd84ea 0x294e2f48a528027 0x21251ac24f1469) (w 0x19b40de408584ea 0x156e166855a837b 0x2732009c1b10025 0x1ef432e49cd84ae)) (q (w 0x2dde05084bc96cf 0x2a92649c23f0065 0x1a1c33d4aa586d2 0x325e09e8920992b) (w 0xea264cc23303a5 0x326e1f783f10862 0x19ea33ec61f0cf9 0xd9c33e4c9d8c3a))) (q (w 0x327e08c834c8cfb 0x14120d0c1a10569 0x10ac2374ca18692 0x22ca237c5050896) (w 0x1ef63de889d0a32 0x328e33f8c970cf5 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,2878016373708952977426),(9,810717755874910249),(16,224855228514332),(21,222656339492894),(30,4464535452037144838166),(43,572004986935435337),(45,11363460092572981239833),(48,12544222867120810532893),(50,12654718649889257062408),(66,1008898684031033397),(72,421968579764885573702909716409178833223698),(73,228706942279774),(88,1153058408301404313),(89,1153060609539711192),(90,29017208394613598349262876),(108,14056689230934203318292),(110,567654461237064957555474871973295283519509),(111,210015244607550),(127,57491017589530227767376192838092308498),(128,208915598368821),(129,58488567355925535639224927048329166878),(130,1585320401457192989),(134,228705801437264),(146,210015244001311),(147,1270064574820999191),(151,115463853326510728799469599),(161,12986944728738600050713),(164,195720251088969),(172,195720317820963),(175,210015244132399),(177,94569275646117),(204,1342130966160039973),(208,7010591510958326538409),(211,10330856755609085313032),(220,37782510954696409239478325),(222,92367500042293),(223,210015244214319),(227,9150657041529489113273),(243,1071986469458256035),(254,12765570287955625025562),(264,12685025454),(274,10920972421984172711972),(319,207265324695632),(320,15532644931812305838116),(323,1720444884026613839),(324,11363464596172608708628),(341,481930243662561321),(362,1121527164267323593),(374,9150544428997608276117),(376,1071980969417171119),(378,231454378967090),(386,2892123),(392,120409208348851),(411,112162871140533),(412,199018987479114),(419,138551150198964),(420,14228742341),(429,2877975834164675854366),(441,1540282755446251587),(442,1459212463790161989),(443,124824616492546812467724306),(445,1468227909583437895),(446,445897599628140562),(454,69826169782340),(456,14315105791298295660616),(459,1540282755446382662),(474,37782510954695859483664437),(475,16711868617),(488,98966449619093),(489,25692699261632521009700889),(490,1657393389731422249),(542,1657385693016088624),(543,208915598319661),(545,7859159754946901352601),(546,195720250826793),(547,7748727318113949510539879071154242),(558,1603350193397932105),(560,851279295821291666),(561,945824576950983527901086203934),(567,15034179793),(571,216059739791394),(572,1878054926387961875),(574,14497259589),(578,130857050890279),(581,1531274456545533971),(582,1540292101295194191),(588,12544200348022356746265),(598,117661368910023),(599,1067457028019355804),(602,1697904893777985558),(651,187473309876274),(664,94902964501753398823133203),(682,119855291031639),(685,29319587400939201322360857),(688,136902688047257),(690,136902688039065),(702,208915598368813),(708,15385147558010427162674),(732,29017651170518961221894172),(743,72241988714110318246510746),(753,1657385143193149513),(755,117111142981787),(761,1711570176929808429),(765,139104127639708),(766,16913375466),(767,71939757254703061325463715),(795,1657394487229800489),(798,1860056470931521615),(802,4464526443738177142804),(830,1153061708111470767),(837,12765570287405265166362),(839,127554489933935),(843,213859441066002),(844,3984938119419493122068),(845,216058464321554),(846,26374594578),(847,218257487577106),(848,14056842373115293614154),(849,220457182003228),(850,224855362748446),(851,38388006945224995593953350),(852,563003835665522729),(853,1661881595122647120),(854,71939757146614470708412578),(855,119861129764959),(856,227055728476210),(858,206724830494888),(859,27203708975719462916685852),(860,6287735160944980050885271418634268),(861,217708402933788),(862,218259165700130),(863,222656205258780),(864,314474552341853815147336261676),(865,213860246470686),(866,1121496923871936648),(867,217708537167902),(868,231453774987314),(869,28714976930695593230434332),(870,15235301522),(871,1859730),(872,139103993036956),(874,100065961246871),(875,225328059175747842285173440539),(876,900812290961055784),(877,17114456254),(878,3350807),(879,227806659927713056307292815380),(880,3514649),(881,229253677752355),(882,3186971),(883,3219739),(884,11437553315291949621270),(885,136903627808964),(886,1076477972109123778),(887,231452701007907),(888,486442641329258546),(890,130855172694179),(891,3252517),(893,3252519),(895,104575662488404121520398365),(896,59152836550375828698353982977071194140),(897,3481897),(898,3186987),(899,3219755),(905,1841999188716781608),(907,1053965466630742112),(908,3449141),(911,15975132598552018321428),(912,3383607),(914,3449143),(915,11585406492707991732250),(916,9187446923243293974664),(917,3383611),(918,3416379),(919,520009945263184042463282894520155323465752),(920,4058770138858437386313),(921,3219773),(922,2804179850670448672796),(923,3383639),(924,1071985919098699949),(925,3383643),(927,3219781),(928,3252549),(930,3252551),(932,118211795427476),(933,3449161),(934,3481929),(935,3187019),(936,3219787),(937,1603406276410908780),(943,3514715),(945,544986138151632969),(946,3449173),(948,227807264501303328064137478169),(949,586854307718535750471763902618),(950,3449175),(952,1724930340168548422),(954,3416411),(955,544996035299770424),(956,229254751731762),(957,3219805),(959,8670987648569087393987),(960,70125962651883197200629896),(961,13020618931),(962,4464364296557258154004),(963,1603340845535633449),(964,855786745484386458),(965,118211795820740),(966,210015244394575),(970,3023201),(971,3514721),(972,136903493492920),(974,544994935116857380),(975,3449189),(976,2924885),(979,3383659),(980,3416427),(982,3481963),(983,3187055),(985,6789217068525479542932),(990,1008926177526521949),(991,11437373172956055117849),(993,12654745688531666354198),(994,959367887847751827),(995,1540282755446284355),(996,9298230999068712730826),(997,923340188796805266),(998,37782916629923850497703956),(999,562982392772861993),(1002,3088737),(1003,119855156830301),(1006,8744603470484557111450),(1007,9298230999067840258243),(1008,15168086163),(1010,27985420348),(1011,71939757218683061540380835),(1015,1144037462735388731),(1016,4685968450060233957431),(1017,762626076965977563893521104937),(1022,170980635459634),(1034,15101255881),(1044,120410080764061),(1056,140754200207561),(1067,131407411789982),(1070,16040943774),(1077,104575551794423932041486355),(1104,1917037),(1117,111613786210450),(1128,112161730027669),(1129,98964167139383),(1130,100067638714425),(1131,6936795524714514554937),(1132,972894630655205529),(1133,6789217068525546659988),(1134,1044943977483493545),(1135,972895730301067417),(1136,1071986469458452675),(1137,4464553468634677575730),(1138,3121509),(1139,563000536661114953),(1140,215509513912350),(1141,2877989338365145890834),(1142,8338914723447854104771),(1143,1008922878186094661),(1144,12544222869319833788441),(1145,1720444884026351671),(1146,15772377295),(1147,1531274456948449348),(1148,2804202360970796040210),(1149,25692477869176789232009237),(1150,1062978719374139562),(1151,2804125800877313556508),(1152,216059135492124),(1153,2878034374362090684444),(1154,563010433809252412),(1155,1139541013624758459),(1156,28413151353713248679927833),(1157,1925298),(1158,93694961032856553415655449),(1159,3481957),(1160,14698373267),(1161,140203705983135),(1162,8264952076524132671509),(1163,12101501001654058950681),(1164,3088741),(1165,195726290993188),(1166,140201558532283),(1167,140754468577483),(1168,131404995747998),(1169,1630371791967707210),(1170,136902486597795),(1171,199018987479082),(1172,1071985917487964323),(1173,136903627808918),(1174,1540300897656692758),(1175,130857454584003),(1176,145690391314460),(1177,1121496924677259414),(1178,20737630264),(1179,118211795820694),(1180,179775386009630),(1181,1044959372793946278),(1182,38387453335714659312222246),(1183,3137879),(1184,27649843256),(1185,1058470170534920350),(1186,3088753),(1187,23958855736),(1188,3383679),(1189,4686017981958144327735),(1190,1121523865061073065),(1191,3416405),(1192,544986138151632964),(1193,130305349746844),(1194,227806659927695040259314450457),(1195,1720444883825287255),(1196,3514709),(1197,100617462030486),(1198,25703686200),(1199,22885113912),(1200,1720444883154198590),(1201,1153058408234655928),(1202,1121523864994226360),(1203,3416445),(1204,3121529),(1205,14430003350),(1206,227057674862686),(1207,169883070218334),(1208,118761551667395),(1209,1121500773102297238),(1210,210563859578928),(1211,1139515171880214682),(1212,210015244501071),(1213,136903627563161),(1214,140754468511931),(1215,139101912670389),(1216,210015244378174),(1217,1121515067961417897),(1218,3449209),(1219,118761551667401),(1220,118210990121110),(1221,3416421),(1222,1607829052335882248),(1223,572023680512278584),(1224,3416373),(1225,25502392380),(1226,118208372850834),(1227,1153058408301519029),(1228,12987070831177568575520),(1229,29622150960302523693850649),(1230,113262516822174),(1231,69827109437502),(1232,1071984269831364809),(1233,17181958351),(1234,1720444883154165822),(1235,1148521271623344282),(1236,1071984269831102633),(1237,3121493),(1238,986405429537308824),(1239,1144019321196175518),(1240,7859159753297432559769),(1241,1121523865061089461),(1242,25502392412),(1243,2892117),(1244,1585320401457192992),(1245,94905288805022433649508378),(1246,3137917),(1247,130857656189126),(1248,1153058408301502617),(1249,130857454813223),(1250,130857453772839),(1251,3481969),(1252,14093884482798926389303),(1253,15772041379),(1254,945879890103870767649855569975),(1255,69827109306430),(1256,3121273),(1257,544982289659494420),(1258,2924665),(1259,8781695138457600770206),(1260,8560118013149794607240),(1261,819753549076562071),(1262,38388006954229444257472567),(1263,264946674236744959268122492955),(1264,3984938123268387938377),(1265,68727597793372),(1266,68726054158404),(1267,1697907642758479892),(1268,208915598762076),(1269,229256563875932),(1270,1603340847549161545),(1271,12544200348022960726041),(1272,103366736655276494440292377),(1273,8389599324),(1274,15772082339),(1275,213310356422684),(1276,1071980969618620585),(1277,11437260579666835972118),(1278,12617964804669589348377),(1279,23891632196),(1280,8338806625510851248274),(1281,208915598762044),(1282,828761849185206293),(1283,195720251088973),(1284,767561210961707746907247755289),(1285,14295400517),(1286,1711436585126076501),(1287,1751948089373245458),(1288,1603340847549096009),(1289,1657385143260422217),(1290,1121499673590669476),(1291,1720444884026662999),(1292,1720444883825336407),(1293,486442641329111076),(1294,3984938119419493163028),(1295,195720318378020),(1296,1071980969417171107),(1297,4464553466435654320178),(1298,66527702040612),(1299,1531274456680013844),(1300,1153058409375244457),(1301,544989436686442532),(1302,9187302805307043135638),(1303,210019539738718),(1304,8560226109437798056007),(1305,210015244607582),(1306,28412966877251568434323481),(1307,12986944727639021772880),(1308,12986944727639021772873),(1309,1531274456680013892),(1310,1531277205727518793),(1311,12617996332616565317657),(1312,4464503924089967542294),(1313,11363446580124630458388),(1314,130857723322570),(1315,3137847),(1316,1585320401457348681),(1317,93090424309049696622772249),(1318,544988887534764105),(1319,195728975347780),(1320,1720444883825025079),(1321,195720250826797),(1322,1153058408234393753),(1323,881506398395621404264207106084),(1324,13624737989),(1325,3121505),(1326,563016481123303480),(1327,4686036005156035477596),(1328,65289853400927223680278664),(1329,68727597662264),(1330,123709488275604),(1331,71335294344902343942168755),(1332,1153061703145193624),(1333,4685896365526550503446),(1334,15168102581),(1335,2877899259225504448536),(1336,860289795624386715),(1337,123160000471196),(1338,118761551651016),(1339,572015983058468937),(1340,1071984269830987939),(1341,1153061706165313710),(1342,1477234009796321350),(1343,17181958379),(1344,968381134483472536),(1345,837767947586076827),(1346,202318529019984),(1347,14430150857),(1348,188574767890526),(1349,15168135351),(1350,563010433809350736),(1351,140204713124078),(1352,127242910916704578211946521),(1353,195719646781476),(1354,11363464597822077575204),(1355,23576045938027306682605586),(1356,1148556460089524448),(1357,38386272807148185243189276),(1358,128656686538949),(1359,140754602803387),(1360,136903627808916),(1361,102266795630643),(1362,140201558532279),(1363,112162871017627),(1364,1531274456948449353),(1365,140754200232137),(1366,14698406047),(1367,120410349232302),(1368,1153060608734486709),(1369,64079857656643871470452887),(1370,118761685704857),(1371,112712626946228),(1372,12617996332616565530703),(1373,106398090135930782821769248),(1374,1076488965346123938),(1375,1076469725167837367),(1376,1720444882482815007),(1377,1121514519010992287),(1378,9445872488058130366619),(1379,17181941979),(1380,15906717853),(1381,104465886896278),(1382,1720475121737383995),(1383,11585127268431583174682),(1384,855785096552530089),(1385,107606351922296704683540516),(1386,209463542431794),(1387,981901272838471763),(1388,8670987641972017627331),(1389,199023081144427),(1390,115153763410032676890648601),(1391,118761685852355),(1392,1139515171880214698),(1393,17114685630),(1394,563016481123041336),(1395,210564866211900),(1396,1711436585126076507),(1397,12080996517),(1398,116560313409685),(1399,1153058407294771353),(1400,128657088421972),(1401,1711436585058967643),(1402,1540282755714834502),(1403,1540300897656692806),(1404,15168102547),(1405,130857655910566),(1406,130857655648327),(1407,1720444883153936415),(1408,1720444883153903647),(1409,11437481256048577101871),(1410,1711436584051974173),(1411,208915598680149),(1412,3136257265096450080786),(1413,8670825501939333480621),(1414,65289410679062857581273236),(1415,1071980970558218406),(1416,855786745887121577),(1417,140754200109209),(1418,15772180658),(1419,15772065955),(1420,1720444882952609847),(1421,195720318378052),(1422,13135225823437870047300),(1423,14094366414690983854139),(1424,1144042956669296749),(1425,1720475121737252923),(1426,100064081469499),(1427,1720477324451766366),(1428,115459278781731209726378008),(1429,1121515067961442473),(1430,1878217104151691282),(1431,337809559236395026),(1432,120408604082325),(1433,208915598680141),(1434,11437260581316170539046),(1435,1144037465285902431),(1436,9187528005082104258754),(1437,98967321780281),(1438,1540282755714834454),(1439,14698143891),(1440,445899247150415890),(1441,1531273906789957709),(1442,812187196398708364145649328153),(1443,11363460092572981370921),(1444,230905831325756),(1445,128106796474565),(1446,1121524415421087904),(1447,26106159122),(1448,1765429197884588056),(1449,1153058408301519001),(1450,1153058408100192409),(1451,6863008520379243937848),(1452,544994935116832809),(1453,106389051217826611212771349),(1454,1531274456545771597),(1455,4464553468634811793458),(1456,228706942304350),(1457,129758144192687),(1458,1878054926186668085),(1459,14020507397294648033377),(1460,115463853326510728799469615),(1461,2804103275731411501080),(1462,68727597793340),(1463,4685914397519326462002),(1464,38387010757986372278476850),(1465,25692551669660033990508562),(1466,210015244525647),(1467,118761685704863),(1468,1531271707766530077),(1469,1153058409375260825),(1470,1589821251701588036),(1471,1270046982970499095),(1472,1053952271081807953),(1473,1531271707766693965),(1474,7932955736791659724953),(1475,1071984269831037097),(1476,140204713033953),(1477,118211795779737),(1478,178675874381854),(1479,66527030820914),(1480,118211795673241),(1481,1153058409375523029),(1482,1720444882952609823),(1483,1458275),(1484,12617996332616565317663),(1485,544994384287301682),(1486,68727597662268),(1487,136901614280841),(1488,14227824723),(1489,213860716535842),(1490,11363577187812761837597),(1491,12101424440460393652249),(1492,12175256455500821782597),(1493,1711436585125978189),(1494,1540282755446382614),(1495,63477654977974575030106340879084773458),(1496,14021128846211247677481),(1497,11274723365),(1498,1071980970021314726),(1499,128657222557782),(1500,15704514671),(1501,71939425087204546068152482),(1502,140754200223945),(1503,140754200223816),(1504,1603340846676647972),(1505,136903694680233),(1506,1873550777609060425),(1507,963870386621178002),(1508,579412764798963876194101248154),(1509,9408897926320587399322),(1510,1144045709810909342),(1511,1531292598890307604),(1512,1711436583985127484),(1513,164712784203381060304669810682378391371804),(1514,9334894773945100435604),(1515,12617996332616766644249),(1516,118210856075422),(1517,118210990366873),(1518,140203705983159),(1519,1144031961552691283),(1520,14497275927),(1521,125736255201669285199405106),(1522,102266125508775),(1523,12819243180),(1524,12618144956902162472982),(1525,55617340012339222747054216),(1526,12544348973408069525572),(1527,1540284404982276118),(1528,1720444882751512638),(1529,1148554809278374072),(1530,7932955736241568268447),(1531,195717969240100),(1532,90069069184355891866329122),(1533,155585995964444),(1534,1540284404982276166),(1535,117658147291287),(1536,7932955736791659724959),(1537,26297272851904277854363673),(1538,140754200305865),(1539,1765480880367058974),(1540,1540282755445858323),(1541,1387139475112747028),(1542,1540282755445907475),(1543,2804202359321729925138),(1544,196271215050812),(1545,140204713017569),(1546,12987079838376689066064),(1547,75262569062031781549850772),(1548,140203504746662),(1549,102266259726501),(1550,65592084932391524614971538),(1551,66527634800690),(1552,1720444884026613847),(1553,130305551278274),(1554,12987079838376353505357),(1555,66527634686008),(1556,623993719630913865353629384876),(1557,14316384837782664077356),(1558,136903694655657),(1559,13020651699),(1560,1153058409375260841),(1561,118761551470745),(1562,15168135349),(1563,127558517047335),(1564,227057674731599),(1565,15167840403),(1566,130307363242181),(1567,124808261599429),(1568,1711436585058967637),(1569,1711436585126027349),(1570,1603350194002083876),(1571,66527030706212),(1572,140204712927420),(1573,8121049124),(1574,32644613074284487991795737),(1575,15772377283),(1576,202317388046415),(1577,210015244181551),(1578,911225422667816619547975811120),(1579,1121523865061089433),(1580,12544348966810664149065),(1581,1711436583582269469),(1582,12617996332616565383199),(1583,115465033918152339079446559),(1584,1769983379275210796),(1585,213312571277340),(1586,57430765657770610801311909),(1587,114861087773932101982724203),(1588,878300893853974677),(1589,90717830348898),(1590,563003836001329225),(1591,11437233557519181594646),(1592,7010591510958326489251),(1593,7859159751647963676825),(1594,103912238424172),(1595,139104060137653),(1596,94569476980901),(1597,563000536795357257),(1598,136903627808915),(1599,93090424327065194845323289),(1600,37782916625420250870333460),(1601,4612231013362437890104),(1602,810737553594581141),(1603,968374537346662553),(1604,1148520721666203814),(1605,1878051627987542084),(1606,12987079853770187432016),(1607,11437553315291949621286),(1608,140203772985502),(1609,131405465313438),(1610,140204444598497),(1611,131404995747991),(1612,70124745022643199228035208),(1613,70125667485961969869537416),(1614,140754603040975),(1615,1135011022027194517),(1616,14698578117),(1617,140754602746007)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451806,get4 s2451806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdaa652c04901e1 0x1fcc40e4ca7827a 0x32a60bf881e8fe7 0x11cc56acad50cb9) (w 0x20dc12b88349957 0x32be3118032995b 0xca658c3f51245 0x1fd433b4cb38276)) (q (w 0x133c25d4cb58ef2 0x32e60cf81d0996f 0x32ee0758acb001d 0x279465ec63111cd) (w 0xd4412b82a8997f 0xd4412b87c29983 0x330e12b8c1e8f87 0x53a1ddc3bb0975))) (q (q (w 0x4e46524cc5822a 0x331e3118680994b 0xf24664c00b0149 0xaf2665c02d0062) (w 0x16bc49d4ccd813e 0x333e2d685a29277 0x7c2558cab10cc9 0x8ec0f84cd18472)) (q (w 0xe92669c5d90ba6 0x335625084a509b2 0x24bc66bc23f035d 0x168a66cc6390b4a) (w 0x325e15c85a5192e 0x6266dc5fb0ba9 0x16ac1f683eb09d6 0x86410b829887db)))) (q (q (q (w 0x337e4ae8bf099bb 0xa5a670c4350949 0x16040074ce3842e 0x31162ba8c4499cb) (w 0x1cd2673c3bd0b4d 0xbb414b4ce9840e 0xfdc48142ed8522 0x33b619e802899d7)) (q (w 0x31846154cef867e 0x26042a786c311d2 0x1f4c4b3857d0cea 0x31863e88949037e) (w 0x15f436086c31855 0x183414346c186aa 0x25240df8c610d82 0xa1e3e987d112ce))) (q (q (w 0x1ea436482f70b79 0x284a17bc7f70fea 0x1bb42d246c18bba 0xd9c66346ed8b46) (w 0x7d610581f498c3 0x143c1cc8b7d146d 0x201c165884e96fb 0x137c16f86568597)) (q (w 0xcf45854cf18b62 0x33ce26484ba9617 0x141407384070051 0x4644a94cf58a0e) (w 0x19124a9caa10dd6 0xae2322c4750a1e 0x12d431f4cf7834a 0x159c33d44b588e6))))) (q (q (q (q (w 0x33c065810f02a2 0x32be3108cae99f3 0x2ba267dc4dd0941 0x11b42b54cfd92ce) (w 0x68267fc025022a 0x922680c26105ae 0x340e0e981d1041e 0x2c3a682c117029d)) (q (w 0x6ac2c180330c42 0x98416b8ad0961f 0x334e2078cd29a0f 0x3426050859f0985) (w 0x16a237bc6f70d75 0x27c2614d0b8d9e 0x343e04f86ce9a1b 0xca688c3c50b51))) (q (q (w 0xf1c689c35d06be 0x2fd61b48bf49a2b 0x3a657c0a1195d 0x26415d4d17878a) (w 0x339a68dc3691a33 0xf042614ce78c42 0x16bc6734d1d8066 0x16bc1dc88dc9a3f)) (q (w 0x129405d849c9a43 0x348e1b480328177 0x34964d18aa50cfd 0x160468e82b30b51) (w 0x19e45878bd9001e 0x2652587c36706d2 0x2c3c3408caf1596 0x1a042cf8ccc932b)))) (q (q (q (w 0x2f622cfcd0d04da 0x34342cf836706d2 0x167c4ca8d248b3f 0x265611e81ae8b3f) (w 0x30ca36bc0d70dad 0x185c4d04b0f8996 0x97c35849a18afe 0x32e60c28cb89a3b)) (q (w 0x28ec2488475114d 0x24d649a82829a4f 0x142a694c4a500a2 0x98c5ea4d2b953a) (w 0x28962f58a2497ab 0x34b62ef85750de1 0x2ae09c80490155 0x34be09e81390645))) (q (q (w 0x309a698c4230b71 0x211c41a884511a6 0x21e4291887e91a7 0x160c31d4d338cba) (w 0x34de677866a9a6b 0x22fa69ccc4b118d 0x34d269dc8ad0a7e 0x14fc4604d3d84de)) (q (w 0x19d269fc8cf115e 0x3c42844d418fee 0x241d48349004a 0xea669e802f001a) (w 0x350e434847310cd 0x33c068811500f9 0x16a40b5863a9a8b 0x352600683a49a8f)))))) (q (q (q (q (q (w 0x26ea6a5c9ff118d 0x17ac2c649bb84a2 0x12826a5c98b1a96 0x4446a48d4d87ca) (w 0x1414283840101e2 0xea469e802f0012 0x3c608880f08753 0x3526017803106d9)) (q (w 0x211a6a7c257109d 0x8e42ea4d518026 0x18fc4414d538482 0x355e16586409aab) (w 0x35662f585df118d 0xe920f5c1eb02e1 0x161c6a94d4d9a9a 0x2636008898c9ab7))) (q (q (w 0x356c1d48a9d0a09 0xea61d48aad0066 0x356e01280270695 0xe9c1d5800b0f95) (w 0x29407880d2874f 0x352c3e947cb8092 0xe0c31d4d4b8c7e 0x1140784d5d801e)) (q (w 0x230c2ba8c6c81e3 0x22944648897119e 0x358646a88829abf 0x357607783151ab9) (w 0x2eea6b1c0ef001d 0x63410d4bbb8b5a 0x10b41c08d4c9acb 0x4ec6a6c0f10a0a)))) (q (q (q (w 0xa4a6b3cca10a0e 0x309c4384d6985c6 0x1f646aa4d6b90de 0x35be1bf83c89adb) (w 0x35ba6b8c09f001d 0x1b400743db87b6 0x27c1e0800e9ae7 0x131425e84bb0066)) (q (w 0x32a66548836813f 0x14126bac2610529 0x35342834d7794b2 0x35e61c0800e9a9b) (w 0x359c1d48d5d0a0d 0x3576018836a8753 0x350c4348a3f1009 0x35ee2f088aa9acf))) (q (q (w 0x233c41880131091 0x3544417401390e6 0x1b52417c871119a 0x354626184bb09ae) (w 0x14126bdc4731af5 0xca6bcc9111af2 0xc5c2854d7d91ea 0x3606627800e9aff)) (q (w 0x24440074d839222 0x361e1cf800e9b0b 0x18ea378c2570de1 0x15cc2d44d898f06) (w 0x27564ea8b1a9b17 0x16a26c6c0cd05d5 0x1a444cb4d8f834a 0x13e027800e9b23))))) (q (q (q (q (w 0x3a6c9c32b1071 0x365e3f08d95962e 0x297a6ccc7e1001d 0xb646ba4d9b8a7e) (w 0x257e4af8a3a9b3b 0x367e43480891009 0x35d26d0c265001d 0x99c0074da385ae)) (q (w 0x11cc4574da584ca 0x4f40194da79146 0x217c3df88169b53 0x18ea6d5c8af1092) (w 0x36be2bf8dad985e 0x23026d8c1e90bb1 0x9a45e44db38cba 0x292443b4bc986ba))) (q (q (w 0x36de4f488809b6b 0x35346dcc02f1539 0x33a6ddcca10a0a 0x34e06987c5178e) (w 0x2f1e439835110bd 0x3a551caa31959 0x35cc250406b80d6 0x36f6023800e995b)) (q (w 0x79c0074dbf8942 0x79e28388d1008a 0x32826e0c06b0051 0x285c43f4dc39a9a) (w 0x10c0074a1790f6 0x37163f788628087 0x34d26e3c4531539 0x371c2824dc984ca)))) (q (q (q (w 0xb3c4a34dcb8d02 0x32a441b85eb0b26 0x4c3f7882f103e 0x20bc2bf8d96905f) (w 0x36ec1d4838b15c6 0xea42d78d768753 0x66e0cd81708753 0x3532417c61f0065)) (q (w 0xf8c1a4856b0266 0x35dc282850707ca 0x8ec2ec43a98752 0xbbc3d943e38ba6) (w 0x32a66b3884c928f 0x220a6b3c7d11aad 0x18ec15f824d126a 0xf442e6883901a2))) (q (q (w 0x141c0f381330272 0x19ac19283e712fe 0x1440178a9d080e 0xd2452c83e50942) (w 0x79e1d48dc30a0a 0xd2601986f5001d 0x4264e9810912a1 0x20f20c1c6f70305)) (q (w 0x148c44c43a98656 0x17c4e945cd9152 0xea61d488668def 0x18a26ddc0891021) (w 0xa42101c62d0406 0x12826e1c26105ae 0x43c5414dcd80e2 0x2f7e5ef88a49b9f))))))) (q (q (q (q (q (q (w 0x23326e8c1390985 0x148c43348cd9a76 0x3a69dc87310da 0x33142b64dd38092) (w 0x375e65285069bab 0x2c7e58f8a3310dd 0xaf26ecc4dd1865 0xca05cc2b50172)) (q (w 0x364c4314ddb8132 0x19fa6efc6611bbb 0x17344574de18d0e 0x379658b8d729bc7) (w 0x59c3d94de78942 0xb6c6ba81678c76 0x16ac6bb4de984c2 0x37b60de88389bd7))) (q (q (w 0x2a746f7c02f01e1 0x218a6f8c5050a0e 0x37d64438df39bda 0x1eca6fbc1ad0569) (w 0x37ac0f34df99a6a 0x7ae0f5803283cf 0xca6f5c0ed0a11 0x148c44f4dfb96c6)) (q (w 0x37fe2f288809bfb 0xc8a700cd35001d 0x93c1554e0383de 0x7ac0d480329c0b) (w 0x3a0d4c26f0b06 0x141c07781eb9a7a 0x18ea0f3c1e71c0f 0x380a704c00f04e2)))) (q (q (q (w 0xc642ec4e0384de 0x93c160871e9c17 0x5bc31d4e0d8f4a 0x383e11885a882df) (w 0x213c708c2c91041 0x2f5e5eb88069c27 0x252470aca331101 0x2fb64d58bec9c2f)) (q (w 0x33b633583a119d9 0x38662ba86070e61 0x2c6c4404e1b8bbe 0x220270ec7d31316) (w 0x15d44634e1f984e 0x227c60188129c43 0x224441688ab108a 0x2c6c3c3882c9807))) (q (q (w 0x383e11a8e0e9c47 0x388e7118b1b1089 0x23026fecdfd1179 0x231c44a88a31c32) (w 0x216429188529c33 0x23042ad88169c4b 0x389e44a88a31062 0x3862714c7a9124d)) (q (w 0x138c6194e199ab2 0x389e71388489c57 0x79e0f383810a09 0x19c43fa89671b6d) (w 0x38be2d583aa9c5b 0x38c644e84671111 0x2a02592cb25110d 0xca719c4bb09a2))))) (q (q (q (q (w 0x15d44404e359bd6 0x38e620480329c6f 0x13c2204c409001d 0x38ee24e84a500e6) (w 0x280a198c3310cc1 0x307424e4e3d92ce 0xfd42824c1d894a 0x39c20180289c7f)) (q (w 0x1412720c5070a0a 0x148c44744098812 0xe240074e439112 0x391e03a84a49c8b) (w 0x2362724c095001d 0x14ac4fb48d989c2 0x1eb43fc4e4b8a5a 0x393656688628f5b))) (q (q (w 0x2e0645e8b810c51 0x38f2727c06d0949 0x141217bc7f505ee 0x53a658c7a91962) (w 0x319a71ec133021e 0x1632633c98b12ce 0x19822fac39b0bea 0x31e2728c52d16f2)) (q (w 0x136424e4c798412 0x316e1998c5a9ca7 0x1dfa214c4290b19 0x8ac0dd477f8b0a) (w 0x88e11286730446 0x3a112c97f0cd5 0x454250406980d2 0x161c13785fe8457)))) (q (q (q (w 0x395607685068bff 0x334e006858519a5 0x129272bc52310f1 0x396e0888e5994b2) (w 0x239652988e5087d 0x316272ec27d0929 0x127222ec45d0c62 0x9ac6384c59898a)) (q (w 0x21b4128884298e3 0x39862ff800e9cbf 0x1e213ec27d13a5 0x295c3bc4e638012) (w 0x1ac252bc98b1322 0x8e418e4e6584a2 0x39a613783209ccf 0x34765d18d1d0d2d))) (q (q (w 0x2212735c4e11865 0x2b7c6d24e6d8cba 0x45408b829295bf 0x27ee16289fa9cdf) (w 0x19ac6b4806f0bf5 0x1bc0a68b0c9ce3 0xce2273c4e705c6 0x2c361fa87f50f52)) (q (w 0x2d82739c4e10939 0x1c4c3ae4b6196ca 0x1d7659884a08e27 0x19a25b0c47316c1) (w 0x10bc2824b65920e 0x39d6334866512fe 0x3a033c067001d 0x101c2824e77812e)))))) (q (q (q (q (q (w 0x377e6ef88849cf3 0x197a73dc0f10949 0x39fe4318e7d9b26 0x21fa730c3631cc1) (w 0x37f443c8c419882 0x37f44634e819b6e 0x39ee73d85069d07 0x141c252813b01e1)) (q (w 0x35366a68e7a9d0b 0x1f22743c2050e69 0x9046914e89881a 0x23f610488fc9d17) (w 0x3912746c0490a0d 0x10a2722c45508a6 0x8545534429884a 0x3a3e1b38680954f))) (q (q (w 0x19aa6aec02f1ab9 0x288c43d4e919592 0x5cc62588809447 0x1ea419c88809d27) (w 0x104a74bc7d31d2b 0x292c4034e9988a6 0x32aa525c8791072 0x1e9c3db4cab8a46)) (q (w 0x248e49188809d37 0x270274ec1731889 0x13a45a94e9f89d2 0xb9c27180d296a7) (w 0xe6437840d380e6 0x22941cc88968de3 0x3a8e4de8a0c9d43 0x3a96225842b08d9)))) (q (q (q (w 0x1272753ce4f001d 0xe1c2824ea989b6 0x12721c3c2610c76 0x79c24e4eab89be) (w 0x393c6ca4ead8bfa 0x3abe16087ce9b2b 0x19fc33e8c9d1a45 0x32766bb8ea88cfb)) (q (w 0x3374148804700f1 0x946eb4047842e 0x1a245634dd78826 0x39d63448e749d63) (w 0x3ace32a80cb09d9 0x3636759864f1b19 0x2b1a759c5df1089 0x12644034eb58d06))) (q (q (w 0x1fa43b2849990ee 0x3ae617486569d6f 0x44403c4ebb89ae 0x356c5534ebd808a) (w 0x2a9e75e8293052a 0x233c4578d3f16c1 0x32f665e8c6c96c3 0x21ea75fc3f50a19)) (q (w 0x2a9c2834ec19956 0x3b0e1618806954f 0xfaa1e9c2cd07a5 0x194a1f5c3ad08b2) (w 0x35743404ec585b6 0xf8c60d85d89d8f 0x315e2748c569837 0x283a764c8f310b1))))) (q (q (q (q (w 0x177c398447f88fe 0x283e26b86568e63 0x21fc440873110ed 0x3b2e21786008e63) (w 0x3b2c33581130689 0x288e51188829d9b 0x2ea26e7c1331b9d 0x6b45ec4ba98836)) (q (w 0x28862c18a209d9f 0x39824a9c21912a5 0x9446404e618c3e 0x28de2878a369903) (w 0x1daa66cc00d19b1 0x160c6a3476b84c6 0x1f2e09c87ca9a8f 0x2ca719c3c51c65))) (q (q (w 0x154461c40b389b6 0x2df62398b7c9873 0x325267cc0f119f1 0x9b46664ed18c2e) (w 0x2162ab808484db 0x30aa059c6890165 0x178417b4c2b8afa 0x37623a80dc85ef)) (q (w 0x30c2666c99b109d 0x296c5244c318b62 0x2dc612b8b7094b7 0x2c84291824f15a9) (w 0x230c5ef88cf10c2 0x18142ff4b21914a 0x3b4e33a8671069e 0x39842c2840f0bb5)))) (q (q (q (w 0x38d2730c61f03da 0x16c475c4e35881e 0x361276ac4eb1d73 0x3b4701802d1c6a) (w 0x9c40778bca9b0b 0xd946c242719cc2 0xd8433f4bcb8066 0x5160a2855e9b0b)) (q (w 0x2f2a730c78903e5 0x3b5e47a827184e2 0x27ba76cc25b0d3d 0x36433045178a2e) (w 0x2d965b2866481b3 0xd321d5c4350755 0x16c4328434d8432 0x3b7612788009db7))) (q (q (w 0x68276fc5df10b5 0x326a0d0c26906ba 0x22f21f7c3ef0706 0x2c9a447c88f0292) (w 0x1ba44314c9b9292 0x3b8e1738a0e9dc3 0x12fa4e5c26f1395 0x18d41e94ee5812e)) (q (w 0x389c4248831112a 0x156a418c8a3102e 0x201c4108839049e 0x156e43f884f10ee) (w 0x2caa713ce670641 0x8fc2ed4e6789a6 0x9401186029dcf 0x24f6161893c9dd3)))))))) (q (q (q (q (q (q (q (w 0x15a46f584e9029d 0x33bc219891f0ade 0x1a243348665067e 0xb40178e34923f) (w 0x2444701800e9bd7 0x31fa701cdeb01da 0x1a245b24c7f849e 0x3bae04488069c6b)) (q (w 0x19d2776c217031d 0x2f5c4274ae795ce 0xcec3344bd790f6 0x3bc60138cf49ddf) (w 0x3bce2d184550b49 0x3bd622984510b41 0x168277bc00d1af1 0x3b4649c5a51926))) (q (q (w 0x29f44484ef9870a 0x22042ba87309df7 0x181477ec8790e63 0x1b3a780c5a31dff) (w 0x3be46174f039222 0x3be631d85050a0e 0x3c1632b83df03a5 0x213c403853f1469)) (q (w 0x21ec43f88871072 0x16b477c4f0790f2 0x156c43c4f099e06 0x2ac325807d019e) (w 0x3be4131864901ce 0x2a2c31d8ac70a0e 0x1f6784801d1222 0x1f603e85ab1df1)))) (q (q (q (w 0x227a067c7171185 0xee466c455b8c0e 0x1f6781807c8e2f 0x313c00788570bfd) (w 0x1692701c9111c06 0x336277cc5ad0346 0xcc77c801d1b1a 0x29cc07680ab15da)) (q (w 0x18ec283802304c6 0x1a446d68e411516 0xe14282407d80fa 0x1f603e83c90157) (w 0x16942d0823f0c49 0x8fc1dc8dac847f 0x1b3c701807d0b56 0x93c427407d9222))) (q (q (w 0xbc71c850494e7 0x2f044484aed8062 0x1f45768dac9b1b 0x380e6178d3480fb) (w 0x354203ecf0300f9 0x18ec545826f1a2e 0x3c2648885070d9e 0x1a9c463407d80fa)) (q (w 0x3c2e44f88bd1156 0x22ac4638e831b35 0xf0c4764d9b917a 0x3c361de83ec91db) (w 0x324a77dcefb1179 0x141428380ed1176 0x3c3e72a80329177 0x141a788c3991115))))) (q (q (q (q (w 0x19ca789c63b062a 0x1eb62ba85bb0f5a 0x1f278ac2410c49 0x168a03ecf031e26) (w 0x2486649899d1242 0xc82789c0df110d 0x11445104f1783ca 0x15d45904f1988a6)) (q (w 0x1f22590c84b1192 0x3c20780330c36 0x37ae6f58e089e37 0x3bc46f589111e35) (w 0x15aa6f5c07d123e 0x34f46f543d787ae 0x382630388909bd7 0x22ea778c7191495))) (q (q (w 0xc4431d4f1b9222 0x86c1c28e0e8623 0xc640198e410a0a 0xc4431d850701da) (w 0x16b461a818d0bfa 0x37ac488800f1e36 0x36320c6c07d123e 0x34f40c6421b988a)) (q (w 0xc465dc8886831b 0x13941f881c50cad 0x37ae77a85049b1b 0x19cc4434e0f831a) (w 0x3c6e0bf88229c83 0x17f40f388ed1b59 0x1f447a891f1c1e 0xf1c65b407d831a)))) (q (q (q (w 0x247e63d8876831b 0x212c43087bf1031 0x3c0c03e47bf9162 0x383e77887f680fb) (w 0x3bc611b823b0b45 0x8c611a82310b45 0x38ba730ce610645 0x3bec44f4f1d886a)) (q (w 0x195c05f80189df7 0xefc26983ef097e 0x18841e185a0817f 0xd8e1b18cc687df) (w 0xcc0078ca111d9 0x1b3c488807d06c6 0x39bc0a844bf9222 0x12fe69e84be9cdf))) (q (q (w 0x1582782c2e51e09 0x5fc41d4f1f85ce 0x3c860a4821b1046 0x3c8448787eb1881) (w 0x188c37a4c419ab2 0x1bd600680330792 0x176a25fce55097d 0x2f5c43c4f218c36)) (q (w 0x22045dc87ac97af 0x3c7678e81e68f5b 0x69400780ab0b49 0xe146494f238b5a) (w 0x31ec4484f259dea 0x3632793c6071156 0x363677983bd08d6 0x2b42794c6890ca1)))))) (q (q (q (q (q (w 0x3cae0d282df192e 0x3b6a5c3c61b170d 0x90433f4f2d89be 0x30f40f34f2f8cf6) (w 0x296461e85da9e63 0x260a799ca590bae 0x29642854f3589be 0xdac4ce8c989e6f)) (q (w 0x9cc58a4c999aba 0x5426aec00b001a 0x262c3a9422b8456 0x3ce65ff82bc8ea7) (w 0x208279dcdf10941 0x346c0194f3d8f9e 0x166e63086210b36 0x346e71c8f19001d))) (q (q (w 0x3ab278cca491075 0x138c5aa86570d06 0x19244d18a7a96ab 0x3ab60d28d0294f7) (w 0x20e422286d91055 0x141236ccb810c52 0x7dc6b24d1b9a36 0x35961358d3483ef)) (q (w 0x26b43e28387001d 0x35946308a7b1d5a 0x35dc5aa801b093a 0x12743268d24870f) (w 0x36021c3c3871aee 0x35941c3857f15f2 0x1aa62ba86a8870f 0x1b3a53dc4e30939)))) (q (q (q (w 0xfbc45d4b558f8a 0x67c488800f0b02 0xfbe1b185ad1a06 0x339245dc9a3153d) (w 0x34f44d68c350f8a 0xfbe53d801b07de 0x3b1a53dc5810791 0x32c40864a9f8c42)) (q (w 0x21fc43b888108ce 0x1a0c3028d59110a 0x2fcc742867f0d02 0x2ab4340410d87de) (w 0x2fce1c2892e87df 0x21fc658ca1310ed 0x360669e8d789a4b 0x22ea086cd770219))) (q (q (w 0x3392756c10d0c9a 0x3ab424e4ec780da 0x1934742867e9d5b 0x3392086cead021a) (w 0x1b4672c63b1a6a 0x127279fc28b1d5b 0x2eea086cd77021a 0x30642d08d47047a)) (q (w 0x2b8c54f8c4f0792 0x43476b86170afe 0xf14703410d870e 0x375c282438799e6) (w 0x208475788389baf 0x333c4428863109e 0x369456182b1133a 0x15fc30b890b15c6))))) (q (q (q (q (w 0x328c34183871bae 0x24ac67983c7078a 0x361c24e410d821a 0x43426f8d3d1222) (w 0x137c79d8eaa870f 0x36fa1c3c10d070e 0x16842d183b902d6 0xe1c2bf86171216)) (q (w 0x43608684df0b56 0xcc77a85830811 0x141c282891101da 0x23b4787438786c6) (w 0x328e70383630b02 0x1bd40cf86211769 0x328a5dace39001e 0x23b40194ca39aee))) (q (q (w 0x9fc31f4d878b02 0x29ec2d3427f8bbe 0x188c0d185a314f7 0x381e0168d4c9b7f) (w 0x16542cd8a010825 0x3b340178681004e 0x3a142788045018e 0x328c24e84a51a9a)) (q (w 0x141452c8e3b0a0e 0x32cc33f4595821a 0x15d42dd459b9346 0x1ea44e38b811403) (w 0x24126a6c7d30fb2 0x21c442384670656 0x18fc44988bf1196 0x166a423cd591a9a)))) (q (q (q (w 0x328c70385950d2a 0x2b1a2cac507021a 0x3a14340459b8d0a 0x248c19c88c690e3) (w 0x1f4c6aa49058f52 0x248e4388605120a 0xfd452c85950b36 0x16560868ca30a0a)) (q (w 0x1b626a6c6231531 0x1f4c3ec898b138e 0x2cec49a46b58d6a 0x35542ef88c49aab) (w 0x1774759866b064a 0x93413988dd0d6a 0x342c083850c76 0xfbc01384130c0a))) (q (q (w 0x3b340288045005e 0x141c08684a51cf6 0x211a139c50514b2 0x9cc74286810c0a) (w 0x14141fa8a591c76 0x9ce08685951946 0x165633d810d0d29 0x1ad61b58a9f1b7d)) (q (w 0x69401984510b4d 0x1ad634086b506ce 0x2a7c11e83c90b4d 0x2482423c68106d6) (w 0x1a0454f88470b02 0xfd452c8922908f 0x434139859b0a0a 0x3a1457142739946))))))) (q (q (q (q (q (q (w 0x9ce1398ca31aee 0x24440768e3903d5 0x7ae283850506c6 0x18842cc8dd10065) (w 0x29640f58e0710e2 0xe1c13985050a0e 0xfbc6bb8e7a83d7 0x9944d641eb83d6)) (q (w 0xf1400784cb0c76 0x4e436784c3097a 0x141c52c8033167e 0x188c31082730a0a) (w 0x343468d41eb83d6 0x9ce01883c7153e 0x12ba1c3ce9b0c51 0x43444144af9592))) (q (q (w 0x21c62f58e7c8b33 0x127a0e6c5af0399 0x2adc335449f89c2 0x328e2e088aa9247) (w 0x31aa68dc3b90711 0x338a635c297172e 0x18ea671c22512fe 0x2a0c6714d559b42)) (q (w 0x2a0e1128ac90c02 0x371c6d0c4511a8d 0x7ac60e8d79153a 0x141c07385051222) (w 0x37461b18032983b 0x381e2c185811d4d 0x307660e82630c76 0x35e420984531b41)))) (q (q (q (w 0x30741d1839f0a0a 0x39cc4d64c1d83d6 0x9443934da183d6 0x388c2ee8eb30cd6) (w 0x35ac3e9898b0e5a 0xd3c0d28b3b0c86 0x4342d38dcb153e 0xf6428380d50716)) (q (w 0x30746f884a107ca 0x141454e8dc703d6 0x15cc6a543d99b42 0x17f40f3838b0b42) (w 0x2a7422883d91b8e 0x43444185051b42 0x1ea4500888087b3 0x19ac2ee86430fa6))) (q (q (w 0x1814130828d0596 0x236436786810c76 0x12940f58e851c9e 0xf6460e850507ea) (w 0x4ec75f890487cb 0x1a546ab867f0fa6 0xcc30281eb11b2 0x35341ec85950c42)) (q (w 0xaf22cac10d07ca 0x16742838dd71966 0x2a646a686210b02 0x1c9e130863b021a) (w 0xf6460e83e50b2a 0x14146dc8a8287cb 0xca2cacdf10a0e 0x1b3c6aa48d9953e))))) (q (q (q (q (w 0x236628688d901d6 0xe7c46c8a9f1539 0x7ac1d185951a9a 0xe8c2ca8727021a) (w 0xf9460e83d903d6 0x394c0f5410d8b32 0x30c25043d9821a 0x15ac1f8810f029e)) (q (w 0x79c017846b08a2 0x14142fe83d9153a 0x43426c85070b36 0x320443140c383d6) (w 0x313c6ca8da0821b 0x27d4007410f8186 0x24845a5834883cf 0x15fc30b88f5155a))) (q (q (w 0xe8c1cf80c315c6 0x2212087c10f03d6 0x13448541eb8bd6 0x30e08780c30a0e) (w 0x2482087c1a519cd 0xb40188ae30afe 0xf66447889c8693 0xf9633484af0cc9)) (q (w 0x21e2257c5751cc9 0x16b46df45958186 0x166e2ba899a8b33 0x1c9e4318e651071) (w 0x223e62584451d0d 0x23662bf85ad170d 0x16a2500cd8b0ef1 0x23a2055c5810156)))) (q (q (q (w 0x150429e808b165a 0x28041d684b1096a 0x18fc3e987d10e6e 0x218c441884f04ae) (w 0x8f42ca847310fe 0x331c1b1862306ce 0x15045cc44b5843a 0x280625a887a8a83)) (q (w 0x262c541c14910ed 0x3bec54cc63f0fa6 0x21e431f87d90e9a 0x375c26183ad077e) (w 0x331c311823d0156 0x28041b180310186 0x21b453e88649403 0x29f443b4b2d90ce))) (q (q (w 0x1d3443c8a7d90fe 0x18fc5c3c7d91697 0x16a41d6887b077e 0x30c663857f047a) (w 0x220c500861f096a 0x20c46208880896b 0x13467c87b310f2 0x211c007801d0c96)) (q (w 0x2a3c1b386f50b32 0xc43118cc70cf6 0x20122ccc02d01e2 0x1fa478f876d13fa) (w 0x213456a8e811546 0x350c43488731a76 0x213c12b8ec08deb 0x1bd443c8847910a)))))) (q (q (q (q (q (w 0x169c2b983ad10fe 0x141c2cc85ab1242 0x2a3c6ac83671bae 0x8f401684bf0156) (w 0x30c25a8623198e 0x2ce460c45998062 0x2ac01885990692 0x12d43118cc7047a)) (q (w 0x2cb44dd88388b33 0x1fa43f1874b0e56 0x32643d988311d02 0x248400d86390b06) (w 0xeb432484d70c9a 0x130c25e80d501e2 0xd3c0188dd70a0e 0x2ac33d8a8f06ce))) (q (q (w 0x188c25f8cc7047a 0x166406183b7005a 0x8c65240ab896a 0x10bc30184bd0a0e) (w 0xd246a985db0c92 0x19ec2cc80ab0afe 0x331c3118239151e 0x2ae06184b5097e)) (q (w 0x1a04310823d9e1e 0x12d65768e008693 0xd9407783150066 0xe561ca890281df) (w 0x2ac1a480ef0a0d 0xd26541888081df 0xe644e945999316 0x160c0cf8ef28deb)))) (q (q (q (w 0x20c613784088e57 0x330a13fc60904fd 0x21ec427886308e6 0x3bc4ddc8791102) (w 0x72a500c8830186 0xb5c55980b70422 0x256c0d28da31b86 0x69468f40b784c2)) (q (w 0x1746ce88068423 0x303c2928a2700a2 0x97c05b83931042 0x1de439389ff140e) (w 0x1f4c3e8898b129e 0x15d4625863f02e6 0x2204431887908e6 0x30c055887b10fe))) (q (q (w 0x2de4418a0101de 0x1412077c20903e5 0x1a041b482110d6a 0x8462c187b28413) (w 0x149642d825710dd 0x1ad605589131af9 0x2ac35a861d1795 0x2dcc24a46b5816e)) (q (w 0x20840288193032a 0xe5c2d780cd0a7a 0xeb41e483dd07c2 0x64404588070b52) (w 0x11cc59a82a3121a 0x365c46a40cd84ae 0x2cd406689c28327 0x253c39087370326))))) (q (q (q (q (w 0x218c31f87d30fa2 0x213c2bf811d10fe 0x4dc6538c4f069e 0x1a0405586b506d6) (w 0x2dc30b80b70b2a 0x64e6918ae2819b 0x21ec05b80ab019a 0x6ba05bc0b711ea)) (q (w 0x392c61540cd82d2 0x2dc44141698afa 0x26c74b8d56816f 0xf1428284c307ea) (w 0x2dc34086050066 0xefc39841958156 0x16540ca8dd70986 0x2dc3408605047a))) (q (q (w 0x2b2c1368d16832b 0x6546578d090986 0x2ac05b80330d02 0x6560558033155a) (w 0x365c46a8b870c85 0x4f426183ad077e 0x2b8c2bf8193189e 0x2dc0ca80330186)) (q (w 0x1d3453e41958156 0x25c41884b4835f 0x28a04bc3c70986 0xbc54f80971222) (w 0x2dc0ca83c70986 0x34341598d0a812f 0x18842618097047b 0x65405b86db078e)))) (q (q (q (w 0x2de0178272812f 0x2fd204bc0971105 0x15d43fe41959a12 0x21ec440826d921a) (w 0x38c41c3833884e7 0x25a1c3c731113e 0x324434043dd9d6a 0x114428244b58156)) (q (w 0x2ac6508d870792 0x92c0fb453d8186 0x12fc2d6820883ef 0xd1c0fb42098186) (w 0x39401482091bd2 0x3c4019800f0802 0x30c25f85070a0a 0x19e429e8a210bfa))) (q (q (w 0x361c25f84b506d6 0x25c05583dd1942 0x11bc78640e58186 0x16ac019810f1942) (w 0x12fc055836b01ca 0x39625a80970186 0x2ac0fbc9a30065 0x39405b80328413)) (q (w 0x25c25f80ab0412 0x3961f780b78186 0x82628283f5070d 0x392125c3850791) (w 0x2b521a3c0c31dfe 0x211a1b5c2570aea 0x21fc44088630aea 0xee41f6438790f2))))))))) (q (q (q (q (q (q (q (q (w 0xfb2200c7831a42 0x16ac1dc85811e56 0x375c65d8506896b 0xe1c0178401096a) (w 0x30c25f8ca108de 0xf7404b8d59016e 0x3960728679068e 0xe1a1a3c5ad1451)) (q (w 0x39433f83691ab2 0x2dc1ee80c3097e 0xedc10440e5812e 0x3941f78d590c0a) (w 0xf740618097016e 0x39647a8192816f 0x2b8c0728a710a0d 0x25c25f80ab016e))) (q (q (w 0x307c44040978186 0x2de17a88808157 0x188c74789bb1105 0x1f4a072c0c306c6) (w 0x134443c8d570b32 0x20547198dd7097a 0xb401880970186 0x1f4a072c0e506c6)) (q (w 0x1f4a104c6410fca 0x14141fa863f120a 0x1a140728e8f0c0a 0x3967978883012e) (w 0xbd63bc89c50541 0xf7604b86851109 0x7da1f7caad0cfd 0xfbe1ee83ef01ca)))) (q (q (q (w 0xa9a200c0e51e1d 0x2082237ca41090a 0xd2444789d70b5e 0x280c4f48b790a56) (w 0x10242c1862105e6 0x259c4c5802f1222 0x165432187d3129e 0x121620080e507de)) (q (w 0x16bc0b88bb51afd 0x1a04395819f030a 0x10242c1826f0c42 0x384c072802f1222) (w 0x18845ee848511aa 0x396440887b0802 0x201a200c5f11755 0x27fa204c82105a6))) (q (q (w 0x1a5c6b68393121e 0x5a4055825f04ba 0xfbc061887910c6 0x39443c847313a2) (w 0x396440887b0186 0x21e404b88151531 0x39644080e50186 0x220a1f7caaf0cfd)) (q (w 0x22c5a740e581ca 0x259c390816908de 0x288c32187d30fa2 0x11be43d847304ae) (w 0xaa618381270551 0x123430a8229045a 0x87c154422984ae 0x8a431582470442))))) (q (q (q (q (w 0x1ebc19789010e1a 0x15f4200865f0dca 0x259c396873702d2 0x35b43e987d1138e) (w 0x17ac23982570c7e 0xb2431f87d10e42 0x21ec431887908de 0x185c2da866d09ea)) (q (w 0x2b8c1a788850afe 0x25c072868504e2 0x28aa10fc84f0186 0x8740f1819902c2) (w 0x141c06a8a71060e 0x21e4571834f0b6a 0x15f438288630186 0x1f4c4b3872d02d2))) (q (q (w 0x21e443b82570c7e 0xf74061881510c6 0x87c427809704e2 0xd9c0c940c381ca) (w 0x187c747416195c6 0x3940b080c28327 0x39453f80e511ea 0x95c13940c39106)) (q (w 0xfba072c84f100e 0x25c34389a31e5e 0x30e44380978186 0x48e09181210545) (w 0x334a0b0c6070671 0x11ec4f8421f91fa 0x175421785da8443 0x8a60b686390fce)))) (q (q (q (w 0x1992116c6391b1d 0x1af42dc42718d12 0x9e419987790d76 0x15d44f48a030852) (w 0x31140bc8a5312ce 0x14c14242739316 0x22e2029c2d104aa 0x229a13cc7bd0a1e)) (q (w 0x124a154c47508e6 0xe2213cc2a904f2 0xc1d942c98c72 0x11cc5d684b1152e) (w 0x3b9a197c6a50e8e 0x3bd420943dd97ca 0x15fc2d68f2a87df 0x12162d6865288df))) (q (q (w 0x12d6162824f11c5 0x228a1f0c3e10039 0x1ef445c88c10a1e 0x51628a81448a7b) (w 0x2d3c2cac5ed18c5 0x9be1378f168b33 0x284a2fec5df0c51 0x31f403b461f9142)) (q (w 0xdfc1d280250cf3 0x1bac55084bb0d6b 0x1324543894d0dcb 0x2922382c5ad1d76) (w 0x3cdc43e47278a72 0x1b9626486e48f5f 0x198420f80fd19d1 0x4cc0a8441f8cba)))))) (q (q (q (q (q (w 0x327c18e4133822e 0x35cc14947bd8f12 0x1f9e5928b348fcb 0x22143fec51910f1) (w 0x211e1548ad69063 0xa9a437c3991129 0x218a153cb351b3e 0xaa444c488f964a)) (q (w 0x11cc07242a9908e 0xaa2423c86310f6 0x2f5a44acbdf012e 0x23bc24848a78eda) (w 0x1d2c5d348d5913a 0x23f63eb888491c7 0x217a482c26319c9 0x322c3b749a39c4a))) (q (q (w 0x235623a88d49377 0x30d24e1cc9b0fc5 0x2c546cc49c58afe 0x98c2bf85ff13d3) (w 0x2c9c440834f0c0a 0x12824f8c6750ce2 0xa045a44a0189b6 0xee01d85888503)) (q (w 0x18c13d8b4f0ef1 0x27dc35186d30076 0x12441038107084e 0x253c23a8bd10cba) (w 0x25c43e403b92ce 0x9ee66b85a480c7 0xe6445c853d197d 0x343c79546a39136)))) (q (q (q (w 0x1b4e2d6826112b6 0x1ca45c281371cdd 0x522394c2e704c2 0x26361cc8467131a) (w 0x1e445d387271065 0x12443b3894f0e9a 0x143c23a839908ce 0xe4c06e86709407)) (q (w 0x14e45e240dd8926 0x280c2488819129e 0x11d452a8bbf0732 0x22e2501c3470a1e) (w 0x233a47bc86f11ee 0x336a511c8a50a46 0x304a515c02303d2 0xaaa520cc490432))) (q (q (w 0x2a22538c24f08f6 0x255253ec92d0a92 0xffa4aac50f08ea 0x152407f84b106f2) (w 0x39944a04a8988f6 0x92610982489283 0x130254bc5df1121 0x321c04e81c907c2)) (q (w 0x72677184d70e52 0x216a1f0c5eb15d1 0x1bc440244c18292 0x2aa2378c80b1006) (w 0x143c394ca49136e 0x1dd44a48bae936f 0x143c13187910f1e 0x19341f94aa988ea))))) (q (q (q (q (w 0x1441498b9f0c96 0xfce24884930716 0x1d844a4873b175d 0x2aa42ae845907e6) (w 0x14e423a89b710ee 0x12fc43c887d0a1e 0x1b448243f384c6 0x2412554c4a100db)) (q (w 0xfcc554864d0f8a 0x1a2443f8683110e 0x1b414947c58676 0xfcc13187c505ca) (w 0x1a2443f8683110e 0x119c5be406d8676 0x1f165e18c7887e7 0x2342036c06d1ddd))) (q (q (w 0x241624e84a1086a 0x2022554c2db0525 0xbac32a4aaf8732 0x139476d80ad04ea) (w 0x18c45274ad78d12 0x293e1cc84950cca 0x3ca2576cc7f109d 0x1a245274b25899e)) (q (w 0x1c6c487805f10ee 0xc94576871d12b2 0x1c6e56b86890cd2 0x1c762a4895713e1) (w 0x27c64308c2110a9 0x293e23385131519 0x2a36338822f0ce9 0xca56bcbe50bb5)))) (q (q (q (w 0x43e1b38369021e 0x2fc2576c063110d 0x24b23b8c5490ee2 0x40a49fcbf1127e) (w 0xb645c24103951a 0x222c1e98898965b 0x204a59ac80d104e 0x196259cc5751da2)) (q (w 0xf7c2d3465989ae 0x1dc623d87709693 0x130c25e83bf09e5 0x168c779862489e7) (w 0x1684722823e96e7 0x2b5c60c4b879a2e 0x62a56bc57f0c2e 0x177c3bb4217842e))) (q (q (w 0x2eae1e284ba9733 0x2ba209ac1350235 0x39a25d7c5130d42 0x26ac5e741ef83de) (w 0x38c464649ab9886 0x2ed6452889d1136 0x297a5dfc0651759 0x14e443f4a5f8a72)) (q (w 0x2f2e4f78806978b 0x36d25efc47510f9 0x27be4f7894f0f22 0x20e44278909100d) (w 0x4ec1b74bf590f6 0x223260ec3210636 0x11d445988b918da 0x29a45a64c2b8c62))))))) (q (q (q (q (q (q (w 0x3a2c30e844f1592 0x9c42748b890cfe 0x237646e8cf6969b 0x2f9c1208f050b4d) (w 0x2acc09e818906da 0x9844ad8d07034a 0x176a620cf1f0b62 0x10bc2084c6388a2)) (q (w 0x39f263ec5d50bb6 0xc824dec673137a 0x15e40cb4c8184c6 0x324627286909917) (w 0x16bc16f86530cae 0x1a86350865c9933 0x1bb25a9c68916a5 0x3462376c00d0b06))) (q (q (w 0x34ac24e4c9b85ba 0x238e4718792993f 0xa4a652c5ad1d75 0x34d2037c06f05b2) (w 0x1f0c51f416b82d6 0x16823e1c089058e 0x2abc405427b84f6 0x18fc3ea89b8947f)) (q (w 0x27ae4f587908fab 0x2abe41d81491079 0x21e2653c2e50525 0x3944314bdf97be) (w 0x32be2c08f2481cb 0x21e2659c50710f9 0x32ee403883907a6 0x166a59acb35107d)))) (q (q (q (w 0xf4c428459b88f6 0x20d440e88531006 0x2f605e82ba906b 0x8e4178824b1e41) (w 0xfe467542398afe 0x330e2bf8348997f 0x9841338d1704f5 0x18940178a8099a7)) (q (w 0x335e34188ba9503 0x204c45a88f11089 0x33967618838916b 0x202245ac8b5113d) (w 0x22f2673c8f10292 0x18744174ce98bbe 0x20be45a88bc8c3b 0x28fa45acbcb10f1))) (q (q (w 0x28fe249849100be 0x20825e5c7e91bbd 0x33ae4038839059a 0x2e9a67cc1370ad9) (w 0x12121cac243072a 0x29644d64ba785d2 0xf9c79849ad8a0a 0xb84545865701a2)) (q (w 0x1dc2308e9081a3 0x34604e80d080ef 0x213c0bf8e0d0889 0x1c4076815101a2) (w 0x20843ae850700a2 0x1c1426486eb1542 0x1b441c8ac70d12 0xe2c1c640d19102))))) (q (q (q (q (w 0x221c068887b0a7e 0x2b1c344887f012e 0x138c03b40d19102 0x2444068849d094a) (w 0x2c3450c407780da 0x2204375887b0a0a 0x221c5dc868910fe 0x17f2068cac7012e)) (q (w 0x286423387f9138e 0x2a8426f887b10ee 0x2ee40688df10942 0x25c440888710fe) (w 0x1de03b8ac70d12 0x46410a828f0689 0xb43678f2481a3 0x54622986251d32))) (q (q (w 0xfba1c6c3c5125d 0x5460a88bf30d9a 0x25c1f7c07d1b89 0x1a24325804700ee) (w 0x180456482190cd2 0x25c21781510b5a 0x36946fc404780ee 0x8941a1840300f2)) (q (w 0x192c03b85ad0cd6 0x16b46e280470cca 0x25c138807700fa 0x369469a4453808e) (w 0x11c335807d156e 0x114c0a88403001e 0x236a023c09700ee 0x11c282445385ca)))) (q (q (q (w 0x945648224808f 0x214c2ad87f088c3 0x20ca2fec8a51c62 0x230c40c8897131a) (w 0x1d7621789228d9b 0x1fc603b80971e0d 0x19ac2ee87ad110d 0x69444787f1064a)) (q (w 0x130c6e285ad0b4e 0x104c22885070092 0x2c1fa875d1d32 0x25c03b807d008e) (w 0x2f0a024cac70d12 0x12428247ad85be 0x1fc655689ae8093 0x3a3404b89731266))) (q (q (w 0x232246dc09700fa 0x2142366c8a50d9a 0x181c39844c18982 0x1b3636688791102) (w 0x195c15f884710f1 0x223c36685ab017e 0x2fe04b807700fa 0x19343d98ebd0a0d)) (q (w 0x236c3f08009017e 0x1a24024800b1b4a 0x2fe03b8047158e 0x213a366c0df1101) (w 0x1fd43968863159e 0xc9465347e18d9a 0x141c06a80450fc2 0x236c44780bf110e)))))) (q (q (q (q (q (w 0x11c00580491b4a 0x11e03b809700fa 0x1f478f8ed51b89 0x34b2024c077012e) (w 0x225443082571d42 0x214205fc8c910ea 0x1f8642988591c36 0x219c4368e1b10c9)) (q (w 0x149629287e104ae 0x223c3cd89491e25 0x2bc42fe8866908f 0x22044238a830bfb) (w 0x1dc03e80470092 0x165c57c4847812e 0x724507801d1a8a 0x135c652809d11be))) (q (q (w 0x373c3e541c985c2 0xf923e5cd450a0e 0x25c03e87cb0c92 0x11c02481c905c2) (w 0x211c03b8af90c76 0x14143ae81508393 0x25c03e8af90392 0xae20e4c84700ee)) (q (w 0x1b3c04a82b70fe2 0x25617080970c72 0x25431d82610391 0x11c03b809700fa) (w 0x2be479141c9908e 0x35940e48095003a 0x25c03e8049108e 0xf92024c04700ee)))) (q (q (q (w 0x12434484e91382 0x1dc04b807d008e 0x1263f0885a808f 0x222c4548e1b1155) (w 0x2561328cd280ef 0x21a46f1860713b9 0x21b20e4c8551156 0x72429f80cf1d92)) (q (w 0x34fc32f87e31292 0x369c4cd88ae8393 0x264c710881710be 0x1fd43b689671952) (w 0x35640e48b1f0fee 0x233c511836a8393 0x230c43a889510c2 0x7266ac81c91192))) (q (q (w 0x2a9a132c6911451 0x25c03e804704ce 0x100c0a8426785ca 0x3c282836b812e) (w 0x16b4272801b1972 0x3a3aec2e5185a 0x13b2229cda508a6 0x16b46508d1b170e)) (q (w 0x343ae86cf185a 0x25c1338ebd08a6 0x16b475e845306d6 0x1e4229475d84ce) (w 0x25c0a8836b004a 0x1d7428640798b5a 0x36aa03cc26700f2 0x1fd439289671cfe))))) (q (q (q (q (w 0x221c44786730fee 0x25c03e80a51596 0x3c0cf85a30c0a 0x74a0a8c5ad0d9e) (w 0x12f400d80a305be 0x16b40a884cf1276 0x28e007819f0d9e 0x5462d6819f1e01)) (q (w 0xefc0528acb070d 0x3c5401680a302a2 0x24942d18625046a 0x1f4007872b033e) (w 0x356403c85ad012e 0x145a051c6cf008e 0x201441b8d3b1a86 0x210c655883e82a3))) (q (q (w 0x15d41d481510656 0x2d8442441519ab2 0x54471088a310e6 0x2a8c59081c91b36) (w 0x169449781a50c0a 0x5440e442359ab2 0x386478587ad1546 0xeb41dc8d5f09da)) (q (w 0x1e42d6807d046a 0x25c05186cf1ab2 0x6945404151808e 0x345c1c68ef90b4a) (w 0x72600686cf0b5a 0x142211ac6cf1e45 0xbc4768d8d074e 0x1b3c04b807d0c4a)))) (q (q (q (w 0x3932133c5ad06d6 0x73c15f81731c1e 0xee400d80bf03a6 0x99c77c81a30462) (w 0x2a8c36785ad0c0a 0x54411a807d00f2 0x25c05181c9001a 0xee45dc80be82a3)) (q (w 0x8d40a8807d125e 0x28c04b81c9001a 0x26f443141cf8b5a 0x1e40e78231911e) (w 0xee405f80471ab2 0x72411a85ad125e 0x1f4051800d02a2 0x181c49e41cf812e))) (q (q (w 0x205c42f8bc71092 0x2a8c02381cf118e 0x1b3c667819100f2 0x54449783b9017e) (w 0x72400682350b5a 0x28e04b807d0146 0x21dc2338bb90c51 0x1fac3cf89c707b2)) (q (w 0x22145de8e810fd2 0x356404b8691110e 0x3a3425e40bf808e 0x28e05180bf099e) (w 0x17c2398e370d31 0x201c43b839910f6 0x356403c883910f2 0x8c2051c0a3008e)))))))) (q (q (q (q (q (q (q (w 0x221c6ac88851772 0x1f402380a31932 0x63a03cc079012e 0x28e36289d9041e) (w 0xb7c7338d650036 0xbdc47941518b5a 0x11cc067886d117a 0x1242fe80771956)) (q (w 0x3c9c6cd40498a4a 0x1242ba8e83113e 0x19646af8e191ab2 0x25c03e80470d22) (w 0x1242748bc28093 0x12603c82e90b5a 0x1242428c570d21 0xba42d68047012e))) (q (q (w 0x1e4174856100f2 0x1de1748bc28093 0x2cc4500407989c6 0x63e6f5803280fb) (w 0x63c0178d6f0939 0x2cfc367418f8b42 0x20e42f2810c8393 0x1441e887bd1102)) (q (w 0x7241b78d770946 0x25c442818f0c72 0xafc0238c2d00f2 0x1242d68bc305be) (w 0x30b403c86e4831f 0x68c53d8cce839f 0x1240e7818f0062 0xf44695418f8b5a)))) (q (q (q (w 0xc43488a011d52 0x30b403c8047012e 0x68e02485ad0ca2 0x1a420e4c1c90065) (w 0x169c0e283f108d6 0x3ac64f41c5877a 0x16840cf83b9001e 0x71401981c90b46)) (q (w 0x194404b818f0346 0x1245e180470b5a 0xf446e3850a81d7 0x30b403c8a011d52) (w 0x25c34880eb0092 0x3ae2d68651008e 0x28a0c7cce5109d 0x26b2051c5ad05be))) (q (q (w 0x12403c80eb09be 0x71660885928347 0x3ac26d82650345 0x12402380970b5a) (w 0x68e3488b9281d7 0x128428383a311a1 0x143c4f041c9893a 0x1b3c2cb8ee4839f)) (q (w 0x8d626b8c328463 0x286a132c6830ca1 0x11ec2ba824f02fe 0x1f7c61185d284cf) (w 0xdae2898a5e85ef 0x367217bca5905ed 0x8d4069438780e6 0x1ce456b401d803a))))) (q (q (q (q (w 0x12242c640d38afe 0x18f211ac6310cba 0x90c4ba43a788e6 0x1a445894243837e) (w 0x79e57c81e68753 0x203a1f8ca231185 0x213a229c8110a72 0x11ae4038821058e)) (q (w 0x2ba2053cc3b014d 0x1226442887b17da 0x202440884531491 0x14d445744539032) (w 0x21f2285c8b91182 0x2405245259062 0x2600480f2814b 0x3ca07ac00b01e9))) (q (q (w 0x2c03d40f38016 0xd601a800e8017 0x3a022c045001d 0x134007404b8096) (w 0x1ee074800e809b 0x1e0a007c0e3001d 0x185c52240e39a42 0x169e1308b2c81d3)) (q (w 0x2822037c26100dd 0x185c06945fd84ae 0x189614d87e681a7 0x310213cc48704f1) (w 0xf34248465999e2 0x11b422684ba879b 0x16042c180428d33 0x19f6342867c8d9f)))) (q (q (q (w 0x1b96318863514ad 0xee4a7803b179d 0x19720a1c5450285 0x259c295895f084e) (w 0xd2395c6430fa6 0x5f45e0475d880a 0x38c15e45ef8bde 0x252456047cb834a)) (q (w 0x5e437286e28fc3 0x11b40178dd48dcb 0x1fc60b98a048fcf 0x25e241bcd711255) (w 0x369431d48478aa2 0x2196071846e90bf 0x1a62436c4e318d1 0x313c6f346998862))) (q (q (w 0x29609e80a490e7 0x18ea467c2b51266 0x23461308d651d8e 0xb6c13081ab119d) (w 0x79e2bf81e6919f 0x9ac130801b0145 0x16b4795886518ae 0x546369815091b7)) (q (w 0x301246fc6911555 0x41c5e748ed8d12 0x137425341078e6a 0xb14127812e9223) (w 0x18fc4b48c5a858b 0x249664b82b49247 0x27dc2ca81810b25 0x13141e384ba9267)))))) (q (q (q (q (q (w 0x374c09c80f29277 0x3cc09c800881e7 0x4e62a98c5e81e7 0xea49ec38b188d) (w 0x291c4e4403b8a32 0x25a66b1804e92bf 0x26c24bac51f1609 0x21c259497985b2)) (q (w 0x2b522a5c47b0a96 0x144c23d8baf0b6e 0x26362bf8a8a8b6f 0x2d3a4cdc5ad1351) (w 0x1d942c6849500aa 0x1a1c45d49af8f3e 0x203c02f889a9363 0x349c3d08b1a901f))) (q (q (w 0x15ba2f2c3990bca 0x225407247a194d2 0x1bc24dec34f0cda 0x202459c88130bbe) (w 0x136c44a84e509d2 0x3b444d8866d099e 0x13a415f89bc8de3 0x3b446f084cf09b6)) (q (w 0x9b460149bd9362 0xb0c40d426d966a 0x1bc441a826d058e 0x13a434389bd090a) (w 0x133c26d889509ca 0x3b446f0834f0cda 0x7da136c9b11546 0x1a1c136836706d2)))) (q (q (q (w 0x11ac07241f79bc2 0x14942f2888484db 0x25c43b88791102 0x139476884cf09b6) (w 0x19b444a826c86cf 0x26c476881f7068e 0x136c2748de1069e 0x3b12136c687099e)) (q (w 0xd9c0fb8687169a 0x9046d441f784da 0x378467c803284db 0x7dc34386230c42) (w 0x46418f41f7992a 0x1c645f187f286cf 0x4c43887e912ce 0xafc4318aa3111e))) (q (q (w 0x17965d58dae8027 0x18a42f183570d95 0x25243dc8be31c2a 0x2394199879b1316) (w 0x2ee44408281188a 0x93c41085e502fe 0x213c43b883903d6 0x3aec00982bf110e)) (q (w 0x133c592865718ae 0x4e592888503ee 0x8c42678bab1b59 0x221a0f5c4cf0026) (w 0x7ac6fa428183ee 0x4e00985ad03ee 0x2f040da8be11981 0x6d643c879f0e4a))))) (q (q (q (q (w 0x313c31d8b170095 0x23cc2928bb9097a 0x22143f487f70cba 0x6d45f086e883d7) (w 0x22142f581eb0e4a 0x218c43b8821109e 0x25ec26789c10d12 0x8c40098ee30b5a)) (q (w 0x4c77181f7110e 0x1fc424b41b5899e 0x21dc5ef83991782 0x19743f4879f0eca) (w 0x14942f584bf04c6 0x6d41738879097e 0x4c26789c10d12 0x133c4e08689110a))) (q (q (w 0x133c0098c330026 0x6d61e2885e8027 0x36945328d351ae5 0x6d20f5c4cf1756) (w 0x10c49541b58b2e 0x299435a8cb68463 0x7ae0f580130dd6 0x15722cbc6851175)) (q (w 0x116e29b851108b6 0x2fba198c5130661 0x2aa22f1c53516b6 0x3bdc02245e584c2) (w 0x280475485071a6a 0x17f2311c263097e 0x38ac616880708d6 0x21fc311886309b6)))) (q (q (q (w 0x201a343c84f0a7e 0x1ad615f82e70bfa 0x2241d68c371981 0x195c274880713fa) (w 0x11cc36485730d6a 0x213c12b868710f2 0x14fc43f862310c6 0x18ea343c76d0e4a)) (q (w 0x136c27288791986 0x1e7c34382611366 0x27a2343c53f10fe 0xa2c5dc857f162e) (w 0x136c4d986571c9a 0x1b0c0b488791402 0x1a1c3f487f7037e 0x39d4442862310c6))) (q (q (w 0x14fc2a8855310fe 0x263a145c87b110e 0x26a22a8c60d0a9a 0x11ec5c746238b5e) (w 0x14d429f8aec8d0f 0x1b2e1e887bc8d6b 0x395a378c5af13b1 0x3c7416447f18992)) (q (w 0x369404a840f078a 0x1dfa3f9c57f0c76 0x1dfe78e81e7078a 0x1fc626787f110fd) (w 0x1fa43cf84d307b1 0x133c26487f10cba 0x1d9446a889c9037 0xa0a41ac65d0fd2))))))) (q (q (q (q (q (q (w 0x210c48a832b059a 0x12fc43187f31cbe 0x134c40d88351166 0x20ac26b8811113a) (w 0x1fc432e87e90e32 0xb362f584cf0992 0x40e0a185390205 0x81c08189171065)) (q (w 0x1fa422986610cba 0x1d944a4874d0f22 0x12443b08767129e 0x238c5da410388ea) (w 0x40c4058e31104a 0x50e4b383e08207 0x119c646832b8f22 0xb3443b81031d42))) (q (q (w 0x134c26b84cf0fe2 0x132435141038992 0x134c44684cf0cb6 0xe6458d41038206) (w 0x1a8e4688de8859b 0x29245a2853b1271 0x1d2c3cb88071472 0x21e43f487ed1c56)) (q (w 0x15d40e783e108ce 0x73e3eb887d10ee 0x1d2e4108d59110a 0x16b4304860b10fe) (w 0x1aa441c47d78b56 0x21fc41088fd110a 0x22042d687d70d53 0x1f5c0fb83108faf)))) (q (q (q (w 0x1fc6044892c8faf 0x26bc54d85531a81 0x11cc0b4857d0d86 0x26bc2f789f69023) (w 0x14b440887e90f3e 0xe6463d84730a56 0x1f5c5dc80c29023 0x119c5be88788faf)) (q (w 0x2a3c3eb481b90ee 0x210a3ebc605110e 0x20ac45e885914e2 0x99c41d48339166) (w 0x208c4458a9710a2 0x221a133c88d1122 0x20d63028823951e 0x2084438c4451101))) (q (q (w 0x1f5e5dc87d69167 0x189c54887e91419 0x14fe29f8c150abe 0x189e2c085831ae5) (w 0x220404b81f70d51 0x2ee444382e905ce 0x1aa413288868d53 0x1aa63eb8bb909ae)) (q (w 0x73a41acbb91069 0x221443f88210bc2 0x2a84021819f05d6 0x2204304860b055e) (w 0x20d40fb80970d52 0x18141c685a305aa 0x67e49583110fae 0x67c2c182311541))))) (q (q (q (q (w 0x67e3eb8605071a 0x182c1db874b07b1 0x25c41a88810c12 0xb940cf831103ee) (w 0x1d2c3f58db2839f 0x35641db81cf121e 0x2204304860b05ca 0x20d404b819f0a7a)) (q (w 0x228a0e7c31103ee 0x2304424881711e2 0x25643f5865d1172 0x8c629e87a3121e) (w 0xbae3b287e91cd9 0xbac43c8c2b147d 0x8c41db8aaf0bc3 0x14f435488811ab2))) (q (q (w 0x7dc41a8097033e 0x217a0cfc1cf0622 0x1f5c30281cf871a 0x21e4673880e8c13) (w 0x20e41ec882f021a 0x8c4175818f110a 0x356429e8783185e 0x2fc18886830c76)) (q (w 0x25941c686530c12 0x135c26782d5033e 0x248205fc7d70c0a 0xf1c25e8681027a) (w 0x2fc32b46098b42 0x178205fc19f0fae 0x20ba2f0cd590a7a 0x8c66ac8231155e)))) (q (q (q (w 0x124c0288e9d0529 0xbac31c8c2b11ee 0x231a14ac53d10f2 0xa5444f889118da) (w 0x1784118857307b2 0x1a0c6ac853d05d6 0x133c2698311012e 0x2fc50786530cae)) (q (w 0x2fe3eb819f12ca 0x2fc48787eb1cd9 0x25c341853d1ab2 0x194c32b84cf0622) (w 0x2fe3eb819f12ca 0x18e415a820f17cd 0x266c0d282df13b2 0x304516419f8d8a))) (q (q (w 0x6940cf84ed0c72 0x21ea0cfc7ad1336 0x27ac51c423188f6 0x21fc43b888511fa) (w 0x28e214ac88110fa 0x2cbc25842eb8656 0x1fa412d82590eda 0x14d457485b7175e)) (q (w 0x25c547829484b7 0x226214ac6050622 0xa5443d432b91ce 0xcac4574295817e) (w 0x26ec1cb432b9116 0x2214547831087b3 0xeb425c43118c0a 0x96e23d825a8b6f)))))) (q (q (q (q (q (w 0x21f442788810796 0x2ee40618311052a 0x243c3f58ae88187 0x20e404b844510fa) (w 0x1e6426f82db11be 0x16dc1f645e18cb6 0x28dc2af8459015e 0x1db43cb838b144e)) (q (w 0x1fb440384890eca 0x159435a88790fd2 0x25c43e88fd16ce 0x178444388950cb6) (w 0xc4441080c31102 0x21fc5dc80bf052a 0x2b42057c3110bd6 0x30e08782df01c6))) (q (q (w 0x21f4440825b109d 0xc4443f83cb0bd6 0xa5405780c3012e 0x2be5dc88870fae) (w 0xa0405780bf10f5 0x3c7c00e40af9772 0x21c04188ea803b 0x43e689831a817f)) (q (w 0x128212dc6af0ce1 0x17ec676428180d2 0xa56250849d00e2 0x122613087171b49) (w 0xe2c2ae83eb072d 0x32444d943eb9476 0xa2c5eb45b79d8a 0x16262c487f48517)))) (q (q (q (w 0x279424b80390d39 0x106c1c983fe892f 0x4a44748751092e 0x19c433a8a8d0c1a) (w 0x1f8c4a487e90eca 0x4a627f85eb0cba 0x39343fb876d0515 0x2f5a145c887097e)) (q (w 0x1fdc3b6887b0aaa 0x16dc443828b04b6 0xa2e78f83b70b56 0xa2c20dc90b1771) (w 0xa2e2d58489110e 0xada244c9c31369 0x9fa24bcdf71bb6 0x974358427f88be))) (q (q (w 0x251431745558af2 0x14dc2ae45b78c7e 0x137c595445f88be 0x13f41be83968bc3) (w 0x1abe2bf88da8d53 0x29aa080c9670201 0x77c2e042c38586 0x1c5e76785a28d8b)) (q (w 0xa213bc2770c85 0x57c123474b930e 0x1e8e2bf894282bf 0x279a3ebc39f0945) (w 0x205e31f850f08ea 0x1e0c417c39f0939 0x21264988014906b 0x203a448c52b16b9))))) (q (q (q (w 0x21e43b28a3f08ea 0x364c41c8bcb01b2 0x14f40c78885049a 0x135c431863b1b2e) (w 0x2b8c30489131586 0x2a3c1c682d517b2 0x185c2d081f7012e 0x50c3b740d98afe)) (q (w 0x7dc43f887b0442 0x185c46c899b01b2 0x213c40385ad0afe 0x21f430b857f1336) (w 0x185c5478885012e 0x228c43783d8871b 0x135e29e88af0a16 0x1e4c52483e11119))) (q (q (w 0x1dbc3b688ef12ce 0x22321ecc4b107b2 0x142e47783990a6a 0x142c51d81af0ecd) (w 0x16841d6809707b2 0x19b444a857f0c2e 0x226c1758888835f 0xcac04b81af113a)) (q (w 0x185c2d083ad09ae 0x225404b853d0afe 0x2a3c0fb85610cda 0x15fc4cd80d900f2) (w 0x16b430b82e911b2 0xd9871a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,2878016373708952977426),(4,981874339568910491),(5,954870335467094165),(7,873801142919995547),(9,1121520016703422617),(14,9187437915495692828825),(16,224855228514332),(21,222656339492894),(26,13020446739),(29,1878069770197835800),(30,4464535452037144838166),(33,106663500767381),(34,106663500800149),(35,139104932937947),(36,1121524964774281385),(37,106664641708183),(38,106664641708187),(39,7158138430403755819156),(41,11363739314099469885459),(43,572004986935435337),(45,11363460092572981239833),(48,12544222867120810532893),(49,2089050),(50,12654718649889257062408),(51,873797844385079445),(52,959373384130699413),(53,959373384130732181),(54,139104932552885),(55,846777347407585433),(59,136903694557337),(60,136903493230745),(61,873801142920011931),(62,9187491979034333970584),(66,756674562896650293),(72,421968579764885573702909716409178833223698),(73,228706942279774),(74,8560307181926665838760),(75,2089179),(79,68010010412641923806544030),(81,9187302806406554730632),(82,963875334557728919),(83,1017931175744962711),(85,128650981294130),(87,16712024175),(88,1153058408301404313),(89,139104932864213),(90,29017208394613598349262876),(91,231462901792818),(92,7010587004609114611861),(93,117111142949015),(94,65591236305604590248927385),(95,26297014565956549695709207),(97,9408961001455925780649),(102,819750801170038951),(103,1144042963245850720),(104,103916332425365),(105,1148547111153352890),(108,140204444573865),(110,69293758002594948390446509331403391045),(111,210015244607550),(113,110513200980137),(114,579420622779915885434158694456),(116,140203572158666),(117,136904902926505),(119,1053937981793280162),(120,102265185853589),(121,119857237680279),(122,981891933634019483),(127,57491017589530227767376192838092308498),(128,229256563482677),(129,76775977005981690158710909),(130,1585320401457192989),(131,6896328777757587974243245244186668),(132,544982289659494429),(134,6862751804750760943636),(135,7600905337914900496554),(145,11437233557518980227103),(146,210015244001311),(147,1270064574820999191),(148,57491686993234325089200620112546775115),(151,115463853326510728799469599),(153,123157987205275),(154,6936691930377542099092),(156,14094852773211485650975),(161,229256563794011),(162,12986944728738532925465),(164,195720251088969),(168,1121514516997546136),(172,195720317820963),(175,14094681636423095124008),(176,199020128329802),(177,94569275646117),(179,6789217068525479567508),(180,1747605571018334267),(181,1368227),(183,11946778787),(193,22971509232241996432949276),(198,136904298913999),(199,100067638968377),(201,140203504623791),(202,9408915956112595239071),(204,1342130966160039973),(205,68310876637340193592213667),(207,5050909320893928419454113478533289),(208,842274297670394025),(209,76776087826065967806079189),(211,10330856755609085313032),(212,927844338582708382),(218,128107534672053),(220,37782510954696409239478325),(222,92367500042293),(223,210015244214319),(226,563009331613106212),(227,9150657041529489113273),(228,986407079945773228),(230,7416419876731041923236),(231,1071984269831364789),(243,15772172471),(245,1121520016703529160),(247,1058449279075770522),(250,1053946229137195179),(251,17114800353),(254,12765570287955625025562),(257,202317522141229),(260,68727597400120),(264,8375650571313321672852),(267,130303403532450),(269,107603031922717144818294820),(271,8707921669112951423141),(272,12618009845614806229017),(273,115463336817676664395079716),(274,139104060276917),(276,8781708644858771955875),(277,1008925078082298014),(278,1071965575247716521),(280,14362042451),(282,14021128846213328314451),(284,589330490987877685350905602223),(286,8781618561870101667991),(287,9371999959315774030022),(289,4685968450058824572969),(292,15906250926),(293,963883583579685063),(301,1720494918785294446),(306,1148557009912398040),(307,579421832738834249483612913736),(310,131405465510039),(311,846779545894019226),(312,139104932954337),(313,15385147566257502584885),(315,1693419983901974565),(316,841875397305817555964311281684),(317,8560307172580884021410),(318,36573142359167619555549221),(319,66527634923599),(320,972894630520832153),(323,1697926886896394299),(324,11363464596172608708628),(325,76776087826054971146018984),(330,76473229033234569377570969),(339,767587508751158529750236323878),(340,119861130461267),(341,481930243662561321),(353,38386863026392951834222614),(354,115463853326546462927396895),(356,909835989534924979),(357,100065759666233),(358,1603340848153141321),(362,1121527164267323593),(374,614082641722238621718240624804),(376,1071980969417171119),(378,8458532399486749428206336433643570),(379,76171108344370895294890181),(386,2892123),(392,136904902148207),(405,76170222797058264034623570),(407,56826403581735156210996945932777668632),(408,14020088499305101828141),(411,112162871140533),(412,199018987479114),(419,140754199945385),(420,195728774856789),(422,1135037410910306460),(429,2877975834164675854366),(433,17114292399),(435,7010605014608973611157),(437,4686036005156035502171),(441,1540282755446251587),(442,1459212463790161989),(443,124824616492546812467724306),(445,1468227909583437895),(446,445897599628140562),(451,959367338091905177),(456,14315105791298295660616),(458,446464590070512387798063428206291318964249),(459,1540282755446382662),(467,1860056470931546191),(468,9372081033454781276313),(469,130306356609221),(474,37782510954695859483664437),(475,16711868617),(477,118761685901513),(486,102762089251004096147169351),(488,98966449619093),(489,3136315827835799674905),(490,1657393389731422249),(491,8302007721203085123744),(493,1049456374747553989),(494,71032730740510171787002023),(496,208915598680155),(497,1062978719843958959),(498,1153060608532758708),(501,479174404018094896419204732813829007401045),(502,9187415407944057520296),(503,76775977033004387233333416),(504,9372081019710080008285),(505,436899197473169481),(512,208915598581837),(516,92369178271801),(525,11946418287),(527,114852564963780600281858075),(532,195719647174733),(542,1657385693016088624),(543,208915598319661),(545,7859159754946901352601),(546,195720250826793),(547,7748727318113949510539879071154242),(553,871586562711576482183587266584),(557,1585320401255915597),(558,13135613073079688339529),(559,1585320401323122767),(560,139103925870749),(561,945824576950983527901086203934),(565,100066833662009),(567,1121525512113897641),(571,216059739791394),(572,1878054926387961875),(574,14497259589),(575,213860850753570),(578,140754199969961),(580,6863008520379512373340),(581,1531274456545533971),(582,1540292101295194191),(587,7600914343464887795865),(588,12544686773617027620917),(591,959377234703098004),(598,117661368910023),(599,1860045475479511093),(602,4464553468634677567541),(607,136903896236219),(608,13135135732757382733878),(627,8301940156211544694937),(633,9150593985088196903062),(651,29622077164319029198209049),(658,138553096568925),(664,94902964501753398823133203),(671,7139722655038393952860529289240601),(672,12618009843415447429151),(677,1540281106178498585),(680,572023679237087288),(682,227054654545955),(685,1053958869560975444),(690,136902688039065),(702,208915598368813),(708,14130768960998177652786),(714,26039132188),(715,140204712927419),(716,59930027720722),(717,32342234072452586625490969),(719,17114521783),(723,968378385771700377),(731,66527701893168),(732,29017651170518961221894172),(742,8265105231898758324310),(743,72241988714110318246510746),(752,1121513418694000809),(753,871613154393567495822409670677),(754,1121499673590669460),(755,117111142981787),(759,1603328201487392809),(761,1711570176929808429),(762,1603350193397997645),(765,139104127639708),(766,93696436884974090198638617),(767,1071985916682657955),(782,140203773485214),(783,1657453313115562057),(785,1071980969618497705),(786,11438125272444625674278),(787,124808865423509),(795,1657394487229800489),(798,1860056470931521615),(802,4464548965035050205204),(812,628948803005673078644163387561),(828,75263565330328048379297941),(830,1148557008972816567),(835,544989437089210418),(837,12765570287405265166362),(839,127554489933935),(843,213859441066002),(844,972895731039404229),(845,216058464321554),(846,26374594578),(847,218257487577106),(848,37782916783066031587999818),(849,1121513417486016680),(850,224855362748446),(851,38388006945224995593953350),(852,471007622323589949884429668317641587621906),(853,1661881595122647120),(854,71939757146614470708412578),(855,1121525514932510889),(856,227055728476210),(858,6510338135),(859,27203708975719462916685852),(860,6287735160944980050885271418634268),(861,217708402933788),(862,218259165700130),(863,222656205258780),(864,1657454962383003721),(865,213860246470686),(866,109411771653782902739001379),(867,217708537167902),(868,231453774987314),(869,76169337240741745947508885),(870,210022425419838),(871,15234949269),(872,139103993036956),(873,1121514516997644457),(874,100065961246871),(875,27505866598602031528951835),(876,7464808218182211396388038044926060),(877,17114456254),(878,3350807),(879,227806659927713056307292815380),(880,3514649),(881,229253677752355),(882,1878047777616207907),(883,3219739),(884,11437553315291949621270),(885,136903627808964),(886,1044952774717259939),(887,231452701007907),(888,7416419880579802407048),(890,544982289659535380),(891,4464494916890578559001),(893,3252519),(895,104575662488404121520398365),(896,59152836550375828698353982977071194140),(897,3481897),(898,136903627808937),(899,3219755),(905,1517740015546105896),(907,71939646574252363768848542),(908,3449141),(909,76473745582583980078047257),(910,14094132226960604749911),(911,15975132598552018321428),(912,3383607),(914,3449143),(915,12987079838376689098825),(916,3579091739248268320841),(917,4612231001816760426552),(918,3416379),(919,520009945263184042463282894520155323465752),(920,1053965471529680981),(921,3219773),(922,2804179850670448672796),(923,3383639),(924,1071985919098699949),(925,3383643),(927,3219781),(928,3252549),(930,3252551),(932,118211795427476),(933,972894630990676124),(934,3481929),(935,3187019),(936,3219787),(937,1878125853680509036),(942,1058458625998340115),(943,3514715),(945,544986138151632969),(946,3449173),(948,227807264501303328064137478169),(949,71637488735172821102379162),(950,3449175),(952,572007186294161470),(954,3416411),(955,544996035299770424),(956,229254751731762),(957,3219805),(959,75264303290184433745428663),(960,70125962651883197200629896),(961,13020618931),(962,4464364296557258154004),(963,1603340845535633449),(964,855786745484386458),(965,118211795820740),(966,210015244394575),(970,3023201),(971,3514721),(972,136903493492920),(974,544994935116857380),(975,3449189),(976,9445881507353287950488),(977,129205905178782),(979,3383659),(980,3416427),(982,136903694672041),(983,109964384485466),(985,6789217068525479542932),(990,76169337240741745947525269),(991,767599599042507517036168462398),(993,314465182945350330044173852697),(994,1121515066820485285),(995,1540282755446284355),(996,9298230999068712730826),(997,905327990988415126),(998,37782916629923850497703956),(999,562982392772861993),(1002,544988887534608416),(1003,972894630990864532),(1006,8744603470484557111450),(1007,9298230999067840258243),(1008,1860056470931300383),(1010,64382458077957500022702242),(1011,633893310161402827967684608149),(1015,1144037462735388731),(1016,12618144953603627343897),(1017,75264303227131839737405608),(1022,116556621914203),(1032,172884213773986543203676172196370849275929),(1034,15101255881),(1035,544988887333380116),(1037,954873078675628119),(1041,139104932970622),(1044,120410080764061),(1047,118761551634627),(1048,138552692940891),(1049,579423646275056558123441193047),(1050,972894630990766259),(1051,9187446939738250338466),(1056,140754200207561),(1059,210015244443727),(1060,2804229382568962916361),(1067,131407411789982),(1070,16040943774),(1071,15168192693),(1074,1121525513321898153),(1077,104575551794423932041486355),(1078,75263639117312591165358229),(1080,195728773652521),(1081,1058466323452567733),(1095,139650460467263),(1096,1531292598487629901),(1098,117661972283475),(1104,1917037),(1107,15533122396944147349598),(1113,195728774594613),(1114,12544740816812556042293),(1117,17181958331),(1126,9372063005311704694879),(1127,9187442419645075972248),(1128,117110270763157),(1129,9150639002940380577844),(1131,6936795524714514554937),(1132,136904969674921),(1134,8560181064094803370134),(1136,1071986469458452675),(1139,563000536661114953),(1140,215509513912350),(1142,139104932864201),(1144,12544222869319833788441),(1145,1720444884026351671),(1146,15772377295),(1148,2804202360970796040210),(1149,25692477869176789232009237),(1150,138553095626845),(1151,2804125800877313556508),(1152,216059135492124),(1153,2878034374362090684444),(1154,1067471873238204571),(1155,1139541013624758459),(1156,28413151353713248679927833),(1157,1925298),(1158,93694961032856553415655449),(1160,1013427027301310612),(1161,140203705983135),(1164,3088741),(1165,195726290993188),(1166,140201558532283),(1167,900788651125563477),(1168,1044959372189884574),(1169,563016479579480093),(1170,8560307164884369817766),(1171,199018987479082),(1172,1071985917487964323),(1173,136903627808918),(1174,1540300897656692758),(1175,130857454584003),(1177,14316276724451961643036),(1178,4464382312605236477972),(1179,118211795820694),(1180,179775386009630),(1181,123709488275663),(1182,108310016311332),(1183,572007186294095894),(1184,4464553463685130420277),(1186,3088753),(1187,614073272288864169763793993876),(1188,3383679),(1189,4686017981958144327735),(1190,1121523865061073065),(1191,3416405),(1192,544986138151632964),(1193,1121526613773295805),(1194,240187873819958729394325061657),(1195,1720444883825287255),(1197,100617462030486),(1198,25703686200),(1199,11474446824332170059831),(1200,1720444883154198590),(1201,1153058408234655928),(1202,1121523864994226360),(1203,3416445),(1204,66195846802872544347209876),(1205,14430003350),(1206,227057674862686),(1207,169883070218334),(1208,118761551667395),(1209,1121500773102297238),(1210,1711436583984865309),(1211,1139515171880214682),(1212,7859159752747676745881),(1213,136903627563161),(1214,140754468511931),(1215,139101912670389),(1216,210015244378174),(1217,1121515067961417897),(1218,3449209),(1219,118761551667401),(1220,118210990121110),(1221,3416421),(1222,15772115127),(1223,572023680512278584),(1224,3416373),(1225,25502392380),(1226,860287595661549730),(1227,1153058408301519029),(1228,12987070831177568575520),(1230,113262516822174),(1231,69827109437502),(1232,1148547113166758089),(1233,9298167936026592124982),(1234,1720444883154165822),(1235,1148521271623344282),(1236,1071984269831102633),(1237,563009333156814868),(1238,986405429805744280),(1239,127253794567764561172660249),(1242,25502392412),(1243,436900847009046601),(1244,1585320401457192992),(1247,130857656189126),(1250,15772115125),(1251,3481969),(1252,14093884482798926389303),(1253,15772115107),(1254,945879890103870767649855569975),(1255,69827109306430),(1256,3121273),(1257,544982289659494420),(1258,66527702114372),(1259,8781695138457600770206),(1261,819753549076562071),(1263,264946674236744959268122492955),(1265,68727597793372),(1268,1058470169394167970),(1270,1603340847549161545),(1271,495205335633680028474997645337),(1272,115461787683056913834795062),(1273,8389599324),(1274,15772082339),(1275,213310356422684),(1276,1071980969618620585),(1277,11437526295343385714710),(1279,23891632196),(1281,633902076091107151840499425365),(1283,195720251088973),(1285,14295400517),(1288,1603340847549096009),(1289,1657385143260422217),(1290,1121499673590669476),(1291,1720498217320177774),(1292,1720444883825336407),(1294,3984938119419493163028),(1295,195720318378020),(1296,130855172759715),(1298,68727597711396),(1301,9335124487216131694765),(1303,210019539738718),(1304,8560226109437798056007),(1305,210015244607582),(1306,28412966877251568434323481),(1307,12986944727088997507152),(1309,1531274456680013892),(1310,1531277205727518793),(1312,140204712927405),(1313,11363446580124630458388),(1315,3137847),(1316,1585320401457348681),(1317,93095110340545198871167012),(1318,544988887534764105),(1319,4612181473766536863817),(1320,1720444883825025079),(1321,195720250826797),(1322,1153058408234393753),(1324,13624737989),(1325,1715924790651093065),(1326,563016481123303480),(1328,65289853400927223680278664),(1329,68727597662264),(1330,123709488275604),(1331,71335294344902343942168755),(1334,15168102581),(1335,2877899259225504448536),(1337,12214247475),(1338,118761551651016),(1339,572015983058468937),(1340,1071984269830987939),(1342,572017631923200022),(1343,17181958379),(1345,195726492393557),(1346,202318529019984),(1347,14430150857),(1348,31608786783903552322944493797692688067226759446546),(1349,15168135351),(1350,210015244501039),(1351,140204713124078),(1352,127242910916704578211946521),(1353,195719646781476),(1354,11363464597822077575204),(1355,128656283115592),(1356,109959283826773),(1357,38386272807148185243189276),(1358,128656686538949),(1359,140201625600182),(1360,136903627808916),(1361,102266796671027),(1362,140201558532279),(1368,140754468823221),(1369,64079857656643871470452887),(1370,118761685704857),(1371,112712626946228),(1372,12617996332616565530703),(1373,106398090135930782821769248),(1374,1076488965346123938),(1375,1076469725167837367),(1376,1720444882482815007),(1377,1121514519010992287),(1378,9445872488058130366619),(1379,17181941979),(1380,15906717853),(1381,104465886896278),(1382,1720475121737383995),(1383,11585127268431583174682),(1384,855785096552530089),(1385,107606351922296704683540516),(1388,8670987641972017627331),(1389,199023081144427),(1390,115153763410032676890648601),(1391,972895730502377651),(1392,1139515171880214698),(1393,17114685630),(1394,563016481123041336),(1395,4686036004055584063548),(1396,1711436585126076507),(1397,12080996517),(1399,1153058407294771353),(1400,128657088421972),(1401,1711436585058967643),(1402,1540282755714834502),(1403,1540300897656692806),(1405,130857655910566),(1406,130857655648327),(1407,1720444883153936415),(1408,1720444883153903647),(1409,11437481256048577101871),(1411,208915598680149),(1412,3136257265096450080786),(1413,9335110951675620638893),(1415,118211795656857),(1416,855786745887121577),(1418,15772180658),(1419,15772065955),(1420,1720444882952609847),(1421,195720318378052),(1422,13135225823437870047300),(1425,1720475121737252923),(1427,1720477324451766366),(1428,115459278781731209726378008),(1431,337809559236395026),(1433,208915598680141),(1435,1144037465285902431),(1437,98967321780281),(1438,1540282755714834454),(1440,445899247150415890),(1441,1531273906789957709),(1443,11363460092572981370921),(1444,8781695133509798379657),(1445,1914153001163489350),(1447,26106159122),(1448,1765429197884588056),(1449,1139547610023387289),(1450,1022434225750974632),(1451,6863008520379243937848),(1452,544994935116832809),(1455,4464553468634811793458),(1457,129758144192687),(1458,140754468823227),(1460,115463853326510728799469615),(1461,2804103275731411501080),(1462,68727597793340),(1463,4685914397519326462002),(1464,4685914399168258334775),(1465,9371999959315773767846),(1466,210015244525647),(1467,118761685704863),(1468,1531271707766530077),(1469,1153058409375260825),(1471,1270046982970499095),(1472,111229809489688655219753066),(1473,1531271707766693965),(1474,7932955736791659724953),(1476,140204713033953),(1477,118211795779737),(1478,178675874381854),(1479,66527030820914),(1480,118211795673241),(1481,1153058409375523029),(1482,1720444882952609823),(1483,1458275),(1484,544996035232661560),(1485,544994384287301682),(1486,68727597662268),(1487,136901614280841),(1488,14227824723),(1489,213860716535842),(1490,11363577187812761837597),(1491,140754199847065),(1492,1486237360290619461),(1493,14497276099),(1494,1540282755446382614),(1495,37782916796577929981739082),(1496,14021128846211247677481),(1497,11274723365),(1499,128657222557782),(1500,15704514671),(1501,616566079247587108063962054818),(1502,140754200223945),(1503,232759024658426817720713641992),(1504,1603340846676647972),(1505,136903694680233),(1506,123153825914971),(1508,579413671530262612657850040474),(1510,1144045709810909342),(1512,1711436583985127484),(1513,164712784203381060304669810682378391371804),(1514,1139513522209980564),(1517,118210990366873),(1518,140203705983159),(1519,14631469139),(1522,102266125508775),(1523,12819243180),(1524,12618144956902162472982),(1525,55617340012339222747054216),(1527,1540284404982276118),(1528,1720444882751512638),(1530,64684246774956993242955861),(1531,195717969240100),(1532,90069069184355891866329122),(1533,155585995964444),(1534,1540284404982276166),(1535,117658147291287),(1536,7932955736791659724959),(1539,1765480880367058974),(1540,1540282755445858323),(1541,1387139475112747028),(1542,1540282755445907475),(1543,2804202359321729925138),(1545,140204713017569),(1547,75262569062031781549850772),(1548,140203504746662),(1549,8707921672961711882405),(1550,76773726363573865208463530),(1551,66527634800690),(1552,1720444884026613847),(1553,130305551278274),(1554,12987079838376353505357),(1555,66527634686008),(1556,623993719630913865353629384876),(1558,136903694655657),(1559,13020651699),(1560,1153058407294886057),(1562,15168135349),(1564,227057674674255),(1566,130307363242181),(1567,124808261599429),(1569,1711436585126027349),(1570,195721459228708),(1571,66527030706212),(1572,140204712927420),(1573,8121049124),(1574,32644613074284487991795737),(1575,15772377283),(1576,202317388046415),(1577,210015244181551),(1578,911225422667816619547975811120),(1580,123709488275652),(1581,1711436583582212125),(1582,12617996332616565383199),(1584,17114259631),(1585,8781708649256885739690),(1586,57430765657770610801311909),(1587,15385413319322950934635),(1588,878300893853974677),(1589,6936791021113813442668),(1591,11437233557519181594646),(1592,855785096552456355),(1593,7859159751647963676825),(1594,103912238424172),(1595,139104060137653),(1596,11476992165),(1597,563000536795357257),(1598,71939757254718455763452074),(1599,11363577188362450542617),(1600,846779546430947482),(1601,4612231013362437890104),(1602,810737553594581141),(1603,968374537346662553),(1604,1148520721666203814),(1605,1324112719359836199),(1607,11437553315291949621286),(1609,1044959372189941918),(1611,70126036326258505030189222),(1613,7010586999661312336025),(1614,1121520016971964616),(1617,896339318498755681022972084266),(1618,136903627448473),(1622,972894630520987810),(1623,127556973519006),(1624,1657434621417980001),(1625,1261658),(1626,38387453497865138430525490),(1629,7822230218754163810345),(1630,563003285909971017),(1631,32342123319908009335046172),(1632,11437553315291882373142),(1634,88521290481813),(1635,17114316975),(1636,963877533245440151),(1637,7896107292886314451095),(1638,55009740777690273753292825),(1639,1121527164266946726),(1640,860289794953273506),(1642,1013427027838517396),(1643,140204713124027),(1644,8560181070142050295976),(1645,9335124487216131555484),(1646,1067454278904684692),(1647,4686017980310755983416),(1648,130306423758996),(1649,9334971335138765807764),(1652,128657893728352),(1653,98967322034233),(1655,139101912670395),(1656,1121513418693992617),(1657,136903627808966),(1658,129207314636972),(1659,828762948696875158),(1661,123709353566356),(1662,1878069771338784859),(1663,8302007723951930974357),(1664,855784546662473897),(1665,8560118008201522495624),(1666,103914654646424),(1667,104465887043753),(1672,1071980970558120102),(1674,968383334110945463),(1677,1017924579950624963),(1678,124835942883499305475727394),(1682,1657447821597327468),(1683,12544767872495180750916),(1684,64382531563124441716531250),(1687,842270998262964375),(1688,29017651170518961557438492),(1689,1711491017931202668),(1691,139104060276923),(1692,1135035757280305188),(1694,1532067),(1697,963886880972759098),(1699,15973531811),(1700,139651869827258),(1703,12214296627),(1704,1121514518004285595),(1707,206720401080441),(1708,16913350765),(1709,138552223965370),(1710,1058453127299514548),(1712,136351657132089),(1713,986394983572717723),(1714,1499299),(1715,226511610380409),(1716,6936791021115222990996),(1719,963883583378350277),(1720,968380584794800279),(1721,959373385405841557),(1722,828762948898160788),(1724,120409745219746),(1725,8634040065543119741011),(1728,14698455227),(1729,129207314636962),(1730,140754602647735),(1732,15168192695),(1736,76776087826061569222434997),(1745,824258248953856148),(1746,13020602547),(1750,15168192699),(1751,15772172475),(1752,8707921672961711890605),(1754,1585377026507522140),(1755,208922913775708),(1757,8264825944947636494359),(1758,106664641708181),(1760,7859231816388424515733),(1764,1482915),(1766,118761551274137),(1768,140201558499486),(1769,106663500800151),(1771,8634062628077182599319),(1772,123709353795737),(1774,102266662002749),(1778,1058463023441027221),(1782,98967321829435),(1783,113811936993429),(1785,102266662355071),(1786,139650460450984),(1789,1062978718501658782),(1790,8634085149369223168093),(1791,15704498285),(1793,13020651683),(1794,481930243796803625),(1795,124808865546421),(1796,1053952272491208776),(1797,71335294344902343807885467),(1800,92367097372727),(1801,100066833408057),(1802,210022425419870),(1803,227064855650398),(1806,207273646194756),(1807,128650981179448),(1809,13135135721761327120452),(1810,8265096208206829166646),(1811,846779546229661850),(1812,229255557242922),(1813,136903493329049),(1814,8633648252375605690460),(1815,1121524414548639941),(1818,1139547610694820027),(1819,1917027),(1821,74961665921339462379929781),(1822,10805797016),(1823,1794123),(1824,210023767457854),(1825,8265096218102433816648),(1827,117111143178397),(1828,873798943896707223),(1830,1720477324451766382),(1832,14021056788617881100317),(1834,14698373279),(1836,117111613096084),(1837,959378334483194011),(1838,102761830983068566870712357),(1840,70729171052474814881349786),(1841,954852741670437013),(1842,1860040527677186101),(1845,117111478722713),(1848,76473228907116186484154521),(1851,968380583385440407),(1852,15772377293),(1857,9298212978621948969053),(1860,76171108344370895697600716),(1865,15704825977),(1866,229263878766666),(1870,195724143730795),(1871,1153058408905482393),(1872,1144030867007455301),(1873,1724947384008187989),(1874,14027415752),(1876,136904298897604),(1878,117110136520853),(1880,139104932864219),(1881,128654940938292),(1883,14057319787661210853429),(1884,1121515067961319577),(1886,116558635663509),(1890,1153058409375260853),(1893,130307833028780),(1895,968383333573910686),(1897,14094370921041806483550),(1898,136902687924377),(1900,1787965339641208866),(1902,810731499501805592),(1903,128655075156022),(1904,11437819065053359824918),(1908,16913375389),(1909,83568722632727),(1910,130304208838818),(1911,140754468430005),(1912,127558516859051),(1914,127558517121227),(1918,1053965472335724654),(1921,15235506363),(1924,136903896260795),(1928,963880277192122437),(1930,1144045712696787135),(1932,106392851634418116744413236),(1933,900812289283104805),(1935,136902688022681),(1941,9187523508078002978985),(1942,1153058408100339881),(1944,1049463522445557957),(1945,1071985917353828522),(1946,1121513418693976233),(1948,64684541936387269961408664),(1950,756673460834861109),(1951,117110404980885)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6be5758eed0ba9 0xbae12d84bf1c99 0x1f221c6c5251369 0x15fc2d08e890496) (w 0x135e48f888487b3 0xb4017810f1839 0x325c36782928a17 0x69468382d712b6)) (q (w 0x90411c452584c2 0x22a211ccd4906da 0xdda120c8990a1e 0xe9c33a8a8d053e) (w 0x1cdc5d6808b1292 0xdde12c8ed8853f 0x13561df84d50975 0x369427080730fad))) (q (q (w 0x1cec51981288a7b 0x1a8432e87e31292 0x4a628c84750bd6 0xc0418380fd024d) (w 0xc1c0fd8bf881fb 0xfc3848779159e 0x1124048802b0082 0xd443748b69025e)) (q (w 0x1cb412b88f31632 0x49e71f81608083 0x29615c80a50569 0xad643f86b510f5) (w 0x107a032c0651259 0x1fdc27f84fd1632 0x2fbc3b6877d0fd2 0xfaa20fc47b0112)))) (q (q (q (w 0x25c45b43eb8f2e 0x22fc45688cd0a6a 0x158608585b88893 0xc0a304c3a30f15) (w 0x46a0fdc30703f6 0x1b0c1c8430780e2 0x1e0c157804e8723 0x1a862c08d1a855f)) (q (w 0x6a347c1910d1d 0x284a367c0a319e2 0x17ea355c4670d56 0x3ce44d347099b9a) (w 0x9844bc478b86c2 0x1ab630b86ac8faf 0x2cda052c26b0149 0x76c65f45098a12))) (q (q (w 0xc140a2480f83ba 0x291c52841458dfe 0x30ba163c2c70bfa 0x2b7432e43058592) (w 0x3594367486f8bd6 0x22366b280a28d9f 0x1fb43b2876d07d5 0x40c6c843eb8fd2)) (q (w 0x90e30782428207 0x7460e8820f03a5 0x5cc32089190b25 0xb7472482b883a7) (w 0xb3e1678784841f 0x2b621cec73d0739 0x16ac4eb43c18782 0x2d5432784a28e7b))))) (q (q (q (q (w 0x12fc31d8f310c4e 0x193e13185ab0b5a 0x3ca3c2c8bb166d 0x1c1c474489b8226) (w 0x22b65d289f69147 0x20e408087b91a49 0x22be1df8cf28f73 0xee463e82370199)) (q (w 0x185c2d185a1077a 0x91a066c0970afe 0x257c37442378e1e 0x6d60da84ba877b) (w 0x12424286af0d21 0x9ac05146af85be 0x30245a740a388de 0x18144df831084d7))) (q (q (w 0x1fdc06e8a3a88df 0x3763b7876d129e 0x12fc357828b1be5 0x1c3e3488bbc8d5f) (w 0x15b245bc8ed1109 0x11c13885fb029a 0x2d020a6c68909d2 0x183c306808d0116)) (q (w 0x1c8435886771dc2 0x223c54a87151292 0x19a471a832510c6 0x11ec2a482ab1102) (w 0x20e443d824f02fe 0x53443e884f1042 0x2d4c0588655057e 0x1a242748e9f0026)))) (q (q (q (w 0x2082058c1f7110e 0x21e41e9871b0146 0x20e440380b317be 0x53623a8c4c8147) (w 0x15d40a680b310f1 0x20e405188810bbe 0x2c440388770036 0x152466640a390fa)) (q (w 0x136c43d899708f6 0x201c0fb888703d6 0x2ac444085750162 0x76c47c43d38d12) (w 0x249c1fd83f703be 0x15402e87a702c2 0x21e45418a1d0f36 0x177c2ba83d317be))) (q (q (w 0x2c44038877110e 0x220405781f710fa 0x218c05186891562 0x17644288b71d62) (w 0x220443c85750299 0x21f443b88071072 0x9c456380b30bba 0x1a2402e806d1c6a)) (q (w 0x17644288b70162 0x28e2b484310fcd 0x308a058c11502a9 0x29fc1f2414d98d2) (w 0x9c668e875682ab 0x163424a826b02d1 0x1e7c3b2876d12ce 0x11cc2f587f70fea)))))) (q (q (q (q (q (w 0x33606c80cc84d7 0x21fc29182b517e9 0x107c43d43d384ea 0x25342698807109e) (w 0x14e476a85b10a46 0x20e443f888710fa 0x107e291886e87ef 0x215458c85eb1d45)) (q (w 0x2ca412b858889a7 0x134c239841f1006 0x218c1db82b50a46 0x21fc76a83f7097e) (w 0x1c3a1fbc487110e 0x3b541e9441f8cb6 0x2cba1e9c41f07ee 0x1a9c4d580590dde))) (q (q (w 0x17ac3f48baf1072 0x21ec43e82a907c2 0xad4244828b097e 0x221c32d84870a46) (w 0xedc1e983cb10fe 0x21fc2918cbc80b3 0x16602c83d390ee 0x1fd21fbc0af1c59)) (q (w 0x23c478c41438286 0x107e43e84530a72 0x1640a8897b00b1 0x1226583887e88a7) (w 0x202220fc41f110d 0x107a269c83b00be 0x1e5c4bd870f07de 0x12243f487ed0eca)))) (q (q (q (w 0x148c243865b08a6 0x1cc21f7c05910fe 0x21f43f9841f815e 0x1b4c43f88870a72) (w 0x121c32d870f07de 0x1fcc1fb445380b2 0x1b4c43f88870a46 0x114c0818059090e)) (q (w 0x1641f7865b0da6 0x221c20d86708207 0x40c02c8261056a 0x12fc10f81e687df) (w 0x14424982791af6 0x177419285e5142a 0x1d944b3865d0cc2 0x148c1f787f70fea))) (q (q (w 0x16443f865b090e 0x1a44242421f8206 0x29ba1f7c65b05be 0x3ec08f8a91151a) (w 0x13fc2af845f10f6 0x252439d879704f2 0x1fa43f187ed0eca 0x1abc43e82a9136a)) (q (w 0x1a443288b7b09da 0x16408182b50cb6 0x121c43f8523110e 0x292429f832e81f7) (w 0x18f43b687970272 0x2a343f487e30fda 0xa6c4da832b0ce2 0x12fc43e81430552))))) (q (q (q (q (w 0x148c10f83ef1be6 0xad424380590cb6 0x21fc44385ab0206 0x25ec0a8405981f6) (w 0x148c65e887681f7 0x148c52d8bd08207 0x16404b887d10fe 0x16ac06183ec823f)) (q (w 0x2a441cb8809075a 0x1d94248838b0eda 0x119c04b887d08ea 0x11642af80590fd2) (w 0x1e5c15a887b0aba 0x30e43f85230fda 0x30c04b83e110f9 0x130a061c87f00b2))) (q (q (w 0x188455283c7047a 0x167c0614143954a 0x1a0402c40c380b2 0xda439e8876843f) (w 0x25ec15a85231492 0x9e6061805910fe 0x15940578dff1961 0x271c3cb82790afe)) (q (w 0x148c4da87eb0fda 0x87c0618c6110fe 0x47c43b421f80b2 0x98413485651bba) (w 0x87c3108aa5092e 0x25ec15a82e100b2 0x293c43b40c38186 0x5ac4ca411f9bfe)))) (q (q (q (w 0x37fc355887682d7 0x21ec1f58db6843f 0x13ac06180cd0a46 0x21fc02c83d30b56) (w 0x3361e984d5056a 0x1fa213cc3b707a5 0x148c197cdb7114e 0x9e415a80c310fe)) (q (w 0x16406c80cd090e 0x1a040b585a286d3 0x148c19786170afe 0xad4061805910fe) (w 0xda4066848704f2 0x1642d5810280b3 0x122c1be405990fe 0x1cec0fe40c3872e))) (q (q (w 0x11645188396819b 0xa2a081c55d10f6 0x1524094416b9306 0x3ba41a6412990f6) (w 0xfd406a85d3063a 0x13fc1a786050afe 0x2fc461083f709fa 0x252439d887b0a92)) (q (w 0x11d432d89b50fc6 0x121c25f887d0a32 0x9a402c81f7110e 0x12fc094887c84f3) (w 0x221c24383b70253 0x752145c05903ee 0x6be0d785d30492 0x92643181bd110d))))))) (q (q (q (q (q (q (w 0x1eb42f5818f0f99 0x3ae4403825100be 0xa2c6ee88630492 0x1640fb84e502d6) (w 0x5ac41c865b090e 0x121c02c81f709ca 0x1e7c1a4816b8cb6 0x37ca145c9b50fd2)) (q (w 0x146443e84bf0092 0x7dc44384870516 0x644667404980b2 0x146475b428b8c0a) (w 0x196c243887d071a 0x17c086432f82d6 0x6f2086c8030bd6 0x43415088f30516))) (q (q (w 0x223c08087230fea 0x12fc2bf88631546 0x121c443818f065e 0x922086c05903ee) (w 0x43427481f700ee 0x4a402c80491072 0x7dc443810d0026 0x1240b5848700b2)) (q (w 0x15c40840499072 0x221c13c8df280ef 0x164024801303ee 0x16427487ad02d6) (w 0x2234024410d8092 0x1260b5810d0036 0x21f428c847511cd 0x134c2f589aa8253)))) (q (q (q (w 0x5ac086887d0252 0x43425f8df2821b 0x7dc44384870092 0x27b443b404980b2) (w 0x2484778831e821b 0x16b473c83d88253 0x6f44088820837b 0x7dc44386050c1e)) (q (w 0x12fc431865b00b2 0x21dc2f5887b090e 0x259c0b441bd82d6 0xbac3fb87f5135e) (w 0xe642398057037a 0x201c43b887b0bd6 0x5ac02c81f7110e 0x6f624384bf10c6))) (q (q (w 0x21ec235847301c9 0x12fc44781bd01d6 0x39602c81f7090e 0xaa428c84d70655) (w 0x196c24380e510fa 0x5ac48f40e582d6 0x6f643d887d0a32 0x7142a9817d1205)) (q (w 0x154c13541c595ce 0xcb44fb86c31582 0x90c296852b038a 0x20841cc8c7b00ae) (w 0x221c23985eb10ee 0x218c447887b02d6 0x121c02c81f7097e 0xb9c0de8bc3109e))))) (q (q (q (q (w 0x12402c80e509d2 0x394536804881cb 0x5ac473887681cb 0x13020dec51908ea) (w 0x2acc15f82db0dd2 0x1e7c392821b02e6 0x1640fb8887090e 0x37fc03f804902d6)) (q (w 0x179467f8e62838b 0x23cc192884f1ae2 0x7143f487f71326 0x1fcc1e28bb91b4a) (w 0x30b443184bb031a 0x6f443e84bf097a 0x221c07284cf0026 0x5ac243805903ee))) (q (q (w 0x308478840e58092 0x1f8c3b289491a4e 0x17ac62141c58fd2 0x12f20e2c519038a) (w 0x16042bf818d1bae 0x6fc2398076831b 0x21dc43d88071042 0x1e7c08640778fee)) (q (w 0x15cc0c6807780ee 0x3ac0fb88871bfe 0x121c25f88630afe 0x5ac07281bd10fa) (w 0x15cc03b410d80b2 0x3ac0fb88871bfe 0x121c25f88630afe 0x5ac07281bd10fa)))) (q (q (q (w 0x1de02c810d099e 0x7dc44381c510f9 0x16403b816b0026 0x160403382108027) (w 0x4c075810d8b06 0x1dc17380e50c72 0x7dc4438bb90092 0x4e072857f00b2)) (q (w 0x21e2024cef50495 0x2e4433c40598026 0x1b2c25040779542 0x5ae015871081cb) (w 0x27a20c6c2611215 0xe8c6e041bd9b4a 0x325a0e2c49d0942 0x19d43df42118566))) (q (q (w 0x1fa43f187251292 0x18f439589028493 0x1dda125c6430fa2 0x271c2468c511572) (w 0x9ae3e887370fb2 0xc6a13cc6851b09 0x964150428b9136 0x1b0c0b4415982b2)) (q (w 0xa3c2504169837e 0xa3e4b88cac84b3 0x15ec20e84410d6d 0xc8a159c5bd0b7e) (w 0xcae134810f1136 0x32b2197c29500d1 0x2b241a24349905e 0x71641781c4869b)))))) (q (q (q (q (q (w 0x2eb21b4c3910b6d 0x28921bec12d0262 0x5fc4fb8053169e 0x1f4c4c88967087e) (w 0x318c114438d8c86 0x161c4858d4702da 0x44c00442298c2e 0xace0ee82b287a7)) (q (w 0x130a1ecce290fa5 0x1cc6b443eb80fe 0x269c07982b687db 0x98c16c836100de) (w 0x18c42c589d287df 0x10400080908837 0x19a000c98104ae 0x1060d587b312d6))) (q (q (w 0x31c157807b1d9d 0x34545c282bd1596 0x9a455a84c3078a 0xcbc2504067813a) (w 0x2461278b6e80f7 0x1fe44e388411a49 0x13d4057888704b6 0x1fdc3cf86d8818f)) (q (w 0x1b3c157c7f9138e 0x254c063432f815e 0x2d9433286690bba 0x308a063c65b00ba) (w 0x1bac5458c3f0742 0x221c610887a883b 0xcba229c0af0883 0x114c197c2af00f2)))) (q (q (q (w 0x196c02e806d083a 0x1e4367441d815e 0x174036832e88b3 0x114a197c0af0cb6) (w 0x19ac19f832f00ee 0x361203bc06d083a 0x21b4252432f8d06 0x18ec1c1841d893a)) (q (w 0xc4402e873088a7 0xe2c081445f8026 0x1d943b687971476 0x143c61087f70ff6) (w 0x6443f810390f6 0x1216009831100ba 0x33dc03f8a7d10f5 0xedc59b848505be))) (q (q (w 0x21f422f85650b56 0x4c188826900ba 0x121602c888488bf 0x335c443845f10f1) (w 0x117e134890b097e 0x16142e4800f0641 0x122e287887e8913 0x226412087291115)) (q (w 0xeb423742419152 0x130630b8a8e892f 0x24a22fc45f0909 0x2a2c48588810ea6) (w 0x21ec2a485eb04d2 0x24e22f84db110e 0x24c267ca8703d5 0xfda049c45f10fa))))) (q (q (q (q (w 0x263443f85130a72 0x24e049888710fa 0x20e21fbcae910fd 0x2082269c82110e2) (w 0x10645fd42898512 0x157c2ae80f916fe 0x13f427f879714fa 0x11ec61087fb0ebe)) (q (w 0x160441b40f98a72 0x117c1348d3d0c76 0xa06271828089af 0x1934335830d056d) (w 0x13c26f897d187a 0x9a431d84a1094a 0xc94144430d88be 0x263403b85dd0cd6))) (q (q (w 0x1b422f845919d6 0x1fdc38c84df1072 0x1fc18680511842 0x135c43d828114fa) (w 0x21f44c68311110e 0x9a431d858100da 0x24c4428d3d08be 0x7142ef80768513)) (q (w 0x21f44c6833d1102 0x221422f8d3d0512 0x8345e440778126 0x1dc3358321063a) (w 0x29f403f830d07a2 0xc4426b887b0502 0x34f431d898d0b02 0x221c049888500da)))) (q (q (q (w 0x1de43e845f04d2 0xb84072864d1b09 0xcbc1b08973056e 0x24e03b845f04d2) (w 0xc8c3c48abd0d01 0x2ffc1c180ba81cb 0x1baa072c0e51ba6 0x24c0728d710706)) (q (w 0x117c1348d3d0c76 0x9a4485807706c2 0x9a4781863a80ef 0x10b4252407780ee) (w 0x24e2e88c81066e 0xcda072c61d1799 0xa2664085d719c2 0xa240f4830b182d))) (q (q (w 0x13c09e809301ca 0x1dc4e58c351bca 0x15aa049c263162a 0x1a0c5b2428989b6) (w 0x21ec19880f88617 0x175428988390c0a 0x9241fb85dd10fe 0xbcc26d84e3056a)) (q (w 0x92603b8887110a 0xe04205891d093a 0x24c283887d069e 0x36bc58a83130b0a) (w 0x11b414483f6861b 0x259c24e839f0742 0x221c124825b0fea 0x1774017813706ca)))))))) (q (q (q (q (q (q (q (w 0x176c2ec860501ca 0xd3c03b8885061a 0x1614049850710fa 0x9266d78b150626) (w 0x1a7c04580811019 0x302c14282050d76 0xa8c41c85110506 0xc1c028818f10fe)) (q (w 0x54a144c0f70236 0x54e09b822b09c6 0x8ae1fa823109f9 0x176c30280f910f5) (w 0xa0c14282050456 0x63c43f82891072 0x1b4408d830700a2 0x16141b8884f05e6))) (q (q (w 0x1c9438c8b15049a 0x19d43fa87750fee 0x2cc185888700ee 0x2cc1858b3702a6) (w 0x141c43e834f0492 0x2c5418983090126 0xe0437540939b5e 0x24c56180e50bb6)) (q (w 0x36bc58a85850626 0x137c799409380ee 0x39407cc4a1094a 0x4ec58a89cb008a) (w 0x1dc0498315062e 0x31a41e883668127 0x176c1c0849d09c6 0x24c31c8263185e)))) (q (q (q (w 0x11419140e581f2 0x3e4072813b962a 0x33d2072c0930bfe 0xf0c18240f983d2) (w 0x172c4858c2f0fbe 0xe7c238415381ca 0x17e41e182c908ae 0x242c61781530166)) (q (w 0xa520a9c0e50b96 0x6bc66c422b89c6 0x454250864d0c92 0x8ac053801b027e) (w 0x24c2ff807716ca 0xcc18c82630c72 0xa41cf81ed02a6 0x172c0f482c90742))) (q (q (w 0x6be4858c2f01ca 0x8ae3cb899910fd 0x46c0a083f70fda 0x8c626d849b056a) (w 0x8c42508115027d 0xc1a118c87d014e 0x6bc44282310296 0x1dc16483a10052)) (q (w 0x18e404980f903d2 0x242c18c830f185e 0x54c01985cb0bba 0x4fa0a5c0e503da) (w 0x136c27180a70162 0x24c03b84a5093a 0x54c01983190c72 0x52c1bf80e503da))))) (q (q (q (q (w 0x1292058c90b185e 0x138c053813f022a 0x102c0148033093a 0x2c42e988e1080a) (w 0x24c0f681e900ee 0x242c18c8c2f0c72 0xdfc67940b181ca 0x2c4072c4c9093a)) (q (w 0x2412058c90b185e 0xdfc25d414b8046 0x170c0728dac82a7 0xe046d841af8162) (w 0x4ec118c639185e 0x24c0f4849d1542 0x4ee0d789cb0992 0x2c542c284051c15))) (q (q (w 0x26c4954045808a 0xf041f18c690066 0x16141d0840504c6 0x4ec0148aa1162a) (w 0x173c6d6409b835e 0x11404d8249985e 0x24c09d80291542 0x1160d789cb0162)) (q (w 0x114072800f0491 0x3e05880931396 0x1fea022c5eb07ed 0x22140a086710456) (w 0x221c59b866b0236 0x21f458a830f0c0a 0x128426d85d901f2 0x24c05882490b0a)))) (q (q (q (w 0x129204dc0e9001e 0x2c4124809b0702 0x1864019409b8126 0x113c2b540e5827e) (w 0xa94775887a81f3 0x29c0f680e48277 0x4640388115063e 0x161400780770136)) (q (w 0x26e04980b10492 0x1e441082c11485 0x93403b884f1072 0x221c2a4896f04c6) (w 0x1272053c87d03ee 0x3962c285d90702 0x3940f489710051 0x2c541318c6909c6))) (q (q (w 0x24c05882490136 0xe84118802881cb 0x2c5404d80e5094a 0x26e04980b10492) (w 0x129424e811910d9 0x3941d0860281cb 0x171c18f8219120e 0x92458a82630136)) (q (w 0x349204dc0b10126 0x19c43fc80e5938e 0x18744438b37022b 0x20a40a580e109b6) (w 0x177404d800f0c0a 0x336209fc0b10b8a 0x6c326864903aa 0x1f8c4b688868283)))))) (q (q (q (q (q (w 0x221443e83f70cfe 0xad40a08d830297 0x24c03b84db09c6 0x272c00780b10c0a) (w 0xad40a54141962a 0x11b401985711caa 0x195406286190c36 0x3c05886050126)) (q (w 0x24e58a826318d2 0x215a062c6170d21 0x21ec0538e5511ea 0x3c0588605018a) (w 0x12840288c690126 0x17ec01482130282 0xe7c1bf8eed027e 0x2c5413189cb0742))) (q (q (w 0x444436400f8bba 0x26c00784a5093a 0x1072007cb1504c6 0x3c2ec838104c6) (w 0x26c58a83190b0a 0x3c2ec83810bce 0x26c58a85850632 0x26742d4400f9b5e)) (q (w 0x26e5dd85a08127 0x24e03b8093005a 0x2fa4053c08b0d39 0x21e443d887f11d2) (w 0xbac33a860d06b2 0x1dd43b686c90fea 0x2cdc10e85030efa 0x3846a880330552)))) (q (q (q (w 0x934049831f01aa 0x176c1fa83850c76 0x17ec48389cb18fa 0x1a0c4438077109e) (w 0x24e00784bf10fa 0x90457b8b4b0ee5 0x2cdc04d83ad0772 0x26a058c88710fa)) (q (w 0x12fc03b80b1078a 0x7b46d6809b8d06 0x24e4e5800f0126 0x18ec058c6390911) (w 0x3164e589070bf6 0xeac7178ed504f5 0x2bdc12041118592 0x2c08883ad0772))) (q (q (w 0x38418f81370236 0x186c3fb80330eda 0x2c42fc8b3705d6 0x221c4e589070bf6) (w 0x171c2e2860510fa 0x1a0c0628c2f0c32 0x1dc00784bf00da 0xedc1d582c88017)) (q (w 0x3c2e2800b078a 0x26a005c0c5185e 0x30bc00580930062 0x17ec058800f018a) (w 0x2e5b289cb120e 0x18ea049c48b10f1 0x33bc2c2840514ce 0x2c335800b1b5e))))) (q (q (q (q (w 0x4c00788788017 0x2e0058885001f 0x2e005800f00b9 0x3b542ba8517100d) (w 0x22040498731049e 0x12fc43e84751072 0x2c057806d00ba 0x4c4428077109e)) (q (w 0x3814410400f90f2 0x11d400588391102 0x221403684bf10fa 0x1dc42788790026) (w 0x20cc454400f801e 0x11c063887c8137 0x2c600788bb0016 0x88436485751025))) (q (q (w 0x1db443e887b08f6 0x21fc41c80c5849e 0x2bc023825b0fee 0x213c34188870016) (w 0x2cc38280b100ee 0x22a2058c00f00f2 0x31bc059c0c51b76 0x1fa40c788390e4a)) (q (w 0x221443e8dff07ee 0x3160058077109e 0x16941d680b30971 0x21ec23d86c90ae6) (w 0x1db415a85ad049e 0xfdc06281910fd2 0x2214005887d1bfe 0x213c00780790162)))) (q (q (q (w 0x88440040b380ee 0x1db40598843107e 0x21f46ff83f70fd2 0x213c05888850016) (w 0x3ac007807900ee 0x2c07540b38016 0x1dc1b7831c818b 0x4a2063cc2f03ee)) (q (w 0x31e2d680c70062 0x12e409d80891db9 0x8fc5b983ad0322 0x324a017c02f005a) (w 0x31c1bf892f01f2 0x11ec2a4802f198a 0x128424e83d110f6 0x1e40c785ad109e))) (q (q (w 0x1db4392887d09b6 0x37fc32f83250fee 0x1fd44b380b1110a 0x3c05780c504b6) (w 0x2cc0fb88870016 0x16f4422402f80ee 0xc841a781d70122 0x12841e887bd10f6)) (q (w 0xc9401785730c72 0x1e44278dff0cbe 0x21f426d80b1110a 0x96c3fa87a912ce) (w 0x2c00780af018a 0x1dc05981f7110e 0xfdc07287ea805f 0x22bc0578dff0123))))))) (q (q (q (q (q (q (w 0x2c04b887d03ee 0x3c01780b1110a 0x3c2d681a28167 0x2cc1db800f03d6) (w 0x21f2017c0b1005e 0x37fc07580af0122 0x30b479a888509b6 0x3c005802f00da)) (q (w 0x18ec3138aa0805f 0x2c611088068123 0x33f43b780b390f6 0x7442783b71bfe) (w 0x221403b802f001e 0x1b4005809710fa 0xad410f40c590fe 0x244289800b015e))) (q (q (w 0x25c43e887f018a 0x3c036888504c6 0x1fd46ff8cfc8123 0x221c00585391c2a) (w 0x3160368091110a 0x189c2c080a912d1 0x193c31d8d3d1726 0x21fc062887d1caa)) (q (w 0x7413180910d22 0x1b403b802f001e 0x136c75684a0803b 0x760078263003a) (w 0x1b60078d811d51 0x20e444082730fe9 0x155c00e848704b6 0x2c00780af00ba)))) (q (q (q (w 0x133c03681f7110e 0x293c04d406d801e 0x14e415786708123 0x1b400e802f10fe) (w 0xedc443800b015e 0x271c4578d248153 0x335c44283f70fd6 0x2c057806d0152)) (q (w 0x3c2443e40a9801e 0x45444340a98152 0x1b415a800b015e 0x24413340c58152) (w 0x1dc062809710fa 0x2c057806d005e 0x24600e88850152 0x1fa441c824f016d))) (q (q (w 0x213c43d83f708f6 0x221400e800b00ee 0x2de43e80a900da 0x9c00c8d790f01) (w 0x25c0e483a91a7a 0x24426f85ab016e 0x246036802f001e 0x26e1338a130135)) (q (w 0x19c43fb879f09a5 0x740178887166e 0x11c05480af00da 0x51a05bc00b0122) (w 0x55c062c69f0de6 0xc1422988070502 0xeb419f833d1d96 0x19a4332897d0116))))) (q (q (q (q (w 0x12cc25885410ac6 0x1e5c28a82210f8e 0x1eec3e086ab0eda 0x99c04d847b08ce) (w 0x21043c2887f10f6 0x11c43e80b70d06 0x213c05780a90122 0xbc007800b00ee)) (q (w 0x21fa007c06d003a 0x22cc759406d8a26 0x14e433887f70f3e 0x174017801d10fe) (w 0x221c057804710fa 0x22142ee86650d06 0x2e005800f1bfe 0x782007c3770d75))) (q (q (w 0x594077401d9146 0x7dc0058df4805f 0x1c74439887c80ef 0x17f444087250fee) (w 0x21ec4108807058e 0xb6c173884f150e 0x2c43181f7110e 0x1de3cc807709b6)) (q (w 0x1de03b82bf0f31 0x24671586a308d5 0x1fdc12e85790d91 0x24fc23d8bf1017e) (w 0x221c3068c9d10fa 0x26e005886303ee 0x7dc44380911bd9 0x21f2048c00b10c6)))) (q (q (q (w 0x97465a40a9993a 0x2fc474809b0d3a 0x24fc1d78083010e 0x11ec02b85490ee2) (w 0x2c43181f7110e 0x14403f8064810f 0x233c1a787b312e6 0x213c16d808704c2)) (q (w 0x2a42a4847b0f86 0x90c71588070022 0x21dc41085eb1bda 0x218c0f5809110f6) (w 0x7dc443805d0016 0x2434400401180ee 0x1fdc3fa87250202 0x1f2032c87d17e2))) (q (q (w 0x2a8c15f806500f2 0x2f0c03c884f111e 0x174005886308b2 0x4426d81f7110e) (w 0x4626d8011185a 0x21e400884cf10f5 0x21fc008c05d0026 0x15fc5d5885e80bb)) (q (w 0x166c40340658992 0x218c03bc84f1102 0x21f402e86b50016 0x2bcc442407d8d46) (w 0x220461088870d06 0x1fdc03e8347015e 0x2fbc3b7876d12ce 0x213a03ec87d00ba)))))) (q (q (q (q (q (w 0x1a8a043c07d1dd6 0x1f403f808712b6 0x233c4f4407d9c56 0x15fc71584a904c2) (w 0x1db4058408780fa 0x144c4da87e90123 0x21f4715805d110a 0x1fda04dc087109e)) (q (w 0x1a0c44389c90122 0x174431809b1562 0x1f443e800b1c56 0x32c203ec087109e) (w 0x285c42087f9138e 0x11c6ac80af0d22 0x4404b888700ba 0x18ec6278da4810f))) (q (q (w 0x12a404380918afe 0x3bac1de407d80fa 0xafc17382db109e 0x221c02e800b10c6) (w 0x26e0c68046810f 0x34ca048c091008d 0x24444280a98bd6 0x1ad459187f512ce)) (q (w 0x2c431801100ba 0x24603e8097110e 0x1f4048809b0909 0x26e31c810c8123) (w 0x21f403e881b00b9 0x2de78f80b18122 0x21e32b8265010d 0x37408184970961)))) (q (q (q (w 0x16ac32d86b50952 0x1da063c05d0a1e 0x221c34184c11d8a 0x218c15486b5018e) (w 0x12a403e80b70016 0x24443e805d0b56 0x2dc43ba86a880ef 0x19c4427808b0fea)) (q (w 0x221c32c80dd125a 0xf7c329846f0d06 0x143c03b8b9f0032 0x21f4154805d0d6a) (w 0x196c00588630122 0x21c1e584a9016e 0x21e403e80b10b56 0x6603e848500fa))) (q (q (w 0x1f61db807790f6 0x443488b9310f1 0x47a043c8850026 0x242a048c05d015e) (w 0x21f4048857f012a 0x1f44428087012e 0xb944b2887880fb 0x1f6442801300fa)) (q (w 0x1f424284c90369 0x16ea00cc01910f6 0x2a8203ec5bd101e 0x21e03b89631e7e) (w 0x1eda048c8a11961 0x21f429c80911c2e 0x1dc1db805d008e 0x640438683110e))))) (q (q (q (q (w 0x21e2032c07700ca 0x21f402e8a7f1406 0x21da043c0770fe6 0x221c29c8879136e) (w 0x1fcc43e80870d06 0x641db806500ba 0xfac660409580ee 0x6441e287f70e4a)) (q (w 0x221c6818da511e6 0x36446c863b109e 0x25417285ad02a2 0x6c00588630afe) (w 0x3bf204ac077076e 0x1dc1db80650022 0x1e546da4095812a 0x143c39340b18122))) (q (q (w 0x11c5788a9710fa 0x1bfc06d8598816f 0x14e423a81fd16e2 0x1fcc43e88790a1e) (w 0x271c3cb8cb1016e 0x1fd43fc87fb0eea 0x1a0c427888711e6 0x295478f8ca512f6)) (q (w 0x2c4318065012a 0x19603b801900ba 0x35ca04ac7f3008d 0x372455084bb078a) (w 0x15fc0e740b78992 0x176a063c605015e 0xfd44278d750f8a 0x124c27e8b1900a2)))) (q (q (q (w 0x1e3c3b287751292 0x11d46da87930f22 0x221c29c88790a1e 0x21f402e800b10c6) (w 0x21c324864b012a 0x15fc16a80b70b5a 0x1940638605015e 0x21c341801900ee)) (q (w 0x31c2d680af016e 0x6600c807700ca 0x2222032c6830909 0x22146ac8013149e) (w 0x144c0584077815e 0x1740088885056a 0x21e057809710fa 0x640058a7f07ca))) (q (q (w 0x168402486ac812b 0x64c30b890b0452 0x21c04b800b0afe 0x1ee2043c0950d06) (w 0x6400888851ab2 0x256057800b10c6 0x2c04a868302a9 0x192453a40958032)) (q (w 0x242c1148a7f0d5a 0x25c00580950326 0x3cf441c4087810e 0x21046758683110a) (w 0x2c43180870aca 0x643f740878032 0x25600588630022 0xed44424087810e))))))))) (q (q (q (q (q (q (q (q (w 0x218c04b887d0d06 0x6422c40b18016 0x21f2043c087016f 0x16b446e40c7935a) (w 0x6441c40db85be 0x13f44ef888081bb 0x5d439d84c109fe 0x25543b08887064e)) (q (w 0x22d46f681450ed2 0xaa435a88071042 0x17402c888509ea 0x218c128801919d6) (w 0x374618887b0016 0x3caa070c565010e 0x37b407185170ae6 0x3741288019100e))) (q (q (w 0xaa400588630b56 0x1a0c443808709ea 0x21c02c888501c2 0x24c04388790aca) (w 0x25202cc0870022 0x4c442804710ca 0x16443e809710f2 0xfcc43b4059810e)) (q (w 0x25404b887d10f6 0x4427687ad00ba 0x107a06ec059010e 0x2214008868314fe) (w 0x1dc412040e18026 0x3c54627887d166e 0xeb422a83c9069e 0x223406080db0576)))) (q (q (q (w 0x16b40d287ad033e 0xb840708887012a 0x4402c801901ba 0x1660438879010e) (w 0x13242bf8bab1b11 0x1eec3cf88b2810f 0x21c05788390122 0x2dc543801900ba)) (q (w 0xe52043c87900b2 0x271c3a6862d0652 0x1b7c0bd85370a76 0x25544f7876708ce) (w 0x22d443b882100be 0x2c4318251100e 0x11d400c8ceb090e 0x208a048c05d0a1e))) (q (q (w 0x2444f786050a72 0x221402e84750a1e 0x25ec07d83b70026 0x130a048c08700b2) (w 0x23d41e28c930142 0x21f4023857f03ce 0x21c00988850122 0x1dfc023409180b2)) (q (w 0x21dc65d8820808f 0x244023887d08ea 0x25ec07d8013110a 0x640438487076e) (w 0x1644bd880700b2 0x1c7a009c0191072 0x5fc55087a500a2 0x2a8c3418a7f1166))))) (q (q (q (q (w 0x20e441082c10016 0x254009884f0032 0x11c3e78884808f 0x2c43188210582) (w 0x6441c8013109e 0x1a0c1f240478e0a 0x121400c800b00b3 0x1892043c04701b2)) (q (w 0x25243908acd0d1e 0x213c443800b10c6 0xc9c45640918026 0x31fc60585211746) (w 0x1d8438a8499092a 0x201c1cc805f0122 0x63c43c883910ee 0x218c2d68087194a))) (q (q (w 0x2c009884f00ba 0x21e02383b70032 0x174005805900ed 0x21f402383b70032) (w 0x19453f4059812e 0x21c04a804700b2 0x22142608880808f 0x11ec16087cf0556)) (q (w 0x213c41c887b1042 0x6402380131546 0x2c431809710fa 0x23f40dc4059812a) (w 0x20e40058863110a 0x119c00882b50032 0x2e9a03bc05d008e 0x25c02c80770d06)))) (q (q (q (w 0x2bbc2f08064810f 0x164174808710ee 0xc9c0ec830080cb 0x150402b8b6b14de) (w 0x2b45518473184a 0x1cb43fb876d111e 0x119c15a8563020a 0x20e43fa8ed510ee)) (q (w 0x1fec3cb80590032 0x4403288871392 0x11c43d800b10c6 0x15e009884f00ba) (w 0x16402b807910f1 0x1814360866480af 0x2fbc3b989c70cf6 0x25c43e80b100ee))) (q (q (w 0x2c43182c3110e 0x6400882b51072 0x201c009884f0112 0x119c023887b00ae) (w 0x21245df406580ba 0x17c29083270652 0x1de0448a351212 0x2fbc44281010edd)) (q (w 0x221c04b887d0d06 0x1dc43c8f2d0586 0x201c044806510ee 0x21ec15a8057031e) (w 0x11c02c81b11072 0x17400c8013109e 0x2e00588630022 0x28a008c0810d35)))))) (q (q (q (q (q (w 0xc8a009c00b0d1a 0x66697831b07a6 0x39840f9802301e5 0x15e0058882808f) (w 0xaf431d859d17b9 0xa2a02cc26906c2 0x2cf2023ce61008e 0x6202ec7d10e6e)) (q (w 0xd8402c804702de 0x2f7200cc269012e 0xd8404b832b0476 0xaf2023c0190062) (w 0x9a400c8047035a 0x2c34a401986c2 0x2c1658882808f 0x196343887a80b3))) (q (q (w 0x14043bc85770dad 0x168203bc7750aaa 0x6140cd40498092 0x20600585b280f3) (w 0x13c2043c00b09dd 0x2c44940898016 0x25600588ca8123 0x1a4a051c00b1189)) (q (w 0x2c45f40af8016 0x2de005868c8163 0x71a060c00b05dd 0x2c46940d98016) (w 0x37600582ec81b7 0x13ca070c00b1c75 0x2c4a340e58016 0x3be005844881d7)))) (q (q (q (w 0x2b42005c00b1ac1 0x38c37881d117ce 0x143443e40f3834a 0x33dc4b5878281f3) (w 0x3ce2d780f281f7 0x1cba081c50510f9 0x1e5c21f8a8d024a 0x14a429389671292)) (q (w 0x1f543e987d10fb6 0x3ca086c63f149a 0x27407d4017802e 0x69451782ba81f7) (w 0x217457e84b68223 0x2204088807f0132 0x3ec43d81a51432 0x94460c80aa8223))) (q (q (w 0x11ec5fe8863075a 0x221c04b887d1912 0x3ec43d82b50222 0x18fc3e889490e6e) (w 0xb4443f8807034a 0x2cec00582bf1072 0x220433e88848223 0x2e3c3e985750202)) (q (w 0x11ec43182510c7e 0x69404b887d1912 0x21f208ac0fb10f6 0x1fc496811f989e) (w 0x8e456882bb0f06 0x49643d81a505e6 0x12b41e189291c91 0x33dc3d18033157e))))) (q (q (q (q (w 0x218c1348b110342 0x18fc3e88737024a 0x3ec1e58115034a 0x49615f82d1100e) (w 0x255c093c12710f9 0x1f443d489490253 0x494440863f0fa6 0x45444380fb10f6)) (q (w 0x44441c82d1100e 0x49615f800b1676 0x37c5f8811f1101 0xd3c31f87d11292) (w 0x26464d8cf70f06 0x3ec43d81a5024a 0xb444038115110e 0x2c59d81111072))) (q (q (w 0xafc00b8877057e 0xb444038b3b0016 0xb7407d40999072 0x43e134810e81f7) (w 0x83a08ac5811a21 0xac410841258f06 0x25e04b83ee826f 0x25209dc4d90e95)) (q (w 0x9a43c540959a72 0x506203887c827f 0x21f20a3c40f10f9 0x100c43e414b881a) (w 0x3b6076887c82a3 0x21f2073c0e710f9 0x13d420841559ac6 0x59627a841482af)))) (q (q (q (w 0x2207ac4f501e9 0xab409b400989ea 0x5be0138ce2826f 0x2e3a0bac4c715bd) (w 0x5ee43d887908e6 0x63e26683bb0065 0x64e2c181ab1249 0x1a6a0cdcc090d51)) (q (w 0xbf4280419f8116 0x1dd431a86330b82 0x303427f41a38f52 0xecc3a386dd011e) (w 0x29fa047c43908f6 0x244c6e841ad8d0a 0x65401941af9276 0x65636d8681198e))) (q (q (w 0xb647248cf70135 0x26e2c1858104c2 0x31ca0b8c1f502e1 0x261a0dac33b04c6) (w 0x160403441b989c2 0x37bc65941c78b06 0x27402041c9953a 0x10613082d9190e)) (q (w 0xa4c14b82d718f1 0xcec57089771d7a 0x3204713802e813b 0x3360668760805f) (w 0x65200ec2270039 0xf141c441438286 0x32405e41958b02 0x2f62b785691a0a))))))) (q (q (q (q (q (q (w 0x1242064c1551965 0x33628d80d7019a 0x35e234869f0eb5 0x31441ba82271719) (w 0x177c2c68161124e 0x19cc51981310aea 0x262c24383cb0c0e 0x1f644e387d30f52)) (q (w 0x24e20e7c7d11292 0x2a3409c8447091a 0x40a0e8c47b1842 0x5ac0af41d58282) (w 0x75e0a5810282d7 0x284a0ecc14b0ba5 0x197a0f0c63f128a 0x149c4b388ff0402))) (q (q (w 0x183c4f987d30a52 0x119c0f0863f0b6e 0x7a6307824683cf 0x164c2bc82050305) (w 0x50401441eb8b1a 0x18640ec41f38ba6 0x301c33841d98afe 0x301a0facc531602)) (q (w 0x160c53c41f78c1e 0x161c2c287e483fb 0x18441fe420f8c72 0x32ca108c5c10b7a) (w 0x19a410c8103158a 0x19b4109c0af0cca 0x87e72d86d0843b 0x19aa110c39f0d41)))) (q (q (q (w 0x180401484a10232 0x8a661388bc844f 0x40a115c539131d 0x32ca118c4a5085a) (w 0x4c462e423b87a2 0x1b2413b858e847f 0x15a120c79f130a 0x18fc02b42439c26)) (q (w 0x92619d8442848f 0x19b444782b5139d 0xafc124805704b7 0x97602c8b0f1bb2) (w 0x1a7437f8b511371 0x19423d87750f2e 0x22c14e87d30fb6 0x91c4318063011a))) (q (q (w 0x21ec43f884f10ee 0x92473580ad110e 0x2c3c6ec82b5057e 0x18a032c25d00b2) (w 0x221c43d824700ba 0xafc124806504b6 0x1646ec8b0f056a 0x8cc1b6405d80ae)) (q (w 0x31c415c81cb027a 0x13140574065833a 0x29640814249893a 0x292132c4a504bb) (w 0xe8c4bf40a5833a 0x19a20cec293094a 0x6242044267815e 0xa4c14880750052))))) (q (q (q (q (w 0x98415f897f0fae 0x3a4a13bc05700ba 0x98415f82910da2 0x9dc012805700ba) (w 0x6c1308bea84f7 0x17402b84090276 0x9dc0128027057e 0x22042b98c1a8503)) (q (w 0x10b421a8c4b188e 0x5cc06884a50716 0xcec13b80570502 0x59a13dcdd904f6) (w 0xe1c1308073057e 0xe8c24f416780ba 0x32c0e181248503 0xe84724804f0266))) (q (q (w 0x1f5c0b38185094a 0x98415f838700e6 0x13e13b827b00ba 0x674044c0890941) (w 0x189c2d781368197 0x4961308ad119ee 0x3382099c33b04cd 0x9ec05786650c4e)) (q (w 0x9dc02e82610c76 0x9840c28064826f 0x4dc130814280cb 0x189c065413780ba) (w 0x9ec027863b026e 0x13e15f805d04c2 0x62a02ecc3d1c0d 0x5bc0b180810dda)))) (q (q (q (w 0x1cc13181b507da 0x36466e40cb961e 0x10d4611837f0052 0x276a06cc4a500ba) (w 0x12209ac6d5026a 0xa3a09bc0e90c2e 0x3020b1c4c5162e 0x1d414b8293030a)) (q (w 0x59e0068da50da2 0x5be3d48adb15c1 0x19ac3688c231c8d 0x62e0398280830b) (w 0xe2c124812910f5 0x262c3d489490b1a 0x177432087d30fa2 0x2204334866b0aea))) (q (q (w 0x4a602b804f110e 0x127433581531845 0x25845f888a882a7 0x22044ab887a833b) (w 0x25240e1c887036b 0x9de32382498fa2 0x18ea13dc95d0369 0x176335826300ba)) (q (w 0x307a140ce1d0c8d 0xe2c07042899a9e 0x15c02785dd0502 0xa06094866b1892) (w 0x6542178a9f02c9 0x12940318dc91ae6 0x181458d8b8082cb 0xdfc25d849b01b2)))))) (q (q (q (q (q (w 0x271c0b2838b1846 0x191c3e987d91316 0x15c027805d0502 0x19ac2ee84611892) (w 0x30f4070405d8252 0x9840a182610c76 0x4a4624866b00ba 0x1064211850080bb)) (q (w 0x16340d981830c62 0x164c0ac82a703fe 0x18144f8862b0c52 0x3d401681f11e66) (w 0x1f4c3ba898b111e 0x1c844a487d9138e 0x3541c586470fa2 0x296408d8103186a))) (q (q (w 0x129466a8567187a 0x13c13a81670942 0x8c07b802500ae 0x1b4403a8a650bba) (w 0x19ac55880af1bb2 0x27d410b40d980ba 0x98414b829305ae 0x19ac368807501b2)) (q (w 0x4d426140d980ba 0x12942c2837f0c76 0x1b4403a81850112 0x32c06940899892) (w 0x19ac611837f14b2 0x2c3c070805d01b2 0x29b2065c0d91892 0x32c0c280890b0a)))) (q (q (q (w 0x3aa02ec05d01b2 0x3492044c2970312 0x385429c80cf19d2 0x1f643e889c71292) (w 0x222065c8870c8e 0x31aa044c297030e 0x21ea067c2611142 0x72424e40d997fa)) (q (w 0x142c00440e18206 0x22a2004c1e504de 0x3ae61086710a72 0x18c059c0b310fd) (w 0x15c4278d670e6e 0x2a1c46881291892 0x3694044412980ba 0x12941d1839f0c02))) (q (q (w 0x33c094805d0cd6 0x128a044c0570252 0x31cc0b98b97127a 0x22403984e10a7a) (w 0xa5a044c05d00ae 0xe2c1cf8da503a6 0x17402b804f094a 0x1b4403a866b0bba)) (q (w 0x5d431d405d8112 0x1f4439b80b280eb 0x5c2044c84f0c8e 0xa9c0788191005a) (w 0x5444278cb31ae6 0x40c068828d0c4e 0x1f4439082770462 0x223c02b804f0c8e))))) (q (q (q (q (w 0x2ce02e897f0676 0x2994067c28d1d59 0x872059c05d0166 0x872065c8870196) (w 0x190c3e889490386 0x32e44380cb0c12 0x32a068c0e10941 0x15c02e897f0166)) (q (w 0x7544bf40b3809e 0x3865f8887a8197 0x191c3e88949110e 0x15c0278163111e) (w 0x2cc065897f0676 0x32c02e40f180ba 0x258443f40b38166 0x223c6ab87d11292))) (q (q (w 0xcec02b80b3110e 0x282a059c0f100ba 0x220445089d5019e 0x6f2065c05d00ae) (w 0x2c5c2bf80e9080a 0x25fc06585f90166 0x151c57a40b380ba 0x154444b88b10762)) (q (w 0x32e32387d10e6e 0x33e4068bf11031 0x2ddc218814f0ad5 0x2cc1a184c5093a) (w 0x35ca074c05d12fe 0x3c608181511b92 0x4a602e897f0462 0x2bdc2aa83af017d)))) (q (q (q (w 0x30e40df847b125a 0x221c403886310f6 0x252439b812910ee 0x13c07486470fa2) (w 0x4ec02e833b00ae 0x3a602e83430682 0x21dc5dc861f10fd 0x191c55887d9138e)) (q (w 0x15c0278887015e 0x3c4252412981d2 0x1744bf81290746 0x4d617d850281e3) (w 0x2fc34e83790d62 0x23a45fe8bef0106 0x155431e87750e6e 0xd4c23d87d30fa2))) (q (q (w 0xad43218cdf06aa 0x201c43f886310f6 0x4a430480f1110e 0xcec02b804f01d2) (w 0x1e82041c05d12fe 0xd0c3428c130866 0x182c05f40e992fe 0x15d44ff807d06e6)) (q (w 0x1554450888104d6 0x1f4c3d4898b08f6 0x190c3e887370a96 0x1cdc5f7818d00c6) (w 0x190c23d87d1028a 0x21fc431887b056a 0xcec02b804f100e 0x2cc04180e900c6)))))))) (q (q (q (q (q (w 0x984041814300ba 0x20e6ec807d8166 0xe1c16c8d0718c9 0x2694593834f04c2) (w 0x2524041887f056a 0x221c43d86470fa2 0x2c3c1a0833b009e 0x20e02e805700fa)) (q (w 0x29bc5b58b030405 0x26e412b81230762 0x11ec5fe84670dfe 0x21dc43f82b5109e) (w 0x105c19d886310f6 0x1f4c3ba8063015a 0x1cdc39087d9138e 0x191c3ed87970fa2))) (q (q (w 0x62c0418b0f1bb2 0x13c02e897f00fa 0x15cc48d405d80ae 0xe1c0b98a6d094a) (w 0x191c3e9898b00ba 0x13c02b807d00e6 0x7600e8926809f 0x17644786cd110d)) (q (w 0x1f6659821f0205 0x31a041c3d11cb1 0x93c5af40b3809e 0x232443088b10aea) (w 0x252400581b51096 0x532063cd570fa2 0x3b7c58d40e99592 0xc9449a824f10b6)))) (q (q (q (w 0x3a41c580db0cd6 0x29942628051093a 0x355c3e9898b018e 0x36e059804f0016) (w 0x7dc605801113f5 0x19cc41f88550a9e 0x2c0678bf1139e 0x240401f868a8023)) (q (w 0x4e40fb85790d36 0x30842a4892d171e 0xa14102887b08f6 0x20e418e824d0506) (w 0x1ac1b88011069e 0x2c02883d103de 0x1dec299401181ee 0x4e427f81f70d16))) (q (q (w 0x21ec23d8c210a92 0x12842b3811b01aa 0x3dc2ab84870022 0x19a444380e1111e) (w 0x36c059865b0da2 0x25243e987751322 0x190c3e887370e42 0x174a008c04f0016)) (q (w 0x1d442bf8a890eba 0x181411781f71da6 0x11ec61085490272 0x21ec20b82f30b6a) (w 0x33bc48380e10196 0x1ae44780e0807f 0x25243e98775007e 0x2c32187d10e6e))))) (q (q (q (q (w 0x36c0598011110e 0x36bc55b4011809e 0x54c08c8c69074a 0x2994262849d009e) (w 0x4602b80db0022 0x31c01fc23b0941 0x31e00884d9009e 0x136401fc04f007d)) (q (w 0x8c0e240cb8022 0x712067c6d103de 0x33c08c833d190a 0x1ac25080cf87a2) (w 0x2524063801109b2 0x13c6ab87d10196 0x1f74335406b910e 0x31e6778c2f044e))) (q (q (w 0x15c0088a8700d5 0x1ae12e849c8023 0x221c00884dd036a 0x2c32087d11292) (w 0x272c03d40cb809e 0x4434407b89ba 0x1ac5f8854f10aa 0x1ec4478b270ce6)) (q (w 0x32c00884dd015a 0x1f4439089490fa6 0x221c027800b0c82 0x13c0058e1e8003) (w 0x440008b8b0716 0x296461f85d88197 0x2adc1a2820b01b7 0x1b442fd807b01c3)))) (q (q (q (w 0x1d245c580710196 0x6008804f0002 0x1ee36885fb01c1 0x24d2000c00100ad) (w 0x2a7408140cb864a 0x1a460e80090062 0xe7c335820d185e 0x12740388cef044e)) (q (w 0x4426e8cfb0372 0x9ec06840098002 0x1374027800b0012 0x13c41c40098022) (w 0x6e43848d3681a3 0x1c406586d081c3 0x3845518cfb00a2 0x13c005800901a2))) (q (w 0x221c000801109ba 0x2a1c000400980ae 0x93c69440018012 0x2c3008435109e) (w 0x13c41c8c131482 0x6b40008c49064a 0xc0570002 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139103322153142),(3,2878016373708952977426),(7,2804202367019250974748),(9,628949710585616621939956318357),(11,905324692453531801),(12,140203437547703),(14,7342504655672191127654877200924702),(16,224855228514332),(21,222656339492894),(23,70729097265500169579045018),(26,13020446739),(29,1878069770197835800),(30,4464535452037144838166),(31,1139529467275968602),(32,968374537346678937),(33,106663500767381),(34,208922242687067),(35,17249042656),(36,8781695138458473423048),(37,106664641708183),(38,106664641708187),(39,16980287669),(41,11363739314099469885459),(43,120),(44,12215058489),(45,11363460092572981239833),(46,1720514711337255094),(48,12544222867120810532893),(49,2089050),(50,628929761796811337279447785608),(51,118210050842777),(52,959373384130699413),(53,118761551626330),(54,123153691680859),(55,846777347407585433),(58,1017931727581552821),(59,69294386143263521331510578972994191404),(60,68310987331318183577854115),(61,76473228961168178642583708),(62,9335110964320876855386),(64,15638003880),(65,7859227316087868842136),(66,756674562896650293),(67,977398781112287384),(68,67707741924621484657696824),(71,258939178702202325179195194512372959044923100238118935),(72,13422755912),(73,123159530152027),(74,138554169589796),(75,9408686257138436579481),(76,12080586809),(77,124806852157593),(78,626461739957447016202626285720),(79,68010010412641923806544030),(81,15704457322),(82,7896035226495780937880),(83,1769969085221101591),(84,208922243399805),(85,128650981294130),(87,17249059040),(88,15033368672),(89,1139527817136111706),(90,29017208394613598349262876),(91,17249059068),(92,7010587004609114611861),(93,117111142949015),(94,633893309866169346147933798558),(95,26297014565956549695709207),(96,101717040758936),(97,56831393084210936064440901572470833205),(98,19948530550873675889049618),(99,626468390008802693632040067226),(100,106665178579034),(102,28413114451216253611106333),(103,5132031526832190223479574386376853),(105,1148547111153352890),(107,237708971168674597678637924370),(108,1540348726815187014),(109,8707921660866949849258),(110,64382236690005368275009700),(111,210015244607550),(113,110513200980137),(114,1008924528259301526),(115,102814874558554),(117,14094321396286896324699),(118,102815008776282),(119,123159664590943),(121,905324692453531784),(122,878304192523100251),(124,13557252186),(125,118209782292633),(126,777511577262194832877031866391),(127,57491017589530227767376192838092308498),(128,229256563482677),(129,1654874),(130,1585320401457192989),(131,6896328777757587974243245244186668),(132,544982289659494429),(134,314474553374898513669599436824),(135,927844889882189994),(136,123157382897721),(138,130856313708710),(143,15772180570),(146,64382716314359583691055253),(147,199020128329818),(151,115463853326510728799469599),(153,1144053408606937269),(154,856682920299920851286540902451),(155,77077728922108871745126600),(156,14094852773211485650975),(159,77076917053675704140742808),(160,129206375243866),(161,140202162446514),(163,129206240960602),(164,195720251088969),(165,129206509461594),(170,873801142919979098),(171,927853687049044059),(172,107605835413450544845873187),(175,14094681636423095124008),(176,199020128329802),(180,945901042652929911204654571550),(181,945824576286716071671379591198),(183,126039851603113134181433451),(189,963886876610805810),(193,22971509232241996432949276),(198,15772082357),(199,1013428127148654750),(201,1044936280902090915),(204,1342130966160039973),(205,471007622323589949884429668317641587621909),(206,14094321396286896169022),(207,14499532691390863786007),(208,842274297670394025),(209,1032474637709154357225894404147),(211,10330856755609085313032),(212,927844338582708382),(214,140204713009377),(215,9408911458012673777851),(218,1720503714878316635),(220,117111747322009),(222,1058470170266607778),(223,210015244214319),(227,124808865194133),(230,7416419876731041923236),(231,1697974170996957291),(232,7748727257968783166559055533113410),(235,15772278874),(236,129758144356442),(240,544996035299909705),(243,38388007003777838734712872),(244,11216192414994267471912),(245,881445951772531728233001189404),(247,1058449279075770522),(249,71939794188743395593388122),(250,14463967798671442690103),(251,215512802779166),(253,11584834533905444216858),(254,130857454346403),(260,68727597400120),(263,8670992148869508694197),(264,60154260318906063223797990903155015722),(265,139654957105242),(269,107603031922717144818294820),(272,117111545995459),(273,115463336817676664395079716),(274,139104060276917),(276,8634085099339497635896),(277,4686017990756787773496),(278,1071965575247716521),(282,14021128846213328314451),(283,1783452393560965160),(284,628944572244982827601775485086),(285,98966248267866),(286,8781618561870101667991),(287,1540278906819960863),(288,15532703504998559531061),(289,12215189561),(291,376),(292,1697996713200631899),(293,172884214037657868051295385091934167220252),(300,972894630185443493),(301,8265105217608932647033),(306,117111411343450),(307,139654957105340),(309,113945723097181231442944056),(310,131405465510039),(312,124834024422115639682359330),(313,15385147566257502584885),(316,1148557008301416631),(318,36573142359167619555549221),(319,66527634923599),(323,1697926886896394299),(324,819721659816230971),(335,1022576859312876617302698024990),(345,492747146377226122766426051674968863113244),(346,15034138719),(354,115463853326546462927396895),(358,1603340848153141321),(359,544964695325745172),(376,1071980969417171119),(378,8458532399486749428206336433643570),(379,76171108344370895294890181),(412,199018987479114),(420,972894630990749858),(422,8744810637167464710316),(429,2877975834164675854366),(433,17114292399),(436,2454438986107435468576751819800606),(437,4686036005156035502171),(441,1540282755446251587),(445,1468227909583437895),(446,1540278907021287455),(451,959367338091905177),(454,309521582631545741180110340121),(456,29017208394613598349279262),(459,1540282755446382662),(462,14315051745353585434690),(467,1860056470931546191),(486,102762089251004096147169351),(488,98966449619093),(490,1657393389731422249),(491,8302007721203085123744),(492,207265324687402),(493,1049456374747553989),(494,71032730740510171787002023),(496,208915598680155),(498,1153060608532758708),(501,14430027799),(502,7859159751647963717785),(504,9372081019710080008285),(507,1711491012092592219),(512,208915598581837),(516,92369178271801),(525,544989986441961492),(532,195719647174733),(542,1657385693016088624),(543,208915598319661),(544,1720514709994455131),(546,195720250826793),(557,1585320401255915597),(558,13135613073079688339529),(560,139103925870749),(561,945824576950983527901086203934),(571,216059739791394),(572,1878054926387961875),(574,14497259589),(575,213860850753570),(582,1540292101295194191),(598,117661368910023),(599,1860045475479511093),(602,4464553468634677567541),(618,14430052505),(627,8301940156211544694937),(644,9371954913422284636255),(658,1044938479925371049),(664,94902964501753398823133203),(670,959377233696678041),(680,572023679237087288),(682,227054654545955),(685,1053958869560975444),(688,29017651170518961222033452),(702,208915598368813),(714,26039132188),(715,140204712927419),(719,17114521783),(723,968378385771700377),(731,66527701893168),(732,29017651170518961221894172),(742,8265105231898758324310),(753,871613154393567495822409670677),(759,1603328201487392809),(761,1711570176929808429),(762,1603350193397997645),(765,139104127639708),(767,1071985916682657955),(785,1071980969618497705),(795,1657394487229800489),(798,1860056470931521615),(802,4464548965035050205204),(830,1148557008972816567),(843,213859441066002),(844,972895731039404229),(846,26374594578),(847,218257487577106),(850,224855362748446),(856,227055728476210),(860,6287735160944980050885271418634268),(861,217708402933788),(862,218259165700130),(863,222656205258780),(865,213860246470686),(866,109411771653782902739001379),(867,217708537167902),(872,139103993036956),(875,27505866598602031528951835),(880,3514649),(881,229253677752355),(882,1878047777616207907),(883,3219739),(884,11437553315291949621270),(890,544982289659535380),(891,4464494916890578559001),(893,3252519),(895,104575662488404121520398365),(896,59152836550375828698353982977071194140),(897,3481897),(899,3219755),(905,1517740015546105896),(907,71939646574252363768848542),(912,3383607),(917,4612231001816760426552),(918,3416379),(921,3219773),(922,2804179850670448672796),(923,3383639),(924,1071985919098699949),(927,3219781),(928,3252549),(930,3252551),(932,118211795427476),(935,3187019),(936,3219787),(945,544986138151632969),(949,71637488735172821102379162),(954,3416411),(955,544996035299770424),(956,229254751731762),(957,3219805),(961,13020618931),(963,1603340845535633449),(966,210015244394575),(971,3514721),(974,544994935116857380),(975,3449189),(977,129205905178782),(980,3416427),(983,109964384485466),(985,6789217068525479542932),(995,1540282755446284355),(996,9298230999068712730826),(997,905327990988415126),(1003,959370087005331609),(1008,1860056470931300383),(1016,12618144953603627343897),(1022,116556621914203),(1034,15101255881),(1035,544988887333380116),(1048,138552692940891),(1050,972894630990766259),(1059,210015244443727),(1070,16040943774),(1071,15168192693),(1077,104575551794423932041486355),(1095,139650460467263),(1096,1531292598487629901),(1098,117661972283475),(1104,1917037),(1113,195728774594613),(1114,12544740816812556042293),(1117,17181958331),(1131,6936795524714514554937),(1136,1071986469458452675),(1140,215509513912350),(1145,1720444884026351671),(1149,25692477869176789232009237),(1151,2804125800877313556508),(1152,216059135492124),(1153,2878034374362090684444),(1157,1925298),(1160,1013427027301310612),(1166,140201558532283),(1169,563016479579480093),(1170,8560307164884369817766),(1171,199018987479082),(1174,1540300897656692758),(1177,14316276724451961643036),(1179,118211795820694),(1181,123709488275663),(1184,4464553463685130420277),(1188,3383679),(1189,4686017981958144327735),(1191,3416405),(1192,544986138151632964),(1197,100617462030486),(1198,25703686200),(1203,3416445),(1210,1711436583984865309),(1216,210015244378174),(1218,3449209),(1220,118210990121110),(1221,3416421),(1222,15772115127),(1223,572023680512278584),(1224,3416373),(1225,25502392380),(1231,69827109437502),(1232,1148547113166758089),(1233,9298167936026592124982),(1236,1071984269831102633),(1242,25502392412),(1244,1585320401457192992),(1250,15772115125),(1251,3481969),(1254,945879890103870767649855569975),(1255,69827109306430),(1256,3121273),(1265,68727597793372),(1270,1603340847549161545),(1274,15772082339),(1275,213310356422684),(1276,1071980969618620585),(1277,11437526295343385714710),(1279,23891632196),(1283,195720251088973),(1285,14295400517),(1288,1603340847549096009),(1289,1657385143260422217),(1291,1720498217320177774),(1295,195720318378020),(1296,130855172759715),(1301,9335124487216131694765),(1305,210015244607582),(1307,12986944727088997507152),(1310,1531277205727518793),(1312,140204712927405),(1317,93095110340545198871167012),(1321,195720250826797),(1324,13624737989),(1326,563016481123303480),(1328,65289853400927223680278664),(1329,68727597662264),(1330,123709488275604),(1334,15168102581),(1337,12214247475),(1339,572015983058468937),(1346,202318529019984),(1347,14430150857),(1349,15168135351),(1350,210015244501039),(1353,195719646781476),(1356,109959283826773),(1357,38386272807148185243189276),(1361,102266796671027),(1368,140754468823221),(1370,118761685704857),(1371,112712626946228),(1373,106398090135930782821769248),(1376,1720444882482815007),(1381,104465886896278),(1382,1720475121737383995),(1384,855785096552530089),(1385,107606351922296704683540516),(1393,17114685630),(1394,563016481123041336),(1396,1711436585126076507),(1400,128657088421972),(1403,1540300897656692806),(1405,130857655910566),(1407,1720444883153936415),(1408,1720444883153903647),(1409,11437481256048577101871),(1412,3136257265096450080786),(1413,9335110951675620638893),(1415,118211795656857),(1418,15772180658),(1420,1720444882952609847),(1421,195720318378052),(1422,13135225823437870047300),(1427,1720477324451766366),(1431,337809559236395026),(1433,208915598680141),(1441,1531273906789957709),(1443,11363460092572981370921),(1444,8781695133509798379657),(1447,26106159122),(1450,1022434225750974632),(1451,6863008520379243937848),(1452,544994935116832809),(1457,129758144192687),(1458,140754468823227),(1460,115463853326510728799469615),(1462,68727597793340),(1466,210015244525647),(1467,118761685704863),(1468,1531271707766530077),(1473,1531271707766693965),(1476,140204713033953),(1479,66527030820914),(1482,1720444882952609823),(1484,544996035232661560),(1485,544994384287301682),(1486,68727597662268),(1488,14227824723),(1489,213860716535842),(1490,11363577187812761837597),(1492,1486237360290619461),(1496,14021128846211247677481),(1497,11274723365),(1499,128657222557782),(1500,15704514671),(1504,1603340846676647972),(1506,123153825914971),(1512,1711436583985127484),(1513,164712784203381060304669810682378391371804),(1514,1139513522209980564),(1517,118210990366873),(1522,102266125508775),(1527,1540284404982276118),(1528,1720444882751512638),(1531,195717969240100),(1534,1540284404982276166),(1535,117658147291287),(1536,7932955736791659724959),(1543,2804202359321729925138),(1545,140204713017569),(1551,66527634800690),(1552,1720444884026613847),(1554,12987079838376353505357),(1555,66527634686008),(1556,623993719630913865353629384876),(1559,13020651699),(1562,15168135349),(1564,227057674674255),(1567,124808261599429),(1570,195721459228708),(1571,66527030706212),(1572,140204712927420),(1573,8121049124),(1576,202317388046415),(1577,210015244181551),(1578,911225422667816619547975811120),(1580,123709488275652),(1581,1711436583582212125),(1587,15385413319322950934635),(1591,11437233557519181594646),(1593,7859159751647963676825),(1594,103912238424172),(1595,139104060137653),(1596,11476992165),(1600,846779546430947482),(1601,4612231013362437890104),(1604,1148520721666203814),(1605,1324112719359836199),(1607,11437553315291949621286),(1617,896339318498755681022972084266),(1623,127556973519006),(1625,1261658),(1634,88521290481813),(1636,963877533245440151),(1637,7896107292886314451095),(1640,860289794953273506),(1642,1013427027838517396),(1645,9335124487216131555484),(1652,128657893728352),(1655,139101912670395),(1661,123709353566356),(1664,855784546662473897),(1667,104465887043753),(1688,29017651170518961557438492),(1689,1711491017931202668),(1691,139104060276923),(1697,963886880972759098),(1699,15973531811),(1700,139651869827258),(1707,206720401080441),(1709,138552223965370),(1710,1058453127299514548),(1719,963883583378350277),(1720,968380584794800279),(1721,959373385405841557),(1732,15168192695),(1745,824258248953856148),(1746,13020602547),(1755,208922913775708),(1758,106664641708181),(1764,1482915),(1772,123709353795737),(1774,102266662002749),(1778,1058463023441027221),(1782,98967321829435),(1789,1062978718501658782),(1790,8634085149369223168093),(1791,15704498285),(1793,13020651683),(1796,1053952272491208776),(1800,92367097372727),(1801,100066833408057),(1802,210022425419870),(1803,227064855650398),(1809,13135135721761327120452),(1810,8265096208206829166646),(1819,1917027),(1822,10805797016),(1824,210023767457854),(1825,8265096218102433816648),(1830,1720477324451766382),(1832,14021056788617881100317),(1838,102761830983068566870712357),(1840,70729171052474814881349786),(1841,954852741670437013),(1842,1860040527677186101),(1845,117111478722713),(1848,76473228907116186484154521),(1851,968380583385440407),(1857,9298212978621948969053),(1865,15704825977),(1866,229263878766666),(1870,195724143730795),(1872,1144030867007455301),(1874,14027415752),(1878,117110136520853),(1886,116558635663509),(1911,140754468430005),(1930,1144045712696787135),(1933,900812289283104805),(1945,1071985917353828522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2451806 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cc004c2490c7d 0x2c4c680008017 0x44c3d784a48023 0x8ec25240b38232) (w 0x17ec10580db0197 0x1f40598ab7068a 0x8b43ff407d809e 0x18142bc82cf017e)) (q (w 0x1de41d68839151a 0x1524610892d0c7a 0xdc443d847b15ee 0x242c2bf8d89049a) (w 0x1cdc4a4804f0002 0x1f431f87d10fa6 0x2ce44380110016 0x3ccc05fc6050881))) (q (q (w 0x46c07a802d03e2 0x128466a8567001a 0x8c0598051094a 0x252433486d1004a) (w 0x4403e863f0fa2 0x14405940238016 0xb423680bc8167 0x33440f886630062)) (q (w 0x3ccc470873917ca 0x2fc0068c3f14b2 0x2adc05984a519aa 0x2524000807d0046) (w 0x2c027863f0fa2 0x71c545400b8022 0x2c67d80010023 0x40c03d80088047)))) (q (q (q (w 0x12740388a590046 0x2c26e804f19f6 0xf44063400980ae 0x12741cf83a3019e) (w 0x2e26c84a10022 0x1fdc4c280990c85 0x13c01f890b036a 0x28841ed85a28023)) (q (w 0x6ac05c8d491e2a 0x221c0088069038e 0x441a804f0016 0x136424e839f0942) (w 0x136441a890b0012 0x2602b80010012 0x1e0a005c2dd002d 0x15aa008c90b022a))) (q (q (w 0x2ddc662849d0d32 0x40048a65098a 0x8c1eb84ba8047 0x13145bb8cc5093a) (w 0x8e0048a650002 0x2401184c51569 0x19f41a640098002 0x312413c8a411826)) (q (w 0x602780010012 0x28c05880ef14ed 0x410940098122 0x190c3e88949036a) (w 0x2d94443804f0222 0x2d940048001015e 0x2600080af110e 0x7c2011c04f07c9))))) (q (q (q (q (w 0x223c3028f3305e2 0x221c08889cf131e 0x1424006837f00ae 0x129452c83a5187e) (w 0x8642fd81190226 0x8c3348665156e 0x2400080af009e 0x40c26580828013)) (q (w 0x24027806b1966 0xb60008bc50047 0x12f41e28e031ced 0xb470a40318976) (w 0x13c000811112ba 0x2bc5b2402d80ae 0x221c0168001007f 0x4445e28b56805b))) (q (q (w 0x1ae70b87d080d3 0x181403581a50021 0x218c12380850456 0x2f1443f80691072) (w 0x2402780010222 0x221c02b8023005a 0xe8c0dc80ca8013 0x24027826719de)) (q (w 0xfec07f40118002 0x220423d81d10006 0x21ec23d863d007e 0x1dd417980090796) (w 0x8bc33787370fa6 0x1f444a4819d01d6 0x402781110c86 0x2a1c008800110fe)))) (q (q (q (w 0xe44380570012 0x4600082b51c29 0x1e0c011c1470441 0x240088b271216) (w 0xc3e88949056a 0x13c00081110c86 0x1b1c3a2837a8023 0x2ff423d848d0ef2)) (q (w 0x218c43d825106aa 0x674075887f045e 0x252439b80111072 0xf2c32187d30fa2) (w 0x408880030012 0x15c0048a87009e 0x22c0624003910e 0x21ec044884f015a))) (q (q (w 0x69445940098242 0x9a44c68361057a 0x414371807f0012 0x11ec5f787c71372) (w 0x21ec43b887f056a 0x1f4c4c5883900c6 0x1f6c3cb87d10e6e 0x408880030c82)) (q (w 0x17b45084011809e 0x460088056805b 0x30bc110840b1239 0xad201fc90b15c6) (w 0x95400340698002 0x33a460f837304d6 0x1cdc25888bd0452 0x190c3e986e30fa2)))))) (q (q (q (q (q (w 0x22a423d83cb007e 0x2cbc281400780c6 0x1604730803501aa 0x9a454583611596) (w 0x29cc055406b80c6 0x1dd41e586e300d6 0x1fc23d84b10fa6 0x190c3e8873717de)) (q (w 0x1c1b1803f00c6 0xc03488390022 0x21ec000804f0222 0x9a40a1400780ae) (w 0x1af458182368023 0x294c5cc85b702f2 0x22846258c1f088a 0x1c843e9898b1102))) (q (q (w 0xfe12786410fa2 0x4540c883eb18dd 0x242c30b8c2f078a 0x21fc4278467007e) (w 0x1c8441c806310ee 0x408886410fa2 0xc0038011009e 0x1e02b8007150e)) (q (w 0x11ec43184af1101 0x1c001883900c6 0x408886430fa2 0xe72008c87b009e) (w 0xfc34b846508ce 0x312c4278c2702f2 0x120c240887f1102 0x121c0888aa30156)))) (q (q (q (w 0x442cf883900c6 0x13c00080070006 0x9422881568023 0x5b46a38cdb0bb6) (w 0x242c2bf861700c6 0x2aec4dc83b2804b 0x15dc34e80090e86 0x15545fe8bef0dfe)) (q (w 0x218c43d82b51cca 0x1e5c43f8025006a 0x1f443ed87750e6e 0x20e403186430fa6) (w 0xc6ae80010222 0x26008804f000e 0x185422d8a0b1265 0x16543d881e11606))) (q (q (w 0x399402d8b4f0d3a 0x218c427880710ee 0x1c843cb887f0e92 0x1f443ed898b1322) (w 0x12c49b86410fa6 0x18ec01280351b7a 0x20e4031866d0012 0x15fc2da80010222)) (q (w 0x1c0018d5d1546 0x1642004c011009e 0x27dc34b81791416 0xfc0c08a92807f) (w 0x262c4c8805b005a 0x1d2443b87d3100e 0x218c43d89370c82 0x242c0128dbd0096))))) (q (q (q (q (w 0x18c4241847b0902 0x20e40318d5d0012 0x13c0008111000e 0x1b5a004c0030022) (w 0x140c27e8b470a22 0x34c11683f51042 0x1de41d685771216 0x94423d8bfd0dc6)) (q (w 0x218c43d887f056a 0x1f444c887750e6e 0x242cf86430fa6 0x444003883900c6) (w 0x4430b804f0002 0x1daa000c0570006 0x72001ce631d7a 0x37c3038c510262))) (q (q (w 0x443c40079466 0x1a008ca990013 0x5e43d489c71292 0x1f4c3ec87d10302) (w 0x7604c86410f3a 0x96578883d0aea 0x4602b80111101 0x66431985310d39)) (q (w 0x2e3a016cbc113da 0x39c0f7403f8d3a 0x51c67780290192 0x202025c1030282) (w 0x1de417a8c8b0362 0x28ac025404f8542 0x16e2fd81f28097 0xf2034c69d13d9)))) (q (q (q (w 0x8e201ec553011a 0x1ae683895b027a 0x39c2038c4751685 0x171469b407b9b4a) (w 0xcc07680f90282 0x15fc025861b0c32 0x1a62ca806880fb 0xcec04e806f0da1)) (q (w 0x51c026406f84d2 0x40c65989f51216 0x5040738028809b 0x218a014c1031966) (w 0x1c1c03e8595005a 0x4e430781f70d86 0x2fc437a81090ce6 0x262c2da84731872))) (q (q (w 0x1cdc4a487d30e5a 0x21e41cc863f0fa2 0xdc34e402d8002 0x12d44fd86f511d2) (w 0xa441c8475058a 0x183c2bf8a2b186a 0x1c844a486050c1a 0x443c863f0fa2)) (q (w 0x1540344037909e 0x1bd408488e90d86 0x19c23a854f100e 0x1f4c4c5803700fa) (w 0x2604016887b0732 0x252433a86730c1e 0x443c863f0fa2 0x164192807a806f))))))) (q (q (q (q (q (q (w 0x51c18188391c22 0x40c09582c5025e 0x95c33a855708c6 0x7ec4fb4055909e) (w 0x1d8c08486c309f2 0x15403884750a9e 0x21e41cc884f04ae 0x15633a89810002)) (q (w 0x7ac31981f905fd 0x24cc2f789ed1782 0x1b0c27c89f70b2a 0x11d42a787630212) (w 0x218c02a804d00e2 0x260433a860f006e 0x253c4c5802d0ce6 0x1c844a487d30e5a))) (q (q (w 0x21e41cc863f0fa2 0x11cc14f402d8002 0x20e40848932806f 0xa461a807108ea) (w 0x18342bf86c31456 0xd5c00088790c0a 0x1f202ac84f06b2 0x7fc5e040699842)) (q (w 0x27dc03dc5950c56 0x11d42a681090d86 0x154338807d00e2 0x262c427835706b2) (w 0x1f644e387d3129e 0xe6431f87d11292 0x156016800110f2 0x19e37b8067100d)))) (q (q (q (w 0x12c1be847510f6 0x1834307857f06b6 0xbcc00088790c0a 0x11d4033404b8536) (w 0x12c034887b0052 0x9a4585806f1072 0x1f4439b894900aa 0x443c83990c7e)) (q (w 0x2082014c02d069e 0x24cc2f788391a0e 0x1c423a80cd1536 0x183433786c3009a) (w 0xe643e9894f1316 0x1f444a481bf069e 0xd5400088790c7e 0x1b0c03d8a9a8097))) (q (q (w 0x1c423a854d0212 0xd540258671009a 0xa44478863037e 0x253c4c58399005a) (w 0x25243ec89c70fa6 0x443c863f0fa2 0x15c443801110ee 0xa65dc899e8023)) (q (w 0x18fc1a7816f0fa5 0x221c5dc88810052 0xb8c001402d80ae 0xcec1318bd50522) (w 0x96012889e8007 0x1a025c05f034d 0x9043d587bb0fee 0x312c2ba82530302))))) (q (q (q (q (w 0x220441c8473183e 0x7441f404d90f2 0x221c02688ab176e 0x445082f300ae) (w 0x1b94003401d805a 0x1e341cd8390800f 0x72016c777184e 0xf6200ec011102a)) (q (w 0x5ec431863f05f2 0x220430385750052 0x221c02b801d0002 0x3404050818e8053) (w 0xb415f8409056e 0x9841a783550b4e 0x155c72680df037e 0x6dc389402d8796))) (q (q (w 0x10dc0ee81db08d2 0x58449386290c56 0x271c5038a1f0c82 0x1fe43cf89850f52) (w 0x218c01687f70fea 0x21e45dc88811142 0x11a2016c3cb0aae 0x1f44210839304e2)) (q (w 0x263c61381790876 0x15d43ce87770c82 0x228404c883910c6 0x155c43c8bb91102) (w 0x15c443802d0796 0x44000801d0052 0x4e401b835a803b 0x183c03e854917e2)))) (q (q (q (w 0x252423982f30c1a 0x21e431f87d10e6e 0x1f444a480690002 0x15c00e887b0c7e) (w 0x16c01382248053 0x29c0bd40278bf6 0x1c8443d82570dd2 0x4d2016c63f0fa2)) (q (w 0xdec1d9817b06f2 0x11cc2a48bf115ee 0x1f4c3ba887b10f2 0x18fc3e887371292) (w 0x188c0c68dec809b 0x139c01340558afe 0xb404c8e1300b2 0x1d1c0268055109e))) (q (q (w 0x1cdc09c81f70d4a 0x18fc2bf87d11292 0x218c239860d0c1e 0xf2c000887910f6) (w 0x1814014801d0022 0x201c0258838804f 0x2c68387cb002a 0x2646f683cb0362)) (q (w 0x18fc3ed86e1031a 0x1b0c359800110f2 0x39340df8139069e 0x252439b83a70ce6) (w 0x218c239863f0fa2 0x4013887910f6 0x56014801d0022 0x16bc0d280e31249)))))) (q (q (q (q (q (w 0x5402b401d8afe 0xefc57d4015910e 0x4440a8014804f 0x565c180b48023) (w 0x227a014c0ed1965 0x15d44a0402d8aea 0x2c2472e85908097 0x44099404d84aa)) (q (w 0x16e19d866680ab 0x271c3e987a9000d 0x6043e889490fb2 0x221c41c88811896) (w 0x44417986430222 0x1e1798887004a 0x4400085dd00aa 0x16c4508006804b))) (q (q (w 0x400880af004a 0x965d48160800f 0x77c4748477183d 0x2bfc0df867305f2) (w 0x1f443d48949124e 0x218c13f863f0fa6 0x21e443f8bb91102 0x40088007110e)) (q (w 0x262c01289fe800f 0x1c02b40258f52 0x156008887e800f 0x21ec23987e1053d) (w 0x21e431f87d1056a 0x16e00888870002 0x1c00880af1561 0x13c4c480e480bf)))) (q (q (q (w 0x27ec37e847700fe 0x19bc0fb802b0dca 0x183c30686050a8a 0x2d94431402b849e) (w 0xaa033cb19009f 0x17c41c80670222 0x1c057888700b6 0x1f4439089490fa6)) (q (w 0x4400088790c7e 0x285a015c84f00aa 0x16e31f87d11292 0x221c0158acd009d) (w 0x1f444a48007015e 0x240a015c0110c7e 0x5fc0dd8139048a 0x2ac4088883900c2))) (q (q (w 0x2bec0c881a51042 0x11cc1cb8c25075a 0x1c05782b510f6 0x1f6438187d3129e) (w 0x1e5c3e887371292 0x443c863f0fb6 0x1834302802b00aa 0x18600888870c1e)) (q (w 0x3ec5e981811495 0x2141288ba50dca 0x25243e9899115fe 0x20e443c863f0fa2) (w 0x17c088804f00cf 0x221c306860f00c2 0x440008007015e 0x19a02fc02b00aa))))) (q (q (q (q (w 0x18fc3e88949037e 0x44402d8543009e 0x1c01580af1562 0x221c000805500be) (w 0x252402f86710022 0x15c443863f0fa2 0x17a40be858e800f 0x1a1477740118aea)) (q (w 0xe4c1fc80d68057 0x5244ff833904be 0x1c43148881183e 0x253c3d489c70aaa) (w 0x1f4c3ec87d11316 0x18c43c84750c7e 0xac4318b890c0a 0x304c2ee85570002))) (q (q (w 0x1c3428ab1000e 0x303c001882a8057 0x146c23c846118ee 0x144322849310b2) (w 0x1c419d8bd511ae 0x312c0b98575129e 0x1f4c4c589ff0726 0x11d460f824d0c7e)) (q (w 0x400380630012 0xe44088630056 0xc44084750511 0xe00380630012) (w 0xcec1b080970139 0x13e13080070002 0x97c597814301b1 0x24c43181a30aaa)))) (q (q (q (w 0x15d43bc89ed10fe 0x1cdc4c584751142 0x21e431f87d30fa2 0x1c440806304c2) (w 0xac001804f0002 0x18c00080928007 0xa027c0070056 0x66c43d4055938a)) (q (w 0x1da02dc475056a 0x20841fa81bb048a 0x16bc06981910486 0x16c4d083bf004e) (w 0x1dd438187370c2e 0x1f643e8839b0b16 0x254440b8b8f0fa6 0x218c43b82570c7e))) (q (q (w 0x11d43b1887f109e 0x18c000804f10f2 0x15401580070006 0x23a001c003031a) (w 0x28dc2f18373079a 0x124c29a8bfd17de 0x9e090850f0922 0x2202001c00300ad)) (q (w 0x11d441c80990096 0x165c431800300c6 0x15c0038009035a 0x1f4c53987788057) (w 0x106c142404b8c86 0x30c27e404f91f6 0x24c15a887b147a 0x1dd44a7804b10fe)))))))) (q (q (q (q (q (q (q (w 0x190c3e887370fa6 0x22d426a88768097 0x12c43f8093147a 0x44432187d3129e) (w 0x2e8441c806310f2 0xac003800100c6 0x167c44a404b8006 0x9c5f740558cda)) (q (w 0x2f6c15a887b0abe 0x24c45a8a3d10ee 0x1dd439b879710fe 0x1f4c3e887db129e) (w 0x44441c80630c86 0xc01580550536 0x2400080070096 0x12ac01f400180ae))) (q (q (w 0x1ba423181f70116 0x4bc1a8894b11e6 0x1f444a481bf0e42 0x3b401940038c86) (w 0x21a2003c1d71966 0x444240098fe2 0xae01d87d2804f 0x1cdc4a481390495)) (q (w 0x18fa01dc6430fa2 0x9f4623402b8056 0x2e8c5c782551612 0x262c49185f513ee) (w 0x18fc3e98967087e 0xfe32387d30dca 0x1de421f8c5b0099 0x262c4a789670dca)))) (q (q (q (w 0x15dc448804e8097 0x12a026c6310af2 0x190c3e986330c6a 0x12c026803e8097) (w 0x253c4c88967087e 0x315201fc6430fa6 0xec36182010eae 0x1f644e3803d074e)) (q (w 0x314c3e989670cbe 0xf632087d11292 0xe9c00a86370075 0x1f4c4a787d108e6) (w 0x5632187d9138e 0x20e40138099007d 0xe42a785028077 0xfe16783ff0073))) (q (q (w 0x2a1201dc03b10f1 0x12e47481f70f1a 0x16e201dc03b00ad 0x42c2c78429040a) (w 0x7041e78700809b 0x81412285930c5e 0x1c0c4e387d31316 0x147439a86410fb2)) (q (w 0x42c2a8828707c2 0x19043e989670cbe 0x1ba2027ca630bd6 0x78c19a835101fa) (w 0x1ccc3bd852f003e 0x4bc02586e70e0e 0x13431985750af2 0x65a00fc10b0bd6))))) (q (q (q (q (w 0xd446478b6902b2 0x240439a86f904ae 0x1c844a487d31316 0x21aa02ac6410fa2) (w 0x322c15082a50cde 0x1d4434e86fb07fe 0x15dc097804b0d8e 0x1e7431586310c66)) (q (w 0x17ac1028201188a 0x271c3e987751316 0x252462987210fb2 0x298c28e86410fa2) (w 0x42c2a8851d00aa 0x19043e989670cbe 0x2b4a02dca630bd6 0x15402582050e7e))) (q (q (w 0x7c0f385271602 0x1f644e3872d1316 0x1f444a48c530e42 0x1f4c4b3865f0216) (w 0x16c53185eb0c82 0x12e1398880803f 0x1565998bb11055 0x176a02fcf1b15a5)) (q (w 0x2ec42b04061828e 0x259c21f865f1042 0x190452e87d31316 0x190c02587d280cf) (w 0x1a601d84870097 0x7a2037c1d91bf5 0x2b4c542862f02fe 0x1c443ac874108d2)))) (q (q (q (w 0x147435f89010d76 0x262c2a885eb14c6 0x10fc4ba87d9138e 0x1c632087d312ce) (w 0xec24383cb004e 0xd6a03bc5571072 0x2a3449681f7033e 0x30845f886e3047e)) (q (w 0x1c5a03dc47b0a92 0x1f62bf8b7710ba 0xffc4818039059d 0x88c3188633169e) (w 0x388c0bf8b59071e 0x1f643818775105a 0x27dc3a787d11292 0x1f4c4b389751316))) (q (q (w 0x1f1c03d40398c82 0xfc361407b8a92 0x2fdc3188633169e 0x1dd40bf8b590446) (w 0x1f444a487d90e06 0x1d3c32087d31316 0x1f4162881c807f 0x18ac26284bb03ee)) (q (w 0x1ec01f815f104e 0x24044fb870d0072 0x298c038851d04e6 0x15442ab84870bd6) (w 0x1c844a487d9138e 0x25d408087d10e6e 0x19043e98967087e 0x17c428e8a5c8073)))))) (q (q (q (q (q (w 0xec0408038807f 0xe601380771072 0x24ec08781ed013d 0x220443d884f0bfe) (w 0x153c33a834f10c6 0x18140fb811d058a 0xc94386815f0c56 0x197c139807b1202)) (q (w 0xec24385eb00e2 0x1f644e385510aae 0x1f4439b87211292 0x259c21f89750202) (w 0xfc41c86410fa6 0xe601c81b1004e 0x9c038c06d14c5 0x17ac03340398072))) (q (q (w 0xe441c84870aae 0x2b4a033c0270076 0xec24383cb1766 0x1f4c4c5896700aa) (w 0x151408640778c82 0x79c0f0838d03ee 0x24043a0807700be 0x197c2b083330d76)) (q (w 0x121c2f58a6300aa 0x10fc4c580390076 0x9c32087d312ce 0x20e202ac0671072) (w 0x17e2ab802700d2 0x47401a81a91bb9 0x51c0a586c3169e 0x57c0b987c90e16)))) (q (q (q (w 0x164c302860f0c1a 0x105c2128a850c5e 0x13419985611a62 0x271c4a4843f0cbe) (w 0x1f643e8898b12ce 0x17ac53186410fa6 0x9c41c803b090e 0x15fc2ab80550362)) (q (w 0xd6000803900be 0x843aa80251101 0x259c4a4843f16ea 0x149c3e987d10a52) (w 0x121c53186410096 0x4e4307816a8043 0x18c4542862f108e 0x17ac0268d311152))) (q (q (w 0x215423f84b2804b 0x19d40fa89a9025a 0x5e42ac860503ee 0x57c569862f0c56) (w 0x24044fb87110e82 0x9459986bf0d76 0x121c1e585af150e 0xccc21f857f0362)) (q (w 0x21da012c5eb0cbe 0x1cdc012887f03ce 0x262c4b389c71292 0x19043e987d90fa2) (w 0x840d885eb14c6 0xe40138055006a 0x1852010c03b1072 0x1ed458188ff087a))))) (q (q (q (q (w 0x1ae431540258d7e 0xd61278025804a 0x201a010c021110d 0xb3c02980511222) (w 0x1e1c3198b4f0716 0x4fa01cc17f16b2 0x12e0d28c8905ba 0x20840258035109d)) (q (w 0x185c43181af0072 0x26444c5866d1102 0x1c843ec89c70fa6 0x21fc4fb86410fa2) (w 0x25d432f8273064a 0xfc080843f07c2 0x1f4c4b380270bd6 0x18c01d84870c82))) (q (q (w 0x163a010c0211072 0xd62fb865f040a 0xd2a01cc0010c05 0x4023403b8002) (w 0x11e00080b6807f 0x356a025c0011851 0x474140518002 0x156000809480a7)) (q (w 0x20c202fc0011345 0x417b40678002 0x1de00083f080d3 0x3002000c0010025) (w 0x154c5ca401386be 0x197428c889c80f7 0x264010407d95d2 0x1fe13a802180ae)))) (q (q (q (w 0x20e03f810717a1 0x21601084d90691 0x1cd2044ce3d0add 0x1b452e408b806a) (w 0x3764010406d9bfe 0x23e5878020811b 0x18c048c06714b9 0x2563fe89b48127)) (q (w 0x25e32087d312ce 0x26601082d70149 0xaca04ece6b0041 0x11cc1258a8d0c26) (w 0xcb443d887900f6 0x1f444a487a910c6 0x2b9408586430fa6 0x19c440809f910e))) (q (q (w 0x259c04f865c8143 0x37fc32187d31102 0x28e033865c813f 0x842bf802310bd) (w 0x1cac728803c8047 0x17ac42688691a86 0x253c1e5887510ce 0xf632187d312ce)) (q (w 0xa1c40280091099 0x2e6a004c7d10e6e 0xa1c43340a784be 0xee40de40ab914a) (w 0x15fc30b89f903fa 0x82057c0210b5e 0x73c44040b1831a 0x2ce32080b1110e))))))) (q (q (q (q (q (q (w 0x3c540798b4904b1 0x69400e85251a92 0x16bc0928ad11b46 0x2d6010826105ae) (w 0x19043e989670151 0x72054c0b3102a 0x21e205bc02105ae 0xcb4410887b002a)) (q (w 0x34cc2ab83cb10c6 0x259c52e865f0216 0x17ac44386410fa6 0x5605980a9016e) (w 0x2cc00a80a9013d 0x540598096802b 0x842bf8074802b 0x355c004888680eb))) (q (q (w 0x8c03a8e6b002a 0x273402f40098042 0x259c4a48721136a 0x218c32087d30fa2) (w 0x15fc00a8815110e 0x221a011c3bf0012 0x213c01e82570006 0x259c00a8d330aae)) (q (w 0x2401186410fa6 0x259c4da80670bd6 0xe00486410fa6 0x2a1c43c8c8310fd) (w 0x260018dff102a 0x355c3e8894900b9 0x262c74e8c728047 0x8243e983251102)))) (q (q (q (w 0xc011853d0c82 0x26d200ac021002a 0x19043e989670142 0xc6ff8009002a) (w 0x176c21780388007 0x37463c81870baa 0x36942f5865f064a 0x259c0228085001a)) (q (w 0x18c05786410fa6 0x2c400186170afe 0xc03180970042 0x262c23e8b1a8013) (w 0x1b43e9888109b2 0x37fc00180630c82 0x24c001400d8012 0xe00680091bfe))) (q (q (w 0x82004c39903d5 0x47c0de400d80d6 0x56010857f1b92 0xa1c03f805b1099) (w 0x1fc02740238c82 0x2994000849c8073 0x601084c5161e 0x40d8800d0045)) (q (w 0x1144da85190156 0x19043e98967002a 0xe440f40018006 0x26d428c82870002) (w 0x5432087d312ce 0x1a462c4001910e 0x1142bf85eb0122 0x19043e98967002a))))) (q (q (q (q (w 0x8e00086170006 0x9201eca6d0041 0x17ac2be884f04ae 0x16d40d8803d10c6) (w 0x1c843ec89c70afe 0x26d428e851f0fa2 0x259c000866d002a 0x242a012c6410fa6)) (q (w 0x4dc39c83dd0096 0x9404085a30092 0x430b857f0006 0x2c72000c0210046) (w 0xb3443c40239d42 0x262c4408877004b 0x117400440499bfe 0x1fc6ff855b1c12))) (q (q (w 0x18a427b8d308013 0x121c74a85f31426 0x12443b86071466 0x271c4a488871102) (w 0x1f4c3ec87d112ce 0x8243208a5d0216 0x12e0008dff0006 0x1a7a027c4fb0d89)) (q (w 0x5dc1c786bd014e 0x208435d8c451636 0x2204431832d10ee 0x14744c589670cbe) (w 0x190452e87d30a3e 0x12c03180011bfe 0x13c2aa40038006 0xcb462585750306)))) (q (q (q (w 0xc3d481b110c6 0x22043e987d10a3a 0x8243208a5d0216 0x46ff804b00c6) (w 0x35c2000c02700fe 0x3ec08a801b00ca 0x8416b81a512b6 0x404780588007)) (q (w 0x13e03d81688097 0x17641282d31015 0x18fc3e9800d0091 0x35bc05d8027001b) (w 0x256c6a4826d0b52 0x3ec00581a51a0e 0x12c005c0210136 0x12c6ec825a8097))) (q (q (w 0x12e010800b110e 0x259c02480a30029 0x13542f5804b0fa6 0x21e200ac63f004e) (w 0x3144431887b009e 0x1f444b389c71292 0x273c2f587d30fb2 0x9c443888f0c7e)) (q (w 0x2e025800b002a 0x14420981b50205 0x1f4414987a31292 0x332431f8d730792) (w 0x9b409e8003014a 0x341c4ad80b51a92 0xafc1308887034a 0x84000800b00b2)))))) (q (q (q (q (q (w 0x7474981cc802b 0xdb411981a5057e 0x164683895b027a 0x7601080010016) (w 0x332c0b987a300a9 0x6c00181cb001a 0x4f41b68233003a 0x341c4ad8d4904da)) (q (w 0x2c02c82bf034a 0xe01080150002 0x298425383e70325 0x1cc13082bf09c2) (w 0xe1c10a803b022e 0xc70984090fae 0x64a005c0210002 0xafc3d9800b0102))) (q (q (w 0x1024709807304c2 0x2e01080010006 0x1cdc09c816910c5 0x1f4431e89671292) (w 0x21ec31f84730fa6 0x221c0058879004e 0xc70984090082 0x18a001c0210002)) (q (w 0x1f4c4b38003012a 0x27441fb400b8c7e 0x3764013800300c6 0x2c01080270bd6) (w 0x14466a400d804e 0xf458a820f1bca 0x259c63380451102 0x18c15f863f0fa6)))) (q (q (q (w 0x34001805904c2 0x2c01080270002 0x259c0414001804e 0x940294003929e) (w 0x262c4b38db71c86 0x2e6ff863f0fa6 0x2e3a006c02d0099 0x106c1028851001e)) (q (w 0x86c1cc8393091e 0x2db408581eb046a 0x36006807f0a56 0x3e056802b10f1) (w 0x560108dd910f1 0x417984290115 0x1fc2ba865d0216 0x31d41f6401b9102))) (q (q (w 0x76010800104c6 0x82012c2e30041 0x98c010402b85ae 0xee1498020805b) (w 0x82020c2990041 0x341c010404580e6 0x12e4ad80208093 0x1cd2026cc670041)) (q (w 0x1fc0c1404f80fe 0x156640802080a3 0x8202fcd730041 0x3724010406596aa) (w 0x1ae4e2802080d3 0x82036c0790041 0xbc01040738136 0x1d603f81ea805f))))) (q (q (q (q (w 0x7a010cead0041 0x1fc02d401f80fe 0x762f5801c80b7 0x1ce00080731515) (w 0x1be2ee806f1141 0x11604e804504c9 0x1cc00e8e1300e1 0x2d8c003401d808a)) (q (w 0x11600085dd1142 0x1b4030815500a9 0x2db40f6861b064a 0x2c2bf8055800e) (w 0x114000802d09aa 0x1ac6fe400b803a 0x19043e987a9024e 0x4039800b1c26))) (q (q (w 0x2e00e8063110e 0x2524560803710f1 0x173431f87d1056a 0x740398e250016) (w 0x1144f18063110e 0x2c00e800e8017 0x200ec08d0017 0xc600584d10062)) (q (w 0x1c01180090ce5 0x259c4a4865d0216 0x1f445b6898b129e 0xd7c31f806f0fa6) (w 0x5c024834f06ba 0x6c4005808d00c6 0x2a003c001004a 0xc443d4009802a)))) (q (q (q (w 0x8041cc8368802b 0x213c027807518a6 0x2c2ab800105e6 0x253c5bc83a71316) (w 0x1f4c4b3840116da 0x1f4439b89490272 0x221c00a84730c7e 0x6c403185eb0012)) (q (w 0x183c1c84007800e 0x17bc12283d50b6e 0x41798821009e 0x271c4c5800b0aae) (w 0x253c5bc83a70fb2 0x1f4c4b3840116da 0x1cdc23989490272 0x1c00a863f0fa2))) (q (q (w 0x18c2f588870012 0x2601c8824800f 0x9c003801d001d 0x11ec27d8ca2800f) (w 0x1440ae815b0d62 0x147c28e858f006a 0x81c21380028017 0x18fc5ce89510fa6)) (q (w 0x11d428c800105e6 0x1f4c4b385190cba 0x3e43c80038c7e 0x2008c011009d) (w 0x1fc443d401580d6 0x1c4438807109e 0x1a42c080c8802f 0x44440401d807a))))))))) (q (q (q (q (q (w 0x56c10840119042 0x27dc028874f000a 0x31142ba82050852 0x42c6ff805300ee) (w 0x16400f884e800b 0x6c104401f800e 0x259c4c58dff00b2 0x740038d570fa6)) (q (w 0x1fd200ec0150002 0xdac33988bd009a 0x24ec11e88870c0a 0x4c1a78033078e) (w 0xac02580490342 0x546ff8001005a 0x121c00f4023803a 0x7c26288c2803f))) (q (q (w 0x262c03a838b093a 0x1f4c28f85130a3a 0x1646ab8a5d0412 0x546ff80070046) (w 0xea00fc1b1003a 0xd7c664805f18ea 0xac02580490132 0x8e0038001005a)) (q (w 0x6d446485750015 0x262c4b387a91292 0x355c52e87d30fa2 0x6c400f802300b2) (w 0x7400a8dff000e 0x14744c58010803f 0x297410487d30a3e 0x417984090c82)))) (q (q (q (w 0x7400a8dff000e 0x845324011803e 0x8f43028e40803b 0x4c1a78033078e) (w 0xac02580490342 0x1f444a48001005a 0x11402a40138c7e 0x7e2bf8001005a)) (q (w 0xc452805b10a5 0x1640d88011003e 0x32001c013000e 0x1ea40028557102a) (w 0x36dc4c98dff1316 0x4431f87d312ce 0x4c0018db700ce 0x4431f87d312ce))) (q (q (w 0x15a403e40038362 0x12b422685eb01f2 0x2ffc05b87a3010e 0x1241af81a10066) (w 0x4003802b0096 0xbc0204005834a 0x10c0028993064a 0x2645ff835f1992)) (q (w 0xb4015804b0092 0x7a002c0070002 0x143e88737002e 0x1f4c4b38003008e) (w 0x264a001c0110c7e 0x259c4c58dff0036 0xe001863f0fa6 0x1602e80091149))))) (q (q (q (w 0x26443812700a5 0x104a006c0470111 0x10ac22583e9195e 0x40c006856d1d4a) (w 0xa46598e3d008e 0x1ea400080070012 0x1f4c4b380151b6e 0x12004c0110c7e)) (q (w 0x546db80090a32 0x18fc3e989670006 0x22ea001c0070022 0x160018001007e) (w 0x259c4c58e370015 0x355c3e887d30f52 0x2974002801d00c6 0x37fc00c800700b2))) (q (w 0x4016800300d6 0x304032863a800b 0x1c01680050362 0x4001806b0032) (w 0xc00780628003 0x2b80270002 0x0 0x0)))))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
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
  have good : Claims4 f s2451806 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4016,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1071 6),Z1880,(R (R Z2802 u114 114) u120 120)⟩,⟨⟨Z477,(R (R Z4097 u32 32) u96 96),Z477,Z477⟩,(R Z1291 u58 58),(R u57 Z2081 57),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨(R u6 Z644 6),(R Z1450 u61 61),(R Z2301 u61 61),Z3510⟩,⟨(R u50 Z863 50),(R u65 Z1673 65),(R u121 (R u115 Z2528 115) 121),Z3741⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z4035 u32 32) u96 96),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1116 7),(R u6 Z1918 6),(R u115 Z2849 115)⟩,⟨⟨Z519,Z4120,Z519,Z519⟩,(R Z1344 u59 59),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3323⟩,⟨(R u7 Z691 7),(R Z1479 u125 125),Z2340,Z3572⟩,⟨Z929,Z1724,(R (R u115 Z2641 115) u123 123),Z3780⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4054,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1156 71),(R u7 Z1973 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z562,Z4145,Z562,Z562⟩,Z1377,(R (R Z2221 u111 111) u123 123),Z3380⟩,⟨Z739,Z1525,Z2389,Z3635⟩,⟨(R Z977 u52 52),Z1783,(R Z2725 u61 61),Z3831⟩⟩,⟨⟨⟨Z440,Z4076,Z440,Z440⟩,(R u121 Z1246 121),Z2022,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z609,Z1411,Z2264,Z3437⟩,⟨(R u1 Z811 1),Z1573,(R Z2459 u64 64),Z3707⟩,⟨(R Z1025 u5 5),Z1835,(R u56 Z2755 56),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4020,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1089 70),Z1889,(R u56 Z2809 56)⟩,⟨⟨Z484,Z4102,Z484,Z484⟩,(R Z1295 u58 58),Z2122,Z3302⟩,⟨(R u6 Z651 6),Z1455,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3524⟩,⟨Z882,(R Z1687 u105 105),(R u50 Z2547 50),Z3754⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4039,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1126 7),(R u6 Z1925 6),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R Z525 u67 67),Z4124,(R Z525 u67 67),(R Z525 u67 67)⟩,(R Z1348 u59 59),Z2170,Z3333⟩,⟨(R u7 Z700 7),Z1487,Z2345,Z3581⟩,⟨(R u115 Z937 115),(R (R Z1744 u66 66) u114 114),(R (R u115 Z2646 115) u123 123),Z3803⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4061,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R (R Z1213 u72 72) u96 96) u120 120),(R u7 Z1978 7),Z3095⟩,⟨⟨Z572,Z4161,Z572,Z572⟩,Z1384,Z2252,Z3386⟩,⟨(R (R Z763 u8 8) u32 32),(R Z1530 u96 96),Z2394,Z3653⟩,⟨Z987,(R Z1794 u67 67),Z2733,Z3839⟩⟩,⟨⟨⟨Z451,Z4080,Z451,Z451⟩,(R u121 Z1255 121),(R Z2033 u8 8),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨Z618,Z1421,Z2268,Z3445⟩,⟨(R u65 Z830 65),Z1579,(R (R Z2482 u110 110) u111 111),Z3713⟩,⟨Z1039,Z1842,(R u50 Z2760 50),Z3876⟩⟩⟩,⟨⟨⟨⟨Z161,Z4024,Z161,Z161⟩,(R u70 Z1097 70),(R Z1900 u69 69),Z2820⟩,⟨⟨(R Z496 u3 3),Z4108,(R Z496 u3 3),(R Z496 u3 3)⟩,(R Z1317 u122 122),(R (R Z2138 u44 44) u58 58),(R (R Z3314 u96 96) u120 120)⟩,⟨(R u70 Z664 70),Z1460,Z2331,Z3550⟩,⟨Z898,Z1698,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3759⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4046,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1142 71),(R u70 Z1944 70),(R u57 Z2926 57)⟩,⟨⟨(R Z551 u44 44),Z4131,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1360,(R (R Z2191 u44 44) u59 59),Z3341⟩,⟨(R u7 Z706 7),Z1499,Z2354,Z3596⟩,⟨Z951,Z1751,Z2693,Z3820⟩⟩,⟨⟨⟨Z421,Z4065,Z421,Z421⟩,(R u57 Z1223 57),(R u71 Z1997 71),(R (R Z3099 u122 122) u123 123)⟩,⟨Z578,Z1391,Z2256,Z3415⟩,⟨(R (R Z789 u72 72) u96 96),Z1547,Z2399,Z3663⟩,⟨Z1001,(R (R Z1820 u44 44) u52 52),Z2745,Z3858⟩⟩,⟨⟨⟨Z460,Z4087,Z460,Z460⟩,(R u121 Z1261 121),(R (R Z2063 u72 72) u120 120),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R Z627 u69 69),(R Z1427 u96 96),Z2274,Z3470⟩,⟨Z840,Z1640,(R Z2487 u110 110),Z3719⟩,⟨(R Z1051 u69 69),Z1850,(R u56 Z2767 56),Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4031,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1103 70),(R u6 Z1909 6),(R u115 Z2844 115)⟩,⟨⟨Z506,Z4113,Z506,Z506⟩,(R Z1321 u122 122),(R (R Z2143 u44 44) u58 58),Z3318⟩,⟨(R u70 Z676 70),Z1471,Z2335,Z3566⟩,⟨(R (R Z924 u3 3) u51 51),(R u50 Z1707 50),(R u115 Z2626 115),Z3763⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z4050 u32 32) u96 96),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1150 71),(R u7 Z1965 7),(R u121 Z2943 121)⟩,⟨⟨Z556,Z4138,Z556,Z556⟩,(R Z1372 u123 123),(R Z2196 u59 59),Z3373⟩,⟨(R u71 Z723 71),Z1513,Z2385,Z3613⟩,⟨Z968,(R u115 Z1775 115),Z2713,Z3827⟩⟩,⟨⟨⟨Z431,Z4069,Z431,Z431⟩,(R u57 Z1231 57),Z2011,(R Z3103 u123 123)⟩,⟨Z596,Z1404,Z2260,Z3425⟩,⟨(R u1 Z795 1),Z1553,Z2437,Z3690⟩,⟨Z1006,Z1827,(R Z2751 u125 125),Z3862⟩⟩,⟨⟨⟨(R Z469 u66 66),(R (R Z4091 u32 32) u96 96),(R Z469 u66 66),(R Z469 u66 66)⟩,Z1274,(R u57 Z2074 57),Z3246⟩,⟨(R u6 Z635 6),Z1439,Z2280,Z3500⟩,⟨(R u50 Z854 50),(R u1 Z1653 1),(R u57 (R u50 Z2497 50) 57),Z3733⟩,⟨(R u6 Z1063 6),Z1866,Z2787,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4017,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1073 6),Z1883,(R (R Z2805 u114 114) u120 120)⟩,⟨⟨Z478,(R (R Z4099 u32 32) u96 96),Z478,Z478⟩,(R Z1292 u58 58),(R u57 Z2083 57),Z3291⟩,⟨(R u6 Z647 6),(R Z1451 u61 61),(R Z2302 u61 61),Z3512⟩,⟨(R Z866 u2 2),(R u65 Z1676 65),(R u121 (R u115 Z2529 115) 121),Z3743⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4036,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1118 7),(R u6 Z1920 6),(R u115 Z2850 115)⟩,⟨⟨(R Z521 u67 67),Z4121,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1345 u59 59),(R (R Z2167 u105 105) u122 122),Z3327⟩,⟨(R u7 Z694 7),(R Z1480 u125 125),Z2341,Z3574⟩,⟨(R u115 Z931 115),Z1730,(R (R u115 Z2642 115) u123 123),Z3782⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4055,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u56 Z1170 56),(R u7 Z1974 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z564,Z4146,Z564,Z564⟩,Z1378,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3382⟩,⟨Z746,Z1526,Z2390,Z3644⟩,⟨Z980,(R u115 Z1784 115),Z2727,Z3833⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z4077 u32 32) u96 96),(R Z442 u2 2),(R Z442 u2 2)⟩,(R u121 Z1249 121),(R u56 Z2023 56),Z3199⟩,⟨Z612,Z1415,Z2265,Z3439⟩,⟨(R u65 Z821 65),Z1575,(R (R Z2460 u44 44) u64 64),Z3708⟩,⟨(R Z1027 u5 5),Z1837,(R u56 Z2756 56),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4021,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1091 70),Z1890,(R u56 Z2810 56)⟩,⟨⟨Z490,Z4103,Z490,Z490⟩,Z1298,Z2124,(R Z3311 u120 120)⟩,⟨(R u6 Z653 6),Z1456,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3545⟩,⟨(R (R Z894 u66 66) u114 114),Z1693,(R u50 Z2551 50),Z3756⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4040,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1127 7),(R u70 Z1935 70),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R Z526 u67 67),Z4127,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1350,Z2183,Z3335⟩,⟨(R u7 Z701 7),Z1488,Z2346,Z3589⟩,⟨(R u115 Z939 115),(R (R Z1745 u66 66) u114 114),(R u115 Z2681 115),Z3805⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4062,(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R (R Z1214 u72 72) u96 96) u120 120),(R u71 Z1988 71),Z3096⟩,⟨⟨Z574,Z4165,Z574,Z574⟩,Z1385,Z2253,Z3388⟩,⟨Z766,(R Z1531 u96 96),Z2395,Z3654⟩,⟨Z998,Z1799,Z2736,Z3840⟩⟩,⟨⟨⟨Z454,Z4081,Z454,Z454⟩,(R u121 Z1257 121),Z2042,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨Z619,(R Z1422 u96 96),Z2269,Z3446⟩,⟨(R u65 Z832 65),(R Z1581 u96 96),(R (R Z2483 u110 110) u111 111),Z3715⟩,⟨Z1041,Z1846,(R u56 (R u50 Z2764 50) 56),Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4027,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1099 70),(R Z1901 u69 69),Z2821⟩,⟨⟨(R Z500 u3 3),Z4110,(R Z500 u3 3),(R Z500 u3 3)⟩,(R Z1318 u122 122),(R (R Z2140 u44 44) u58 58),(R (R Z3315 u96 96) u120 120)⟩,⟨(R u70 Z667 70),Z1465,Z2332,Z3551⟩,⟨Z900,(R u50 Z1701 50),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3760⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4047,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1144 71),(R u70 Z1947 70),(R u57 Z2927 57)⟩,⟨⟨(R Z552 u44 44),Z4132,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1365,(R (R Z2193 u44 44) u59 59),Z3351⟩,⟨(R u71 Z714 71),Z1500,Z2355,Z3599⟩,⟨Z952,(R (R Z1769 u3 3) u51 51),(R (R Z2699 u114 114) u120 120),Z3823⟩⟩,⟨⟨⟨Z424,Z4066,Z424,Z424⟩,(R u57 Z1225 57),(R u71 Z2000 71),(R (R Z3100 u122 122) u123 123)⟩,⟨Z579,Z1395,Z2257,Z3417⟩,⟨(R (R Z790 u72 72) u96 96),Z1549,Z2401,Z3666⟩,⟨Z1002,(R (R Z1824 u44 44) u52 52),(R Z2747 u125 125),Z3859⟩⟩,⟨⟨⟨Z463,Z4088,Z463,Z463⟩,Z1263,(R u57 Z2067 57),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R Z628 u69 69),Z1428,Z2275,Z3471⟩,⟨Z845,(R u1 Z1644 1),Z2488,Z3721⟩,⟨(R Z1053 u69 69),Z1851,(R u56 Z2768 56),Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4032,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1105,(R u6 Z1912 6),(R u115 Z2845 115)⟩,⟨⟨Z507,Z4114,Z507,Z507⟩,Z1322,Z2158,Z3319⟩,⟨(R Z682 u110 110),(R Z1476 u125 125),Z2336,Z3568⟩,⟨Z925,(R u50 Z1710 50),(R u115 Z2627 115),Z3775⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4051,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1152 71),(R u7 Z1967 7),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z557,Z4139,Z557,Z557⟩,(R Z1373 u123 123),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3375⟩,⟨(R u71 Z726 71),Z1514,Z2386,Z3620⟩,⟨(R Z973 u52 52),Z1777,(R Z2721 u61 61),Z3828⟩⟩,⟨⟨⟨Z433,Z4072,Z433,Z433⟩,(R u57 Z1232 57),Z2013,Z3158⟩,⟨Z599,Z1405,Z2261,Z3427⟩,⟨(R u1 Z798 1),(R Z1555 u32 32),Z2450,Z3691⟩,⟨Z1013,Z1828,(R Z2752 u125 125),Z3863⟩⟩,⟨⟨⟨(R Z471 u66 66),(R (R Z4092 u32 32) u96 96),(R Z471 u66 66),(R Z471 u66 66)⟩,Z1275,(R u57 Z2076 57),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨(R u6 Z638 6),Z1440,Z2281,Z3501⟩,⟨Z856,(R u1 Z1656 1),(R u57 Z2505 57),Z3735⟩,⟨(R u6 Z1065 6),Z1869,Z2788,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4018,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1074 6),Z1884,Z2806⟩,⟨⟨Z480,(R (R Z4100 u32 32) u96 96),Z480,Z480⟩,(R Z1293 u58 58),Z2086,Z3293⟩,⟨(R u6 Z648 6),(R Z1453 u61 61),(R (R (R (R Z2323 u105 105) u110 110) u111 111) u125 125),Z3517⟩,⟨Z873,(R u65 Z1679 65),(R u121 Z2531 121),Z3746⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4037,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1120 7),(R u6 Z1923 6),(R Z2856 u120 120)⟩,⟨⟨(R Z522 u67 67),Z4122,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1346 u59 59),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3328⟩,⟨(R u7 Z695 7),Z1481,Z2342,Z3575⟩,⟨(R u115 Z933 115),(R (R Z1742 u66 66) u114 114),(R (R u115 Z2644 115) u123 123),Z3783⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4058,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u56 Z1176 56),(R u7 Z1976 7),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z565,Z4159,Z565,Z565⟩,Z1379,Z2250,Z3384⟩,⟨Z752,(R Z1528 u96 96),Z2392,Z3645⟩,⟨Z985,(R u115 Z1786 115),Z2729,Z3835⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4078,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u121 Z1251 121),(R u56 Z2025 56),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨Z613,Z1416,Z2266,Z3441⟩,⟨(R u65 Z824 65),Z1576,(R (R Z2461 u44 44) u64 64),Z3710⟩,⟨Z1035,Z1839,(R u50 Z2758 50),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4022,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1093 70),Z1892,(R u56 Z2814 56)⟩,⟨⟨Z493,Z4104,Z493,Z493⟩,Z1301,Z2126,(R (R Z3312 u96 96) u120 120)⟩,⟨Z656,Z1457,(R (R (R Z2328 u105 105) u111 111) u125 125),Z3546⟩,⟨(R (R Z895 u66 66) u114 114),Z1695,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3757⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4043,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1129 7),(R u70 Z1938 70),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z527,Z4129,Z527,Z527⟩,Z1354,Z2185,Z3337⟩,⟨(R u7 Z703 7),Z1490,Z2348,Z3591⟩,⟨(R u115 Z942 115),Z1746,(R u115 Z2682 115),Z3806⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4063,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1216,(R u71 Z1991 71),Z3097⟩,⟨⟨Z575,Z4166,Z575,Z575⟩,Z1389,Z2254,Z3390⟩,⟨Z778,(R Z1533 u96 96),Z2396,Z3656⟩,⟨Z999,Z1800,Z2738,Z3841⟩⟩,⟨⟨⟨Z457,Z4082,Z457,Z457⟩,(R u121 Z1258 121),(R (R Z2060 u72 72) u120 120),Z3211⟩,⟨Z622,(R Z1423 u96 96),Z2271,Z3454⟩,⟨(R u65 Z835 65),(R Z1584 u96 96),(R (R Z2484 u110 110) u111 111),Z3716⟩,⟨Z1045,Z1848,(R u56 (R u50 Z2765 50) 56),Z3878⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4029,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u70 Z1100 70),(R Z1902 u69 69),(R Z2832 u51 51)⟩,⟨⟨Z503,Z4111,Z503,Z503⟩,(R Z1319 u122 122),(R (R Z2141 u44 44) u58 58),(R (R Z3316 u96 96) u120 120)⟩,⟨(R u70 Z670 70),Z1466,Z2333,Z3563⟩,⟨Z903,Z1704,(R u115 Z2621 115),Z3761⟩⟩,⟨⟨⟨Z368,Z4048,Z368,Z368⟩,(R u71 Z1146 71),(R u70 Z1950 70),(R u57 Z2928 57)⟩,⟨⟨(R Z553 u44 44),Z4135,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1370 u123 123),(R (R Z2194 u44 44) u59 59),Z3353⟩,⟨(R u71 Z717 71),(R Z1502 u32 32),Z2383,Z3602⟩,⟨Z953,(R (R Z1772 u3 3) u51 51),Z2700,Z3824⟩⟩,⟨⟨⟨Z425,Z4067,Z425,Z425⟩,(R u57 Z1226 57),(R u71 Z2003 71),(R (R Z3101 u122 122) u123 123)⟩,⟨Z580,(R Z1400 u32 32),Z2258,Z3422⟩,⟨(R (R Z791 u72 72) u96 96),Z1550,Z2404,Z3670⟩,⟨Z1003,(R (R Z1825 u44 44) u52 52),(R Z2748 u125 125),Z3860⟩⟩,⟨⟨⟨Z466,Z4089,Z466,Z466⟩,Z1269,(R u57 Z2070 57),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R Z632 u69 69),Z1431,Z2276,Z3472⟩,⟨Z847,(R u1 Z1647 1),(R u57 (R u50 Z2493 50) 57),Z3722⟩,⟨(R Z1054 u69 69),Z1852,(R u50 Z2770 50),Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4033,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1110,(R u6 Z1914 6),Z2846⟩,⟨⟨Z510,Z4115,Z510,Z510⟩,Z1325,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3320⟩,⟨Z686,(R Z1477 u125 125),Z2337,Z3569⟩,⟨Z926,(R Z1715 u2 2),(R u115 Z2633 115),Z3776⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4052,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1153 71),(R u7 Z1968 7),Z3052⟩,⟨⟨Z560,Z4142,Z560,Z560⟩,(R Z1374 u123 123),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3376⟩,⟨(R u71 Z729 71),Z1516,Z2387,Z3632⟩,⟨(R Z974 u52 52),(R u115 Z1778 115),(R Z2722 u61 61),Z3829⟩⟩,⟨⟨⟨Z434,Z4074,Z434,Z434⟩,(R u57 Z1234 57),Z2016,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R Z601 u5 5),Z1409,Z2262,Z3430⟩,⟨(R u1 Z800 1),Z1571,(R (R Z2456 u44 44) u64 64),Z3696⟩,⟨Z1019,Z1833,Z2753,Z3864⟩⟩,⟨⟨⟨(R Z472 u66 66),(R (R Z4093 u32 32) u96 96),(R Z472 u66 66),(R Z472 u66 66)⟩,Z1277,(R u57 Z2078 57),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u6 Z641 6),Z1445,(R Z2297 u61 61),Z3505⟩,⟨(R u50 Z858 50),(R u1 Z1659 1),(R u57 Z2506 57),Z3737⟩,⟨(R u6 Z1067 6),(R Z1874 u5 5),(R (R Z2800 u114 114) u120 120),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z4019 u32 32) u96 96),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1077 6),Z1886,(R u56 Z2808 56)⟩,⟨⟨Z481,(R (R Z4101 u32 32) u96 96),Z481,Z481⟩,(R Z1294 u58 58),Z2117,Z3296⟩,⟨(R u6 Z650 6),(R Z1454 u61 61),(R (R (R (R Z2325 u105 105) u110 110) u111 111) u125 125),Z3519⟩,⟨Z876,(R u65 Z1685 65),(R u121 Z2532 121),Z3749⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4038,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1124 7),(R u6 Z1924 6),(R u56 Z2862 56)⟩,⟨⟨(R Z524 u67 67),Z4123,(R Z524 u67 67),(R Z524 u67 67)⟩,(R Z1347 u59 59),(R (R Z2169 u110 110) u122 122),Z3331⟩,⟨(R u7 Z697 7),Z1486,Z2343,Z3578⟩,⟨Z935,(R (R Z1743 u66 66) u114 114),(R (R u115 Z2645 115) u123 123),Z3801⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4060,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R Z1184 u8 8) u32 32),(R u7 Z1977 7),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z569,Z4160,Z569,Z569⟩,Z1383,Z2251,Z3385⟩,⟨(R (R Z760 u8 8) u32 32),(R Z1529 u96 96),Z2393,Z3651⟩,⟨Z986,(R u115 Z1789 115),Z2730,Z3837⟩⟩,⟨⟨⟨Z450,Z4079,Z450,Z450⟩,(R u121 Z1252 121),(R u56 Z2028 56),(R (R Z3206 u122 122) u125 125)⟩,⟨Z616,Z1417,Z2267,Z3443⟩,⟨(R u65 Z828 65),Z1578,Z2480,Z3712⟩,⟨Z1037,Z1841,(R u50 Z2759 50),Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4023,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1095 70),Z1895,(R u56 Z2815 56)⟩,⟨⟨(R Z495 u3 3),Z4105,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1312,Z2135,(R Z3313 u96 96)⟩,⟨(R u70 Z661 70),Z1459,Z2330,Z3547⟩,⟨(R (R Z896 u66 66) u114 114),(R u50 Z1696 50),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3758⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4045,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1130 7),(R u70 Z1941 70),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z528,Z4130,Z528,Z528⟩,Z1356,Z2188,Z3339⟩,⟨(R u7 Z704 7),Z1491,Z2351,Z3593⟩,⟨(R Z945 u67 67),Z1748,(R u115 Z2683 115),Z3818⟩⟩,⟨⟨⟨(R Z417 u105 105),(R (R Z4064 u32 32) u96 96),(R Z417 u105 105),(R Z417 u105 105)⟩,(R u57 Z1220 57),(R u71 Z1994 71),Z3098⟩,⟨⟨Z577,Z4167,Z577,Z577⟩,Z1390,Z2255,Z3413⟩,⟨(R (R Z786 u72 72) u96 96),Z1534,Z2398,Z3661⟩,⟨Z1000,Z1812,Z2739,Z3854⟩⟩,⟨⟨⟨Z459,Z4085,Z459,Z459⟩,(R u121 Z1260 121),(R (R Z2061 u72 72) u120 120),Z3231⟩,⟨Z625,(R Z1426 u96 96),Z2273,Z3469⟩,⟨(R u65 Z837 65),(R Z1585 u96 96),(R (R Z2485 u110 110) u111 111),Z3718⟩,⟨Z1048,Z1849,(R u56 (R u50 Z2766 50) 56),Z3879⟩⟩⟩,⟨⟨⟨⟨Z187,Z4030,Z187,Z187⟩,(R u70 Z1102 70),Z1905,(R u115 Z2843 115)⟩,⟨⟨Z504,Z4112,Z504,Z504⟩,(R Z1320 u122 122),(R Z2142 u58 58),Z3317⟩,⟨(R u70 Z673 70),Z1468,Z2334,Z3564⟩,⟨(R (R Z921 u3 3) u51 51),(R u50 Z1705 50),(R u115 Z2623 115),Z3762⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4049,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1148 71),(R u7 Z1962 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z555,Z4137,Z555,Z555⟩,(R Z1371 u123 123),(R (R Z2195 u44 44) u59 59),Z3372⟩,⟨(R u71 Z720 71),Z1512,Z2384,Z3610⟩,⟨Z962,Z1774,Z2712,Z3826⟩⟩,⟨⟨⟨Z427,Z4068,Z427,Z427⟩,(R u57 Z1229 57),(R Z2005 u111 111),(R (R Z3102 u122 122) u123 123)⟩,⟨Z590,Z1403,Z2259,Z3424⟩,⟨Z792,Z1552,Z2435,Z3689⟩,⟨Z1004,Z1826,(R Z2750 u125 125),Z3861⟩⟩,⟨⟨⟨(R Z468 u66 66),(R (R Z4090 u32 32) u96 96),(R Z468 u66 66),(R Z468 u66 66)⟩,Z1271,(R u57 Z2072 57),(R (R Z3237 u59 59) u61 61)⟩,⟨Z633,Z1433,Z2278,Z3491⟩,⟨(R u50 Z849 50),(R u1 Z1650 1),(R u57 (R u50 Z2496 50) 57),Z3724⟩,⟨(R Z1056 u69 69),Z1860,(R u50 Z2771 50),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4034,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1113 7),(R u6 Z1915 6),Z2847⟩,⟨⟨Z516,Z4118,Z516,Z516⟩,Z1334,(R (R Z2165 u105 105) u110 110),Z3321⟩,⟨(R u7 Z688 7),(R Z1478 u125 125),Z2339,Z3570⟩,⟨(R u115 Z928 115),Z1721,(R u115 Z2639 115),Z3778⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4053,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1155 71),(R u7 Z1971 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z561,Z4144,Z561,Z561⟩,Z1375,(R (R Z2220 u105 105) u123 123),Z3378⟩,⟨(R Z735 u111 111),Z1517,Z2388,Z3633⟩,⟨(R Z975 u52 52),(R u115 Z1780 115),(R Z2724 u61 61),Z3830⟩⟩,⟨⟨⟨Z437,Z4075,Z437,Z437⟩,(R u57 Z1235 57),(R u56 Z2019 56),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R Z602 u5 5),Z1410,Z2263,Z3434⟩,⟨(R u1 Z808 1),Z1572,(R (R Z2458 u44 44) u64 64),Z3699⟩,⟨Z1022,Z1834,(R u56 (R u50 Z2754 50) 56),Z3866⟩⟩,⟨⟨⟨Z474,(R (R Z4094 u32 32) u96 96),Z474,Z474⟩,Z1286,(R u57 Z2080 57),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨(R u6 Z642 6),Z1449,(R Z2299 u61 61),Z3509⟩,⟨(R u50 Z860 50),(R u65 Z1670 65),(R u121 (R u115 Z2525 115) 121),Z3739⟩,⟨(R u6 Z1069 6),(R Z1875 u5 5),(R (R Z2801 u114 114) u120 120),Z4015⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
