import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2475463 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3490133) (lf 155655) (lf 155655)) (lf 127005875298467) (lf 1450145) (lf 7181492323)) (node (node (lf 1695903) (lf 1106053) (lf 1695903) (lf 1695903)) (lf 15906218155) (lf 1053955576194228418) (lf 8389501005)) (node (node (lf 88520954929301) (lf 10200743953) (lf 88520954929301) (lf 88520954929301)) (lf 103915996881045) (lf 51132995510293) (lf 210015244501054)) (node (node (lf 10671579287) (lf 102266795671606) (lf 10671579287) (lf 10671579287)) (lf 855787295844155546) (lf 68725987057693) (lf 3227943))) (node (node (node (lf 172037) (lf 3514795) (lf 172037) (lf 172037)) (lf 10920724719606218145800) (lf 46734143692867) (lf 1892455)) (node (node (lf 10134659219) (lf 1089608) (lf 10134659219) (lf 10134659219)) (lf 11879702695) (lf 14027432133) (lf 7449927759)) (node (node (lf 10404368998033204142098) (lf 15033171985) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855785096552530086) (lf 14966907031) (lf 3187075)) (node (node (lf 8264866511433774596240) (lf 16644522042) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 16980091067) (lf 139103053717709) (lf 3424565))) (node (node (node (lf 40134926082057) (lf 3285391) (lf 40134926082057) (lf 40134926082057)) (lf 32438613270563) (lf 56629748359235) (lf 1071983720075411622)) (node (node (lf 117108257235091) (lf 17046741118) (lf 117108257235091) (lf 117108257235091)) (lf 11879686313) (lf 7449862223) (lf 1144045712696983726)) (node (node (lf 4093878299) (lf 10201137176) (lf 4093878299) (lf 4093878299)) (lf 12416639129) (lf 1117015867454554264) (lf 3178765)) (node (node (lf 1351717) (lf 138552693194836) (lf 1351717) (lf 1351717)) (lf 34638576148511) (lf 15101321423) (lf 3195197))) (node (node (node (lf 1417373) (lf 3375485) (lf 1417373) (lf 1417373)) (lf 837765199746654370) (lf 1663051) (lf 129207851638955)) (node (node (lf 10256632915856606773254) (lf 14227767303) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12282388627) (lf 6510223437) (lf 16712016089)) (node (node (lf 14832345237) (lf 126455112319016) (lf 14832345237) (lf 14832345237)) (lf 34638710399003) (lf 122060556427418) (lf 3227927)) (node (node (lf 1368103) (lf 139653412798566) (lf 1368103) (lf 1368103)) (lf 105015911309487) (lf 53332555735073) (lf 3457353)))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 1204357) (lf 1204357)) (lf 8486322024707295297670) (lf 5033730115) (lf 15772475619)) (node (node (lf 270353) (lf 1187973) (lf 270353) (lf 270353)) (lf 15906218149) (lf 5167996997) (lf 139104127639757)) (node (node (lf 6789122479188201341064) (lf 12080021521) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846776247694688404) (lf 12544200348022960848916) (lf 17114587327)) (node (node (lf 14966579351) (lf 123157516910646) (lf 14966579351) (lf 14966579351)) (lf 33539064504365) (lf 105181121517887267174711324) (lf 3506473))) (node (node (node (lf 1220741) (lf 3457381) (lf 1220741) (lf 1220741)) (lf 128104984289447) (lf 5704818755) (lf 1612349146650951718)) (node (node (lf 12013723795) (lf 14630821978) (lf 12013723795) (lf 12013723795)) (lf 16040452267) (lf 15906480325) (lf 69826438324327)) (node (node (lf 120407060603027) (lf 15704342545) (lf 120407060603027) (lf 120407060603027)) (lf 855784546461073558) (lf 122060287819926) (lf 3260675)) (node (node (lf 3422855203) (lf 14630469704) (lf 3422855203) (lf 3422855203)) (lf 139100906021037) (lf 9298167940976408625308) (lf 3359031))) (node (node (node (lf 237585) (lf 3441009) (lf 237585) (lf 237585)) (lf 10994520702001000833058) (lf 13893165251) (lf 16644907176)) (node (node (lf 99516339658901) (lf 1187975) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 13893198023) (lf 202317522370640)) (node (node (lf 4093878293) (lf 126454038577176) (lf 4093878293) (lf 4093878293)) (lf 136901614297241) (lf 52232909905995) (lf 3293453)) (node (node (lf 29140078370853) (lf 128657491050586) (lf 29140078370853) (lf 29140078370853)) (lf 69823216672815) (lf 140202833862815) (lf 3547567))) (node (node (node (lf 253969) (lf 3473789) (lf 253969) (lf 253969)) (lf 1417261) (lf 58829979607107) (lf 1062978719843958954)) (node (node (lf 10671562903) (lf 15033171975) (lf 10671562903) (lf 10671562903)) (lf 1482805) (lf 1008921229322190992) (lf 2072701)) (node (node (lf 2214846491) (lf 139649252048936) (lf 2214846491) (lf 2214846491)) (lf 11584825526706189451290) (lf 1810525) (lf 3490073)) (node (node (lf 56628540153895) (lf 16913465468) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866527) (lf 12986944728738600452128) (lf 3195211)))) (node (node (node (node (lf 1335431) (lf 3342685) (lf 1335431) (lf 1335431)) (lf 31339370061863) (lf 13356277955) (lf 15772442787)) (node (node (lf 1319057) (lf 11275378728) (lf 1319057) (lf 1319057)) (lf 3288719399) (lf 7315529805) (lf 130307833036972)) (node (node (lf 7969822190145161576584) (lf 12482723857) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638307680295) (lf 119311307415701) (lf 17114800353)) (node (node (lf 53328528793625) (lf 138550679928886) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860061) (lf 121510733455565) (lf 3260715))) (node (node (node (lf 188423) (lf 3408231) (lf 188423) (lf 188423)) (lf 128104984289445) (lf 5704884293) (lf 131407277777063)) (node (node (lf 29138736029715) (lf 15436128358) (lf 29138736029715) (lf 29138736029715)) (lf 8781505959783715651750) (lf 5436465227) (lf 140203773485287)) (node (node (lf 120409073901723) (lf 16912449553) (lf 120409073901723) (lf 120409073901723)) (lf 31339772715033) (lf 14564368537) (lf 3449251)) (node (node (lf 11476967587) (lf 2031688) (lf 11476967587) (lf 11476967587)) (lf 16980091061) (lf 53332690034719) (lf 3522871))) (node (node (node (lf 630813) (lf 3359091) (lf 630813) (lf 630813)) (lf 129204361732267) (lf 1035941177349128326) (lf 13355938164705535475786)) (node (node (lf 6641530511650192507012) (lf 11275395112) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3691405331) (lf 16040714439) (lf 202317522141232)) (node (node (lf 10805813403) (lf 139648178307096) (lf 10805813403) (lf 10805813403)) (lf 101716973658265) (lf 12765570287955624935450) (lf 3244303)) (node (node (lf 88253503491431971867082756) (lf 126458870415456) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12819325103) (lf 140202699612367) (lf 3342661))) (node (node (node (lf 9961593105864873607174) (lf 3383707) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7315234859) (lf 120410282221763) (lf 8389501035)) (node (node (lf 12282224791) (lf 15704342535) (lf 12282224791) (lf 12282224791)) (lf 33538930286613) (lf 5704933443) (lf 1711436585126035516)) (node (node (lf 6375596059) (lf 116560312827956) (lf 6375596059) (lf 6375596059)) (lf 103916399648923) (lf 53332555816989) (lf 3277083)) (node (lf 88859811120685952352403462) (lf 1564861) (lf 15101321433) (lf 3342667)))) (node (node (node (node (lf 1597603) (lf 3408225) (lf 1597603) (lf 1597603)) (lf 31338833158153) (lf 15235342531) (lf 195720318304324)) (node (node (lf 1543675923) (lf 12214902838) (lf 1543675923) (lf 1543675923)) (lf 7449468971) (lf 14027432139) (lf 8523735147)) (node (node (lf 50031738724379) (lf 14227767313) (lf 50031738724379) (lf 50031738724379)) (lf 11437260579116744491030) (lf 120960776315028) (lf 2072801)) (node (node (lf 10805829785) (lf 119859250413626) (lf 10805829785) (lf 10805829785)) (lf 11658900734477227884572) (lf 139103053766813) (lf 3244337))) (node (node (node (lf 1237127) (lf 3359083) (lf 1237127) (lf 1237127)) (lf 8560118005452542083208) (lf 116561454579844) (lf 1071984270166999238)) (node (node (lf 46732801187861) (lf 2031749) (lf 46732801187861) (lf 46732801187861)) (lf 11215841098488869093392) (lf 6375989323) (lf 140203773485231)) (node (node (lf 981886983952621714) (lf 92369177608216) (lf 981886983952621714) (lf 981886983952621714)) (lf 101717107974313) (lf 136904298930389) (lf 3383707)) (node (node (lf 12013854883) (lf 123159530176596) (lf 12013854883) (lf 12013854883)) (lf 139100905971869) (lf 12913153249393756454942) (lf 3391803))) (node (node (node (lf 1417361) (lf 3252619) (lf 1417361) (lf 1417361)) (lf 102816082649251) (lf 12101424440460528091144) (lf 131407546245291)) (node (node (lf 1237015) (lf 12214919222) (lf 1237015) (lf 1237015)) (lf 12148170915) (lf 5436465225) (lf 679987)) (node (node (lf 10805813397) (lf 11274879016) (lf 10805813397) (lf 10805813397)) (lf 16711622825) (lf 122610379350171) (lf 3473683)) (node (node (lf 99517413531813) (lf 139653010145376) (lf 99517413531813) (lf 99517413531813)) (lf 12819292319) (lf 9371954918371161129118) (lf 3342663))) (node (node (node (lf 1302663) (lf 3506559) (lf 1302663) (lf 1302663)) (lf 4094009381) (lf 129206509461699) (lf 68726792478797)) (node (node (lf 10330428900450345598996) (lf 16912449543) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11363446580124630417428) (lf 12470404363979179180050) (lf 2089087)) (node (node (lf 10805829787) (lf 128654940913716) (lf 10805829787) (lf 10805829787)) (lf 105015911211163) (lf 53332555767885) (lf 3244321)) (node (lf 127005338443943) (lf 1548473) (lf 843875) (lf 3375445))))) (node (node (node (node (node (lf 548871) (lf 3539285) (lf 548871) (lf 548871)) (lf 127005875364007) (lf 855787295642878112) (lf 6913024067)) (node (node (lf 1695919) (lf 139269) (lf 1695919) (lf 1695919)) (lf 11879686309) (lf 1053962173398221003) (lf 8389500973)) (node (node (lf 101715094462613) (lf 10201735192) (lf 101715094462613) (lf 101715094462613)) (lf 846777897163571364) (lf 1531274456545771588) (lf 1720444884026638398)) (node (node (lf 12819095707) (lf 12214403126) (lf 12819095707) (lf 12819095707)) (lf 846779546229620890) (lf 68725718556749) (lf 3408169))) (node (node (node (lf 303109) (lf 3375461) (lf 303109) (lf 303109)) (lf 10920724719606218129416) (lf 4899512387) (lf 1612349146651181126)) (node (node (lf 10403094675) (lf 14227767301) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 14832771277) (lf 7449927727)) (node (node (lf 102815008792731) (lf 15033573472) (lf 102815008792731) (lf 102815008792731)) (lf 855785096552530070) (lf 14899937478) (lf 3195139)) (node (node (lf 1335331) (lf 138550948364346) (lf 1335331) (lf 1335331)) (lf 103916399665325) (lf 139103053717661) (lf 3473717))) (node (node (node (lf 79790579942186610048679940) (lf 3342703) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 58827831877675) (lf 56630151028807) (lf 136904835915945)) (node (node (lf 99516339626131) (lf 139271) (lf 99516339626131) (lf 99516339626131)) (lf 797232803100295312) (lf 14027448523) (lf 1144045712696787118)) (node (node (lf 6241361947) (lf 116558433779736) (lf 6241361947) (lf 6241361947)) (lf 16711622839) (lf 1794139) (lf 3195149)) (node (node (lf 29139809902627) (lf 139652204838996) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705591) (lf 17114603743) (lf 3277117))) (node (node (node (lf 1679517) (lf 3391869) (lf 1679517) (lf 1679517)) (lf 1053937981860438178) (lf 58829040083011) (lf 1071986469458690250)) (node (node (lf 87421443301523) (lf 14228185172) (lf 87421443301523) (lf 87421443301523)) (lf 12550824099) (lf 6510223433) (lf 16712016057)) (node (node (lf 14832607389) (lf 128654135607336) (lf 14832607389) (lf 14832607389)) (lf 33539064487979) (lf 999920078253801626) (lf 3277079)) (node (node (lf 30239321546787) (lf 16644915306) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309471) (lf 1585320401457348688) (lf 3490121)))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (lf 1384489) (lf 6644342851) (lf 15504007363)) (node (node (lf 401425) (lf 10200743941) (lf 401425) (lf 401425)) (lf 15906349229) (lf 6241755211) (lf 139104127639725)) (node (node (lf 7969714099905612644488) (lf 12080783412) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163456660) (lf 1531274456545656852) (lf 140203706269886)) (node (node (lf 14966841503) (lf 126456051843126) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 123709890978005) (lf 3522857))) (node (node (node (lf 1351813) (lf 3506533) (lf 1351813) (lf 1351813)) (lf 128105521160359) (lf 46734412161093) (lf 128108608643271)) (node (node (lf 12013756563) (lf 15033171973) (lf 12013756563) (lf 12013756563)) (lf 12819226791) (lf 15906611405) (lf 61030076833871)) (node (node (lf 120409073885339) (lf 15704662122) (lf 120409073885339) (lf 120409073885339)) (lf 1515577) (lf 14899789974) (lf 3326211)) (node (node (lf 6644129827) (lf 15033172040) (lf 6644129827) (lf 6644129827)) (lf 139100906021021) (lf 1826911) (lf 3408183))) (node (node (node (lf 368657) (lf 3457393) (lf 368657) (lf 368657)) (lf 10994736874783114616866) (lf 127007486173379) (lf 1925227)) (node (node (lf 117108525703317) (lf 10200743943) (lf 117108525703317) (lf 117108525703317)) (lf 3557187619) (lf 14966972619) (lf 202317522370608)) (node (node (lf 6241361941) (lf 128653061865496) (lf 6241361941) (lf 6241361941)) (lf 12416622761) (lf 52232909905947) (lf 3326221)) (node (node (lf 3020234789) (lf 16644784218) (lf 3020234789) (lf 3020234789)) (lf 69823216672799) (lf 14967070927) (lf 3178821))) (node (node (node (lf 385041) (lf 3506557) (lf 385041) (lf 385041)) (lf 3288703019) (lf 12175256455500821782594) (lf 1071985919098699946)) (node (node (lf 12282175639) (lf 15033491552) (lf 12282175639) (lf 12282175639)) (lf 33538661834789) (lf 123159329751184) (lf 208915598770268)) (node (node (lf 2214846487) (lf 100067638165556) (lf 2214846487) (lf 2214846487)) (lf 11584834533905444192282) (lf 53332555817045) (lf 3522841)) (node (node (lf 56628540137507) (lf 17047683198) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833775) (lf 1585320401457250336) (lf 3244363)))) (node (node (node (node (lf 1597575) (lf 3277151) (lf 1597575) (lf 1597575)) (lf 31338833174537) (lf 13624713411) (lf 1053968771877191842)) (node (node (lf 1450129) (lf 12080021509) (lf 1450129) (lf 1450129)) (lf 4228259887) (lf 6241755205) (lf 138554371571884)) (node (node (lf 7969822190145161560200) (lf 12483436602) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11437260579666835947558) (lf 121510330671253) (lf 2089209)) (node (node (lf 53328528777241) (lf 139650191573046) (lf 53328528777241) (lf 53328528777241)) (lf 68723570810925) (lf 139103053766869) (lf 3309867))) (node (node (node (lf 319495) (lf 3424615) (lf 319495) (lf 319495)) (lf 128104447385737) (lf 97926090784102505085681668) (lf 128108608413863)) (node (node (lf 46732801122323) (lf 15704342533) (lf 46732801122323) (lf 46732801122323)) (lf 1450033) (lf 5436465223) (lf 131407411994831)) (node (node (lf 120409073868947) (lf 16912621692) (lf 120409073868947) (lf 120409073868947)) (lf 31339638497305) (lf 16711950553) (lf 3482023)) (node (node (lf 12013838499) (lf 16912449608) (lf 12013838499) (lf 12013838499)) (lf 16980091053) (lf 69825498701903) (lf 3178809))) (node (node (node (lf 630829) (lf 3391859) (lf 630829) (lf 630829)) (lf 102815948431523) (lf 44535120453701) (lf 13355938164705535475754)) (node (node (lf 7822122132367603810436) (lf 12080021511) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959840803) (lf 16040845519) (lf 202317387923504)) (node (node (lf 10537361557) (lf 98967321215016) (lf 10537361557) (lf 10537361557)) (lf 136901614280873) (lf 12765561280206010400794) (lf 3260687)) (node (node (lf 95119098552483) (lf 128657893703776) (lf 95119098552483) (lf 95119098552483)) (lf 12819325087) (lf 140202699612319) (lf 3162439))) (node (node (node (lf 1302673) (lf 3408255) (lf 1302673) (lf 1302673)) (lf 3288703013) (lf 129206375243971) (lf 7315742797)) (node (node (lf 6715326495144419672198) (lf 15704580202) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339638464533) (lf 5704933395) (lf 16980484317)) (node (node (lf 4228112407) (lf 119858847760436) (lf 4228112407) (lf 4228112407)) (lf 103916399583387) (lf 68725718605909) (lf 3440925)) (node (lf 100616656707747) (lf 1564857) (lf 15101304993) (lf 3178833)))) (node (node (node (node (lf 873787397950718084) (lf 3440993) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920724719606218145828) (lf 15235375299) (lf 195720318304292)) (node (node (lf 1812111379) (lf 12482723845) (lf 1812111379) (lf 1812111379)) (lf 4228243495) (lf 13758980293) (lf 7449960527)) (node (node (lf 50031738740763) (lf 14228267092) (lf 50031738740763) (lf 50031738740763)) (lf 101717107859607) (lf 118761551593620) (lf 2040033)) (node (node (lf 15100813471) (lf 123157785346106) (lf 15100813471) (lf 15100813471)) (lf 12685107381) (lf 123709890928845) (lf 3309873))) (node (node (node (lf 1368199) (lf 3391851) (lf 1368199) (lf 1368199)) (lf 8560118009301034123400) (lf 954875284410613892) (lf 1071984270166999206)) (node (node (lf 83418980732527781374738436) (lf 16912449541) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 97318524526761) (lf 7449731147) (lf 140203773452495)) (node (node (lf 1286173) (lf 98966247473176) (lf 1286173) (lf 1286173)) (lf 101717107974297) (lf 123709622493337) (lf 3178761)) (node (node (lf 15235080355) (lf 126458065109076) (lf 15235080355) (lf 15235080355)) (lf 9298010295745849426076) (lf 15101321435) (lf 3440955))) (node (node (node (lf 1679505) (lf 3449251) (lf 1679505) (lf 1679505)) (lf 129204361715875) (lf 1477220814650114056) (lf 130307900334251)) (node (node (lf 30238247673875) (lf 12482723847) (lf 30238247673875) (lf 30238247673875)) (lf 12148170899) (lf 6510223439) (lf 203416228479026)) (node (node (lf 12684894365) (lf 116559507521576) (lf 12684894365) (lf 12684894365)) (lf 16711622809) (lf 121510733373595) (lf 3227925)) (node (node (lf 774711505958748292) (lf 128658296356966) (lf 774711505958748292) (lf 774711505958748292)) (lf 17114325175) (lf 1843297) (lf 3375433))) (node (node (node (lf 1433735) (lf 3539327) (lf 1433735) (lf 1433735)) (lf 11879686315) (lf 129207314800843) (lf 1024109)) (node (node (lf 10330428896601853558792) (lf 16912539772) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11363464594523139899412) (lf 1744981) (lf 69826438225983)) (node (node (lf 10805829783) (lf 16644472884) (lf 10805829783) (lf 10805829783)) (lf 102816351084699) (lf 68725987057749) (lf 3277089)) (node (lf 127005875314855) (lf 1548465) (lf 876643) (lf 3391829))))) (node (node (node (node (node (lf 286739) (lf 3359067) (lf 286739) (lf 286739)) (lf 6715398561535624495238) (lf 1597507) (lf 7181459523)) (node (node (lf 927837191354318982) (lf 1187845) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906250925) (lf 1679437) (lf 8389501005)) (node (node (lf 119309428007063) (lf 11274616849) (lf 119309428007063) (lf 119309428007063)) (lf 846777897163571348) (lf 1531274456545771540) (lf 1720444884026638398)) (node (node (lf 14966579355) (lf 116560447045686) (lf 14966579355) (lf 14966579355)) (lf 855786745484361882) (lf 68725718556701) (lf 3424553))) (node (node (node (lf 565253) (lf 3391845) (lf 565253) (lf 565253)) (lf 97318121824421) (lf 46734412128323) (lf 1612349146651181094)) (node (node (lf 12013707411) (lf 14228168788) (lf 12013707411) (lf 12013707411)) (lf 11745452199) (lf 15906513101) (lf 8523735119)) (node (node (lf 120407194837147) (lf 15435874321) (lf 120407194837147) (lf 120407194837147)) (lf 828762948696850582) (lf 14899937430) (lf 3219847)) (node (node (lf 2617548835) (lf 139650460008506) (lf 2617548835) (lf 2617548835)) (lf 103916399665309) (lf 8265136760400524181660) (lf 3506485))) (node (node (node (lf 684626317392527492) (lf 3375473) (lf 684626317392527492) (lf 684626317392527492)) (lf 58827831894059) (lf 12027628456416746422278) (lf 16644907238)) (node (node (lf 117108525670547) (lf 1187847) (lf 117108525670547) (lf 117108525670547)) (lf 1466419) (lf 14027448519) (lf 1144045712428351662)) (node (node (lf 2214830101) (lf 119856968712216) (lf 2214830101) (lf 2214830101)) (lf 101717107875993) (lf 52233044189211) (lf 3244301)) (node (node (lf 2751766563) (lf 123159932829786) (lf 2751766563) (lf 2751766563)) (lf 69823216705583) (lf 15101321375) (lf 3277119))) (node (node (node (lf 1679533) (lf 3416479) (lf 1679533) (lf 1679533)) (lf 1053944578930204834) (lf 58829979623499) (lf 1071986469458690218)) (node (node (lf 10268893331) (lf 14630469639) (lf 10268893331) (lf 10268893331)) (lf 12550824083) (lf 101553310987325458780586000) (lf 16711884985)) (node (node (lf 8117414157133615939732) (lf 16644374568) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834534455804051498) (lf 120960977551514) (lf 3408153)) (node (node (lf 30239724216359) (lf 138554169589866) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866551) (lf 12986944728738600452128) (lf 3539273)))) (node (node (node (node (lf 1597573) (lf 3195229) (lf 1597573) (lf 1597573)) (lf 26940786663461) (lf 5570650179) (lf 15504007331)) (node (node (lf 663569) (lf 10201636888) (lf 663569) (lf 663569)) (lf 8707709976289488486564) (lf 5436448837) (lf 138554371817676)) (node (node (lf 7969822190145161576596) (lf 12214255633) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1499191) (lf 121510599237829) (lf 17114833145)) (node (node (lf 8191210140627843104918) (lf 128655075131446) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860085) (lf 123709890977997) (lf 3162411))) (node (node (node (lf 1613957) (lf 3539301) (lf 1613957) (lf 1613957)) (lf 128104447402121) (lf 5167980613) (lf 128108608643239)) (node (node (lf 801725406134829203) (lf 15033475168) (lf 801725406134829203) (lf 801725406134829203)) (lf 16040452263) (lf 8707854109071898132676) (lf 69826438291535)) (node (node (lf 102815008776339) (lf 2031633) (lf 102815008776339) (lf 102815008776339)) (lf 31339772813353) (lf 15101272277) (lf 3350935)) (node (node (lf 87650737709102135901454371) (lf 15435874376) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12685058221) (lf 53332690034767) (lf 3424567))) (node (node (node (lf 630801) (lf 3482023) (lf 630801) (lf 630801)) (lf 10994736881380318609451) (lf 15503777987) (lf 61030076801099)) (node (node (lf 117110136316053) (lf 10201653272) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 16040714443) (lf 1657385143260282928)) (node (node (lf 6241624093) (lf 16644243480) (lf 6241624093) (lf 6241624093)) (lf 12416622745) (lf 12765570287955625001034) (lf 3162383)) (node (node (lf 3557105701) (lf 138553095848026) (lf 3557105701) (lf 3557105701)) (lf 11732696719070832476190) (lf 17114587355) (lf 3195205))) (node (node (node (lf 647185) (lf 3539325) (lf 647185) (lf 647185)) (lf 3020251173) (lf 12175328513094859710530) (lf 1941613)) (node (node (lf 10671546515) (lf 15435874311) (lf 10671546515) (lf 10671546515)) (lf 29140480991253) (lf 123159329734800) (lf 208915598770236)) (node (node (lf 2080595991) (lf 102266661453876) (lf 2080595991) (lf 2080595991)) (lf 105016045559963) (lf 53332555817037) (lf 3195163)) (node (node (lf 56628540203047) (lf 139654889193596) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833759) (lf 1585320401323032608) (lf 3260747)))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (lf 31339370061861) (lf 15235326147) (lf 7315677253)) (node (node (lf 1712273) (lf 12080685108) (lf 1712273) (lf 1712273)) (lf 7449485359) (lf 7315497029) (lf 1957999)) (node (node (lf 1269787) (lf 589841) (lf 1269787) (lf 1269787)) (lf 11437260579666835947542) (lf 120960776315076) (lf 2089185)) (node (node (lf 10625473221738958618640) (lf 12482838586) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723570810909) (lf 121510733455517) (lf 3178801))) (node (node (node (lf 581639) (lf 3457383) (lf 581639) (lf 581639)) (lf 6789194545579406164104) (lf 117111747289283) (lf 131407143526567)) (node (node (lf 29139004497941) (lf 15704563818) (lf 29139004497941) (lf 29139004497941)) (lf 3288719401) (lf 6376005711) (lf 131407411994799)) (node (node (lf 837756402579759250) (lf 17046683665) (lf 837756402579759250) (lf 837756402579759250)) (lf 1405154423445192728) (lf 15101272217) (lf 3514795)) (node (node (lf 15235063971) (lf 17046683720) (lf 15235063971) (lf 15235063971)) (lf 16980091037) (lf 69825498701855) (lf 3309881))) (node (node (node (lf 9887797121271134814212) (lf 3424627) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129204227498147) (lf 1477224663142154308) (lf 131407546245347)) (node (node (lf 7822230220957683957892) (lf 12080701492) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12282405043) (lf 1712209) (lf 811091)) (node (node (lf 12684861595) (lf 100066832859176) (lf 12684861595) (lf 12684861595)) (lf 136901614280857) (lf 12765570287405265141786) (lf 3293455)) (node (node (lf 99517145063587) (lf 16644833376) (lf 99517145063587) (lf 99517145063587)) (lf 17114325179) (lf 17114587343) (lf 3211591))) (node (node (node (lf 1433745) (lf 3441023) (lf 1433745) (lf 1433745)) (lf 4094042157) (lf 129207314784459) (lf 8389501035)) (node (node (lf 1253401) (lf 2031623) (lf 1253401) (lf 1253401)) (lf 11363464596172608782372) (lf 6107586627) (lf 16980353213)) (node (node (lf 6375596055) (lf 123157382692916) (lf 6375596055) (lf 6375596055)) (lf 105015911276715) (lf 68725718605901) (lf 3178785)) (node (lf 127004935774371) (lf 1564849) (lf 8302034753247350751392) (lf 3342673)))) (node (node (node (node (lf 1089541) (lf 3473761) (lf 1089541) (lf 1089541)) (lf 10920688686960707141640) (lf 1017924579749298371) (lf 195719646969892)) (node (node (lf 1812127763) (lf 12483338298) (lf 1812127763) (lf 1812127763)) (lf 7449468967) (lf 14832738507) (lf 7449960495)) (node (node (lf 50031738707987) (lf 14630469649) (lf 50031738707987) (lf 50031738707987)) (lf 105015642841239) (lf 120960574849172) (lf 139654890193120)) (node (node (lf 10805813401) (lf 126456320278586) (lf 10805813401) (lf 10805813401)) (lf 12685107373) (lf 139103322218709) (lf 3375413))) (node (node (node (lf 1630343) (lf 3457387) (lf 1630343) (lf 1630343)) (lf 8560118009301034107016) (lf 116561924366468) (lf 1044962122311188646)) (node (node (lf 83418980840616371454885892) (lf 16912523388) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11879702701) (lf 6375989319) (lf 140203773452463)) (node (node (lf 2214830107) (lf 100065759117336) (lf 2214830107) (lf 2214830107)) (lf 136901614297269) (lf 136903762026649) (lf 3211529)) (node (node (lf 12013887651) (lf 128657088397396) (lf 12013887651) (lf 12013887651)) (lf 1564735) (lf 123710025195727) (lf 3522875))) (node (node (node (lf 1286277) (lf 3187075) (lf 1286277) (lf 1286277)) (lf 129205167055019) (lf 1477224663142154248) (lf 130307900137643)) (node (node (lf 30238650343447) (lf 589831) (lf 30238650343447) (lf 30238650343447)) (lf 12550856883) (lf 53331750395977) (lf 1859763)) (node (node (lf 14832378013) (lf 119858042454056) (lf 14832378013) (lf 14832378013)) (lf 136901614182553) (lf 122610245001371) (lf 3277077)) (node (node (lf 810740302977712260) (lf 16644882534) (lf 810740302977712260) (lf 810740302977712260)) (lf 17114325167) (lf 53332690051153) (lf 3408201))) (node (node (node (lf 1695879) (lf 1105925) (lf 1695879) (lf 1695879)) (lf 11611234469) (lf 129207314768067) (lf 893005)) (node (node (lf 10330428900450345598984) (lf 17046683655) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11363464596172608667668) (lf 51132995625029) (lf 210015244632158)) (node (node (lf 12819112095) (lf 138550545711156) (lf 12819112095) (lf 12819112095)) (lf 855787295844221098) (lf 53332555767837) (lf 3522851)) (node (lf 100617059360931) (lf 1548449) (lf 811075) (lf 3424597))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391835) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486285992611741450374) (lf 4765294659) (lf 7181459491)) (node (node (lf 139273) (lf 1089553) (lf 139273) (lf 139273)) (lf 12684992677) (lf 5436448843) (lf 8389500973)) (node (node (lf 119307817394325) (lf 11275477032) (lf 119307817394325) (lf 119307817394325)) (lf 828761849185206420) (lf 1531270608053633044) (lf 17114718399)) (node (node (lf 12819095703) (lf 119858981978166) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 105180088500219139439820828) (lf 3457321))) (node (node (node (lf 1122437) (lf 3424613) (lf 1122437) (lf 1122437)) (lf 128104447402149) (lf 5167947843) (lf 1612345298024710182)) (node (node (lf 10403111059) (lf 14630469637) (lf 10403111059) (lf 10403111059)) (lf 12819226795) (lf 14832738501) (lf 8523735087)) (node (node (lf 102814874558611) (lf 15436226662) (lf 102814874558611) (lf 102814874558611)) (lf 855785096552431766) (lf 14497136790) (lf 3227907)) (node (node (lf 2885984291) (lf 14227767368) (lf 2885984291) (lf 2885984291)) (lf 139100906021045) (lf 9298167940976811278492) (lf 3522869))) (node (node (node (lf 756683911430455428) (lf 3408241) (lf 756683911430455428) (lf 756683911430455428)) (lf 58827831861283) (lf 12027736546106338197510) (lf 15638249640)) (node (node (lf 117110136283283) (lf 1105937) (lf 117110136283283) (lf 117110136283283)) (lf 3691421747) (lf 14966989007) (lf 7449976913)) (node (node (lf 6241394717) (lf 123155503644696) (lf 6241394717) (lf 6241394717)) (lf 136901614297257) (lf 51133398278219) (lf 3260685)) (node (node (lf 3557072931) (lf 126458467762266) (lf 3557072931) (lf 3557072931)) (lf 69823216705567) (lf 140202833862863) (lf 3350935))) (node (node (node (lf 918828892453732484) (lf 3441021) (lf 918828892453732484) (lf 918828892453732484)) (lf 1053944579064422562) (lf 58829979639883) (lf 1071986469458493610)) (node (node (lf 100615985504407) (lf 14630838362) (lf 100615985504407) (lf 100615985504407)) (lf 6863008549520194945170) (lf 114912791199888) (lf 136904768684216)) (node (node (lf 1302559) (lf 138549740404776) (lf 1302559) (lf 1302559)) (lf 11584834534455804051482) (lf 122060489179290) (lf 3424537)) (node (node (lf 56628003282983) (lf 139653681234026) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866543) (lf 1585320401457348640) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3277149) (lf 1204359) (lf 1204359)) (lf 22542605918217) (lf 6644392003) (lf 15772442819)) (node (node (lf 1187977) (lf 11274616837) (lf 1187977) (lf 1187977)) (lf 3288719403) (lf 6241787981) (lf 138554371817644)) (node (node (lf 7969822186296669536392) (lf 12215001142) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638441930775) (lf 121510599237781) (lf 2089213)) (node (node (lf 1318945) (lf 16644489270) (lf 1318945) (lf 1318945)) (lf 68723570860077) (lf 123709890977949) (lf 3195179))) (node (node (node (lf 73735) (lf 3359079) (lf 73735) (lf 73735)) (lf 97318121808009) (lf 5704851525) (lf 131407277777095)) (node (node (lf 1220629) (lf 15435874309) (lf 1220629) (lf 1220629)) (lf 16040583343) (lf 1695823) (lf 110621361574202983892762670)) (node (node (lf 120407194820755) (lf 2031761) (lf 120407194820755) (lf 120407194820755)) (lf 31339772813337) (lf 16711885013) (lf 3416479)) (node (node (lf 11208532131) (lf 15704342600) (lf 11208532131) (lf 11208532131)) (lf 12685058205) (lf 69825498701915) (lf 3473719))) (node (node (node (lf 368669) (lf 3506545) (lf 368669) (lf 368669)) (lf 102816082665643) (lf 15503843527) (lf 61030076801067)) (node (node (lf 117110136348821) (lf 11274616839) (lf 117110136348821) (lf 117110136348821)) (lf 3959873587) (lf 14966972615) (lf 1657385143260282928)) (node (node (lf 85837127663781805736280084) (lf 138548666662936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16711622837) (lf 12765570287955625000986) (lf 3211535)) (node (node (lf 3557138469) (lf 139652607492186) (lf 3557138469) (lf 3557138469)) (lf 12819325111) (lf 14967070879) (lf 3293509))) (node (node (node (lf 385055) (lf 3359103) (lf 385055) (lf 385055)) (lf 4094009387) (lf 129206509478091) (lf 893035)) (node (node (lf 12282159251) (lf 15436144742) (lf 12282159251) (lf 12282159251)) (lf 33538930286629) (lf 6107603027) (lf 208915598639164)) (node (node (lf 4228112411) (lf 12080185396) (lf 4228112411) (lf 4228112411)) (lf 103916399648939) (lf 68725987057755) (lf 3244315)) (node (lf 88859811084653856798556166) (lf 9371806279240076607646) (lf 15101321437) (lf 3293515)))) (node (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (lf 26940786647049) (lf 13624729795) (lf 6644342821)) (node (node (lf 1204243) (lf 12214255621) (lf 1204243) (lf 1204243)) (lf 4228243499) (lf 7315628109) (lf 7449960551)) (node (node (lf 50029859676187) (lf 1187912) (lf 50029859676187) (lf 50029859676187)) (lf 11437233557518980268054) (lf 990910679573102740) (lf 2072825)) (node (node (lf 10805829789) (lf 116560715481146) (lf 10805829789) (lf 10805829789)) (lf 11658617006051033448476) (lf 139103053766861) (lf 3211569))) (node (node (node (lf 1122439) (lf 3506535) (lf 1122439) (lf 1122439)) (lf 8560118009301034123428) (lf 112163408068740) (lf 131407143297191)) (node (node (lf 46732801155093) (lf 2031621) (lf 46732801155093) (lf 46732801155093)) (lf 3288703017) (lf 7449747535) (lf 140203773485263)) (node (node (lf 981871590655615122) (lf 17046839422) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416639157) (lf 16711884953) (lf 3547567)) (node (node (lf 11476983971) (lf 119860995244116) (lf 11476983971) (lf 11476983971)) (lf 139100905971885) (lf 69825364451359) (lf 3359035))) (node (node (node (lf 1286289) (lf 3506547) (lf 1286289) (lf 1286289)) (lf 129205167038635) (lf 12101424440460528091144) (lf 131407546245323)) (node (node (lf 7822230220957885309060) (lf 12214255623) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12550840499) (lf 53331750412361) (lf 811059)) (node (node (lf 14832345243) (lf 102265856147496) (lf 14832345243) (lf 14832345243)) (lf 12416524441) (lf 122610379350219) (lf 3326223)) (node (node (lf 99517413499043) (lf 138553498501216) (lf 99517413499043) (lf 99517413499043)) (lf 12819292335) (lf 17114587295) (lf 3227975))) (node (node (node (lf 1695889) (lf 3473791) (lf 1695889) (lf 1695889)) (lf 7315267629) (lf 120410416439491) (lf 7315742765)) (node (node (lf 18143619768341) (lf 2031751) (lf 18143619768341) (lf 18143619768341)) (lf 11363464596172608782356) (lf 6107586579) (lf 139104060407996)) (node (node (lf 6375858207) (lf 126455917625396) (lf 6375858207) (lf 6375858207)) (lf 105015911276699) (lf 68725718605853) (lf 3211553)) (node (lf 100617059377319) (lf 1564833) (lf 1859683) (lf 3227987)))) (node (node (node (node (lf 73733) (lf 3490145) (lf 73733) (lf 73733)) (lf 10920724715757726105608) (lf 1613893) (lf 195720318058532)) (node (node (lf 82814444134824463330082835) (lf 589829) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449600047) (lf 15906480331) (lf 8523735143)) (node (node (lf 10404224882845128286226) (lf 14630920282) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015642742935) (lf 14967054535) (lf 3162371)) (node (node (lf 15100813465) (lf 128655343566906) (lf 15100813465) (lf 15100813465)) (lf 12685107357) (lf 123709890928797) (lf 3391797))) (node (node (node (lf 1122313) (lf 3162479) (lf 1122313) (lf 1122313)) (lf 1400875) (lf 1630279) (lf 1071984270166769830)) (node (node (lf 99516071190675) (lf 17046683653) (lf 99516071190675) (lf 99516071190675)) (lf 11879702697) (lf 7449731143) (lf 1144045712696983758)) (node (node (lf 1946378261) (lf 102264782405656) (lf 1946378261) (lf 1946378261)) (lf 12416639145) (lf 136904298930329) (lf 3293449)) (node (node (lf 15235113123) (lf 16644735060) (lf 15235113123) (lf 15235113123)) (lf 34638576148527) (lf 123710025195679) (lf 3178813))) (node (node (node (lf 1679493) (lf 3219847) (lf 1679493) (lf 1679493)) (lf 129205167022243) (lf 1477224663142137864) (lf 131407411962027)) (node (node (lf 10256524826167014998022) (lf 1105992) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12282388643) (lf 5436448841) (lf 1851570)) (node (node (lf 12684861589) (lf 123156577386536) (lf 12684861589) (lf 12684861589)) (lf 1531963) (lf 122060556427466) (lf 3211543)) (node (node (lf 810742502000967812) (lf 138553901154406) (lf 810742502000967812) (lf 810742502000967812)) (lf 17114325151) (lf 53332690051105) (lf 3424585))) (node (node (node (lf 1433759) (lf 1089543) (lf 1433759) (lf 1433759)) (lf 12684992683) (lf 981897982156300482) (lf 892973)) (node (node (lf 10330428900450345582600) (lf 17046757502) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 99517816152213) (lf 46734814781461) (lf 210015244632126)) (node (node (lf 14966595743) (lf 139650057355316) (lf 14966595743) (lf 14966595743)) (lf 855787295844221082) (lf 68725987057741) (lf 3178789)) (node (lf 127005338427555) (lf 1515681) (lf 811043) (lf 3473749))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc1a4f7c0cd0a35 0x7ec31e49f183aa 0x27d6075852693e7 0x27de20a84130cc5) (w 0x1bac4fcc73110cd 0x27f63a7807093f7 0x217c3a749ff8e4a 0x280600380710e46)) (q (w 0x26aa501c4770839 0xf0c37f4a05885e 0x27ce36e89f2940f 0x282616b839b06fd) (w 0x11ec505c5d10abd 0x1a2c3448066941b 0x1ea643887a8941f 0x15438f885d0e81))) (q (q (w 0x2e4509c0071423 0x6a50bc0b3142b 0x19a250cc60f0c22 0x1a50dc60f08fa) (w 0x1c943a1471f8e3e 0x1d3c50fc055143b 0xa2c24f80669443 0x6a511c6650cd6)) (q (w 0x19a512c2e305ca 0x73c5084a278b2e 0x1ce43fc4a11800e 0x28ae30486de9453) (w 0x28b6397879f05ed 0x20a2502ca051371 0x4cc2b04a2f8e66 0xdfc0c585609463)))) (q (q (q (w 0x28d605785049467 0x159251bc84d1069 0x183400d4a39893e 0x28f615780849477) (w 0x194241cc8711071 0x194a51fc5fb0cea 0x19aa520c5fb0cde 0x13440424a4384be)) (q (w 0x134451e4a458d7a 0x1f9c42e87ca947b 0x29261478248948f 0x1a525c52f0a49) (w 0x1c9639287230bfa 0x2936340868300a9 0x1872527c5f90c35 0x21c44174a51885e))) (q (q (w 0xb241c682f494a7 0x1e46420879094ab 0x295e16a833d0649 0x1d443ebc8590fad) (w 0x296e42d887494b3 0x297628386d50c39 0x1e243f1c7350fc5 0x8c01082f88f13)) (q (w 0xf641eb808494bf 0x221443e8343064e 0x1ede39c87b694c3 0x21643c04a6386ca) (w 0x29962fc861c8f03 0x14aa533c4430c45 0x21c44374a698b9a 0x29b651787a294d7))))) (q (q (q (q (w 0x1f6a537c3530dcd 0x1a7c22f86ff14d6 0x21943fd4a7189c6 0x200441087a494e7) (w 0x1ffa53bc2f914eb 0x29e62838829109a 0xc9239ac7351001 0x19a400c2d50672)) (q (w 0x1cdc3d34a7b8766 0x29f62c585608f4f 0xc8a53fc5cf0a55 0x1492540c2d5066e) (w 0x1cbc4184a838b56 0x2a1e3d4879c950b 0x2a2629783590dcd 0x218a545c52f0dcd))) (q (q (w 0x217c3af4a8d90ca 0x15ec285475f8eda 0x2a4621a8514951f 0x2a4e2e5847b0acd) (w 0xc8a3c3c7330f0d 0x1b2a54ac2d5067a 0x2a5e4378739108a 0xdfa54cc2dd0645)) (q (w 0x11ec2b14a9b874e 0x21bc3804a9d8b7a 0xe841bf4a9f8e72 0x1e263c4845e9543) (w 0x2a82551c67b149d 0x217c3b64aa185ba 0x1c4090874f0edb 0x2a9e16b837e954b)))) (q (q (q (w 0x2aa638084c10dfd 0x1da2555ca5b0dfd 0x219441247699042 0x2abe2dd8524955b) (w 0xe62558c8650f3d 0x12dc37e47bf8f7e 0x28a6514886e896f 0x1d92559c2ab0109)) (q (w 0x3fc17e8ab59562 0xbf60118021003e 0x2ade37e8a6b102d 0x1e0a400c1fb1001) (w 0xf3c54c4ab9955a 0x17e434f86249533 0x2af62fc86269577 0x1a7c55fc5f90c45))) (q (q (w 0x2b0e4fc87fc9583 0x2a02562c9f90f41 0x8c5324ac787b6 0x16cc3814a65804a) (w 0x2b2e53c8a509593 0x208a566cac50ddd 0x216c3c24acf94d6 0x2b4635686fc8f0b)) (q (w 0xe1239bc7370f15 0xcf4373478b8266 0x2b56271845e95a7 0x219c56bc67b0dd5) (w 0x15ec28587fd0e62 0x1f6a56dc8a315b3 0x16ac21f8457153e 0x9400f8a4b0a4e)))))) (q (q (q (q (q (w 0x16ac2944add89c6 0x206422b85e3087e 0x142c3fd872f0fba 0x138c56e88a30af6) (w 0x94010801f113e 0x2b7e2d5852a95bb 0x206422b85e3087e 0x142c3fd872f0fba)) (q (w 0x227c570c57b09c6 0x22fc56e852f1146 0x1c5c38988ab1176 0x94010801f0e36) (w 0x28ac4594add81b2 0x1bf444d8699144a 0x2b8e43e801d0786 0x2b8c44b820314c1))) (q (q (w 0x10442e78451010a 0x15a42b78515114e 0x1cc4437881b0bc6 0x115c3ed87df0e72) (w 0x10fc267889f09c6 0x7c52585270b56 0x22ac442887d004a 0x22fc38b88bb0e36)) (q (w 0x22ac45d8adb0e26 0x94010871b0e2e 0x22ea22bcadd01b2 0x228c44f871715c2) (w 0x115c299852f1156 0x3640128021003e 0x2216208845088af 0x1eea2f0c5e108bd)))) (q (q (q (w 0x29863d083670e62 0x29c6012801f14e1 0x2b6e3fd88651031 0x1f6a56ec6dd0cc9) (w 0x1d5a570c82f10e2 0xc0a396c0710e5a 0x2a3a3abc2d70736 0x2b52547c0250042)) (q (w 0x100a56ac025003e 0x12d425b4ae3857e 0x115e22b88b6896f 0x1f02572c67b0dd9) (w 0x21043e247c190be 0x294c41147c58ea6 0x28a651486fc95cf 0x21823c1c8650f05))) (q (q (w 0x2bae3758ae994d6 0x1872576c6090c71 0x1cce3ff87331052 0x1f82414c1e10c81) (w 0xb0411e47e1909a 0x2bc6298852695df 0x29423c1c7830f3d 0xec4182479f8daa)) (q (w 0x289e2cc8a2695e7 0x270a57ac5af1395 0x10407f4af78a5e 0x129c21d4af98666) (w 0x29ee1da8a7a95f7 0x3ca57ec1fb0475 0x21bc5034aff8152 0x2c0637788610e72))))) (q (q (q (q (w 0xc6e0d7831b060d 0x2c0e209849b0875 0x284a3f3c85d0fcd 0x46408e846908ca) (w 0x90c123854f0a9a 0x2c164fd8826848f 0x2dc17b4b078c32 0x2c2e33a86ea9613)) (q (w 0x1d0a38fc7210e3d 0x10bc30c472193fe 0x2c3605b850493ff 0xbda3a0c74100a9) (w 0x14bc48d4b0f816a 0x288651080709623 0x1862391c85f0e45 0x2c562fd8b138cde))) (q (q (w 0x2aae1898aab0f59 0x284a58bc6750dd9 0x15f458cc4f109e6 0x2c760f486269637) (w 0x1baa58fc66d0ded 0x10b430c4b218af6 0x2c9635486249647 0x1b22593c4e30da5)) (q (w 0x27e44134b2989c6 0x83610686ca93f3 0x186a595c9f9162d 0x219c596c731104e) (w 0x2cc63548622965f 0x1ce4599c8230c35 0x184c36f4b3590de 0x27fc2178a788c27)))) (q (q (q (w 0x2ce62408566966f 0x1bf259dc5fb0c35 0x18f259ec699166a 0x8043204b3f8402) (w 0x2d0e1de87009683 0x2cf62fd866f1679 0x1bf25a2c5930abd 0x2a1c18a4b478d32)) (q (w 0x2d2634a8622950f 0x1b7a5a5c42f0a05 0x73417c41bf837e 0x22243058a3a969b) (w 0x214436d4a3b9192 0x7ac31248518e72 0x3ac0884b4f8bf2 0x2d4e304866296a3))) (q (q (w 0x2d5607583410221 0x21d45abc85b1065 0x2d6e42d87ac96b3 0x2d7e1898b5d90ea) (w 0x1b6c3128a8510a5 0x138c2f14a8583d2 0x2d8e0f4862496c3 0x1c25b2c0b705f1)) (q (w 0x19b430c4a5994b2 0x198c304892696cf 0x186434a869f0cda 0x10bc28186d50dfa) (w 0x2da45a3892a96d3 0x1cbc43787fb104a 0x2d8440b88190e72 0x1cc443a86fc8ff7))))))) (q (q (q (q (q (q (w 0x1a7c37e47319066 0x246c3fd8916904b 0x16942ab85690b56 0x17bc491805b00ae) (w 0x197c1c247fb926e 0x170c2e685a48cbf 0x1fee02d80570ff6 0x146a5b4c1cd149d)) (q (w 0x2d225b5c0af083e 0xb741be4b49887e 0x2dbe3088a4296db 0x17342d3870d125d) (w 0x2dc602b805b0b86 0x1cc2c9859d0bb1 0x4422cec7fb00ee 0x24404780eb0692))) (q (q (w 0x2dd61a186e696e7 0x1b7a5bbca8d1031 0x182433583bb06de 0xef449589270806) (w 0x1c045a386950d3e 0x24402c80570dfa 0xf3c489436f8126 0x1bbc1c3838d0806)) (q (w 0xdbc437873910c2 0x24cc04980911216 0x286459e892a96f3 0xc1418180c70382) (w 0x1bc259ec8c91112 0x24ac3388b4715d2 0xfc454a80ef1432 0xb5436f8b3d070e)))) (q (q (q (w 0x17bc2ec855716f2 0x1cc46488890686 0x1fec2d5856900ee 0x2dc449b859d1266) (w 0x1fee57486fc8de3 0x1bc44974b3d8dd6 0x2de606681128de3 0x244a5bdc6c50cc5)) (q (w 0xdbc1de83c31412 0x218439c886f0e02 0x24dc499867b0dd6 0x18ec521820486df) (w 0x24ac49389130c12 0x2d1c34a869f0786 0x1d446486fd0e02 0x218456b4a43921e))) (q (q (w 0x290c5bec86f0e72 0x24cc1b786e306b2 0x21121b7c90f126e 0x2dfe4378a4390e2) (w 0xdbc4974b818d92 0x17bc2ec85570ab2 0x16ac2b4807700e6 0xdbe3788b710b3a)) (q (w 0x232408180a101e5 0x294c430459d80e6 0x2c762fc8b1c8de3 0x1cbe39788630dd5) (w 0x20bc39c88610dd5 0x2dc606c80ac8e73 0xbd25c1c38d0ddd 0x14f45bc4acd959a))))) (q (q (q (q (w 0x2e16048808f06aa 0x1b7a5c3c713125d 0x4cc59c4b89837a 0x31c0794b39802e) (w 0x2e2e03988c9019a 0x17b240fc821103d 0x2d7418a4b8d9036 0x2e3e1e182cf0e02)) (q (w 0x1d4c420877b0329 0x20d43114b9180e2 0x1d440384835909a 0x2e4e3378b3a8ea3) (w 0x9825cac2db0dbd 0x21344254b97944a 0x2e6e43b86d11733 0x2e7634c8b81168d))) (q (q (w 0x24ba5cfc3bd0641 0x16c2d38ba18e36 0x1cc45604ba380ae 0x2e8e38b8ba2974b) (w 0x1b6c37e8a5b10a9 0x292a52dc5f90d3e 0x10fc2914ba781b2 0x286650c86de9753)) (q (w 0xdfa5d1cba3125d 0x2eae0798aff014e 0x11525d6c3bd0dfd 0x100a5d7c4e3085e) (w 0x10bc2854bb186ae 0x17e433d89fe9767 0x1134079852a93ff 0x2ac09a4bb5802e)))) (q (q (q (w 0x249c304892a976f 0xe125dcc69f0d32 0x19841c14bbb8cc2 0x19ec3644bbd8ace) (w 0x11f40de8b96977f 0x6f636f86630cca 0x1f7a5cbc0c70609 0x117443387df90b6)) (q (w 0x19ec02086eb1783 0x190c48b890709c6 0x19ec39c8ac09787 0x2f0c21f89270e73) (w 0x1b9c5b98903087e 0x14bc1a18713126e 0x248c2d4852f0a46 0xdbc02b805b0ad2))) (q (q (w 0x24bc38d8933125e 0x24ac34981bc9787 0x16c34a86991772 0x1d402c88891192) (w 0x16c38d85a89257 0x1bfa5dcc92f00ae 0x24ae499892b16fa 0xe1436f86610acd)) (q (w 0xef41e189131672 0x1dc02d892b178b 0x24ae29280a7121e 0x24ac5e3c713126d) (w 0x15a45c280f315fe 0x14945e180731192 0x2e8c5dc892f06de 0x1dc02d8bc49257)))))) (q (q (q (q (q (w 0x2ce45de81bc978b 0x244c33683870d2a 0x2e0c37586ef0dfe 0x21943e4886310f6) (w 0x2f1418a87ab0f62 0xcbc0538713126e 0x1dc02d890301e6 0x1cc02c88891192)) (q (w 0xb1c29280d900ea 0x11420dec90f1216 0x39436f8a3b0832 0x148c4648077037a) (w 0x2f0c1b785251256 0x15a45d1892f1266 0xddc2ce8402837b 0x10442b3851b06e2))) (q (q (w 0x22244648a25082e 0x149429180930122 0x100a3d8cba306de 0xf0c1f783150656) (w 0x24403a80730df2 0x1eb448782c70126 0x244c5c1886710b6 0x6f43d883bb178e)) (q (w 0x3645dc892b1216 0x16402b85690a4a 0x2f0c499892f06de 0x14bc29985a8837b) (w 0x6f4497805700b6 0xdbe41a8876837b 0x6f649787170379 0x209a3b3c85b0ecd)))) (q (q (q (w 0x2cbc37547b190b6 0x21ee16e86de906b 0x1cbe364872f108d 0x10bc28189fb0ff9) (w 0x1ff642d87fc9193 0x140a464c67b1191 0xb2417a47338e66 0x20fe42e883e9227)) (q (w 0x1472495c3d50e15 0x18624fdc029005a 0x120251dc62315ce 0x21743a64ae78826) (w 0x17e42fd89da8e9b 0x2e8e0c3852a965f 0x14625dcc8f70109 0xb1c4c04bbd8a5e))) (q (q (w 0x2ad417b4bc38592 0x7342178732956b 0x2f162778b4a8e67 0x2f1e014802d0a35) (w 0x1b6a559c03b1565 0x39c191485390a6 0x57c0694bc987b2 0x1b225e5c3070606)) (q (w 0x2f3627186970ce2 0x2f3e1fc83f10641 0x2f462d185a100cd 0x281a59fc60d167d) (w 0x62c5254bd39702 0x1843484bd5830e 0x8041944bd780c6 0xb3c1e1836697b3))))) (q (q (q (q (w 0x19bc50c89bc97b7 0xc8250cc8e3114a 0x17f42194bdd83f6 0x1f4a5efc61b0c3e) (w 0x19434747d390ba 0x19b4332468d8d1a 0xdf40aa8a228d1f 0x2a344234a23870a)) (q (w 0x1b2c5f1c6ed17c3 0x2f9e2fc862497cb 0x2aea5f4c4790839 0x148c2d5869f0e62) (w 0x20be521882e8e63 0x1a7c50c8abb0d92 0x1cc429989b909c6 0x3bc00d89a70892))) (q (q (w 0x270c0f980f1010a 0x26ec4df81f70e26 0xb7419081e103f6 0x246c452833f1532) (w 0x63c2f5473191c6 0x5e40a881a09433 0x290e2e6870a82f3 0x2eaa5f5c5ab0a45)) (q (w 0xdf21fec17b07fa 0x5e42014bab85ae 0x134c042417986fe 0x2fbe12f837c97db) (w 0x2fc62d786a90df9 0x1a8c03887c50799 0x2bb44de43cd8d42 0x1c2a3e2c6950d32)))) (q (q (q (w 0x2ba43764aed8d62 0x2fd62b786ea97e7 0x3525fbc26306f9 0x26f25fcc0a302a6) (w 0x217c3e64bfb8cde 0x2ff61c3837c8f9b 0xc4a5ffc25d06f9 0xdf2600c2930522)) (q (w 0x28743cb4add95ba 0x2c2a50ec2b900aa 0x2b7c37e4c038ade 0xc5c31480d9087e) (w 0x10cc40a87ce980b 0x1b2415c848d0f36 0x1c8c00347cf8d96 0x1f3e20387ce8e47))) (q (q (w 0x2b0421f8beb0df9 0x18243068bf697d7 0x113451286de97ef 0x26f432186090c72) (w 0x270c34f86991376 0x1a5447188a50e26 0x186c2fb86de980f 0x1b24424885b104e)) (q (w 0xb5c3ab81c10cf6 0x302638b89c106b2 0x21c4419886f17d5 0x1b24424884510b6) (w 0x15fc3754beb8cf6 0x2d41c98a4d00aa 0x8e40e082f905ea 0x217c602874303c2)))))))) (q (q (q (q (q (q (q (w 0xf2c2d980710e9e 0x21bc37f86fd0792 0x1e843d6883310c6 0x211442d886510e2) (w 0x228c4708849108e 0x1145df82c71232 0x2fac29b86e11286 0x138c471891b114a)) (q (w 0x1d0e4b88985134e 0x18e4295817f17d9 0x1b7451283fd089a 0x8ec0bc840303f2) (w 0xff65fb86de82f3 0x14ac0f080d9062d 0x1b74512844d0c7a 0x21bc37e85ab07fa))) (q (q (w 0x211442d88710f5a 0xafc16086d11092 0x1cc44c281790566 0x1144d389b909c6) (w 0x5e6471891b114a 0x8ec11e81f503bd 0xb1c0bc839d07f6 0x114398898512e2)) (q (w 0x5e6471891b114a 0xff65a38ae91615 0x2fac37386431375 0x1d0c0bc89ba8e9f) (w 0x14dc3708943065e 0x138c60489710e9e 0x1c6c4e189c11372 0x1cc44c287130e2e)))) (q (q (q (w 0x5e66038359134e 0x2efa398cbe30d91 0x21dc3a1c84d1096 0x1eb62b789b68e9f) (w 0x21be432886315c9 0x1d22512c6d50c31 0xbda3a4c055102a 0xe5417b4be38296)) (q (w 0x1c845264beb816a 0x2fb62da8700949b 0xa741894bf78796 0x15fc02a4c05853e) (w 0x1bb437583950726 0x16041ca86ee980f 0x100c0c785ec9813 0x5e60bc89be9817))) (q (q (w 0x2932606c28104c5 0x1c2526cbf71812 0x1c84603474d8e9a 0x1a943538a4d17ee) (w 0x293612b837c8e43 0x20ea603c0b101f1 0x216c3d0483b90ca 0x303e32e85648f43)) (q (w 0x20f2608c5ab0be9 0x138c3e7483d909a 0x1b2430c86ed04f2 0x19ec5278ac103da) (w 0x212c34f8abb0bf2 0x2134413883310c6 0x21cc43b885b10ca 0x26e434f86ff10ea))))) (q (q (q (q (w 0x228c38b871b1382 0x270c1de820b1232 0x5e41e7898507aa 0x1f123e7c9bf1376) (w 0x2e0437f47c5889e 0x19ec4d384e30f8a 0xf441e98085077a 0x1f3c32188e31236)) (q (w 0xf544e187171382 0x5e638d89b902f2 0x11ec30486b30cc5 0x5e60bc89be8f8b) (w 0x19023e7c4530d91 0xb745ee4827889e 0x212e0168b029067 0x2fe2426c49b15cd))) (q (q (w 0xac0ee48638052 0x76e01581da83bb 0x10f20efc02b03bd 0xb421b443d805a) (w 0x10ee016843a886f 0x822103c03b040d 0xa406b42098076 0x81601d820481af)) (q (w 0x28f2079c03901e5 0x2440d04a3d807a 0x29261358a488343 0xb0a022c0370089) (w 0xa406a42c38126 0x34e01480d281ab 0x139a068c02901a1 0x25427444e7812a)))) (q (q (q (w 0x13b604a84ec89d3 0x10e201bc037008d 0xf42284047805a 0x25604a84ea8873) (w 0x2bea228c03915fd 0xf4442402d805a 0x221629b8b7289d7 0x10a573c34f0ead)) (q (w 0x2342724043803e 0x10ce012843289cb 0x1112223c035088d 0xcc0f84445806a) (w 0x7be01981ee83e3 0x742070c03101c1 0x22c15c41d18046 0x2f601080bc8573))) (q (q (w 0x65205dc0210175 0xc406f41958112 0x291601e8a4481bf 0x2f2254dc2d71535) (w 0xb7c5ec4afb8682 0xc6e16f831a95ff 0x28ea581c0131769 0x19ec41a4a3b8bf2)) (q (w 0xf3634f83cc906b 0x1a393c727000d 0x1cac00347298e52 0x1cae3a38054800f) (w 0x1523a2c74500a9 0x1d4c03840558e96 0x1c63aa80708e8f 0x53a04fc759013d)))))) (q (q (q (q (q (w 0x1df40d6414f8ee6 0x13e63fb84f8835b 0x1b6a3a5c8550db5 0x208440546db90ae) (w 0x1d563e4876a8ea7 0x6b23acc7c90f79 0x21c440241ad8f92 0x1dce43287b88ed7)) (q (w 0x214a3bec865100d 0x216c3a547b990ca 0x1e3642e878c8e97 0x1fa23c7c85f0f1d) (w 0x217c40647bd90be 0x1d6e42c875a8f93 0x1c9a3b0c8590ec1 0x216427c472790b2))) (q (q (w 0x1fa642087ec89f3 0x1caa394c8410e51 0x21043a3472b9082 0x1cfe40a873e8e8f) (w 0x1c23f6c8150fdd 0x1f1c0034071902a 0x1563e38054800f 0x6a01cc0390035)) (q (w 0x21f400d407d80fa 0xee01d801a8f8f 0x6a01ec03d0035 0x1ec00d407980f2) (w 0x1fbe463801a80f7 0x6a3fbc8e70035 0x23bc00d480591a2 0x202e466801a900f)))) (q (q (q (w 0x6a406c8d50035 0x23cc00d481591be 0x210647f801a9043 0x6a429c8f70035) (w 0x23ec00d485591d6 0x216646c801a90af 0x21200dc8e30035 0x44042400f801e)) (q (w 0x4e00980848023 0x10a042c8810109 0x112021c087005e 0x9c01b4045804e) (w 0x1f1e00e87c6806f 0x2123f7c8870fdd 0xf3c55040859112 0x1fde45487f690b7))) (q (q (w 0x201a402c8911009 0x223440548079162 0x203644a880c9017 0x208240ac8a11029) (w 0x23044204821916a 0x214e45c88529083 0x215a42ac8ad10a9 0x226442c4857917a)) (q (w 0x6e452801a90b3 0x21764cd856f1331 0x217e33182810cd5 0x1baa432c47d0839) (w 0x10dc28a485d90ba 0x11f423a855710e3 0xc1414381da90fb 0x22260638881860e))))) (q (q (q (q (w 0x1a4a454c1cd14a9 0x1902463c66310be 0xc2a466c03d0076 0x4d2468c02b0052) (w 0x159446388d580c6 0xe401d832691b3 0x2b1437648df85ce 0xe3433d88a911c7)) (q (w 0x23ae324863a91cf 0x222600a82db1111 0x23be2098435118d 0xe344ba856f12e5) (w 0xc8a479cad70dda 0x58428a48f781de 0x169c28a48fb8a36 0x23cc42e48ff91f6))) (q (q (w 0x23ce33d88f290bb 0x25944d088e712f5 0x2dce04780369543 0xc1418582d903b5) (w 0x1b7c0da83029703 0x182c31c4bb585b2 0x2f6630786de9793 0x2fe630882d90dbd)) (q (w 0x304e0158029060d 0x25a44f08b1d1325 0x138c020845c963b 0x305e1e18700982b) (w 0x208460cc5fb0c31 0x307633a86189837 0x30644f34c1f965e 0x308e0c281349843)))) (q (q (q (w 0x2632612c6970ca1 0x279a613cc17168e 0x2722610cc210cea 0x2c92614c9d30ade) (w 0xe42934b258c02 0x132c20e4c2b807a 0x217c1304c2d899e 0x20c2658c2f8cd6)) (q (w 0x268460b89ea9863 0x7fc3204c33931e 0x30de0bf81a0986b 0x30e64ec856f139d) (w 0xc1261dc6751319 0x288261ec0cf075e 0x64461fc4e109b6 0x25342f385e30326))) (q (q (w 0x22dc4ea88f5125a 0x288e12f8a229883 0x310e2ea85d70025 0x31164ea856f1395) (w 0xc4a623c2510ccd 0x1ef42364c49859e 0x14143fe88089897 0x65409e81450a9e)) (q (w 0x179c25b87470ef6 0x2026277856b0bc6 0x46c626c7750329 0x26c09f80b70e3e) (w 0x17f42ff854f0bce 0x1d2c3be881f0a0a 0x21d443988790ffa 0x314605b8b4c989f))))))) (q (q (q (q (q (q (w 0x2a12629c7270fd5 0x10c42814a858bf2 0x1dea62bc57918ab 0x1fa60ca846d0fd2) (w 0x31660ca872b0ef5 0x316e60b87b910e5 0x194a62ec7610ea1 0x91e3b58839048e)) (q (w 0x1fda62fc2c90f71 0x247c009800f0022 0x23404485ea923f 0x318e271845c98c3) (w 0x1d72632c11d1425 0xf1451047298e52 0xad4368475d878e 0x31a643986fc98cf))) (q (q (w 0x3122635c3c30629 0xf0c19681e916ba 0x15ac2824b5d982e 0x2adc5b04c6d816e) (w 0x138c4d74ab78d3e 0x31c61a1898298df 0x13dc27a811b1401 0xe240e482f498e7)) (q (w 0x31de075832298eb 0x15b463cc4dd0bc5 0x31f60ca85ec98f7 0x14c463fc0eb0a49) (w 0x18745b582f89903 0x734641caad1562 0x24944768a20990b 0x138c34c86c8990f)))) (q (q (q (w 0x19bc2718b9c9913 0x322e2038446973b 0x1d4422e845f0fae 0x13dc39347d78082) (w 0x2e9e2d58ba6991b 0x2d2a647c0eb0219 0x31e2648c4ef0ad6 0x13cc38f4c938af2)) (q (w 0x12c42364c9589e2 0x1fc40ca85e9090e 0x17fc39180070eee 0x47408d840f0bf6) (w 0x153c2a68119192f 0x2dc53b8b0c9933 0xbda64dc33314ef 0x1dac3d3854f06c2))) (q (q (w 0x2dc58687f91006 0x15ac27782c90666 0x176403f820686c3 0x149c292844d0892) (w 0x327e53682f8993b 0x32860e181c91631 0x1872651c69f140d 0xbe427fc6d509fe)) (q (w 0x31d61648c74994b 0x329e2be8579143d 0x47420784871425 0x153c2a685e30232) (w 0x29cc3b588511032 0x2c340e181c90ff2 0x15ac27782c914ee 0x32a634c8a0694ef))))) (q (q (q (q (w 0x2a92655c4cb1099 0x20442c44aa58532 0x734489481180aa 0x32be0e6861e995b) (w 0x1b22658c1950bd1 0x1902659c67d09c2 0x10422f4cb5889a 0xda404d8120996f)) (q (w 0x32e63b6878f0496 0xd9a65dc829043d 0xea65ec2f7027e 0xbda65fc013001e) (w 0x3306164838b0172 0x1992661cb6112b1 0x1d2a662c61104aa 0x30fa663c4f10c0a))) (q (q (w 0x332636586c9056a 0x332e1ad83431279 0x1992666c42f0c3d 0x4542b04ccf8c12) (w 0x243c442890299a3 0x243e40c8b60910b 0xd92669c4b70bc5 0x33563b98367154a)) (q (w 0xc546028c5d01bd 0x301466a87aa980b 0xbdc05988f5125a 0xd9a62ec2c91982) (w 0x1edc18a8c05013a 0x24b462e879d0f52 0x140a62ec2c911ea 0x142a212c4f1084a)))) (q (q (q (w 0x27f43a08ca70862 0x10c43a04cd58e9a 0x86a66bc50b192a 0x140a14ec295053a) (w 0x86a3cfc42f0f3e 0x17ec4f14cd983e2 0x7c415b821a99b7 0x7c642885ff0bf2)) (q (w 0x88a66ec24106d1 0x32fa66fc0870116 0x32fa670c201089e 0x3384100852b0b96) (w 0x2cce4288b3299c7 0x1c04541c0d91505 0x33963d58873062a 0x149467280eb1321))) (q (q (w 0x29ac38085ab0a6e 0x982673c79d1562 0x178457c4ce9836e 0x2dc020842f0f3e) (w 0x1cd43d187e1145e 0x3822f0c7a50ed2 0x13cc39140e1813a 0x329c586879f89e2)) (q (w 0x33b634c89d299d7 0xda2392c5ff0e49 0x10943914cef84e2 0x17e45284cf18e82) (w 0x33d634c897899e7 0x33c63a68cf113f9 0x33c4669c5b319a5 0x2cc47a892d19ef)))))) (q (q (q (q (q (w 0x31d452f82f70386 0xb241c689131982 0x1e843fe83c5078e 0x207c4308a6b10ce) (w 0x33e62bd8b8310d6 0x10fc226862913b9 0xb7c17088df03c2 0x3ac19183270a56)) (q (w 0x22e41de85ab0df6 0x22a63d088a88c53 0x33f65c18cfb90ce 0x2c3417d81c70f3d) (w 0x27f43d98335016e 0x24141648cd30e9a 0x141267fc8cf111e 0x1e7a680c4f30166))) (q (q (w 0xbec2828d038386 0x1db468081210172 0x2a3c47a892d13fa 0x1e843fe82c9071a) (w 0x150c2bd8b8310ce 0x16cc2da8965151f 0x341e29b8c7e9a0b 0x734684c0b905f5)) (q (w 0x9c4531879c9a17 0x2cc17d4a6398ea 0x13c0e481211a1b 0xd940d5864f0496) (w 0x1e843a587b706ce 0x6ae164886710c2 0xa641b288a90f75 0x17aa687c2c9071a)))) (q (q (q (w 0x26fa688c4b7032a 0x27f2689c5ab1902 0x21d440d87771a22 0x34443438a1e9a23) (w 0x1bb45c1857f1a26 0xf1c1e28c09071a 0x482688c3c3131e 0xbdc395809b0ee2)) (q (w 0x27f2689c2c918ea 0x344268aca1f0d4a 0x34464a688b711ea 0x287c1388cd106d1) (w 0xe342d585b313fa 0x33461e283c70592 0x34561e283c71a29 0x334434388750dfa))) (q (q (w 0x2e0c2bf85691812 0x23d43dd838d0dda 0x1e943b480fa99a3 0x7c22b8a5f1a2f) (w 0xb246888cd10042 0x26fc298894c803f 0x24b4454801e99a3 0x22a61a08628803f)) (q (w 0x7a688c0eb021d 0x341c4a1401f99f6 0x3846034d19930a 0x287c13883690242) (w 0x27f417e87710ec6 0xb242d985df0e8e 0x1d8e1e283c3078e 0x12dc2bf8c590bd5))))) (q (q (q (q (w 0x1942603c5b319a6 0x32e423186790c0a 0x1d444fe8727143e 0xb241c685b30df6) (w 0x3202231c3c5078e 0x104401d46058b56 0xc9c16f82e10a2a 0x19e6075832315e2)) (q (w 0xccc4a688b90656 0x135c2f54c59937e 0x135e3bb89fd032a 0x316268dc1c905f5) (w 0x2e0c2b4833319a2 0x31661e1898f077a 0x27f2668c1cd05f5 0x1bb268eca1f180e))) (q (q (w 0x14c433c4d1f93f2 0x31e62bf8c788cf3 0xd9a531c2c914c5 0x21cc3d087731a26) (w 0x27f468786ff10ea 0x1bb42bf8a63143e 0x16d4164838d1706 0x2c45524d0f8b66)) (q (w 0xbdc1b383650dfe 0x21843d087b714d6 0xb241c68d0f10ce 0x2faa552c5b30b6a) (w 0x33925f5cc09158a 0x2a344a18d218a6e 0x150c1648d0f154a 0x348e47089191146)))) (q (q (q (w 0xd9c0b6857f1a25 0x2a343b983151706 0x21d443987a116b6 0xb241c68d230e02) (w 0x348e48c88a30a86 0x21843d087b71979 0x343a65ecc0910ce 0x32044454d2591ea)) (q (w 0x22dc69242fd85fa 0x1bc338824a9a4b 0x1d240e18d130f26 0x297c489836706ca) (w 0x21d443987a10ee6 0x298c4968d250e02 0xe345c186ed0afe 0x2a92692c5430592))) (q (q (w 0x1d2c27c8003125a 0x1e4405d824b0c9e 0x4843b787710eb6 0x70c04d82990b6a) (w 0xd9c1b286ff0e02 0x297c4898c7505ee 0x21843d087b714d6 0xb241c68d2510ce)) (q (w 0xe3465e40038a86 0x1d9c3dd44f98592 0x484465836701fa 0xc401787711902) (w 0xb24687872b0002 0x1bb4531857f09f2 0x177c2da85ab071a 0x2ad407e464f9706))))))))) (q (q (q (q (q (q (q (q (w 0x292c48080af01b2 0x193c0438c81177a 0x15a4164838d05fa 0xbf65c185df0b56) (w 0x4843d5877306cd 0xc446b8771062a 0xb24687872b0002 0x298c5c1857f09f2)) (q (w 0x62da838d0dda 0x115c52f8a87112d 0x33940578a2c88af 0x4486852f177a) (w 0xb241c682fd08ae 0x2532000cb830ad2 0x214a17ec98f0c0a 0xf5c5dc44578022))) (q (q (w 0x19e4327c5cf0b96 0x1dbe49788b91902 0x73417d809b0175 0x22dc49687450eb6) (w 0x1d6e037824a8177 0x31d413b87830445 0x1cac40742238392 0x50c1b345878b0e)) (q (w 0x1e0e0b78d128287 0x2760b6809d0241 0x1c020b6ccf9137d 0x2e0c4308a6b15ea) (w 0x2ba438047918af6 0x203e2b785af1706 0x179c3a681451899 0x17a2516cc6119a6)))) (q (q (q (w 0x1dec2368195090e 0x46439687470fe2 0x1bf425d864d081e 0x29ac40f854d0a9e) (w 0x2184435874b0ed6 0x13bc2d78b8310ce 0x272c62288f5125a 0xf141e382c9137e)) (q (w 0x19362bd87ac890f 0x179c2f1848d0fd1 0x327446f448d8a06 0xc9c19182df05c2) (w 0x181c38f47ad81d6 0x6542588775091a 0x46c20785e70bc6 0x1dd42488c7c881f))) (q (q (w 0x1236669874d1a3a 0x3c00980111019 0xb3c67244919216 0x181e683853712d6) (w 0x1c043f4c5ab1a0d 0x298e34386ec9217 0xb3c6354a87871e 0xf1c1e289fc956b)) (q (w 0x319e3538c66989b 0xe3c376827106c9 0xe3e3ba8c7c84e3 0x26c2635cc3f18f9) (w 0x1dd40ca85ed09c6 0xf142d985b50e9a 0x205263ec8f51036 0x4542b3841709c6))))) (q (q (q (q (w 0x4240c785ed029e 0xc8c16f82e101aa 0x3ac295813b1036 0xef42d58b730682) (w 0x3564a680b90716 0x22a65ab88a91299 0xd7c45480d518f9 0x138c3a6838e81ab)) (q (w 0x16d447a89b10d4e 0x31f640d838f8b66 0x132421c8ccf0901 0x14ac3798597082e) (w 0x45407585610ace 0xd9c4f4894d047e 0x1eec63e838b06ca 0x31f634a85ab0592))) (q (q (w 0x48450f838906cd 0x27f422a876d0856 0x20643b986a709c6 0x16d42a182c9071e) (w 0x1ff468087df0b66 0x14ac21f88f5116e 0x25342d580eb1362 0x864631438f98fa)) (q (w 0xe2c05c8cc105f6 0x14ac21f89b1071e 0x1e843ef894d01d6 0x8662d582c918fa) (w 0x22a404680891719 0x86206ac35f01aa 0x35437f8219925a 0xe3e0578b4c81ab)))) (q (q (q (w 0x199206ac0d5137d 0x113453f4b8d847e 0xb8410188df19c6 0x3ac191832715fe) (w 0xd0434f89dd18fb 0xd7c45c892f129a 0x1bf43808cbd877a 0x33da06ac96501aa)) (q (w 0x340463a82f90386 0x33de1648a731562 0x22dc67cccb3143d 0x1e7c08a8cdc9a1f) (w 0x7245138c9b0ac2 0x337616482690712 0x337442486fb1a1d 0x24bc47a8c4d0f76))) (q (q (w 0x16ac2d988b71172 0x3843b480f89a1f 0x64c660814f0f4a 0xccc1868d0f0716) (w 0x23d43a88761016e 0x3862d985b5078a 0x1e845868d0305f1 0x23d462680e10ffa)) (q (w 0x16cc16489e9116e 0x206a070c0b70666 0x21c2f680ff0ece 0x335207cc08d0112) (w 0x73417c87a50e6a 0x2dc07c88b70592 0xd920a7c8f50666 0x4ec1c58a0f171a)))))) (q (q (q (q (q (w 0x27744f18609029e 0x1a54164869f0d32 0x16d42d989fd19ba 0x22e449788f50f76) (w 0xccc05b80f9116e 0x70c678414f8b56 0x340463a8cc105f2 0x1a9c0a787fd0f42)) (q (w 0x27a445b88f5029f 0x2dc07c80e10dfe 0xccc2d985b50592 0xb241c58b0e81c3) (w 0x259407089be8ec3 0x33ac0e182f881c3 0x310440d87fd0f42 0xccc05b80f901ea))) (q (q (w 0x4823ddc8f5116e 0x1edc1208369009e 0x326c3ce84f30f3e 0x1eec1c481c918ea) (w 0x23d43528c4d0eda 0xb2405b80f9116e 0x1c041e283c70dfa 0x3844b289bf0666)) (q (w 0x301206ac54301aa 0x206c3fe8b5b1a02 0x1dd40ca80e18bda 0xe24353874d187e) (w 0xcb45038c5d0716 0x22dc47a898f0786 0x16cc2da85430592 0x281a3ddc9bf125a)))) (q (q (q (w 0x23d44c783c3029e 0x2dc07c89e9116e 0xccc2d985b50592 0x30cc4b287bb137e) (w 0x31f206ac35f01aa 0x3ac1a0810907ee 0x13245b98439029f 0x15842958863082e)) (q (w 0x24bc4a680eb0abe 0x16ac2b4835f1172 0x329c35389fc8f77 0xcb45038c5d0712) (w 0x22dc47a898f0786 0x1eec49685b30b6a 0x1b3a587c9bf0a86 0x2e643db87690ec6))) (q (q (w 0x1e8c3ce87a5056e 0x3134653838918ea 0xccc2ee85b30df6 0x23d445b85790afa) (w 0xe245308c748ec7 0x1bfc35389fd194e 0x23d42b081150ec6 0x15a42a182c9116e)) (q (w 0xccc2d985b50b56 0x259458789bf125a 0x31f434f88ec8ec7 0x305c65e898e94c3) (w 0x2f8a587c6fd0e02 0x1e7c0f84b8d8716 0x7c647a88b70482 0xda4090800519b1))))) (q (q (q (q (w 0x1e743c387b703e2 0x72415b8c750f46 0x1db465387810712 0x1a9434f89fd0ea2) (w 0x15f445b88f5125a 0x1bf460b85430592 0xccc38083c5078e 0x125c2498cae8393)) (q (w 0x2c3c0e489be83e3 0x35606a876312ca 0x1534205848908d9 0x1ff43a5877d0a06) (w 0x13bc404881b1032 0x1a9462681c98f7a 0x272c47a892d168e 0xf141e386fd0592))) (q (q (w 0x15ac4e547638e02 0x1d8e4df87631013 0x26fc38083611395 0x35457a89650ec6) (w 0x1d1c40985b881ab 0xf0c63f89888b73 0x35606a89d48ec7 0x235a409ca7b163d)) (q (w 0xb245c64b0f9902 0x2e361c78518963f 0xe1c2408a0f0ded 0x126c17b808100e6) (w 0x54c05181350826 0x14642b0855f015e 0x2f8e2c989fb0a2a 0x1474077815301a1)))) (q (q (q (w 0x117c21f841f0a56 0x318c46e4c0588ba 0x117a017c035005e 0x3176020845d1916) (w 0x332442487df1809 0x29ec02086f70cda 0x287c61f84851362 0x24bc45c88b70ec2)) (q (w 0x164c2b0892d11ea 0x204a602c33301ea 0x204e50f8cc9090a 0x2d40c98af91361) (w 0x1e945cc87691026 0x22e445b8c050f46 0x164c49688f5125e 0x1edc67786ca816b))) (q (q (w 0x31d43d1879d1732 0x2d41648389056e 0x313417e898f0666 0x16d41e183c50df6) (w 0x45449688f50b66 0x16bc4e585930ac2 0x2ac467240b58b56 0x2534196853117c6)) (q (w 0x16bc4e585ab05fa 0x10dc0a9851c8ed3 0x11f453d86f7141e 0x1bfc34c89e308ea) (w 0x164c2af8561016a 0x27a44e588b9125e 0x3542d585af12ca 0x65426e85ea81ab))))))) (q (q (q (q (q (q (w 0x28c06844dd943e 0x7f4190481382a6 0x2c3e58788ca97c7 0x178a602c2030c81) (w 0x2132631ccb70926 0xb7c2b286df0c22 0x14c43d64c8b9846 0x232c46b83410f5b)) (q (w 0x30fc6584c9b90fe 0x113432486389963 0x33560c28564997b 0x23aa66cc04108b5) (w 0x19ac42f82610406 0xb8416f88cd08fa 0x2332475c6090dbe 0x1b7c17082df197a))) (q (q (w 0x278c45c86950c12 0x1bf434f89dd168e 0x35606a835f1866 0x1b7a619c1190a9d) (w 0x337616f8cbd8c22 0x33ae26f86730d91 0xf206ac0d513a9 0x3ac29384111916)) (q (w 0x14544fd8c810b96 0x14c428c80c10196 0x7c44084c8b8b26 0x22dc27d83c51882) (w 0x23ac4f141f1925a 0x164c4fd86950d32 0x17ac270881091d7 0x22dc03781911882)))) (q (q (q (w 0x344a037c0f5125a 0xe1c53d8367090a 0x7c4664866d0dee 0x22dc27d82c900de) (w 0x3d449688f5125e 0x1be1998c750ec2 0x150c3b9835f11d6 0x7c64b2859313f6)) (q (w 0x7c44ee869f00dd 0x164c4fd85430ee6 0x124c408406f92ca 0x30fc4d885e3196e) (w 0xc5418980dd03ca 0x31d4037898f0786 0x21cc16483330ec2 0x1f7c5ad87a10f62))) (q (q (w 0x207c43b8b9910ea 0x25942a184fb10f2 0x35449688f5116e 0x7c624b881080df) (w 0x138c5b081470bd5 0x25341af8c8a828f 0x83c17c448580de 0x10fc057841f08b2)) (q (w 0x14c457885190a2a 0xc4c06c89b109c6 0x263c1e1832d062a 0x2594037894d090a) (w 0x2d6c3d082c90b26 0x27a406a88750fbe 0x15a41c7851c80df 0x138c65b85e3083e))))) (q (q (q (q (w 0x207c43a87df0f42 0x26c4107c33310f2 0x30ca22cc9650592 0x325c2a644858ae2) (w 0xfdc08848118a9e 0x3ac3d68b7311d7 0x2594195832d131e 0x1eb2619c5311172)) (q (w 0x14c41a080eb11d6 0x5fc1c7810a91d7 0x149429384cf0bb2 0x263c1e1831501b2) (w 0x14c46198b7311d6 0x2d6c3d082c906be 0x253445c896510ea 0x1be06a806f08b2))) (q (q (w 0x26c4085c4e3196d 0x3d4409851d083e 0x2d42c987690ac2 0x16bc4b289e91396) (w 0xb241af806f0b56 0x1be06a88750fbe 0x314205ac2e10dbd 0x214a0bfc8750f42)) (q (w 0xb8416f84598026 0x338c2b083250b96 0x53c07583d710c6 0xc544c7834118fa) (w 0x6540b383c702d6 0x15a465385eb0eee 0x2dcc4d88b6109c6 0x207c5ad82c906be)))) (q (q (q (w 0x24bc45c88b710f2 0x1e846608c75125a 0x25344df896510ea 0x25944df82c902fe) (w 0xb7c1eb8458829f 0xc9c2e785cb05c2 0x10fc0f0852b064a 0x17e449786230c4a)) (q (w 0x11661a089dd01d6 0x1a7c4c7817f129a 0xb240a789dd16ba 0x25944df887516ae) (w 0x14ac2268852829f 0x1da607582e105be 0x27f46538d0119e1 0xf0c18981e303ca))) (q (q (w 0x31d45ad87fd0592 0x16cc2da87a11982 0xc941eb8ce090c7 0x1da463e852b15f6) (w 0x3ac1a0892f1172 0x22a410c84590ed3 0xd7c431898f0f76 0x24b447a88b716ae)) (q (w 0x53c0bf894d0b56 0xb244b289bf10ea 0x1ee20a7c0d500de 0x13bc2b58a771022) (w 0x33040a78af51396 0x1df443a87a10592 0x259443c881f10e6 0x26fc49688f5116e)))))) (q (q (q (q (q (w 0x31f20a7c06f01aa 0x24bc45c87690c9e 0x193e4a6835f02ff 0x13bc2b58c990f71) (w 0x1df4164864f1396 0x22dc43c881f10e6 0x1162327c9bf11ea 0x277434f887516ae)) (q (w 0x153c680840e8ed3 0x15ac3dc84850a9a 0xb243b489cb09de 0x21cc3be88750ffa) (w 0x23d445b8879103e 0x103e4df864f129a 0x1eec10c817f08b1 0x25342078af50c52))) (q (q (w 0xcac1968333131e 0x1bc4b289bf029e 0x35443a8b5706be 0x7c001406f93aa) (w 0x13ec00f84f909f6 0x7e14c8d048007 0x25940018c4519f9 0x7c380400393aa)) (q (w 0x29ac1b383650dfe 0x15ec5c188610f6e 0xc0b689bf0f22 0x27544b2838d0592) (w 0xcac2b4876e8007 0xcb44c78333129a 0x7e03789650006 0x23d41648a2d19a1)))) (q (q (q (w 0x207c38083c5078e 0x2e0c433886b0f42 0xccc17e838d003e 0x1bc001832d13aa) (w 0x13ec62c401f92ca 0xc00f8873151a 0xd9a06ac06f12ca 0x15fc06a82710176)) (q (w 0x2a343b98b831812 0x7c43a88730f42 0xccc27d838d0592 0x2594037800313aa) (w 0x2ee1de87ac803f 0xd7c00f89cb101e 0x253419588b913aa 0xc196898f0666))) (q (q (w 0x313200fc96500de 0x334c17d85051a06 0xf1c1e28629145a 0x22dc4ea82c906be) (w 0x3564a6892d11ea 0x2aa42da8299151d 0x1c0437f836706ca 0x1ff41c682c901aa)) (q (w 0x1edc4338b570f42 0x21ac40f886114d6 0x3564ea857b1706 0x3544e58487101d) (w 0xcb44c7801f137e 0x2754001832b0666 0x2642001c06f12ca 0x1be1a1801f8e2e))))) (q (q (q (q (w 0x236406accd50abd 0xb7c42b814f88fa 0x277c30486df05c2 0x26445a3869f13ca) (w 0x5b637e86950e2e 0xb8416f847d10ad 0x277c30486df10be 0x19c5a3869f13ca)) (q (w 0x16542c988bd1322 0x1a540b68591037a 0x204c2b0416d8dfa 0x104421b417f977a) (w 0x1654068851b0433 0x148c077817f0b22 0x1c5c4c8852f1496 0x5b42d5827181ea))) (q (q (w 0x253a17ec3c306be 0x16ac38b89911a0e 0xf0c1af82fd02da 0x287c63189b282db) (w 0xf1c61f86a5189a 0xbf649888f9078a 0xbf466481f10bc5 0xf1c27d8761187e)) (q (w 0x31d41648a5f078a 0x137217ec93111f2 0x1d343ba89b3028e 0xf141e386a5189a) (w 0x3322207c93111f2 0x297c58f845983e2 0x32e2243cc750592 0xe1c17b89130386)))) (q (q (q (w 0x63c50f84030ce6 0x1b442f487770566 0x297c61f8cb11992 0x32b226ecc750592) (w 0x103c24384dd0716 0xef42a184fb05fa 0xb2452f83c5078e 0xbf649888f918ea)) (q (w 0x16ac1388c81129d 0x1c5c4c8806f05fa 0x21d43ef87a10786 0x21dc5cc88730ee6) (w 0xc0b68879103e 0xb241c48d1a84e3 0x16245b089b285fb 0x313402780530f92))) (q (q (w 0x13ec37d86a5081e 0x22ec49888f90a86 0x146405782fc881f 0x150c27d856908b2) (w 0x32c467c877688b3 0xccc45d893111f2 0xadc33f86ca890f 0x23e422c848689bb)) (q (w 0x253c29e88bb1262 0x26ca22cc4dd0666 0x52c0a285e909c6 0xb2422c838b05f6) (w 0x253c20787e9039a 0x9c419987171322 0x21e43d08b99103e 0xf140b6887510ee)))))))) (q (q (q (q (q (q (q (w 0x52e00183c70786 0x26420b6c7170005 0x1f6c16f87a9062a 0x104271845d10ae) (w 0x113436f89b30152 0x1a7c4f289df0c12 0xccc21f80d90d32 0x148c52586ff0592)) (q (w 0x9c629787010b56 0x1c94125809b06d5 0x73464182f90bfe 0x1a9c34c89fd0f1e) (w 0x3394673877318ea 0x253c6408991065a 0x16ac2da852f04e2 0xb2438086ff1552))) (q (q (w 0x9c645d893111f2 0x2ea2207c3331719 0x138c5b0845d0b56 0x103c2b489b30082) (w 0x1452207c2c90a5e 0x2d84466856911de 0x1b7c4d982e105be 0x1a7c4f289df0c12)) (q (w 0x14f445e86950d32 0xe2c0a144598fd2 0x138c5b086c903e2 0x1fa422c84dd1366) (w 0x24c42a184fb0592 0x43a0a1c7731176 0xc5406c8b73071e 0xd6c0a18991065a)))) (q (q (q (w 0x207c207894f0a7a 0x1e845ad87df1732 0x21d4439887710f2 0xb240a5816d04e2) (w 0x10b465b41438006 0x52e63d881b0fbe 0x117421f81cd1975 0x7c63d187870fc2)) (q (w 0x44a138c1911441 0x31d450f438b9432 0x7c41c7c3330ec2 0x26cc02084e30296) (w 0x279462689df0c12 0x2d1c34a86a50d3e 0x24c447c87010dfa 0x52e19985af1176))) (q (q (w 0xb240a5820f1365 0x2ec4c8414b8b5e 0x22f41af8c170e02 0x52c4a7835b0b5e) (w 0xc0a1816d139a 0xbe4057838a8177 0xcb40e6894f0592 0x26cc27188eb1322)) (q (w 0x21e43d0881f16e6 0x14f41ad80bb10ea 0xc1af814b129e 0x5b44e685af117a) (w 0x88c36940bb8286 0x21245b08ca7056e 0x32da0a1c4e31036 0x1f7c1c7814b8856))))) (q (q (q (q (w 0x31340a1816d8f42 0x10419986fd0d4a 0x1f740a5414389c6 0x17b40c98cf7143e) (w 0x212436882b7194e 0x138c05b83331036 0xb245a6414b82da 0x111a0b6c0b70666)) (q (w 0x7c665b845d0842 0x138c2f581470329 0x3ac29b8110841f 0xe2e3ea84448447) (w 0x27f2207c32d0629 0xf141b086a50392 0x1c0437e8b47078e 0x31f44a741c98592))) (q (q (w 0x1a7c4ef89b30286 0x1bf41de899100de 0x23e41af8701182e 0x24cc45d88bd1262) (w 0x26cc271814a80df 0x23e41e286fb189a 0x16cc2da88bb1262 0x52e02081f08287)) (q (w 0x52c3ee8ab102d9 0x1cb43ec89b309c6 0x50c37f86a70d3e 0x16cc2da893111f2) (w 0x329c5c880e08287 0x31d466089fd187e 0xcb45038ce70d4e 0x253c3f489910786)))) (q (q (q (w 0x1bc2da85b30286 0x22ec49888f90592 0x21d43d0816c80df 0x1dd410789b281c3) (w 0x24c447c83c70e9a 0x215a0a1c6a70d4a 0x11f4072824b0346 0x1d2433581110f26)) (q (w 0xdac1c4823f0a6e 0x63c5c8816906ce 0x2d8464985eb0afa 0x50c5b989b309c6) (w 0x1a7c4f289df0c12 0x1a5435286a70d32 0x22ec49888f90592 0x103c4c84143929e))) (q (q (w 0x5ac29b811101d6 0x63c50f84d7078e 0x17ac2be82b5056e 0x138c5b08c930da2) (w 0xd6c0a18b731366 0x23e416480e1129e 0x21d45ad88bb1262 0x21dc5cc88730ee6)) (q (w 0x2c32070c879103e 0xbe421585df1942 0x2dc3b08cb715f2 0x218a0a1c2c90666) (w 0x253c3f48991065a 0x3844d984e30286 0x1ff43b387a10fbe 0x24c447c806f10ea)))))) (q (q (q (q (q (w 0x23e40e4406f9176 0x313c2b585af1262 0x27342d784ef0ad6 0x22ec47c82c900de) (w 0xc05d87171382 0x1bc38b896680df 0xccc473406f8006 0x222a070c06f0177)) (q (w 0x2b920a1c8970cf2 0xbf450f414b871a 0x15fc28c8143015e 0x179c0b6cbc70ad2) (w 0x70c12541c99722 0x4f417d81f186d2 0x51602782c9028a 0x1e3c0e485810bce))) (q (q (w 0xf1c1de838d189a 0x31f449241c9878a 0x207c0e48901121a 0x218443587a10f6e) (w 0x22145e3814b10ce 0x2d1c352869f0a5e 0x1c041de86fd06be 0x23b20e4cc171996)) (q (w 0x298446b436198fa 0x72443f88c51196 0x305c37e83bd1996 0x21ca0e4c35f0e02) (w 0x3840e4838990de 0x386001806f071a 0x7264398a8d11e5 0x103e5c18b770bc5)))) (q (q (q (w 0x1a0c453891d0eb9 0x302442e857f0ade 0x83a22cc35f1706 0x24743a389a90ef6) (w 0x207c1e283c70ade 0x17a2107c45910d6 0x2e42243c08d0112 0x31343c785e7028a)) (q (w 0x207c107848709af 0x218443587a10f6e 0x2ec1c6845910ce 0xf1c5a3806f01c2) (w 0x1bf43528701078a 0x1c0460b83bd1936 0x1bc07080bb06be 0x38603780e10392))) (q (q (w 0x72605881c308c5 0x1a0c3d18b990d9d 0x1d741c7820f856e 0x3204486438f989a) (w 0x83c0b644599202 0x1bec2d98c4d0eba 0x16042bf85ab08b2 0x2f1c2b481430bba)) (q (w 0xbea0a1c3c3077a 0x260a010c0210046 0x1b2427189411902 0x21a45cc867b0b56) (w 0x332c58781431706 0x14bc2d583c30df6 0x8417e8d1c8287 0x21ac3d08a6b103e))))) (q (q (q (q (w 0x19ec376886710c2 0x5b61c682c90d4e 0xbdc17d82150da1 0x21d443b87a11732) (w 0x1464057816d0dfe 0x15a42bf85810bba 0x11642da838d0592 0x5b629785ab161e)) (q (w 0x1404d82fd0495 0x92c0e182fa800b 0x14090804f027e 0x1c43a387930ee2) (w 0xd9437f86a70d32 0x1e843db8a6b06ce 0x5b45c1886710c2 0xe341648459161e))) (q (q (w 0x16cc2da85af0b56 0x37c3af809c800b 0xbdc18a83670136 0x21843d08b5b0f6e) (w 0xcb400084f910ce 0xb2405d8143000a 0x3842da85af071a 0x2b42000c00300de)) (q (w 0x16356844306de 0x1dcc52a878303e1 0x1bf443a88730f42 0x1d743a486a50f26) (w 0x246447086710d06 0x15fc2bd856f1146 0xf141c68b830dda 0x33ec164833317d6)))) (q (q (q (w 0x15fc68a40df8666 0x24642bd848681c3 0x3862c080e08287 0x17a436381cd17bd) (w 0x32c45b08051028a 0x1d1c3c787cd0ef6 0xf1c5a386a5189a 0x1bf41648021078a)) (q (w 0x301c5c885e680a3 0x1e8401083c5078e 0x14468582c9071a 0x843db87b101c2) (w 0xb241c688670f42 0x50c4308a6b0dfa 0x1460a5886b103e 0x250c34f8c7d1375))) (q (q (w 0x193448d88a5130a 0xf0c1de835f0af6 0xf1c02882fd145a 0x1bf443387a1078a) (w 0x21ac40f886114d6 0x2b041b040518296 0x231447288cb11ae 0xd7c028803510fe)) (q (w 0x219c5ab83c3077a 0x1a9426b40518296 0x1e841e283c7168e 0x21ac40f87b70dfa) (w 0x3864308a6b10ce 0x15bc0708b6111b9 0x21ac40f814300a2 0xe3406f8ccb0296))))))) (q (q (q (q (w 0x228c1c740518786 0x16cc2bf857b0bba 0xb241998beb0df6 0xbdc63a81c881bf) (w 0x20f43db802114aa 0x219c43488610f42 0x16bc1c680df1706 0x37e164833317d6)) (q (w 0x24642bd80b701f1 0x3e656282f681c3 0x23842bd80b71706 0xb2419980e101be) (w 0x15ec68c40df871a 0x21ac40f8c6a8287 0x1dec43387a10042 0x2e42d983c50e8e))) (q (q (w 0xb245c1838d078e 0x1d2c2058502828b 0x514120879f0e4e 0x2cc05c812106d2) (w 0x31343a8876d19a2 0x1ff42d983c5078e 0x1e8401088610f6e 0xb241c68b8310ce)) (q (w 0x341c48641458b5e 0x341c46b416d9202 0x5b40a288cb0393 0x16ac06f81431a32) (w 0x2c22028c3c300a2 0x1e4c3ad40df8666 0x15fc33887491a26 0x1bb41b383650386)))) (q (q (q (w 0x8452a8c751706 0x21cc3d08a8d0ee6 0xb245f5838d10ea 0x2a920a1c33301c2) (w 0x2fac40788a311c2 0x38619980e10592 0x15ec06f8ac51705 0xb240a1870101c2)) (q (w 0x1c02070c80f071a 0x348a0a1c38d0712 0x26dc68c832d09f2 0x3840a185ab101e) (w 0x4840e18d08828b 0x1dc40d584f30f3e 0x1c43a389fd0f26 0xd9c43387a10042))) (q (q (w 0x21843db83650532 0xc640e440218592 0xc601880331196 0x5b429b832d19c9) (w 0x1bfc01880211202 0x21845468b5b14d6 0x5142bd8b8310ce 0x50c2d585b50b66)) (q (w 0x203c1c682c901c2 0x1bc001800100a2 0xb7c0a788de8003 0x258430486df05c2) (w 0x2d1c34a869f12c6 0x25741c488910dfa 0x1ba41af85690ade 0xc61e18955077a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5152286690872984698723318855278633),(1,628948501622741371979892744245),(2,4685936919366223913033),(3,15089733908562725355524),(7,927837191354343568),(8,927837191689978000),(9,927848737300267152),(13,954869784503271508),(15,136901412487222),(16,34803245552816420910484133675151011970503202177030),(22,121510263562434),(23,22012502023),(24,2051913589485364491732206544802268442115137576),(27,11275468937),(28,873787398286360708),(29,873790147803627652),(30,896322989347455108),(33,145138219417609),(34,10201727113),(35,14228693186),(42,15089778950057228369924),(55,5152286690872984698738164812439605),(56,14942214005766452543494),(60,873787398823231620),(61,873794545850138756),(62,932351786366419076),(66,113261375897733),(74,15034097870),(78,1270064574820999191),(79,128149162370373057381564435),(90,15168102547),(93,562982392571437081),(94,10182981059645553156114),(104,810733705035423890),(105,954848893111279762),(106,120960977551519),(107,954862087519273109),(111,93090424327064095132295193),(121,819742003801809042),(124,14056689230934203318292),(133,12101501001654058950681),(161,4686035996356855160885),(163,1585320401457192989),(165,208915598368821),(188,116560783286356),(191,75263823616291722006790296),(202,1297054836638056472),(208,1008894837821505688),(214,130869835760325128897200163),(222,1810577),(223,11946778787),(232,10773132750418941878306),(237,94569275629730),(238,98967322140834),(239,98967590576290),(247,10847144907794660253730),(258,819750800968704162),(259,1035923583082487970),(260,1035927981531652258),(262,13577299093585620426789),(268,13691838661),(273,9187307311654845489288),(291,37726237701609613682603340368872850858710633857028),(312,132042519879860060414092993991965904257028),(334,10920972421984172711972),(348,1369121227842879528),(353,97318457409704),(397,6752323574330410852500),(452,25703718972),(453,1765453939715137602),(486,33551491807343808140673030),(510,572025879334207580),(519,37782510954696409239478325),(530,1531274456545730627),(537,11953868503918762827842),(539,13691822274),(540,126457663250626),(541,116561924366530),(542,14228750533),(546,1468216364308684866),(547,1468229558850871362),(552,819753549076562071),(555,74961001748459372992938128),(578,104575662488404121520398365),(582,2341916595716227691487265408642707727887072849219209445380),(584,927840490963058740),(603,210015244394575),(626,12396644407632502292552),(627,14027440332),(628,123159329751244),(629,126457663250629),(630,15034097868),(639,1603328202158407701),(707,1947341606001797778061369811271684),(718,833265996756328593),(732,237713202851774099552966148102),(752,765076263865765949088377110553),(770,117110270533727),(771,69124906650506719406800708164840259636),(777,1053968769662468258),(806,981901275388715101),(815,72241988714110318246510746),(838,16913375466),(839,1071985919098437741),(877,235302065684530),(888,3121511),(911,14351864145614343290884),(912,520014597561169293900853230284507726266372),(913,14499438098204019703812),(914,1769969080590188548),(915,14647012050793696116740),(916,10219793473103403728900),(917,14794631044877875544068),(918,15089787958356128956422),(919,563010433809350736),(920,563010433809252412),(921,29622077164319030540410921),(922,3514709),(923,3547433),(924,572025879065755718),(927,3318025),(928,14315015698961427202052),(929,233654610411600),(930,14610163604140780027908),(932,14942204997467551956996),(933,231453774987314),(934,14351918195407746891782),(935,210564866228304),(936,14610172612439680614406),(937,3514715),(938,3547417),(939,102816686710948),(940,3547451),(942,21103076649220553042591711637287256068),(944,11363460092572981239833),(945,554664240952521535484949159995),(947,3449113),(949,3383643),(950,3219739),(953,3416379),(958,3416411),(960,3252519),(962,3449129),(964,1337613074693652488),(965,8080529691030267969683),(966,3186987),(967,3219755),(975,14499523693536048365572),(976,3449141),(979,3547445),(980,3383607),(984,3449189),(987,3383611),(988,229254751731762),(990,3219787),(991,14315231881091403317276),(992,3219773),(994,1062978720179642575),(995,106663500726277),(998,3219781),(999,13577299093587768172613),(1001,3187015),(1003,446467414680003430744182654815005625679878),(1007,3449161),(1008,3481929),(1009,3514697),(1011,3187019),(1014,3318091),(1015,106663500726289),(1019,981891382267494490),(1021,209465488818270),(1022,3449173),(1024,1040432131384615062),(1026,873790697559441448),(1027,1035934577795940454),(1028,1117012560865632341),(1029,873787398353469464),(1030,873797294629208116),(1031,38388006895682099480059957),(1033,98966449619093),(1034,106663500726344),(1039,3514721),(1040,1053948976305422442),(1042,210015244574814),(1043,1071983720075485350),(1044,1071983720075411495),(1047,3023207),(1049,8523251548799699968169),(1050,68726054158372),(1052,3383659),(1053,3416427),(1054,3481963),(1055,3187055),(1056,1144020968852832382),(1061,14228742341),(1062,128656686538949),(1064,227055728476210),(1065,136352462291090),(1066,1008912980031717472),(1067,1135013769598091388),(1068,873798394140835894),(1069,139100771770522),(1071,1071985919098699949),(1074,8670987648569087393987),(1080,990910679573168322),(1085,15168135351),(1086,8670974137771413381323),(1088,6789217068525479542932),(1090,136898928885784),(1092,959367887847751827),(1123,9298230999068712730826),(1124,563000536661114953),(1126,71939609680752668994322564),(1128,103366442524805),(1130,923340188796805266),(1137,169882935984188),(1139,562982392772861993),(1143,76171108344370895294865603),(1147,855785096552530067),(1149,118761551593629),(1151,76170591758970140204040388),(1157,14094433969236895326270),(1159,1873550777609060425),(1167,981897980142665818),(1173,140203706269883),(1271,972894630655205529),(1272,6789217068525546659988),(1273,8560329690579088072873),(1274,118760544854169),(1275,1071986469458452675),(1276,3121509),(1277,14765695109),(1278,14462598659850004201478),(1279,1603350193733541961),(1280,1582191371073917402547305542893572),(1281,8338914723447854104771),(1282,123159530176581),(1283,1720444884026351671),(1284,104466155479194),(1285,1148538865957069002),(1286,1148547112361484495),(1287,9335119983611806351492),(1288,12629004730223369785420599748915675140),(1289,1541626551262151142884897198227460),(1290,115708633757849303062952939926953771712516),(1291,14124589081768713752801872549542674436),(1293,1062978719374139562),(1294,188181697009966716149051817988),(1295,14499483139698522718212),(1296,1582216129875072045039775274549252),(1297,4827795385798881102874204188049540),(1298,195720318181444),(1299,9335047917222749143172),(1300,187475256262750),(1301,15772475570),(1303,3481957),(1304,999920078253678739),(1305,66499000599488435621978266),(1306,1531305793096949842),(1307,3481959),(1308,1067474072664383642),(1309,495455339551440964),(1310,1076469725167599760),(1311,1630371791967707210),(1312,199018987479082),(1313,140203706245310),(1314,9408915964909761839248),(1315,2711877),(1316,1342104578082299938),(1317,136904097570966),(1318,8670825501939333480621),(1319,195720318345252),(1320,1603335349118509092),(1321,3383655),(1322,11363757331797856657444),(1323,1121496924677259414),(1324,12064521930267762491398),(1325,572013783833788466),(1326,13135613051088314597396),(1329,208915598377005),(1330,23891599365),(1331,13208364209366475857993),(1332,140202431004822),(1333,3383679),(1334,2924853),(1335,1121523865061073065),(1336,4685936918815058673669),(1337,3416405),(1338,2793781),(1340,1607831801718931476),(1341,1139522868595523716),(1342,1013431976647631002),(1343,120409812099222),(1344,104465887043734),(1345,14496292887),(1346,4058747612061388652585),(1347,208915598368813),(1348,136904768659625),(1349,136904768659640),(1350,3416445),(1352,990910679573176515),(1353,129207314800794),(1354,1121500773102297238),(1355,210563859578928),(1356,102816686727318),(1357,1139515171880214682),(1358,8670983145520625213594),(1359,227057674731582),(1360,9150422829057950326840),(1361,195721459195940),(1363,855787295844245658),(1364,210015244378174),(1365,38387453335714659312222246),(1366,3416421),(1367,123709756735638),(1368,3416373),(1369,927846537807249552),(1370,11437553315291949621270),(1371,4685936918816468205641),(1372,2924841),(1373,196821105041446),(1374,196819494158374),(1375,196819964190790),(1376,196821105041478),(1377,3121493),(1379,140200014946454),(1380,14093884489946423222334),(1381,29621818896386251586568212),(1382,37782326334113491792052260),(1383,3137893),(1384,1720444883556876367),(1385,1121523865061089461),(1386,180326417113093),(1387,25502392412),(1388,563003285440069652),(1389,2892117),(1390,71939794188723605458084010),(1391,13288783967),(1392,2941257),(1393,7010609525906390458528),(1394,25502392380),(1395,136901748498596),(1396,3137917),(1397,210564866211932),(1398,1148547113099706558),(1399,8560118007651766665352),(1400,117111277166742),(1401,1139511872942653588),(1403,1144051209113419860),(1406,70126220762173494508462216),(1407,1040435979809480854),(1408,38388006954229444257472567),(1409,8523395668385687912600),(1410,196271215050844),(1411,563009333626634308),(1413,208915598762076),(1416,136903761469524),(1417,195720251195460),(1418,23891632196),(1419,208915598762044),(1420,1724210337328127398455371941068804),(1421,16118775923460139257683014268722659332),(1422,108208232837426736717086790),(1424,1711436585126076501),(1425,1603340847549096009),(1426,1612358492768493606),(1427,1657384043010400304),(1428,1657385143260422217),(1429,196271215042620),(1430,231454446207012),(1431,15705358435),(1432,13208440772759500111942),(1433,486442641329111076),(1434,210563725279268),(1435,3984938119419493163028),(1436,70730351788226115544768659),(1437,195720318378020),(1438,4686036005156035477596),(1439,1044962120432017571),(1440,8781690634857772146851),(1441,210019539738718),(1442,1139532766214004938),(1443,210015244607582),(1444,1612420071593664610),(1445,1531274456545771593),(1447,1612349146650828835),(1448,7969822202790015082632),(1449,1071986469458731210),(1450,972878135564640392),(1451,3449191),(1452,3137895),(1453,3449143),(1455,14130485214428430483494),(1456,1585320401457348681),(1457,13208364209366475661353),(1458,93090424309049696622772249),(1459,195728975347780),(1460,1603340847884443689),(1461,118761550553109),(1462,855787295844262058),(1463,1071985917487964323),(1464,801725406000603159),(1465,1376393),(1466,136904768684215),(1467,3121505),(1468,65289853400927223680278664),(1469,628944875251336109586487263406),(1470,25703719004),(1471,3137905),(1472,6936804533563573993620),(1473,1711436584052023349),(1474,1121513417351569553),(1475,2089105),(1476,15168004259),(1477,7859132730048387391633),(1479,4685896365526550503446),(1480,193132549993065123368197554182),(1481,23891632164),(1482,15168086163),(1483,7859159753297432559763),(1484,3481969),(1485,210563859349552),(1486,572015983058468937),(1487,828762948696850495),(1488,1843345),(1489,122059079803039),(1490,572017632728563782),(1491,136903492624407),(1493,855787295844245674),(1494,210019539738734),(1495,1477234009796321350),(1496,7010609521507941220505),(1497,1531274456545697812),(1498,103366442524835),(1499,837767947586076827),(1500,1117005968963780752),(1501,71032767638504118662086810),(1502,136903963353236),(1503,202318529019984),(1504,1715915443392790536),(1505,102266795630643),(1506,1531274456948449353),(1507,14497259653),(1508,1071984270166769859),(1509,524942193923226595085950009476),(1510,13577366647034436395081),(1511,103916131205286),(1512,9335047913924214259844),(1513,4685968450060233957431),(1514,136903493410975),(1515,15906717853),(1516,15772180658),(1517,11585127268431583174682),(1518,8523251547150365376681),(1520,3121521),(1521,7010591510958326538403),(1522,563010433809088560),(1523,196819964190758),(1524,8670987641972017627331),(1526,1720444883153960991),(1527,8670825501939333480611),(1528,14093884488297558581339),(1529,210564866211900),(1530,1711436585126076507),(1531,1720444883153903647),(1532,15772065955),(1533,128657088421972),(1534,855786745484361789),(1535,8670825501939333480623),(1536,11437233557518980358191),(1537,1711436585058967643),(1538,8781690634857772146863),(1540,1711436584387518493),(1541,871567218570143939224543133776),(1542,1067481766225600674),(1543,8744815157811736830106),(1544,8302025743848535490655),(1545,101167217918085),(1546,12101501001654193168409),(1547,1720444882952609847),(1548,195720318378052),(1549,107603031895715890569510980),(1550,1603350194002083908),(1551,13135135749246232125508),(1552,13135225823437870047300),(1553,1004404981955256466),(1554,13355929156956256485450),(1555,14094366414690983854139),(1556,8634085152667758051421),(1557,972884183012753540),(1558,1017936125225369795),(1559,71939757254709658328088738),(1560,71939757254721204609564834),(1562,8781690634857772081315),(1563,1008928922883293336),(1564,9371954915616207380573),(1565,1053942376752324662),(1566,959367887847833757),(1569,1148540513613627536),(1571,8781713157803979694253),(1572,11437260581316170539046),(1573,14499618266382263214146),(1577,12212041833064035303428),(1578,1531274456545771597),(1579,1531277205324841037),(1581,38387010757986372278476850),(1582,812187196989004174504354979865),(1583,1878054926186668085),(1584,193520556818449),(1586,123875410563966681466545386598760192196612),(1587,1657394487229800489),(1588,228706942304350),(1590,102762273745468080341295129),(1591,128649974784081),(1592,136901613387830),(1593,15121652085187000624538223610226065412),(1595,855785096552530073),(1596,12987070831177568460873),(1598,38385900696466082314202934855156760708),(1599,122060287697049),(1600,122060086370457),(1601,1032507282617020698194937790500),(1602,1032507282617020698194937790505),(1603,4665206772184756009858194104090628),(1604,13577375654783715385417),(1606,119989245278008415965200388),(1607,7969822202790015082644),(1608,1531277205727518793),(1610,14351949740946371952644),(1614,5152286702359551178777186704572566),(1615,13171227499348166475796),(1617,1720444883556589623),(1618,881506398395621404264207106084),(1619,118780540864369113610452996),(1620,1720444883825025079),(1621,128657827389637),(1623,1603340845535633449),(1625,202317522280525),(1626,1071983720075387046),(1627,12101424440460393652249),(1630,15772041379),(1631,62266099929281262238433412),(1632,11363577187812761837597),(1633,12987264485961545515048),(1634,1071986469458256035),(1635,1896074272699867186),(1636,500913923183303871673038402944623393685508),(1638,1603340846676647972),(1639,1071986469458731178),(1643,462799306858638164499079739519266533195780),(1644,12101392913613734617113),(1645,16644915299),(1646,15772082339),(1647,1333096278779002897),(1648,571988448961663563937520681092),(1650,125736254805352517990801458),(1652,837765199746654375),(1653,1657385143193149513),(1654,1053965466630742112),(1657,1603338097897578532),(1658,1053941277374930996),(1663,157163363627086449805823321290617278359495102913760730048681541662),(1664,1531274456545533971),(1667,136904097325209),(1670,93090424327064095132254227),(1672,7969822202789545279624),(1675,11400340052877007552520),(1679,196271215050812),(1680,1030041373962983077178614669362)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475463,get4 s2475463 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475463 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e0c435881f1985 0x25541a1838d0062 0x138c4ac40518786 0x9a45cc82b90da2) (w 0x16545c1806710d2 0x1e540bf85690b22 0x16cc37d895d0e9a 0x3d402885ab0b5e)) (q (w 0x2244483890500de 0xc1e283c7119e 0xae436940518002 0x2954271867b039e) (w 0x1e543d9833512b2 0x29ac37e86a50e9a 0x21a443087a11732 0x18140188b8310ce))) (q (q (w 0x25541a180511272 0xe341e383c3078a 0x4467890500de 0xe341c440318006) (w 0x1c8454687aa80a3 0xb7c0f789550632 0x1b7c05488050346 0x113406c87810c12)) (q (w 0x292c3a8896312c2 0x1a6434f852f0a46 0x1bfc2d585b50d4e 0xb2402887011552) (w 0xc4467888f120a 0xc6000806f0006 0x24e405b8cff05ed 0x255466185ab1a0e)))) (q (q (q (w 0xb241e383c3078a 0x4ec68081208153 0x15842b3849d0b52 0x1db44ae811512b6) (w 0x5c414c85ab13fa 0xd943808aa90dfe 0x207c054880f06ce 0x1ff43d087b714d6)) (q (w 0x2e0c433886110d6 0x233c018895b0af6 0x1ba41c68001120a 0x600182c900de) (w 0xbea018c0bb12bd 0x1ec43d08caf16d6 0x73433d86ed10ce 0xb2401889470a7a))) (q (q (w 0x1c5c4eb838d12be 0x1d72018c0030002 0x1a942c185850d06 0x21b437e8b830dda) (w 0xe343ce87a714d6 0x734686872480df 0x327442a40a98e96 0xc9c57f810f014a)) (q (w 0x31f429b8b730646 0x1bf434f89d101d6 0x251c0a5886114d6 0xb241af806f01be) (w 0x22b449088ab11d2 0x275c1c6895f1246 0xf0c4c483bd0e2e 0x1be00089b90006))))) (q (q (q (q (w 0x2ec4a385370ec5 0xd0c018806f0b56 0x275c4af83c31312 0xc600180010e2e) (w 0xcb44a38c811311 0x50c2d588e70666 0x8427780a880df 0x1edc1b3817113fa)) (q (w 0x52c43388610f42 0x1c0455486ff0d4e 0xc403789b900a2 0x248445588e90592) (w 0x1c5c4eb838d12be 0x140a000c0010006 0x1254364400389de 0x44f5402189c2))) (q (q (w 0xc600089ed0e2e 0x25a2028cb770bd9 0x2ddc2f4406f91ce 0x2ee29e851a8153) (w 0x37e4e1842f1369 0xbec20f80af0176 0x219c3d887a1195e 0x25440e6867b0dda)) (q (w 0xe344f5806f0666 0xb2400089690062 0xc6409851c8003 0x104c037c49b086d) (w 0x25ea070c5150177 0x2e6c37f41218002 0x25f438b81208287 0x2ddc37541458002)))) (q (q (q (w 0x834527414f8bc6 0x1d720b6cabb0cf6 0x2a1c56b857f0b02 0x234c48486a51126) (w 0x1a0c15b86d282ff 0x207c0a38c790eba 0x5fc434886b1732 0x138c48488d31126)) (q (w 0x25d40a2896f0d4a 0x51e000897f12a6 0x138c0a3874f0df9 0x25fc4ba814512de) (w 0x160413841478002 0x138c5b08c790bd6 0x107c109845e82ff 0x145416783150632))) (q (q (w 0x25c4111816b12d6 0x16042bd818f1722 0x234c2f185eb0ad2 0xd6c49d85371212) (w 0x1a9c352817f1276 0x138c48488d31126 0x1f7c5ad897512de 0x2a1c43c881f10ea)) (q (w 0x2efc3808873151a 0x51c38088771732 0x254c4b784e316e6 0x4090897f12ea) (w 0xb7c5f14147828a 0x16041c886ee82d7 0x15fc34086ea8347 0x6ae54381a30e82)))))) (q (q (q (q (q (w 0x1d340d5874310d1 0x234c44983c50df6 0x138c2d985b51212 0x1a9c15a81428387) (w 0x96c34786d28287 0xc64248880d0422 0x113c06c80e901ca 0x148c29282cf089a)) (q (w 0x242c303853712d6 0x25dc3048c5d1276 0x1a5434c869f12f2 0x1f7c5cc8a6b0dfe) (w 0x21a44308a8d16b6 0x1cb40d587d910ce 0x138c0e181430e9a 0x16ac2da85b312de))) (q (q (w 0x224c4ba8953028e 0x44bf890911a6 0x27a2090c121028a 0x2d420a1c1210e32) (w 0x5160cf83410a6a 0x51e218867d195d 0x1b220d5c6990dfd 0x5144c741c3908e)) (q (w 0x516199832d129a 0x2c520e4c1cd19bd 0x1a9c37f41ef885e 0x1b42106c3c503e3) (w 0x2d1a107c08d0116 0x84e58a8211959e 0x1bf45a3869f13b5 0x90653a85068447)))) (q (q (q (w 0x482138c1cd1725 0x50e0a182fd8e36 0x1b6a1b0c7b104e1 0xd04647436f8e6a) (w 0xe3e1af8aa08713 0x15321e2c75910d9 0x512205c8610ed6 0x4841c7892f006e)) (q (w 0x67c1c440378286 0x51633d86d28287 0xda1c4c08d0116 0x259201bc1210e36) (w 0x9b4125438f8e36 0xdc1c7426d834e 0x284068438f8242 0x118e277854e88b3))) (q (q (w 0x234043845f1229 0x125621789b0890f 0x135e29384cf09d5 0xe226ec19f0225) (w 0x30ba27cc0110026 0xb3417b45898dba 0xd1c11c45df8162 0x5dc4fe45e983f6)) (q (w 0x2082314c4bd0c0f 0x3ca327c60b0c1a 0x1aec38546738302 0xd343ab46798baa) (w 0x2aec41786ca8d1f 0x1a7c33d829b0526 0x53413a8a1e8537 0x1bac376829b0c52))))) (q (q (q (q (w 0x28bc53588690dfe 0x137c22986191046 0x17e433d86c90d96 0x1452229c0350d3e) (w 0x287c31446c78a5a 0x10b40a6829b0c53 0x1bac37686ff04f2 0x29ac527861914ca)) (q (w 0x211c42287b1151a 0x1a7c2fc867b1092 0x1c6c45b46db806a 0x1b2422984e31156) (w 0x114e34f867b0db6 0x24b436dc52f0a45 0x21243d889ff1232 0x1a7c2d58453041e))) (q (q (w 0x1f3c30c4453887e 0x21d443b87b11732 0x17e433d84530dfa 0x53450e44538d3e) (w 0x1b2c13c84930522 0x5b437586ed041e 0x293c30c8a651576 0x1ec45ab8a8d1732)) (q (w 0x19ec43a887310ee 0x11120b6c69f0bf2 0x1392222c4bd080e 0x21a4375848f0bba) (w 0x1f642228619145e 0x1b243a6872d0fe6 0x5dc2fc867b041e 0x114c01a86ff0536)))) (q (q (q (w 0x1a7c0b686fd097a 0x123e01a8628888b 0x2424314c33d0641 0xb1418882eb121a) (w 0x10cc279874b125a 0x6941de87cd0e46 0x123c1c5849303c2 0x101c249814d04f2)) (q (w 0x299455d86eb0dda 0x2d5c5468a4f0c32 0x111442488470f62 0x19ec01a8453097a) (w 0x1bfc14d86fd0bf2 0x23d20d2c69f02da 0x17743a688e90e36 0x53413c8741096e))) (q (q (w 0x293c376820f0d92 0x124c5568a8d1092 0x1ce44188b57004a 0xa6c0d286231476) (w 0x5b437f86fd02ee 0x5b633d85f90d3e 0x6962ff82cb0f71 0x2e7a14dc39314c5)) (q (w 0xc4655d86ff03c2 0x1d2a222c1c71421 0x2152229c5ff0596 0x123e4918011001e) (w 0xbd2219c4890865 0x1ec43d0861b0dae 0x1c8655688468bbb 0x2a9c1c182a71819))))))) (q (q (q (q (q (q (w 0xc4c0b983cc8e73 0x294c3d48625062e 0x17e45b481e91046 0x9fc1c243cd858e) (w 0x1ee43d5427f86fe 0x1d1e09585648e87 0x19a3a7c4ef18d9 0x11721dbc3b70772)) (q (w 0x33418243b995c2 0x1d6e0e78b3a8eb3 0x2f1a3afc52d0a31 0x39c08447638a5e) (w 0x1da601480270332 0x16223b7c4cb0ac9 0x214443047718d66 0x10c42148a128eeb))) (q (q (w 0x1dee1ac82388eef 0x201a2f2c18f0bc9 0x1e0e321878182da 0xbe23c3c53f09b9) (w 0x219c37647919a2e 0x1ece47182f68f5b 0x19ec3ff8b99164d 0x22b4159857b0a16)) (q (w 0x224438d8359047a 0x9c01582f9039a 0x1d8c452842f058a 0x14dc1ad86e68f77) (w 0x1f3605b888d0f93 0x1eee3b188a50f76 0x1f3e2fe85ff1425 0x1f363b187cd1149)))) (q (q (q (w 0x228421781cd14b9 0x14923eac763114a 0x16ec2b085330ce6 0x15cc2bd87f7115a) (w 0xd741a3850b0ad2 0x2294006800b0012 0x15ec45647d98ec6 0x1f6437385330a16)) (q (w 0x1cd43e687d51122 0x1eec3d187a5145e 0x1d8c45288a1085e 0x10bc05b8ad88f77) (w 0x14cc450880b115a 0x1eec19586e70a6e 0x2294006800b0012 0x27e437747bb8ec6))) (q (q (w 0x2274403838d13fe 0x216444882dd0c86 0x22b419783330af6 0x2429b85331016) (w 0x1d8c452800d0016 0x1e0446047cd8f76 0x1e0644887130c86 0x3400580090666)) (q (w 0xa40138d108fab 0x226419687808fb3 0x243ea888d0fb2 0xcac3dd800d0016) (w 0x1e043e688a08f03 0x190c4ff88068f03 0x1e9c17c81cd1122 0x142c3ff8803145e))))) (q (q (q (q (w 0x340058009085e 0x22b405b857b0f9b 0x14dc29988a11016 0xb14006800b0012) (w 0x1e043dd8763114a 0x138c02886ea8fab 0x2234089818f0cf6 0x22b42bd87cd016e)) (q (w 0xa401386e30e36 0x1eec3b188a5058a 0x2440a87d50f02 0x902028c00d0016) (w 0x10bc52882f90daa 0x178417c4241839a 0x1c5c42b45e1839a 0x2c00680510f03))) (q (q (w 0x17fc38f40518012 0x1f3c52847bb8bfa 0x221c43f801d028e 0x1f7c22f4147839a) (w 0x1441a788948f9b 0x32543bf81d08fab 0x4542b087f683a3 0x305c5ed85ab0b5e)) (q (w 0x1742d482d51132 0x21843db8a6b00be 0x1c6c456857b0dde 0x215c1c38763114a) (w 0x343ea88d10762 0xb5c44e80090016 0x2302028c051112a 0x146028805f8e26)))) (q (q (q (w 0x1dfe0c581850701 0x2c004805110a5 0x64c2f64051801a 0x1ee430a85028327) (w 0x140417c461594e6 0x15ec4fd801a8a03 0x3400580090ad2 0x1fa612e86648fab)) (q (w 0x1fce0fb83d7064d 0x7e4401c2bf0561 0x20be3528ac89023 0xdf242cc3c717d9) (w 0x1c4c45c485d8736 0x21b61a7830690c7 0x21b2437c3a106f9 0x222e02880290056))) (q (q (w 0xe5e39587c3072d 0x214a395c40908d5 0x3400580091116 0xc5409f809c8f87) (w 0x1e0c373409d85ee 0x274197888d0a6e 0x27f43b688b906b2 0x2aa41b383650532)) (q (w 0x2d6c53587b717ee 0x2c0443388610f42 0xe3400087d51706 0x22b43e1880d101e) (w 0x21fc006800b0012 0x22641e182cf110e 0x27643188c1113a 0xa6014802709b9)))))) (q (q (q (q (q (w 0x2c004871b10a5 0x160c375413f801a 0x27609f809c8533 0x1e02014c35b0051) (w 0x24005800d013a 0x4fe3b1801a813b 0x2c004809d10a5 0x4541bf409d801a)) (q (w 0x16bc380854f077a 0x37606e831489bb 0x26c08f47838796 0x32bc24986ea823f) (w 0x5d438047c38d0a 0x290218ac3cb062a 0x14cc55747d58d32 0x15ec2b988ad0fee))) (q (q (w 0x219c18b86eb01b2 0x243ce87a10f52 0x22b23cec00d0016 0x1412407c57b0e36) (w 0x1bac43387fd19ae 0x1e7417c81c7101e 0x19ec3d983950726 0xd64321823903c2)) (q (w 0x21fc013801d0056 0x2dc19782c7110e 0x201412088148f3b 0x2dc0b688b10f3a) (w 0xb1c43188c1065e 0x27445c8ae7101a 0x2c004800d0056 0x14fc014480f9132)))) (q (q (q (w 0x23242bd88ad0053 0x10bc33d86190daa 0x22e4407888d1142 0x22b4014888c901f) (w 0x1bac458857b0f3a 0x34823cec67b02da 0x2fdc375848d0792 0x223401488ad0af6)) (q (w 0xbd405c80b70726 0x201419681cd05f2 0x207c3d388690f3a 0x20b45178aad14d6) (w 0x7440788231056 0x2264163888710fe 0x2b9c40688631182 0x34015809d1172))) (q (q (w 0x22e409f800b0012 0x760058009001a 0x22e204ec0b70bc1 0x3400e88570e2e) (w 0x16e200ec0090016 0x1b9a246c7011552 0xf9c1c245e18c86 0x9741c2479d84ba)) (q (w 0x218e2bd8b82901f 0x141243fc4e30da1 0xc22443c4ef0ae6 0x13cc3dc488b874e) (w 0x66c2fa489385a2 0x22661558206912b 0x2a62451c3e50e15 0x1c2a1a0c34101d6))))) (q (q (q (q (w 0x198a452c6b70ba2 0x31da454c55f09a6 0x201a458c01d00a2 0xc9445a81fb0d52) (w 0x16bc3fb80eb1526 0x4d404287010dfe 0xf6c1e783d71182 0x340058009077a)) (q (w 0x743b4805100ba 0x17a632185e88ed3 0x9e00e80270056 0x2232015c0511825) (w 0x1e0245ac33301d6 0x245ee880702da 0xcac028800d0016 0x201245ec01d1172))) (q (q (w 0x14419188bd116a 0xcac015880d003a 0x22d60058009001a 0x20844568a9d0fed) (w 0x2c5c2b4857b0ae6 0x1c5c42b838d1706 0xf6444e8135010a 0x7402e83cf07ae)) (q (w 0xcac45c802b101a 0x22d40058009001a 0x22c202ec8b900be 0x1da4000405f8656) (w 0x2c004800d101a 0x741e7889d115a 0x7429b87d88003 0x230434f8310810b)))) (q (q (q (w 0x22440138713100e 0x2d5c028880b0666 0x203400e886114d6 0x17443388b90056) (w 0x2c004800d0656 0x741ed800080a3 0x17c014832b0056 0x218453588b900a2)) (q (w 0x5b4460400180ba 0x2438b871310ae 0x214a014c00d0016 0x24000801b0ec6) (w 0x8e2000c00d0016 0x17f430e405183c2 0xa4403405d8846 0x340058009004e))) (q (q (w 0x274042888c804f 0x34015880d0db2 0x2942014c00b0012 0x17e0e682410dae) (w 0x2e4059867f028d 0x216217805f195e 0x1cd4281857b0f01 0x201401480851056)) (q (w 0xac406842f004e 0x22b40058009001a 0x2c004871b027e 0x214c4508001001a) (w 0x6006800b0012 0x214a013c0f10651 0x3400580090686 0x2942000c001003a)))))))) (q (q (q (q (q (q (q (w 0x10e42954009955a 0x362e785248017 0x762178a7900bd 0xa630486b50fd1) (w 0xc9a015c0b70039 0xb2c17c4085867e 0xf3c419413f838e 0xa743124147867e)) (q (w 0x10a422241e783ce 0x1c5c42942418862 0xc241a981da853b 0x12d430342cb860a) (w 0x111613e82608623 0x4d2303c6950c81 0x14bc615473582aa 0x1da642987638002))) (q (q (w 0xf323c0c4a9086d 0x55c1c043cd865a 0x450747d982c6 0x19e00080668fd3) (w 0x29ea3fbc001144d 0x45e548058002 0x20360008bd09017 0xf2419c0011199)) (q (w 0x4615403d8002 0xee000803a911b 0xe203ec00100f9 0x403c40398002) (w 0x1ee000807a80f3 0x32fa448c0011445 0x4670489d8002 0x13e600084f89143)))) (q (q (q (w 0x1582000c001076d 0x1a5441443b78ede 0x1dbe1e18a070626 0x20a601280230c3d) (w 0xb5c2c4849f0d25 0x1a1459148ad85b2 0x22d60fc863a9163 0x19a45cc4f51919)) (q (w 0x145245ec4ab02c6 0x4bc2b048c18a5e 0x5b44c548c58b9e 0x1b0a466c6091197) (w 0x233e15783ef0102 0x29ba3a9c75310f1 0xa4c0f848d18c86 0x210e396884283e3))) (q (q (w 0x234e1d183a500cd 0x19a246bc2d70606 0x226419148d984be 0x27dc0374899864a) (w 0x237e337865080df 0x1fa2471c3a71755 0x89420143b5876a 0xdfc0db815103b6)) (q (w 0xcdc185832106fa 0x2822475c061079e 0x23ae1e788eb02a6 0x1b7a479c0cd0a31) (w 0x10543c0490b85ae 0x249620a84369227 0x10bc36487210c31 0x2a34585493989c6))))) (q (q (q (q (w 0x25665e6857b108e 0x188a4fdc1330ac9 0x15cc37549ff96ae 0x284633d8b06941f) (w 0xe0a509c6750c35 0x106421c4a198266 0x289e0c885e69447 0x1b22516c47d0abd)) (q (w 0x2f72260c4b50982 0x9d43654a55867e 0x1bfa52ec6830dda 0x1b9a52fc6a70792) (w 0x10ac2814a618692 0x16143774a638b06 0x190c104823494cb 0x16745c586e703be))) (q (q (w 0x10dc00c84110a4e 0x16c460852f177a 0x24c047807500b2 0x105c21c4059837a) (w 0x8ec0d781de8127 0xdec36f459d847a 0x29d633f874094df 0x186c1c381c10605)) (q (w 0x29de33a85fb162e 0x24ca314c2d50c51 0x140a53cc16d0e2e 0x245c2178a25944a) (w 0x1bac43387b10ffa 0x1c5c499867b0af6 0x34253dcba11246 0x5c4384a8f802e)))) (q (q (q (w 0x249e53c892690e3 0x3ea53cca7b1621 0x36430f8b27042a 0x149c55687551092) (w 0x11343ee87e50fbe 0x2bc20f8437196e 0x241c0208bbd1182 0x2e1437389030c86)) (q (w 0x29ec48d8a79069e 0x24cc33d805b037a 0x248c27189270e2e 0x327a481c9171742) (w 0x241c0e68caf065a 0x2d544428059058e 0x2bc068841f01ea 0x23c02b8bbd1182))) (q (q (w 0x16c0de88710122 0x1dc03a80730922 0x1c5c48189330cf6 0x24bc53d891b14f2) (w 0x1661d086f680af 0x284202dc8430d5d 0x2892039c42f0af6 0x202a03ac57b0cf6)) (q (w 0xf3203bc015035e 0x7cc190408f8cf6 0x6f612f86648123 0x76a0f9c0af0615) (w 0x2e1c49b43cd8362 0xd2c181405780ae 0x210e1c686ec8923 0xbda438c5b315a1)))))) (q (q (q (q (q (w 0x1eca442c0b7065e 0xcec1924903871a 0x178a483c2d501d6 0x227248bc5af0ade) (w 0x15c559489d8022 0x4c00888329237 0x201a419c057001e 0x15c008800f0026)) (q (w 0x193e304864e9247 0x1112339c0a70ce5 0x132404941b18362 0x11161528ce88127) (w 0x1fca204c4090865 0x184446c4433867e 0x23663068c348fe7 0x2cc2188c08d0621))) (q (q (w 0x134c61849278c02 0x237e2fd88de925f 0x23ba457c8af190d 0xba41c748ef882a) (w 0x9060118240871f 0x1b0201bc6f9006d 0x19a35fc6bf0106 0x23da360c05702a6)) (q (w 0x19dc3ad48f785c2 0x1d6e3258c1e8cef 0x2721c7c6f9071d 0x82c01b409d8666) (w 0x1dbe167876e806f 0x149244ec0571139 0xab444e493381e2 0x28960c38a3c926f)))) (q (q (q (w 0x44009800f10ad 0x129c2d44a7980ae 0x212c2b3855f02ae 0x130c24c84e894f7) (w 0x55c25185a88933 0x126624c85670abe 0x128e27881c71429 0x19344dc85731389)) (q (w 0x19362fc861889d3 0x285602b800f09f1 0x4d254ecbaf1359 0x1842d44aa1814e) (w 0x157c0ab8134954b 0x7344ab4ab38ace 0x1dd63ba86ea958b 0x25aa564c49d0901))) (q (q (w 0x3072568c96d059e 0x118451f4ad98bf6 0x1ee44398704947f 0x14cc29147058786) (w 0x3b409780ac95c3 0x2be611f865295eb 0x2322071c0e300f1 0x2c065088afb8daa)) (q (w 0x2c1e1e182cf0631 0x1e2584c1870159 0x5c408f40ed81da 0x25f208fc5530a9a) (w 0x4ac1c1455382da 0x2a860c08aa0961b 0xca2587c6bd0e15 0x190c31d4b1181de))))) (q (q (q (q (w 0x6423c8262962b 0x132420b847e963f 0x2cee0b083049663 0x18445a6c2a704c1) (w 0x9825a8c6630cce 0x2d5633486630552 0x2f9a5aec5910ac9 0x2202381c70316b2)) (q (w 0x5452b833d0142 0x167c0334a5785c2 0x8125b5c0570b36 0x1d343df4b85855a) (w 0x12fc0b982750292 0x79c10d82f505f2 0x2f9c3138313062e 0x294c3d487370f4e))) (q (q (w 0x73430e8823105a 0x52619681e90bf2 0x2a820b9c0a101e5 0x289431d41e782ae) (w 0x86e02b83250c7a 0xbd602b87e90cc9 0xc4e064834d1701 0xc5e14582890615)) (q (w 0x2ee2313c05711a5 0x1cde02b85d10ba6 0x115e02b801308ad 0x14623dfc5fb1425) (w 0x146a0aec0cd02ba 0x164403348d38a62 0x18fa509c0570b2a 0x3c0098011007a)))) (q (q (q (w 0x1fa231fc057113a 0x15c03347e980ae 0x289602b8a3c80cf 0x2912022c0570089) (w 0x15c3fb4a3d80ae 0x201602b88048fef 0x310a406c0571019 0x15c0094a4580ae)) (q (w 0x3e02b800e8027 0x2242008c0570021 0x15c450489180ae 0x13e602b84f89143) (w 0x235a000c0570001 0x15c45e48d780ae 0x15e02b83b4917b 0x2d321dac80913a9))) (q (q (w 0x94c1be480986f2 0x2e062328a20969b 0xe7e1cf839d00cd 0x2e1e1c18183026d) (w 0x194a12dc25b0021 0x21cc41d874b06c6 0x19b4594436390ea 0x2e360ea83029717)) (q (w 0x19a526c3a91499 0x15842af812b08ea 0x57c25480669723 0x19a5c9cbbd1182) (w 0xc925cdc3af075a 0x3241824b9f83f6 0x2ea6522852a9743 0x2eae35d86bd1429))))))) (q (q (q (q (q (q (w 0x2ee629d8b6b0a31 0x2fd2161c2830585 0x1840ed4bc7951a 0xe2405c80b01a6) (w 0x34a5e5c60d0c16 0x22842954bd182c2 0x18ac2954bdf8406 0x209a5f1c63f1066)) (q (w 0x80430680110d76 0x113c007803c97d7 0xce45ee4bed889a 0x2be41be4c0785aa) (w 0x304e23e8b54981b 0x307635a86b31429 0xc9260fc01117d9 0xb5419b83d7142a))) (q (q (w 0x14aa615c3d91236 0x4c4204c2f81de 0x86c52a4c31801e 0x30d60778bca9867) (w 0x307a61fc33f173d 0x307e22783d907ae 0xe2013c3ed004d 0x2c445d58bcb196a)) (q (w 0x2eaa013c0270652 0x113401e4bab81e2 0x4c2248ba89883 0x310e15f82349753) (w 0x17be2f885ef0a29 0xd1452281f7064d 0x3420fbc0eb1902 0x2c5a068c51b11f6)))) (q (q (q (w 0xf141b345f1871a 0x2f8a1b3c38d1086 0xc7c32044f989f2 0x13e403e860b1752) (w 0xfb43838beb17da 0x310429544f987d6 0x13e43858bab15fe 0x1c2c31b8b1089f3)) (q (w 0x2fb2383cc2f05c2 0x30bc38383eb07da 0x2c421f6c4f9002a 0x13e6170800f0406) (w 0xca4013852111b1 0x310432047078406 0x80c38386dd05be 0x13e62eb85d509f2))) (q (q (w 0x1c1e4a78c1513ad 0x2b244ec5d51139 0x175c44e4b1181ca 0x2ea608c8c64913b) (w 0x28525d5c0cd11a5 0x148c292844f01d2 0x30560ec830a97d7 0x1464253880d0002)) (q (w 0x31162988bab019a 0x3102626c53111e5 0x2e82627c2db05b2 0x15925d0c0671736) (w 0x222a628c3b7109a 0x128c281488b85ae 0x128e5288d010a16 0x3f2618c0111861))))) (q (q (q (q (w 0x5d60c885e702ea 0xefe1df83c113f9 0xeee03180650775 0x179e4ef8573138d) (w 0x31660c381810709 0x161a586c6271619 0x1bac26f814d04ea 0x9d636586c90dda)) (q (w 0xc0c184835101a5 0x31962e5855e98c7 0x1c04567cacf0c31 0x31d630686de98d7) (w 0x1c0443a87b10c3d 0x31ee160828c98f3 0x27844bf808f1325 0x31f649a88fd12d2))) (q (q (w 0x522640c1e90e05 0x259c4c8897d058e 0x52647c893113be 0x278461087211799) (w 0x321e4ec89b513ce 0x88a645c3530605 0xd4c5c64acf959e 0x323e1a68758991b)) (q (w 0x324e4f18ad913d1 0x6421b849b18c9 0x326619b8302992f 0x1b7a64dc8050ded) (w 0x268a0dcc6410372 0x54c09a4c9d8242 0x26940b6899c993f 0x158a64ecc9d0242)))) (q (q (q (w 0x27aa650c18b0306 0x32b64118a6b0e02 0x1992658c03712f5 0x4265cc2af054e) (w 0x19bc4f24cbb87a2 0xfa40084cbf8cf6 0x184465c4cc387ce 0x18c09a8c509997)) (q (w 0x1fc00c8015086e 0x60c2b04ccb9996 0x332c0084cd18316 0x32ea665cc9719a2) (w 0x325e6658c9719a2 0x11c21e801711a9 0x308661089ec9997 0x327a589cb1313c9))) (q (q (w 0x332c2b24c9f8146 0x334e4258ccb80fe 0x27b44ec85fb00e5 0x33564e189e7136a) (w 0x10ea66bc3371101 0x2356009800f11aa 0x2352670c84b0ac9 0x212c6508ce118ca)) (q (w 0x338616a8af291ab 0x324a46accd311a9 0xf4446a4c93995a 0x32b6009804691ab) (w 0x4a22bc00f08ad 0x212c650804718ca 0x21cc38048d591aa 0x1594099888c98cb)))))) (q (q (q (q (q (w 0x338e0ee828c99a7 0x157a673c5cb0025 0x18c21b4ce98176 0xf74009800f026a) (w 0x31440c18ce90ba2 0x279435489de99df 0x20c426855e8d53 0x2ef464f8c5099e3)) (q (w 0x3bc224803c99ef 0x33e62928523142a 0x172c009800f1119 0x172c297845699f7) (w 0x19d46354cfd87ae 0x31ae53c88210bf6 0x278c4f485f112f5 0x1bfc4398a8d1342))) (q (q (w 0x190461e869513d6 0x158c18e8aa11796 0x14ac617833f03f6 0x2fb429786490176) (w 0xf5c66883bd19f2 0x33e42978644863b 0xc761eb8cd1063a 0x158e1eb8cfd19f5)) (q (w 0xc1a2f8cac512d9 0x33442b14ac585aa 0x3104293431d863a 0x107c1de8c928ac7) (w 0x27b267dc5ab19f3 0x33dc67d4c87990e 0x16ac6494cf799a2 0x33dc6784cfb883e)))) (q (q (q (w 0x325c677831d07de 0x1bda18ec8d519a2 0x1f218ec31d07e2 0x31aa46ac84d0826) (w 0x16ac2e58c310026 0x23542af83d107aa 0x3144099836d0dee 0xef420f8cd1063a)) (q (w 0x19c44cf431d992e 0x27544ac89dc86db 0x2e6c1844c6b9362 0x259c01b897c99df) (w 0xb24338836699e3 0x33de4d089e312f6 0x268a67accf512fd 0x32c44b24cf199e2))) (q (q (w 0x20ca658c9a113d6 0x31ac4f44cfd8d86 0x19ca635c9bf13c6 0x33fe29585230a6e) (w 0x27621b3c2c906cd 0x270c4da89e112b2 0x27ea4acc9e713da 0x157a681c00f0996)) (q (w 0x2d42682ca3111aa 0x2d42623c2af188e 0x5b44ee4d0780ca 0x311a684c9eb13d2) (w 0x342e18e82af00de 0x1be0378d07086d 0x18c030892516a9 0x334405d8565026a))))) (q (q (q (q (w 0x1ba683cc97063a 0x341c00b800f09a6 0x342c18e8cd119d2 0x341e007885280df) (w 0x342e15789f700f5 0x343633383790ac9 0x342c68684d31959 0x212c65089fb0abe)) (q (w 0x3286037831d192e 0x341a656c3d100dd 0x343426980130ec6 0x325c6688d030176) (w 0x1bc6748cad063a 0x189c184406f9942 0x55c0c18134863b 0x2a343758b128c4f))) (q (q (w 0x189c2b34c97955a 0x3286253843c8c4f 0x21342b34cad80de 0x325a683c0810306) (w 0x129c21b4c97997e 0x189a686c06f1a17 0x1bc68680170826 0xfba687c5cd0c4f)) (q (w 0x14342914d118106 0x1bc65684a70432 0x32b42c98cf89a27 0x344c2d58d0f00de) (w 0x7645cd830a99f3 0x6432382e706b2 0x10dc32086df002e 0xabc1eb8219124a)))) (q (q (q (w 0x172c48d8527142a 0x143428984a70432 0x62c0378cad1426 0x10da67cccf91a26) (w 0x155c2e58c470026 0x1bc25386270316 0xb5466b462799f2 0x335e2698012988f)) (q (w 0x25e267cc0811a21 0x25c2687cb831616 0x34464cb89c3071e 0x344e16c82db1119) (w 0x1baa68ac5cb0021 0x19a1b6cd0f06da 0xb6c03c4d0f8b1e 0x34a68bc6df17f2))) (q (q (w 0x3466181830b05b6 0x1b1268dc50d0059 0x155c3318d1d89a6 0xc7616b831c9a43) (w 0x2232691c2e303b9 0x349636f82e505c6 0x2852683c18b1a0d 0x95c3344d278b96)) (q (w 0x159c1bb86de9a53 0x189c1de83d519f6 0x1bc2c984150826 0x284c6948d0d195a) (w 0x104c313806f195a 0x335a67dcd0d082a 0x27dc1bc85670316 0x105420986691972))))))))) (q (q (q (q (q (q (q (q (w 0x348e16b8d2299af 0x349e36d8d270a4d 0x349a695c34f0609 0x1bc656850d07a2) (w 0x335c683841119f6 0x276a037c6271a1a 0x4d2313c69f0d32 0x164c0164cad801e)) (q (w 0x33ee0e6897c99af 0x2ec21b84a70abd 0x34362968aae9a0f 0x30ee4c68c3b1831) (w 0x2c2a56ccad9133d 0x279c4f68c2113f2 0x30ec1e18ad89843 0x268c1e1899095b3))) (q (q (w 0x263c1e18c929877 0xca2649c9eb1342 0x327a696c6df0c5a 0xf0c4c24d2f830a) (w 0x2b465e18ad09a63 0x15925e1ccc500f1 0x19a662c55f1a5e 0x2f0e092812f1786)) (q (w 0x34ce29380a11119 0x314428c85d3193d 0x34b46494d3599d2 0x2132696caa1176e) (w 0x34bc28c4d37899a 0x31d269ccce918a2 0x9944014d3b85b2 0x1af40fc806511b2)))) (q (q (q (w 0x147c39b84370c8a 0x342c0238ce91a6a 0x34d62dd852284cb 0x34b269ec1d90605) (w 0x61421b864500c6 0x107c6748c510b56 0x1bc3248d0b04ca 0x1c2c69b855e84cb)) (q (w 0x1af40fc86409a5b 0x34b62e68d2c9a6f 0x19a406a825b16a9 0xb421d884b00ca) (w 0x32b2016c6090f8a 0x2d7403186b5030a 0x2ec21b8d070cc6 0xb63e28609005a))) (q (q (w 0x1e2132c2650c8a 0x1fc362484b825e 0x1fc3628bc2995b 0x199c04182609787) (w 0x248c0b68c3084c3 0x305c4c5492394f2 0x19a2618c69f133a 0xc1a69fc6630552)) (q (w 0x15ec4e84d418696 0x11431682349a87 0x540ef85310dbe 0xec41d983f907f6) (w 0x5545db81350c92 0x11c37b8d3918a2 0xb4322826519ae 0x4d60508038805b))))) (q (q (q (q (w 0x326a016c02d0c89 0x20406a884d08ea 0xb61328cd7005a 0x2482132c2cf131d) (w 0x8a42014c6198c2 0x1b4413b86c89937 0x2f0c2e7856084ef 0xce41814bc38102)) (q (w 0xec042433985aa 0xaf41464cd78072 0x22a26a3c2511a8b 0x32c28c48a988f6) (w 0x30c661886fc9a93 0x265a6a5c1810a55 0x35364d1899b0af6 0x25e26a7c0a70071))) (q (q (w 0x267a6a8c99f071e 0x1242613cc27168e 0x19c436544919736 0x355626784389aa7) (w 0x2eda073c0e71429 0x277a6abc56501aa 0x22026a1c9bb1a86 0xcf456286df036a)) (q (w 0x22a45bd41b585aa 0x2d7c5034b7b9a7e 0x7a434f83310786 0x25dc4a9893b12d6) (w 0x80c190493b871e 0x1f403c892292a7 0x331428c4b5f80f6 0x100a6adc52f1ab3)))) (q (q (q (w 0x129c6ad4d5d8202 0xb402380bb086e 0x198c69f86c4805b 0x1d6e595875a8d8b) (w 0x323a595c57b1379 0xe12647c2d70736 0x20ec3294d5b84be 0x358634c89ec9abf)) (q (w 0x1ec03e807919f9 0x33ee67d89669ac7 0x1fea6b2c2270561 0xb8c6b14d678c4e) (w 0x208410988409ad3 0x35ae20f8d050b56 0x35b626784d30c81 0x35be30682e30dbd))) (q (q (w 0x35c65a38699152d 0x4cc6968d6f1ad5 0x3146016806f18a2 0x34b603786b11485) (w 0x214c6b5c2e50dbd 0x214e628802d0c12 0xe126b9c3a90ded 0x97c0088d758262)) (q (w 0x1f14014885305c6 0x214e016806f18a2 0x158424d812b00cd 0x214c3224c518abe) (w 0xdf412c8d1490a7 0x279c3ad89ec9a2b 0x4cc3ce8d028eb7 0x356a681c5d305ca)))))) (q (q (q (q (q (w 0xdcc3344d5b85c6 0xb8c5f743738aca 0x1b742ae8bba97df 0x1fcc2ae8d5a9777) (w 0x182453786688fe7 0x2ec4fd856516be 0x29be037802d17de 0x29ba6bbc37b0cd1)) (q (w 0x29be37b8ce90b9a 0x27ec1b9860916bd 0x1bc01687f30176 0x19ec68f861886e7) (w 0x340c40388570bf2 0xe1c20f83731a5a 0x1bc01687f314de 0x1b8424d8cd286e7))) (q (q (w 0xdcc1d583a900ce 0x214c016806f0fe6 0x9d21b9cce914de 0x13ec43488471912) (w 0x11c5178aad102a 0x210434c86711836 0x20843e387ef10ae 0x32ac4fd841f0a86)) (q (w 0x9d41718d1484eb 0xea62e68cab01aa 0x341462882e31699 0xb403786f70752) (w 0x173413a43a986e6 0x2a345728b1284eb 0xeae43a88730f62 0x2cbc3ad86270dfa)))) (q (q (q (w 0x31d42d5841f0eb7 0x15941b8838704ea 0xb41d483731956 0x214c38b88530e26) (w 0x34fc00942759a0e 0x35b21b9c0d51152 0xa8432043a9840a 0x93c6b2828c8f8f)) (q (w 0xe741278d448fdf 0x278c1088c188fe7 0x17342dd871c900f 0x278c33788069043) (w 0xa941548640900f 0x24e242bc26310a7 0x19bc454c5fb0d32 0x208602c882093f7))) (q (q (w 0xafc201833f1925 0x1c742d585bd0026 0x54439a841f0c92 0x35403780171846) (w 0x1594410841506e6 0x29be2e682750826 0x159406a87350ded 0x104c00b882114de)) (q (w 0x17ec4f2482184ea 0x104c410855e94df 0x32bc4b1482184ea 0xa8c3e34b139832) (w 0x1b7c1b88d23051a 0x1d6a127c24f0c8e 0xaec35f87ef070e 0x10d4033824f0c86))))) (q (q (q (q (w 0x93e20a8411083e 0xaee5898c1912f1 0x2084037824f19cd 0x3542d5841506e6) (w 0x9d420985650256 0x1afe59589d2849f 0x29ac4348b470dd6 0xaee15d8823145e)) (q (w 0x26cc4e088a913ad 0x15ec4c2475b93ca 0xaec3ad47c79312 0x107c36f82d719aa) (w 0x2b3a15dccbf082a 0xaec3218959165e 0x208420f824f197e 0x104c2d5841506e6))) (q (q (w 0x93e2e685bb04ea 0x1b0a15dc6e11a71 0x14bc69347ef89a6 0x4a567c5cf1153) (w 0x1d6a589c5cb0b9e 0xaec665475b997e 0x10541b988211626 0x93e12782750826)) (q (w 0x35436f83710e69 0x157a15dc6f70aca 0x104c20a82bb049e 0x2232127c275002e) (w 0x94c1c2427585ca 0x9d413f425385c6 0x156468d8a1304a6 0x1bc01684a70876)))) (q (q (q (w 0x34fc589402d849e 0xb420a824f0aae 0x9d61cf838084a7 0x1cda15dc80713d5) (w 0x19242d582bb1a6e 0x1054208841f0c8a 0x21ca016c253005a 0x2cbc2d58223192e)) (q (w 0x27e456c4253990e 0x3ac63c8c3b0dd6 0x100c1468c370382 0xeaa15dccbf0b56) (w 0x1a546a886fd0bf6 0xe1c5cd82e7180a 0x214c2d58c210576 0x214c3718275057a))) (q (q (w 0x1b7c69f82530c86 0x2b3c29380170032 0x107c10c8437124a 0x155c253856900de) (w 0xb42e685bb0ab2 0x164c50985950a1a 0x3284127402d849e 0x864291402d805a)) (q (w 0x93c286802d094e 0x1be0ec8306805b 0x94e4dc84e3134d 0x93c253802d0879) (w 0x4c0988566805b 0xaee0328aa4849f 0x284a15ec4770025 0x2854005437184fe))))))) (q (q (q (q (q (q (w 0x1634687400b8026 0x10ee1a68ba08757 0x16a2286ca8d162d 0x284c1d58163093a) (w 0x28c413f837f0ace 0x284c28e43ab8266 0x1cde57586fe8e6b 0x107433184d10d89)) (q (w 0xb9450c480788fa 0xddc23b85669043 0x269c2bd89aa9433 0x2b3e5098560954b) (w 0xa061ce828106f9 0x2b661c682c906c9 0xc239ac0cf0e69 0x249a018cacf1426))) (q (q (w 0x130425e884916ae 0x249e41e8876897b 0x26d2575c0c70a39 0x30ac1914b2b89c6) (w 0x21cc1b1850c969b 0x15a451f855e86c7 0x143641d8a8d1616 0xc8251fc1cd0f7d)) (q (w 0x29da5d0c2d5066e 0x1caa53bcaad151a 0x1a1430c4c1b8972 0x9f41e64c238862) (w 0x107c5b3802c879b 0x29961ca8a6496cf 0x2012615c4750959 0x95c0334c5188ea)))) (q (q (q (w 0x125e24b861898f3 0x31e2432c60f10c9 0x31e61bf837d0256 0x188a000c0010ded) (w 0x284c5c844b38966 0x321e17283aa9723 0x224630882e31121 0xe142e7825d001d)) (q (w 0x4cc17283ab1526 0xb5c58680669927 0xeac584800e961b 0xe429543ab85ca) (w 0x183c23e885e9613 0x332e021845e992f 0x74e0e982550519 0x304e00c860f1825))) (q (q (w 0x1b1a0f9c1c103e5 0x2e458c46c78b16 0x128a669c50b0a06 0x128e2178aad14e6) (w 0xa6a588c0c11621 0x141a673c67713f2 0x1b5453142ed85da 0xe7c63c4a639162)) (q (w 0x1b1a63cc2dd079e 0xb7c04846c78176 0x23404485ec8123 0x266c16489749a07) (w 0x24447b8cd69a1f 0x2c6c3dc4cd7867e 0x2c6e16481c70946 0x8d268acaa10a55))))) (q (q (q (q (w 0x1ee211ac34b03b2 0x32965568ab1194a 0x208a247c013091d 0xb244284d1b9072) (w 0x349e153837e9a47 0x2702696cca51061 0x56c1824d3982da 0x2445af415b82b2)) (q (w 0xc5c509409191ee 0x4cc1728b109a8b 0x359642f8b909623 0x1fdc2cc81d91a31) (w 0x1fde1a583b10b26 0x2c360958c0f1619 0x30c662847d0539 0x1a243f4868b161a))) (q (q (w 0xc2c16c83b10dee 0x1f2586c3b10606 0x317c6344c0f8266 0x906059824098bf) (w 0x1a8c5f382910d95 0xe2634ca371732 0x18439a4d1981ca 0x183c23e83728e6b)) (q (w 0x35e635f89e486e7 0x35921b8c55906e1 0x27fc4334d6588f6 0x158464f851c93ff) (w 0x14740c18c9e9af7 0x12742b34d7d8ac2 0xfa464380789aff 0x360e255855e9b03)))) (q (q (q (w 0x100a674cce91af5 0x350c56b4d858582 0xd2c0ea830a9b0f 0x5f40c381109b13) (w 0x5f61ed870a8223 0x30926c5c47b10bd 0xaec2b04c258c02 0x133420e807c9b1b)) (q (w 0x76419c4d8f89a2 0x124e24984968673 0x120224bc5931af5 0xf7c22b4d91899a) (w 0x2e41204d9387ba 0x212e42585608483 0x79e2af81e70acd 0x79a6cac32d12f5))) (q (q (w 0x2abc6cbc5230126 0x34c44cb4aaf8a66 0x366600b80f29a63 0x1492004c0090fb9) (w 0x7045654d979b2e 0x10bc1828303015e 0x29440f985069597 0xb1442888230ff2)) (q (w 0x26920f9c42f1596 0x19ec3974d9b82da 0x367e0b689589b3b 0x365a6d0c1351101) (w 0x188a6d1c6450dc2 0x14e428a43b98772 0x1a5c4f34da58b16 0x1bc5094da78c4e)))))) (q (q (q (q (q (w 0x1be57582db018e 0x9826d4c4ab0d25 0x79c2958a2309a2 0x20465642618c22) (w 0x32b634f89ec9447 0x25664ac8d9f0eb5 0x18442958c2f0071 0x28b42af86df0126)) (q (w 0x157c0498cfe9b3f 0x1cc4ec4dab8ac2 0x17e40b689c3136a 0x36be01685149b5b) (w 0x1ff44d6842f00e9 0x26ec6c388670f62 0x2cc3e7407593be 0x270c49c89d88f9f))) (q (q (w 0xdbc2814db1936a 0x25a404e895086df 0x1b9a04ec97f136a 0x34a6d9c53706ba) (w 0x2cea6dac0a302a6 0x98424e85a91736 0x304c5af82db0dbe 0x9865fc82bb1b52)) (q (w 0x9846d582d51b3d 0x14dc6cb426192b2 0x21cc5d680909677 0x15a415d84a31826) (w 0x2f0c1eb8a788947 0x157c615809108f6 0x19fc33e84a3145a 0x24e453d84990cda)))) (q (q (q (w 0x23e445d875b1366 0x2464e089ed1262 0x1d840e78cb31631 0x1d2c6528b99027e) (w 0x21d443988770f42 0x2444c8832f140e 0xb2459d894f016e 0x27b4656897d0bf2)) (q (w 0x22ec47c89311382 0x98464e8dad1346 0x98657d80728123 0x327203ac09100e9) (w 0x2762048c34f06b2 0x12664eb89d102da 0x256a03ac09100ea 0x1d2251c97111ce))) (q (q (w 0x70402840758e26 0xae199802a80a3 0x270a03acaaf00e9 0x6c433447619a72) (w 0x14fc5304aaf9a7e 0x29861fd823c8a7f 0x1a4257dc66f1271 0x2bec4d64b19893e)) (q (w 0x1d24edc9d113b6 0xbc58d40758e2e 0x1ec43ef8a51090e 0x1bfc538887510e6) (w 0x24e433e867f085e 0x27f2243c69f0bf2 0xa2c45e4a718d42 0x1cae244872a917b))))) (q (q (q (q (w 0x338258dc083163d 0x122460d4b1f866e 0x228610188a09677 0x50a475c2d511d5) (w 0x18345a041438a6a 0x2e4e1458b929683 0x34d25d6c2d91919 0x18846d34bc38a5a)) (q (w 0x8d616082349837 0xda481c2c91205 0xb5c39c403785d2 0xc4e03083128e73) (w 0x6e25f1ca1517c5 0x1af427c41b98c1a 0x30ae36e8d6889f3 0xeaa0e8c02303a1))) (q (q (w 0x83c66443ab8266 0xe961d288ea841f 0x3112475c8bd1725 0xebc1894b9386a2) (w 0x13e61f584f88627 0xd8a615c2e51855 0x73c52743638ce2 0x15f42824c458cfe)) (q (w 0x64173457d8172 0x4400d4c8d802e 0x4c00888149993 0x4c6644ce1801e) (w 0x2ba460b4cc9801e 0x2dde5bb8b6095d3 0x17e462dc2cf18b5 0x34e60b689909a6b)))) (q (q (q (w 0x1bf41de86951121 0xaec6d44d698e02 0x36a41bc86669b3f 0x1adc50585670576) (w 0x282e2e888a508f6 0x93a6d3c47d0cd5 0x174c6c0824f88fa 0xfa40988d5b00fe)) (q (w 0x174e16e832087d3 0x29ea6c0c27f04c5 0x2dec4038d3f1a42 0x36a451c4b7b88fa) (w 0x1d844dd4a398d26 0x348623d85648ec3 0x1bba6d6c3bd0e05 0xec19240f981f2))) (q (q (w 0x246c19240398072 0x36e6254843c9b6f 0x159a51cc28b1471 0x189c4ed4dbb8ce6) (w 0x1d845978cd512b2 0x159c564856092b3 0x26ac0f789d293b7 0x361e6c389de9593)) (q (w 0x148c29280931b75 0x32f61718cbc8127 0x35e26ddccff0acd 0x36f637786ed0cea) (w 0x149a6dfc0f11429 0x370644680e581ca 0x106620d84191b75 0x277a20dcd270705)))))))) (q (q (q (q (q (q (q (w 0x36dc63b4cf399e6 0x2562693c0eb0692 0x21ec0dd803917b2 0xb741a185d311ee) (w 0x201a01cc3cf0e2e 0x2a4c00544198832 0x324c09983d307a2 0x36ac6cf841916be)) (q (w 0x24e201cca7b0072 0x36c220cc9b30bf2 0x10642bd8b3d0bf2 0x277c6a18b3c8833) (w 0x19b434a841913c2 0x183c23e8a1b0cd6 0xf4412e8c9316be 0x106665e84991246))) (q (q (w 0x26444a7832f16c9 0x25f44c882c712fa 0x1c5c65e80389a87 0x172c2e784188073) (w 0x1c5c3b080390b56 0x106601e8b088073 0xe638b803912b1 0x22cc47889291441)) (q (w 0x36ae29b85229613 0x19aa6b3cd670dd5 0x1843494db1855a 0x355c6e1c0631b6f) (w 0x2dee23e8b7b1b3e 0x5ac5af8bd90c1e 0xd0c49183d711ee 0xe403a85cf0b96)))) (q (q (q (w 0x18446e0416b8e2e 0x37065ec86df0872 0x268c4d98c3b090d 0x178a243c9df13da) (w 0x29ac40f8c311656 0x366a595c86110d6 0x15ec5958d871706 0x121e24c8761090e)) (q (w 0x154e4bb855312fd 0xe403a85ab090e 0x344a243c71702d6 0x14dc6e086dd16f6) (w 0x1c5c01c80750b96 0x7446794d13890e 0x21d433f81eb0f62 0x30c462d89390e06))) (q (q (w 0x26444d98cad1876 0x277c4f689a311f2 0x11d41578b5083a3 0x76461b80670806) (w 0x19b418283030186 0x2cac37786eb070e 0x2d7c2fb81d10af6 0x12642d58bd90dbe)) (q (w 0xafc1058bf905d2 0xb6c5bd8b5e83a3 0x30ec6404b5f8dba 0x27b44b38991195a) (w 0x2cac56b4b7b93be 0x2d7c0e88b7b0af6 0x2442438bf91a26 0x16ac3b089230932))))) (q (q (q (q (w 0xe403a85cf0b96 0x256201cc71702d6 0xe638980390e2e 0x1d603f8081049d) (w 0x4c46438d5b00f1 0x34e44c5407580ea 0x5b44a440919326 0x746163888482d7)) (q (w 0x1c02127c0450479 0xb943c5448797e6 0x2084171807a8f17 0x29dc42348858836) (w 0x256630086529247 0xe20b5c16b129d 0x134431e4b2b8e36 0x132431c44d18c76))) (q (q (w 0x24dc31c4b5f899a 0x2ebc4d74b7b8c7a 0x205434c8afa97e7 0x193c42088550036) (w 0x2056306860b0bee 0x7fc0db8d750c7d 0x33b44ec48418c76 0x316e34c89bc90ab)) (q (w 0x32065958a311029 0x33b632181f90c79 0x18f431c82ad0d85 0xb8c6208cfe855b) (w 0x1062679c6df10f6 0x1062689c60b0c1a 0xa469cc0130022 0x1f626bacc8700ea)))) (q (q (q (w 0x107424e85a910ae 0x215e15d8d631882 0x2caa6c3c3590475 0x112c5014dc1902a) (w 0x195c44884189407 0x35d46cf855f145a 0x15826bacc871656 0x35d453d885719e6)) (q (w 0x2cac38b8c871b82 0x2fce5f989d290af 0x215e5958d6f10ad 0x14ac29b887b01e5) (w 0x215c040844f0a46 0x2cac38b8c871b82 0x2dec20b803c90af 0x321e2af85610262))) (q (q (w 0x33ce01d803d0c79 0x1bfa6bac2ab0c81 0x19bc2fd8651124e 0xabc36149278d32) (w 0x246c512863a9b8b 0xeac20c4dc796f6 0x367c2d48cb902c2 0x159c2b0849d08fa)) (q (w 0x286a1d5c71710ae 0xde420c8a2d1b3e 0x1c5c42b83ab0266 0x2cac1e983d119fa) (w 0xf4c65d437990ae 0x2ce21bcc85706f2 0x320409983ab9afe 0x2cac1bc86091b82)))))) (q (q (q (q (q (w 0x1b7c50c807c86f3 0x215e42b83791ad6 0x286626684c91681 0x2caa59cc6b316dd) (w 0x215e42b82e318ea 0x208259cc47b1671 0xaec2d4826302c6 0x28c42b3849d0e2e)) (q (w 0x1834304807d0266 0xde404188570c16 0xeac51843799656 0x1a644d743ab8266) (w 0xde638d83789043 0x2b8242bc13113b5 0xcb44c64ae1889e 0xa94154863a96df))) (q (q (w 0x32ee6c083849903 0x35d26b5cc4116f5 0x28e44424d759b8a 0x974335855d08fa) (w 0x26f2442c0290d6a 0x134c31c4a3997e6 0x1e2c6b54d7f899e 0x35fc6e38cfd1902)) (q (w 0x12b26b5cb2b06f2 0x1a3402385bb012a 0xdf42ac855d073e 0x35ac00c82e3070a) (w 0x35fc6e38cfd1902 0x9d2640cb2b06f2 0x214c20e855d08e2 0x214c3c5455d87a2)))) (q (q (q (w 0x35ae2dd83788f17 0x280c0098c410ab9 0x35d43c5455d802e 0x29ac5a38a388f17) (w 0x36f443388610fbe 0x1e2c20d843f070e 0x358c09985cb19fa 0x33543ad855d1856)) (q (w 0xb41bc85ab1ad6 0x35bc5958c810d1a 0x422aec7171656 0x147c649888d110a) (w 0x35fc6e38b7b089a 0x35b443d82048f17 0x28e638b88850c86 0x19ec615c4e30e5d))) (q (q (w 0x29e467086950af6 0x28e424788331992 0x1c5c2dd878b110a 0x1e2e59583790aba) (w 0x22143c58b390021 0x157438b83791656 0x32ea2aec3790b9e 0x1e2e03f807905ca)) (q (w 0x215462d8073135d 0x218453586fd168e 0xe1c66a875b1b7a 0x4cc007841b0e2e) (w 0xde42d585cb102a 0x157430486dd0bee 0x1e2a40acd6b1656 0x182440a81310316))))) (q (q (q (q (w 0xde42ae860b0c1a 0x1c840f743799656 0x1aec22586388abb 0xf9e1f38b0e8897) (w 0x193a40ac5fb15f5 0x33cc34a85f715f6 0x123c664863f19c2 0x330c35e88408c9f)) (q (w 0x1af630682e30022 0x19aa420c71306f1 0x202c44048858d6a 0x11346d58b029017) (w 0x2bee6dc802c9473 0x2ce65af841716f5 0x30ce0fd83471865 0x1b2245ac6b51169))) (q (q (w 0x320627182710e42 0x70a649c68d0059 0xb20e1caad09c6 0x244c3354cc99226) (w 0x2ec3338cfd8176 0x27bc01686e69ad7 0xd546a2853d06aa 0x27be29e88f3019a)) (q (w 0x2f626a2c0bb1ab1 0xb9e00b801905ce 0x303a6bac6970e61 0x11ec6b285670c1e) (w 0x2a8a2e8c5d10d6e 0x211c5e64c0f8f62 0xb741b8450d8a1a 0x35963d88b66979b)))) (q (q (q (w 0x338a6c0cb6112dd 0xb7c63a4ce384ce 0x36ae20b8bc898eb 0x1c2c0c189db0ace) (w 0xe8c13e83829b7b 0x2a8218ec2d7063a 0x79c24089db00c6 0x278c33a89e883cf)) (q (w 0x275461589e88747 0x30ae65f8aa19362 0x112a5d8c1991761 0x280c009444b8c16) (w 0x10b45104a038c16 0x33de67b89e89443 0x1cc26e0c3dd161d 0x183403c4dc5871a))) (q (q (w 0x1bc67b4dc98c16 0x1be2b38ab3022a 0x70467bc83513d1 0x18341338dcb851a) (w 0x1a340378b5f0bee 0x544448ce280df 0x1f43068b5e9113 0x18fc03788891566)) (q (w 0xfc41f983f51406 0x1c4c3468dc107be 0x36f2037c70b077a 0x60c41948898102) (w 0x182450685611b82 0x20ca501caed0d62 0x284c6c58dc107be 0x280c3588aed0c12))))))) (q (q (q (q (q (q (w 0x4435d892a9067 0x28c409882bd0832 0x17342b0855f07ce 0x14c4339852a857b) (w 0x327c5f18517089e 0x1584521818307b6 0x352c67443e78b9a 0xaf46e083e70c5e)) (q (w 0x17342af85610176 0xf9e34a8aa0857b 0x173465f85691256 0x106638982bd0b26) (w 0x1b7c13385f71b95 0x148c29884510372 0xfd45f1844f0a56 0x290c0be83df07e2))) (q (q (w 0x37043468a130ad2 0xf9c2c987130b9a 0x15a42c98cbf0832 0x290a0dcc713057a) (w 0x28f401e81e71986 0x29c0c0844f089a 0x17346868a7d1786 0x79e2e6892a814f)) (q (w 0x158464381310d79 0x15a42c98c2a857b 0x1aec1d58d13057a 0x173438981e70d2a) (w 0x2f8a0f3c0a70372 0xaf62e688891b82 0x125c2b4806f1425 0xaf42258d071afa)))) (q (q (q (w 0x6e42e68a431112 0xc2037c1e7014e 0x364403286df05b2 0x1494226803d0a62) (w 0x23140c08d1314fe 0x157c2b080bb1af6 0xc603781e70b9a 0x32fc037856907cd)) (q (w 0xc42c98713014e 0xf609789da8063 0xc601885cd1065 0x1b22037c0cd0615) (w 0x1432053c4e30d2e 0x277438789e90d2e 0x1c4c4d889e313aa 0x157a097c5cd0062))) (q (q (w 0x1734097858b0d8e 0x1ae41ee870a825f 0x79e2e6812f0373 0xaf62c9868b1ae5) (w 0x1d45f785d10015 0x2e4415e83d5073a 0x79c2e6812f0062 0x10e40c08a6880eb)) (q (w 0xc120f3ca2d0ac2 0x143c5db83f107e6 0x283454988a50b2a 0x17340188d970016) (w 0xf7c521400b825e 0xeae1f48456857b 0x173409781b908ad 0x19ec1b341b98e26))))) (q (q (q (q (w 0x27a408a897b077a 0x164c2b3800b1486 0x20c50686b708f6 0x26842e6812f0372) (w 0x4ba005c71300ea 0x2c04085cd03ce 0x4f41b441b98062 0x17b4167826d0722)) (q (w 0x27f44c7878f143e 0x1a8c3db881f02fa 0x218443586950d42 0x33dc375872f085a) (w 0x9a44f4867b1422 0x6e42b48a130b26 0x1734097864b0bf2 0x268449688f5116e))) (q (q (w 0x138c01889dd00ea 0x59c38989b113aa 0x1ea005c7150016 0x1caa018c60b0c1a) (w 0x276a03ac409148e 0x8da097c4c9082e 0x30944ef413d8412 0xb6c182417d93ca)) (q (w 0x20423d8ab28373 0x8de3788abc83cf 0x19ec2fc89ff0dd5 0x724482426d93ba) (w 0xb7c19443699212 0x159a0fec3eb03fa 0x2b244dc412f825e 0x25d4138895e87cf)))) (q (q (q (w 0x190c45a43e993a6 0x17346e043eb8c12 0x112e0f789948833 0x31aa24bc43f175d) (w 0xf74587870b0d72 0x13262e6800b0e1e 0x2c26484191655 0x18340fa84d08833)) (q (w 0x1436225899e8993 0x22022e8c1ed17cd 0x6dc10246bb8c1a 0x174635185d0836f) (w 0x304a35ec00f1a71 0x26c2363c2bb1b52 0x27a44ea85fb00e6 0x278c00589bf0e1e))) (q (q (w 0x1cc50583aa80e7 0xeae38784190016 0x1734576844f1b25 0x1a5413646f180e6) (w 0x1c3c4f4857b057a 0x10fc4ea800b137e 0x9b620c84570de2 0xaec2d48d8316a1)) (q (w 0x2a4c50681e70252 0x2c45286b708f6 0x79e19780f88253 0x29a429180e90a81) (w 0xeac094845704da 0x2c38780730832 0x1cba005c7130b9a 0x1b8c190407384a6)))))) (q (q (q (q (w 0x265a094c201167e 0x1c54005426d8946 0xa6634082988017 0x84a15ec495137d) (w 0x1b2426d84e300ea 0x237c43b8b990cde 0x1a645a388731076 0x16ac2a184fb13aa)) (q (w 0xeae4f1800b13d6 0x10a439581a718a5 0x1b24109861b09b6 0x21d43d8866f0bf6) (w 0x290446f88771732 0x1a645a388731076 0x27541d589bf1126 0x263c47a88b70a86))) (q (q (w 0x16ac5a388730bf6 0x16ec4f1800b13d6 0x172c28f82ac8757 0x1a6446f44198016) (w 0x2684481897a8947 0x14bc6a288c08b53 0x33c14480668b9b 0x1bc616b830511ae)) (q (w 0x1cae1ac85e11655 0x1af629280e90d79 0x44a419c4ef139d 0x33c1aa853d02ba) (w 0x1d1445c85868227 0x124c17583950f72 0x2a342fd8b0b162e 0x2ab43df81c70cee)))) (q (q (q (w 0x2e6c60a806682bb 0x8ec48d840285d7 0x124e041807f057e 0x19de0fc82bf0475) (w 0x22265cd8d8500cd 0x75416c83b118c5 0x3240808888914b 0x2fc14e48c586ae)) (q (w 0x24ae36e841c91af 0x8ec11c82c103bd 0x27fe2228db093b7 0x30ca501cb5f0901) (w 0x2702505c6090c86 0x13a44e689d70ad6 0xed61da89be941b 0x110622084431401))) (q (q (w 0x1772221c4fb15ed 0x334a51ec1cd0cf6 0x19f44e781c70ad6 0x19346228b2b14a2) (w 0x23f445f86210bf2 0x270c3fe87b1126a 0xe1c0e880429487 0x15a465386f70e7a)) (q (w 0x19ec33e89ed19a6 0x24d447e88bf0cda 0x1f3a523c7a10ffa 0x1b542be850718ae) (w 0x17a44c98a470c32 0x7340e381cf12d2 0x24d447e88bf0382 0xfe01f87fd0f62)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139540462862434485),(1,1531274456948449348),(2,4685936919366223913033),(3,15089733908562725355524),(4,1481738159179505700),(5,2089179),(6,120411020058774),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,954869784503271508),(14,25692699261632521009700884),(15,136901412487222),(16,1657385142522060869),(19,77077544251979210161438882),(20,1062978720179380399),(21,3136315827835799674905),(22,129758010237125),(23,22012502023),(24,127008828154002),(27,69822948220969),(28,1121522766086627540),(29,106663836401810),(30,70730351788226114873450643),(31,573077713934618501243445685093604469809161),(33,145138219417609),(34,1245321),(35,14228693186),(40,8560118005450527793189),(42,15089778950057228369924),(43,139104127639741),(44,139104060407995),(45,2555858464789129534723152861593606),(46,195717969240100),(47,107597534220988089853354004),(51,13691617436),(55,7859159753297432445081),(56,14942214005766452543494),(57,67707667880916920442781780),(58,3320792278522405650501),(59,64079857656643871671869592),(60,106663500832914),(61,106664373272722),(62,113812473921682),(66,855784545857093782),(71,309516141801270185095652835334),(72,1144052859253735478),(73,8486502193434690240664),(74,15034097870),(78,628927947817646463147129348146),(79,128149162370373057381564435),(83,13577290085840771096649),(84,14056855885013754445856),(90,15168102547),(93,1663173),(94,10182981059645553156114),(104,7969952814327376576658),(105,954848893111279762),(106,120960977551519),(107,954862087519273109),(110,93694038668630720082337817),(111,139652204838981),(112,120960776315083),(113,873787398823288983),(114,118760544608403),(115,927842140230459543),(118,106663500832919),(121,819742003801809042),(124,37782326334113491792052244),(133,12101501001654058950681),(136,7969853728537095381128),(137,9187437914944326279304),(143,7018411948854286449054533474811925),(144,1144037462735388731),(148,75264155558589912044683427),(151,1053964373293850778),(154,106663500767381),(158,4706088536082561923127191480336546),(159,1387139475112747028),(161,123707340300436),(162,202318528774192),(163,127006143865001),(164,623991299749885082857206480954),(165,208915598368821),(167,4612172460519766851664),(173,828761849185181853),(174,8458074322074875739739718055673860),(181,1135033560136146968),(182,8523849831),(185,819742003801809045),(186,871594416043363449824990142472),(188,116560783286356),(190,109417084888105854889197642),(191,3925101312243646330677577041294255933232300036),(201,12986944727638283100185),(202,1297054836638056472),(208,1008894837821505688),(209,1711436584387567645),(210,229253677752355),(213,210015244607550),(214,130869835760325128897200163),(216,102266259726501),(218,1121496924677275796),(219,819750801170038951),(220,846777897163325587),(222,8781713157805590405283),(223,11946778787),(225,1607845547359346761),(228,1333096279584350225),(232,11363577188362450542617),(233,71335294173751263377039523),(237,94569275629730),(238,98967322140834),(239,98967590576290),(243,309512817329053221160864653332),(247,195720251088969),(248,210015244132399),(249,56826302738912110654931017),(251,77076880191714403380699289),(254,1148518522038804630),(258,819750800968704162),(259,1035923583082487970),(260,1035927981531652258),(262,210015244214319),(263,61146719138586898397587695671951015940),(264,196271349260382),(265,69826169782340),(268,13691838661),(269,574474002033287802400930152614),(273,1720503715952058462),(282,815246651652620424),(283,209463877877798),(288,25692219556204164505796614),(291,37726237701609613682603340368872850858710633857028),(295,8560118009301034107032),(297,123159530078289),(301,1058459173606678686),(304,563003285909971017),(306,136351656140851),(310,64079931439111066505347128),(312,195720250826793),(314,918838790138970266),(315,202317522141229),(319,855786745484386458),(320,1067457577842262189),(332,208915598581837),(333,208915598319661),(334,139101241360530),(342,76775423666717570975252678),(348,1369121227842879528),(349,1135030266232471725),(350,16644735045),(353,97318457376933),(357,75262569062031781549850772),(371,1058453127299514548),(373,7527100343922078220436),(374,102761830983068566870712357),(378,9335124487216131555484),(382,1144051206630735931),(392,14462675240287337824262),(393,99517077889177),(394,115463853326510728799469599),(395,1067454278904684692),(397,6752323574330410852500),(398,7527113854721228750996),(412,846777347407716521),(416,12550856857),(432,231454378729513),(433,115759259409573960326201403),(435,4612172441275964235802),(436,1333164457022914577),(438,14020579440598725927004),(439,3615976216347537866802),(440,67405768890801585246396594),(441,1062978719441445059),(444,1144051209248342203),(452,24697085969),(453,1765453939715137602),(455,92367500042293),(459,188185324230183448801647394820),(463,13691756731),(465,138555110015085),(466,102816619602077),(468,571996610686834115616328450210),(469,1117021365415403702),(474,1117015867521663069),(475,120960977592474),(476,33249260510078235318992904),(477,1135019818724311220),(479,118477608298068373619736582),(482,3121467),(486,11476992165),(499,1603410125238468704),(500,13135135745951388729440),(501,1121525515335098537),(502,140203236507831),(510,572025879334207580),(516,1459212463790161989),(517,14056842373115293614154),(519,37782510954696409239478325),(524,70730720777161781655855321),(525,846779546229661850),(530,1531274456545730627),(537,100617059377302),(539,13691822274),(540,126457663250626),(541,918833841732681881),(542,14228750533),(544,17115291237433247915540746219387142148),(545,1144051209114132606),(546,102266125508775),(547,1468229558850871362),(549,1603383729106624570),(552,819753549076562071),(553,231452701007907),(555,136353267695774),(556,810733705035440277),(561,12765570287955625025562),(578,104575662488404121520398365),(579,4686036004055584063548),(582,7748194934382456952470509958856710),(583,1008919577906888800),(584,918833841732657316),(585,70124634342178756970676360),(586,16643694661),(587,1477290085694742601),(588,1144052859254079584),(593,199020128329802),(601,13208364209366475874383),(603,210015244394575),(606,4685959442312767201359),(608,202317388046415),(612,1044962121035882659),(616,1044962122311262374),(619,1035950524338839702),(622,63477654977974575030106340879084773458),(626,12396644407632502292552),(627,14027440332),(628,1008926177526521949),(629,126457663250629),(630,15034097868),(636,1148544913539260591),(639,1603328202158407701),(640,762599174861357561160967536676),(646,1603410122687291450),(671,1121523865665069209),(681,1144052859253719092),(686,202867076669513),(689,1040450272051249298),(702,12544222866021097578525),(707,1947341606001797778061369811271684),(708,71939757146614470708412578),(718,70124486750212318741995656),(724,74960263815619088436625428),(732,237713202851774099552966148102),(742,1121517268192895162),(744,196819494035503),(745,855786745887121574),(750,15532644931812305838116),(751,11363464596172608577555),(752,1121523315305283753),(754,12987232960764153921616),(755,9298194960917522522197),(756,9187518980837935972488),(759,123710025146564),(760,837768498012176421),(770,117110270533727),(771,1040455772025438319),(777,1053968769662468258),(778,15385075500416389234738),(787,128658296529007),(788,1121500773102297254),(799,8781695141206715383966),(806,195720318345284),(807,38552297669042222119300627428673831058),(815,72241988714110318246510746),(825,100065961246871),(827,8560329682881969725576),(828,140203236384958),(838,16913375466),(839,102816485245081),(852,9298212981914779746415),(861,69823841733316148160954516),(862,999917878357901465),(863,8634085149369223168093),(864,112161730027669),(866,76775497467204114939756746),(867,623992812456870778963452518586),(877,136904097571014),(888,71636714043979869497786549),(897,4685968447312394436646),(898,314470019054511214022663528498),(899,812164836362671142311691862057),(911,14351864145614343290884),(912,3023205),(913,14499438098204019703812),(914,1769969080590188548),(915,14647012050793696116740),(916,10219793473103403728900),(917,1121516718235746473),(918,15089787958356128956422),(919,563010433809350736),(920,563010433809252412),(921,29622077164319030540410921),(922,986405429537317021),(923,4686036005156035461182),(924,71637488735172821102379162),(927,3318025),(928,14315015698961427202052),(929,170980635459634),(930,14610163604140780027908),(931,990912328102273181),(932,14942204997467551956996),(933,231453774987314),(934,14351918195407746891782),(935,12544222869319833788441),(936,14610172612439680614406),(937,3137883),(938,3547417),(939,102816686710948),(940,7859159753297432559769),(941,9298212978621949141116),(942,21103076649220553042591711637287256068),(943,123709823819924),(944,1144052859253981268),(945,1121513418224058514),(947,3449113),(948,117111008805010),(949,3383643),(950,3219739),(951,7748648061243099940566988172492855),(952,581901641568073349944506171554),(953,3416379),(954,4612172461069388365874),(955,1724175665335251888982071854546948),(957,9187523476740780621960),(958,3416411),(959,1004406083547381919),(960,15906414786),(961,93696436745360302324047897),(962,3449129),(963,9187491959788853690504),(964,1337613074693652488),(965,70729318639943150436868250),(966,3186987),(967,3219755),(968,138665304511909035328179175432),(974,9408897926320587399322),(975,14499523693536048365572),(976,3449141),(979,3547445),(980,3383607),(982,230905831325756),(984,3449189),(985,37782916629923850497703956),(987,3383611),(988,229254751731762),(989,1751954682080706564),(990,3219787),(991,195721459228708),(992,3219773),(993,14021128846211247677481),(994,1062978720179642575),(995,8265096208206829166646),(996,16712007833),(998,1896059428487593992),(999,16450920640837550181097934330513113092),(1001,3187015),(1002,199020128329770),(1003,446467414680003430744182654815005625679878),(1004,995399983804268701),(1007,3449161),(1008,3481929),(1009,3514697),(1011,3187019),(1012,139104127639708),(1014,3318091),(1015,1144045712696926382),(1017,1062952328142102692),(1019,9335047917223353327768),(1021,209465488818270),(1022,3449173),(1024,1040432131384615062),(1025,8781505959233624285350),(1026,16980213949),(1027,628944875251336109587359629507),(1028,860282098304696475),(1029,524942193923226597285644402834),(1030,139103053717676),(1031,8670825501388973662362),(1032,8781690615065019236521),(1033,98966449619093),(1034,495454789393096777),(1039,3514721),(1040,128651384184904),(1042,210015244574814),(1043,1071983720075485350),(1044,23891640325),(1047,1720444883154100286),(1049,1144034160575946835),(1050,68726054158372),(1052,3383659),(1053,3416427),(1054,3481963),(1055,3187055),(1056,136903896236219),(1057,1711436585125765173),(1061,8191345281054606114975),(1062,128656686538949),(1064,227055728476210),(1065,1040455772025512107),(1066,1144042963245850720),(1067,70730351788226114873680031),(1068,1720444883153936415),(1069,139100771770522),(1070,855786745685754026),(1071,1071985919098699949),(1073,14020088499304699224117),(1074,1058466322244468931),(1078,1121495824964288660),(1079,1139515171880190122),(1080,1720444883556900943),(1085,15168135351),(1086,8670974137771413381323),(1087,1657385142522028080),(1088,6789217068525479542932),(1090,8671010170415783207082),(1091,1531292598890307604),(1092,61662227391855946120822940),(1093,1139513522209980564),(1094,118760276246674),(1096,1071985916682657955),(1097,1878054926387961875),(1098,8302034753247350751391),(1100,69520023853916902279889046),(1102,140202699243687),(1104,1040440927611838622),(1105,1148548761762881719),(1106,76472380325357000376680594),(1108,9187464954137028182174),(1110,623993719630913865353629384876),(1111,569483248557709473859642834972),(1112,1603350193397932105),(1114,8671014676765800259753),(1116,14647124667723489001476),(1118,15906611389),(1120,136903963353284),(1122,61662227378338549095129237),(1123,9298230999068712730826),(1124,563000536661114953),(1125,1035927978377191478),(1126,8670992131822984339510),(1127,9372022478411073536182),(1128,1121523315305259177),(1129,117111142949012),(1130,1053953926456688786),(1131,9334926299141418197141),(1132,1071983718196175011),(1135,199018987479114),(1137,1139515171880214698),(1139,562982392772861993),(1141,136905104203965),(1143,9298230999067840258243),(1145,990910679572979865),(1147,104465954168979),(1149,118761551593629),(1151,76170591758970140204040388),(1153,4612172439626495467540),(1155,100617462005913),(1157,15168135349),(1159,1873550777609060425),(1161,15906660549),(1163,12987079853770187432016),(1165,113262516822174),(1167,981897980142665818),(1169,13614525888246833979499),(1170,15235383493),(1171,69826169618494),(1173,909835989534924979),(1175,8670987650768714547362),(1177,122060287697055),(1179,131405465313438),(1180,4058770138858437386313),(1181,569507430837651946925290119218),(1193,8523251547150365376687),(1196,13355938164705535516714),(1261,70124486750208470048587912),(1271,1121516718034165913),(1272,6789217068525546659988),(1273,8560329690579088072873),(1274,118760544854169),(1275,1071986469458452675),(1276,3121509),(1277,572015983058395209),(1278,14462598659850004201478),(1279,71032730740510171787002023),(1280,1582191371073917402547305542893572),(1281,70730720777161780380655810),(1282,123159530176581),(1283,1720444884026351671),(1284,104466155479194),(1285,9187537021625664159913),(1286,1135030266031145053),(1287,1711436585126027349),(1288,68726054158404),(1289,121510733455532),(1290,113261375897751),(1291,14124589081768713752801872549542674436),(1292,1040445327000658083),(1293,1062978719374139562),(1294,188181697009966716149051817988),(1295,14499483139698522718212),(1296,12961453745653626024509715028163739652),(1297,139654017630367),(1298,131404995747998),(1299,12986944728738600050713),(1300,187475256262750),(1301,15772475570),(1302,1058467972988494019),(1303,3481957),(1304,999920078253678739),(1305,66499000599488435621978266),(1306,1531305793096949842),(1307,3481959),(1308,9187519002280157692062),(1309,495455339551440964),(1310,15532721493005971136553),(1311,1603350194001715241),(1312,199018987479082),(1313,69955775626778742617452912062742691893),(1314,140202699415726),(1316,1342104578082299938),(1317,136904097570966),(1318,9335110951675620638893),(1319,195720318345252),(1320,1603335349118509092),(1321,3383655),(1322,1040435979809603753),(1323,9187302806956243468435),(1324,12064521930267762491398),(1325,572013783833788466),(1326,1711570176929808429),(1327,210015244181551),(1328,8560140531697217470600),(1329,13135613073079688339529),(1330,1711436583582212125),(1331,13208364209366475857993),(1333,3383679),(1334,2924853),(1335,138554169589859),(1336,118478825963314075041660934),(1337,3416405),(1338,14315164335341316472836),(1339,15385413319322950934635),(1340,1135020367473262716),(1341,9298167941526634266821),(1344,104465887043734),(1345,14496292887),(1346,4058747612061388652585),(1347,208915598368813),(1348,136904768659625),(1349,136904768659640),(1350,3416445),(1351,878300893853974677),(1352,990910679573176515),(1353,129207314800794),(1354,1121500773102297238),(1355,210563859578928),(1356,102816686727318),(1357,1139515171880214682),(1358,12102099996349364346950),(1359,227057674731582),(1361,195721459195940),(1362,1008922873152905288),(1363,855787295844245658),(1364,210015244378174),(1365,38387453335714659312222246),(1366,3416421),(1367,8707921672961711882405),(1368,3416373),(1370,11437553315291949621270),(1371,4685936918816468205641),(1372,2924841),(1373,196821105041446),(1375,196819964190790),(1376,196821105041478),(1377,3121493),(1378,828762948898160788),(1379,140200014946454),(1381,465521072037528305602411511881),(1382,37782326334113491792052260),(1383,999919528095088794),(1384,102266796671027),(1385,1121523865061089461),(1386,180326417113093),(1387,25502392412),(1388,11585118262331840045098),(1389,2892117),(1390,71939794188723605458084010),(1391,13288783967),(1392,1121523315909574863),(1393,7010609525906390458528),(1394,25502392380),(1395,136901748498596),(1396,1715941283325239351),(1397,990909029164687507),(1398,1148547113099706558),(1399,8560118007651766665352),(1400,117111277166742),(1401,1139511872942653588),(1402,986386185600532627),(1403,1144051209113419860),(1404,13356212885382383886434),(1405,128107803214021),(1406,70126220762173494508462216),(1407,1040435979809480854),(1408,563000536661041220),(1409,8523395668385687912600),(1410,196271215050844),(1411,11437553315291882373142),(1412,579387977797812130688010534940),(1413,208915598762076),(1414,76473229051252265683689636),(1416,986405428933107859),(1417,122610244935854),(1418,9187550532427431878822),(1419,208915598762044),(1420,130307833028780),(1421,932356736383549611),(1422,108208232837426736717086790),(1423,139100503318676),(1424,1711436585126076501),(1425,1603340847549096009),(1426,1612358492768493606),(1427,1657384043010400304),(1428,1657385143260422217),(1429,136904634491092),(1430,231454446207012),(1431,15705358435),(1432,119860459299015),(1433,486442641329111076),(1434,210563725279268),(1435,3984938119419493163028),(1436,8560329705973593170078),(1437,1486240109874995269),(1438,4686036005156035477596),(1439,1044962120432017571),(1440,1071983718196240547),(1441,210019539738718),(1442,1139532766214004938),(1443,210015244607582),(1444,1612420071593664610),(1445,1531274456545771593),(1446,7600887321317233541270),(1447,1612349146650828835),(1449,1071986469458731210),(1450,71335294344902343740719266),(1451,3449191),(1452,3137895),(1453,3449143),(1454,986405430141468826),(1455,1044962122311262411),(1456,1585320401457348681),(1457,13208364209366475661353),(1458,93090424309049696622772249),(1459,1603409575146987618),(1460,1603340847884443689),(1461,123709890928812),(1462,855787295844262058),(1463,8633895939906193498153),(1464,801725406000603159),(1465,1376393),(1466,136904768684215),(1467,1715924790651093065),(1468,65289853400927223680278664),(1469,8560329705973794521246),(1470,25703719004),(1471,3137905),(1472,145655974592827369775372087065332959723524),(1473,1711436584052023349),(1474,1076460377775333538),(1475,539799590273130441112164728978),(1476,15168004259),(1477,1657454962383003721),(1478,6936804533563976655011),(1479,4685896365526550503446),(1480,8670969634171584471212),(1481,1139527815861182617),(1482,15168086163),(1483,7859159753297432559763),(1484,3481969),(1485,13691756725),(1486,572015983058468937),(1487,8523224525002509721750),(1488,104465887043750),(1489,122059079803039),(1490,572017632728563782),(1491,136903492624407),(1492,15121510078609214046209153087049875460),(1493,117111143178393),(1494,1121499673456353443),(1495,1477234009796321350),(1496,7010609521507941212313),(1497,1531274456545697812),(1498,103366442524835),(1499,837767947586076827),(1500,1013427025690697876),(1501,71032767728592055201939643),(1502,136903963353236),(1503,202318529019984),(1504,1715915443392790536),(1506,1531274456948449353),(1507,1878069771338784859),(1508,1071984270166769859),(1509,127008827957394),(1510,67405768890801585246396599),(1511,103916131205286),(1512,995412076083191954),(1513,4685968450060233957431),(1514,136903493410975),(1515,15906717853),(1516,15772180658),(1517,11585127268431583174682),(1518,8523251547150365376681),(1519,8523395661787611512982),(1520,3121521),(1522,563010433809088560),(1524,8670987641972017627331),(1525,1040453574210207897),(1526,1040440927007817886),(1527,1058450378654703779),(1528,14093884488297558581339),(1529,12102118077818687103046),(1530,1711436585126076507),(1531,1720444883153903647),(1532,15772065955),(1533,128657088421972),(1534,855786745484361789),(1535,8670825501939333480623),(1536,11437233557518980358191),(1537,1711436585058967643),(1538,8781690634857772146863),(1539,1040435979809628329),(1540,1711436584387518493),(1541,871567218570143939224543133776),(1542,7342702750563246543845719276347490),(1543,231455587098660),(1544,8302025743848535490655),(1545,8707921669112951423148),(1546,6936804533563641110676),(1547,1720444882952609847),(1548,195720318378052),(1549,139653681111143),(1550,1076489519061254295),(1551,127006949236919),(1552,9372081025201866506308),(1553,1603350193397997645),(1554,1630362445917511754),(1555,14094366416893698367582),(1556,8634085152667758051421),(1558,1017936125225369795),(1559,122059079737491),(1560,14094348402495188885598),(1561,75264192600716638376313001),(1562,127008828219543),(1563,1008928922883293336),(1564,9371954915616207380573),(1565,9297996782744386895935),(1566,959367887847833757),(1567,1040432131183288470),(1568,127006948999314),(1569,6789190041979778793608),(1570,195719982391341),(1571,824258248886730900),(1572,11437260581316170539046),(1573,14499618266382263214146),(1574,120960574726297),(1575,127006949154995),(1576,1139539913039503549),(1578,1531274456545771597),(1579,1531277205324841037),(1580,842270998262964375),(1581,1053958869560975444),(1582,812187196989004174504354979865),(1583,38387453497865138430500917),(1584,193529079644177),(1586,228706942173246),(1587,1657394487229800489),(1588,233653469503535),(1590,102762273745468080341295129),(1591,128649974784081),(1592,136901613387830),(1593,15121652085187000624538223610226065412),(1594,15503646883),(1595,855785096552530073),(1596,1058466322647048375),(1597,8707709974640019710116),(1598,628943059907026603956937662522),(1599,122060287697049),(1600,33249445018060714909540393),(1601,1032507282617020698194937790500),(1602,1032507282617020698194937790505),(1604,13577375654783715385417),(1605,9187325324955051434148),(1606,878304194133917875),(1607,117110539198617),(1608,1531277205727518793),(1609,1135035764595974341),(1610,14351949740946371952644),(1611,1071985918628880557),(1612,846777347407757476),(1613,70426939602078055414423712),(1614,76776087740493174289105064),(1616,14832795845),(1617,1720444883556589623),(1618,126034132639500296744484900),(1620,1720444883825025079),(1621,128657827389637),(1622,1144052852139614311),(1623,1603340845535633449),(1624,1144050657277673640),(1625,202317522280525),(1626,1071983720075387046),(1627,12101424440460393652249),(1628,1062978719843868847),(1629,70729171052474814881349786),(1630,15772115107),(1631,16913350765),(1632,11363577187812761837597),(1634,990912328102264981),(1635,1896074272699867186),(1636,128108340142277),(1637,99141657449598617896943640),(1638,1603340846676647972),(1639,1071986469458731178),(1640,120960977461407),(1642,9372081025208444158078),(1643,106665380077737),(1644,12101392913613734617113),(1645,16644915299),(1646,15772082339),(1647,1333096278779002897),(1648,113261375897672),(1650,125736254805352517990801458),(1651,68726657818669),(1653,1657385143193149513),(1654,9187519004479382216873),(1655,918833841732616340),(1656,9297996781647626756220),(1657,8560329705972988919954),(1658,1144042960293060660),(1660,1144028117624897718),(1661,1135006073419169829),(1662,1071987019214266538),(1663,1121518366294982811),(1664,1531274456545533971),(1665,193520556802065),(1666,70730351792736861527957666),(1668,139654890193126),(1669,14832672962),(1671,1008908583192756275),(1672,9371900854832117121108),(1674,999907981410926747),(1675,1058470170266607775),(1676,106663500783767),(1677,2974053),(1678,1144045712428490926),(1679,196271215050812),(1680,1058466873409659034),(1681,1860040527677186101),(1682,124259311042747),(1683,9187406390847855640729),(1684,8707921672961711890605),(1685,1121499673456427156),(1686,108504708255088173711245348),(1687,122608030015637),(1688,7822257256847622438975),(1689,972886384183623829),(1690,4685936917166395187255),(1691,9408879933363896836265),(1693,15503630499),(1694,6936804533563976687785),(1695,1062978719843958959),(1696,815249400431673492),(1697,762647233241855545310276395044),(1699,8707921652069178908836),(1700,990910679572783257),(1702,9298167936026860560442),(1703,106663500800151),(1704,8633913994994082898026),(1705,1657393389731930160),(1706,126458804101314),(1707,8117553791813754970268),(1708,8117553799512148492474),(1709,1058450378587398298),(1710,57430913236225699318259861),(1711,15385080012813586153514),(1712,1144052852139614315),(1713,76775423662211220420968594),(1714,1896143550926069858),(1715,70730646521755592515371100),(1716,14094370921041806483550),(1717,130857655902378),(1718,1040455773703495846),(1719,15503679651),(1720,572016533485371440),(1722,4612172466017928871996),(1723,71335294344902343807885467),(1724,9298212978621948969053),(1727,1044962122311393487),(1728,12987318529157073961012),(1730,7010609525906256240800),(1731,9187523480589272662152),(1732,846776247090700436),(1733,8781708649257691111597),(1734,76170591776986187913601178),(1735,8818561594561559543954),(1736,1076488967493869762),(1738,1116991667460038697),(1740,878301993499820183),(1741,1144016568322940986),(1742,68726859464784),(1743,1135037413259452628),(1744,58639691468378040452792471),(1745,1049465171914481850),(1746,1121520016971964612),(1747,8781708649257691013290),(1748,138554371711148),(1749,1071984270166810819),(1750,7047228253789777281062),(1751,8707912662465063354581),(1753,136904768299161),(1754,116558635663509),(1755,138554371571869),(1756,15906537669),(1757,9187478468234713809078),(1759,113261980008599),(1761,16913375389),(1762,4612181473765395750965),(1763,8560329705973794463902),(1764,127008828022930)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475463 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b542be87cf0a0d 0x3334528867d0cfe 0x290c22f89e1007e 0x24d447e88bf09c6) (w 0x1ec44e187df0ffa 0x73c50b8506807f 0x187c36a85ff0bfa 0x27b4531867b0c32)) (q (w 0x22fc01f89d90e32 0x1ff43d8893511fa 0x29d201fc0df1386 0xfc4f545fd8cfa) (w 0x21945a48c96807f 0x292c6aa85268f9f 0x146c06880a1002e 0x5c2d08436942f))) (q (q (w 0x290e0b980f30a32 0x2040c484eb0db5 0x14bc26b8a4a948f 0x266c5b0899489af) (w 0x298e69e806694a3 0x5ca534c5691181 0x6245214a75948e 0x148a521c5270a46)) (q (w 0x32b437e4a7d8312 0x2040b94a7f93da 0x26ca275c4d709d6 0x28142814aa1885e) (w 0x1f7c65b4ab39372 0x2204050880a957b 0x2c3e61c89ec9593 0x3724018807d0c7d)))) (q (q (q (w 0x16bc4e6463f8c1a 0x9141b24b4993da 0x2f0e03085a696a3 0x17623d6c5dd0f59) (w 0x129c2d34be3985a 0x27bc5d588f317cf 0x24d2089c53d0226 0x1942615c91d0016)) (q (w 0x18f2355c4670d56 0x28345804b85970a 0x2c064db842f139a 0xb544008c351865) (w 0x1c5c5804c358c86 0x14cc2978b019352 0x314e1a986430dce 0x29f2089c7170225))) (q (q (w 0xb5416c84511882 0x2a041008ac894fb 0x18a616a834f0c52 0x318e290818916f5) (w 0xe55080031399 0x31ae4e1857b13d9 0x146c643c4a71779 0x2854228841a993f)) (q (w 0x149c2e785cb0ce6 0x30746d34a158a46 0x14542ab841c994f 0x18412b82f49987) (w 0x3c008888c99a7 0x1d8c327488d8026 0x14cc00780110026 0x232453c464f911a))))) (q (q (q (q (w 0x247c277856b0e2e 0x1d8c00d864f1656 0x33840088013001e 0x1b844468533091e) (w 0x1bda007c457111a 0x2a0409040118fd2 0x6e33d8bf48027 0x2d8422bcadb1789)) (q (w 0x1372327c56b091f 0x238a26eca6b0ed6 0x1d8e16b83a7170e 0x145428c84a90d81) (w 0x223606787e88d83 0x205a48fc33d0609 0x12a428a4a79953e 0x138c2b7872e953f))) (q (q (w 0x2e1e321838e95b7 0xa7e37e829f0e01 0x17562eb85d5001d 0x2ad22ebc76b10c1) (w 0x3744fe4a839506 0x1b2c26c8c01077e 0x31da06ec2cf0d92 0x12a45aa433b8676)) (q (w 0x105620a801900ca 0x1f1442f87e91b51 0x157c0ab86b30c12 0x1f16549847b0b96) (w 0x2a4e4df85731395 0xb1c5b28a6d00bd 0x17e05b81cd065a 0x1472092c1250ac9)))) (q (q (q (w 0xbac6d48a6d8952 0xd2c18b81970fd2 0x36a4536869296cb 0x30061a5831714db) (w 0xb6c3b484790b11 0x2bcc0a88d89154e 0x30043f4805707ee 0x2d941a5800f0d66)) (q (w 0x190410c851c82a3 0xc5c3048689101a 0xc5c35a81f914da 0x60c1f74a6d8696) (w 0x59437882310806 0x1a244068b1f0616 0x300438787e900ae 0xd2c18b8a6d02a2))) (q (q (w 0x5940c1840282a3 0x89449b819714db 0x104467e863d0d66 0xb6c3b481b10a3a) (w 0x2bcc1858d890de2 0x1fa402b8689101a 0x5441a583170c12 0xd2c18b869280af)) (q (w 0x22d402b8c008363 0x8e202bc60902a2 0x22b420e8637008a 0x182445a8065093e) (w 0x8e60228aee82a3 0x1bc6254863780ce 0x18da456c6570c71 0xd2c67986f102a2)))))) (q (q (q (q (q (w 0x1fa406680c70c12 0x15c17f82d9019e 0x100c0c5852282a3 0x66e28785a70336) (w 0x18de28a852d0e39 0x2bb438a8c370805 0x3c0cd863707be 0xec432892b08f2)) (q (w 0xb0411a81f90c66 0x3343f48067008a 0xb641a58057019e 0x66e5cd864305b6) (w 0x33e420187190341 0x34542b046378102 0x18dc24183ab0fee 0x8d4319892b0e1e))) (q (q (w 0xbac16080cd008a 0x1a345eb86910ed2 0xb641a58b9b0336 0x190c16d82d505ae) (w 0xeae620841c8337 0xb6c16c86dd0ed2 0x1f403d800e8c6f 0x1f624f863680f7)) (q (w 0x11411a419b8336 0x23bc02b8631019a 0x12a421b868d0d26 0x15e44680568c6f) (w 0xbac06685111485 0x86431b805717ae 0xb541a5819b0952 0xa2406686f080af)))) (q (q (q (w 0x12a45eb869105d6 0x8e4348419b8696 0x1a441758289019a 0xd2c0cd8bd700fa) (w 0x298a02bc05702a2 0x1f61a58c3d1736 0x298203cc07900f5 0x1a3203dc34b0c86)) (q (w 0xeaa0a8c0571456 0xc0c0ea80790c16 0x12ac57581510762 0x15c03e84a9093e) (w 0xb6c6b140578696 0x1dc20a8c6dd05b2 0x66e304800f1672 0x18f40cb822514d9))) (q (q (w 0xb6c14e8c410336 0xc2c1828d8905ae 0x22d43f483b10696 0x62c5d141978c12) (w 0xed428589be844b 0x212436542398ffa 0x89420182b30472 0x1a5432b841d083e)) (q (w 0x3104586819b0c72 0xb6416b82ff053a 0xec402b834b0cda 0x182445a87190e2e) (w 0x65c0ac80c3015e 0x182436f87e90de6 0x5662a085248187 0x16ac59a8c2713d5))))) (q (q (q (q (w 0x1ce409a8c3f02b2 0x36d40e085f70c16 0x19b457983030dbe 0x1c64387871700ae) (w 0x5661d8834b176a 0xab40408d7f1605 0xb5416d81511882 0x30c5da81590dba)) (q (w 0x30e38783b10696 0x20040778bcb0dbd 0x29f4181415985aa 0x61c0bd84030462) (w 0x61e1d8834b01e6 0x158a0cbc2d90ac5 0x61c0cb830303aa 0x34ca0c3c3b10696))) (q (q (w 0xb6c57986df0c56 0x5640c38015002e 0xd2c38c80c30a82 0x2bca061c71700ae) (w 0x1b74305860d11ae 0x61e075880082b3 0x246a0cbc2ff0dbd 0x8966208641044a)) (q (w 0x65c3ab88cf19f2 0x61e05f81870696 0x7e41148bb1001d 0x231408385268453) (w 0x310420e849f1112 0x1c3c1a58159030e 0x36e405f88a500f2 0x41e02b80c30192)))) (q (q (q (w 0x310431c8d8f0559 0x8e6620892a830f 0x2c646dc82db02a2 0x41c18b83051b12) (w 0xd2c1d880570e1e 0x66c0c08108820f 0x42615f8231045e 0xfbc09c847d1109)) (q (w 0x42420188090306 0x1e438786f302ca 0x362458f82d705b6 0x674064843b0616) (w 0x41c34487e90d16 0xd2c1d880c302b2 0x32611c80788187 0xc12083c3d3001d))) (q (q (w 0x3261a58d890192 0x42654988c91361 0x4e631c82270c81 0x36e41a581b90191) (w 0x370c175849f00ae 0xdf2064c34b0186 0x18240cb415987a6 0xc0c4958d16832f)) (q (w 0x3c304834b032e 0x15c6dc86570d6a 0x14d438e41978192 0x8a4007811107be) (w 0x190432181f9045a 0x18241a581970c72 0x24ac18141118186 0x19040fa803b08f2))))))) (q (q (q (q (q (q (w 0xd2c08886b30272 0x2fc02b8db90c12 0x4244f4403b8192 0xee226803a8213) (w 0xec03c82d91719 0xee1a580c9017e 0x272a064c109137d 0x32606489bf09de)) (q (w 0x26c466681c11a81 0x26fc37688670f62 0x355c4f48cc50cda 0x15c0618dc30192) (w 0x127c1cd88bd070e 0x36ca01dc03b1736 0xee01d80c98c86 0x2a3437680031381))) (q (q (w 0xe43a88730ffa 0x27344e0864f13ad 0x2d2c12941099366 0x2612088cab30bc6) (w 0x261c4c1811109de 0x1ff440f8a51182e 0x424376886710d6 0x2762001ca0d0006)) (q (w 0x273c4e189b50c9e 0x28bc66640038006 0x10bc27785030ffe 0x16bc4da410998a6) (w 0x16bc4dc41119356 0x4440848af70273 0x1ec0e0800318a6 0x1c6c3898a0d008a)))) (q (q (q (w 0xe6c1c3834b0dce 0xe32183f1180e 0x127c0018d570dbd 0xebc5cd88bd0736) (w 0x182406180570cda 0x2f440d840038076 0x66c23e80d50956 0xde45ca86df00f2)) (q (w 0xfac30480c300ae 0x34a084c6430e26 0x1a4a088c2db1b6e 0x6c408883030512) (w 0xc06180570696 0x16bc57441118076 0xb2c5ca80d2832f 0x1940318bad0c12))) (q (q (w 0x6c6226841c833b 0x12a40ce82db00f2 0x2eb430480570222 0x22b2088c03b0006) (w 0x444304849f1662 0x190c0018bad0212 0x35fc5bd40038076 0x42614481da8077)) (q (w 0x252a088c3a9001d 0x14620cec9510d32 0x148a0dcc0cf0b3e 0x148c2e0852718c6) (w 0x2252113c60b089a 0x1ad415842298b8a 0x7fe00781ff04b6 0x8b62b7840b17e9))))) (q (q (q (q (w 0x221a0adc15b0341 0x245a117ca0f1586 0x270c4dc89b704a6 0x8e653f89de8463) (w 0xa265168a3100f1 0x19a062c0c500f1 0x55e1bf828102ae 0x26b2140c5af1679)) (q (w 0x5b44d6429d891e 0x284c46042ad9366 0x1462158c8ef192e 0x203a18bc0cb02c6) (w 0xcfc54c43a987c2 0x19ac24f847e8757 0x1acc41343b58cca 0x1994266866887bf))) (q (q (w 0xb3c3a18c4887df 0x10ee16b8382885f 0x109e3918427143d 0x123e35084b30d91) (w 0x2f2205c40b0dd5 0x2f607e80ff0132 0x206a172c2e500f1 0x172400744b3957a)) (q (w 0x167e6da83048ac7 0x1e22b1c5c70ac5 0x153a2e3c2d905b6 0x2d645b145c98ea6) (w 0x18e65c286388c6f 0x141a327c69917a5 0x5b44b042f385e6 0x12ac45e81568d23)))) (q (q (q (w 0x1bc6596884882af 0x1fb403885b71675 0x12e625c82490f26 0xe0c05181530ec5) (w 0xe9e16b83a71116 0x270a39cc64313e5 0x2744e147439066 0x2b403c409d93b2)) (q (w 0x1d4e69889c2815b 0x26da3b4c1730a35 0xf0c21741398272 0x119e2338b80885f) (w 0x1f74271882f0fad 0x310431c477190e6 0x1fba3ebc2d505b6 0x20458147ed913a))) (q (q (w 0x25da3f6c7ed0d86 0x25244e389d118da 0x1adc35c800e8fef 0x20263388ada8d6f) (w 0x257a0b5c16b12a1 0x23244da402b8056 0x209e4e1880f93da 0x364403f80311671)) (q (w 0x2f22018c4cd0d86 0x18fc501482f889a 0x27c2018c0311b56 0x183403c463f86a6) (w 0x316c5e948338c16 0x21964e18253130a 0x22263ef81ab17e5 0x26144c489fb1305)))))) (q (q (q (q (q (w 0x22565fd8864911b 0x1f5a446c88d1319 0x227636e87d785b2 0x202c36f862d14ad) (w 0x18b619e82d518ea 0x18403280d305d5 0xb6c5cd8c8a9017 0xd4c03281d91016)) (q (w 0x322c022807a9017 0x4545b8407b9656 0x265a452cbdb160e 0x2234452899f0896) (w 0x21843d88b5b0f6e 0x8ec37681e110ce 0x301c66a80450eb6 0xe1c18083fb07e2))) (q (q (w 0x1ec65f835306f2 0x2c595864305b6 0x10fc44443018e2e 0x281c2d58c5b0a56) (w 0x2252225c3c3184e 0x112c4398a8d1642 0x2c1bc87b107ce 0x112e38b875b197e)) (q (w 0x1bac50386990d7d 0x1d6c225886710ea 0x2844008717197e 0x5416d83010596) (w 0x20d2225cb2b1016 0x267c4d18d4d0bf6 0xde438b888d0896 0x200403d81c10016)))) (q (q (q (w 0xb6c18082cb0142 0x3354595880b002a 0x1ee38d87170016 0x28600584710061) (w 0xb2e595853311a1 0x5460a8863f00f1 0x190c38b8a7b030d 0x54400c82cb1066)) (q (w 0x2c595807b1b6a 0x18c0698150830f 0x190c00580310142 0x61c2b340319656) (w 0x20cc20c807b0062 0x2cac32188d100f6 0xa8c0228d868063 0x13240fa863b0d86))) (q (q (w 0x1e40058b2b0c86 0x1fb203dcb2b1066 0x20bc676863d03f6 0x6441986431882) (w 0x1ee595807b0016 0xf600b80810079 0x30ca050cb5f1b75 0xf2069c64305c2)) (q (w 0x35fc05041518b9e 0x540a8800f17da 0x1ec595864301a6 0x2c1c28687528143) (w 0x219c3d88b5b0632 0x3642b0856906da 0x172c2958cff03c2 0x22340078bed13b6))))) (q (q (q (q (w 0x54466a80450eb6 0x28436e8bdd15a2 0x1c5c15f871b07ea 0x2cac321800b06f2) (w 0xd6403d80150062 0x8f46c681de8143 0x2b846178cff008a 0x190c38b85cb089e)) (q (w 0x1ec00a80311656 0x3a069c0a106b2 0x355c022867715ea 0x18415d848101ae) (w 0xde438b81df00ca 0xc459586430016 0x93c1ac8017002a 0xd64050871b01a6))) (q (q (w 0xc603d8b2b0c86 0x17a457e828303bd 0xd1c63a804500f7 0x32459540a18c86) (w 0x3206bc03101a7 0x1782006c53701d2 0x61e29e815186ba 0xf42b388d501a1)) (q (w 0x3461ac85e0807b 0x1ee321834700f5 0x35c0efc52f01a1 0x1b745cb8832849f) (w 0xa8e68f861e8507 0x5f436484e300e9 0x2d5c41d884900eb 0x10fc5608a3b1062)))) (q (q (q (w 0x150c2d584bd0db6 0x27b435489e509f6 0x5f638b89df0016 0x20ec5cc848f00e9) (w 0x21d4439887716ae 0x1aa44f282230426 0x13ec2a1817d13be 0x2cbc38b800b13da)) (q (w 0x2c38b8499197e 0x5f654480d680eb 0x32fc3138b290559 0x278405389b48447) (w 0x21a45cc822313ce 0x1d446085690dd6 0x1c5c6d28499197e 0x1a340be802d0016))) (q (q (w 0x1d612780d70e2e 0xb5c2b484611aad 0x19d453b8b0b0ca2 0x191a053c83b151a) (w 0x13dc242417d80ea 0x1c7c02a8a490b62 0x1f2c3e8878d0e9a 0xb2e0c58dc68447)) (q (w 0xb6e620852115fd 0x18f401d831f17bd 0x89201dcc1f07b2 0x349c51282df05c2) (w 0x27d42278c7f0316 0x23dc16d42258a6e 0x89436e8d2685b7 0x27d422782db0316)))))))) (q (q (q (q (q (q (q (w 0x8961a4853718fe 0x396419862b01c9 0x214c0168ca70d19 0x28e429388a91986) (w 0x2c446b78d251882 0x39438b8225001a 0xb6e29b835b0dce 0x23cc08985f316f1)) (q (w 0x2cca180c3550a6e 0x7218cc2c7039a 0x321200ec787015e 0xdb616385f9065a) (w 0xde647787810cc5 0x1e02140c56f0501 0xde21fac02d11de 0x14f437343798176))) (q (q (w 0xc02225c35b0833 0x165428c447196e6 0x13f430c44818196 0x1d8a25ec6d50dd6) (w 0x20342c980c704fa 0xb8c172416182c2 0x83415a8a9684fb 0x2d466e8078856b)) (q (w 0xb8e63589d8816b 0xb964a385af1289 0x13265ca8bd900f1 0x148a27ecbe1164d) (w 0xb945b0450d948a 0x8e2172c941128e 0xb944a842399692 0x17a65bf8b2885cb)))) (q (q (q (w 0x894050cc350141 0x3ce00a80f28be7 0x4da00ac015026d 0x25c03c4017802e) (w 0x4de1708078812f 0x1e2051c0a300f1 0x2ac03c40a5814a 0x4ce09980788157)) (q (w 0x1e205fc0bf00f1 0x3bc03c40c18182 0x4b6096807881df 0x1e2093c12700f1) (w 0xb7c09b4079818e 0x4de3588b52818f 0xea2170c2d50675 0x4b43c5433b85ba))) (q (q (w 0x18ee30086aa8753 0x36820bec17d0c89 0xb7c094463d8b8e 0x18fe00588068253) (w 0x123a0cdc0190335 0x138c4eb448f8bf2 0x13142e085228ceb 0x1a6456d44c589ce)) (q (w 0x62460e46a98ce2 0x1d441df8b508d57 0xefe16787270e46 0xf1642183c515b1) (w 0x186c30c81c7084d 0x1b6465244278e4a 0x16d451346c38daa 0x148430386fc8ea3))))) (q (q (q (q (w 0x1c6c4cd45218b56 0x71c36181a48c0f 0x1c5c6cd89a2834b 0x268a3a9c713133a) (w 0x3bc26b47638e2e 0x1e2e2d78ab68f0f 0x35323c6c5c70dbd 0x13ec30385db0e2e)) (q (w 0x26642b485cc8c0f 0x181c4cb899b0ade 0x2fe403c45cd8ec6 0x173638d85cc8c0f) (w 0x31d436f860b00f1 0x1d4c28d876385aa 0x321c21b47cb8a5e 0xa1c46881db0032))) (q (q (w 0xcf456282d5060a 0x1d8c3a987cb0a5e 0x1bec3b842878ea6 0x207c0ba8a510f97) (w 0x21ac54686a70ece 0x19ec56b872f10ce 0x188448888db1346 0x266c27185cd0ea6)) (q (w 0x1f464d289950082 0xa1c4c083310e2e 0xa1e38d893f0e26 0xa1c4ab852f11a1) (w 0x61c23842878ea6 0xa1e3a982870fdb 0x29ac65783151441 0xe4c1ca87b116b6)))) (q (q (q (w 0x1a94353886710c2 0x138c3978ad7159a 0x266c4d185f10cf6 0x1c4c38d89a50e2e) (w 0x173444d891111b6 0x25b44c0832d15a2 0x1d4c0c38957050e 0x2ddc56b45f1932a)) (q (w 0x1c5c4cd89a30c0a 0x17342f889950e36 0x1c6c38987d08be3 0xa1c4b689570666) (w 0x1d4c0ef85f1127e 0x182405a42878e2e 0x266c13089a2816b 0x265c2e6871b0e2e))) (q (q (w 0x1ce2143c995050e 0x173661980c7089a 0xb7c16a804500f5 0xb7e3218c330a7e) (w 0x299a280c6170a01 0xa1c4d0453f8d5a 0x18162d58a2c8be3 0x187a10dc21b0641)) (q (w 0x185e3a085fd039e 0x14b4356c44f0a45 0x353c0c080168e73 0x1d4c0c080148ea7) (w 0xf3c54c8a090303 0x2d321d2c3a5066e 0xf64007475385aa 0x48414347d187ae)))))) (q (q (q (q (q (w 0x173c2e5800e9003 0x17042e2800e900f 0xc7c30586409017 0x282218fcb4101de) (w 0xb46d248338262 0x2b4c1a48a169113 0x2492446c52f0dce 0x17144994895894e)) (q (w 0x226e20f8a688b8b 0x2ab454686190dd6 0x22b62d586da914b 0x3ba3cbc78f0f2d) (w 0xd0c54c887b0c16 0x233e304887a918b 0xe0246ac6a314e1 0x182469248d782be))) (q (q (w 0x23de2b98a1091b7 0x5cc6cc84370a35 0x24ce226878c9237 0x15cc46449378c56) (w 0x25264208286927f 0xb5448f494b8242 0x9cc14a8a1c923f 0x28ca4abc6c90da6)) (q (w 0x132c00749618262 0x258420d85610aca 0x258605185608837 0x1ba4506884104d9) (w 0x256c4a189710666 0xe1c48f426d8af6 0x1aec2e58960923f 0xec3e88b3f0c16)))) (q (q (q (w 0xb540508629183e 0x9b4316833d0072 0xe42b485370142 0xee299852f09d2) (w 0x11f42268afb1255 0x182436f85c70fae 0x1afc338886484db 0xa1c01c812104da)) (q (w 0x1e3219ec4e91082 0xc4516862d8c12 0x1141a98677100e 0x1dea018c0390c86) (w 0x323405581b303ea 0xfac36f88070ac2 0xe432185690c12 0xe20d9c4e91082))) (q (q (w 0x1140d984e9049e 0x13a401880390142 0x9b409040318ad2 0x210414380390367) (w 0x14bc29b803109d2 0x2a1c50f43538a66 0x2a345cc833101ba 0x22ac474895f16b6)) (q (w 0x21cc43b89471242 0x15ec2c2858310ea 0x2a943e3833d140e 0x210414386e905c6) (w 0xf9a06ec03109d2 0x14bc29988750f62 0x3c25785b8867b 0xf1c54a895301e2))))) (q (q (q (q (w 0xcf40d58b47077a 0x150c09082b505aa 0xd0c47489210072 0x2104143803112be) (w 0x1a6406e803b09d2 0xd4c35f867105c6 0x14bc29b85330dd2 0xee2d78b608073)) (q (w 0xb9401d810b12d1 0x1ffc53987e11032 0x206a01dc4ef0a06 0x12cc11840dd8f9a) (w 0xec4a1825312b6 0x42e546801a8077 0x138c48b82319032 0xd4e3388c88867b))) (q (q (w 0x26244ec8855140d 0x7461c681d0878f 0xedc0078cd11775 0xa24099833b0aca) (w 0x277a144c87b19ba 0x2f64144433b995a 0x164463c428985ba 0x1d8c0da42898512)) (q (w 0x1c5c38d8cd4836b 0xa9c60544b38016 0xc0c14682d904ce 0xeb4159834f0eae) (w 0x2e6440f8cf5164e 0x21a443581c1039a 0x215458584e3106a 0x15a425988891426)))) (q (q (q (w 0x1c5c4f68cbf0d1a 0x279c2fd807512d2 0x1452133c00b136a 0x1a3401684b30886) (w 0x99e133800b0e2e 0x306a146c71313c1 0xa36313828d0e26 0x2c2a153c5b114b1)) (q (w 0x5d452c42d989fa 0x85c10a895118ba 0x207c67a8b271756 0x7343b387df1732) (w 0x219c434886b083e 0x2c2c610883509c6 0x1c6c61c8cd510aa 0x25a44da869b0d3a))) (q (q (w 0x190c31088fd126a 0x1a6414685fb197e 0x101c153844682eb 0x32dc0178b611a06) (w 0x21ac3ef881f08ba 0x138c2b78b0b10ce 0x1c4c0ba42158082 0x5d43898d6082eb)) (q (w 0x85e38d89d282eb 0x1bac435881f122d 0x1c6c42a8c2918de 0x279438989c913ce) (w 0xbe20baccbf02ea 0x17dc36b887b16de 0x73405788351aa2 0x27bc29e89790a36))))))) (q (q (q (q (q (q (w 0x1e8400589e712c6 0x9844de86eb10ce 0x2d843a887ca854f 0x2a3440f82a7033a) (w 0x24a447886eb10d6 0x2c4f386a712c6 0x15a446086be854f 0x32fc31085db054e)) (q (w 0x190c4d7868d005a 0x85c0ba828d13ca 0x1c5c0ba82670d32 0x99e6bc826082eb) (w 0x1a6438b89e518b6 0x2c9a153c8210bb6 0xa9a203c2b70d06 0xa9e0ba834f1516))) (q (q (w 0x1f0a259c1751511 0x1dc45848aad151a 0x1a9c0bf85b50df6 0x24a445988f10d4a) (w 0xe541c989af0d32 0xccc65f81cd0f5a 0x189c31084b312c6 0x67434c871713ca)) (q (w 0x12ce37c82a719ea 0x8bc48189491391 0x258c199867b045f 0x316c1538cf5016e) (w 0x279437c819d0966 0x2c2227ec6990e2e 0x8bc1ca83930d02 0x2634163832f01f2)))) (q (q (q (w 0x2dc3a884fd0be6 0x189c2598c5b1af2 0x6742ed86a50d4e 0x279437c82a719ea) (w 0x27920cec6990e2e 0x8be34c87170cf6 0x35bc5fb88c51319 0x210c2bf82871612)) (q (w 0x302414d822f0dd6 0x206440b8a8d14d6 0x189c1538cf5033a 0x1c5c4f286a50d4e) (w 0x1e20cec6f90d32 0x85a117c60b0c1a 0x21520cec699033a 0x1be4410871b04ce))) (q (q (w 0x1a6427d871713ca 0x85c2258c5a842f 0x146a0cec175033a 0x225428d42179a16) (w 0x3352133c52f177a 0xa9e38b819d0e26 0x5d638d81751516 0x2852153c71b054d)) (q (w 0xa1c4e7845d087e 0x138c02082150fba 0x1a6c2fd88a511ce 0x25fc4b48cbf0d3a) (w 0x26d442a89ed12a2 0x1c4c38b83f913ce 0xd6438d82a70a5e 0xcac1a1835b069e))))) (q (q (q (q (w 0xa34310819d02ea 0x182c03c86ba82eb 0x10620cec6dd0c1a 0x19c416c428d8692) (w 0xb6638b89ec854f 0x1c6c27d871719a9 0xd3c39a80a68833 0x9c460c897f083e)) (q (w 0x2ca442488470f62 0x25a44da85fb0ce2 0x5d400d89cf00ea 0x1c5c4f689d91386) (w 0x29e38d89e70832 0x1c6c4da8b2913b1 0x2e644f381750cde 0x3a053c0a710d2))) (q (q (w 0xf8e1be83e307c2 0x199433484cd08fd 0x60e0c180148833 0x1bba259c0c10a31) (w 0x16ac5b044cd923e 0x13f607d80d90a4a 0x113421b851b015e 0x294c3aa881d163a)) (q (w 0x11743ed87e50fc2 0x1c6c4ec843f09c6 0xcc429789b50082 0x16e64b489511326) (w 0x1b6c29381891235 0x86446046278a5e 0x16e631385b90ad2 0x34946628717161d)))) (q (q (q (w 0x13ac20880a70c12 0x15a44608bbd0176 0x207427e44eb8a5e 0x1f943f080af0eaa) (w 0x107c253845b177a 0x14bc4ec89b512a2 0x2f0400d445b887e 0x16444f689cf09c6)) (q (w 0x13ac22d88c10b42 0x10438d89d9087e 0x25444c98331136a 0x327a22dc5b912d2) (w 0x1b6c293818902e6 0x116e29785b908b6 0x13ae22d86471119 0x13f60638a2b014d))) (q (q (w 0x13ae22d84eb089a 0x116c275841109f9 0x13f65c1897e89d7 0x13ac1a186471515) (w 0x2c3c0a744eb88b6 0x30140778b130cf6 0x191c60e86091682 0x2a2c05389ed09c6)) (q (w 0x27644da83430e2e 0x14bc29380f10e36 0x116c27586db0b56 0x2dc266897e829f) (w 0x29cc546850b015e 0x2cac13680a688b7 0x133401d89ce899b 0xb8c4f689d9136a)))))) (q (q (q (q (q (w 0xa1a01dc14f0e36 0x1ff454c88671706 0x2dc07d850b01b2 0x25fa07dc3430666) (w 0x116c3b280fb0076 0x25a44da89510082 0x1c6c17189ed1386 0xe3407c403b829e)) (q (w 0x53c06f803a81f7 0x1c6c17188268077 0x53c4bf84cd0e86 0x3ee07d828688b7) (w 0x116c17482c70139 0x53c38d803b1326 0xfc433403b8e2e 0x9b4143897f1706))) (q (q (w 0x1d0c407403f9082 0x30844f689b5007e 0x1c6c38b82e301be 0xe1c0f9403f89f6) (w 0x1ff41aa88670dde 0x1d0c3998bc512fe 0x278459585f9139e 0x27b44da803b007e)) (q (w 0x13ec38d871705c6 0x48463e403f92d2 0xfc4e183010e36 0x2f8a04ecb730076) (w 0x2bc434a818911de 0x273c2268adb0db6 0x239c14382db1a4a 0x112c07280a70cf6)))) (q (q (q (w 0x1c6c4ec86e9013a 0x264c1968537136a 0x270c180897f12d2 0xb645b9803b007e) (w 0x894323828c813b 0xec01f89c3013a 0xfe3238b748077 0x1d1417c80b10e4d)) (q (w 0x302436b85ff085a 0x17430d8caf080e 0x20ac435884f0f4a 0x27633d81cd0666) (w 0x16443978695118d 0x303c43340df8ad2 0x7ce13e86de829f 0x18a20a7c14f0035))) (q (q (w 0x5b44e342d9877a 0x116e24c85af1692 0x2844284809b0e49 0x1224214846c8137) (w 0x5bc4fe87bd0136 0x1bf4380829f0d4a 0x218453588670ffa 0x26e2a7867b0dd6)) (q (w 0x5b433d85e70dd5 0x1a145828c2282df 0x13362c986f6853f 0x13ae00c86110831) (w 0x146a27ec4fd1349 0xdc4cc45098182 0x158201bc95d12e6 0x16e62c581310b7e))))) (q (q (q (q (w 0x39e4a980e70645 0x57c092847d0159 0xb5464c40ad82c6 0x136c2d685e2824b) (w 0x3414655856482bf 0x17e40e088348bcf 0x1ec16089e1047a 0xa3466e89ed008a)) (q (w 0xd1c2b485931426 0x1ee005803b00ea 0xec59586090b99 0xb54248428d8016) (w 0x284c2c8807b03b2 0x2c01d8075051a 0xc1c5ec807880f7 0x103a146c1d905aa))) (q (q (w 0x31e44d28da30b56 0x164c4f685910ad2 0x26d42c589d909c6 0x284c66e828d12fe) (w 0x1d403d86431656 0x1ee005803b068e 0xdc413f86731495 0x9844da428d9426)) (q (w 0x27b4299830793b2 0x15a44e1872b0e2e 0x77c1a3c00b0076 0x1f3a207c00b0076) (w 0x10e440d849196ae 0x16ac2e582190bc6 0x26d4049862709c6 0x17e44ec80750a5e)))) (q (q (q (w 0x16442c5840f13c2 0x15a403d83471426 0x142203dc00b0076 0x2ca434a8c971ad6) (w 0x13f412b8cbd136a 0x1d42b4884910ce 0x19ec2c589d91426 0x27bc29e859313da)) (q (w 0x2c01d834700f6 0x138c2ab80de881f 0x2a2465e89b51b46 0x1424308858b13b2) (w 0x2d5c2fc8a130f9e 0x103c3d8864d083e 0x61c4f089ed0cf6 0xd1c03d853d0b26))) (q (q (w 0x1ee005803b00ea 0x24b206fc60905bd 0x5b449a42df8e36 0x103e546814a868f) (w 0xb2a21cc32f171d 0x22dc50042cb9afe 0x11f413e44fd91ea 0xb8c18389ec8b9b)) (q (w 0x110c171c7171386 0x146c18b8be6860f 0x3343ac88f313de 0x16c42a8431786ba) (w 0x1f9c3a6846d022e 0x9cc4ab82b90f2a 0x211c3b58b27022f 0x1a8c350842d0846))))))))) (q (q (q (q (q (q (q (q (w 0x2b6c50888a510c2 0x273c587801b029e 0x82c45f88fd126a 0x27b433d80a70c96) (w 0x26d427185f90e2e 0xd764ec803b05c6 0xfd45b386950385 0x17e41ae807b0a2a)) (q (w 0x1c5c4f689b50cf6 0xc1c4ec803b1512 0x3444f082e3014e 0xee38d803b060e) (w 0x1f203dc34b0ead 0x351c09e40a78b8e 0x7c415c413d83a6 0x148c35585268387))) (q (q (w 0xb8e304844d0c82 0x24b451585c70dc2 0x1c5c0a28930860f 0x78411087851092) (w 0x22c043808d060e 0x1c5c4984221925a 0x1e144248389060f 0x24b4105822106d2)) (q (w 0x171c3028c608443 0x243416e891086bb 0xd74484832d081e 0x247437585690dbe) (w 0x213c546881f0036 0x245433d8b27108e 0x22c49882df1242 0x2402110c2210c12)))) (q (q (q (w 0xcb4199890d044a 0x24b438b822085bf 0xd7638b892c8443 0x243426887d10ba5) (w 0x2444195832d03c2 0x1e1420781c9043a 0x22c0438849108e 0x24240e682210c12)) (q (w 0x19ec369835d1262 0xd74498808b011a 0x248401c8d02843b 0x20745cc814486d3) (w 0x1c4c38d86e706d2 0x24b4045808d069e 0x8741ae89310442 0x5d42ae86d0828b))) (q (q (w 0x23406689151232 0x1240348b090116 0x12c036804d00d6 0x1b3a10ec145125a) (w 0x22c04682218cde 0xec458b893086d3 0x3fc1958303070e 0x21244238767151a)) (q (w 0x51458480870112 0x134035804900d2 0x2404057804b00da 0x5d41b4421d843a) (w 0x1ac02480691612 0xda6025806d009a 0x21b44968145043a 0xd84424421d925a))))) (q (q (q (q (w 0x1240348b0906d2 0x12c036804d00d6 0x8760a2821d1212 0x7260e48ab904e1) (w 0x1b3210ec21d1259 0x2340ba866f0de2 0x17ec10e81c10116 0x12403481451612)) (q (w 0x12c036804d00d6 0x21240ba8220843b 0x22c0468cdf0f0a 0x1ac02480691612) (w 0x886025806d009a 0x24b210ec21d1259 0x15ec15342df85be 0x248404587171262))) (q (q (w 0x245423889190e36 0x1a4584820b054f 0x1b4026806b0092 0x242449681450096) (w 0xcc4480436185be 0x242416a890d06c2 0x1ca216fc21d05be 0x3fc07e80bd0132)) (q (w 0x21243d8876703de 0x19bc11086cd038a 0x224441808d122a 0x2c24461808b010e) (w 0x134035804900d2 0xba416f804b00da 0x5d410e85c7080a 0x21e4968901028a)))) (q (q (q (w 0x82c04382a71259 0x12403481451612 0x12c036804d00d6 0x5140e48b08810f) (w 0x134035804900d2 0x242416f804b00da 0x42c4234087810e 0x22c046867b0da6)) (q (w 0xd1c49086f91856 0x1240268087115e 0x1a4035804b00da 0x22438883468113) (w 0x1240268087115e 0x1a4035804b00da 0x1c6c4904087860e 0xb541d88c988113))) (q (q (w 0x21e043892c8117 0x19a046c6711ae9 0x98448a4099824e 0xd6454589190af6) (w 0x21c482892d0c86 0x24b4044835d1262 0x21c0b688ae810f 0x12c0368049009a)) (q (w 0xd74498806900d6 0x12438989348093 0x160c62a4049925a 0x1362ea8bea8097) (w 0x19a034c2611305 0x95c096812308e6 0x8dc00d406b84be 0x1c4447288f911d2)))))) (q (q (q (q (q (w 0xcc01a800b0e1a 0x5b438b88f88067 0xce47a803311fa 0x5d4460860906f1) (w 0x2ca42b488e10d2a 0x2a3442486eb1642 0x23b401787dd0fbe 0x19ec38d88e90066)) (q (w 0xbe38b88dd11f2 0xce47183cd1115 0x26a017c02f11e9 0x2184535876b168e) (w 0x13bc33d840b0dd6 0xd6024802f0ae6 0x1b61d883130021 0x432043c1810a4d))) (q (q (w 0x812044c19901d2 0x17641da807f0032 0x6da04dc66b0996 0x1c0a04dc09b10a6) (w 0x263c34f81e90786 0x26844ee896513d6 0x3f613289a0817b 0x43a07fc39b02b1)) (q (w 0x1243a0410d86b6 0x48e0248a1e821f 0x152096c0490e89 0x1243a440558092) (w 0xbc0248070828b 0xbc024872c80e3 0x124017874c82b3 0xbc02489fc8333)))) (q (q (q (w 0x726017871e836f 0x31ca10ec02f0e4d 0x1c8a110c02f0092 0xbc0034237805e) (w 0x9960248586800f 0xa9e024802f0eb9 0x1c92107c02f041d 0xbc64a42df805e)) (q (w 0xc4e017879e860f 0x5fe017804902fd 0x23e0178049011d 0x22e2188c02f0621) (w 0x1241234347805e 0xbc3dd4247805e 0xbc0248ba886bb 0xda6024839686c3))) (q (q (w 0x906024802f0481 0x5721c4c0491439 0x1dda0aec049005e 0x16a1cbc02f0092) (w 0x110202dc049005e 0x17f21dac02f0092 0x12425c43f58092 0xbc2134405805e)) (q (w 0xbc233440b8092 0x1241df44278092 0x12411143bf805e 0x12404e4223805e) (w 0x12446a409d805e 0x1242464441805e 0x12430b4443805e 0x123602484fc88cf))))) (q (q (q (q (w 0xbe0178049022d 0x24ea024c199021d 0x263a08bc28715a2 0x4b225cc9651b2a) (w 0x15542a883470ae2 0x13f66af884689a3 0x15922aac0fd10a1 0x7846d6455d8266)) (q (w 0x19a2c3c3250646 0x9fc23a8d5b015a 0x278a056c13106fe 0x173c42b45d38d32) (w 0x2b406a45fd8102 0x9f40c5818906e2 0xf4c13f40ad8bfa 0x4c413e80ad159e))) (q (q (w 0x284c12b8274815b 0x4c423e80d516ba 0x146a06ac3d3015a 0x1c72082c1050206) (w 0x100c082803d0dca 0x2b400c85b9031a 0x2042b3884d073a 0x9ec06a800b0b26)) (q (w 0x15842c88275159e 0xf4c41981310b9e 0xf40bd852a807b 0x4c406a85cf025e) (w 0x201c09786da807b 0x2b60a682648103 0x2b8a03dc1d500f5 0x356041833f0fa2)))) (q (q (q (w 0x333c097c1750ba5 0x4cc2f3414d8d2a 0x1b2c1488b24831b 0x99634f8b99146e) (w 0x7c414b84fd1aa5 0x1a7c13288770356 0x62422842658c02 0x9fe21f8cd884f7)) (q (w 0x16ac2d78b451395 0x35243f4437193aa 0x1acc33543d38de6 0x14622dcc60909fb) (w 0xd4460a45d380f2 0x24942d0851886a3 0x17f60328bc28bcf 0x33440686f506a1))) (q (q (w 0x17a62f48bf08c03 0x1762302c2910711 0x86431346178efe 0x135a341c4a70d03) (w 0x3bc44c4685948e 0x181443f46a1818e 0x2d5c5cc8abb04ee 0x207448b82388c0b)) (q (w 0x32dc3ed87e114d6 0x305c5d38ab48d47 0x135e53a84d68d57 0x217235dc80518f5) (w 0x24ac13e46bf85ae 0x1b3e3378c808d9b 0x2ca2362c4490d89 0x27244e281750ce2))))))) (q (q (q (q (q (q (w 0x319c5bf820c8dc3 0x1b1620b86c48dcb 0x26a2381c7171399 0x273438d89c504c2) (w 0x1c4c01d470d8e2e 0x169a38fc16d0e23 0x1c8e29788c111f6 0x26dc38f81df138d)) (q (w 0x271a381c7030e1a 0x14bc4e680d10e3e 0x135c5de40d18e2e 0x1c6c50644d79182) (w 0x34638b80d10e06 0x1c0e2ed84fb1601 0x211a24bc4970edd 0x272437085fb114a))) (q (q (w 0x5fa370c67b0bb6 0x319c21f84bf115a 0x211c22e8b29080e 0x10427187dd1032) (w 0x12fe35281b6880f 0x29ac42488591652 0x107c22f87db0fbe 0x15fc09186e50a2a)) (q (w 0x1bac54381a30ad2 0x25140208407151a 0x2574453852f0602 0xa1c271867b01a2) (w 0x1c5c4e68703136e 0x26a40688b730076 0x3441a7819d1216 0x5b44e38703136e)))) (q (q (q (w 0x68e01d8717139a 0x1b6c180c6310135 0x14f4225844d05c6 0x34438189b70bb6) (w 0x27340b689c70c12 0x11cc39144078076 0x32dc21f841f0d9a 0x27402087e308ba)) (q (w 0x21ec0f98407128a 0x138c37086090dbe 0x26dc2ed88a71352 0x27340b689c70e06) (w 0x68c4b9803b0e2e 0x68c01b80d112ba 0x12201bc03b01a2 0x2712068c57f0b02))) (q (q (w 0xad20b6c0370e36 0x1c4c0b641a38d4e 0x1b2c1118408856b 0x1a5c61289591966) (w 0x101e30885088447 0x20342c9825509d5 0x30c37b42558b42 0x314400844098762)) (q (w 0x13ae2c984811ab2 0x184406085e70a11 0x24bc29245098c1e 0x346420c8251001e) (w 0x10444fa82e68aff 0xd5c46980890afe 0x11262248be88113 0x15fe5d883d905cd))))) (q (q (q (q (w 0x361459881010a51 0x3c2ec8cb91a7e 0x144c06084490afe 0x95437a82c10112) (w 0x1c3c38c880d0b42 0x2261ab850909d6 0x126c0608b890cd1 0x145428c8805086a)) (q (w 0x22628480890dee 0x16404481210be1 0x4061e9870f0e32 0x2cc423c86170a45) (w 0x95612b8d290832 0x1bd412a80891961 0x40440685a10b26 0x1c5c29883d30a12))) (q (q (w 0x2772044c70f0e32 0x4064d889cb0f16 0x956387871713d5 0xecc1fd83f90b39) (w 0x1c5c3228cb106af 0x10b415343d38e1e 0x3114326853f0dfe 0x21143d88b5714d6)) (q (w 0x1a7c2fc8b291092 0x26c44bd89dd1342 0x4ec33688b713aa 0x164c1e980110dee) (w 0x22402287170e32 0x167465843d384aa 0x1bdc1d983f90c8a 0x2ca4368866d0566)))) (q (q (q (w 0x1bf42b488771732 0x16bc271869f156e 0x27544d889dd1396 0x1c5c38c83d3008a) (w 0xece12a80890e1e 0x4ac3a385cd0835 0x1621e9c5930022 0x21dc2b48b991716)) (q (w 0x1a7c2d786fd156e 0x27544d889dd1396 0x9541d983a107a6 0xca12ac7170e32) (w 0x30f4067807d07e6 0xce16b87e90d12 0xe9c1f9816115e5 0x1644068257149a))) (q (q (w 0xec416b83d30066 0x27542b481008067 0x1bdc266871713d6 0x95438c870f0762) (w 0x1be1a6806e8203 0x59405e867315bd 0x171c1a583ff0822 0x33c677830b0a3a)) (q (w 0x162468e852a82c3 0xe9e0b284930ce6 0x100411d89ff0411 0x4241a5807d074e) (w 0x10dc20884130032 0x1140b0851d1226 0x1b20b0c0cf0c8a 0x33c58f81611726)))))) (q (q (q (q (q (w 0x1bcc3f486890d16 0x9541d880330202 0x532036c7170e1e 0x4066cf82bb088a) (w 0x6da0a6c1550301 0xaec60941618f1e 0x8ee3638a2c8413 0x32d469242559082)) (q (w 0x33ec199821e8577 0x18f210fc96712fa 0x81a079c0f31b32 0x8dc1c541af835e) (w 0x211c55f8b4f091e 0x226c55b438b9062 0x2d8201bc0370d46 0xe9e4eb8a0d1692))) (q (q (w 0x2cac5068b49156d 0x275c38989ed13be 0x350c0288c488767 0x25f419787a116b6) (w 0xb8a028c94f1322 0x2bc28d88ef0c62 0x148a1e9cab105f2 0x349415d844d0136)) (q (w 0x2d2437e8695025e 0x14f443980e505b6 0x268c225871b13ae 0x11c438989ed05fa) (w 0x29bc1e981f28137 0x268c04d8c830bee 0x112c389853d05fa 0xb1c4b3832d19f6)))) (q (q (q (w 0x26e4c8847112fa 0x8e44f7836d12f9 0x2aec4188a3710ee 0x277c0f4871b13ae) (w 0x1c4c4f689910136 0x161a04dc9670a7a 0x2d244408bcf0636 0x27bc16a80cd0eb2)) (q (w 0x277c19d8341193a 0x275c1a4871313da 0x26c112809b0e36 0x3965b585168137) (w 0x27d42d5843f1749 0x277c29e89ed18fe 0x26c0c387130676 0x19b431f81f28577))) (q (q (w 0x2d9c5038b291346 0x2d5c55688771092 0x277c2fc8831146e 0x21246b286cc8637) (w 0x19b45e98b291346 0x148c454887d1a7e 0x3418d8abf087e 0xcec29e89ed00ea)) (q (w 0x1b7415d89910bf2 0x19d438989df13ae 0x36cc4d981870e36 0x1e6415c400d8136) (w 0xd1c43f82770637 0x1d2c5cc85d1169e 0x8e443a887716ae 0x275c33a800d02da))))) (q (q (q (q (w 0x82c45d82c50e36 0x17e4389833b1366 0x264404d818713be 0xc6c43f400d8576) (w 0x31142e88b4f068e 0x1ec45ab874b1732 0x5b411c887510ee 0x17e4389833b1176)) (q (w 0x101a162c2c713be 0x1d45ec86df1992 0x275c18b897d058a 0xaec4c8800d0e36) (w 0x82c6d981871366 0x24a006c53d0136 0x20dc40f85e30b56 0x1644313843f1582))) (q (q (w 0x138c4f684d70ad2 0x1c4c4ef852f001a 0x164416a807c8137 0x61e29788c1142e) (w 0x370c0d080d51151 0x1a1421a821911d6 0x33740c38787005a 0xfc06ac0751512)) (q (w 0x342ed852f0136 0x26e38d8498807f 0x27b41568713007e 0x15b4302403f8e26) (w 0x2adc43a88770ae2 0x275c33a845b0472 0x27b445d89b30e36 0xfc0b689df0676)))) (q (q (q (w 0xda0c3c20b0e26 0x1c6c4eb867508b6 0x277c006894f13da 0x61c4b38713007e) (w 0xde38989ed055a 0x15a420f80dd16c1 0x2d240578bbd0a36 0x10433a89d70f22)) (q (w 0x253c38989b30e36 0xfe4b3852f001a 0x35bc69286090751 0x113422785d917aa) (w 0xfc06c85270a4a 0xcc438d852f006e 0x33ec4b3800d129e 0xb1c38989ed19e2))) (q (q (w 0x17dc641403f92fa 0x11343838d250fba 0x5cc5de40dd887e 0x37431385270b22) (w 0x33c4163803f007a 0x14bc01b897d19f6 0x1c4c4f6871b1366 0x344a789910662)) (q (w 0x624079403f92ce 0x24dc06ec5230a4e 0xfc1a78a8b01e7 0xfe01b800d0a5e) (w 0xc7c3e886b30fdd 0x1e2410f418787ae 0x35b461681e1083e 0x68630589670082)))))))) (q (q (q (q (q (q (w 0x80c66182e31925 0x182c0d0800f0bb2 0x6240c3812901de 0x1c6c33a85230a4e) (w 0x2a2c297894f1366 0xdc01f81b50686 0xc82006c713001a 0x113460f8633018e)) (q (w 0xfc1a18a8b001a 0x3601b81df006e 0x1f8440e826d074d 0xecc3ad867508be) (w 0x10402f897d0e36 0x2a8438989ed12ce 0xde4d9800d1382 0x342f0871b0765))) (q (q (w 0x26cc01b803f86b2 0x1a9c0f28aaa806f 0x264401b894e8253 0xd5432386e6806f) (w 0x524196842e830f 0x82c0f4818712fa 0xdc4f689911542 0x5b427789df0bf2)) (q (w 0x344e087131656 0x52401f89668293 0x115c1d3403f9366 0x150c38d8149941a) (w 0x1c4c00689b31382 0x9b438d875a830f 0x27b44be8187139a 0x82c01f800d0e26)))) (q (q (q (w 0x2bc06c810c830f 0x1e9c14382f9156a 0x27343d5882d1082 0x1b5427786c30c3a) (w 0x1c4c4f6800d1382 0x4360e6832d058e 0x68614382e905f9 0x7960c3820b0e26)) (q (w 0x26cc006801d1381 0x761ad820b16e6 0x740a4c1491381 0x1c4c0b689b3001a) (w 0x2dcc0c3810d065a 0x2a844c880370416 0x340f288411382 0x740a88966803b))) (q (q (w 0x14dc00ec037007e 0x14cc00683b2806f 0x7201fc01d1366 0x404425410d8a66) (w 0x281c34a8b1503ea 0x9542e3805110ea 0x190c4c889c106b2 0x27b44208c3b050e)) (q (w 0x35c30486df0e26 0xfac0078807001a 0xfc02280d70f8a 0xde0068037021a) (w 0x43401b814902d9 0xde4d9800d0e26 0x1ffc3f08675196d 0x1c4c0b68a0d178a))))) (q (q (q (q (w 0xdc4b3894f1542 0xfe4d9800d1382 0xfc595826d0eb5 0x17c4be871313da) (w 0x264401b8967129e 0x14cc4d9800d1382 0x7600e8537003a 0x27b43ad8a0b04d9)) (q (w 0xb540068b2b0e26 0x21201bc71b003a 0x8ec0cd81890596 0x282c30480df07d6) (w 0x35c05a81fb0c86 0x252a01fc8411656 0x1c4c00e803f006e 0x52200ec71b001a))) (q (q (w 0x1c4c00e816d0e36 0x128a006c9b3001a 0x7641c88510a92 0x26aa01bc4ef127d) (w 0x13ec274803f9192 0x14600589c509de 0x13ec59580370569 0x13bc01f40379356)) (q (w 0x79c4c4403f8ae6 0xe3c1c685f30062 0x2cac420803b050e 0x1b6427782b50016) (w 0x17e4a380b709f6 0x1e0c05ac20d0885 0xaa06bc32f0786 0x21cc06b89890be6)))) (q (q (q (w 0xa1c687840f0f56 0xfc01b82b51082 0x251c4d584fb0076 0xae028805f05d2) (w 0x2bc1e3891f0dd9 0x28bc59b8a6b10d2 0x274c1f385fb1046 0xa1c005802b12ea)) (q (w 0x13ec01f82b51082 0x9b201bc67b1356 0x232401b8b2b0062 0xad401589751356) (w 0x8ea01bc4fb007e 0x190c33b85c7100e 0xd3c304826d0dbe 0x148a028c8411656))) (q (q (w 0xe42d587e304fe 0xf9c50882131056 0xec4a389ab140a 0x257c4e986d50016) (w 0x1ba40228051049e 0xad427d8b2b006e 0xae0158975007e 0x89442083c7050d)) (q (w 0x1be401f8499056a 0x208c535802b0dd2 0x276201bc4fb07ce 0x6ca01bc0370e26) (w 0xa1c0058b2b01a6 0xdc01584fb1082 0xac01f82b48057 0xac2bd8b7c8057)))))) (q (q (q (q (q (w 0x15ec130896e806f 0x9844a040398056 0x1e842bd81d10f92 0x1a4015886310ce) (w 0xac01d857b170e 0x2cac42082870072 0x8241b9403989f6 0x210400186df0b8e)) (q (w 0x2cac1368b2b0c12 0x5d450380688007 0xa1c01b80390006 0x1ba427d857b1082) (w 0x2b5a01bc02b0076 0x21ca01cc1750ff6 0x227c01a403f8216 0x15ec435881f16c2))) (q (q (w 0xad400d803b0b5e 0x360201ac02b006e 0xad417285af0e9e 0x13ec0508b2b006f) (w 0x207c43387fd0076 0x116c5b0405190d6 0x14411280d3055a 0xec27d886b103e)) (q (w 0x894069816e80a3 0xd437484fb0076 0x1ff455b87f680bf 0x13bc2bd8b611036) (w 0x13ec59582b50b5e 0x1d3a034c02b0076 0x25bc4a0869f1452 0xad42d78069135a)))) (q (q (q (w 0x14402f80a11656 0xec37484fb0af6 0x2b5a028c0350056 0x200202fc02b0af6) (w 0x20943fb40698682 0xad427785af00d2 0xac01d84fb1656 0x219c3fe8051006a)) (q (w 0x1a602f886114d6 0x8944a580370075 0x21ac3fe881f00d2 0x13ec028805f10ce) (w 0xde01a802b0af6 0x15ec27d82d90e6d 0x5d401a802b0076 0x16bc381826d0cf6))) (q (q (w 0xdc61a802b0076 0x14601a822509f6 0xec2bd826d0071 0xd427d8c350056) (w 0xfc5a1862880bf 0x894028805f056a 0xac01d84fb186a 0xa7201ac035006e)) (q (w 0xad42d782ad156e 0x13ec2bd80351656 0x1c4c015803b0dd2 0xd627c85d48057) (w 0x1a5c2d8846d0459 0x123c1c587f1036e 0x10a42188007046e 0x2d5c5cc8c6905a2))))) (w 0x2a343ba8a110352 0x19ec0a7886710d2 0x13bc2bd801b04c2 0x78bf2)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1139540462862434485),(1,76171514172739417796149429),(2,4685936919366223913033),(3,37782732329135543215906820),(4,1481738159179505700),(5,2089179),(6,16913473660),(7,13825851550),(8,1139539913106489500),(9,76775054542658520262819899),(10,981874339568910491),(11,981891931754954907),(13,208915598680155),(14,124826276830144227089014834),(15,136901412487222),(16,1657385142522060869),(19,77077544251979210161438882),(20,1062978720179380399),(21,136904231067733),(22,129758010237125),(23,18481908563631824626820838172386367561176994269968642131402756),(24,75263897367211727941247069),(25,1139539912636719285),(26,140203236516023),(28,9187532460847539142748),(29,17047691390),(30,120410818961567),(33,145138219417609),(34,1245321),(35,14228693186),(36,23576857594774246886965252),(37,1531292598487629901),(38,1148544913069424793),(42,1842014031989407748),(43,1067480119575486633),(44,139104060407995),(45,38085258972482823352860702),(46,195717969240100),(51,13691617436),(53,8670884048183659585691),(54,139103993381077),(55,959370086870974617),(56,222656339492894),(57,67707667880916920442781780),(58,136904902926505),(59,64079857656643871671869592),(60,959373385405841557),(61,102816485286051),(62,959378882964111529),(64,9187532511430980255898),(66,855784545857093782),(67,981903479311401115),(68,1139539912636661913),(69,139100503318692),(70,563008784206266428),(71,4612149921078535692329),(72,1144052859253735478),(73,8486502193434690240664),(74,15034097870),(75,13020446739),(76,7527145383217088184475),(77,1144052860529197152),(78,1059714456139145614687620767748),(79,128149162370373057381564435),(81,106663500800149),(82,106664641708181),(83,959378883836551337),(84,14056855885013754445856),(85,106664641708187),(86,237712598388891330330898038788),(90,115457101678586854822600734),(93,1663173),(94,76775940166519693623230558),(95,873797844385079445),(96,959373384130699413),(97,1139541013356257449),(98,959373384130732181),(99,13020618931),(100,136904701190297),(104,309514329703916427254899654660),(106,5111783783781284821803235177472152),(110,65289299998605563558953112),(112,120960776315083),(113,873787398823288983),(114,8302007727799953358996),(115,69823066997088299727077529),(118,106663500832919),(119,106664910143639),(121,576949881742892155179499847832),(124,37782326334113491792052244),(125,616550359226831837539376447508),(126,136351925583923),(127,842272648067367071),(130,959374485185831063),(131,113262516986030),(132,130303403532450),(135,1747438439814627332),(136,571996610686721521227194974366),(137,9187487472134024011912),(139,616563659661755767596766134399),(143,7018411948854286449054533474811925),(144,1144037462735388731),(145,1769956437951479812),(146,103366375415972),(147,873801142919995547),(148,38385682421261435339661353),(150,1783467236833591300),(151,15704514671),(153,986394983572717723),(154,106663500767381),(155,1148547663124029642),(156,8265123246297402040404),(158,321265605151830628704753735488797964312740),(159,1387139475112747028),(161,123707340300436),(162,1823999633479925764),(163,127006143865001),(165,208915598368821),(166,119859452272791),(167,563006584780447780),(171,1067474620473893042),(172,224855362748446),(173,67706635115487758793293976),(174,126035128862781461175377924),(175,1585320401323122767),(176,164382223220766),(181,1144052859253489688),(185,819742003801809045),(186,16712024175),(188,116560783286356),(190,128658498699483),(191,58488567355925535122716084737990139908),(192,119857237680279),(193,981889733067243675),(198,70730278001244872233148578),(201,12986944727638283100185),(202,1297054836638056472),(203,14056990994651775721527),(204,213860246470686),(206,8523418196279563821224),(208,1144051207033389109),(209,572016530263760937),(210,1878047777616207907),(213,210015244607550),(214,130869835760325128897200163),(215,1035923583082487973),(216,1040455772294119619),(218,9187518997331550052520),(219,215509513912350),(220,1013428677709832349),(222,8781713157805590405283),(223,11946778787),(225,14094681636423095124008),(228,1751936541212688388),(233,71335294173751263377039523),(237,94569275629730),(238,98967322140834),(239,136904701550761),(247,195720251088969),(248,210015244132399),(249,15168192699),(251,77076880191714403380699289),(254,1148518522038804630),(255,71032915225967506482290846),(258,819750800968704162),(259,1035923583082487970),(263,7464199113597033495799279256829956),(264,196271349260382),(265,69826169782340),(266,20771357904535989065859320831011004441),(267,995414279200456852),(269,70126220951325229083672742),(270,1787965338231652356),(272,225330175238654026754770034692),(273,151404599881231289233618082889980762663546287978194871040946225156),(275,1044962122244227267),(276,1013430876934635679),(279,1040456322788008085),(280,194072191705179),(282,815246651652620424),(283,1769950939722170372),(288,382843905034723349),(291,562164749229097570219685738814962668101636),(297,123159530078289),(301,1058459173606678686),(304,563003285909971017),(306,4686036004056456814639),(307,136904433115284),(312,195720250826793),(314,918838790138970266),(315,202317522141229),(317,1004402784475480215),(318,13020651699),(320,4686036005156035502171),(321,8523418196279832281269),(323,16711630906),(324,1058466323251028151),(326,5050867227003177866307464320139416),(332,208915598581837),(333,208915598319661),(335,563003835665784909),(337,563009331613106212),(339,314460346836157933512206548996),(342,138553901178952),(344,76171514186256263992221891),(346,16711893082),(348,1369121227842879528),(350,16644735045),(353,97318457376933),(365,9187519000632098250905),(367,216060678782980),(368,104465887043737),(369,1058472920522186918),(371,1058453127299514548),(373,7527100343922078220436),(374,102761830983068566870712357),(377,102761830983068567139164197),(378,9335124487216131555484),(382,1144051206630735931),(384,2832514544356745994601415958068694164371210407),(387,1751946989861617668),(392,1765463286167887918),(393,1769961388371099652),(394,115463853326510728799469599),(396,3984938117768413618217),(398,7527113854721228750996),(412,846777347407716521),(414,572025878663094345),(416,12550856857),(419,1787979085415464964),(424,6936791018366443921556),(425,13577375664129564221513),(427,9335097440326512877704),(430,213861655527428),(432,225328059175747842285173432324),(433,115759259409573960326201403),(435,4612172441275964235802),(436,22971841336692315527544836),(439,3615976216347537866802),(440,76473708684609283314147423),(444,9298230999068712804549),(452,22971398560786952654913540),(459,25692219515670119061798916),(463,13691756731),(465,138555110015085),(466,119859318284469),(469,102816619503766),(474,255037713608641146354984435716),(475,120960977592474),(476,33249260510078235318992904),(477,1135019818724311220),(479,427412432859333708665878816354712972050436),(482,4612172441275964235818),(486,11476992165),(495,1058472921193373862),(497,7600905337914900496554),(500,13135135745951388729440),(502,140203236507831),(503,1062978719843999914),(506,213312570884100),(510,572025879334207580),(514,2576101250941131395784070798860322),(516,1139537714083176617),(517,973128469260990032959909281796),(519,229256563482677),(522,8670893063630996660410),(530,1531274456545730627),(531,264946674236686412472698241028),(537,100617059377302),(540,38386863026392951834222614),(541,846779546430947482),(542,14228750533),(544,215511728971806),(545,115457101678586854822494238),(547,1468229558850871362),(548,1058470171139145923),(549,136904768659609),(552,819753549076562071),(553,231452701007907),(556,810733705035440277),(557,76776087740493176436154463),(561,12765570287955625025562),(563,117278938926710469779750916),(568,1121513417351692441),(576,986407079945412761),(578,104575662488404121520398365),(579,4686036004055584063548),(582,74956278805445373977673746),(583,1657521482702315599),(584,1042416545550749267954819194978),(586,16643694661),(587,4259888834897019924168604479267088063260983351),(588,1144052859254079584),(593,199020128329802),(601,8117540287062723543193),(603,210015244394575),(604,1116992775226982457),(606,14021128846213328314451),(607,1765480880367058974),(608,202317388046415),(610,123709555351756),(612,1058470169394167970),(616,57491078444189398967406892503074553860),(619,9187514497582226653336),(622,8377100688286760867958216534483026),(626,12396644407632502292552),(627,14027440332),(630,15034097868),(638,8671010170416118972586),(639,1603328202158407701),(640,762600988545306953025147281458),(646,1148536665524428974),(656,115460939186895262470824063),(681,1144052859253719092),(682,15238127599858473517138),(686,8117553791814291906722),(689,140202833862830),(702,12544222866021097578525),(719,64080005244108910235967640),(724,74960263815619088436625428),(732,1058472919918264490),(738,123709555138719),(739,13020602547),(740,14130629349410131820570),(744,196819494035503),(745,8117540287062723698850),(746,17114587310),(747,3121499),(750,15532644931812305838116),(751,11363464596172608577555),(752,1121523315305283753),(754,12987232960764153921616),(756,314470019423504653839432900681),(759,123710025146564),(760,1523770),(761,136904701305001),(766,1135030266232520877),(768,9335047913924818444441),(771,1058463023441027221),(777,1053968769662468258),(778,15385075500416389234738),(787,9187437927591461699736),(790,129208120000693),(795,14130701413051953242153),(796,70126220951332925597876386),(797,13355929156956256428111),(806,195720318345284),(807,4685959442311223402551),(815,72241988714110318246510746),(828,140203236384958),(832,9187437927591394590872),(833,9187473961336215879832),(838,16913375466),(839,102816485245081),(840,1035920281795797032),(848,8486376073401455673506),(852,4686036003506029813833),(853,945879890952488549034905501751),(854,127008492945615),(859,140203773485214),(861,76473265872657529357803684),(862,999917878357901465),(863,104466155479210),(864,8744747601617900372123),(866,76775497467204114939699395),(870,909835989534859443),(871,4058765634707443327017),(877,136904097571014),(888,202867143884836),(898,314470019054511214022663528498),(904,2039934),(912,3023205),(919,563010433809350736),(920,563010433809252412),(923,4686036005156035461182),(924,1040455223880622287),(927,3318025),(933,231453774987314),(935,12544222869319833788441),(937,927842690590482582),(943,123709823819924),(944,1144052859253981268),(948,65289853454970968830312599),(949,3383643),(950,3219739),(953,3416379),(958,3416411),(960,15906414786),(961,93696436745360302324047897),(971,2498859),(974,9408897926320587399322),(976,3449141),(980,3383607),(982,4612172440176251281444),(984,3449189),(985,37782916629923850497703956),(987,3383611),(988,229254751731762),(991,195721459228708),(992,3219773),(1000,13825990839),(1001,3187015),(1002,199020128329770),(1004,995399983804268701),(1007,3449161),(1008,3481929),(1009,3514697),(1012,139104127639708),(1014,1121523315103932569),(1017,1062952328142102692),(1022,3449173),(1025,8781505959233624285350),(1026,16980213949),(1027,14967070894),(1028,4612181473216781049929),(1029,15101321390),(1030,139103053717676),(1032,8781690615065019236521),(1033,98966449619093),(1034,495454789393096777),(1039,3514721),(1044,23891640325),(1047,130857454854339),(1050,68726054158372),(1052,3383659),(1053,3416427),(1054,3481963),(1055,3187055),(1056,136903896236219),(1057,1711436585125765173),(1064,227055728476210),(1068,1720444883153936415),(1069,139100771770522),(1071,1071985919098699949),(1079,1139515171880190122),(1080,1720444883556900943),(1085,15168135351),(1087,1657385142522028080),(1090,8671010170415783207082),(1091,1531292598890307604),(1096,1071985916682657955),(1097,1878054926387961875),(1100,69520023853916902279889046),(1102,1044962119291134120),(1104,1040440927611838622),(1105,1148548761762881719),(1108,9187464954137028182174),(1112,1603350193397932105),(1114,8671014676765800259753),(1118,15906611389),(1120,136903963353284),(1124,563000536661114953),(1125,1035927978377191478),(1126,8670992131822984339510),(1127,129208119943351),(1128,1121523315305259177),(1129,117111142949012),(1131,7010605014608973611157),(1132,1071983718196175011),(1133,1058472920522178747),(1135,199018987479114),(1139,562982392772861993),(1141,136905104203965),(1143,9298230999067840258243),(1145,990910679572979865),(1147,563003835598676036),(1149,118761551593629),(1151,76170591758970140204040388),(1155,100617462005913),(1157,15168135349),(1159,1873550777609060425),(1163,12987079853770187432016),(1169,13614525888246833979499),(1170,15235383493),(1171,69826169618494),(1177,127008761241781),(1179,128108608413877),(1180,4058770138858437386313),(1193,8523251547150365376687),(1196,13355938164705535516714),(1261,70124486750208470048587912),(1271,1121516718034165913),(1275,1071986469458452675),(1276,3121509),(1283,1720444884026351671),(1284,104466155479194),(1286,1135030266031145053),(1287,1711436585126027349),(1288,68726054158404),(1289,121510733455532),(1291,75264118746179203174400152),(1292,1040445327000658083),(1293,1062978719374139562),(1297,139654017630367),(1301,15772475570),(1303,3481957),(1306,1531305793096949842),(1307,3481959),(1310,15532721493005971136553),(1311,1603350194001715241),(1312,199018987479082),(1317,136904097570966),(1318,9335110951675620638893),(1319,195720318345252),(1321,3383655),(1322,1040435979809603753),(1325,572013783833788466),(1326,1711570176929808429),(1327,210015244181551),(1330,1711436583582212125),(1333,3383679),(1337,3416405),(1339,15385413319322950934635),(1340,194072325898302),(1344,104465887043734),(1345,93699720585582987004280887),(1346,4058747612061388652585),(1347,208915598368813),(1348,136904768659625),(1349,136904768659640),(1350,3416445),(1351,878300893853974677),(1352,990910679573176515),(1356,102816686727318),(1357,1139515171880214682),(1358,12102099996349364346950),(1359,1067474072463122637),(1361,195721459195940),(1363,855787295844245658),(1364,210015244378174),(1365,38387453335714659312222246),(1366,3416421),(1367,8707921672961711882405),(1368,3416373),(1370,11437553315291949621270),(1371,4685936918816468205641),(1373,196821105041446),(1376,196821105041478),(1379,140200014946454),(1380,524942193923226597285644402839),(1381,465521072037528305602411511881),(1386,180326417113093),(1387,25502392412),(1389,4612181473766536863817),(1390,71939794188723605458084010),(1394,25502392380),(1395,136901748498596),(1398,1148547113099706558),(1401,1139511872942653588),(1404,13356212885382383886434),(1413,208915598762076),(1421,932356736383549611),(1424,1711436585126076501),(1425,1603340847549096009),(1427,1657384043010400304),(1428,1657385143260422217),(1429,136904634491092),(1431,15705358435),(1434,210563725279268),(1443,210015244607582),(1447,1612349146650828835),(1450,71335294344902343740719266),(1451,3449191),(1453,3449143),(1454,986405430141468826),(1456,1585320401457348681),(1460,1603340847884443689),(1461,123709890928812),(1462,855787295844262058),(1465,1376393),(1475,9187528014422650347573),(1480,8670969634171584471212),(1481,1139527815861182617),(1484,3481969),(1485,13691756725),(1486,572015983058468937),(1487,8523224525002509721750),(1488,104465887043750),(1493,117111143178393),(1495,1477234009796321350),(1497,1531274456545697812),(1499,837767947586076827),(1500,1013427025690697876),(1502,136903963353236),(1503,202318529019984),(1507,1878069771338784859),(1510,67405768890801585246396599),(1513,4685968450060233957431),(1516,15772180658),(1522,563010433809088560),(1527,1058450378654703779),(1530,1711436585126076507),(1531,1720444883153903647),(1532,15772065955),(1534,855786745484361789),(1535,8670825501939333480623),(1537,1711436585058967643),(1540,1711436584387518493),(1542,7342702750563246543845719276347490),(1544,8302025743848535490655),(1547,1720444882952609847),(1548,195720318378052),(1550,1076489519061254295),(1554,1630362445917511754),(1560,14094348402495188885598),(1569,6789190041979778793608),(1570,195719982391341),(1571,824258248886730900),(1573,14499618266382263214146),(1574,120960574726297),(1575,127006949154995),(1579,1531277205324841037),(1580,842270998262964375),(1583,38387453497865138430500917),(1586,228706942173246),(1588,233653469503535),(1592,136901613387830),(1604,13577375654783715385417),(1607,117110539198617),(1608,1531277205727518793),(1613,70426939602078055414423712),(1615,1121515068766920852),(1616,14832795845),(1617,1720444883556589623),(1620,1720444883825025079),(1623,1603340845535633449),(1624,1144050657277673640),(1625,202317522280525),(1626,1071983720075387046),(1627,12101424440460393652249),(1629,70729171052474814881349786),(1630,15772115107),(1631,16913350765),(1632,11363577187812761837597),(1635,1896074272699867186),(1636,128108340142277),(1637,99141657449598617896943640),(1638,1603340846676647972),(1641,9335124487216131694765),(1643,106665380077737),(1645,16644915299),(1646,15772082339),(1650,125736254805352517990801458),(1651,68726657818669),(1653,1657385143193149513),(1664,1531274456545533971),(1668,139654890193126),(1672,9371900854832117121108),(1676,106663500783767),(1677,2974053),(1680,1058466873409659034),(1681,1860040527677186101),(1682,124259311042747),(1684,8707921672961711890605),(1685,1121499673456427156),(1686,108504708255088173711245348),(1687,122608030015637),(1689,972886384183623829),(1690,4685936917166395187255),(1691,9408879933363896836265),(1693,15503630499),(1694,6936804533563976687785),(1695,1062978719843958959),(1705,1657393389731930160),(1710,57430913236225699318259861),(1715,70730646521755592515371100),(1716,14094370921041806483550),(1717,130857655902378),(1719,15503679651),(1720,572016533485371440),(1723,71335294344902343807885467),(1730,7010609525906256240800),(1733,8781708649257691111597),(1742,68726859464784),(1745,1049465171914481850),(1747,8781708649257691013290),(1748,138554371711148),(1751,8707912662465063354581),(1754,116558635663509),(1759,113261980008599),(1762,4612181473765395750965)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475463 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1faa015c71b0055 0x1c43cd4037843a 0x14635c85d4807f 0x309431d84690445) (w 0x2614015801e80bf 0x2642050c44b00d3 0x15a4300841f1422 0x262c2fc88f30a36)) (q (w 0x284371853d0bc2 0x1a42388069019a 0x1c4c38b809081a7 0xb8c180852281af) (w 0x14f469282db089a 0x264c466871b0e26 0x1c5c4c880d70e26 0x1b3a06fc0a100d2))) (q (q (w 0x1c6c4c4898d02ea 0x34c4b5898312aa 0x40406f81a08203 0x34e069896b0e26) (w 0x1c4c06985e10121 0x14f405086e30e2e 0x2a24034409180d2 0x1b7a050c0d70c86)) (q (w 0x67449940d3845e 0x284048852f01ba 0x1da429340d7869e 0x117420f843f0a5e) (w 0x138c04e87e3196e 0x25ac49e8041112e 0x7c05089550122 0x262204ec98301ae)))) (q (q (q (w 0x1a6034809d0e36 0xa1c48b803d0569 0x1f743f0840f103a 0x23ec22c8526813b) (w 0x117420f843f0a36 0x35c4b5809d08be 0xac27189850a5e 0x1c5c38989911326)) (q (w 0x24449e89830082 0x1c6c4c480a112aa 0x7e00f88cb00d2 0x7e00f87131325) (w 0xdf2020c5c70991 0xbbc3764069829a 0x174a04ec61b0123 0xeb41a840a19522))) (q (q (w 0x1d4a06bc0cd1772 0x1f44201815b02f6 0x41a06ec33705aa 0x2c6c04c40df87a2) (w 0x95c035800f08de 0x134c007406b84ba 0x272a04cc2af0316 0x5341c24101856a)) (q (w 0x1cf2083c2dd07c6 0x148a085c043046e 0x288c2ec410d989e 0x55400a414989a6) (w 0x100c078815a802b 0xb5419b82e11502 0xc141a581da829b 0x5461cd82d70612))))) (q (q (q (q (w 0x31c0788c1d1969 0xf7c3e88a55010a 0x326a042c60903f6 0x1134320882f0456) (w 0x5b61ea8aec82b7 0x1bdc56e82571019 0xde01b846a82df 0x22620bdc6110379)) (q (w 0x1de16a832500ee 0x27aa0c3ccb3021d 0xac0bc41898076 0x1a820c5c717001a) (w 0xff20cdccbd0c1e 0x210438d8a0d0272 0x3401d802b137a 0x66a0cec7130e2e))) (q (q (w 0xb741a1887b1456 0x28fa0c5c19d0316 0x16bc01c419b8422 0x2ff201cc03b0ade) (w 0x21a43ea8ae5047e 0xfa44118a2f1072 0xf3c467803913a6 0xec16e83a5028e)) (q (w 0x3ba0cec71b0202 0x68616e8bd9197a 0x15bc0d0867b1acd 0x40401d845b0932) (w 0x2a640ce871b0dd2 0x14f4259419d8686 0x6a638b800c8343 0x2f320cec713033a)))) (q (q (q (w 0xf445486db07c2 0x5f20d9c18b033a 0x332446081b30c56 0x6740c586df1516) (w 0x674144834305ba 0x1b746c5418b8316 0xe7c12b80990706 0x11ec2c88a130ace)) (q (w 0x34ca0cec0df1a42 0x34ca0d9c4ad0a22 0x131c26781b30a1e 0x31409a80671496) (w 0x4d62978c9e818b 0x196c33080c504cd 0x9f40f9838304ae 0xa0404d40c581be))) (q (q (w 0x19a427e86950cda 0x183c23c83750cd6 0x37c0ce810117b2 0xf5401d8717001a) (w 0x26c1f880c48137 0x31614084988137 0x99a04dccbd0135 0x32f436f8bd90146)) (q (w 0x147204dc09b06ee 0x23bc28d419d9ad6 0x169c1be853904fa 0x6743ec8717073e) (w 0x127433341b38136 0x6740d981bd8956 0x6ce1cf8adc833b 0x6cc3f4871b0b4d)))))) (q (q (q (q (q (w 0x6ce04d87d9037a 0x14f4547881311ad 0x9f433584130a2a 0x67404d86dd05ae) (w 0x28c1c241b38366 0x22440ce81b317b2 0x4cc1c2419d8136 0x369c13e41b397b2)) (q (w 0x22440ce81b30dba 0xdec5ec419d8136 0x3c26583b70aba 0x95c01e8b911426) (w 0x4d403341b384ba 0x2f6412b81270146 0x6f60ce809b1122 0x181c060850f142d))) (q (q (w 0x129c36f860917b2 0x6f41bf816300ce 0x67404d889104ae 0x95c0b18067026a) (w 0x26c0de837f033a 0x58c0d084d682c7 0x62c5ec86df0c12 0x198a0b1c09b1122)) (q (w 0x145447f84ab093a 0x19a0d0c71711de 0x198c4fb847311f6 0x7462558a9e837b) (w 0x1044291880b0341 0x6f40e8806711f6 0x58c36e827d0a5e 0x67412b825d0366)))) (q (q (q (w 0x1b020b1c09b1122 0x35720cec0610fb2 0x104440985270206 0x40e2978515177a) (w 0x1c6c29185590bf9 0x35720d0c52f0822 0x17f42ac8a4b020a 0x68428d88130e36)) (q (w 0x19c3f482850206 0x242c0f98381033a 0x19540e8865911d6 0x40e29781630136) (w 0x34a450d8417010d 0xdf41c086dd04fa 0x14bc081839d04ae 0x11cc6bb40878136))) (q (q (w 0x4160518bd90c1e 0x3a452580510291 0x2a3c5b5844d001e 0x1b342248d3f16ba) (w 0x10d423982d71182 0x4140b18bd90c1e 0x40c0438067026a 0x197c0f94051997a)) (q (w 0x414028814984fa 0x26c0438067026a 0x1460818cbd02c6 0x143407484d30bb1) (w 0x148c24080cb1772 0x10443138d3f0a4e 0x184031860f0826 0x522043c52f11f6))))) (q (q (q (q (w 0x40c0288087024e 0x58c04d818b197a 0x14ac29b845080a3 0x26e2ec80878a46) (w 0x54c00b8183017d 0x10ec1be80ff1b6a 0xe6c5738d2b079a 0x1440bc884105ae)) (q (w 0x32e38b800d0056 0x26c04380830221 0x1c4c36f81f3089a 0x1440bc88410316) (w 0x182438b800d0056 0x1a5433d8280810f 0xec0f98cb50137 0x26e442081010e26))) (q (q (w 0x14438b800d0056 0x21c03f82050c12 0xac4dd818b02f2 0x21e0288717001a) (w 0x35a43368bc710e5 0x40404d808702f6 0x1c4c01d81391372 0x210438b800d0056)) (q (w 0x23c4b8408780a2 0x5e44ad80870196 0xd7c38b800d0056 0x1c6c028818b003e) (w 0x40435481a880a3 0x26e402889bd1082 0x744114087934e 0x21a00ec19b0bf6)))) (q (q (q (w 0x21e389803b0e36 0x21c047c02b0351 0x4d4340851a810f 0x77c043409b8a5e) (w 0xd3c14186de8197 0x3a604382d70736 0x257c1f482c70039 0x3401c89d312ea)) (q (w 0x62c00f803b0e2e 0x14438d80e90196 0x63428a401d8e26 0x149c3f9844d1426) (w 0x26c40981730102 0xf4297818b05b6 0x77402887170d1a 0x3a406580871ade))) (q (q (w 0x112a00ec01d0202 0x65201cc53d1b5e 0x31401d40818ef2 0x1d40808713010f) (w 0x1c6c028867b02ea 0x31638b800d003a 0x3433d801d010d 0x285a043c05102ea)) (q (w 0x9f422885270822 0x32e00e818b05ae 0x24c14685cb01bd 0x32c00e818b09ae) (w 0x20a4107403d807a 0x1ecc3d88b99072a 0x2bc1e5886710d2 0xb1c39b86eb04d2))))))) (q (q (q (q (q (q (w 0x15a4509832d11a6 0xe4348802d0aa6 0x40401e844b191e 0x5d4062801f010e) (w 0x14465f868d001a 0x1c4c24c818b0076 0x1d82016c71b003a 0x34015802d0e26)) (q (w 0x1ca00ec717003a 0x3465f8a0d0056 0x14bc29988410e2e 0x760288175003a) (w 0x12016c1610491 0x10fc1dc40398b66 0x148c13d8526807b 0x13442b6855080a3))) (q (q (w 0x21e005810080e7 0xfb2039c36100e5 0x1fb417e4035806a 0x24e00e82870e26) (w 0x1eac19586ab18e1 0x1c5c006840f10e6 0x31600e828712de 0x741438b870559)) (q (w 0x25bc38b80c51516 0x24c0da80f2818b 0xd3c545852f0c86 0xab401d80c50127) (w 0x316389803b0e2e 0x32e00e82fd050d 0x316062808f134d 0x1c4437c87170931)))) (q (q (q (w 0x2adc06240e98e36 0x3a4006856f0b5e 0x1c5c389803b0202 0x25dc207890e81e7) (w 0x1c5c006856f01e6 0xa1c389803b0b5e 0x3a408080c5003a 0x2a241a1811681d3)) (q (w 0x368c079c44b1516 0xec595801d0b56 0x3ca07fc0e90016 0x2c01d8b2b003a) (w 0x3ac21940f381d2 0x103c4398c3101aa 0x3414385530196 0x368c40380ff0e2e))) (q (q (w 0x2c01d8b2b01e6 0x32e38d80e9003a 0x7414381df0241 0x3a638980cb0e36) (w 0x3442079c6f11651 0x340158713003a 0x3dc07d40ff81d2 0x7c2f6832f156a)) (q (w 0x3242f980311286 0x1c4c01d80cb01fe 0x1eac16489b904a6 0xac4b8840f1032) (w 0x74143800d01d2 0x248a015c71b0e2e 0x19c400f8c8905aa 0xc0ba89bd140e))))) (q (q (q (q (w 0xac1a7801d050e 0x1ba438d80c51372 0xc1a989bc8063 0x1c6c4dc802b018a) (w 0xc443b8b990dd2 0xc19e81008007 0x6a438d80c51372 0x116a001c08f0e22)) (q (w 0xd3c00e8a8b1b46 0xec01580030e36 0x7a018c7170b56 0x23e00e82871a6a) (w 0x326080856f156d 0x31424c808f01aa 0x1c5c38d800d0062 0xc31080f50076))) (q (q (w 0xc1a78a8b0c8e 0x23e38986210056 0x1a0c509849110e9 0x26c26b8c310c0e) (w 0x188400e807501aa 0xac001871b0076 0x1c5c00684990192 0x314389803b0062)) (q (w 0x1b5407a86210e36 0xa440bf4075811e 0x1c5c3688277001a 0x2d5c5cc881f0c4a) (w 0x1443a887710f2 0xec018869f0dfa 0x223c04786d50c42 0x1c6c03a895f09c6)))) (q (q (q (w 0x1ba002c713018a 0x4d45b982331736 0x1b9c0b580cd0226 0x14389852f0e2e) (w 0xac001871b069e 0xd3c54540058c42 0x82c323802b0006 0x122002c621000a)) (q (w 0x130405a85750aee 0x33945468a870dd6 0x3433d88ab0346 0x59c1e182cf0e2e) (w 0x1ebc5cc809b02e6 0xcc455a8b5b10ea 0x6d400f895f128e 0x27443f6852f11a2))) (q (q (w 0xa1c015871b000a 0x16ac52580d9003a 0x368a018c7110006 0xec2d78101126e) (w 0xc454586db0e26 0xac1a7801d0b56 0x24c00140318006 0x8c45b040498056)) (q (w 0xc406281010ade 0x1c6c4e88717001a 0xac2018c0050092 0x26c03c8bd30d2a) (w 0x19ec06a8bf9003e 0xc44f7817d0c8e 0x3402489d109c6 0x2a2c38987170076)))))) (q (q (q (q (q (w 0xd3c062801d050e 0x1401580030e36 0xdf400a83848007 0x1840c0400598b2) (w 0x28fa006ccbb04c6 0x27544bd8c0313f2 0xc4f489e312ca 0x28c4518563188e)) (q (w 0x32ec103860b0c6a 0x2c08086df0376 0xeac16e83e50652 0x32ec0068068802b) (w 0x340df8004801b 0xb7400583e5002a 0x20f434b8652800b 0x27744ea8bf510d2))) (q (q (w 0x4044f489e30746 0xaa445185c3047e 0xa9416e8027165e 0x20c1f2810704b2) (w 0x3600180050016 0xe143098155002d 0x7f4152820306fa 0x1403f800d0652)) (q (w 0x161f282dd0016 0x362ea870917fd 0x154200ac7810a39 0x45437784610bae) (w 0x9743ce83870cce 0x2c08085d5001a 0x1e410b85d28017 0x10cc1eb8012802f)))) (q (q (q (w 0x7600186488027 0x277200fc0030c89 0xc4a640278006 0xc6001897a8057) (w 0x150201dc003137d 0xc4d840498006 0x1a600189e880c3 0x263a037c0030e39)) (q (w 0xc4f140758006 0x1fe00188b680f3 0x2592041c00313a9 0xc658408f8006) (w 0x26e0018d088127 0xaf2051c0030929 0xc2d440b58006 0x3260018cda818b))) (q (q (w 0x3f2065c0030919 0xc05e40d58006 0x3660018554817b 0x12e2074c00306e1) (w 0x15ec13040038006 0x32d404c852a81f7 0xc9c36e80c7089a 0x40204cc1fb173e)) (q (w 0x3ac04c40fd8abe 0x1ae12f806a8133 0x221204cc3450131 0x182445a40ff8c12) (w 0x4161a582ea8207 0xc72083c49b0829 0x941cb411180ca 0x44e03286ba804b))))) (q (q (q (q (w 0x102a08bc4c509d9 0x183c36241219052 0x4a61e48128824f 0x17a209ac60b02b5) (w 0x8c01741398d2e 0x6422686388047 0x34439740198c16 0x2b544ac808d04de)) (q (w 0x16d443888490fbe 0x9944228a6b0dfa 0x20ec40480870312 0x1a5c27186c9108e) (w 0x11d4080402f8ce2 0x34623e8100811b 0x4020a4c5cb0201 0x162c080415388f6))) (q (q (w 0x56e2c6810082ab 0x4020b1c58f0201 0x16f408041678b76 0x5ce2df810082d7) (w 0x4020bac5cf0201 0x164c08041798b2e 0x4c6098810082f7 0x402095c12b0201)) (q (w 0x1664080417d8ab6 0x60e2ca81008303 0x4020c5c5910201 0x155c080418d88ee) (w 0x4ce0998100832b 0x4020cdc5610201 0x150c23f41018aca 0x6862a18482833b)))) (q (q (q (w 0x1ce20d1c5430b49 0x1b5c28041a98b82 0x49e22681268367 0x3f2011c0230da5) (w 0xaac17041b582aa 0x80410d41bb920e 0x19bc03c41bd8c1a 0x118c1698360837f)) (q (w 0x15320eec77d0f72 0x7763be81dd08d2 0x4020efc60d1a49 0x1c120f2c0fd1a5e) (w 0xccc01541e781aa 0x5d40a4800e83eb 0x7ee0bc806682eb 0x1b642d785c90df9))) (q (q (w 0x80623080fc83fb 0xb1c2f8800500e9 0x7ee0c081fa800b 0x1afa016c2970059) (w 0xcbc0154205847e 0x4c40b9819a840f 0x56c0b1806682e7 0x6c630581b082c7)) (q (w 0x118c2f881150705 0x13bc03f877d03ba 0x254c6df832283bb 0x83609581008413) (w 0x70a107c08d01f9 0x1b4413b81f1007e 0x7c62da85b30df6 0x54c0b5c16b01f9)))))))) (q (q (q (q (q (q (q (w 0x85e0a986628423 0xf0c201839f0be1 0x12942734219877a 0x2ab4546809c8437) (w 0x87e38c868c813b 0x74614581d10d25 0x1c2c20185ab0bc9 0x9ac09084408447)) (q (w 0x464013811d0236 0x17c40268367078a 0x88c1de83d507ba 0x207c59382b303a2) (w 0x21ac34a87b11732 0x15bc56d886710d2 0xc433684e30036 0x14c43878069010e))) (q (q (w 0x46e38a80828233 0x3ec04141198232 0xec38780690e2a 0x466030832b0232) (w 0x2ca40e8c7190105 0x1a9c52f88771732 0xbcc66642258cda 0x8b65568a730457)) (q (w 0x148c2fa844f0435 0x23242b4857302ce 0x8be03080690136 0x5c422981610495) (w 0x121c4338a5f1552 0x52c1b383c510e6 0x37c2f8840f071a 0xb0414584030432)))) (q (q (q (w 0x586336826900ca 0x30407fc25b01fd 0x12a400781b10a2e 0x36a43498229093e) (w 0xec0d4821b02c2 0x1c64034809b045e 0x67c29a821f0c96 0x3fe07f800e82c3)) (q (w 0x22401d80b50459 0xb1c33687b90192 0x87e03080750062 0x22439d80b51995) (w 0x2fdc352812f0332 0x1f7442388731652 0x19b41058225043e 0x58404184e301ea))) (q (q (w 0x1d401881190312 0x1bc030832b0006 0x1d4001832b02c2 0x58608c81890062) (w 0x17d407e84c30435 0x13bc50881670ad2 0x67c36a803b016a 0x37c201421f8a6a)) (q (w 0x3c2f88387057e 0x21a4114814b0dda 0x18645088a2f0ad2 0x7fc060422d8daa) (w 0x7e438082e3077a 0x145c00785ab057e 0x14d40cf82290bea 0x152c1b340c18352))))) (q (q (q (q (w 0x86406f87010be2 0x12ac0aa8d850582 0x107c06088bd1b52 0x87c0d4821b045a) (w 0x21cc037819f0a6a 0x1a4346809b013a 0x19b403a80030656 0x1b5408c81890062)) (q (w 0x10145a340c182c2 0x29ac30c86530946 0x71c0e787b11076 0x3cc4248847108a) (w 0x1e4097864f1652 0x58436a80310cda 0x1d408c8189044a 0x30438c808309c6))) (q (q (w 0x1f4c39d40f380c2 0x2ebc22f84470086 0x1a7c352882b0fc6 0x2d427889390c32) (w 0x138c07980890076 0x1b5406087190106 0x19b4001820b02c2 0x4640c4806101ea)) (q (w 0x3ce2e086ac8183 0x24654680910c3d 0x46643a88730f62 0xc2048caad0121) (w 0x3040b0c075040e 0x7fe40586bc8183 0x4742a582df0e95 0x4760b881b70886)))) (q (q (q (w 0x5c630486b3042d 0x2a660485810151 0x297c5fb84bf0df9 0x85e35384be840f) (w 0x39210ccd9d00d1 0x107c05a80af0a76 0xe4c139846705f6 0x1e6c15c804f04d2)) (q (w 0x2e6403881990d96 0xf241e587b10f42 0x1bac39b886710d2 0x86426c84df0cf6) (w 0x1fc0b080030416 0x18403a8031058e 0x13e037818900d2 0x2d437e853b1821))) (q (q (w 0x73c43082a314d6 0x1a433d83930536 0x70c1e5803e80e3 0x21845358a5f0dfe) (w 0x1bfa01fc6ed17ca 0x39652f86fd0622 0x14ec014880b0be9 0x46404e80b50192)) (q (w 0x48c2f880e510e6 0x1c401f8395071a 0x1fc26a84d909be 0x1a433d856900c2) (w 0xc3c04f821c807f 0x1bfc056812d0a8a 0x10b436a85ff0dfa 0x2745358ccd00ba)))))) (q (q (q (q (q (w 0x21145cc87b10122 0xe4c1ca8849108e 0x1cc436482f105de 0x82c04d867b007e) (w 0xb1c03f80c10006 0x1a403080750062 0x1bc0cf85db0312 0x7fa01fc04f02c2)) (q (w 0x219a027c5350052 0xd9c4398487023a 0xf0c207838d0296 0x14d4079804f0be2) (w 0x1a9c35280270cf6 0x176c01f812f0d3e 0x3040b0818900de 0x1d401882c700fe))) (q (q (w 0x105c0ce403f80d2 0x19e402683bb1a6e 0xacc1de85310446 0x324459383c50076) (w 0x20c11f84e30ade 0x1c5409b86090cca 0x103c4238819010e 0x210c43387fd00c2)) (q (w 0xc42f880690cf6 0x348c27b83be809b 0x108c1b083670782 0x339c34d88b1038e) (w 0x1e406487bf1832 0xc1958695009a 0x1fc060816100ea 0x1841c6803f010e)))) (q (q (q (w 0x21843db88670f62 0x17c4034867b1086 0x2b6c08d404d8062 0xfc043804d009f) (w 0x136034867b00c2 0x88406583c106cd 0x3640e3842309ee 0x123c2fc8a4f0c9a)) (q (w 0x1ec402680270ba2 0x19ec421886710c2 0x21c030807f00ea 0x103c4238831007e) (w 0x13603480310be2 0x189431181ed0769 0x180c10e405d969e 0x1992038cb4f00ba))) (q (q (w 0x153a048c25d0d72 0x6641a380a902d2 0x1e543cc83890b56 0xae4216876b0e16) (w 0x71c34a869d0d36 0x2b6c5938a1110c2 0x138c2b7801b106a 0x27442387150106)) (q (w 0x82c03c80c919ce 0x184018807f0006 0xfc02683d5010e 0x24204fc0690cf6) (w 0x16ac2ea800b0dba 0x15bc56d86950e16 0x21c03480610106 0xf5433d809f0e2a))))) (q (q (q (q (w 0xfc03480c1009a 0x92a01fc70f0017 0xa3c15c864b0f2e 0x2f4c3688277037e) (w 0x2462e88388809b 0x2442bc80210a15 0xdac1b2814105e2 0x21fc13b804d0076)) (q (w 0x1dcc5cc806d169e 0x21dc0df87fd16ae 0x328c5e9887510e6 0x1fc001820b0786) (w 0x1a7c03a8031058e 0x13603084e3004e 0x1b5455b85b500b9 0x1ff434f8d010a0a))) (q (q (w 0x4e40bd405d96ae 0x1b437b8079037e 0x27e03080270182 0x17b42da80710101) (w 0x207c68080b916c2 0x213c3fe8b5700ba 0x1c6271869f1092 0x84212810b08bd)) (q (w 0x34045a780b90122 0x1ff43ef8b5700ba 0x138c038827710fe 0x7c437f40218d3e) (w 0x8440d887516c2 0xc105856900e2 0x1fc0b080f500ea 0x164271869f0062)))) (q (q (q (w 0x17c41d0809f0076 0x9c38c8083009a 0x62400580610182 0x41c0234021807e) (w 0x1bdc402808d095a 0x176c02c8171012a 0x4bc40a404789f6 0x624030804d80f2)) (q (w 0x2c0608047007e 0x12ec62540478042 0x1bf4103842b0842 0x29ac281854d168e) (w 0x206440b87fd0efa 0x13bc2b58b611036 0x71c004405d8b5e 0xdbc21f831308aa))) (q (q (w 0x2d410b82df0a56 0x25c007885901c6 0x3440ca82510be2 0x1a54331866519a6) (w 0x138c163807f02c2 0x5c4304856909f6 0x19c06082c103a6 0xc0bc88050302)) (q (w 0x1d4030803100ba 0x37c0be82748013 0x142a038c2571a52 0x1ec43fe861509fe) (w 0x281c5e9887510e6 0xbd40e08695016a 0xb1c06080030226 0x13ec27180750062))))))) (q (q (q (q (q (q (w 0xbc41b2400380c2 0x21cc3fe87730a16 0x24503408190ea 0x18240b880710be2) (w 0x1740bc818100ce 0x26060807500c2 0x8fc00480b50101 0x1c42f883c30006)) (q (w 0xb1c060860902e2 0x5e4033856909f6 0x184018805d0302 0x174023804d00ea) (w 0x84005806100ea 0x1e2001c03f0312 0x5ec2d78b9d0112 0x18401f818902c2))) (q (q (w 0x2600580030076 0x22403c81bf0c9d 0x184271807502c2 0xec00480590be2) (w 0x62400580c10006 0x61407f4003807e 0x2345aa810101fa 0xc0e8400982e2)) (q (w 0x4cc1c140038016 0x1c2005c6dd0c1e 0x296a005c00b07de 0x73c30d402189de) (w 0x3443078662807f 0x3c0988aa6808f 0xe6c0b8802901be 0x3f40c28bb68053)))) (q (q (q (w 0x794185404d8202 0xf3421d4081955e 0xb5c18483050696 0x29e45b0408d8736) (w 0x2462b4817b0b5e 0x1fa430483a10011 0x18e03280630022 0x25603a81e70be1)) (q (w 0x8f204fc5b1036d 0x19a054c045003e 0x6340b540a18142 0x3062508116815b) (w 0x11340d084cb0a45 0x28642dc40cb8362 0x38e07080fc81b3 0x39628e80bb0201))) (q (q (w 0x14c440980bb0a39 0x38e071819b01fa 0x149422681df1a31 0x2ec0f240f38a46) (w 0xef434a816e8177 0x2c8a07ec7010dfa 0x15c40c940ff8cfa 0x94176861c820f)) (q (w 0x5e41074025859a 0x66c0c080668217 0x16ac08541138216 0x27e2d6809e822f) (w 0x80202dc29500b5 0x4665a384a30b56 0x141c23380b306b9 0x16bc0bd80e28167))))) (q (q (q (q (w 0x2ec28c411d8b56 0x113402840bb8a2a 0x182446d86df026f 0x9f406f886e8273) (w 0x83406881530cba 0x5061d086f70022 0x95c16081d30015 0x6040bc87e900ce)) (q (w 0x2042005c1410742 0x5d432e865707ee 0x294089810102ca 0x1072052c68b0156) (w 0x1bda055c0d1024e 0x2ac2e3410186ae 0x30c2048ca10dbe 0x36d40a840ab8c12))) (q (q (w 0x30e16b8a09149a 0x293421d83f30b3d 0x6040bc806704ae 0x44e1d082d70282) (w 0x30e1d08bef0185 0x1a641de82051481 0x15ac26e41278356 0x7444e415189de)) (q (w 0x19a0b0c6090dbe 0x1640b8817900e2 0x1b2038c7e90c12 0x2a744dd4165919e) (w 0x134c08541699582 0x1fa4033860f0cc6 0x4c40958133001e 0x2934437825d00d6)))) (q (q (q (w 0xf3c42d82dd17de 0x10fc0b4406b8742 0x3ac51b87e10a56 0x4ae1e7886e8217) (w 0xf341f780d90211 0x254c16140d98c12 0xb5406c87d101ba 0x5ec00840dd866e)) (q (w 0x39a084c3b1019e 0x241a06cc0d90fa2 0x342073c1bb035e 0x183c03286690346) (w 0x2fe1e680bf03b6 0x1b2098c2a10585 0x6040384169810a 0x1f4410440718282))) (q (q (w 0x6430481f282d7 0x23620b7c01d00da 0x1b7c17380a50d6a 0x1bdc00881750a3e) (w 0x1824031880501c6 0x5ec005806d0176 0x414287805080c7 0x1042d085a3089a)) (q (w 0xa0c5fc84090dbe 0xe22020c3b10696 0x36406e405184e6 0xbe2052c33705aa) (w 0xb7c09180b1039e 0x1e0c10b8b288163 0x21d443b8b5b1732 0x14c1cc40bb840e)))))) (q (q (q (q (q (w 0x1f0416f80b10bbe 0x44336813b0176 0x1ba41af83a100b2 0xb1c0c4808300fe) (w 0xb7c1fa80ba80a7 0x10e424280db06ba 0x1df43dc80530be2 0x16bc163807f1562)) (q (w 0x7ca029c1890106 0xef42f883a1026a 0x1c0460b818f0d2a 0x206443985eb0dfa) (w 0xfc09040b18c12 0x44336813b0176 0x62404183a100b2 0x9e40394011858e))) (q (q (w 0x151c17b82f9027e 0x207c2f585e301ee 0x17c460b843910f2 0x13dc27a80ff0022) (w 0xb1c03f80530daa 0x62404185af09c6 0x463be8ab1155a 0x205c2f88a6b01f9)) (q (w 0x1bcc37a8b610786 0x2c400885690122 0x18403184e30b5e 0xac0c480830062) (w 0x2240b480750006 0x174030401180da 0x315c2be80b2807f 0x14e5568a730f72)))) (q (q (q (w 0x1eac3ee8873092d 0xc1c1fa861880b3 0x6940298cc10daa 0x17c402c8aad1562) (w 0x184051805d0016 0xec0c4808300fe 0xc43048075058e 0x82029c0030022)) (q (w 0xc1c0c340218b5e 0x1d2c5cc8c451982 0x21dc0f587b10f42 0xf0c6518aab10ea) (w 0x17e4010800b0be2 0x1a7c163808300fe 0x1d40298189004e 0x4401d80310006))) (q (q (w 0x17c408a885a8017 0x15ac0108c5f03fa 0x17e434f85af09de 0x1fe45298aba8043) (w 0x15a44ed8bb303c2 0x19b419f810119ba 0x18400f80451272 0x21401385f90d3e)) (q (w 0x2dc04181890016 0x4401d80310056 0x330415386fe80a7 0x19fc08587a310ee) (w 0x24e401c81750cfa 0x14c07580610026 0x17c42fc869f00fe 0x214013802100d6))))) (q (q (q (q (w 0xc404180110076 0xf201cc1890016 0x5d439f852b0086 0x18400987b509c6) (w 0x14c07a80eb066a 0x8403585f10072 0x82c04180310bf2 0x1a7c18680110076)) (q (w 0x6240058085004e 0x20c01f80708017 0x24c0b7803b00ea 0x2aea008c1890016) (w 0x9c0f485f91a5a 0xb1c0b7803b0022 0x62400180750126 0xc4005808f039a))) (q (q (w 0x2c0b280928023 0x1fe43a740138022 0xd0403581510056 0xc404983a105ba) (w 0x44009803b0312 0x182005c00b0106 0x4745ce401196c2 0x2c03c808300c2)) (q (w 0x205403040138312 0x1e404180130076 0x1c3c0c4800b025e 0x2aa010c7190027) (w 0x1c3c0c4806100ba 0xec38c80830042 0x4f201cc08500ea 0x1740fd82c103b2)))) (q (q (q (w 0xec437b834b00ea 0x2b2c27781fa807b 0x1bdc01e82d50672 0x18400f89390cda) (w 0x1c3c0c4869f0696 0xe401385f90762 0x8438c80830076 0x2e4c0428040803f)) (q (w 0x7e010801f00da 0x20c01d893900c1 0x62409781bf0e32 0x8600f80c90e1e) (w 0x128a01ccb9d00c1 0x3a442384611076 0x20c03080391652 0x1e409780210073))) (q (q (w 0x1c640c4801f037e 0x346c520401f8e1e 0x2c097807904e2 0x24c16e812b047e) (w 0x62400f808f0062 0x1dc66e8ac88017 0xec4052806d01ce 0xb5400f808b066e)) (q (w 0x4c45d040218016 0x2cd437f83bd029a 0x8409781bf0192 0x2c1d8808b0382) (w 0x2e387801f0312 0x10c441d8af903b9 0x84c16b8873056e 0x16bc04a8b471ae2))))))))) (q (q (q (q (q (q (q (w 0xec4005856b09de 0x20c00f808f0026 0x346c09340218076 0x2a6a01ecb350c36) (w 0xc0c1848db507e6 0xb5c01e81c10d1e 0x71401b403d8762 0x21cc59a8cc71126)) (q (w 0x249c26d84e110ea 0x17c41e1864f1952 0x4bc010803d01aa 0x1d403f80130312) (w 0x20c00f808f0016 0x32403c81bf0076 0xef463240218e1e 0xd3423180c30efa))) (q (q (w 0xb5c0468af3022a 0x6242d7803b0ad6 0x5443fc8a350e1e 0xec041856b09de) (w 0x841d8870f0312 0x2bca01bc01305ae 0xd3434781d7017e 0x44c37981fb0302)) (q (w 0x7c16b80370282 0x58201bc0210026 0x18dc651403d803e 0x1b5401e80270d3e) (w 0x62400f808f00ea 0x1a7c542403f8e1e 0x10401e80268083 0xdc06a85f1007e)))) (q (q (q (w 0x4c010870f0312 0x7c047800b00ea 0x62434c80388043 0x8438781bf00f2) (w 0x7c0b080bc806f 0x1c3c01b80330016 0x52005c0130042 0x4240bd800101a2)) (q (w 0x2c2d7811701d2 0x1c3c01b80830312 0x638c80130042 0x92005c0d10361) (w 0x6943dc829b14ca 0x4e5568a73151a 0x561c981cf0f59 0xe542c280b901f1))) (q (q (w 0x862c1829e803f 0x1600082c90009 0x233c0478a3f00f1 0x960008069028e) (w 0x29cc00981b30165 0x299455684bd1562 0x2a3414c867b0dd6 0x1a401d803100fe)) (q (w 0x20e43ea40138002 0xdf44118079047e 0xf3c16e8025119e 0x52c37685f1070e) (w 0xce00080690cf6 0xaa012c7b10049 0x31405780b70286 0x19ec0198867004a))))) (q (q (q (q (w 0x9600080690062 0x6dc10b84b7177d 0xa6c14c8122806f 0xe4c0e785dc8073) (w 0x484279804a807b 0x1ec43fe803d0246 0x7c01b803910ce 0x1d4163831514be)) (q (w 0x19ec018807f004a 0x21cc000818900d2 0xec00987ab108e 0x32400288508027) (w 0x4e38a8012800b 0xec03080b50455 0x1b5405a8618803f 0x219c3d887fd003e))) (q (q (w 0x1a433d80310066 0x1c5400081890006 0x3ec03040138026 0x1a401d80130106) (w 0x221c01d40138002 0x9040008069010e 0x219c3d887fd1546 0x19ec0188a110dd6)) (q (w 0x21c2b980270bf2 0x26c00080690076 0x1c02009c0010026 0x1ea453583c31506) (w 0x3b412f8c58803f 0x9f4405800f0a4a 0x3ca012c2270206 0x18241bc81390bde)))) (q (q (q (w 0xce00080850026 0x1a1c37682790c35 0xfe00080688073 0x26a020c00100dd) (w 0x41bc40438002 0xf4412e88028003 0x8a025c1f90d6a 0x8e27180ff0846)) (q (w 0x2d5c247864b00c2 0x31a4551864d16d2 0x2e64430876b0bf2 0x6c43387b110d2) (w 0x21c01f856f0cf6 0xbc02f40538106 0x19340e3805300f2 0x1fc27d8c691546))) (q (q (w 0x21a441e8b990f62 0x219c01e88610ed6 0x19ec04180870036 0x57c357402f807e) (w 0x15bc15c8795107e 0x2ca414a886b103e 0x21a45cc867b164e 0x9f400640538036)) (q (w 0x642f8838702da 0x82c4738a3d003a 0x1be401a806100a6 0x21c00d8867007a) (w 0x9c325803f0cf6 0xc4020802f0106 0x1a7415c400d8026 0x1e540308b29164e)))))) (q (q (q (q (q (w 0x13dc27a81c70392 0x1e400282710f7e 0x1ec4430807f001a 0x219c01e88691732) (w 0x20c02080870036 0x1601f80310cf6 0x2ca459382950045 0x21a45cc856f1422)) (q (w 0x1ec430d88610ed6 0x3633d801b10ce 0x6d200cc67b007d 0x14b40aa816701c2) (w 0x218400f80748047 0x17c4049814b010a 0x7e0c48031007e 0x202c291862f0065))) (q (q (w 0x6a4296804b004a 0x78c0d640258026 0x186c18c882d068e 0x89a017c2c7039a) (w 0xbc1ae8097003a 0x43c0968793049a 0x14b42ba8577028a 0xbe1af80230c96)) (q (w 0x1db40918489023d 0xbe418a86d5006e 0x29ac3b5861b195e 0x1ec43d08b5b1732) (w 0x1bac433886910c2 0xb1c094802f072a 0xe1c5f788cf00ea 0x9404781cd0f5a)))) (q (q (q (w 0x8c00f835f01be 0x6400a80430352 0x624018803f00fe 0x7e00980050a5a) (w 0x48c0e683950f59 0x1843ca8ceb0386 0x5dc14983110332 0x6ac3658bbf096a)) (q (w 0x211c439812f168e 0x6fc03c801502ba 0x1fc00984fb003e 0x142ed8031007e) (w 0xf3c5b640158312 0x8e41c8118803f 0x960c1818b00cd 0x1bac32885690401))) (q (q (w 0xc2017ca8d1076 0x7dc009403383ea 0x3a01bc3db19ae 0x1201ec1730422) (w 0x2c9a002c0150e2a 0xdc03080a90566 0x19ec00280030656 0x53c0e6808f0382)) (q (w 0xc4043803f004e 0x17e433d809d108e 0x10c01380050062 0x24a00ac083007e) (w 0x1400180990682 0x4bc6e24037802a 0x23c0a380850be2 0x18427180370066))))) (q (q (q (q (w 0x20c00280030062 0x62401f867b002a 0x1401a80028067 0x10a00ac0150066) (w 0x1482019c0150e2a 0xc9c207852310e6 0x31c10185f1089a 0x82400786dd05ba)) (q (w 0x14b40d485c50fa2 0xcac018803f0026 0x140018033002a 0xe00a87150312) (w 0x2dac050400585d2 0x4e00181d903aa 0x5600180d10101 0x22018c123013d))) (q (q (w 0x2630480650316 0x132019c62d0005 0x171c0688015075e 0x7e462140158006) (w 0x1140608229001e 0x6a41a58c4d0a2a 0xc29681b90026 0x5c2cd80ca801f)) (q (w 0xc69d852d0a2a 0x14ac1ec88a08027 0xcdc16a83251502 0xb540b540178006) (w 0x2c01940358006 0x60c00a400b887a 0x1824004807d020a 0x33400ac00300ae)))) (q (q (q (w 0x35c00140338006 0x34f409b80a6806f 0x3c5b5859b075a 0x3e00180370a5a) (w 0x59c005815b041d 0xde0d480348017 0x106359815310bd 0x2b5c07785690159)) (q (w 0xb5400e8017037a 0x12e00180350b82 0xa026c34b0005 0xb5c00140538736) (w 0x17616a800280b3 0xa02fc2ff0005 0xcdc0014063819e 0x1a6563800280cb))) (q (q (w 0xa035cbab0005 0x8d4001406d94ee 0x16002836880df 0xa038c1110005) (w 0x15c001407380fa 0x1de44e800280af 0xa03ec1250005 0x1afc0014081814e)) (q (w 0x22e69d80028113 0xa03dc07b0005 0x434001408d8992 0xa601480028123) (w 0x1b7a001c0d30005 0x94072409380b2 0xf2c380402580e2 0x97404440718b6e))))))) (q (q (q (q (q (q (w 0xf3403e408987a2 0x9200fc053003e 0xc045860b0266 0xa2012c0590126) (w 0x1ec046407d80ae 0x1d7a03dc60900b2 0x10406f40038006 0xa401e815702c6)) (q (w 0xa6304808900b2 0x21a41de883d1819 0xec2bd8b210e6e 0x249201ec03f00b2) (w 0x4c00186df0b36 0x1c2c2d580108007 0x21c2b780f10d6e 0x6c435881f007e))) (q (q (w 0x1c5404183db00d2 0x4601f8043010e 0x2e64247800d00c1 0x6c433886916ae) (w 0x192c04387150106 0x10c01f85f90cf6 0xc2006c0270416 0x138c216817f020e)) (q (w 0x1ac247802b00c2 0x2d5c5cc8c69103e 0x21a4435803b083e 0x1c50881cb10ce) (w 0x20c2b7814f0036 0x1d404780870e2a 0xfc03f85f90cf6 0x9c008800d0086)))) (q (q (q (w 0x21c0278060800f 0x1c03c86970cf6 0x1e01f8043004e 0xfc01d80b511ed) (w 0x463108006801b 0xb0403786310479 0x204033805f008e 0x114004806300e6)) (q (w 0x1340198057002a 0x2c0414009800e 0xfc030803b01f6 0x1f4004c009000e) (w 0xa4041400b800e 0xec003803f01f6 0x2603080090016 0x6a005c085000d))) (q (q (w 0x20a009c03f032e 0x1d40268013001e 0x17c400481890016 0x2324030400b800e) (w 0x13bc2b9803f0076 0x24005800f8076 0x26003807b007e 0x2c9c0af819100b5)) (q (w 0xac5cc881f0bda 0x15bc035886910d6 0x20c00d84e315b6 0x21c37c80190c96) (w 0x1ac4304800100c2 0x1c01f80110012 0x21c00780090e2a 0x28aa000c03f0012))))) (q (q (q (q (w 0x74003800100ee 0x2603c80018002 0x138c5df806d108d 0x4bc01b808300c2) (w 0xfc032805d0312 0x2e00080070012 0x354c122820b0711 0x211c329804b150e)) (q (w 0x2ab42c2883910d2 0x845088823145e 0x18402480b503de 0x113c00b852301d6) (w 0x62409780350292 0x1fc032803b0192 0x64003803f0012 0x2e2f8800b0002))) (q (q (w 0xdc0418adb00c1 0x1c00c803f00ca 0x1fd42728730801f 0x119421381590722) (w 0x16dc2d782450486 0x91c0f7865311be 0x21a443087b1107a 0x13bc2b98a0f10ce)) (q (w 0xd400784af0076 0x3240c4812f00ca 0x6401f85f10016 0x4004807f000e) (w 0x1c0a3801e8017 0x12c45e9400b8016 0xe4402a87f108d6 0x10342458ae5150e)))) (q (q (q (w 0xd8c39b8927151a 0x4bc65483c310e6 0x32400580750312 0xfc03f80190012) (w 0x942f8400f8002 0x8a009c007001e 0x284443988230ad2 0x18405a802f03de)) (q (w 0xf4041803b02ce 0x62409780c90026 0x2400785f100a6 0x3e0008019007e) (w 0xd8c39b8547124d 0x6240978ca90786 0x324007800b00ea 0x400c803f0012))) (q (q (w 0x297439080388027 0x2b942bb8575000a 0x3c0c4812f1616 0x1fc01f80130192) (w 0xb2002c0090002 0x1bfc0d384d904d6 0x2efc6a98a4100e2 0x2e6441e8a6b0f7e)) (q (w 0x219c43488610f62 0x6240978061000a 0x4c007800b00ea 0x16000803f0012) (w 0x6c08d400b810e 0x3e01f800b000a 0x854593810700a1 0x1c54458808309c6)))))) (q (q (q (w 0x107c035802b00c2 0x1a6c06487bf1832 0x2e6443387b10d3a 0x3c435881f10d2) (w 0xfc00c800b00fe 0x400280090022 0x170c0488002801f 0x182001c0830a5a)) (q (w 0x2b5c43387b103de 0x24007803b0ae6 0x32004c00b007e 0x3240308adb0006) (w 0x400380050012 0xc803f0016 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h50 h52 h56 h58 h59 h61 h64 h96 h100 h105 h107 h114 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475463 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3713,(R u1 Z9 1),(R u1 Z9 1)⟩,Z939,(R u128 (R u96 Z1633 96) 128),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z312 71),Z3898,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1093 70),(R Z1901 u69 69),(R u56 Z2767 56)⟩,⟨⟨Z554,Z3979,Z554,Z554⟩,Z1312,Z2135,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z723 71),Z4063,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1478 u125 125),Z2345,Z3501⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3763,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z976 u52 52),Z1695,Z2594⟩,⟨⟨(R u65 Z396 65),(R Z3916 u100 100),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1142 71),(R u70 Z1944 70),(R u56 Z2812 56)⟩,⟨⟨(R Z602 u5 5),Z3999,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1370 u123 123),(R u107 Z2214 107),Z3318⟩,⟨⟨Z787,(R Z4087 u60 60),Z787,Z787⟩,(R u96 Z1511 96),Z2372,Z3566⟩⟩,⟨⟨⟨Z161,Z3823,Z161,Z161⟩,Z1009,Z1749,(R Z2646 u123 123)⟩,⟨⟨Z451,Z3938,Z451,Z451⟩,(R u96 Z1200 96),(R u7 Z1978 7),(R Z2854 u120 120)⟩,⟨⟨(R u6 Z641 6),(R Z4020 u100 100),(R u6 Z641 6),(R u6 Z641 6)⟩,(R u96 Z1407 96),(R Z2275 u100 100),Z3372⟩,⟨⟨Z845,Z4121,Z845,Z845⟩,Z1546,(R u107 Z2413 107),Z3599⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3873,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1051 u69 69),Z1852,Z2745⟩,⟨⟨(R Z500 u43 43),Z3957,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u121 Z1258 121),(R u56 Z2025 56),(R u128 Z3095 128)⟩,⟨⟨(R u70 Z677 70),Z4042,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1431,(R (R Z2325 u105 105) u125 125),Z3425⟩,⟨⟨Z898,Z4157,Z898,Z898⟩,Z1571,Z2450,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R u65 Z21 65),(R u65 Z21 65)⟩,Z950,(R u1 Z1647 1),(R u121 Z2525 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3902,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1102 70),(R u6 Z1912 6),Z2787⟩,⟨⟨Z574,Z3983,Z574,Z574⟩,(R Z1320 u122 122),(R Z2142 u58 58),(R u128 Z3247 128)⟩,⟨⟨(R u71 Z730 71),Z4069,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1486,Z2354,Z3514⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3780,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z984,(R u50 Z1701 50),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u65 Z408 65),Z3922,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1152 71),(R u70 Z1950 70),Z2817⟩,⟨⟨Z613,Z4005,Z613,Z613⟩,(R Z1374 u123 123),(R (R u107 Z2221 107) u123 123),Z3323⟩,⟨⟨(R u1 Z800 1),(R Z4104 u100 100),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1516,Z2381,Z3572⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3828,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1025 u5 5),(R u107 Z1783 107),(R (R (R Z2699 u100 100) u114 114) u120 120)⟩,⟨⟨Z459,Z3942,Z459,Z459⟩,(R u57 Z1223 57),(R u71 Z1997 71),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u6 Z650 6),Z4026,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1411,Z2287,Z3378⟩,⟨⟨Z856,Z4135,Z856,Z856⟩,Z1552,Z2418,Z3620⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3877,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1057,Z1869,(R Z2751 u125 125)⟩,⟨⟨(R u107 Z507 107),Z3963,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1269,(R Z2061 u120 120),Z3158⟩,⟨⟨(R u7 Z688 7),Z4047,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1453 u61 61),Z2329,Z3437⟩,⟨⟨Z907,(R Z4165 u60 60),Z907,Z907⟩,Z1576,(R Z2459 u64 64),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3749,(R u65 Z26 65),(R u65 Z26 65)⟩,Z956,(R u65 Z1670 65),(R u121 Z2532 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3906,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1116 7),(R u6 Z1921 6),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨Z578,Z3987,Z578,Z578⟩,Z1333,Z2158,(R u128 Z3296 128)⟩,⟨⟨Z746,Z4075,Z746,Z746⟩,Z1491,Z2360,Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3786,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z990,(R u50 Z1710 50),Z2627⟩,⟨⟨Z424,Z3928,Z424,Z424⟩,Z1158,(R u7 Z1962 7),Z2843⟩,⟨⟨Z622,Z4011,Z622,Z622⟩,Z1383,(R u107 Z2253 107),Z3333⟩,⟨⟨(R u65 Z824 65),(R (R Z4110 u60 60) u100 100),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1520 96),Z2386,Z3579⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3833,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1034,(R Z1795 u100 100),(R Z2721 u61 61)⟩,⟨⟨Z468,Z3946,Z468,Z468⟩,(R u57 Z1232 57),(R u71 Z2003 71),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u70 Z661 70),Z4031,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1415,(R Z2300 u61 61),Z3385⟩,⟨⟨Z866,Z4141,Z866,Z866⟩,(R u96 Z1562 96),Z2422,Z3641⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3881,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1067 6),Z1883,(R u56 Z2755 56)⟩,⟨⟨(R u107 Z519 107),Z3969,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1281,(R u57 Z2072 57),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u7 Z701 7),Z4052,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1460,Z2333,Z3446⟩,⟨Z924,(R u128 (R u96 Z1617 96) 128),(R u128 Z2467 128),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3759,(R u65 Z33 65),(R u65 Z33 65)⟩,Z965,(R u65 Z1682 65),(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨(R u1 Z370 1),Z3910,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1126 7),(R u70 Z1935 70),(R u56 Z2808 56)⟩,⟨⟨Z590,Z3993,Z590,Z590⟩,(R Z1348 u59 59),(R (R Z2166 u105 105) u122 122),(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨(R u96 Z771 96),Z4081,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1505 u32 32),Z2365,Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3801,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1001,(R (R Z1743 u100 100) u114 114),(R Z2641 u123 123)⟩,⟨⟨Z440,(R Z3934 u60 60),Z440,Z440⟩,(R Z1184 u32 32),(R u7 Z1973 7),Z2847⟩,⟨⟨(R Z632 u69 69),Z4015,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1403,Z2261,Z3341⟩,⟨⟨(R u65 Z832 65),Z4115,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1526,(R Z2404 u43 43),Z3591⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3854,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1041,(R Z1822 u52 52),Z2730⟩,⟨⟨Z474,Z3950,Z474,Z474⟩,(R u121 Z1251 121),(R u56 Z2017 56),(R u57 Z2928 57)⟩,⟨⟨(R u70 Z670 70),(R Z4036 u100 100),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1419 96),Z2306,Z3407⟩,⟨⟨Z882,Z4146,Z882,Z882⟩,(R u96 Z1566 96),Z2432,Z3651⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3885,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1074 6),Z1890,Z2761⟩,⟨⟨(R Z550 u44 44),Z3975,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1293 u58 58),(R Z2086 u43 43),Z3211⟩,⟨⟨(R u71 Z714 71),Z4058,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1468,Z2340,Z3471⟩,⟨Z931,(R u128 (R u96 Z1626 96) 128),(R u57 (R u50 Z2490 50) 57),Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3715,(R u1 Z11 1),(R u1 Z11 1)⟩,Z942,(R u96 Z1634 96),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z313 71),Z3899,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1095 70),(R Z1902 u69 69),(R u56 Z2768 56)⟩,⟨⟨Z556,Z3980,Z556,Z556⟩,(R Z1317 u122 122),(R (R Z2138 u44 44) u58 58),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z726 71),(R Z4065 u100 100),(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1479 u125 125),Z2346,Z3509⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3775,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z977 u52 52),(R u50 Z1696 50),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u65 Z399 65),Z3917,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1146 71),(R u70 Z1946 70),(R u56 Z2813 56)⟩,⟨⟨Z609,Z4000,Z609,Z609⟩,(R Z1371 u123 123),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3319⟩,⟨⟨Z792,Z4088,Z792,Z792⟩,Z1512,Z2374,Z3568⟩⟩,⟨⟨⟨Z162,Z3825,Z162,Z162⟩,Z1013,Z1752,Z2682⟩,⟨⟨Z453,Z3939,Z453,Z453⟩,(R Z1212 u120 120),(R u71 Z1988 71),(R Z2856 u120 120)⟩,⟨⟨(R u6 Z642 6),Z4021,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1408 96),Z2276,Z3373⟩,⟨⟨Z847,Z4122,Z847,Z847⟩,Z1547,(R u107 Z2414 107),Z3602⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3874,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1053 u69 69),Z1858,(R Z2747 u125 125)⟩,⟨⟨Z501,Z3958,Z501,Z501⟩,(R u121 Z1260 121),(R u56 Z2028 56),(R u128 Z3096 128)⟩,⟨⟨(R u70 Z679 70),Z4043,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1433,(R Z2326 u125 125),Z3427⟩,⟨⟨Z900,(R Z4159 u60 60),Z900,Z900⟩,Z1572,(R (R Z2456 u44 44) u64 64),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,Z951,(R u1 Z1650 1),(R u121 Z2528 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3903,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1103 70),(R u6 Z1914 6),Z2788⟩,⟨⟨Z575,Z3984,Z575,Z575⟩,(R Z1321 u122 122),(R (R Z2143 u44 44) u58 58),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z732 71),Z4071,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,Z2356,Z3515⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3782,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z986,Z1704,Z2623⟩,⟨⟨(R u65 Z411 65),Z3923,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1153 71),(R u70 Z1951 70),Z2818⟩,⟨⟨Z616,Z4006,Z616,Z616⟩,Z1375,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3327⟩,⟨⟨(R u1 Z811 1),(R Z4105 u100 100),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1517,Z2382,Z3574⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3829,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1027 u5 5),Z1784,Z2700⟩,⟨⟨Z460,Z3943,Z460,Z460⟩,(R u57 Z1225 57),(R u71 Z1999 71),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u6 Z651 6),Z4027,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1412 96),Z2289,Z3380⟩,⟨⟨(R u50 Z858 50),(R Z4137 u60 60),(R u50 Z858 50),(R u50 Z858 50)⟩,Z1553,(R u107 Z2419 107),Z3632⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3878,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1060 6),(R Z1874 u5 5),(R Z2752 u125 125)⟩,⟨⟨(R u107 Z510 107),Z3964,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1274,(R (R Z2062 u100 100) u120 120),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z691 7),Z4048,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1454 u61 61),Z2330,Z3439⟩,⟨⟨Z913,(R Z4166 u60 60),Z913,Z913⟩,Z1578,(R (R Z2460 u44 44) u64 64),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3754,(R u65 Z27 65),(R u65 Z27 65)⟩,Z959,(R u65 Z1673 65),(R Z2537 u114 114)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3907,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1118 7),(R u6 Z1923 6),(R (R Z2805 u114 114) u120 120)⟩,⟨⟨Z579,Z3988,Z579,Z579⟩,(R Z1344 u59 59),Z2161,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨Z752,Z4076,Z752,Z752⟩,Z1499,Z2361,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3787,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z993,Z1715,Z2630⟩,⟨⟨Z431,Z3929,Z431,Z431⟩,Z1163,(R u7 Z1965 7),Z2844⟩,⟨⟨Z625,Z4012,Z625,Z625⟩,Z1389,(R u107 Z2255 107),Z3335⟩,⟨⟨(R u65 Z826 65),(R Z4111 u100 100),(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 Z1522 96),Z2390,Z3581⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3835,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1035,Z1800,(R Z2722 u61 61)⟩,⟨⟨Z469,Z3947,Z469,Z469⟩,(R u57 Z1234 57),(R u71 Z2004 71),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u70 Z664 70),Z4032,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1416,(R Z2301 u61 61),Z3386⟩,⟨⟨Z872,Z4142,Z872,Z872⟩,(R u96 Z1563 96),Z2424,Z3642⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3882,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1069 6),Z1884,(R u56 Z2756 56)⟩,⟨⟨Z521,Z3970,Z521,Z521⟩,Z1283,(R u57 Z2074 57),(R u128 Z3198 128)⟩,⟨⟨(R u7 Z703 7),Z4054,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1462,Z2335,Z3454⟩,⟨Z926,(R u128 (R u96 Z1620 96) 128),(R u128 Z2477 128),Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3760,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z973 u52 52),(R u65 Z1685 65),(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨(R u1 Z373 1),Z3911,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1127 7),(R u70 Z1938 70),(R u56 Z2809 56)⟩,⟨⟨Z596,Z3994,Z596,Z596⟩,Z1356,(R (R Z2167 u105 105) u122 122),(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨(R u96 Z775 96),Z4082,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1508 96),Z2366,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3803,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1002,(R Z1744 u114 114),(R Z2642 u123 123)⟩,⟨⟨Z443,Z3935,Z443,Z443⟩,Z1190,(R u7 Z1974 7),Z2849⟩,⟨⟨Z633,Z4016,Z633,Z633⟩,Z1404,Z2262,Z3351⟩,⟨⟨(R u65 Z834 65),Z4117,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1532,(R u107 Z2409 107),Z3593⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3861,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1043,(R (R Z1823 u44 44) u52 52),Z2733⟩,⟨⟨Z477,Z3951,Z477,Z477⟩,(R u121 Z1252 121),(R u56 Z2019 56),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u70 Z673 70),Z4037,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1420 96),Z2311,Z3415⟩,⟨⟨(R Z894 u114 114),Z4153,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u96 Z1567 96),Z2435,Z3652⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3886,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1086 70),Z1892,(R u56 (R u50 Z2764 50) 56)⟩,⟨⟨(R Z551 u44 44),Z3976,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1294 u58 58),Z2117,Z3231⟩,⟨⟨(R u71 Z717 71),(R Z4060 u60 60),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1471,Z2341,Z3472⟩,⟨Z933,(R u128 (R u96 Z1628 96) 128),(R u57 (R u50 Z2493 50) 57),Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R u1 Z15 1),(R u1 Z15 1)⟩,Z945,Z1640,(R u57 Z2505 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3900,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1099 70),Z1905,(R u50 Z2770 50)⟩,⟨⟨Z563,Z3981,Z563,Z563⟩,(R Z1318 u122 122),(R (R Z2140 u44 44) u58 58),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u71 Z727 71),Z4066,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1480 u125 125),Z2348,Z3510⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3776,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z978,Z1698,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u65 Z402 65),Z3918,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1148 71),(R u70 Z1947 70),(R u56 Z2814 56)⟩,⟨⟨Z610,Z4003,Z610,Z610⟩,(R Z1372 u123 123),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3320⟩,⟨⟨(R u1 Z795 1),Z4089,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1513,Z2377,Z3569⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3826,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1019,(R Z1768 u43 43),(R (R (R Z2694 u100 100) u114 114) u120 120)⟩,⟨⟨Z454,Z3940,Z454,Z454⟩,Z1216,(R u71 Z1991 71),(R Z2857 u120 120)⟩,⟨⟨(R u6 Z644 6),Z4023,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1409,Z2280,Z3375⟩,⟨⟨(R u50 Z849 50),Z4132,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1549,(R u107 Z2415 107),Z3610⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3875,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1055 u69 69),Z1860,(R Z2748 u125 125)⟩,⟨⟨(R u107 Z504 107),Z3961,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u121 Z1261 121),Z2033,(R u128 Z3097 128)⟩,⟨⟨Z682,(R Z4045 u60 60),Z682,Z682⟩,(R Z1450 u61 61),(R (R Z2327 u105 105) u125 125),Z3433⟩,⟨⟨Z903,Z4160,Z903,Z903⟩,Z1573,(R Z2457 u44 44),Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3743,(R u65 Z23 65),(R u65 Z23 65)⟩,Z952,(R u1 Z1658 1),(R u121 Z2529 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3904,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1105,(R u6 Z1918 6),(R (R Z2800 u114 114) u120 120)⟩,⟨⟨Z576,Z3985,Z576,Z576⟩,Z1322,Z2154,(R u128 Z3291 128)⟩,⟨⟨Z735,Z4072,Z735,Z735⟩,Z1488,Z2357,Z3517⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3783,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z987,(R u50 Z1705 50),Z2624⟩,⟨⟨(R Z417 u105 105),Z3924,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1155 71),Z1952,Z2823⟩,⟨⟨Z618,(R Z4009 u60 60),Z618,Z618⟩,Z1377,(R u107 Z2250 107),Z3328⟩,⟨⟨Z814,(R Z4107 u100 100),Z814,Z814⟩,(R u96 Z1518 96),Z2384,Z3575⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3830,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1028 u5 5),(R u107 Z1786 107),Z2712⟩,⟨⟨Z463,Z3944,Z463,Z463⟩,(R u57 Z1226 57),(R u71 Z2000 71),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R u6 Z653 6),(R Z4029 u60 60),(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1413 96),(R Z2297 u61 61),Z3382⟩,⟨⟨(R u50 Z860 50),Z4138,(R u50 Z860 50),(R u50 Z860 50)⟩,(R Z1558 u32 32),(R u107 Z2420 107),Z3633⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3879,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1063 6),(R Z1875 u5 5),Z2753⟩,⟨⟨(R u107 Z513 107),Z3967,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1277,(R (R Z2063 u100 100) u120 120),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z697 7),Z4049,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1457,Z2331,Z3443⟩,⟨⟨Z916,Z4167,Z916,Z916⟩,Z1579,(R (R Z2461 u44 44) u64 64),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,Z962,(R u65 Z1676 65),(R u50 Z2547 50)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3908,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1120 7),(R u6 Z1924 6),Z2806⟩,⟨⟨Z580,(R Z3991 u100 100),Z580,Z580⟩,(R Z1345 u59 59),(R (R Z2164 u105 105) u122 122),(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R Z760 u32 32),(R Z4078 u100 100),(R Z760 u32 32),(R Z760 u32 32)⟩,Z1500,Z2362,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3789,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z998,Z1724,Z2633⟩,⟨⟨Z433,Z3930,Z433,Z433⟩,(R u56 Z1170 56),(R u7 Z1967 7),Z2845⟩,⟨⟨(R Z627 u69 69),Z4013,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1400 u32 32) u60 60),(R u107 Z2256 107),Z3337⟩,⟨⟨(R u65 Z828 65),(R Z4112 u100 100),(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1523 96),Z2392,Z3586⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3837,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1037,(R (R Z1820 u44 44) u52 52),Z2727⟩,⟨⟨Z472,Z3948,Z472,Z472⟩,(R u121 Z1246 121),Z2011,(R u57 Z2926 57)⟩,⟨⟨(R u70 Z667 70),Z4033,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1417,(R Z2302 u61 61),Z3388⟩,⟨⟨Z873,(R Z4144 u60 60),Z873,Z873⟩,(R u96 Z1564 96),(R u107 Z2425 107),Z3644⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3883,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1071 6),Z1886,(R u50 Z2758 50)⟩,⟨⟨Z527,(R Z3973 u60 60),Z527,Z527⟩,(R Z1291 u58 58),(R u57 Z2081 57),(R u128 Z3200 128)⟩,⟨⟨(R u7 Z704 7),Z4055,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1465,Z2337,Z3469⟩,⟨Z928,(R u128 (R u96 Z1622 96) 128),Z2483,Z3696⟩⟩⟩,⟨⟨⟨⟨Z35,Z3761,Z35,Z35⟩,(R Z974 u52 52),(R Z1687 u105 105),(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨(R u1 Z379 1),Z3912,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1129 7),(R u70 Z1940 70),(R u56 Z2810 56)⟩,⟨⟨Z599,Z3997,Z599,Z599⟩,Z1360,(R (R Z2168 u105 105) u122 122),(R u128 (R Z3311 u120 120) 128)⟩,⟨⟨(R u96 Z777 96),Z4084,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1509 96),Z2367,Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3806,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1003,(R (R Z1745 u100 100) u114 114),(R Z2644 u123 123)⟩,⟨⟨Z446,Z3936,Z446,Z446⟩,(R u96 Z1191 96),(R u7 Z1976 7),Z2850⟩,⟨⟨(R u6 Z635 6),Z4017,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1405,Z2265,Z3352⟩,⟨⟨(R u65 Z835 65),Z4118,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1534,Z2410,Z3596⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3866,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1045,(R (R Z1824 u44 44) u52 52),Z2736⟩,⟨⟨Z480,(R Z3955 u100 100),Z480,Z480⟩,(R u121 Z1255 121),Z2022,(R u121 Z2943 121)⟩,⟨⟨(R u70 Z674 70),Z4039,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1421,Z2317,Z3417⟩,⟨⟨(R Z895 u114 114),(R Z4155 u60 60),(R Z895 u114 114),(R Z895 u114 114)⟩,(R u96 Z1569 96),Z2437,Z3653⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3896,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1089 70),Z1895,(R u56 (R u50 Z2765 50) 56)⟩,⟨⟨(R Z552 u44 44),Z3977,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1295 u58 58),Z2122,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4061,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1476 u125 125),Z2342,Z3486⟩,⟨Z935,(R u128 (R u96 Z1629 96) 128),(R u57 (R u50 Z2496 50) 57),Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3735,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z947,(R u1 Z1644 1),(R u57 Z2506 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3901,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1100 70),(R u6 Z1909 6),(R u50 Z2771 50)⟩,⟨⟨Z566,Z3982,Z566,Z566⟩,(R Z1319 u122 122),(R (R Z2141 u44 44) u58 58),(R u128 Z3246 128)⟩,⟨⟨(R u71 Z729 71),Z4068,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1481,Z2351,Z3512⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3778,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z981,(R u50 Z1699 50),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u65 Z405 65),Z3921,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1150 71),(R u70 Z1949 70),(R u56 Z2815 56)⟩,⟨⟨Z612,Z4004,Z612,Z612⟩,(R Z1373 u123 123),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3321⟩,⟨⟨(R u1 Z798 1),(R Z4102 u100 100),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1514,Z2379,Z3570⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3827,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1022,(R Z1772 u43 43),(R (R (R Z2696 u100 100) u114 114) u120 120)⟩,⟨⟨Z457,Z3941,Z457,Z457⟩,(R u57 Z1220 57),(R u71 Z1993 71),(R u56 Z2862 56)⟩,⟨⟨(R u6 Z648 6),Z4024,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1410,Z2281,Z3376⟩,⟨⟨(R u50 Z854 50),Z4134,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1550,Z2416,Z3613⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3876,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1056 u69 69),Z1866,(R Z2750 u125 125)⟩,⟨⟨Z506,Z3962,Z506,Z506⟩,Z1263,(R (R Z2060 u100 100) u120 120),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z686,Z4046,Z686,Z686⟩,(R Z1451 u61 61),(R (R Z2328 u105 105) u125 125),Z3434⟩,⟨⟨Z905,Z4161,Z905,Z905⟩,Z1575,(R (R Z2458 u44 44) u64 64),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3746,(R u65 Z25 65),(R u65 Z25 65)⟩,Z954,(R u1 Z1659 1),(R u121 Z2531 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3905,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1113 7),(R u6 Z1920 6),(R (R Z2801 u114 114) u120 120)⟩,⟨⟨Z577,Z3986,Z577,Z577⟩,Z1328,Z2156,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨Z739,(R Z4074 u60 60),Z739,Z739⟩,Z1490,Z2359,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3784,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z989,(R u50 Z1707 50),Z2626⟩,⟨⟨Z421,Z3927,Z421,Z421⟩,(R u71 Z1156 71),Z1958,Z2832⟩,⟨⟨Z619,(R Z4010 u60 60),Z619,Z619⟩,Z1378,(R u107 Z2252 107),Z3331⟩,⟨⟨(R u65 Z821 65),(R Z4108 u100 100),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1519 96),Z2385,Z3577⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3831,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1032,(R u107 Z1789 107),Z2713⟩,⟨⟨Z466,Z3945,Z466,Z466⟩,(R u57 Z1229 57),(R u71 Z2002 71),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z656,Z4030,Z656,Z656⟩,(R u96 Z1414 96),(R Z2299 u61 61),Z3384⟩,⟨⟨(R u50 Z863 50),Z4139,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u96 Z1561 96),(R u107 Z2421 107),Z3639⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3880,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1065 6),Z1881,(R u56 (R u50 Z2754 50) 56)⟩,⟨⟨(R u107 Z516 107),Z3968,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1280,(R u57 Z2070 57),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z700 7),(R Z4051 u100 100),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1459,Z2332,Z3445⟩,⟨Z921,Z1586,(R u128 Z2464 128),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,Z963,(R u65 Z1679 65),(R u50 Z2551 50)⟩,⟨⟨Z368,Z3909,Z368,Z368⟩,(R u7 Z1124 7),(R u6 Z1925 6),(R u56 Z2807 56)⟩,⟨⟨Z584,(R Z3992 u100 100),Z584,Z584⟩,(R Z1346 u59 59),(R Z2165 u105 105),(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨(R u96 Z768 96),Z4079,(R u96 Z768 96),(R u96 Z768 96)⟩,(R Z1502 u32 32),Z2363,Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3791,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z999,(R (R Z1742 u100 100) u114 114),Z2639⟩,⟨⟨Z437,(R Z3933 u60 60),Z437,Z437⟩,(R u56 Z1176 56),(R u7 Z1968 7),Z2846⟩,⟨⟨(R Z628 u69 69),Z4014,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 Z1402 96),(R u107 Z2259 107),Z3339⟩,⟨⟨(R u65 Z830 65),Z4114,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1525,Z2398,Z3589⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3840,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1039,(R Z1821 u44 44),Z2729⟩,⟨⟨Z473,Z3949,Z473,Z473⟩,(R u121 Z1249 121),Z2016,(R u57 Z2927 57)⟩,⟨⟨(R u70 Z668 70),Z4034,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1418 96),Z2304,Z3390⟩,⟨⟨Z876,Z4145,Z876,Z876⟩,(R u96 Z1565 96),(R u107 Z2427 107),Z3645⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3884,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1073 6),Z1889,(R u50 Z2760 50)⟩,⟨⟨Z528,(R Z3974 u60 60),Z528,Z528⟩,(R Z1292 u58 58),(R u57 Z2083 57),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u7 Z706 7),Z4057,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1466,Z2339,Z3470⟩,⟨Z929,(R u128 (R u96 Z1623 96) 128),Z2488,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3762,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z975 u52 52),Z1693,(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨Z391,(R Z3915 u100 100),Z391,Z391⟩,(R u7 Z1130 7),(R u70 Z1941 70),(R u56 Z2811 56)⟩,⟨⟨(R Z601 u5 5),Z3998,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1365,(R u107 Z2201 107),Z3317⟩,⟨⟨(R u96 Z784 96),Z4085,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1510 96),Z2368,Z3564⟩⟩,⟨⟨⟨Z141,Z3818,Z141,Z141⟩,Z1004,Z1746,(R Z2645 u123 123)⟩,⟨⟨Z450,Z3937,Z450,Z450⟩,(R u96 Z1194 96),(R u7 Z1977 7),(R Z2853 u120 120)⟩,⟨⟨(R u6 Z638 6),Z4018,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1406 96),Z2268,Z3357⟩,⟨⟨(R u65 Z837 65),(R Z4120 u60 60),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1545,Z2412,Z3598⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3868,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1048,(R (R Z1825 u44 44) u52 52),Z2739⟩,⟨⟨(R Z496 u43 43),(R Z3956 u100 100),(R Z496 u43 43),(R Z496 u43 43)⟩,(R u121 Z1257 121),(R u56 Z2023 56),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u70 Z676 70),Z4040,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1428,(R (R Z2323 u105 105) u125 125),Z3424⟩,⟨⟨(R Z896 u114 114),Z4156,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u96 Z1570 96),Z2439,Z3654⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3897,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1091 70),(R Z1900 u69 69),(R u56 (R u50 Z2766 50) 56)⟩,⟨⟨(R Z553 u44 44),Z3978,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1303,Z2126,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z721 71),Z4062,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1477 u125 125),Z2343,Z3488⟩,⟨Z937,(R u128 (R u96 Z1632 96) 128),(R u57 (R u50 Z2497 50) 57),Z3712⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
