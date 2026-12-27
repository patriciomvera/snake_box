import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2451806 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 2064508) (lf 286739) (lf 286739)) (lf 62125695672361) (lf 119311307415701) (lf 141304359002337)) (node (lf 47830433718291) (lf 1414163272302936090) (lf 105181121531399715324264476) (lf 3424553)) (node (lf 2214846487) (lf 117111478853827) (lf 136904835670185) (lf 3490139)) (node (lf 10920724715757726105608) (lf 7315497029) (lf 140203907735727) (lf 116558433779736))) (node (node (node (lf 630829) (lf 136353669906516) (lf 630829) (lf 630829)) (lf 1532051) (lf 123709622509781) (lf 3219847)) (node (lf 18143619768329) (lf 68723570810925) (lf 17114521759) (lf 3359031)) (node (lf 1297054836638056472) (lf 13893165251) (lf 1071986469458493610) (lf 3539301)) (node (lf 102816082665643) (lf 14027448523) (lf 141303419363505) (lf 123156577386536))) (node (node (node (lf 5570207763) (lf 128657893703776) (lf 5570207763) (lf 5570207763)) (lf 12416639143) (lf 136904298930329) (lf 3244301)) (node (lf 50031738740763) (lf 69823216672815) (lf 17248821409) (lf 3178821)) (node (lf 1400995) (lf 119310502125705) (lf 8389501005) (lf 3473779)) (node (lf 7315365933) (lf 62128917192781) (lf 141303956185305) (lf 138550545711156))) (node (node (lf 46731190542357) (lf 136901614297269) (lf 68725987057755) (lf 3424537)) (node (lf 6241361947) (lf 6644359235) (lf 16040927399) (lf 3162451)) (node (lf 1324083581899038754) (lf 120410416439491) (lf 69826572574827) (lf 3441021)) (node (lf 4228243495) (lf 5704933395) (lf 17181941996) (lf 116560715481146)))) (node (node (node (node (lf 1335443) (lf 119860189937736) (lf 1335443) (lf 1335443)) (lf 132503030849709) (lf 118761551593620) (lf 141304224751857)) (node (lf 47832446984211) (lf 103916399583387) (lf 15101288607) (lf 3309867)) (node (lf 4228112407) (lf 116561655931074) (lf 61030076801099) (lf 3342685)) (node (lf 128105521160359) (lf 15906480331) (lf 140203773485263) (lf 128653061865496))) (node (node (node (lf 1679533) (lf 123159664394326) (lf 1679533) (lf 1679533)) (lf 1387141674337476628) (lf 136904298930391) (lf 3350935)) (node (lf 101715094462613) (lf 139100906021037) (lf 1144037465285836958) (lf 3522871)) (node (lf 123705863938201) (lf 1646665) (lf 7584194667) (lf 3162479)) (node (lf 129205167055019) (lf 1695947) (lf 9445818464107210014896) (lf 138549740404776))) (node (node (node (lf 10134659219) (lf 139653010145376) (lf 10134659219) (lf 10134659219)) (lf 1515577) (lf 1794139) (lf 3162383)) (node (lf 102815008792731) (lf 140200551866543) (lf 811075) (lf 3227975)) (node (lf 3557072931) (lf 8560226109437932765320) (lf 132507057873101) (lf 3375481)) (node (lf 11879686309) (lf 123709085573321) (lf 140754200363224) (lf 109963377180726))) (node (node (lf 117108257235091) (lf 101716973658265) (lf 51133398294557) (lf 3195163)) (node (lf 4093878293) (lf 13624729795) (lf 15570878630) (lf 3473749)) (node (lf 12282306727) (lf 981897982156300482) (lf 69826572574767) (lf 3359103)) (node (lf 11879702695) (lf 6107586627) (lf 16980476092) (lf 131953878499386)))) (node (node (node (node (lf 40134926082057) (lf 136352864600136) (lf 40134926082057) (lf 40134926082057)) (lf 1499317) (lf 47834326425623) (lf 1157564759124410608)) (node (lf 87421443301523) (lf 12550758555) (lf 17114603727) (lf 3309873)) (node (lf 10671579287) (lf 47833655337027) (lf 13355938164705535279146) (lf 3440993)) (node (lf 8560118009301034107016) (lf 1062963875027697860) (lf 1974385) (lf 98967321215016))) (node (node (node (lf 148439304618014) (lf 138552827412566) (lf 148439304618014) (lf 148439304618014)) (lf 12685058197) (lf 123709622493385) (lf 3514795)) (node (lf 119309428007061) (lf 851282596235411612) (lf 53332555735073) (lf 3440955)) (node (lf 2617548835) (lf 1477224663142154248) (lf 7315742765) (lf 3375473)) (node (lf 1053944578930204834) (lf 1958095) (lf 811091) (lf 1474612))) (node (node (node (lf 1237139) (lf 139653681234026) (lf 1237139) (lf 1237139)) (lf 31339772715033) (lf 1558296054712647706) (lf 3293455)) (node (lf 120409073868947) (lf 860289795624386718) (lf 7315677253) (lf 3424585)) (node (lf 3557138469) (lf 1663051) (lf 139104396091597) (lf 3473785)) (node (lf 15906218149) (lf 132506252353737) (lf 1153058409375531192) (lf 123157516910646))) (node (node (lf 117108525703317) (lf 833265998702641304) (lf 68725987057749) (lf 3244321)) (node (lf 10537361557) (lf 46734412128323) (lf 16175145161) (lf 3408215)) (node (lf 819750800968704162) (lf 5436448843) (lf 13503584176538449985582) (lf 3473791)) (node (lf 12819226795) (lf 51132995624981) (lf 25636626494) (lf 1638472)))) (node (node (node (node (lf 110512261243017) (lf 119860995244116) (lf 110512261243017) (lf 110512261243017)) (lf 1532087) (lf 188022327394326) (lf 1157563659344281824)) (node (lf 819742003801809042) (lf 33539064504349) (lf 14698602655) (lf 3424565)) (node (lf 1564831) (lf 118210990497987) (lf 130307900137643) (lf 3391845)) (node (lf 58827831894059) (lf 7449747535) (lf 1657386792661942320) (lf 109962437656616))) (node (node (node (lf 13825851550) (lf 131956025983066) (lf 13825851550) (lf 13825851550)) (lf 1396149973103861798) (lf 119311307448473) (lf 3211529)) (node (lf 7969822190145161576584) (lf 1564735) (lf 193520556703776) (lf 3244351)) (node (lf 6644129827) (lf 128106595147973) (lf 7584194637) (lf 3482023)) (node (lf 4094042157) (lf 62127843434569) (lf 25233924152) (lf 123157382692916))) (node (node (node (lf 46730922074131) (lf 138555109113976) (lf 46730922074131) (lf 46730922074131)) (lf 66524279119913) (lf 14698504347) (lf 3277077)) (node (lf 1286173) (lf 4765294659) (lf 195720318304292) (lf 3260747)) (node (lf 98967322140834) (lf 12175328513094859710530) (lf 1080994218401956012) (lf 3219847)) (node (lf 3288719399) (lf 1080987069898670280) (lf 208915598770236) (lf 138550679928886))) (node (node (lf 954848893111279762) (lf 34638710399019) (lf 68725718556749) (lf 3211559)) (node (lf 12684861589) (lf 5167980613) (lf 15638012073) (lf 3539287)) (node (lf 31339370061833) (lf 5436448837) (lf 132507192090799) (lf 100065759117336)) (node (lf 16040583343) (lf 1531274456545771540) (lf 17114718399) (lf 1835104))))) (node (node (node (node (node (lf 548883) (lf 2080894) (lf 548883) (lf 548883)) (lf 1369121227842879528) (lf 14497259716) (lf 141304358969585)) (node (lf 30238650343447) (lf 12819341499) (lf 15101288663) (lf 3457321)) (node (lf 4228128799) (lf 117111747289283) (lf 1117024664621220008) (lf 3539291)) (node (lf 10920724719606218129416) (lf 7315628109) (lf 17114718443) (lf 117657945423896))) (node (node (node (lf 147339658756124) (lf 138552693194836) (lf 147339658756124) (lf 147339658756124)) (lf 837769598329962642) (lf 119311441764553) (lf 3227907)) (node (lf 10330428896601853558792) (lf 68723570810909) (lf 1144037465285902542) (lf 3408183)) (node (lf 1297089471455674396) (lf 14430036163) (lf 129758144315562) (lf 3359083)) (node (lf 129204361732267) (lf 14027448519) (lf 141303419347177) (lf 128654135607336))) (node (node (node (lf 1812127763) (lf 131956428636256) (lf 1812127763) (lf 1812127763)) (lf 12416639127) (lf 136903761928345) (lf 3260685)) (node (lf 50031738707987) (lf 69823216672799) (lf 141302345441441) (lf 3195205)) (node (lf 1351717) (lf 128107132035269) (lf 8389500973) (lf 3506547)) (node (lf 11879686315) (lf 62128917192777) (lf 141303956185273) (lf 139650057355316))) (node (node (lf 46732801155093) (lf 101717107875993) (lf 53332555816989) (lf 3490073)) (node (lf 2214830101) (lf 6644392003) (lf 15637995687) (lf 3375445)) (node (lf 1324087980348203042) (lf 129206509461699) (lf 62129856929871) (lf 3473789)) (node (lf 7449468967) (lf 6107619411) (lf 140754468831420) (lf 117660227125306)))) (node (node (node (node (lf 1597587) (lf 123158724870216) (lf 1597587) (lf 1597587)) (lf 132503030849705) (lf 14295793812) (lf 141304224751841)) (node (lf 47832447049751) (lf 12819325099) (lf 15101255887) (lf 3178801)) (node (lf 10805829787) (lf 116561924366530) (lf 61030076801067) (lf 3318163)) (node (lf 8560081976655523119240) (lf 14027432133) (lf 140203773485231) (lf 131951596797976))) (node (node (node (lf 13691617436) (lf 128657222615126) (lf 13691617436) (lf 13691617436)) (lf 1387139475112755220) (lf 136903762043081) (lf 3416479)) (node (lf 119307280507017) (lf 139100906021021) (lf 1144037465017401502) (lf 3178809)) (node (lf 88521290514584) (lf 44535120437257) (lf 68727060930667) (lf 3211631)) (node (lf 129205167022243) (lf 16040714443) (lf 8892402629997261095088) (lf 139649252048936))) (node (node (node (lf 10403094675) (lf 131957099724906) (lf 10403094675) (lf 10403094675)) (lf 31339772813353) (lf 51133398278219) (lf 3211535)) (node (lf 120407060603027) (lf 140200551866527) (lf 811043) (lf 3342663)) (node (lf 29140078370853) (lf 8560262138234951729288) (lf 132507057873069) (lf 3408249)) (node (lf 12685025453) (lf 132505178595529) (lf 140754200363192) (lf 116560447045686))) (node (node (lf 117108525670547) (lf 136901614280873) (lf 68725718605901) (lf 3277083)) (node (lf 6241361941) (lf 111063963566275) (lf 130857454583974) (lf 3490133)) (node (lf 11745419427) (lf 1053955576194228418) (lf 69826438324303) (lf 3383707)) (node (lf 12819243183) (lf 6107586579) (lf 2089087) (lf 136351925076026)))) (node (node (node (node (lf 145138219417609) (lf 138551887888456) (lf 145138219417609) (lf 145138219417609)) (lf 1532085) (lf 188022327492678) (lf 1157564759124410592)) (node (lf 100615985504407) (lf 855787295844155546) (lf 17114603679) (lf 3326257)) (node (lf 12819095707) (lf 47834058006599) (lf 13355929156955920744490) (lf 3490145)) (node (lf 1400875) (lf 1695823) (lf 62129856946257) (lf 100066832859176))) (node (node (node (lf 1433759) (lf 139652339056726) (lf 1433759) (lf 1433759)) (lf 12148056213) (lf 136904298930389) (lf 3547567)) (node (lf 6789122479188201341064) (lf 1135011022429913260) (lf 193520556802128) (lf 3522875)) (node (lf 2885984291) (lf 1477224663142137864) (lf 68726792478797) (lf 3408241)) (node (lf 1417261) (lf 1712209) (lf 24831082578) (lf 109963242962996))) (node (node (node (lf 1269907) (lf 136355548954736) (lf 1269907) (lf 1269907)) (lf 66524279136297) (lf 1558296054712582170) (lf 3326223)) (node (lf 837756402579759250) (lf 1144019321196232862) (lf 7315677221) (lf 3457353)) (node (lf 10773132750418941878306) (lf 58829979623499) (lf 139104396091565) (lf 3506553)) (node (lf 15906349229) (lf 1008921229322191048) (lf 2072701) (lf 128655075131446))) (node (node (lf 117110136316053) (lf 1116994424628740264) (lf 53332555767837) (lf 3277089)) (node (lf 12684861595) (lf 5167947843) (lf 16175145129) (lf 3424599)) (node (lf 1384489) (lf 5167996997) (lf 16175194347) (lf 3506559)) (node (lf 16040452267) (lf 46734814781461) (lf 210015244632126) (lf 1736788)))) (node (node (node (node (lf 11275534473) (lf 123159530176596) (lf 11275534473) (lf 11275534473)) (lf 1499299) (lf 14564384967) (lf 3162371)) (node (lf 963870386419851410) (lf 68723570860085) (lf 17114554575) (lf 3473717)) (node (lf 1318945) (lf 13490512067) (lf 131407411765419) (lf 3424613)) (node (lf 58827831861283) (lf 5302214727) (lf 1657386792527724592) (lf 116559507521576))) (node (node (node (lf 1204243) (lf 136354072559706) (lf 1204243) (lf 1204243)) (lf 1396149973103861782) (lf 136903762026649) (lf 3227913)) (node (lf 7969822190145161560200) (lf 69823216705591) (lf 15101272273) (lf 3277119)) (node (lf 11208532131) (lf 110514274869385) (lf 7584194605) (lf 3359091)) (node (lf 7315267629) (lf 62128917192783) (lf 25233924152) (lf 128654940913716))) (node (node (node (lf 29139004465171) (lf 139654620758136) (lf 29139004465171) (lf 29139004465171)) (lf 66524279119897) (lf 14698496154) (lf 3162391)) (node (lf 2214830107) (lf 5033730115) (lf 195719646969892) (lf 3178833)) (node (lf 98967590576290) (lf 120410282221763) (lf 1135037413930401964) (lf 3375485)) (node (lf 4228259887) (lf 5839167571) (lf 208915598639164) (lf 139650191573046))) (node (node (lf 954862087519248530) (lf 34638710399003) (lf 68725718556701) (lf 3227943)) (node (lf 846764701413228692) (lf 5704851525) (lf 136905372803273) (lf 3359067)) (node (lf 89462576903014139050622984) (lf 6241787981) (lf 17114734831) (lf 102264782405656)) (node (lf 8781505959783715651750) (lf 1531270608053633044) (lf 140754603065534) (lf 1917034))))) (node (node (node (node (node (lf 548899) (lf 116561655005256) (lf 548899) (lf 548899)) (lf 1369155862660497452) (lf 118761551593620) (lf 141304358969569)) (node (lf 47830836387863) (lf 12685107371) (lf 15101288655) (lf 3162411)) (node (lf 2080595991) (lf 117111747322053) (lf 1925227) (lf 3195229)) (node (lf 101716705222823) (lf 14027432139) (lf 16040943823) (lf 119856968712216))) (node (node (node (lf 1417373) (lf 139652204838996) (lf 1417373) (lf 1417373)) (lf 1482805) (lf 136903762043093) (lf 3293443)) (node (lf 10330428900450345598984) (lf 11658617006051033448476) (lf 1008926177661403294) (lf 3424567)) (node (lf 88521357631641) (lf 14430101703) (lf 130857655943338) (lf 3391851)) (node (lf 129205167038635) (lf 1712335) (lf 141303419314353) (lf 131952670539816))) (node (node (node (lf 5570224147) (lf 136354475212896) (lf 5570224147) (lf 5570224147)) (lf 12282290327) (lf 8265118743802991411352) (lf 3293453)) (node (lf 10404224882845128286226) (lf 11732412989545260630046) (lf 1153045214162190496) (lf 3227973)) (node (lf 29139809902627) (lf 128107668906181) (lf 110016824881924623630434348) (lf 3539315)) (node (lf 12684992683) (lf 12396644407632502292552) (lf 141303956054201) (lf 102266795671606))) (node (node (lf 46732801187861) (lf 136901614297257) (lf 51133398294605) (lf 3522841)) (node (lf 4093911069) (lf 13356277955) (lf 15973810374) (lf 3391829)) (node (lf 11342766243) (lf 129207314800843) (lf 62129856929839) (lf 3506557)) (node (lf 7449600047) (lf 5839151171) (lf 17181941948) (lf 123157785346106)))) (node (node (node (node (lf 1597603) (lf 128656283091016) (lf 1597603) (lf 1597603)) (lf 132503030833321) (lf 118761551593620) (lf 141304224686305)) (node (lf 10256632915856673923090) (lf 12819325083) (lf 17114603735) (lf 3211569)) (node (lf 12819112095) (lf 116561924391109) (lf 13355938164705535475786) (lf 3375457)) (node (lf 8560118005452542083208) (lf 15906513101) (lf 17114718383) (lf 138548666662936))) (node (node (node (lf 385055) (lf 131955757547606) (lf 385055) (lf 385055)) (lf 1387141674136010772) (lf 119311441666201) (lf 3449251)) (node (lf 101715631349909) (lf 139100905971885) (lf 1144034166482518174) (lf 3359035)) (node (lf 123156108132508) (lf 1477224663142154308) (lf 8389501035) (lf 3285391)) (node (lf 837765199746654370) (lf 1695943) (lf 9445818464107209818288) (lf 100067638165556))) (node (node (node (lf 1220755) (lf 136355146301546) (lf 1220755) (lf 1220755)) (lf 31339772813337) (lf 51133398278171) (lf 3244303)) (node (lf 120409073885339) (lf 140200551833775) (lf 7181459523) (lf 3375433)) (node (lf 3020234789) (lf 8560262142083443769480) (lf 139104127639757) (lf 3424633)) (node (lf 15906250925) (lf 132505178579145) (lf 140754200232120) (lf 117659958689846))) (node (node (lf 117110136283283) (lf 136901614280857) (lf 68725718605853) (lf 3178785)) (node (lf 6241624093) (lf 1613893) (lf 15973531814) (lf 3539285)) (node (lf 12282290339) (lf 1053962173398221003) (lf 69826438324271) (lf 3408255)) (node (lf 16040468655) (lf 102157552558725185994768402) (lf 25636626542) (lf 138550948364346)))) (node (node (node (node (lf 145140366901257) (lf 139651399532616) (lf 145140366901257) (lf 145140366901257)) (lf 1482915) (lf 188022327492630) (lf 1157564759124345056)) (node (lf 118208171548823) (lf 1548349) (lf 14698602703) (lf 3375413)) (node (lf 1302683) (lf 1468216364308684866) (lf 131407546245323) (lf 3514795)) (node (lf 32438747504683) (lf 5436465227) (lf 1657386792662171728) (lf 102265856147496))) (node (node (node (lf 1695903) (lf 123159932829786) (lf 1695903) (lf 1695903)) (lf 846777897163456660) (lf 123709622493337) (lf 3383707)) (node (lf 7969714099905612644488) (lf 1135011022429913244) (lf 193520556802080) (lf 3277117)) (node (lf 2886000675) (lf 114912455614661) (lf 68726792478765) (lf 3441009)) (node (lf 3020251173) (lf 53331750412365) (lf 2039929) (lf 116560312827956))) (node (node (node (lf 1220629) (lf 138554572243056) (lf 1220629) (lf 1220629)) (lf 66524279136281) (lf 12765561280206010400794) (lf 3195157)) (node (lf 981871590655615122) (lf 1144019320927797406) (lf 6644342821) (lf 3162443)) (node (lf 95119098552483) (lf 58829979607107) (lf 1135039063399416012) (lf 3539321)) (node (lf 8707709976289488486564) (lf 1080978823360118984) (lf 68726792364093) (lf 131953610063926))) (node (node (lf 117110136348821) (lf 1116994424628740248) (lf 68725987057741) (lf 3227941)) (node (lf 10805813397) (lf 5704818755) (lf 16712016073) (lf 3473751)) (node (lf 31338833174565) (lf 6241755211) (lf 140203907735787) (lf 92369177608216)) (node (lf 12819226791) (lf 51132995510293) (lf 17249067247) (lf 1753174)))) (node (node (node (node (lf 13423018121) (lf 128657088397396) (lf 13423018121) (lf 13423018121)) (lf 1499283) (lf 14430036119) (lf 3187075)) (node (lf 1253401) (lf 68723570860077) (lf 17114554527) (lf 3506485)) (node (lf 53328528793625) (lf 13893181639) (lf 130857723322570) (lf 3457381)) (node (lf 10994520702001000833058) (lf 7449731147) (lf 132507192107217) (lf 117659019165736))) (node (node (node (lf 1543675923) (lf 138553095848026) (lf 1543675923) (lf 1543675923)) (lf 1396146674501730326) (lf 136904298930377) (lf 3178765)) (node (lf 1269787) (lf 69823216705583) (lf 17248821465) (lf 3350935)) (node (lf 11476983971) (lf 119311039013063) (lf 68727060930637) (lf 3391859)) (node (lf 4094009381) (lf 53331750395977) (lf 25233924152) (lf 131953475846196))) (node (node (node (lf 46732801122323) (lf 139654889193596) (lf 46732801122323) (lf 46732801122323)) (lf 66524279021593) (lf 53332555817045) (lf 3227927)) (node (lf 1946378261) (lf 6644342851) (lf 1603340847549022244) (lf 3211601)) (node (lf 1368103) (lf 129206375243971) (lf 1135039063399170220) (lf 3391869)) (node (lf 7449485359) (lf 6107603027) (lf 1711436585126035516) (lf 1523770))) (node (node (lf 1237015) (lf 1414164371881812010) (lf 105180088500219139439820828) (lf 3309863)) (node (lf 1302559) (lf 5704884293) (lf 136905372803241) (lf 3391835)) (node (lf 10920724719606218145828) (lf 7315529805) (lf 16175194319) (lf 1245208)) (node (lf 1450033) (lf 12544200348022960848916) (lf 141304359002361) (lf 1966192))))) (node (node (node (node (node (lf 141841429446674) (lf 117661166649416) (lf 141841429446674) (lf 141841429446674)) (lf 1369155862660481064) (lf 14497259668) (lf 141304358904033)) (node (lf 47832447000599) (lf 12685107355) (lf 17114603739) (lf 3195179)) (node (lf 4228112411) (lf 112163609419970) (lf 59930565173291) (lf 3277149)) (node (lf 101716168335497) (lf 13758980293) (lf 16040943791) (lf 123155503644696))) (node (node (node (lf 1679517) (lf 119861129461846) (lf 1679517) (lf 1679517)) (lf 1387141674337476644) (lf 119311441764505) (lf 3326211)) (node (lf 10330428900450345582600) (lf 139100906021045) (lf 1144037465285902494) (lf 3506487)) (node (lf 123705863954585) (lf 963883583378350274) (lf 1941613) (lf 3342701)) (node (lf 129204361715875) (lf 13893198023) (lf 9445818464107210014928) (lf 136350717116456))) (node (node (node (lf 5570256915) (lf 138553498501216) (lf 5570256915) (lf 5570256915)) (lf 855785096552431766) (lf 9150593986187843141784) (lf 3326221)) (node (lf 10404368998033204142098) (lf 11732696719070832476190) (lf 876643) (lf 3211591)) (node (lf 2751766563) (lf 8560262142083443769540) (lf 139104396091627) (lf 3252619)) (node (lf 15906218155) (lf 12396716465226540220488) (lf 136904835801273) (lf 1490998))) (node (node (lf 10182981046451145187346) (lf 136901614297241) (lf 68725718605909) (lf 3162395)) (node (lf 6241394717) (lf 13624713411) (lf 15973810342) (lf 3424597)) (node (lf 11745435815) (lf 129207314768067) (lf 69826572574799) (lf 3539325)) (node (lf 11879702699) (lf 5839151123) (lf 140754468831420) (lf 128655343566906)))) (node (node (node (node (lf 13020446866) (lf 131954818023496) (lf 13020446866) (lf 13020446866)) (lf 97318457409704) (lf 1761367) (lf 141303956250849)) (node (lf 10256777044239291965458) (lf 105015911211163) (lf 15101255839) (lf 3244337)) (node (lf 1319071) (lf 1630279) (lf 13355938164705535475754) (lf 3408225)) (node (lf 8560118009301034123400) (lf 15906480325) (lf 9372026984762365821102) (lf 139648178307096))) (node (node (node (lf 647199) (lf 136353804124246) (lf 647199) (lf 647199)) (lf 12416622741) (lf 136903762043033) (lf 3482023)) (node (lf 119307280490633) (lf 139100905971869) (lf 1843297) (lf 3391803)) (node (lf 123156108132504) (lf 1477220814650114056) (lf 7315742797) (lf 3309935)) (node (lf 1053937981860438178) (lf 16040714439) (lf 9445818464106941382832) (lf 102266661453876))) (node (node (node (lf 10403111059) (lf 138554169589866) (lf 10403111059) (lf 10403111059)) (lf 66524279136309) (lf 1558296054712647754) (lf 3260687)) (node (lf 120409073901723) (lf 140200551833759) (lf 7181459491) (lf 3408201)) (node (lf 3557105701) (lf 8560262142083443753096) (lf 139104127639725) (lf 3449251)) (node (lf 12684992677) (lf 132506252353741) (lf 136904768684216) (lf 119858981978166))) (node (node (lf 99516339658901) (lf 136901614182553) (lf 53332555767885) (lf 3211553)) (node (lf 10805813403) (lf 4899512387) (lf 16712081641) (lf 3359063)) (node (lf 12282355879) (lf 1679437) (lf 13503521126143666798638) (lf 3441023)) (node (lf 11745452199) (lf 1744981) (lf 210015244632126) (lf 139650460008506)))) (node (node (node (node (lf 145140367032329) (lf 117661971955796) (lf 145140367032329) (lf 145140367032329)) (lf 1482899) (lf 1540278906820018198) (lf 1157564758855909600)) (node (lf 118209782161559) (lf 33539064504365) (lf 17114554583) (lf 3391797)) (node (lf 1302679) (lf 1468220762757849154) (lf 131407546245291) (lf 3375461)) (node (lf 58827831877675) (lf 5436465223) (lf 1657386792662171696) (lf 1376296))) (node (node (node (lf 1695919) (lf 128657491050586) (lf 1695919) (lf 1695919)) (lf 1499191) (lf 136903762026697) (lf 3178761)) (node (lf 7969822186296669536392) (lf 1135011022027194524) (lf 1585320401323032608) (lf 3162431)) (node (lf 6644097059) (lf 119310502125765) (lf 8389533805) (lf 3457393)) (node (lf 7315234859) (lf 53331750412361) (lf 3080313) (lf 117659824472116))) (node (node (node (lf 29138736029715) (lf 139654083887216) (lf 29138736029715) (lf 29138736029715)) (lf 31339638497305) (lf 1558295504352788506) (lf 3227925)) (node (lf 981886983952621714) (lf 1597507) (lf 195720318304324) (lf 3195211)) (node (lf 94569275629730) (lf 12175256455500821782594) (lf 1135039063399415980) (lf 3187075)) (node (lf 1433647) (lf 1080987069898670284) (lf 208915598770268) (lf 136351656640566))) (node (node (lf 810733705035423890) (lf 1531963) (lf 68725987057693) (lf 3162407)) (node (lf 12684894365) (lf 46734412161093) (lf 16712016041) (lf 3490135)) (node (lf 31339370061861) (lf 7315497035) (lf 132507192090831) (lf 98966247473176)) (node (lf 16040452263) (lf 1531274456545771588) (lf 17249067199) (lf 1785946)))) (node (node (node (node (lf 13423149193) (lf 131955623329876) (lf 13423149193) (lf 13423149193)) (lf 1532067) (lf 118761685827734) (lf 3195139)) (node (lf 18143619768341) (lf 68723570860061) (lf 17114521807) (lf 3522869)) (node (lf 53328528777241) (lf 14430052551) (lf 130857723322538) (lf 3506533)) (node (lf 10994736874783114616866) (lf 7449731143) (lf 141303419363561) (lf 119858042454056))) (node (node (node (lf 1812111379) (lf 139652607492186) (lf 1812111379) (lf 1812111379)) (lf 1396149973036613654) (lf 123709622395033) (lf 3195149)) (node (lf 50031738724379) (lf 69823216705567) (lf 17248821457) (lf 3547567)) (node (lf 1368227) (lf 128107668906183) (lf 68727060930605) (lf 3424627)) (node (lf 7315234853) (lf 62127843418185) (lf 25233924152) (lf 136351522422836))) (node (node (lf 29139004497941) (lf 11511308765289750265880) (lf 53332555817037) (lf 3277079)) (node (lf 4093878299) (lf 5033746499) (lf 195720318058532) (lf 3342673)) (node (lf 30239321546787) (lf 129207314784459) (lf 1957999) (lf 3416479)) (node (lf 4228243499) (lf 5704933443) (lf 141304224653501) (lf 109963645616186))) (node (node (lf 30238247673875) (lf 1414164371881811994) (lf 105181121517887267174711324) (lf 3408169)) (node (lf 2214846491) (lf 11953868503918762827842) (lf 132506789159081) (lf 3440987)) (node (lf 10920688686960707141640) (lf 6241755205) (lf 16175194287) (lf 109961363914776)) (node (lf 62125695688745) (lf 1531274456545656852) (lf 141304359002353) (lf 2031736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ec242fc0f10055 0x218e3e38861849e 0x13a2432c0730811 0x25c20f486782d2) (w 0x21ae173851c90d3 0x16e439d876b0e91 0x18b43b0486d8b66 0xc2438c5d710df)) (q (w 0x1d6432548738c96 0x21d600380310c3e 0x202a1b0c36105d5 0xaec2f7487785f6) (w 0x153c2a6802a90f3 0x21f63ab86da90f7 0x21fe31a87490b6d 0x1a8243ec87d0c91))) (q (q (w 0x1d5c31e46a18ed6 0x1c440c0230c36 0x221602e80651107 0x18fa30dc61b000d) (w 0x222601188878c42 0xe24015488b8c96 0x223628f852503a6 0x2202447c2ab10f5)) (q (w 0x1b8a440c00702a2 0x126c01c48918c6a 0x206a44ac49d1127 0x2244377487790ee) (w 0x225e043823a9123 0x1d2a44cc62f0e39 0x227638c889b8ebe 0xb2e16582c90071)))) (q (q (q (w 0xe244fc3890bc1 0x1dac39148a183f2 0x131c296850c8e47 0x22962b985249147) (w 0x229e26385290a1d 0x2282454c1ab0a49 0x132400348ab875e 0x1732310c6210c3e)) (q (w 0x136a456c6050882 0xa6c11348af85f6 0xc7c215841e9163 0x13bc30785c89167) (w 0x226e44d8696916b 0x108c20f48b78b7a 0x1b263a386c89173 0x1d3c3b748bb8c9a))) (q (q (w 0xc7c45c48bd8de6 0x13c42bd84ea9173 0x1ab631a86ac917f 0x1d1c33d48c184fa) (w 0x230e23085da8cf7 0x23163a6874f0e69 0x1da2463c89d0b79 0x232e3a488c98ed6)) (q (w 0x173a466c8990d35 0x1d7c37248cf84d6 0x234e38a869c91a3 0x235e11588d58dd6) (w 0xfec38e87390dd1 0x1c7631886ea8dd3 0x16ea46cc8cb0b75 0x1b9431588db8e96))))) (q (q (q (q (w 0x18ce319869e91bb 0x22dc113469f8456 0x238621285cc91bf 0x1d72471c4250b9d) (w 0x239e3a588e58ebe 0x17b2474c57b0bf5 0x100a475c6350ed2 0x18bc34148ed8606)) (q (w 0x1a0e1ed83fa8c5f 0x1da431a87310b2d 0x23c62b385ec91df 0x23ce209839f0bd9) (w 0x16ec47ac8cb0be1 0x23e61b3845a91ef 0x1792334c7590cd1 0x140446748fb852a))) (q (q (w 0x18b43a685b891fb 0x199e3ab866691ff 0x100a480c62d0e99 0x13ec2e44903860a) (w 0x198e38a8662920b 0x1c62483c5530055 0x242e36789098ebe 0x1a5a486c8d90bd9)) (q (w 0x1d4c2dd490f8ebe 0xe642f646318c62 0x1732489c4b91223 0x13bc2e4491584c2) (w 0x246623084b4922f 0xe2316c62d0e21 0x21fc3b4491b83ea 0x247618f84e490ff)))) (q (q (q (w 0x1b9a48fc16909cd 0x21bc34c492190de 0x241e2a8890690df 0x1a02491c8c90e2d) (w 0x14dc2eb46818e9e 0x12c62588332924b 0x249e372875f0e1d 0x12e2485c90b0665)) (q (w 0xa6c13f49298786 0xc431486529257 0x194e2a8802a8c53 0x194a496c5370bb1) (w 0x1aea329c2af055a 0xc4162864f0e5a 0x24be3b586ee8d77 0x104a379c74f0de5))) (q (q (w 0x1d7c33f4931917a 0x24ce464875a8cff 0x1d2a49ac26d0b99 0xaec2f8493791a2) (w 0x24ee18784ec9273 0x13b249ec4c10171 0x1ce4369493f82ba 0x250643f85f08da7)) (q (w 0x18ac4a1c74b0b6d 0x251e1fd86e5128b 0x16da4a4c20b0b5d 0x109c20f494b913a) (w 0x19fe33f8696929b 0x29a34bc5b1115d 0x16ba053c2570022 0x15fc0b8494f8afe)))))) (q (q (q (q (q (w 0xc8c4a8c4e509d2 0x5ac2734953801a 0x13a24abc57f12ab 0x5a40c7495982d6) (w 0x2576028809892b7 0xace15a80250565 0xad617383870615 0x220a36ac7570da9)) (q (w 0x257e061835506a6 0x66c228844f017e 0x1c2c3974961832e 0x258e018856f0ca2) (w 0x1c6a4a2c9450eb9 0x8a24b2c4d710e2 0x1c741fc496780c6 0x14b42eb49698ea6))) (q (q (w 0x186e30e861a92d7 0x135a30ec6e909ad 0x18c1fc496d85f6 0x1d324b8c3db12df) (w 0x96c2dd497390e2 0x18f631e802292eb 0x1a0a4bbc4f909c9 0x17c114468380c6)) (q (w 0x105e043841692f3 0x187a445c88b0061 0x14a426b461f8eb2 0x18242f0497b898e) (w 0x25fe29685d892fb 0x260627786090b95 0x131c29782fd09ad 0x261629385e89307)))) (q (q (q (w 0x175a4c3c2ed0815 0x18342f0498988e2 0x26361f2861a9317 0x166a4c7c2f909ad) (w 0xf0c2ca49918786 0x26562b085ec9327 0x1ba24cbc71709b1 0x17824b6c96d05f6)) (q (w 0x131c26c49998bfe 0x18ac38c84d89337 0x13b238cc5bb0e96 0xf6c436499d82da) (w 0x26864a584d8933f 0xfe24d1c11d0971 0x9ac2e549a587b6 0x26a615c85f0934f))) (q (q (w 0x1a524d5c30f0691 0xf0c25949ad925e 0x26c61ed83f6935f 0x8a24d9c2fb07ed) (w 0x1bbc20a49ad935a 0x1bda377c63500fa 0x1052318c4150c62 0x53c11549b5810e)) (q (w 0x18b6316874c936f 0x1d36378875f0e79 0x18d631a873b0b65 0x1a9e37b87150d4d) (w 0x16f239dc05507f9 0x233445749b992d2 0x1a924ddc14f044e 0x26f63b786a58e9e))))) (q (q (q (q (w 0xd324dfc0630455 0x270618f84f50856 0x270e4d7862d0b6d 0x135a45dc8bb0061) (w 0x1b944d949c58a4e 0x271e38786e58c56 0x178a4e4c42f1269 0x99c05c49cb8a4e)) (q (w 0x273e472870e939b 0x16e247fc8ff0ec1 0x24cc2f649d192e6 0x1dac39849d38bae) (w 0x25ca3b4c5950ed2 0x27562dc89738a6e 0x18ae315875d0bad 0x148a4ebc29b0bb5))) (q (q (w 0x1c5438949d9850a 0x276e4de823a8e27 0x4824eec2bb0be2 0xc4327872d0ce6) (w 0x25ce4b985b693bf 0x1d2a326c64d0061 0x8ea372c5b70dca 0x24c42f649e18d4e)) (q (w 0x278e294899a9263 0x1bae37588d30451 0x234e2db893707ed 0x104a39bc7390e6d) (w 0x1da44ca4739861e 0x59427349378ac2 0xf0c17d832c93cb 0xffe17d83fe865b)))) (q (q (q (w 0x16524f3c05301a5 0x1afc35449e98a6e 0x27ae07284b48d53 0x173a368c74f0da1) (w 0x1d3c33049ed84e2 0x1c543b985ec8cc3 0x1d3c38d49ef8dee 0x165431587328e37)) (q (w 0xfdc43886e693e3 0x1b9a4f9c2fb10e3 0x14dc4f946e78e9e 0x27d604f89a493e7) (w 0x197a4fbc53b09b1 0xc4046864f0e5a 0x1ca63ab872893f3 0xdaa4fdc0f9120d))) (q (q (w 0x1d5c32449fd85ce 0x16cc3a689b48c93 0x27fe079845a8e9b 0x2806005800d0445) (w 0x101a501c4a10071 0xb3401c4a05884a 0x72e0e582b0940f 0x26ca482c42b1209)) (q (w 0x282e3f88a0987ba 0xe2506c7f70fe6 0x16ba507c4a1093e 0x1fc2508c20b0b02) (w 0xb242fd4a1385f6 0x13aa50bc581142b 0x286e20d8a199236 0x245c27785fb0942))))))) (q (q (q (q (q (q (w 0x287624f86030af6 0x179239ec73d0b65 0x28864838a1f855e 0xf4a511c4fd134d) (w 0x180c2e44a25871a 0x28a608c82d2944f 0xac2515c10f0259 0x104a516c0270052)) (q (w 0x21e21cbc4b9072e 0xb0c2f84a2f8ed2 0x11dc4f585da9463 0x15624f5c7610e22) (w 0x1f1a519c027004a 0x132417f4a3590f2 0x155a51bc4d909be 0x20622aac5550052))) (q (q (w 0x46c25c455787c6 0xf1c43e80309473 0x1d7c3ae85d890fb 0x28f649985d89477) (w 0x166a51fc4610bad 0x3c403d43998732 0x110c2e84a418096 0x14a440e4a438a02)) (q (w 0x1b0e3ac86c2948b 0x80c0ed81d90471 0x8c31f87590d1a 0x1b163a386c483b3) (w 0x80c01188870d19 0x187e30f8006910f 0x93411e86a70831 0x1da42f646a7810e)))) (q (q (q (w 0x118440c4a478786 0x1d7c3ae892c9493 0x292e1f184128ebb 0x1916011870b0c89) (w 0x8a2526c0eb0451 0x8e202fc05f0546 0x8a527c1e503c6 0x175c15182a108ea)) (q (w 0xa8c2ed4a518bb2 0xc252ac47714a7 0x152c01546498c92 0x28ec3a54a578a92) (w 0x14d429980229477 0x192c3ac863f14a2 0x18fe52a856b0062 0x1a62325c75f0e49))) (q (q (w 0x1b541ab46998e9e 0x294600c80ba8e4b 0x225a51dca3b0b75 0x161428e4a59849a) (w 0x1dbc2f84a5b86ca 0x27f61c389fc94bb 0x1a521c26f1485 0x189400346238c46)) (q (w 0x1e31380068c4b 0x8a313c6430045 0x191c01146418c82 0x190e32780308047) (w 0xfb2018c6510061 0x1d042d943ed8dc2 0x193e39f85b28c8f 0x16ca328c7430b65))))) (q (q (q (q (w 0x1c5437b45b38e8a 0x1bde38a87008dc3 0x1aca332c6bf0cc9 0x1dac37d46b38d7e) (w 0x1abe3af86ae8d7f 0x1cf237dc75f0df9 0x1d3c32746fd8ebe 0x196e3ab865a8c9f)) (q (w 0x1a1233bc7570ced 0x1d5c35b46858eae 0xfb63ab83ec8d6f 0x1a1a32ac7590ca9) (w 0x1d6436b46878eb2 0x1c063ac87048daf 0x195a31dc7470c75 0x1d1c32e46578e8e))) (q (q (w 0x19d63a386748cbb 0x1b62311c7470c45 0x1cb431346d98e5a 0x190e39686428c4f) (w 0xc2312c70b0c49 0x1af434940318e16 0x1e35e80068d27 0x1492011c6bd0045)) (q (w 0xbaa0e3c51d038e 0x87400746bd86ce 0x173a385c21b0e0b 0x1cb621b871589ea) (w 0xd9c1af83070805 0x1cfe0a788b08e7b 0x1d0628e81c70ab9 0x34a3a1c4110479)))) (q (q (q (w 0x21bc2ec4745804e 0xa6c29b873f0e8f 0x13b419f85028e9f 0xc0c3a0433f89ce) (w 0x70c28f475785ce 0x5041b485248eb3 0x7bc01c475f801a 0x8d410a81568ed7)) (q (w 0x298608b809a94bf 0x298e2cf85a30a39 0x128e25380350945 0x212a253c0330955) (w 0x135a532c5370a5a 0x14b426b4a67898e 0x29ae533885094d3 0x1f4a536c11501a5))) (q (q (w 0x29be49c87d5132a 0x29ac538c52d10a1 0x29ce49c87c694d7 0x1f7253ac2bb0f8d) (w 0xe941ec4a7794e6 0x1dec49c877887b3 0xeb41d482ea94f3 0x29f627884e494f7)) (q (w 0x29fe29281c70359 0x1472540c0370752 0x295c28f4a8394ae 0x5ac27641ab8356) (w 0x2124230883e82d7 0x9740088182950b 0x2a2629687d2950f 0x2a2e12a82530ee9)))))) (q (q (q (q (q (w 0x2a2c3c9825d0ef1 0x2a2e043841884bb 0x2a361e083bb1115 0x2a3e1d283ad0699) (w 0x2a463c8824f0f25 0x2a4412982590f59 0x1ec2549c5b91523 0x222a54ac79704b2)) (q (w 0x2a5e25a891308de 0x21d254cc3e30829 0x19a44394a9b8996 0xfe437386fe953b) (w 0x48406d80e308a2 0x12d448886430ce6 0x2a7e1ee845d0966 0x304550c66d0241))) (q (q (w 0xfc06e80630c36 0x13242658451096a 0x1bec3898aa387f2 0x1db43b986e70c9e) (w 0x2a7c3c24aa58ede 0x18c4db4aa78f0e 0x2a6e2648a9a9553 0xfda555c66f0241)) (q (w 0x18f42378aad85fa 0x19402e82970c36 0x8ac11384c90996 0x2abe468890f0dfa) (w 0x2ac626f85270bc1 0xe6c18a80070d95 0xd6436c8672800f 0x189c339439b8242)))) (q (q (q (w 0x23ec11346d98242 0x2ac617d8ab091f7 0x227c175838f0bc1 0x2ad637e876c9567) (w 0xaf44fc4ab79272 0x2aee26580069573 0x31255ec2670b95 0x2afe080804301b6)) (q (w 0x143a54eca9d0189 0x143e35f872312c2 0x1d2a1fac3f50459 0x53c12c85bb155e) (w 0x17324b0c79f1076 0x22ec18a4ac18886 0x2b0e15e85ed073e 0x10dc562c4f50b91))) (q (q (w 0x2b260218456958f 0x200a565c6570c81 0x30c4414acd8be2 0x2b4613385cc959f) (w 0x2b563be8ad38876 0x2b5e2e682670ef9 0x12d256cc4ef0b95 0x131c37e4adb813e)) (q (w 0x2b7e12c85b895bb 0x2b8615f82bd1115 0x1364439852f1111 0x2b8e1d783268a5f) (w 0x8ea572c76d0bd9 0x11741fc4ae78576 0x249c1fb4ae980c6 0x212c1e1880c924f))))) (q (q (q (q (w 0xfa4060887495d7 0x52c1134aed87d6 0x45c2544aef852e 0x2bc645c891d0762) (w 0x117c1dec3bd0965 0x2bd6213840295e7 0x17c257bc4250b91 0x232c49c4af9857e)) (q (w 0xf0c49b4afb8b72 0x16e257ec529126f 0x151c2f04aff952a 0x8ac02a8a049603) (w 0xc5a581c249121e 0xcc419986c905b2 0x159c56b80110c9a 0x17b415f82bd14ea))) (q (q (w 0x2c0c367876d0be2 0x17343f887fd0786 0x103c2128ac5122e 0x1c9a18bc7ff029e) (w 0x23ea2a2c5450046 0x20040a78259121e 0xc5c12c85b90e96 0xc5e40184a30f2e)) (q (w 0x1ec2367c3eb0c45 0x1dd218bc7f9062e 0xf743f9472780c6 0x1c6c4e584d89607) (w 0x16c455749cb8ede 0xa544e5876d0fe6 0x53c3b78699044e 0xf7422e89b29397)))) (q (q (q (w 0x10ac3c0877f1367 0x92412b85cd085e 0x272e3b786e71396 0x186a582c9af0f15) (w 0x1fda583c3df07c2 0x2a8c32749cb9396 0x208441d83dd08ba 0x1bec3b786e71396)) (q (w 0x272e3b987130eda 0x235e03188d712dd 0x92446b8ad714ed 0x95c46b4aa38b9a) (w 0x2a9c4e3877e9613 0x2a8c217842b1612 0x9ec11449c7829e 0x1bb435f863308a2))) (q (q (w 0x95c031896f0dc6 0x271a551c45d07ba 0x9dc3f983dd08ba 0x1ffc2f882bd057e) (w 0x271e40089cb0fee 0xaf415f8aa3153d 0xfcc26d49cb8be2 0x2c261158aa78b62)) (q (w 0x24242da814f12c2 0x9642dd874b121e 0x1d4c46487131396 0x9643f985bb0e92) (w 0x96457749618f2e 0x11cc23788889397 0x1e5c4b089c69617 0x2aba18bc3170946)))))))) (q (q (q (q (q (q (q (w 0xc5c4014961829e 0x15cc27243178ff2 0x2c362328aac938f 0x27fa18bc3170f61) (w 0xe3c183802b05ce 0x74c203840b086e 0x116c0258a6c961f 0x2c3c07c802b113e)) (q (w 0x2c3e2f285e103a6 0x2c3a588c3a913f9 0x11fa589c7f304ee 0x200223fc0230e12) (w 0x137a18bc3171626 0x1d2c4848709829e 0x3e420582ed0b76 0x74c29387ff0562))) (q (q (w 0x237a589c5e50bc2 0x9dc5894b15829e 0x9643ff4b138f2e 0x2c4e3cb8b13162f) (w 0x14ba58cc121096d 0x1fca297c4c70ada 0x441994b139626 0xa0401f80c69637)) (q (w 0x19a63348687033e 0x9fa58ec93f0301 0x200258fc22901ba 0x8a218bc3171626) (w 0x1052589c29900ca 0x7fc5464b2187b6 0x2b12591c5970b2a 0x10bc56b4b258886)))) (q (q (q (w 0x53c3cb4b278efa 0x23ee34c88fa9653 0x18c1ff4b2b8ede 0x1fec2b087fc87ff) (w 0x2cbe483887b165b 0x1fc4598c42b1589 0x149c26f82fb1667 0x2cde17d84de966b)) (q (w 0x104c31a84c91586 0x149c59a87f507b6 0x23ec3b785f1057e 0x1a54497869b1132) (w 0x17842f28295044e 0x2ac259ac797029e 0x2ca558c71b029e 0x3e407b87170dde))) (q (q (w 0x17842938b2f09be 0x17b40a782fb0bca 0x1fc41ed8ab10ede 0x2b5c22187f5003e) (w 0x1bbe3e3877d164e 0x1bba558c70f135d 0x2cd4124824b04ae 0x244425946ef8f2e)) (q (w 0x19bc3248b0b164f 0xbc41fb4b358cda 0x1744dc42f187be 0x2c245574b3987c2) (w 0x1d2c4878909029e 0x1bbc3cb87ff0b76 0xbc459c8622955f 0x1934439863d1616))))) (q (q (q (q (w 0x16ec3a588d10c92 0x7740f1817c9677 0xbec34b83f683bb 0x1a5e0b1817c83c7) (w 0x2a5e59a8121152d 0xc5459ac2fb07f5 0x1b2c32e808d00ba 0xe259ec6290c9a)) (q (w 0x125401c4b3f864a 0x2abc3778b169683 0x2d0c54a87a69687 0x265a377c6ef155e) (w 0xf6c41949978c6a 0xc5c3778802955f 0x17c44b0876c862f 0x25863b685f08ddf))) (q (q (w 0x6b255cc2bf1571 0x12c40534b43827a 0x18c00882fb03c6 0x1c7434d86d31132) (w 0x187a258c69d0cc6 0x20021efc3df07c2 0x15844204317862e 0xc5c3fc4b459086)) (q (w 0x2d1e2658162862f 0x187a310c4cb0c41 0x2472178c63d05e2 0x131c3dd4b4989e2) (w 0xc5e18b87b09697 0x2c9c32482f110e5 0x8a40a2805d05e3 0xa6c1138b1315de)))) (q (q (q (w 0x1a6437382bd057e 0x1c4c3ad88c90ec2 0x2c5c23889d70eca 0x31c0cf8280969b) (w 0x18d43338685099a 0xfc431e86410c46 0x8a41c1814500ba 0x17644e582271626)) (q (w 0x239448786af13ae 0x96414d874b0e92 0x2d3442282590b72 0x2d3615e82bf0892) (w 0x1e9c238894513ad 0x1cfa5a6cb4d0f42 0x2d463b08b4f8d32 0x2d562388b5393ae))) (q (q (w 0x21cc3108aa70c9d 0x8b402e871b164e 0xaf415f829b029e 0x1d6c46487610d32) (w 0x11c44eb87650e26 0x5240a882f0954f 0x2c4c114805d1192 0xbc615e82bf044e)) (q (w 0x25bc116814907bd 0x21cc355825f00c6 0xbc42da8b270c92 0x1a644648713154e) (w 0x1d843ad87650dce 0xafc14d847113ae 0x104a12fc2bd0576 0x97c3fc42f1873e)))))) (q (q (q (q (q (w 0xfe212fc317169a 0xf7a2dac3e100ba 0x1aae11683f9028a 0x275c3ad88c90be1) (w 0x1a525a6c471154f 0x230657781b71182 0x8b25abc6670c79 0x2d3c3b74b5980ba)) (q (w 0x1fe25aec5f116b7 0x97e18b825f169a 0x200a5afc1030969 0x48425c425f84be) (w 0x22dc4e54b619222 0x19bc5b0887296c7 0x22225b0c76f0e22 0x19ac0634b658a86))) (q (q (w 0x2bbc1148627007e 0x40a7869696cf 0x19ac2b380c7040a 0x189c33c868d10e6) (w 0x22245b046979112 0x16ec3a5890f15de 0x2dae0a2888296d3 0x2da25b6c22715de)) (q (w 0x17b25b4c2bd057e 0xa04344819f0c7e 0x2bbc5b381450c8a 0xaf415f829b044e) (w 0x1ac44eb847514aa 0x1a5c1404b6f8ede 0xafc224851f0326 0x1ac429382bd0576)))) (q (q (q (w 0x150c3b785ed0abe 0x16ec2f6863f109a 0x11d452a82bd057e 0x1dbc14d85d913ae) (w 0x18cc3aa869b0c5e 0x1a5e5a7844916de 0xfc327850b0501 0x196433480670082)) (q (w 0x1a5a285c64310e6 0x1d845b7466996a2 0x176452a8b648d2f 0x1d564eb84750536) (w 0x295415e82bf16c2 0x1d544394b518ec2 0x136a3aac2bd057e 0x100c176817d168e))) (q (q (w 0x4d41404b61884a 0xf94063817b0c46 0x106420980810142 0x8140a78b610fea) (w 0x190433386770d22 0xa6c2a1863d0c8a 0x1fcc15e82bb057e 0x24441cf85670972)) (q (w 0x11d452a84490eaa 0x24bc14d85d913ae 0x22643178b510bda 0x1dbc34b869b0d2a) (w 0x112435887110ec2 0x4d6283819e8143 0x244423a86d90971 0x2d3c050417b964e))))) (q (q (q (q (w 0x1dac28f40a18cd2 0x19de172800e8cd3 0x253410d821d0806 0xedc25c46b1812e) (w 0x19be33788730242 0x2823b5c14b0459 0x253618b825f162e 0x142c32c800100cd)) (q (w 0x53c116450b8c86 0x22240bd8872969f 0xf41f3841482f7 0x2b5656a8a7496a3) (w 0x2844a687f304ae 0x232050c25f062e 0x11620c8413008a 0xef2046c4270d61))) (q (q (w 0x2843cb43bd88ea 0x1ac656580668143 0x17e52a886f00bd 0x1d6c34c86ad163d) (w 0xf1a437ca550ec2 0x14ac25c80a50022 0x41407f8067033e 0x195c344802d005e)) (q (w 0x51401f8b670dba 0x9f444486410c8a 0x1c4c113822904fe 0x1dcc33086990d5e) (w 0x23042f8876f0eda 0xa6c4eb85d908ea 0x41414d886e820b 0x8b401f8066820b)))) (q (q (q (w 0x6dc3208657029e 0x275c52a85d908ea 0x9fc13e88e50536 0x1dbc3b686990d5e) (w 0xa6c5ae82570be2 0x97c18b80a10f2e 0x6ec33f81828143 0x1c1a0ddc14b15de)) (q (w 0x1fe212fc47d0c4e 0xc4c19840a18142 0x200a23ec873076e 0x2b4c3c740a18142) (w 0x96412b87db10b6 0x118455346578496 0x19240718aa08cff 0x1c1e59384b501c7))) (q (q (w 0x275c437c4610fed 0x1d9e39f86330ece 0x1e5c3fc80a1062e 0x25362388a489183) (w 0x12d425983790735 0xb8c05f839b87ee 0x113c228839d0a12 0x1b9c15f83dd0c9e)) (q (w 0x1c4c3fb85ed0fe6 0x1d6c3b286bf1192 0x29264a689d70ec2 0x1e12550cb171181) (w 0x2a823c2c7cf15a6 0x28418b8a4915aa 0x2a6a3e7c8c104ae 0x11442f6839d0186))))))) (q (q (q (q (q (q (w 0x193c35f88c9089e 0xf744eb87610eb6 0x1e1c569881b08ce 0x1f3c41a87d1108a) (w 0x28418b82bf057a 0x230412b82590496 0x292649989d68f9f 0x20ec3c2894d154d)) (q (w 0x119c52447858cfe 0x1e1c569881b0be2 0x1e1441a87d1108a 0x92c12c82570f9e) (w 0x1e5c46080a1062e 0xe6c267861a8f0b 0x12cc09083950cda 0x30c06082e3096a))) (q (q (w 0x193c2278451017e 0x21245aa83dd04ae 0x1afc3b086e7107e 0x275c3b287130eb6) (w 0x2a145a940c1950a 0x30441286570f56 0xc5c05087850f56 0x3061c283d28143)) (q (w 0x30c1ce8a9b0c9d 0x1d6c35f8451089e 0x150c2ec43178ec2 0x222a1cdc29d070b) (w 0x12cc593829d06fa 0xaf415f85db0bae 0x1ac07d44cf8be2 0x28605087b08caf)))) (q (q (q (w 0x1e16488839f0661 0x1f3e15f82bd10e5 0x2c4a41dc25916c5 0x20fe12c85bb1136) (w 0x226e4808adf0ffd 0x2a5a460c055136d 0x20fc56f87530e26 0x17c415e82bf1076)) (q (w 0x5bc24c8b40907f 0x1ffa524c097048e 0x20fe3cb87f3107e 0x2a163a5890f136d) (w 0x1ffc031825712ea 0x25e614c8978952f 0x20fc3cb8a970fe5 0xb841e18ac2907f))) (q (q (w 0x18d438984130972 0xafc34a869d125e 0x2a3425c4a978be2 0xa645264aa18242) (w 0xe0c1bf8708949b 0xdcc1ac4aa79112 0x1bec1fb844f05ba 0x1c4438786e70c9e)) (q (w 0x2a7e36b83dd153e 0x2cf2542ca8515bd 0x20fc3fc4ac385c2 0x2b2e4608406907f) (w 0x102a569c87b0bd1 0x1c1c1144ad581e2 0xaf415f8299149a 0x12c03b4b1f8be2))))) (q (q (q (q (w 0x14bc2b74b3d81e2 0x14be018872f029e 0x244c20c809f136d 0x2a9c259409f873e) (w 0xaf415f8a8d0f9e 0x20ec2f685f10ace 0x25e43a987131212 0x9644ba874b121e)) (q (w 0x1bf41708412936f 0x2a9e040861f07ca 0x20ec15e82bf0a5d 0x1d2c48789791212) (w 0x1fd404f825912ea 0x243c12c85f10bda 0x1c4c3a4892f0e96 0x13b204fc9750ea6))) (q (q (w 0xc8c01c852f82de 0x2d0610e821b001e 0x2d025a9c367001d 0x126424a8b418abe) (w 0x24e43e385ed013e 0x2d560088784813f 0x45c5aa88b90fe1 0x128c2f683930952)) (q (w 0x2bb40a2822696ab 0xdc4227845304f6 0x1f3c444845f0966 0x26dc04f87f716aa) (w 0x1bec369871312f2 0x1d2c3a88753121e 0x17c415e89751076 0x12645a0409f84b2)))) (q (q (q (w 0x19b432d80450fea 0xe4c1cf89130242 0x12d213dc7c70bda 0x19cc09084b906f6) (w 0x2c7c5b4827b0c86 0x2404487892f0e26 0x2b7c3a587490ea6 0x96415e82bf1272)) (q (w 0x2c9c4ef427b8be2 0x2c7c5b4845f096a 0x1d4c480890f0e26 0xaf415f8adf0e96) (w 0x9ec3fb82590be2 0x2c6204fc83f013e 0x45422d427b951a 0x2a041b384ab0cb7))) (q (q (w 0x27e04f87969077 0x24ea41fcb3d08b5 0x20ec007491382ba 0x20ee524821d0436) (w 0x114420a80c31571 0x1c3c22f86f30df6 0x1f3c55088890e22 0xafc15e86430ce6)) (q (w 0x1acc140497587c6 0x114428f87030326 0x118c14c80bf10f6 0x1bec22b46b381b2) (w 0x30c5a883590de2 0x52c11680670006 0x25d454b8021052e 0x1b5c32a89951272)))))) (q (q (q (q (q (w 0x19cc09083e30f9e 0xaf42f685670c86 0x115a381c5f1057e 0x1acc381497586b2) (w 0x27c3ff46b387c6 0x11441ba8456813f 0x1c0e05f845086eb 0x261638482951309)) (q (w 0x26de2c285870071 0x29c0528057011d 0x27c3fc408f8022 0x29e15d8896813f) (w 0x27e04f887f0ffd 0x12e223fc38308fd 0x39e1e189af01ce 0x2c6c17688c10815))) (q (q (w 0x1dbc36886990786 0x118c38148c184ae 0x11cc03289a48e07 0x2cf450284aa952f) (w 0x2a041b3845b022a 0x1fec10e821b001e 0x18243fe89951543 0x17b42af880114ee)) (q (w 0x20ee41d87fa9573 0x29dc3fe8267132a 0x20042f6855f0c12 0x2ae615c82771572) (w 0x2a862af85611541 0x10dc1768b1b0fe1 0x8a402a84070816 0x2c8c29385e9052a)))) (q (q (q (w 0x2744bc8a8d1542 0x2b2a56fcaef04ee 0x1ff456f877d0876 0xaf415f860914ea) (w 0x1dbc36886991002 0x27c55c87710e6e 0x158441d4adf8142 0xa5c3b5483b8abe)) (q (w 0x17a42938b228ed7 0x53c11682950532 0x101c02a883b0ed6 0x29d43be87fd0876) (w 0xafc15c82770c12 0x2b7c40082570492 0x1dbc3b886990e6e 0x1dae04f80a11572))) (q (q (w 0xcc241dcaa10ff9 0x1a9436882391226 0x441e185f10ede 0x1f1c138872d0fe2) (w 0x27412b87fd1076 0x28404f860904ee 0x29b422d49138abe 0x1cb403880690e7a)) (q (w 0x10ec13387fb080e 0x9dc3fe883b0ac2 0x20ee14a85e88e7b 0x1c41148aa1965e) (w 0x10ec125840700aa 0x1dbc34c877d0f8e 0x1824489873d0be2 0x2b2a39ec0a1013e))))) (q (q (q (q (w 0x11fc2ca491384ae 0x10dc3f883c3135e 0x95c4bc8aef1226 0x8b223fc44907de) (w 0x154176814f130a 0x1df421d84070806 0x1cdc38987fd08fe 0x1dc43b9871b0d32)) (q (w 0x182439e85ef0ede 0x20043b5809f0142 0x170c12084e688ff 0x1b4417c8b1a8483) (w 0x22245468af30e22 0xbe612b897915de 0xcc4187814f1639 0xf0c34d862f0da6))) (q (q (w 0x1cb43f8801105f2 0x157c2b387cf0482 0xaf43fb87fd0bda 0x29d412b8609057e) (w 0xe8c1eb473d8be2 0x2bcc08e888a8ed7 0x1cb43f883c30972 0x157c2b385690482)) (q (w 0x89a08ec6090ffa 0x1a640a789139076 0x1c224c2c2570ede 0x16541d9834f05da) (w 0x2ae429389849573 0x1dc439b876f0e36 0x261621b84f50ffa 0x1ff44c288c10fe1)))) (q (q (q (w 0x1fc417c88729183 0x9c411d872d0106 0x15a408e8a750f8e 0x1ff400d88c10ace) (w 0x1c4c4bc8aef0fee 0x1dbc3b986990d4a 0x182404e82570e7a 0x1fd2041c0a1013e)) (q (w 0x157c3fd808d0d66 0x1df42f68a77132a 0x20c1f782770fee 0x28404f86090ffa) (w 0xbe651c80ba823b 0x1540388aa10459 0x7c3f883c305f2 0x10ec133814f0e5a))) (q (q (w 0x1cf6133872c8d67 0x8b2460c5290ff5 0x149c02a814f1076 0x1fc41e1859505f2) (w 0x99c359873d003e 0x13a217cc43b0d32 0x22e43fa83e30e72 0x1ace3b786f309ea)) (q (w 0x189a39cc55f09cd 0x46c32c84b708be 0xf414c80b500ce 0x1f4115822700aa) (w 0x7c3f883c3029e 0x2bbc03e815d0d66 0x1f1c125823b0472 0x1df421d82f914ea))))))))) (q (q (q (q (q (q (q (q (w 0x1dc439b86a50fee 0x1a643fe87730e26 0x4741f786090ede 0x20e04f80a10106) (w 0x95c4bc8aef1111 0xbe635f870c823b 0x20e23f80831001 0x13940b6831b0e09)) (q (w 0x17b42af84f509ce 0x12de2f8847f94ea 0x2c2c10081bb0b35 0xf0c3888735135e) (w 0x47417b8b1a8377 0x1f3c0dd86990da2 0x4412b85ed0ace 0x17c43f987f10786))) (q (q (w 0x2aa43f941bb896e 0x1ff40dd876f0d32 0x39c09041bb84ae 0x11225bc3c30972) (w 0x1bcc3278b211586 0xf6c25b87110dce 0x2924336865d0fea 0x1fc4324864d04ce)) (q (w 0x11fc2b387f30efa 0x29dc15c82bf057a 0x9dc49c85f10bda 0x19cc13d447f8ffa) (w 0x9ee43986431616 0x99c32ec4430e29 0x19ba359c77d0cdb 0xb8418a47059616)))) (q (q (q (w 0x11425b86fd05c3 0x1b2c52487f507b6 0x190c314865f0ce6 0x1c1225bc77d0ace) (w 0x26bc2cc84730402 0x1c163be865d0fe2 0x1c141e1865d0fe1 0xaf453a8267096e)) (q (w 0x1df415c82bf0576 0x1c1611c87c6896f 0x1ce42e7815d04ce 0x273238ac44309ea) (w 0x1fd43e38097085e 0x46c0808b210476 0x7c3f883c30972 0x159c2b4827b0e2a))) (q (q (w 0xf6c377427b8efa 0x8ec03e88b30fea 0x1dbc35286b30f8e 0x3fc14a827e8d67) (w 0x7fc293866f0bd2 0x12e42cc85951616 0x1acc3f883c3135e 0x1a645778b1304f6)) (q (w 0x1abc3b786f30d4a 0x1c4c3b887370eda 0x10bc05c427b8ee6 0x40459087f5012e) (w 0x12e4239811b13be 0x7c3f883c3135e 0x1df42b385690cba 0x19be124865c88e7))))) (q (q (q (q (w 0x17a4199829507e9 0x16540bc81770a4e 0x1fc41e189af0b32 0x92c3e384730cde) (w 0x1db425b827b0492 0x1dbc37986d10d32 0x1dcc38987710e6e 0x11fc3fe87f30efa)) (q (w 0x2a7c43941798376 0xafc15e8aa30ace 0x11742f885ed132a 0x1fdc1ee845d154a) (w 0x18240bc87fd0fe6 0x6ee27a891c82f3 0x200213dc3db0825 0x27c050808302f2))) (q (q (w 0x1e143aa40838f2e 0x1d845b7869b0da6 0xfd614d892c82f3 0x2d3a239c92f0d99) (w 0x275a23fc40700aa 0x273c25944b788c2 0x19be230859993ae 0x23ac2af824114e9)) (q (w 0x11f2120c73f0d2a 0x95c34b811d0da2 0x11d400882bd057e 0x23240bc447d93ae) (w 0x95c23e86950d32 0xf9420941798022 0x2b845b6839f08fb 0x8a457783bd00ae)))) (q (q (q (w 0x1d9434c86f30e26 0x1fd43f881790ec2 0x13bc2e78425086e 0x17e12b805f0536) (w 0x90402f8b5b0bd9 0x95c3b382570892 0x1db4472810480bf 0x95c02f867f0be2)) (q (w 0x13bc2e7405f87de 0x1df421d8267020b 0x10ec23f417994ea 0x17c43b786990efa) (w 0x185414d805f02f2 0x20c2e9809f0142 0x27e12b896680bf 0x2c9c3e787070d55))) (q (q (w 0x1a644648713013e 0x1d843ad87650dce 0xaf43f9847113ae 0x1fca04fc29b057e) (w 0x20c02f809f169a 0x20e3ae876c80bf 0x188202fc05f0f2d 0x1fe204fc14f16b2)) (q (w 0x20c2f8405f80be 0x28609c81348107 0x100a09ac427080d 0xc4423e41398846) (w 0x90602f880282f3 0x102a188c63b0c81 0x9043d8447f967a 0x22240a68a368483)))))) (q (q (q (q (q (w 0xe1c183467f8d86 0x1aae201869785ce 0x1c4c4d28adb1641 0x2c82359c6e70de6) (w 0x1b3637986e713ea 0xa7429fc53f0bb1 0x27ac1de863c8da3 0xa7c2ed46ef8e22)) (q (w 0x15c310470788ee 0x53c29c822b09b2 0x13645a381808e2b 0x2b8438a8539002a) (w 0x272c0a78b150532 0x19ec484890f0c5e 0x19343a587510c76 0x1ff42b385b90f9e))) (q (q (w 0xca42f687ff152a 0x18ee15e82bb057e 0x1dbc4808aff0ffd 0x226c3b7463b8c76) (w 0x60231dc63b0be2 0x10440a286fd026e 0x2940478331154e 0x25e408e8123077e)) (q (w 0x23e48782590022 0x23a052c50309c9 0x1f3c321865f0ce6 0x17b415f82bd0ace) (w 0x232433185f11272 0x1fc431786d3125e 0x1d2c3a887490ea6 0xc8c385408f8b72)))) (q (q (q (w 0xc3c02287f5023b 0x159c321865f014a 0x29dc15f82bd0abe 0x23242f889390bda) (w 0x16e40478749125e 0x12bc13b87fd0ffe 0x116120863b162e 0x23e17e85390e11)) (q (w 0x1312052c5610bdd 0xbec4bd412381ea 0xcc62b485ee8303 0x1cdc2ca43bf857a) (w 0x18ee44c86468823 0x222402e808f0c42 0x53c5778b130456 0x190e263864e811f))) (q (q (w 0x25ec32fc9231329 0x123c24580388cc7 0x11602287968ce7 0x278a38ac8d507f5) (w 0xe941ea473d829e 0x2cbc07b84c50eab 0x2b142f285e1145a 0x95c595860b0bda)) (q (w 0x1d760a7860b04ee 0x1f1c3b7824b11f5 0x53c3ae8ad714ee 0x2daa3aec60b04ee) (w 0x2bbc17b82dd0102 0xfec051822b12f2 0x1b9c33086990c9e 0x441ed806304ae))))) (q (q (q (q (w 0xbec38a808e85bb 0x17c42f685670f9e 0x18c1ed82dd0ede 0x1fcc3fa87f104ae) (w 0x10cc214843d0efa 0x20043fe875d0882 0x18d2022c0450482 0x18c59a408f8c42)) (q (w 0x23c43942dd87b6 0x19860e982b0811f 0xe2c2e4834307a9 0x182c20684c5074a) (w 0x1d7638e86508687 0x19a022c0450f2d 0x113a3b3c0c3017e 0x2b823c2c75b0d7e))) (q (q (w 0x5fa3e7c46b08da 0x80417f859b0656 0x16c0b1850b0042 0x193436186210cf6) (w 0x1a64116868110e6 0x136426484cb0e12 0x25d202dc71b029e 0x1b5c18b876706fe)) (q (w 0x1cdc439805b0caa 0x1d6c35f86ad0ec6 0x16c43848699045a 0x1c6c0a784d90992) (w 0xafc14d85370ec2 0x1d3c12b82bd0576 0x23242f68567132a 0x27c26c405b8eb6)))) (q (q (q (w 0xafc439814f0a6e 0x1d8434c871b057a 0x23242f685670536 0x1ff41fa805b0eb6) (w 0x16e14d87fd0106 0x112041c6650df1 0xf6c318404580b6 0x159c189893080b7)) (q (w 0x4cc0da819e813f 0x6d6022879682ff 0x114215ec60d0bc9 0x15cc273431787ba) (w 0x5a4132818c8a17 0x8ec0f0823c831b 0x8a446a83f88c63 0x1a0614d84670ccb))) (q (q (w 0xe12356c4cb0df9 0x52444043858542 0x1d9e265864e8d87 0xd0a440c63b09ad) (w 0x4aa1a1c0f701f2 0xe34087c4c5021e 0x17940e983430056 0x1a6411343438bc2)) (q (w 0xf1433f86dc9137 0x131c31d873c8cff 0x22ce48487328c77 0x23562ca88c50b71) (w 0xfea475c6fd0d45 0x23ee1ed80630dd6 0xaa496c3dd15d1 0xaa41558931871e))))))) (q (q (q (q (q (q (w 0x25d62f289678bc2 0xabc0154985961e 0x942ad42ad855a 0x5444cd455b804e) (w 0x273e2108406939b 0x29fa4f1c3a908b5 0x22444b749f58b0a 0x28e61ed8891936a)) (q (w 0x173a524c6350eb5 0x160c2fd4a9f8a02 0xd2c3b5834e9543 0x18c4d689b48ed7) (w 0xbec47d49ad87b6 0x2a8e3b085d891f7 0x28a3a3c7470451 0x9bc2e640838106))) (q (q (w 0x1c52552c42f0147 0xbec457822b0b62 0x12c41154715829e 0x132c30d44b1829e) (w 0x236453b48af8992 0x46408a8292954f 0x2ae60a787189553 0x9640a784c70e31)) (q (w 0x1bf426883f69587 0x15cc5a444d191a2 0x239426885d69597 0x2b6e1f1886c89a3) (w 0x17ba56fc1a90a3d 0x188a574c2c1149e 0x3a44d24aed8292 0x18d43a44aff81da)))) (q (q (q (w 0x189c35a82a49617 0x1ad60458414854b 0x176a58ac4c710d9 0xb6c1ab4b17928a) (w 0xd5e150853e85b7 0x1504384837f0bad 0x2c661ce84568a7f 0x13b258dc56b0c91)) (q (w 0x18c2584b1d82e2 0x22461ee88908963 0x1bae03186eb12e1 0x144a4b8c4fd04e1) (w 0x13dc2e74b1f8a4e 0x2cae18984129647 0x13aa597c1f905a9 0x119c1fc4b3582ce))) (q (q (w 0x182448b4b4187ba 0x2d360438b20968f 0x17c21f0c3e10df9 0x13dc0c64b4f8206) (w 0xd942bb851c831b 0x2d6623889b096ab 0x2d6e17784c909b5 0x1ba617d86e90e29)) (q (w 0x17ea5aec4f3123d 0x161c56f4b618bfe 0x1ba603186e895bf 0x10f45624b6387b6) (w 0x13ec21e85c8958b 0x2d9e0a4822a96cb 0x5360a681471105 0x1b0e17e82f50d85))))) (q (q (q (q (w 0x13b25b4c6010bc1 0x93c46f4b6b8b06 0x2db607980d291bf 0x1da585cb0b0b6d) (w 0x131c5854b6f8872 0x2dce208875096e3 0x11f25bac38f060d 0x3e403b42d985b2)) (q (w 0xf0423784b288fb 0x8e42af893e96ef 0x25ea49fc2bb10f2 0x15725bcc5b9113a) (w 0x1394276817109e6 0x84c53f838905d2 0x85c10a800f0422 0x22e408b809896f7))) (q (q (w 0xedc072888a96fb 0xede1de84b3096a 0xa8416286b70c79 0x59c27342c58536) (w 0x21ea5bfc4f30d6f 0xaac4834a1f943e 0x2a725c0c5e50bc2 0x115c227810701c2)) (q (w 0x21cc31086fc953b 0xe74083803f03ca 0x1bec22783170be2 0x1b3e1f486ce9707) (w 0x1bf25c2c4250805 0x9b400d4b8789a6 0xa7c31e4b8984d6 0x2e2e2eb85db0a7a)))) (q (q (q (w 0xcc25c6c4f7119d 0x884007433183b6 0xc525c8c21f171f 0xe7e2f68413073e) (w 0x172a286c5290a19 0x2e5627e8b9384ca 0x14725cbc2110f8d 0x1cc2034b9985d2)) (q (w 0x2e4024809a9737 0x22cc26b4b9d8176 0x22ce1e182fb0b2a 0x175a5cfc0d108b5) (w 0x14ac4384ba188ce 0x2e8e29b896490e3 0x175a5d2c069088d 0x15042eb4ba788d6))) (q (q (w 0x2eae14d82289753 0x136a5d6c52d09b1 0x17925d7c5b7113a 0x14a44d04bb18c02) (w 0x13940c485029767 0x18c4b6418989da 0x24bc46488f2976b 0x15a416085ee91e7)) (q (w 0x2ee61e2859a976f 0xfda5ddc2670b9d 0x176a17bc47905ee 0x18ac3784bbd88f6) (w 0x2efe08484148c57 0x240694bc18be2 0x14ee29d863c9787 0x104a09dc13b02ad)))))) (q (q (q (q (q (w 0x55e1ed84710c56 0x1da315c43b0209 0x131c5d94bc58016 0x2f1e37e86f09767) (w 0x4c6265813109b1 0x2f2617d84711745 0x101a349c6930405 0xa9c2f44bcb8872)) (q (w 0x2f3e1ed89f2979b 0x5c23a1c7431369 0xa6c2ec4bd1827e 0x18c126822897a7) (w 0x2f5e14d874697ab 0x1ace3b086b30ec9 0x26c25ecc00900ed 0x11842594bdb91a2))) (q (q (w 0x2f7e15d823897bb 0x2825a1c1ef1685 0x15fc5bf40a1836e 0x2a061d88a80836f) (w 0x1a171c2e31575 0x131c286400785be 0x26b612689ac8a1b 0x17a55cc2591571)) (q (w 0x8940da405f8bd6 0x1162f58044836b 0x2732162c2a30589 0x89402f45318a62) (w 0x6d62f581b480bf 0x12c2340c3dd0d01 0x5cc02244b184ae 0x27360fb8038808b)))) (q (q (q (w 0x2aee166858b0bf5 0x20d215bc0f9056d 0x25364a6881b08ce 0x175c5bfc5370ff9) (w 0x2f8e29b87e897c3 0x175a5f2c14f0f29 0x2f9e1ed8a499492 0xd945f4c367064d)) (q (w 0x29a62638a6897d7 0x124c5f6c58d0071 0xe744b14bef8762 0x17c42f6844f03ca) (w 0x139a1cec8c90d7e 0x11c44b24bf182de 0x70c1074965898e 0x246048800e8387))) (q (q (w 0x8fa5f9c5b113e5 0xaec4f04bf58576 0x3061d080c093c3 0x4aa1d0c8e512fd) (w 0x87c007412b81ea 0x2fe627b84e697ef 0x2fee1d382e906d1 0xc1a50fca1f0bc1)) (q (w 0x2ff6203840b0862 0x13a427281f702e1 0x3006024809897ff 0x6a601c87b0a3d) (w 0x13d41a483470886 0x3016238896a8693 0x301e0e981d10469 0x2eb2604c49d0071))))) (q (q (q (q (w 0x109c2044bad898e 0x30362a385209817 0x2f2a607c1c10549 0x15e401c4c1180d2) (w 0x18345c045778aee 0x305608a80389827 0xaa60bc5ff1701 0x306e1558c198552)) (q (w 0xe260ec58d0bf5 0x19245c541a7834e 0x23c415f86d10f9e 0x239446483bf11ea) (w 0x264a3e7c74b0e92 0x2b8c2744c1f8a4e 0x194c2f04ae389ce 0x233439f46538bca))) (q (q (w 0x249c2594c218e7a 0x289a493c45d05f6 0x1f1a27dc43709f6 0x173a12ac77d04aa) (w 0x308e280843704ca 0x28145c280f91261 0xf7422e89b89263 0x16942d181d49373)) (q (w 0x2c6e2b68b1a984b 0xc9a613c435080d 0x13e427543a38746 0x30ae4728a3e9853) (w 0x83a33ac6750c81 0x7362d785a7039a 0x30b62be857f0071 0x22861d881191141)))) (q (q (q (w 0x3c617c32309d9 0x30ce191800e9863 0x18c3ee86811001 0x30d604982468d03) (w 0xc6c4334c37859e 0x12f42014c3989f2 0x30f616780389877 0x1cf25b0c58116c1)) (q (w 0x9642df874b1212 0x127c2508bec987f 0x281e50385fa97db 0x2fb624f84a117da) (w 0x8740b7821b1861 0x2fb42fa8a031863 0x17fc3294bed893e 0x30a618f8c289883))) (q (q (w 0x2e6a567c0bf159d 0x160c48e4427884e 0xfdc1ee88269887 0x22dc1144c459362) (w 0x311e2058055116f 0x278c624c9fd08b5 0x1bc435187429897 0x1d0e29b89a08d47)) (q (w 0x22024d0c38b0989 0x313e2948c4d898e 0x3146088804f0135 0x97a16ac1f505a9) (w 0x84c59e4c5386f6 0x1eec4308b7898ab 0x21863df87ad0f7a 0x175c3f984710ff1)))))))) (q (q (q (q (q (q (q (w 0x316660d85e898af 0x213262dc47110e1 0x2eba438c8d310e2 0x185c2f04c5d898e) (w 0x214c56187bc98bf 0x2112630c84b0f4a 0x214c426882118b6 0x1eac0a78bae98b7)) (q (w 0x29aa5d7c7c310b6 0x216c42e85b7113a 0x21345348858913b 0x126c1694a698b6e) (w 0x29ae10f8037006a 0x318e3f183db0fc1 0x20b2438c47110e1 0x1ea632c81f07b6))) (q (q (w 0x1ee05b80b901ea 0x213a05cc13f09d9 0x101a4bdc85512f6 0x3c40694c67868a) (w 0x24069845a98d3 0x23245664c6b8232 0xad40138c6a959b 0x1efa635c00d0616)) (q (w 0x7c428f4c6d808a 0x16dc3ff4c6f83f2 0x31ce12a85b898e3 0x2994427852910a9) (w 0x31ae10f8c6a98eb 0x31a40138c67060d 0x340048c4b01a6 0x31ae637803318d6)))) (q (q (q (w 0x1732485c0111215 0x106c1934c778c2a 0x464635803898f3 0x248c5d64a6b94d6) (w 0x248e42d884d0be2 0xc22535c21f14d5 0x16b2635c33905ca 0x2c3a24c7b8716)) (q (w 0x17623a2c309061a 0x31ac2764c7d94ca 0x20bc1ed8c5a98d7 0x31aa62dc82110b2) (w 0x31a2635c1f503f2 0x2db42f4404b8096 0x21242638bc898d3 0x214440a885d10ae))) (q (q (w 0x224c1694c7f904a 0x1ffa635cc6b0232 0x2b343a44c8190c6 0xa3422d4acd8b72) (w 0x31ae6358c83856a 0x116c642c0d1001d 0x2c7627b8b1c990f 0x2ebe42884c7175d)) (q (w 0x13b2644c053001d 0x17e448d8c8905ca 0x29ac62581130936 0x17e63a88c708227) (w 0x101a644c2e5064d 0x13b2645cc4b0096 0xdc2558c8b0836 0x322e19c8c888837))))) (q (q (q (q (w 0x13b2646c06d001d 0x106c24180371916 0x46416981f903ea 0x29a2089c11318d6) (w 0x17c43b7871b1202 0x2f943d7441b913a 0x2f9607989e694d3 0x312a20dc2ed0835)) (q (w 0xb42089c113051a 0x1143e042d1806e 0x1163f6885d0f52 0x1fac42d8c6d0f4d) (w 0xe41d48b9e98d7 0x323e637811298db 0x46416981191126 0xa3c22d42d3991e))) (q (q (w 0x320c169428f8a42 0x1a5c450828e9907 0xa3c180800e851f 0x323c636811314d6) (w 0x44e641811905a6 0x13b2147c94b14cd 0x2a543ff42d382d2 0x29ae14d87b09297)) (q (w 0x85c636c215001d 0x237646e89b09907 0x246c01c81f909d9 0x1fba647c119092a) (w 0x46401c4c918482 0x325610f81589927 0x224a64bc1a50a45 0x84c64a48938592)))) (q (q (q (w 0x32664d787f0992b 0x1f0264dc96b0ff5 0x326c4004c9d829e 0x2a245334c9f91ca) (w 0x14c5364a898fa6 0x328e0138ca188b6 0x13c4652c697060e 0x32a608a804a994f)) (q (w 0x3a655cc4b080e 0x32342034cad80d6 0x32c6026800e995f 0x32a422d4cb3880e) (w 0x32de656802a996b 0x147a65cc5ed1005 0x12400741a7834e 0xa6c1404cbb883e))) (q (q (w 0x32fe12087dc997b 0x12a660c6190bf5 0x330e6258407093a 0xad618582b51945) (w 0xad2651c3ab13f9 0x329c28183451956 0xc2627c8308856b 0xc1c4f3c02713cd)) (q (w 0x312c6558115068a 0x210215ac2b50612 0x16c4425881d10e2 0x24244bd84d714ce) (w 0x121c62d85b70e96 0x13b2184cc7505da 0x2d0a438c58d02ce 0x26dc28f84ed0346)))))) (q (q (q (q (q (w 0x25ee52d84990072 0x2f8c26f8259118d 0x31ac3ca8a690f5e 0x2daa3d7c0450482) (w 0x2a8424e85f50cd2 0x320c3d7466994b6 0xbb428183390cd2 0x1ebe15a8ca70226)) (q (w 0x147422d85871829 0x231e27c8a5b0d2e 0x68e2c581a30a3d 0x275e3f489d70f79) (w 0x208c3e086830f19 0x162c01c46839062 0xad446387ae982b 0x316e0f784ec8f5f))) (q (q (w 0x322c01c85870a3e 0x1ebc635c483090a 0x7cc29142b5856a 0x122415a4cc58a3a) (w 0x279c18542b58f5e 0x116c5f285e88617 0x1ebe15a849b13fa 0x1ebc15a8ca718bd)) (q (w 0x32ac25e85e08f5f 0x12144fe845b0616 0x12aa185c2b50f5e 0x140c19c897b0cd2) (w 0x329c0898a5b118e 0x1d2463946698616 0xc2c63586688f5f 0x185a334c49d0617)))) (q (q (q (w 0xc2c2f086690912 0x3a15ac2b5194e 0x1fea185c03902d6 0x3ac46945078a0e) (w 0x19d40a94669928e 0x19d613980b282a7 0xa0413f81df033d 0x20ac4da878884ff)) (q (w 0x116c24d89fc918f 0x279e038840692f7 0x209262fc9950fd1 0x11c43f04aaf955e) (w 0x3a635c7ed0fca 0x6d43dd404f809e 0x6d43de4ca78fce 0x317c3f34cc78fd2))) (q (q (w 0x2d6440e4a6f94de 0x317e427882b1082 0x1fca664c4351735 0x175a665c7f507b6) (w 0x29ac3ee4ccd94ca 0x210a668c5db199f 0x3292669c85508e2 0x1ec215ac2b509ea)) (q (w 0xd40254ca5836a 0x12e65a8c4b13fa 0x200c66acca50fb9 0x33663b78a7699af) (w 0x101a66dc6971969 0xdc2534cdd996a 0x337e6628038894f 0x317e3a588d118bd))))) (q (q (q (q (w 0x2072670c8e518f9 0x14b43fd4ce388e2 0x207a673ca3b19cb 0x32743d44cd399a6) (w 0xeb41d884ec993b 0x1f4c0a788de99d3 0x33ae42687bb0f46 0x299c64ec52d1939)) (q (w 0x1d2c4848c5d98ba 0x2e3c15a4ced8b6e 0x321a15ac2b5043e 0x180c50b4c879622) (w 0x1f5451c878a99df 0x1ef4416881f19a6 0x196c52d8cde99a7 0x7cc63d802a94b7))) (q (q (w 0x2f446744c7b8342 0x75266fc0390432 0x82666f820918f6 0x31ee01c817119d1) (w 0x7a42764cdf801a 0x337c2bf85ad19e3 0x824015838b0432 0xa1c006815905ca)) (q (w 0x196c22d80cd09e6 0x2002104c2b505ce 0x94c3cb4cf399ce 0x33ce67982538f8e) (w 0x1bba104c2130411 0x2034420856f0e52 0x17b40f28c5d109e 0x1d2448089091192)))) (q (q (q (w 0x1c9262ec5b70e96 0x1c4c3778513077a 0x1c5c38f871b0e46 0x211429684c70e12) (w 0x216442688110f4e 0x106c44e8c5d0f7e 0x68401c8393090a 0xac0d981d50326)) (q (w 0x56416b82ed0892 0x28c41db43bd801a 0x33ac3e9838508e2 0x213c406881d1082) (w 0x327426d441b8f76 0x242420d84c714ce 0x1d24464874b11ca 0x106e54987530e26))) (q (q (w 0x1fd43f98b4d0ef9 0x9cc5ce86831512 0x106c24184bd0982 0x1d2448488d1125e) (w 0x2ebc00f8a930e96 0x1a0e58d85ec8837 0xa8415188c90c7a 0x248c4dd87170586)) (q (w 0x53c263824b175a 0x204441087a70fae 0x106c3df8859109a 0x2ebc10c8cdf03ae) (w 0xbb41de836f0606 0x169406682130b22 0x1ffa1dec4f309e2 0xe40fd816f19e6))))))) (q (q (q (q (q (q (w 0xa541448613090a 0x167c2d284f3077a 0x196c22d81130412 0x82615a82e714b6) (w 0xa263fd89950ff9 0x16dc3a483bd9192 0x214c32f8a668837 0x200c144887f109a)) (q (w 0x296c176820918ea 0x3092104c2b505ce 0xc0c0158287192a 0x23a4173845b019a) (w 0x33b462f465f89e6 0x197c10987ff0b6e 0x160427984ed03de 0xe4172811305da))) (q (q (w 0x125c243865b0936 0xad41738a5b0412 0x1c7e43885028cbf 0xe432f83090602) (w 0xb94104849b092e 0xad41738a5b0cb6 0x17a41818c188413 0x1ed40a7879a8613)) (q (w 0x82414385e88cbf 0x82615a82e708b6 0x1c960f781f309d9 0x1e9e26385611165) (w 0x299c3fd47b58a52 0x22763a5890910ff 0x24244008ce510fd 0x21fe17685b70e96)))) (q (q (q (w 0x14b42fc889914cd 0xbb443f8859109a 0x17e615a82e714b6 0x17e422d865b18d1) (w 0xad4173800b0412 0x17e6263884e8413 0xe23a2c74508b5 0x82243fc49b19de)) (q (w 0x2d8c3c4492389de 0x1e8c41587bb103a 0x1c243d149bb901a 0x7b46784a8994ce) (w 0x6841438c9503aa 0xb94181802b09ee 0x2a2453387ba8343 0x1dbc549c71b1513))) (q (q (w 0xa244014b6398ea 0xbb41098b63175f 0x248c27b84871833 0xad41738a5b0412) (w 0xb940068b1c984b 0x2a4e549876098bb 0x211a62fcce31081 0x213c40988230f4e)) (q (w 0x1f4423887ca8f4f 0x82427b8c1898d3 0xad4173892314b6 0x2a4e5498c569833) (w 0x1ea442384b10f19 0x1ec454988131046 0x170c0b78b9d0426 0x163460e84ed0b82))))) (q (q (q (q (w 0xbb427a8c75003e 0xe40d084f705ca 0x28ac60c849b092e 0x248c52d82090226) (w 0xb9c22d80cd0cb6 0xe20d0cc25056a 0x2e762428a938912 0x9427b8a5f197d)) (q (w 0x32ac5368b6d0b8e 0x306622d865b196a 0x1f92612c3b10b1d 0x329c66387df126e) (w 0x84463a8c910482 0x309427b8c5d09ea 0x10cc65547df973a 0x24de173800b1832))) (q (q (w 0xb9c27a80330e89 0x21523a2c9370fbe 0x8223d3cc750f4e 0xad41738a5b0e8a) (w 0x30723a2c1a11246 0x9c1868cc30b82 0xe427a897b14da 0x6843a2849b093a)) (q (w 0x296c104800b0226 0x2db2089c2b505ce 0x17a422d865b050e 0x82621d8b9a8343) (w 0x2c17381a10225 0x21c444a4113856a 0x127460e8038856b 0x13d418647458936)))) (q (q (q (w 0x206c1e188048fbf 0x19d600f867490ab 0x1fea491ca751005 0x1cc2234937898e) (w 0x176a039c4030816 0x2dbc2014a758542 0xf0c2084b6d8816 0x2dbe14d827c8823)) (q (w 0x8d260cc0750815 0x10e4432423580de 0x11ec23c863c90cb 0x317651a87dc984b) (w 0x8d6124823504b9 0x212c4208aeb0b29 0x2bae036840a84bb 0x2cf2648c14f1759))) (q (q (w 0x135a64ac40b0872 0x176a64ec2fd0a82 0x2ea257fc47b15fe 0xa8c5de4ba988ea) (w 0x329e3068b00977b 0x5f2661c38309ad 0x7742f781db03c2 0x77615685e883b7)) (q (w 0xe420f0c069001d 0x15241af83cd060a 0x3d607a8406879b 0x319e60c807518cd) (w 0x1b7c43983c71345 0xcca011c0231112 0x15e40d340138026 0x1fca0d3cb550072)))))) (q (q (q (q (q (w 0xe1431e433388e2 0x268e2108402878f 0x1bf2009c6390025 0x18e6484890f1612) (w 0x27ec0798c4b0815 0x179458085e1120e 0x2d560f385ac9613 0x2e6a0d3ca57034d)) (q (w 0x27ec2f04cc78872 0x1bc0948a5099bf 0x1432134c43f04d2 0x29461a8876d0c96) (w 0x338e3a488c91329 0x16e2572c6fd15c9 0x1a4c36f4ce399c6 0x1b7e1ed8ae48d27))) (q (q (w 0x102a572c88f0bc9 0xe3c1c48ced996a 0x17942f082a7055a 0x1b0e02e86c299df) (w 0xaa5e5c0711795 0xd9c52d4c6798ce 0x33c6105803894b7 0x1f74535ca6b0bb1)) (q (w 0x33d63a588e519e7 0x1fcc602cc050ff1 0x200467bcc9b18be 0xb342fd4cf991ca) (w 0x213a67ec58119f7 0x16042fd4c5f98be 0x275e49289d699ff 0x20c4680c3db0c69)))) (q (q (q (w 0xdfc6614d039046 0x325664a84029987 0x17a2168c03505a1 0x267c3fa4d059466) (w 0x341e5d987fc933f 0x1df2684c3ab06d5 0x26fe3f987b1137e 0x1b0a5f3c47117cd)) (q (w 0x2c04c46c380ca 0x342e22089348133 0x2202568c44115a1 0xbec40a4d0d85f6) (w 0x24cc4c44d0f904a 0x344e21984029a23 0x194a03cc04d00f1 0x1e46034d158c12))) (q (q (w 0x1eac258878e80f3 0x1eea68bc7c3102a 0x18ec3cb47bb8a52 0x1fc41ff877c9a33) (w 0x346e13785ce87ff 0x1b7c4184d1d885e 0x2fcc5e446df90ba 0x228e451881c9793)) (q (w 0x172a5f9c24d0ef9 0x95c3744d1f8c1e 0xd1a690c3db0dd3 0x29aa691c30f0766) (w 0x9842e54d2596fe 0x34a613785ca9a4f 0x2eea695c26f0ba1 0x9b42e84bbb8882))))) (q (q (q (q (w 0x11046954d2d8882 0x26361f3898c9a57 0x1e92459c5291165 0x1ef43c5880f0962) (w 0x34c621785ce9a5f 0x1fe43fd88b30fe1 0x34ce1c485589167 0x34d63be8b4d0f8d)) (q (w 0x9fa4cfc99f0ffd 0xa1c5f24d37807e 0xb6e1b982da97cb 0x320263cc3ad18f1) (w 0x5bc59f4d39844a 0x24c60e98930967f 0x2ffa449c1191125 0x8d45484d3b801a))) (q (q (w 0x32ae6558402846b 0x249a1a1c4330685 0xe245fd492787b6 0xe40f8852518de) (w 0x4645fdc91b09da 0x34f624384910bf6 0x194a69fc5830c0a 0x12845fd4d418c1a)) (q (w 0x160c24b8aa1093e 0x323e1918c8e97f7 0xd0a6a1c4af00bd 0x1b445c543438c16) (w 0x15b62b6863e9717 0xfe231fc3dd1705 0x13f4694406580ca 0x1d343e34b838c12)))) (q (q (q (w 0x2e4e2808b929a53 0x16a267fc60319fd 0x35162d78a25944a 0x26626a3c2cd19fd) (w 0x11c452449999442 0x2124557885d14e2 0x1b0c1134a21904a 0x352e3048b809a93)) (q (w 0x6a45fb83670a49 0x140468d4d4d8b16 0x35326a7c4431a37 0x47c25a4d4d8442) (w 0x540a58182823f 0x225200ac6370c7a 0x3394400414b9a9a 0x35463018a228c6f))) (q (q (w 0x17823aec75d12dd 0xe3c1864ae595ca 0x354e28085c8861b 0x6842f4835b1835) (w 0x1eee3dd87bc8343 0x306a459c8b30ff9 0x21226aac5e90722 0x210268bc8251a2e)) (q (w 0x202e421880b0302 0x1f726abc8c914ed 0x9b46984d5995ce 0xd2c1c583d69a63) (w 0x16840c7434b869a 0x16863048b9487af 0x200a6adc4711935 0x10ac54f4d5d94ee)))))))))) (q (q (q (q (q (w 0x35860fb85249abf 0x26fa6b1c60b15c9 0x35961ed86350d2a 0x17226b3c0870ef9) (w 0x1e326b4c5af0976 0x204c3e087a91a42 0x17c2690c8311046 0x34d43fa4a3d947a)) (q (w 0x183c27e8d2a9a6b 0x22b613688ac89fb 0xebe27383af09d1 0x35ae1d583a709c9) (w 0x273627489cd09c9 0x22ce3fd84c71165 0x26b43be4d6d8fe6 0x1fcc3fa87b10f8e))) (q (q (w 0x2d165a288489adf 0x210a6b8c5611039 0xc6c69d4d2f9a5e 0x13940fb858e9a77) (w 0x1ba43c741f789d2 0x209440a87c30f56 0x35ce59b880c8f57 0x35d63fd85290ff9)) (q (w 0x213e4278c5f13a5 0x163a1b0c32106c1 0x22ac27341f983f2 0x200a455c9cd1236) (w 0x131c51049d3814a 0x1a644df4a2190a2 0x35ce5d68d729aef 0x1e626bccb2d1005)))) (q (q (q (w 0x35c440f4d7b829e 0x1e94374880e9ae3 0x207c632878b8f16 0x35f65e787f098cb) (w 0x1ef25b1ca1316c5 0x29643c74c6598ca 0x1f6e41987c30fb6 0x139427b821917a1)) (q (w 0xdc67483ad0762 0xa246bb876e94b3 0x7540a1c1431006 0xe44124826f0056) (w 0x33a625e84bf0b9e 0x92400e81430315 0xa1c67485cb1a56 0xc6c174845b019a))) (q (q (w 0x7cc110800f05ca 0x84c0b38bf903da 0x122452c8039139a 0x7cc27341438aaa) (w 0x60440a41f383de 0xa24412885710a2 0x1d843ad871b1192 0x12ec25f85c899d3)) (q (w 0x7b40f484e69a57 0xac695839083db 0xa5422d81d5019a 0x1554674880118fa) (w 0xba40f6814302b2 0x88400782e50636 0x2734109803903e6 0x2d4a0a1ca590912))))) (q (q (q (q (w 0x161c0d485250442 0x2964549814302b3 0xe46174865a8287 0x2a4e52c80391722) (w 0x129c63ec2211865 0x50c52c81f71526 0x33a61b3865a9527 0x2a4c6bbc221001e)) (q (w 0x12ac63e89cc9527 0x50e0a18a591526 0x2a4e2558c331399 0x1fcc4018b630511) (w 0x50c27a84f70426 0x2d8e1b38b908287 0x31f62c381a90a4a 0x50c63e8d770071))) (q (q (w 0x116a0a1c21f14b2 0x182c17485e517ca 0x31f60078a93139a 0x2f946bbc35b08b5) (w 0x2f9630585e51836 0xbac3efc38f0fbd 0x68611084590342 0x6841498d771835)) (q (w 0x12ac6198c8f0e4a 0x31f4007803917ca 0xe440fb41a18442 0x29640d08221001e) (w 0xe4458e41f78286 0x3c47c858f03ee 0x8640d08033019e 0x87c0a1822114b2)))) (w 0x287 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,337809559236395026),(9,118486831746674119514849304),(10,64473561576999749432685049346540142616),(17,58488303684595851873930635012559044633),(24,222656339492894),(34,76776087785508279439130748),(37,1053962722549907605),(39,106663500800151),(45,544983389372350486),(47,1008898684031033397),(50,12544200348022960726045),(57,74961665921339462379929781),(60,71636677060415880300822680),(61,534854176828936405283429826696),(65,12654718649889257062408),(70,118211795673241),(71,15237379942937574752274),(72,873787398823288983),(76,878301993499820183),(79,4685981949314378358857),(80,1342132618984276011),(81,1153058408301404313),(82,1720444884228071486),(83,93696436884974090198638617),(92,15973531811),(96,123159329726664),(113,2877899259225504415765),(115,1585329197751541789),(122,118761551306909),(130,136905372663992),(135,9445746394416664510616),(137,129758010237125),(142,14430036151),(143,1585320401322614809),(145,9445746394416664518805),(149,88521290481813),(152,195720317820963),(154,118211795427476),(156,118211795820740),(157,94569275646117),(161,9372067517707761385659),(165,140203504918715),(166,2804202359321729925138),(169,22971509232241996432949276),(171,4612172460519297032262),(172,1058466321506099362),(181,130855172694179),(188,188022327418947),(189,520009945263184042463282894520155323465752),(191,1342130966160039973),(192,1603343596932210761),(196,9150666055325813620921),(198,1121496923871936648),(209,1148547663123570861),(211,8892389109847899226268),(213,8892402629444485013660),(218,1080956278068961333),(219,16174669993),(221,136905171329225),(225,97318457401512),(227,130857655943341),(229,851282596235452572),(230,77380144857964063808143528),(236,767545796013791509567739592732),(237,115463336817676664395079716),(238,139104060276917),(240,959373384130699413),(241,13135613054937746448420),(246,15570706607),(249,15570690219),(252,9372026984762365821119),(260,136903493329049),(282,56826228893425309376782393),(288,1144037462735388731),(297,100066833408057),(298,100065759666233),(302,911196413097301902847384584298),(303,29017651170518961221894172),(308,8301940156211544694937),(317,188022327517254),(319,777516413555760094552778883098),(324,210022828949631),(327,66527702114372),(338,2804179850670448672796),(342,139101912670389),(345,138551150198964),(346,140202431004841),(347,1135011022027194517),(350,139104395993276),(354,309507981736482249234144673822),(357,140201558532283),(360,113812272791734),(361,130855172759721),(362,1144019320927740062),(364,188022327386179),(365,1486237360290619461),(366,12544177830024219893785),(368,1468227909583437895),(369,445897599628140562),(376,1540292101295194191),(379,12544348966810664149065),(380,2892123),(388,76473265913203121821540508),(389,8781578029473656455314),(390,130306356609221),(392,145690391314460),(395,1558296054712672282),(406,12101573072443377524806),(408,1720444884227596335),(409,116556621946973),(415,9150666055326954225830),(417,9335174029560744943768),(420,9187415407944057520296),(421,594281344819634416248291901576),(427,1711436585461260333),(432,120410416382147),(442,1558295504352813082),(450,208915598319661),(456,120409879503007),(459,106398090135930782821769248),(460,13577312606038266601520),(461,208915598368813),(462,1022576859977044976198056820766),(463,945889565199456721862931316802),(464,229256563875900),(465,963885232645791938),(471,15570952358),(475,7139717694815054989658788267917342),(478,227065259180159),(479,1720444884227678255),(483,14316384837781590286364),(486,8892389109851255054537),(491,636374026791905846219054039176),(492,131956429430984),(495,216059739791394),(496,229254751756307),(502,117571356758811707972272146),(506,1711436585461309493),(511,12544686773617027620917),(520,15680241429891399819337),(523,12617964804669589348377),(525,131957099847801),(531,118211795656857),(569,2810185),(574,851279295821291666),(575,959374484850303128),(593,139653010899158),(595,139653010866351),(600,3579051196403711025177),(603,14020088499305101877301),(615,7748821409414953153042148835680284),(616,1878069770264944722),(637,1148554810352115913),(638,1121528813467279513),(643,128650176127019),(645,132506923630758),(646,1630365194897940554),(647,8376907545761727842980801274331195),(663,130855172759727),(664,195720250826797),(669,1747458785142210588),(671,14021128846211247677481),(674,37480832969676653955743772),(682,138554573168874),(683,981901272838471763),(685,138554371817629),(694,940872817863847750216039440414),(699,132507192090782),(716,4612122918174146912309),(720,1139547611097129129),(729,28991832146),(730,1531274456545533971),(764,138554169589859),(781,213859441066002),(782,3984938119419493122068),(783,216058464321554),(784,26374594578),(785,218257487577106),(786,222655534088210),(787,220457182003228),(788,224855362748446),(789,1121528812662096025),(790,3088737),(791,3481897),(792,1396146674501804054),(793,3547445),(794,27716763730),(795,16913350765),(796,15385025956970251067428),(797,508965587268313129),(798,213310356422684),(799,1032557449865753291216560758805),(800,217708402933788),(801,28253708370),(802,222656205258780),(803,28454961234),(804,213860246470686),(805,3416427),(806,217708537167902),(807,28253634642),(808,28723396690),(809,140754468872373),(810,3219733),(811,7859159740101682217107),(813,14698496159),(814,136902688047257),(815,954862088324022309),(816,1067457028019355804),(817,69826572542020),(818,27808430166957160193761300),(819,3186971),(820,544982289659494429),(822,136902688039065),(823,4612122917624391098421),(825,15101255854),(826,5030532812734094794273749453684884),(827,109414628737170),(829,3252519),(831,59152836550375828698353982977071194140),(832,76169189234391357053116441),(833,1752110270291730462),(834,3186987),(835,3219755),(841,1517740015546105896),(843,13624737989),(844,3449141),(847,1950089428534067220),(848,3383607),(849,125731495293176623191605273),(850,3449143),(851,3210048751039504760857),(852,3547447),(853,118761551651016),(854,27985068067),(855,3416379),(856,25390246315180194898550802),(857,14056855883913907314713),(858,1540278906819895327),(859,130857454395561),(861,2877975834164675854366),(862,1058466322244468931),(863,3383643),(865,382843905034723349),(866,3252549),(868,3252551),(870,15532572889063620878361),(871,218259165700130),(872,1711436585461309485),(873,3481929),(874,3187019),(875,3219787),(876,2804103275731411501080),(879,76776087668380599568842837),(880,3514711),(882,544986138151632969),(883,3449173),(884,3136315827835799674905),(885,27808503967444253914079257),(887,15497012487297430003756),(889,3449175),(891,3514715),(893,3416411),(894,27985199186),(896,3219805),(897,12765583798204147130397),(898,1396215944204189734),(899,1711436584387567645),(900,1603340845535633449),(901,1589431),(905,3514721),(906,107597534220988089853354004),(908,544994935116857380),(909,3449189),(910,3514709),(911,77078171666485186922070191),(913,3383659),(914,13288988843),(915,6198790602642570936341),(916,3187055),(918,136903493492920),(923,3481969),(924,15570616431),(925,12544457057050213105732),(926,1603343596931948585),(927,11363757331797856657449),(928,9298240007917838893258),(929,563016481458896932),(930,140754602909886),(931,4612172440176251281428),(934,441400597741494297),(935,4612194957624632320041),(938,131955422757064),(939,76171182144862936817508547),(940,1071986469458288813),(942,3615976216347537743897),(943,8781708644858772160675),(947,28253503523),(948,1724940787072729168),(949,594281344819634415148780257416),(962,1715922041670615114),(965,594271671346753880898440675381),(979,623994323983093685673897484412),(981,628937620404921124780940181586),(983,226511610380409),(986,4685981960310501318729),(989,1080992565509857332),(999,13909417057456738754619),(1005,767599599042507517036168462398),(1007,1121526614981247173),(1029,107603253436822848663191637),(1053,16980475965),(1055,986399381149384853),(1063,623992510225375292325131812970),(1066,8265096218101628436561),(1071,112161730027669),(1072,74962256307204769859534900),(1073,100067638714425),(1074,959377234703327385),(1075,127556637876393),(1076,972895730301067417),(1077,1071986469458452675),(1078,66527030820920),(1079,119855156830301),(1080,140201021530281),(1081,215509513912350),(1082,2877989338365145890834),(1083,1008922878186094661),(1084,1720444884026351671),(1085,139104127639708),(1086,33852911673072115048103966),(1087,9408961006404936097950),(1088,59380205240388),(1089,2804202360970796040210),(1090,25692477869176789232009237),(1091,2804125800877313556508),(1092,216059135492124),(1093,2878034374362090684444),(1094,1071985916615409820),(1095,1139541013624758459),(1096,27808651550417786673471513),(1097,140202430947515),(1098,17114554542),(1099,11437373172956122243097),(1100,3481957),(1101,1896048432230342692),(1102,207273646194756),(1103,140754468577483),(1104,1958079),(1105,109416420706182284243009610),(1106,132506923385002),(1107,1630365194897940522),(1108,1071985917487964323),(1109,127557174812830),(1110,1148554809278111897),(1111,26106159122),(1112,11363757331797856657444),(1113,8855491120852114456661),(1114,136905372737752),(1115,544968544019193876),(1116,118211795820694),(1117,179775386009630),(1118,3137879),(1119,1148550409621127334),(1120,15704399981),(1121,1711436584387829820),(1122,3088753),(1123,103371791617131180762742839),(1124,3383679),(1125,3137913),(1126,2924853),(1127,1121523865061073065),(1128,3416405),(1129,544986138151632964),(1130,4464621033075992297528),(1131,27808430166954960969039897),(1132,25703686200),(1133,27918278712),(1134,4464526444837890195512),(1135,544968543952085028),(1136,1153058408234655928),(1137,1121523864994226360),(1138,3416445),(1139,3121529),(1140,140754603090110),(1141,20871659602),(1142,118761551667395),(1143,1724940787072729136),(1144,210015244656719),(1145,1860056470931521615),(1146,25301082174),(1147,69827109044280),(1149,26297272851906477079044121),(1150,1121515067961417897),(1151,25569468472),(1152,3449209),(1153,118761551667401),(1154,1153058409979502793),(1155,139104396091548),(1156,3416421),(1157,13171335596735547645977),(1158,69827109437496),(1159,3416373),(1160,210015244394575),(1161,11364333889856939139108),(1162,1153058408301519029),(1163,140754200436952),(1164,1585335794821455904),(1165,113262516822174),(1166,130857454723273),(1167,130857454461097),(1168,3121493),(1169,139650191056955),(1170,208915598811228),(1171,3579078225700204445769),(1172,1585329197751541792),(1173,11585118262331840045082),(1174,12544222869319833788441),(1175,3383639),(1176,1121526613773295805),(1177,3137917),(1178,1153058408301502617),(1179,1917027),(1180,210015244214327),(1181,15973269575),(1182,77681785917951778623766664),(1183,115463853646305335274045495),(1184,8523817022),(1185,3407993),(1186,3121273),(1187,544982289659494420),(1188,77380144857964063808151721),(1189,136351522816057),(1190,1008926177526521949),(1191,9445818460806795624623),(1192,8892375587505420173474),(1193,8892375596852141539496),(1194,130857454395555),(1195,132506721837219),(1196,127556637810851),(1197,8560118013149794607240),(1198,100066162573463),(1199,264946674236744959268122492955),(1200,27918327870),(1201,4132570630348928827422),(1202,4612172466017526259780),(1203,1153060606049755323),(1204,1697907642758479892),(1205,208915598762076),(1206,3984938119419493163028),(1207,12544200348022960726041),(1208,75264524651094624347521176),(1209,68727597834332),(1210,140754468511931),(1211,130855374209193),(1212,11363460092572981239833),(1213,1148546562538381466),(1214,139104932995308),(1215,208915598762044),(1216,139104932995256),(1217,195720251088973),(1218,9445872513348911407301),(1219,14295400517),(1220,1711436585126076501),(1221,139104396083425),(1222,213860850753570),(1223,1603340847549096009),(1224,13577312604388260913200),(1225,13577312605488510935113),(1226,210015244656747),(1227,59380205240356),(1228,1153061709319905461),(1229,195720318378020),(1230,130855172759715),(1231,1117010361909420088),(1232,9445746394416463519904),(1233,123709488275652),(1234,1531274456680013844),(1235,1153058409375244457),(1236,25637150847),(1237,8560226109437798056007),(1238,3210116307782828728345),(1239,1585329197751697481),(1240,1531274456680013892),(1241,1531277205727518793),(1242,1540278906819895321),(1243,16040943774),(1244,4464548965035050205204),(1245,4746613749671752969906445811007544),(1246,3137847),(1247,11364149211492333846564),(1248,1121514518675529864),(1249,544997683829112905),(1250,195728975347780),(1251,132506923630790),(1252,1153058408234393753),(1253,11363739317399145783337),(1254,127557174870174),(1255,123709488275604),(1256,563016481123303480),(1257,1720514703216435262),(1258,563016481458847800),(1259,14020606462196490149980),(1260,1062978718233239739),(1261,1724912745901907990),(1262,571989592027619350),(1263,2877899259225504448536),(1264,12655038424156780027926),(1265,14698537114),(1266,130857454346403),(1267,118761551274137),(1268,1657393389933281360),(1269,230905831235613),(1270,75264192533138454508535960),(1271,23019380846),(1272,4612194985665668808784),(1273,4612194975768520573001),(1274,8670902070829513031842),(1275,1603343596327903268),(1276,23576045938027306682605586),(1277,1139543212782231701),(1278,128656686538949),(1279,120410080780445),(1280,107214867447988),(1281,140202162634926),(1282,136903627808916),(1283,9445881514499979534494),(1284,1531274456948449353),(1285,1531333830643507285),(1286,1531343734302113884),(1287,17114521774),(1288,77380661380308926557708457),(1289,13422469189),(1290,1153061708312830127),(1291,1153061708514156719),(1292,8781695127462283305118),(1293,71939646533719967592341662),(1294,140204444623063),(1295,140754468823221),(1296,76776087758507574677897342),(1297,1153058409979224233),(1298,5192893617573409747064864156221616),(1299,1148554810352271576),(1300,139650796044462),(1301,15033704604),(1302,112712626946228),(1303,38387564232380472663433271),(1304,210015244181535),(1305,131957302050973),(1306,1720475121737383995),(1307,107606351922296704683540516),(1308,3394592769463074332697),(1309,563016481123041336),(1310,572025879401054268),(1311,1711436585126076507),(1312,116560313409685),(1313,1153058407294771353),(1314,1053958868621434964),(1315,4685981961960507056201),(1316,563009333626634322),(1317,188022595969094),(1318,11363613216609780801565),(1319,1396176911138742319),(1320,1724990265297322091),(1321,1711436584051974173),(1322,1711436584387518493),(1323,132507057873052),(1325,129758144454851),(1326,28186763326),(1327,6936804533563573993620),(1328,117659959222418),(1329,1157557611157856458),(1330,131957099831405),(1331,195720318378052),(1332,837768498012176421),(1333,1711466822836781115),(1334,102265051635858),(1335,14094393464880010543231),(1336,1144042956669296749),(1337,210018935758907),(1338,1711436584051974189),(1339,210019204644991),(1340,14094150241910548062232),(1341,13893140675),(1342,132507124703430),(1343,8781708636061336715426),(1344,129206509322402),(1345,1085498367852232860),(1346,544966344794513428),(1347,89464975092337560468619289),(1348,13135135721761327120452),(1349,1540278906014588953),(1350,34155733437280435375947804),(1351,1044953874698936456),(1352,819754099503210553),(1353,76775349843698730927374482),(1354,98967321780281),(1355,12544222867120810532893),(1356,188022595969046),(1357,445899247150415890),(1358,7017939052736485233372188291481618),(1359,1121515067961442473),(1360,140754603040958),(1361,230905831325756),(1362,1153058408234295449),(1363,837769594772856888),(1364,103366643761311),(1365,1765429197884588056),(1366,1531274456545771597),(1367,1144031967324389459),(1368,1873559573903409225),(1369,1153060606586699971),(1370,25703497810),(1371,572011034249224247),(1372,544994935116832809),(1373,1153061708111470767),(1374,1153058409375260825),(1375,1270046982970499095),(1376,1153058407294894233),(1377,544994935720812585),(1378,140754200305865),(1379,140754200207561),(1380,12765556771658043416595),(1381,132506923491529),(1382,139646097408056),(1383,27505866598602031528951835),(1384,1153058408905498777),(1385,139103993036956),(1386,117111142981787),(1387,1153058408301518872),(1388,140754200436920),(1389,544989437089210424),(1390,27985272914),(1391,129758144192687),(1392,38386272807148185243189276),(1393,1044952774717489318),(1394,140754468823227),(1395,11437553315291949621270),(1396,14094708658021329199151),(1397,117111143178387),(1398,1787965339506876434),(1399,11363460092572981370921),(1400,76775349843705331554361545),(1401,1585320401255899209),(1402,118211795779737),(1403,1153058409375523029),(1404,210015244214303),(1405,572023677089415223),(1406,572019282264465481),(1407,14021056788617881100317),(1408,140754468872427),(1409,14227824723),(1410,106394327247843223807795224),(1411,213860716535842),(1412,1153060609002791125),(1413,8120975442),(1414,1531273906789957709),(1415,9445872513348911407290),(1416,15705137349),(1417,11363577187812761837597),(1418,66527634800696),(1419,68727597662268),(1420,12765646848598930481178),(1421,1751970081485447198),(1422,75264413970637328915742882),(1423,13356510121307851538474),(1424,188022327517206),(1425,136903694680233),(1426,140754200109209),(1427,14094897809208430526543),(1428,11274723365),(1429,1540278906820091977),(1430,131957099847791),(1431,1144045709810909342),(1432,140754200223945),(1433,140754200223816),(1434,1071984267951988905),(1435,1603340846676647972),(1436,4464526443736432287763),(1437,164712784203381060304669810682378391371804),(1438,98966449619093),(1439,968383333573910686),(1440,1531292598890307604),(1441,102266125508775),(1442,9372026982012914884704),(1443,139104932995288),(1444,132507124818121),(1445,128654940856372),(1446,1540278907021221913),(1447,210015244001311),(1448,188022326992915),(1449,1058466322579734674),(1450,77380144857966262831407275),(1451,155585995964444),(1452,12544348973408069525572),(1453,195717969240100),(1454,132507124555945),(1455,1585320401322893343),(1456,1148557009375183023),(1457,129207314768059),(1458,1153058409979584713),(1459,1387139475112747028),(1460,140204713017569),(1461,140203504746662),(1462,7859218306689590853778),(1463,11585118262331840045098),(1464,8121049170),(1465,1697919189308506192),(1466,130305551278274),(1467,1585329197751640141),(1468,544997684500004920),(1469,76171108353383040204259500),(1470,7933059328928870760594),(1471,16107151469),(1472,140754468872379),(1473,1139547611097014425),(1474,136903627808964),(1475,229255489929253),(1476,136901614280841),(1477,14316384837784073633851),(1478,136903694655657),(1479,13020651682),(1480,1589435),(1481,1153058407294886057),(1482,1153058409979240617),(1483,1482806),(1484,1071986469458469059),(1485,118761551470745),(1486,15101288622),(1487,120410080764051),(1488,1711436585126027349),(1489,563012082405703748),(1490,614085967338297851005363200147),(1491,1711436585126027341),(1492,208915598680141),(1493,11363757331797856657428),(1494,195721459228708),(1495,210023768522986),(1496,140204712927420),(1497,66528037658660),(1498,32644613074284487991795737),(1499,1720444884227645487),(1500,7464758664006353824778966415245360),(1501,1121523865665069209),(1502,1711436583582212125),(1503,1540278906819960863),(1504,14094852773211485650975),(1505,837759151493054619),(1506,878300893853974677),(1507,23019143250),(1508,4612194978517769429065),(1509,117111478526105),(1510,139104060137653),(1511,4612194975768654815305),(1512,100067236446375),(1513,1711436585125765173),(1514,11363577188362450542617),(1515,4612172439626495467540),(1516,810737553594581141),(1517,1878051627987542084),(1518,1585335794821455952),(1519,11437553315291949621286),(1520,208923316428892),(1521,1080966173539803194),(1523,4612172461069723951189),(1524,71032472540147332377280711),(1525,8670956120623252308167),(1526,17114521783),(1527,17114718433),(1528,130857454461103),(1529,83566709366837),(1530,11437553315291882373142),(1531,13020651666),(1532,136905170952358),(1533,140754603040983),(1534,1013427027838517396),(1535,1044943977416294562),(1536,819742003801809045),(1537,1139541563380416668),(1538,1711491012092584021),(1539,1067454278904684692),(1540,140202431070382),(1541,968391031027605652),(1542,9335137999664885350570),(1543,4021732515179359797276),(1544,117111478493331),(1545,139104395993275),(1546,1148549312391266462),(1547,140204713058491),(1548,117111143178397),(1549,139101912670395),(1550,140754602672303),(1551,13577871053491706536009),(1552,37783101309035419548426281),(1553,1121513418693992617),(1554,1747465381138309164),(1555,123709353566356),(1556,1071974922304430246),(1557,1878069771338784859),(1558,16175194270),(1559,130856313708710),(1560,130856313610415),(1561,118210855977106),(1562,7010591510957521100953),(1563,9408668240539762811033),(1564,110514006319273),(1565,141302345408708),(1566,1148531167496429742),(1567,544997684499882025),(1568,140204713058485),(1569,1148547113166758089),(1570,12544767872495180750916),(1571,7859195747451714076725),(1572,1053962723153977498),(1573,128657558904986),(1574,59380809220164),(1575,62129588289604),(1576,117659959255191),(1577,29017651170518961557438492),(1578,102814740316309),(1579,1711491017931202668),(1580,139104060276923),(1581,130855172694187),(1582,1720477324451766382),(1583,9298212978621948969053),(1584,74962256307203669542961260),(1585,963886880972759098),(1586,594275904210652220758072426608),(1587,8597142117232957366444),(1588,8265096208206829166646),(1589,9298167936026860560442),(1590,13020602514),(1591,129758144225455),(1592,3080440),(1593,206720401080441),(1594,138554573144173),(1595,76776087826070365852598456),(1596,119310435016898),(1597,819750800968663198),(1599,628949711139100022139682095230),(1600,136351657132089),(1601,1589429),(1602,986394983572717723),(1603,8634062623129380282530),(1604,963883583378350277),(1605,1049456374747553989),(1606,959373385405841557),(1608,1603350194001715241),(1609,13825990830),(1610,959377234703319195),(1611,1062978718233223341),(1612,1585377027581288540),(1613,208922913775708),(1614,1603350193397997645),(1615,229265087742044),(1616,120410080755868),(1617,131407344656581),(1618,1080962877890748475),(1619,139104396075233),(1620,12483518613),(1621,1053962723825197242),(1622,959373384130732181),(1623,972894630520987810),(1624,13020446869),(1625,118761551577250),(1626,120410080755861),(1627,7859231816388424515733),(1628,25637666926),(1629,7969961822627082551445),(1630,11585118260682169860122),(1631,1144037463138140328),(1632,77078319276470424458494142),(1633,195719647174733),(1634,129758144315567),(1635,117111478722713),(1636,123709353795737),(1637,14363033683),(1638,1711499815500619868),(1639,102266662002749),(1640,1711470125062791260),(1641,5111761499046819989112629016854640),(1642,1080966177231274111),(1643,1144046259231162536),(1644,230909925572735),(1645,986398282778886293),(1646,986407079945781434),(1647,1153060609002545301),(1648,1878133001713328188),(1649,572023680713711672),(1650,15704498285),(1651,1053911040402096184),(1652,129207314702495),(1653,74962034712087604405026876),(1654,986405429940093114),(1655,1153060607526346933),(1656,1085480771773603998),(1657,1711470125062791276),(1658,1697959326180679788),(1659,1711496516295360637),(1660,1878139598783906004),(1661,1153061708312797359),(1662,1153061708514123951),(1663,1148554810351927471),(1664,227055728517205),(1665,15238145629652159266914),(1666,1139542662825083037),(1667,131949516382244),(1668,1076488967493869762),(1669,1153058408905482393),(1670,486442641530699849),(1671,1144030867007455301),(1672,1724947384008187989),(1673,136904298897604),(1674,139104932995253),(1675,628941247625191905028184670334),(1676,756666866986532917),(1677,1121515067961319577),(1678,1121523864993865881),(1679,1121528813937500344),(1680,623986465153501347355651407996),(1681,8560262138234816569415),(1682,1711499811876741179),(1683,1153058409375260853),(1684,819709014090334233),(1685,136904768757969),(1686,9445854489604955480217),(1687,594278926082389320971288707157),(1688,1121523864993964185),(1689,1080994218401947820),(1690,1540348732519940181),(1691,6369414459848786694576364610297875),(1692,136351656124469),(1693,1044945627556266152),(1694,1153061708313223393),(1695,140204444573921),(1696,139104395993269),(1697,756674562896650293),(1698,633898146676441619514552549552),(1699,1148554810351870127),(1700,93090424367600340472078357),(1701,139104932995259),(1702,1148547112294113455),(1703,136902687924377),(1704,1148554810351853737),(1705,1153058408301666473),(1706,9335115465171859439803),(1707,227061634875519),(1708,11437819065053359824918),(1709,1711496509650640981),(1710,210023768080566),(1711,1121514518205628585),(1712,1058456974851915943),(1713,1139547610694820027),(1714,524940983927135493875736969252),(1715,83568722632727),(1716,77380440019383342188994736),(1717,15570952395),(1718,8855491120852920500334),(1719,7896161326736329605180),(1720,8855491114250145751124),(1721,107603031922717144818294820),(1722,16108044397),(1724,139654084771951),(1725,900812289283104805),(1726,7379260641565823656021)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451806,get4 s2451806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6861d683b109c9 0x15fc0f6860f1ad1 0x68400580391526 0x1fe20fbcb8f09de) (w 0x192c40088a31ab6 0x28842f6876d11ca 0x13942af845b06a2 0x12646a584ef0912)) (q (w 0xe440a181f7019e 0x50c0fb8221001e 0x5660ac803883ef 0x20043fc81570fe9) (w 0xd9c28e85270fe6 0x122424c8221001e 0x15cc4e3830f02b2 0x13bc0d08d4b03ee))) (q (q (w 0x2e7a0a1c21f0286 0x121c0a14159913e 0x228e22289ec83ef 0x334520812d0169) (w 0x27b62e280b291f3 0x1634007831b09c9 0x50c24d803914b3 0x23e451589ec97cb)) (q (w 0x116c45180cd1482 0x139c1098167003e 0x3c27285fb05d2 0x126c01c858d0592) (w 0x50c24b8be50136 0xb2460e48a383ee 0x19724f6c03911f3 0x8844514a2b84da)))) (q (q (q (w 0x53c3d948a3843e 0x29060c08d730f32 0x290444c87631809 0x34843fd87f318ea) (w 0x170c109807b19a6 0x353460e85fd0b82 0x126c0fb80390592 0x228c27a84f7003e)) (q (w 0x26e0a184970136 0xe4193858d02d5 0x88404d416b801a 0x12740a1887f0432) (w 0x161c292409b8286 0x21fe69a87f283ef 0x27323efc7df0225 0x2032451cd6b05d2))) (q (q (w 0x29062b0882b179e 0x27325f2c60b0b91 0x161c35b4c05864e 0x323e2aa811298fb) (w 0x354a4bdc97b0815 0x11f42054cd3886e 0x348667785e5130a 0x100a69ac47d0525)) (q (w 0x10dc6554d69930a 0x35de34b85249ae7 0x1ec2678ccf11a89 0x23f26bfc7dd17ae) (w 0x1a5c22d4d81886e 0x1bcc3518a8a9b07 0x4b2351c76111ca 0x17f440040f581ea))))) (q (q (q (q (w 0x361e3a787969b0b 0x30726c4c9af0f65 0x170401c8d8b859a 0xe26c6c49d0936) (w 0x36342e585f517e2 0x363e201849b093a 0x36346c8cc891399 0x12c203865b0936)) (q (w 0x363610c8d8f0d2e 0x171424d8d8b1811 0x17146c54d8f8806 0x126c24e8cdd0072) (w 0x36346c786970432 0x17f43ab8cec99bb 0xd9c53f8abb1a8e 0x160c10e8219001e))) (q (q (w 0x100a66ec21b19ba 0x59c5fc4d478876 0x228c41f840a97f3 0xb2460e800f0b82) (w 0x88410f849d112a 0x36366a384030426 0x1ec4535824d0d45 0x1fd440087c70efa)) (q (w 0x31d4275815d0fba 0x163466e85fd0b82 0x1ec41268bd69b1f 0x1543ee87c70efa) (w 0x2c3c63a88010816 0x2c01c83271b1e 0x12740b58cdd0446 0x228c22d4bd78936)))) (q (q (q (w 0x13b4174845a99bb 0x33742e08c1d03ea 0x29b444a800f0b1a 0x36345eb8c19042e) (w 0x351c24d849d02d6 0x180c56c4a6d8806 0x1392536ca6d17af 0x264c3f84cdd85d2)) (q (w 0x13926c6c7f91a8f 0xb243a28d8f8b82 0x323a3a2c8950b1a 0x364e2e685cf0bfa) (w 0x364c24d8c890e89 0x27323a2ca6d17ae 0x2c3c6474d958b82 0x126c6448d950b96))) (q (q (w 0x1a5c6c9865b0e8a 0xe23a2ca6d17ae 0x163444a4a15942a 0x12744554a6d942a) (w 0x3022647c49b0bf6 0x171c24d8c8f0b1a 0x171e20187450b8a 0x180c277857b191d)) (q (w 0x44c4c285549813 0x12746c849858b86 0x171c4c28c8f8936 0x30122e3cc090e8a) (w 0x2d4a3a2c49b093a 0x5ac2058cb5009a 0x171c0a5849b093a 0x32243928d7696a7)))))) (q (q (q (q (q (w 0x126c24e8b530072 0x171e24b85c70b06 0x3445a9cc4b0805 0x126c24e803914b2) (w 0x87c2e3843709ea 0x30162e38d730296 0x139c18d813f1965 0x13d4602858309ca)) (q (w 0x27b22e3c5c7086e 0x126c24e84870c32 0x1e5c61f87b093db 0x149c63087ff0ff6) (w 0x228c2738d5502ce 0xf642fa8039001e 0x171c205806914da 0x126c24e821f090e))) (q (q (w 0x121c22389ed00e6 0x1e5a034c4030b8e 0x1ffc3fd87b11586 0x2134296885893db) (w 0x6dc31b89ec94db 0xe42ff863780e6 0x121c034857b142a 0x323c2e3849b093a)) (q (w 0x1fe44c887f080d3 0x16dc3a887370ffa 0x149c0fd81fd0ffe 0x116c30c8d550522) (w 0x16341ec887105d2 0x3074034850302ce 0x7f62e384870592 0x3444bd8ba50805)))) (q (q (q (w 0x5ac24381fd001e 0x22542e3849d0936 0x34464582b481a3 0x126c03485c70a06) (w 0x138c14881fa81a3 0x1f020fec2eb08b6 0x33ac623874b0742 0x29b414a8a910b6e)) (q (w 0x13b40f789ed0526 0x8640fe845905d2 0x16942d1811300e6 0x171c449889511d2) (w 0x121c03484f30af6 0x5ac5c780d1182e 0x1a60a5849d0936 0x31e417282e919d9))) (q (q (w 0x171c655871f01a3 0x2e94205414b80d2 0x14a45b985b683fb 0x12740a58038856b) (w 0xb94676414b8936 0x1a43a289cd1146 0x52e0a5849d0936 0x2c221d0c58d0d6d)) (q (w 0x940d843d98bfe 0x138c22d81fb01a6 0x33aa0d8c00b05d2 0x326c67985d512fe) (w 0x17dc0d8852f1002 0xf642bd849d0b4a 0x19d20d8c4f30b8e 0x1014069844701de))))) (q (q (q (q (w 0x13b41748cb508b6 0x362c2fd8a6103ea 0x5ac03480730362 0x13cc2bd849b093a) (w 0x16dc3a588e50016 0x6c62e384870296 0x44c625855b01a5 0x7ec0d887fe83f7)) (q (w 0xf6424e80690016 0x32aa0d8c5c70296 0x171c243806903fa 0x12740b581b1001e) (w 0x2dd4089416b8936 0x5ae44a81b102d6 0x9cc22380ef0165 0x10140698c5100e6))) (q (q (w 0x32d422d82e502de 0x2c45184e509ce 0xe2c2d540d3803e 0x7a431b830716ea) (w 0x1a4069832709d6 0x171c24383d90742 0x126c2bd816b0072 0x22da077c14b093a)) (q (w 0x344201414b952a 0x2732068c32705ca 0x1a42e380d10e3e 0x34624d849d112a) (w 0x7dc53181f11541 0x2a842d1851e82d7 0xc9c5b5891b03de 0x5ae2c1816b06ce)))) (q (q (q (w 0x6dc0b580d30e89 0x126c24e889501a2 0x3bc2c180690b8e 0x1982034c497090e) (w 0x179467780d19466 0x7c05940d38bc2 0x3be2e387fe8167 0x16aa0b7cd4d0071)) (q (w 0xc1c290838b03ce 0xc045b641b18d2e 0x325422d41b78016 0x2fda0fec3050712) (w 0x6dc0fe836b173e 0x28cc109849b00d2 0xc141108b6c836f 0x2f342f48c1b0556))) (q (q (w 0x33020dbc1b700d2 0xe42e381b70592 0x2db20dbc49d0936 0x88a0fec027060a) (w 0xb3466042738a5e 0xdac2f4800d0446 0x2db465a80f91466 0x7f40db85c70816)) (q (w 0x2e2111c49b00d2 0x12c0078407066e 0x6dc03482230602 0xaae51685e88447) (w 0x20046c58cf518e5 0xe241558c750c32 0x126c2058cb506d6 0x171c0348c110016))))))) (q (q (q (q (q (q (w 0x14e0298c4a880b 0x88e0db8223080a 0x1ada202c31b05d5 0xf9c3fa455b89f2) (w 0xde425945a38dfa 0x26341f6437986fe 0x1fe41bc82ff0d82 0x85400786fd05ae)) (q (w 0x135c289819b07de 0xca411885e90a4e 0x168c263864b1212 0x1c4c3fd87dd098e) (w 0xd442df874b0ea6 0x32d41088cc704aa 0x6dc24b84490816 0x3a1f6c0690446))) (q (q (w 0xc041a2833712b2 0x6dc0348cab07da 0x7541ad8c6687db 0x7a40f7800f14b2) (w 0xcfc10a82310466 0x32d403485c70ab6 0x88c0db84030816 0x31b20dbc3ed0aaa)) (q (w 0x88c0db81d58602 0xe4111821700d2 0x34d20dbc49d0936 0x100c2058439167a) (w 0xe42c681b683d3 0x6de077849d0936 0x225a0f4c22103d1 0x121c0db422384f2)))) (q (q (q (w 0x127424d816f036f 0x156c09f833e8467 0x32d40268367001e 0x1a42e384030816) (w 0x200209fc1b70b06 0x218c3d887dd1756 0x2254119813e84f3 0x3c19c8954827f)) (q (w 0x126c2c1830b112a 0x6dc09f8301093a 0xd14272423380d2 0x1a40268407066e) (w 0x8a402a8406866f 0x162c19b813e8673 0x126c119849d0072 0x162c19b413f836e))) (q (q (w 0x6de24d849d0072 0x16041648c5b03d1 0xba41398069027e 0x3c422d836b001a) (w 0x1a45b681fd0816 0x225409f85810936 0x87c0fd895483d3 0x4fc2c083d9093a)) (q (w 0x7a40348301001e 0x7a624e849b0072 0x1f1c3fa82230ef9 0x14b4263897f0a26) (w 0x1a843fd88010fba 0x1d2c3a488e50c96 0x8443ff8c7304aa 0xf641098cb506a2))))) (q (q (q (q (w 0x219424b85c7027e 0x7ee0f4840b00d2 0x7ec0f481d500d1 0x754026840a83ab) (w 0x62a029c1d500a6 0x14a0eac1670032 0x5be24e849b02de 0x1ac1b38955001d)) (q (w 0x13c42ba840b196a 0x14c0b78069027e 0x32e065865680d7 0x33142938cf31001) (w 0x9e402a80fb08b2 0x16dc3a588e5121e 0x68c01541e98566 0xf3403581a394ae))) (q (q (w 0xe409f806900a6 0x3a035c49d0936 0x69e6088bcb034e 0x4fc02983cd0345) (w 0x86c0f441a380d2 0xacc0d180cb001e 0x69c09783d902de 0x4fc029806b0602)) (q (w 0x2254077849d00d2 0x1a45758a5880d7 0x6dc00740cb842a 0x13c410a80cb0602) (w 0x1ac0348053027e 0x121c24e849b0072 0x1a6405881a80a7 0x1ae2f280d10bc1)))) (q (q (q (w 0x1e82065c855103d 0x34642087b90e7a 0x1fd2077c4f91669 0x5be187813f84f6) (w 0x1fca0d1c4c70c69 0xf6c56e41a780a6 0x1fd40d385b70e96 0x6de3ff87fb092e)) (q (w 0x1ec20f4c4f70741 0x7a43fa83db1a32 0x1fc417d8c4e83d3 0x1d320fdc7f507b6) (w 0x1f1c3be81fd898e 0x7ec51587f507b6 0x125c0d381e90422 0x6de3fe87fb036e))) (q (q (w 0x267a0f4c4f30741 0x125c3fd894b098e 0x6dc0f480530fe6 0xbec4b2884c83d3) (w 0x2114408885914da 0x33dc2fc8d0283f7 0x16dc3a5874911ca 0x14c24b87f303f6)) (q (w 0x7ee0db81e91882 0x88e3a4892f027d 0x13c44ab821714b1 0x7a60db81e903f6) (w 0x253a0fdc47119a1 0x245c2758d45067a 0x180c27781f503d6 0x6dc2c081e919fe)))))) (q (q (q (q (q (w 0x2bbc54641b78936 0x1f1c3cb87b10116 0x3ec08d84b90fba 0x8d402682170ff2) (w 0xd9c22c813b0616 0x149406c80250bbe 0x21c40f78c030a3e 0x9ec1878b6b0a5e)) (q (w 0x75c24e849b1642 0x1d2c487858b1a9a 0x1d4c3898749125e 0x125c55087f5036e) (w 0x5bc5b5413b836e 0x6dc24b813b03ea 0x69c3fe8749125e 0x1fca09dc7ff0b6e))) (q (q (w 0x2dac1878c710446 0x4ec30c8aa103ea 0x14e0db8053092e 0x5aa09dc5ff1601) (w 0x126c24b89c714fa 0x16da0b5c58b093a 0xc3c24b81a70446 0x14c3ff81b702d6)) (q (w 0x149427a8be880a7 0x7d40f888ab16d6 0x162c24e849b092e 0x5be27b8c7c82d7) (w 0x14c0b58d851541 0x13d46be41d7836e 0x134437841e9939a 0x11c40f4830f04f6)))) (q (q (q (w 0x69c1ed87f90ffa 0x6dc029816b19fe 0x1fd40eb849b093a 0x1fc2029c895092e) (w 0xcb43f8416b8302 0x6de0b587fa834f 0xad20ebc2fb128d 0xf6c0d141e98ac6)) (q (w 0x1fec2dd87490fea 0x22420a41f58fe6 0x5c2111c63d0c36 0x30945c5413d827a) (w 0x4cc14042338da2 0x35241fb4235818e 0x1ff2139c8d1121e 0x1b4c3f987f9034e))) (q (q (w 0x225c26388ea834f 0xa063fa87fb04f3 0x269a159c2e9064d 0x2dc43fd42b589ee) (w 0xcb632187fa8617 0xcde2dc8ce10e95 0x16a2029c48700a5 0x1f7219fc54b0eb2)) (q (w 0x2fcc11c43458136 0x1f1c140877c8743 0x227c143845a8503 0x14c30b85e51836) (w 0x198c3fd43cd9002 0x30ec17683d99006 0x227c41f43ed80a6 0x100c2058c1b086a))))) (q (q (q (q (w 0xfb467789750bca 0xf363fe83cd1002 0x32ac06984bd0c2d 0x34e1e6880100a6) (w 0x20943e186c30451 0x1d2448788c9132a 0x218c2dc87190e96 0xfcc11443cd898e)) (q (w 0x1dbc3b686fd0d32 0x216c3df89951a72 0x1fec26383cd1042 0x185c2f2829507b2) (w 0x178429385e5054e 0x29ba1e6c0530c2e 0x200a1ecc5b71196 0xf661ec83ed80a6))) (q (q (w 0x218a1e6c3cd0ffe 0xfb42b0890d0426 0xfcc20d885087e7 0x2ada1f9c7ff00a6) (w 0x1fac41784c707b6 0x2084426885b0fae 0xf3424183f307b2 0x1ff4400805301a6)) (q (w 0x40c080823a81a7 0xf362b0850c8207 0x1eb21ecc3e31369 0x33421f9c7c517a6) (w 0x149220dca771266 0x5043af851f0712 0x121e30585e088b3 0xe362f0838d0989)))) (q (q (q (w 0x1bf432086cf04bd 0x25ac4bf8cc30546 0x52429888e5098e 0x8aa24bc909175a) (w 0x20f224dc25b00ae 0x209a24ec94d08ba 0xfe2286c3dd07b6 0x12aa24ec50d093a)) (q (w 0xc52252c4a500a6 0x2c8420989f90006 0x12ae31486cb07b6 0x35822a5c1170949) (w 0x35ac1b545559686 0x158627b85ca8ab7 0x20f4423845d1045 0x118c08f4563929a))) (q (q (w 0x118e29c853a823f 0x124203453b915e 0x101a024cb7d1172 0x16522c0c1171802) (w 0x160420f458d8a52 0x9c02680768b03 0x160417285a3860e 0x1244678b85140a)) (q (w 0x347421285cf04ca 0x360c3fb404989ee 0x171e24c87f68b4b 0x176c1bb80df181d) (w 0x114422780df8bae 0x1bfc49c846107c6 0x42c09643778ec2 0x10a42e4410b81ee)))))))) (q (q (q (q (q (q (q (w 0x7b44a7412d8c1e 0x186649182388bbf 0x200431bc4670fe5 0x155e28685568c87) (w 0x204a32bc57d0399 0x14b441b466185f6 0x29c442e46b7907a 0x1c7e49187dc8d87)) (q (w 0x2abc42886c31899 0x157c62e47459a1e 0x1dbc11c815d09d6 0x1c7c2d9864f0d52) (w 0x155c28688168b67 0x1fd41ed82808a1b 0x349c10a89508aaf 0x1d36277860f134e))) (q (q (w 0xc9c1d180370cad 0x4b42e4843d0e9a 0xc9e277860f134e 0x4420b8473065d) (w 0x1f6441188310cc2 0x46409878d0f52 0x1e7c35b814d09b9 0xbdc622847b08ce)) (q (w 0xbec48488d107c2 0x534378813e829b 0x143400887f30fe2 0x344a8830f05ae) (w 0x172421e8433064e 0x34b40968d27134e 0x4649b860f09de 0x1c7c2e582490aad)))) (q (q (q (w 0x34b409687f30bd6 0x10cc69380110136 0x46277860f0b92 0x4fe55780530a19) (w 0x5c40a6cd2b0bbd 0x183c277857b09ce 0x10f4008874485ef 0x3417b85c90866)) (q (w 0x183c69389a7064e 0x1492008c4ef025a 0x15cc273817103e6 0x344a882e90022) (w 0x183c69389a7064e 0x9ea008cd4109de 0x1c7c40185f1117a 0x131c2d941f38fe6))) (q (q (w 0x17c43b786f3118e 0xc3c4e387c70e8a 0x9243fa871f03e6 0x13bc2228b47020a) (w 0x2adc3f641f38022 0x271c3e38cf70bf2 0x1bcc4728413061e 0x1c7c2f8876f0eda)) (q (w 0x9b44c088030fea 0x7ce00884ef03e6 0x1dbc17bc6f310fd 0xc9e38f88030be2) (w 0xc9a197c0110ff1 0x7ce66581f31456 0xe8e379876f06ed 0x200c3fa87f710fe))))) (q (q (q (q (w 0x27419788010f8e 0x7cc04d8d4b044a 0x1b9c4648376865f 0x1fc417d8b590dc6) (w 0x1fcc3fa87f71456 0x20043be87c71006 0x25ac40e4377844a 0x26c6a5837687c3)) (q (w 0x443fc832f03e6 0x7cc4a98c8283e7 0x26642b141f389de 0x440f980530c06) (w 0xdde4378800865f 0x254220bc2e512a1 0x1a9457344738cee 0x84c53b87dd0ede))) (q (q (w 0x1e5c3fa8251010e 0x109421d877d0f8e 0x11ca26ec32f1006 0x101c201821500da) (w 0x1b619784dd09de 0x20043fc805310dd 0x1b60088d1500da 0x57418783d709d5)) (q (w 0x1bcc11f832f9516 0x1c7c53b876f0d4a 0x1fcc6c0801d0426 0x200c3fa8471010e) (w 0x288c3fc88010efa 0x1b46a8826b1302 0x2fd211fc4ef0022 0x1dbc35286f3065e)))) (q (q (q (w 0x1fd43ee80871272 0x1f1a197c77d1006 0x31a43ec423f847e 0x8fc21d833287af) (w 0x1fe403684ef119e 0x9ac4c088010022 0x2604400423f80da 0x2122239c06d04d6)) (q (w 0x1d6c46489390666 0x13761918c828667 0x11cc1998cf7138e 0x158c1eb809b18d6) (w 0x233c4c0823f084a 0x13bc036826b1aa2 0x1184400406d8022 0x844036423f8ff2))) (q (q (w 0xcc108817080db 0x13942738321094a 0x85c6368425001a 0xcce4b588308643) (w 0x200c2f78c9f0ed9 0x15cc10982110e3e 0x1b400883210abe 0x414277898117ae)) (q (w 0x1f1c1d189b48643 0xe8e1f188010efa 0x29da239ca990fed 0x1c3446485b38426) (w 0xcbc13b8c0e8caf 0x175c072837d0f8e 0x16cc3b688e50bb6 0x89432b84b50966)))))) (q (q (q (q (q (w 0x844396801d0642 0x4142e5862b084a 0x200c277806d17ae 0x1fe44c08bd71002) (w 0x26c66c40e58022 0x21fc1d187f70de6 0x103c11287f91006 0x15046074321846e)) (q (w 0x175c2ed84cf065f 0x3941908b9686fb 0xc860088bd71302 0xbec1d1cbdb0de1) (w 0xc3c3f887f304f6 0xc845158c9b138e 0x133e277806d01ca 0x2d7c25a80e31349))) (q (q (w 0x17b42f881e50fe6 0x1b9c4648713164e 0x133c3b0875b0eca 0x39419087f9013a) (w 0x2f5c401801100da 0x1fda071c9811002 0x84453b43218136 0xc861fb83dd0642)) (q (w 0x85c64d8c33138d 0xc843b688e5042a 0x394400842b1426 0x13bc03681051302) (w 0xdf2071c0e30fea 0x2324387876113d6 0x38c37188d10dce 0x1b44c08801044a)))) (q (q (q (w 0x443fc8bd71006 0x1d6a071c0e50fe6 0x2e6464140e59aae 0x326c29389c70ae6) (w 0x39403684ef0bae 0x41610980e304c2 0x271c36180530d6d 0x2a2c1ec830f0bae)) (q (w 0x239438886f30ba6 0x149c51f43218e1e 0x1bc41d988e50b4e 0xc843fb8a990966) (w 0x14c301857b010e 0x1b427788030f8e 0xc8608280e304c2 0xc84071826d0ef9))) (q (q (w 0x241457b8a0c8643 0x14c3b086e70fea 0x147464d437d8c06 0x20aa267c44f06a2) (w 0x174c1f08af70666 0x6840f68c928667 0x133c1ee83331542 0xecc259870f0df6)) (q (w 0x28fc29385a90b4e 0xc841be857b0c06 0x20da199c4ef00da 0xccc4138bfb12d6) (w 0x13bc029860306fa 0x414401832100da 0xf4c014820e80db 0x4403687f8820b))))) (q (q (q (q (w 0xc86219840680db 0x1342199c89b1545 0x14c3fb437d87ba 0x8e43528a5c87a7) (w 0xf0c485818087c3 0x9840f9418185f6 0x234455841f381c6 0xf74267c2fb07ee)) (q (w 0x17b2315c45d0b67 0x2cca31fc3f90c7e 0x133e22e83dd099e 0x107620e81171399) (w 0x177c0f6857f1449 0x351408281cc83db 0x38e13580e2820b 0x9ae1f284cd0df9))) (q (q (w 0x13365d881d316d1 0x2a622efc3e30c75 0x13fc1a6465793de 0xf7446b467787a2) (w 0xb7c1ac46b788ba 0xb7e1f18a9d0826 0x28fa361c5291019 0x34343c047458a6e)) (q (w 0xd2e547834a8e9b 0x1d7e212831f09ea 0x249a3c0c075080d 0xe3c42f478d8786) (w 0x100a3cfc403080e 0xec42fd47a9871e 0x53c6b247bf85a2 0x1fd43cb82250fe6)))) (q (q (q (w 0x89413885cc8f83 0x182c21e8d53013a 0x17842d889c48faf 0x1f1a3ecc2fb07f6) (w 0x10a45f247eb97aa 0x1fc430587d88fdb 0x1c7434d889900c6 0x179414a87eb0d3a)) (q (w 0x172234dc7d70c16 0x124401c469d8c0a 0xf0c23089f08e3b 0x13bc27b81b48faf) (w 0x17b40f285f08fb3 0x196c25e8a928fd7 0xf743c28ba09017 0x204e40087f30c86))) (q (q (w 0x1ac2410cb430a49 0x45b3822701d2 0x48c08746b18292 0x10fc00c86768247) (w 0xede3f583b6887f 0x19de65a8c5508b5 0x128418f80ef0071 0x1ba440b44a1893e)) (q (w 0x209e3c1879d100e 0x20be2638d3f0f11 0x174241fc4411169 0x13cc2854847885e) (w 0xf3c2d3485582d2 0x23fc51f45498a92 0xe445189f490b3 0x139c1d7858e90b7))))))) (q (q (q (q (q (q (w 0x160c4108b6a90c7 0x21960d089cc9043 0x107a438c52911a9 0xc8c245887f883a) (w 0xc6c18083469127 0x11843c28a3e868f 0x2e844908b40912b 0x20e0418b209133)) (q (w 0x1fda44dc96f0ef9 0x307450148c787ba 0x232e24f82cb093e 0x25bc468870f1931) (w 0x178c2a3893691ab 0x18d43198bd5052a 0xf7449686e30dda 0x1ec43fb87c70efa))) (q (q (w 0x1fcc55285a10ff2 0x1f1c51c877c8b43 0x203a319c7f50f62 0xe9c29246ed9412) (w 0x14941c4836891af 0x24cc53548eb8a3e 0xbcc44448ff8bde 0x132c0b042f38c3e)) (q (w 0x173c21e8614920b 0x242e27c82650b96 0x2b423c2c7850bad 0x3457149238c16) (w 0x252e1318c349267 0x25361d681170071 0x34724a8c4930071 0xec4252495389ee)))) (q (q (q (w 0x2546248895092ab 0x21c12889e11369 0x16dc316892892af 0x2cc42fa86148c5b) (w 0x219e27b886692b3 0x13d418f83b110fd 0x1a9438249658856 0x2ce05984448e0b)) (q (w 0x17ea463c8c70fe5 0x1ba43f8496b8232 0xc9a4b7c77d0f2e 0x15ec4b543278b42) (w 0x168630487bf094a 0x2d844a8497b943a 0x25446958a109303 0x102c5008b749323))) (q (q (w 0x2e544c8897a9333 0x26624bdc6091702 0x2e045ca865313f6 0x26464be86090bca) (w 0x267e3f98d0d0fe1 0x151c2938991126e 0x10dc6b7499192fa 0x194c14a89910856)) (q (w 0x17945ca8b830b92 0x252401c49918c12 0x12146958949985a 0x10a4219850d0912) (w 0x26464c886090b92 0x116c1d48a0106d5 0x1544079832706d7 0x2e0c4bd89910a8e))))) (q (q (q (q (w 0x25f448385e5172a 0xc9e3048b810ca6 0x2e041938cd31331 0x25f42f289fb0ca6) (w 0x89a193c609172a 0x1e5c0a786350d2a 0x1fec26383e30f62 0x2c2421287f70fea)) (q (w 0x179414a86530a8e 0x172c124832712fa 0x2e724bdc6090b92 0x1fca0a6c609029a) (w 0x26463be87b10dd2 0x1e6c3ce88fb0f21 0x1e6e28689910eea 0x18242e4814d0889))) (q (q (w 0x1e6c3f8414d92f6 0xc9c4bd814d0492 0x172c2f282950ca6 0x17c3f3414d8c12) (w 0x143202fcb4b098e 0x99c02f899f06d6 0x1544293814d0882 0x172448380f31702)) (q (w 0xc9c4be854712f6 0x18242e585e50ca6 0x1ec425887f2829b 0x10bc3f887970efa) (w 0x194c0a684290ff2 0x25ec30485c9064e 0x10a450e8d16829b 0x260467e8c3c86d7)))) (q (q (q (w 0x11143d584b18922 0x1824138836b027e 0x99c2d0880286d7 0x5341b58441085e) (w 0x172c19386531702 0x5364bd86090b92 0x1f0c42884c70f81 0x1fdc0a786b686d7)) (q (w 0x1fe43d887970fe6 0x151c1b580530efa 0x2d94215897b0492 0x25f42e4814d0886) (w 0xc9c30486530b96 0x17c3e087b086d7 0x10ac5b2844306d6 0x1724124897b029a))) (q (q (w 0x2e0432983270b96 0x536304897d0a8e 0x7f2193c8270f6d 0x1ba43e441fd87c6) (w 0x1eb43c987cb0ef2 0x179466f840686d7 0x536277814c8b43 0xd0a304c4250b01)) (q (w 0xeb44ce4343829a 0x46425287bf1502 0x1fe2329caa10b06 0x7ee40087f303f6) (w 0x84410b8c3317fd 0x1de62fe88ca842f 0x30523cdcbf30f61 0x1a043fb45898b12)))))) (q (q (q (q (q (w 0x1a063f9877d0f62 0x17323d5c89b0fe5 0x1e5a3d6c5c912e2 0x1ede3be87b104ae) (w 0x15823e0c14d0ff9 0x56469047c384de 0x35a42f2843b1836 0x11f468241598136)) (q (w 0xbb4331407780ee 0x5343fe80531006 0x10ec03b447d8ff6 0x88423e84030816) (w 0x265203bc14d0426 0x1ff42058cb514a2 0x14c4018b2d0ff6 0x163223ec077029a))) (q (q (w 0x26541e187710e6e 0x12c20384370fe2 0x200c3fc8b2d08fa 0x53402987fd0ff6) (w 0x12e03b8b0f0c16 0x163c68480331145 0xc8c27240778756 0x1dc66e855a8757)) (q (w 0x11f60a18cbe80ef 0x170c03c804b00a6 0x28cc0e985e50c16 0xe2403b84f70ab2) (w 0x1e60a6804b00a6 0x1e40ee835b1905 0x12c0a184f7197e 0x156e03c8053090e)))) (q (q (q (w 0x17a40a18c831459 0x156c03b835b00f2 0x1e60a680530096 0x12c02981431941) (w 0x28cc0ee455b80f2 0x27fc2f4458d804e 0x53403c855b1466 0x1f2c6b88a2e80f3)) (q (w 0x32e40f88250196 0x2c8a155c3890555 0x2943fd455b84ca 0x28ac6a78cbe8b1f) (w 0x170e02580530286 0x1f543e887b50f91 0x23244e946638f96 0x1f823e4c71f0e2e))) (q (q (w 0x5ac065ca450196 0x170c3fd87fd0f92 0x12c0a18079029a 0x87403d47c980a6) (w 0x254c04b8211003e 0x1ea3e5c267085e 0x1704035407b8a96 0x50c3ef836100f6)) (q (w 0x170c3e5826700a6 0x86c10e800f00f2 0x1ee3e4814d0096 0x1de0a682ab00ed) (w 0x173c03b81a11015 0x50c10e807b0b96 0x86c03c826700a6 0x1f2410887c90096))))) (q (q (q (q (w 0xebc174880a80ef 0x5a4591800f10ce 0x7c10e87c309ee 0x1f24133821b00ee) (w 0x1de03c80530b86 0x182c220893500d5 0x14c0a1807900ee 0x1f4a025c14d0096)) (q (w 0x1ed441640778cc6 0x1e640388291056 0x269a03dc215042d 0x38c27b82178c2a) (w 0x269c25e804b00a6 0x208a10ecb8d09ee 0x1f72155c5f90dbe 0x16522a5c71f11fe))) (q (q (w 0x1a43f883c3165a 0x1d843b1871b0e6e 0x200c4008b3119ee 0x31d402986150ffa) (w 0x1872034c4830096 0x1fd403183db126e 0x1fcc3be87f105f6 0x12c63a821d0f62)) (q (w 0x2cb42a5406980d2 0x242c4018c751002 0x14c0a1804b00d2 0x34043fa4069843a) (w 0x1d6c3fd84c70fe6 0x16ba2a5c80119ee 0x22d22d7c4e7030a 0x1a42a585c3887a)))) (q (q (q (w 0x2fcc2ab454b8096 0x1ec438f87f30f8e 0x56e0e4815a8aaf 0x5a40c6895b1266) (w 0x152c00e855704ca 0x87427b80530286 0x6340ad895a8393 0x357c10d801d02b7)) (q (w 0x1ec20c6c4f704ca 0x1d8435287c70742 0x574096880119ee 0x1c7c03484f70096) (w 0x50c10e81c9031a 0x11c41ff43a180a6 0x1b9c3fc87b10fe6 0x4b44008cf70ec2))) (q (q (w 0x72403484f70096 0x1264616412d843a 0x7241d0812d1852 0x2ad443c406980d2) (w 0x2f9c1ed8b450fca 0x32c40f407980f2 0x213a03bc07700f2 0x212c62f881d1482)) (q (w 0x1e9c63a8077098e 0x259448e407798fe 0x1854423807680f3 0x1de02981430096) (w 0x1dc065c4411645 0x1de034826f09ee 0x1dc2b08bbb0c29 0x9bc27b804b00a6))))))))) (q (q (q (q (q (q (q (q (w 0x28a44a5407780d2 0xaaa096c05302d2 0x31743b688e519ee 0x30b409684991442) (w 0x157c03b84fd0afe 0x1a402981430096 0x1c7c67c896080ef 0x9bc065412d9442)) (q (w 0x12c4a9812c8197 0x14c0a180690196 0x197427b8077123e 0x2c8a034c06904de) (w 0xe203bc43b04de 0x322420140cb8342 0x13dc27280cb006a 0x1a40248bf900d2))) (q (q (w 0x344c59e8c488197 0x59c61484a70642 0x2e3403b8053006e 0x1852096c0cb00d2) (w 0x61c1a683c90796 0x10220a1c31d09d6 0x1d82026c00f009a 0x1fba0c3c71f0e0a)) (q (w 0x61c53583f307c2 0x16ac29382210e3e 0x200430a804d066a 0x3c02985c90096) (w 0x5940c2831b0912 0xe427384e502ba 0x14c065812d0286 0x12c5c684f70b92)))) (q (q (q (w 0x1a459182650492 0x2cf4651845a809b 0x2e3403b83211a26 0x2d4a065c04d00d2) (w 0x14c30a8c2d022a 0x1a402685c90096 0x8f2026c0cb09ee 0x1fd404385ed137a)) (q (w 0x109402988030efa 0x1e6c3e340cb8f8e 0x1a943b78a30825b 0x21c351823d0ada) (w 0x1fec3be87f90fea 0x4b406587c71006 0x12c21284331002 0x5740b487b100a6))) (q (q (w 0x32e026806900ee 0x50e27b826502b5 0x1fc43fc8b2d148d 0x14c63a87fd1006) (w 0x13a41c88c2c82b7 0x13aa0c2c4e715c6 0x6140ad4187985a 0x109427b804b0196)) (q (w 0x1a402684370866 0x32c07182168197 0x14c27b804d0866 0x217a026c0690096) (w 0x100c2038c4b060a 0x56e08c88aa8197 0x476217811d10d1 0x247434e85fd12b1))))) (q (q (q (q (w 0x1e20c2c4f51662 0x17f42e441c989ea 0x87664887a4842f 0x31ec25283a91151) (w 0x34fc329896b0592 0x265a110c5831542 0xf8c26382ab829e 0xb4017856e8643)) (q (w 0xabe1578a5e805f 0x1a5c3ab8b750a39 0xe460e38820869b 0x23ba1d0c3db11e5) (w 0x2c920ffc3bf03fe 0x1c940fb43c98c2a 0x1e5c12887c68797 0xb3c38e43e18efa))) (q (q (w 0x24843d543f39576 0x1dfc5828786894f 0xdc01984a489d3 0x155e32187f68a97) (w 0x35a004c00901a9 0x2c06a40d78016 0xee01d800e8017 0x1c2a007c051001d)) (q (w 0x160c28e40519872 0x15fe6b1804a81ab 0xe420f9c0e303e5 0x3420b43918b06) (w 0x17e611b8618882f 0x52a0d8c5790361 0x3442d414b844a 0x12761f7849c8af3)))) (q (q (q (w 0xf5230cc5fd0bf5 0x45c4db461d8916 0x135c0a482f28cc7 0x2542179c62109b2) (w 0x18e2351c6011576 0x17411546398b62 0x1c165a784b48dbf 0x11e446e83810bad)) (q (w 0xe062dd874b11ca 0x13d418f84bf0695 0x23f400d8b311382 0x2f8c5d0471d8856) (w 0xd7401d479b8fc2 0x13fe27f8a108f4f 0x18e60a486390d59 0x1ed62038cdb1a25))) (q (q (w 0x2f123e4c6031729 0xe2c30e47cb8876 0x1f4e21988b48fa3 0x86c108801d0285) (w 0x1f9627b80511776 0x632329cbfb0ca5 0x182c562418d8422 0x207621a840c9017)) (q (w 0x20862db88e71779 0xdec17987090025 0x17ea009c0210706 0x54426f402187e6) (w 0x3222179c63d08c6 0x2a1bdc403066a 0x22027c04f0222 0x2192004c04f0222)))))) (q (q (q (q (q (w 0xdf2027c41f012a 0xe9401c411188ce 0x15ec47485a7059e 0xb3e27786031b16) (w 0x13aa1becc2d1431 0x25421f9c4f302d2 0x2b62413c607142e 0x10ec48b482b84e2)) (q (w 0x213e2368a52908f 0xf8c44a85091491 0x28c42b6485b88c2 0x247a42fc7610ede) (w 0x23e44a8486789ee 0x254244dc60510d3 0x2542451c605183a 0x4fc14042cd859a))) (q (q (w 0x1d32454c2b90bd6 0x1dfc41787890a52 0x10cc09f843d0882 0x1d3669f85eb0852) (w 0x10cc22082491151 0x20be69f88a30852 0x9e619382791375 0x9e4128824d0f21)) (q (w 0x1584632874d06d6 0x10f42208605105e 0x17ac2148433027e 0x94669f88a30572) (w 0x10cc22080530d01 0x2f5c124814d1136 0x94645182cd04a2 0x17ac09f83e10501)))) (q (q (q (w 0xae469f8251056a 0x10a421984411146 0xb3445142518c0a 0x2b41c6425184a2) (w 0x20da13ccc1b081a 0xa0641e88391842 0x31d41f189370555 0x94402988b50502)) (q (w 0xa0644d87dd1a7e 0x1814140814d00d5 0xa063d8889b1a7e 0xa06140824b0f61) (w 0xa04155c48d0fe9 0x1a7427b87968503 0xa063e3828104a2 0xad6248896b140d))) (q (q (w 0xaaa140c6050502 0xaae02987f707c6 0x1df43fa81fd0ff5 0x22b40298d3f0fee) (w 0x94448a87c70502 0x2fbc24682810c0a 0xa0607c829284a3 0xb3647289611005)) (q (w 0x114166853714d5 0x1163fe87dd0e3e 0x1c5a166c8931721 0xb340224327877a) (w 0x10a43f68bbb1a3a 0x204c3fb404584a2 0x149c6bb83511816 0x26dc3928adf0a4a))))) (q (q (q (q (w 0x120c2478c7b0152 0x2e4410f8323083e 0x1cf2166c11d0852 0x1e5c3d887fb064e) (w 0xb363fe82cd064f 0xb341b5c2511005 0xa4c0788008859b 0x130439282d50176)) (q (w 0xc8c58e84ed0906 0x2e444db8295043e 0x53c12583270666 0x1f1c3cb87b10a6e) (w 0xb342e6893d012a 0x7c3fe880106d6 0x944022811d0852 0x11427b825119ae))) (q (q (w 0x13143e88b848013 0x182c21489cf015a 0xbac245836c812b 0x2b945c883231566) (w 0x182c2f0857f061a 0x1ec43ec87dc815b 0x173404a836b015a 0x10a402280090c16)) (q (w 0x2dc2ab873a8013 0x2fd4022c07d0906 0x2cdc26b81750b62 0xbec38d86e70d4a) (w 0x1dbc49c40958fe6 0x2b9c2d88044815b 0x1b9c352809509ae 0x14dc17d80ad0e36)))) (q (q (q (w 0x1e5c3e388010fe6 0x1f7413687fd0fe2 0x47421489350c16 0x2469884f7003e) (w 0x2410982511006 0x2621480091736 0x10a420182e51905 0x273c1088c00808b)) (q (w 0x24022841f091e 0xc1c20440458852 0x187204acc010132 0x273c09584c51342) (w 0x2b60048429170a 0x2de5e28bd91975 0x35fa056c48f0159 0x7e4149880118ea))) (q (q (w 0x1edc29787250b0e 0x4ae27b8b3d00aa 0x300409582430b9d 0x122c24780f90072) (w 0x10a4128841f016e 0x1144e780ad0c16 0x1142d140ad8012 0x2b417289cf0012)) (q (w 0x18044344045970a 0x17ec1648a0e815b 0x117c1da84b2816f 0x5d62308a748257) (w 0x247a0fcc5671219 0x469b424389f2 0xf8c58542c980ce 0xc8c3ef82ea859b))))))) (q (q (q (q (q (q (w 0xb56641807b06ce 0x1f7c38583230d79 0xc9e17d8a66861b 0x1d143b28713135d) (w 0x21bc3fb87f10667 0x13d41c6c7f91002 0x9446bc43b58ffa 0x2cb41f643b5876a)) (q (w 0x177c3d843b5876a 0x1ff43fb87f507c3 0x12c10887fb0f2e 0x157c2fe8cfb141e) (w 0x1fca206c4f7076a 0x12463f883c3124e 0x1efa206c40d1005 0x168e2fe84c18426))) (q (q (w 0x1e8442085df0f71 0x22457645df906a 0x1ad420a84d90c9a 0x2204370871705de) (w 0xf843c886510c6a 0xf8c2b28529098e 0x12941c987f50ff6 0x17f44b584f704a2)) (q (w 0x1f1c1da88030abe 0x130440183d3081a 0x17f44b584a5081a 0x200c128855f076a) (w 0x1b0c19087b28727 0x20244068799100e 0xe4c3fe43e1901e 0x12c25285a307c2)))) (q (q (q (w 0x200c2fe896b04a2 0x13dc20683b50abe 0x1cf43fd439389ea 0x1aa2b2c7970983) (w 0x200c1c985fd016e 0x1fca05bc3b50abe 0x1fec3fc877d0302 0x137430487fd0f2e)) (q (w 0x103412880b71392 0x200c1c985fd09ee 0x2de27a87f1076a 0x2da0c0c45d0dd9) (w 0x9e41a140b7965a 0x182c2e689750bca 0x1d844c442798866 0x12cc25a85930d9a))) (q (q (w 0xed64978a988727 0x18644b5849f1435 0x157c40182170bfa 0x1ff2206cb2d016e) (w 0x10341288053071a 0xe366bc855f0376 0x1fd2206c3ab1905 0x684252459387c6)) (q (w 0x205a2d1c6190232 0x1816403883113e6 0x9ea304c15b0c31 0x168c6bc43a38746) (w 0x157c05b838d1002 0x1fdc42d87fa816f 0x1fe459683ed016e 0x1fd205bc0b714ca))))) (q (q (q (q (w 0x2cb41b580b7071a 0x2140408874816f 0x107c08b80948103 0x21ec1844085884a) (w 0x256203840300e2 0xdae1088d3b1905 0xbb42598d2304f5 0x13443b6438d9362)) (q (w 0xff401f862087db 0xbd41ac43fd9746 0x21cc36b83fd06e6 0x17c43f58567020e) (w 0x23243b086e70bda 0x114429b85d70eb6 0xdae27a836a86e7 0x7a2072c0e517c1))) (q (q (w 0x132c31a41e98776 0x16dc462859a87fb 0x168e32d84a489a3 0x10221ddc3bb0965) (w 0x2a7a30ec301178a 0xb8c13d4651886e 0x13f46924681889e 0x1af647283f48d3b)) (q (w 0x89439f87270cbd 0x197e14d82291162 0x1fc43fa82dd0ef9 0xb7621e84290882) (w 0x18c3cb869d0ef9 0x174412482290e7e 0x1ff4277860f05ba 0x9dc0fd87f307ea)))) (q (q (q (w 0x234414d85d3044a 0x31a0fdc90f11ca 0x17460bf82dd805a 0xfd647283f50ff9) (w 0x1742126c24d13b9 0xaec55b8b6f008e 0xafc0cf8b6e8ba3 0x86c01d80c7005a)) (q (w 0x19ac13f85d10f8e 0x134c32286270d12 0x295446186af0292 0x296c1c285050706) (w 0x2f4c293829b0bb6 0x6b46bb419f91ca 0x116c32d83b11786 0x6c401380290b46))) (q (q (w 0x44c21b83070d2e 0x1542058a05080e 0x9dc52d819f045a 0x149c1fa81fb121e) (w 0x23945e98ce50536 0x239414d88c30fee 0x4b419c41138ff2 0x10cc11284fd172a)) (q (w 0x2b5c3e3419f8c1e 0x1e5c39f82570496 0x10cc487829b033e 0xfd408981fb0c1e) (w 0x210c25b88388227 0x56e0d0815a833f 0x14c0d0c1131005 0xea45c284a48363)))))) (q (q (q (q (q (w 0x2dbc0c985211aee 0x15d42fd82b90232 0x64e128860309f6 0x149c0c98537033d) (w 0x6c412886af03f6 0x6844728bd319ca 0xa6c46187f88327 0x66c289419f91ca)) (q (w 0x20d41bb85da8343 0x239414d85d3033e 0x4cc65e419f80a6 0xdea0d8c44d0d9e) (w 0xaac0cf43398976 0x2dbc63785068557 0x25442fd85270572 0x2f4c155857b0dfa))) (q (q (w 0x1abc0cf860711ca 0x5fc5b7419f87ea 0x1abc0d88b8682ff 0x239414d85db17a6) (w 0x24ac16e80a08363 0x1bf4063810716de 0x2f4c35783f100ba 0x23945de829b0bb6)) (q (w 0x1a24164827f08ce 0x189c322866b0cb2 0xe0c35783850d5a 0xa6c2ed80eb17a6) (w 0x243c14d822d11ca 0x23945e98ce50a0a 0x15c45783c68143 0x2f4c1c186fd0142)))) (q (q (q (w 0x8b447285db01d6 0x189a02bc90f0536 0x2f4c1c18659070a 0x286472829b0bb6) (w 0x284033825b0ffd 0x64c02b83f10082 0x23942ed80eb044e 0x106487829b045a)) (q (w 0xe0c23681b10c81 0x2f4c0df829b0bb6 0x189202bc04111ca 0x1bf434483e707ca) (w 0x23944bf84d304fe 0x5fa050c1bf0d5e 0x11c063802d020e 0x19ac357897f04fe))) (q (q (w 0xe0c32286890c4e 0x2f4c0df829b0bb6 0x139a016c04111ca 0x11340164047967e) (w 0x3ae0c987fe818f 0x2dbc4958133018d 0xa6c2ed80410d5e 0x411a40c791ca)) (q (w 0x31c15f8057005a 0x189c269866b0dfa 0xe0c02081bf0d5e 0x23945e9829b0bb6) (w 0x23405087f48003 0x34e4099877d0fe6 0x3845268cbd04b6 0x104357890f0002))))) (q (q (q (q (w 0xa6c0c985db17a6 0x2016c0eb11ca 0x200c472802d177a 0x196c2bc4001833e) (w 0xcc4101402d86ce 0x13b4331841e8083 0x79c10740578646 0x23628f85a9067e)) (q (w 0x25a2050c5730a8e 0x31e2db845d07ba 0x1c2c070c3010805 0x41e00088da81d7) (w 0x2ab200bc311002d 0xeb4304413388f2 0x1d143fe417f89ca 0x1ec447280e3033f))) (q (q (w 0x1fd41ec86a70de2 0x139418782510ff2 0x5bc2738a0f02ba 0x38e3be84f70b06) (w 0xd4451f852701a9 0x6c647286fb089e 0x160c43380e30f8d 0x5fc40080530fee)) (q (w 0xe8a071c4f70b06 0x158c41888230cc2 0x26bc3a28808837f 0x1bcc43b88e50e22) (w 0x14c20983a30de2 0x4fc2c184e5061e 0xccc40241e78bd6 0x14c0f3881b1032)))) (q (q (q (w 0x139418781bf0c0a 0x4fc02985630b06 0x5fc128865d0bd6 0x1ff40b78a0f00ee) (w 0x13dc2c1826f17ae 0x155c49240e381c6 0x1db44728193068a 0x35f4400413f8bda)) (q (w 0x205c22e88288327 0xe843f5808e837f 0x24bc59080891192 0x253c0f588e8811f) (w 0x18c38a41e789e2 0xc7c216804e83d7 0x26541b9404f89f2 0x175c3ad88c90d7e))) (q (q (w 0x119c1ee85370f0a 0x215c23389d4845b 0x15d40104235904a 0x113c49c80de8043) (w 0x1bfc3b0876f08a2 0xf8c0438a990de6 0x9fe389838c81bf 0xa6e29a85330c79)) (q (w 0x2aa41ad8c1b056d 0xcc0d7865b0816 0x15b43fc41af801a 0x1ec42dd874b11ca) (w 0x200c64085ed0ff6 0x20043ff8c8111b2 0x864029848901fa 0xade6748b908557)))))))) (q (q (q (q (q (q (w 0x945e242ab8556 0xd44fe840b035e 0x10ec32d82b71722 0xadc0678b530556) (w 0x306c2a985e8806b 0xd6c10c80d3035e 0x174c025865b1896 0xadc5c880cf006a)) (q (w 0x3b412f40358426 0x6be182813881a7 0x3ea155c11712b9 0x57439c42b780e2) (w 0x50c611801c8593 0xdc5e883ae85bb 0xcc62c18a7e8623 0x732199caa90951))) (q (q (w 0x4163018105074a 0xd1604386f308e5 0x22e4278857d0839 0xbe408f435b9692) (w 0x24405a42f98e06 0xbac5c84091824e 0x49e0ad8aa0816b 0xdce29b86b30bad)) (q (w 0x50a16ec21b05b9 0x1bcc13f41438436 0x86e3b087650dce 0x7fa13fc56710e5) (w 0x95c0f541ff8ad2 0x15ec0f381cc84af 0x964542437b89e2 0xe0e36082fe84b3)))) (q (q (q (w 0xe364288b7910ad 0xe8e18f849910c9 0x18f21d7c68710e5 0x1ccc6c643c79626) (w 0x23a21f2c7b10d7a 0x26464143f18c06 0x15ec2a581048133 0x7bc09e410584a2)) (q (w 0xc7418d88eb027b 0x14c2c184e709ca 0x1076347820287eb 0x262216c2ff09b5) (w 0x26626e841f022e 0x1d7c4e084f51a55 0x1136488887c822f 0x158442a87e50c29))) (q (q (w 0x22ba239c26500d2 0x157c27244a996a2 0x23443b7863e896f 0x335225dc6f10de6) (w 0x134e04d847306d6 0x200226ec6151661 0x12141ea44fd9016 0x28b443d8129098a)) (q (w 0x12c2bf85e5090e 0x182c2208d0b029a 0x22c0448a9a8253 0x17cc6ac85690ace) (w 0x1a5446486a10c6a 0x358c14a871f044e 0xf8c31d87fb0bca 0x1e5c3d887f5029e))))) (q (q (q (q (w 0x92409487f70f8e 0x248c3fe80a30b9a 0x5342208d0b0012 0x2612888030c16) (w 0x1ba434d81430f2d 0x1df41a188c70fe6 0xf745da40a38f62 0x1fc400e80a28253)) (q (w 0xf8c69440a38012 0x11421987f5122a 0x131c0a680090efa 0xd0e3058a1f0ff6) (w 0xd4c0cd81971105 0x1c8c1e688a706aa 0x25b438b805900c2 0xd0c46387f302d6))) (q (q (w 0x1fc44018529098e 0x1fdc004877d0ffa 0x1fec0a680b704a2 0x1f74051860b143e) (w 0x8a446681ea80b3 0x1a6c3f287b70f2e 0x1fcc14a87b100c6 0x12c58785e5143e)) (q (w 0x182c3f8877d00b2 0x276c2f940598012 0x944401841f00fa 0x13f402c40618852) (w 0x131c09440599002 0x1df43d887fb0fe6 0x9e429387f70fe2 0x84c6b1848702b2)))) (q (q (q (w 0x13f4004860b00b2 0xe2c3aa40099002 0x2f145ba40598246 0x48e329806a8147) (w 0x412094c29f15c1 0x12a4119415989de 0x1bcc47284d707f6 0x1dbc3b6871b0dce)) (q (w 0xfd20b5c3db0a6e 0x11c431941eb81c6 0x1fd2119c2250ff2 0x10ac3be87c701be) (w 0x353c2808471119e 0x1ec43fc88030fee 0x24e445e8b4c81bf 0xa7c1b987d4853f))) (q (q (w 0x14dc688434388e2 0xdce41687cd1272 0xf6c1a183ed14f1 0x1ec21a1c47106e6) (w 0x1f740e4834303e6 0x1fe46a780df0136 0x357206fc3ef1006 0x7ee3ee81fb0eda)) (q (w 0x356a1a1c0df07de 0x13c26e8acb094e 0x37c3fc84710ba6 0xd0c04d87f707ba) (w 0x353c119434387de 0x1a06fc34301be 0x1d84003c05d0ece 0x326c44a87b11132)))))) (q (q (q (q (q (w 0x9ec18789c719ca 0xf6c04d87f70976 0x11c40f987f50836 0x226202ec80307de) (w 0x22543d88157000e 0x14343a285370ec2 0x26c3fa87fd0fee 0x11c402e80e506d6)) (q (w 0xca43fc880307de 0x13d403c84f501be 0x1fdc11687fc800f 0x1dbc3738a0a80bb) (w 0x7cc5f0407988e2 0xfbc2ed809b199e 0x37c03c87f681bf 0x1e6238876d11ca))) (q (q (w 0x176c07f81c1076d 0x1d8422884b50bae 0x234437386bf0e1e 0xf743f88a090dc6) (w 0x37e03c880308e2 0x26c38f80790be1 0xfbc00380df0fee 0x602003c7f91006)) (q (w 0x1db437388e50e8a 0x24b46c440798ede 0x37e3fb87fd09d2 0x1a072c11d0319) (w 0x55e003818d023a 0x1fe4238821913ad 0x18c3bf4181800e 0x11f406f41c18f66)))) (q (q (q (w 0x1b9c389811d09ba 0x55c0c087610eca 0x1fe423883ef0ba6 0x2dc45940df800e) (w 0x606108800682af 0x18542b040df81be 0x277a119c5d304ca 0x37407f86cd0fd6)) (q (w 0x114425a83bb0fea 0x232435f8713093a 0x1d843ad87650dce 0x1fdc28687fd124a) (w 0x172455e844509a6 0x1c06f85d30c2a 0xfbc3fc84711006 0x26bc1c984aa81bb))) (q (q (w 0x23cc37987131782 0x1fac3b0875b0eca 0x1ff449286050bda 0x1fdc03c850d046e) (w 0x6041198cd50136 0xfbc00385d308e2 0x1fe440184f501be 0x8643ee407981ba)) (q (w 0x84466840dd800e 0x1c3fc84710eb6 0x18d4284839c81bf 0x1afc2f68af9089e) (w 0x37413b80df1192 0x1fe4401847107ba 0x90206ec0790b22 0x26c0f987dd08e6))))) (q (q (q (q (w 0xfbc2e980dd0fee 0x1fc2003c079000e 0x1e623887fd1792 0x1441a440dd8ff2) (w 0x1b3413d877f061e 0x1b9c1fb82ed0de6 0xf0c02987f707ba 0xecc25a80070ec2)) (q (w 0x1d9438987f50966 0x111206fc7f908e2 0x13bc51387c906f6 0x1c06f87fd0c06) (w 0x1d9438984b30766 0x37e3fc847107de 0x3fe2eb8527059d 0x3fc029819f0fed))) (q (q (w 0x1fe4238800701be 0x30da06fc00717da 0x17d44aa8abd09c2 0x17ec07fc11d04ce) (w 0x143a0c0c00701be 0x201c406852b0d02 0xfe422889af007e 0x1b9c37986bf0e26)) (q (w 0x33343b0875b0eca 0xf743fc8471016e 0x180c3fe80530fee 0x1f7406f811d000e) (w 0xe444a680b2833f 0x1541a8811b0176 0x1c4c1fc844f096a 0x1d6c3b286e70d7e)))) (q (w 0xfbc2a583dd0ec2 0x11c40cf8be1003e 0x99c02987f70ff2 0x1c0c08603023a) (w 0x219c10c80df0cda 0x7e00380df01fe 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,229256563482677),(3,1144051209583173717),(4,16711950460),(5,981891931754954907),(7,13020446871),(8,136905372737717),(9,59157298673058875914757690298940456978),(10,64473561576999749432685049346540142616),(11,2804229382568962916361),(15,9187487459489774280789),(16,9445881516151193477303),(17,58488303684595851873930635012559044633),(22,8671014670166650208430),(23,1648379043718709279),(24,222656339492894),(26,120410818961567),(29,13020446739),(32,115463631965613179963539496),(34,9187559536327413899464),(35,8781695132410152673438),(36,136903627808937),(37,139104932937947),(38,136904902926505),(39,118210990252185),(40,13490380969),(41,2089179),(43,1058464674117869734),(44,633897843965299299152028696725),(45,544983389372350486),(46,1080983765860196437),(47,70730425426569326612176995),(48,616562149574464424689468375095),(50,12544200348022960726045),(52,1121524964774281385),(53,9445872508402115494068),(54,136905372377213),(57,74961665921339462379929781),(59,136903493230745),(60,1080973870121099349),(61,127557778710696),(64,26297014565956549695709207),(65,26297272775326039678287880),(66,616559127186155482906608713880),(70,77380144857966264643813544),(71,124826276740065086843314206),(72,557138306830746684840423358600),(74,76473229033234569377570969),(76,972895729227309208),(77,136903896236219),(79,4685981949314378358857),(80,9445872508951938793640),(81,71636234397104355530702997),(82,1720444884228071486),(83,93696436884974090198638617),(86,140204712927419),(90,111063963566267),(91,136905305702511),(92,15973531811),(96,123159329726664),(99,544988887333380116),(101,8634062633576015929516),(104,107603032030833776471711840),(105,29017651170518961222033452),(106,140203572158666),(107,981891933634019483),(110,1080987069294026837),(111,9187487455639403208789),(112,118761551634627),(113,140204444573865),(114,136903627563177),(115,1585329197751541789),(117,118761551634615),(119,1071967225521758377),(122,1008925078082298014),(129,1396146674501689375),(130,77078208564476385152270504),(131,563016477834674229),(133,123157987205275),(135,9445746394416664510616),(136,229256563744853),(137,15385706023608358756405),(139,9187559530829721444488),(142,136903627563161),(143,1585320401255505945),(145,77380661434356521206497460),(147,140754603041000),(148,314474551788383930695167729708),(149,1585320401255915597),(150,100067638968377),(152,195720317820963),(153,1531292598487629901),(154,118211795427476),(156,118211795820740),(157,140204713058539),(158,100067035119783),(159,623997043254094182347870945333),(161,1121496924610175112),(165,756671261878689812),(166,16980582641),(169,22971509232241996432949276),(171,9187559541275820097621),(172,9408961006404600660136),(173,1900735),(181,115759259423073763219505211),(183,136904969674921),(186,14020088499305101828141),(188,188022327418947),(189,520009945263184042463282894520155323465752),(191,1148557009912447208),(194,9408961005854979186889),(195,1085495066834026654),(196,9150666055325813620921),(198,1121514516997546136),(201,9298059795203669811285),(208,109411771653782902739001379),(209,27716837458),(211,15680813449723218821190),(213,8892402629444485013660),(215,118211795853513),(216,1032519070455540299805156401234),(218,1080956278068961333),(219,1603410123627044949),(221,136905171329225),(223,8265105231896610824278),(224,7379508360985335889941),(225,97318457401512),(227,130857655943341),(228,16711868617),(229,851282596235452572),(230,77380144857964063808143528),(234,70125113921495876400087193),(235,544982289659535380),(236,767545796013791509567739592732),(237,115463336817676664395079716),(238,139104060276917),(240,959373384130699413),(241,13135613054937746448420),(243,9445881516149381341359),(244,544997684500242511),(245,9408961003107273744566),(246,77380144830938067863404719),(249,1144051210724737205),(250,1053959974776938552),(251,129206173687978),(252,572023680713482296),(253,76775976978943047749312565),(254,481935193746628633),(255,4685981960857706684457),(260,136903493329049),(267,1148557009912398040),(269,943380435602896134665382060117),(270,107603253139530841525674037),(272,77380661416339373246824616),(273,6936799510801490445624709250039836),(278,572025879736836181),(282,628946083328137066932733698104),(287,138553498247259),(288,1144037462735388731),(289,130855374086313),(294,4685738737340367708182),(296,17114800353),(297,100066833408057),(298,100065759666233),(299,13134464626585258762265),(300,66524010586132),(302,911196413097301902847384584298),(303,29017651170518961221894172),(308,8301940156211544694937),(309,229255355752515),(313,1032469801194174106426063364117),(316,1139547610023633083),(317,188022327517254),(319,14462819373070820950046),(320,7010605014608973611157),(324,210022828949631),(327,66527702114372),(333,1747465382212231196),(335,4685864854623011397657),(338,2804179850670448672796),(341,12215058583),(342,139101912670389),(343,76471347307690522244784276),(345,963883583579685063),(346,1153061708313141431),(347,7859159740101682217113),(350,139104395993276),(354,309507981736482249234144673822),(356,15570165799),(357,140201558532283),(358,66527030894679),(360,113812272791734),(361,130855172759721),(362,75264303227131839737405608),(364,188022327386179),(365,1486237360290619461),(366,9187437916045381542040),(367,3858494480456550634180848156528324769718059026),(368,1468227909583437895),(369,445897599628140562),(376,1540292101295194191),(377,117278939093348055045808156),(379,1896133105095721112),(380,3579078222949680128025),(388,76473265913203121821540508),(389,15704465490),(390,75264303290184433745428663),(392,127557241847976),(395,1558296054712672282),(400,3984978655115009761321),(403,1603340848153141321),(406,28254748754),(407,4612176944325768675356),(408,9408897934567461470370),(409,76775054668771955555393706),(411,8855491066420986871864),(412,8301998720601571311815),(415,9445818464107142906029),(418,1896135295729328153),(419,8560262144832692625603),(421,72544109475053028991615112),(422,76171182144862936817533125),(427,1711436585461260333),(429,132505581297865),(432,120410416382147),(437,136902688022696),(442,1558295504352813082),(443,138553095626845),(444,193520556679237),(446,8892375591904540614814),(448,4612231001816760426552),(449,14315051745353585434690),(450,208915598319661),(454,76775645036595923336593464),(456,1148547111153352890),(459,106398090135930782821769248),(460,13577312606038266601520),(461,208915598368813),(462,1022576859977044976198056820766),(463,945889565199456721862931316802),(464,1860056470931546191),(465,127558047424713),(469,130857454723267),(471,164382223220766),(474,227055258755094),(478,227065259180159),(479,1720444884227678255),(483,960734560909854218309828255788),(484,76776087826070365852475545),(485,129206173876399),(486,1630372891680661578),(489,2089050),(491,9298167936026592124982),(492,1540281106178695193),(495,216059739791394),(496,594281949061174284179165478984),(498,554657590532221973232192684091),(504,140204444623038),(505,1085498365369049257),(510,27716632611),(511,12544686773617027620917),(514,111064164892867),(518,130857454723253),(520,15680241429891399819337),(523,8892375586956536889512),(526,1783452393560965160),(531,118211795656857),(534,881511234578519723293373120548),(543,8892344063958369771673),(550,945824577541238800366258470942),(556,1071985918561861795),(561,213312839983132),(575,959374484850303128),(584,7822320269307241259095),(587,15385147566257502584885),(589,11363739314099469885459),(592,1148548761293234345),(593,139653010899158),(594,123159665295518),(596,1752088278179962901),(600,9445881522748665897143),(603,15570878575),(605,12655038442301070942290),(608,1603410117788082217),(614,140204712927405),(615,77380439902221023339831381),(616,544997684567212080),(637,1148554810352115913),(639,77380661380295731948413097),(645,132506923630758),(646,119861130461267),(663,130855172759727),(664,195720250826797),(669,508966687920586770),(671,14021128846211247677481),(674,37480832969676653955743772),(676,77380144857965714686615757),(677,15034138799),(682,8670879544034544943271),(685,136903694672041),(690,1603410121479561269),(699,132507192090782),(700,8671014656971906597022),(704,7969961830873688359064),(708,140203773485214),(710,1139542662825025693),(711,1720503709039730750),(713,14362042451),(716,4612122918174146912309),(720,1153060609002766549),(721,1008926727417217226),(722,109964384485466),(727,77380144857964063808233641),(729,4169401060405856084041),(730,1531274456545533971),(737,136905372737737),(739,14429708378),(751,579423646275047544323425697879),(764,11438125272444625674278),(770,623986465153501310516911063122),(780,1148557009912447166),(781,213859441066002),(782,65289853477496115269173400),(783,216058464321554),(784,26374594578),(785,218257487577106),(788,224855362748446),(789,508960090314416201),(790,544997683828957216),(791,3481897),(792,1396146674501804054),(794,27716763730),(795,116556621914203),(796,1878047777616207907),(797,508965587268313129),(798,213310356422684),(800,217708402933788),(801,138552692940891),(802,222656205258780),(803,28454961234),(804,213860246470686),(805,3416427),(806,217708537167902),(807,28253634642),(808,1121513418694000809),(809,1153061708111806650),(810,3219733),(811,572017631923200022),(813,14698496159),(815,762635143467024449317326225461),(818,27808430166957160193761300),(819,3186971),(820,544982289659494429),(822,136902688039065),(823,4612122917624391098421),(825,15101255854),(826,5030532812734094794273749453684884),(827,120410080477333),(829,3252519),(831,59152836550375828698353982977071194140),(832,57496047646921996804430357535576883218),(833,1752110270291730462),(834,3186987),(841,1517740015546105896),(843,13624737989),(844,3449141),(847,1950089428534067220),(848,3383607),(849,1148557008972816567),(850,3449143),(852,3547447),(853,118761551651016),(854,27985068067),(855,3416379),(856,762596454446163486473525157912),(858,1540278906819895327),(859,29319808815912930834153497),(861,2877975834164675854366),(863,3383643),(865,1053952271551668296),(866,3252549),(868,3252551),(871,218259165700130),(872,1711436585461309485),(873,3481929),(874,3187019),(875,3219787),(876,2804103275731411501080),(879,11363577186163292930067),(882,544986138151632969),(883,3449173),(885,27808503967444253914079257),(887,15497012487297430003756),(889,3449175),(891,3514715),(893,3416411),(894,27985199186),(896,3219805),(897,12765583798204147130397),(898,14094897809208430526495),(899,1711436584387567645),(900,1603340845535633449),(901,1589431),(905,3514721),(908,544994935116857380),(909,3449189),(910,9187559530828915974296),(911,139650460467263),(914,13288988843),(916,3187055),(918,136903493492920),(923,3481969),(924,15570616431),(926,1603343596931948585),(928,9298240007917838893258),(929,563016481458896932),(930,1711436585461620827),(931,4612172440176251281428),(935,4612194957624632320041),(939,76171182144862936817508547),(940,1071986469458288813),(942,3615976216347537743897),(948,1724940787072729168),(949,594281344819634415148780257416),(956,1148557009912258747),(960,118761551470749),(965,594271671346753880898440675381),(966,4169401059855831834697),(973,114856808255410536155144250),(975,1067471873238204571),(979,1058458625998340115),(980,130306625151181),(981,12544740816812556042293),(982,77380440019371244205277336),(983,226511610380409),(986,75263934292250915369451706),(987,98967322034233),(989,1080992565509857332),(991,1153061706232447158),(992,16980582512),(993,140754199847065),(996,1148554810351870121),(997,75263639117312591165358229),(999,13909417057456738754619),(1001,136905372737749),(1003,37783101322573159217193033),(1004,1121524408843198517),(1005,767599599042507517036168462398),(1007,1121524415018467525),(1013,25636626479),(1038,1013427027301310612),(1040,563016479579480093),(1043,140203907621051),(1045,77380440019352552373289112),(1053,16980475965),(1055,136905372737689),(1059,1153058409979486361),(1063,1711436583984865309),(1066,132506923229353),(1068,4612231013362437939256),(1071,1039908021006678172207969394741),(1072,74962256307204769859534900),(1073,9372026982013452271782),(1074,15570878622),(1077,1071986469458452675),(1078,66527030820920),(1080,4464621033075925188664),(1081,215509513912350),(1084,1720444884026351671),(1085,139104127639708),(1087,1044953875235848390),(1090,25692477869176789232009237),(1091,2804125800877313556508),(1092,216059135492124),(1093,2878034374362090684444),(1094,1071985916615409820),(1095,1139541013624758459),(1096,27808651550417786673471513),(1099,11437373172956122243097),(1100,563009333156814868),(1102,207273646194756),(1103,140754468577483),(1104,1958079),(1106,132506923385002),(1107,1630365194897940522),(1111,26106159122),(1113,8855491120852114456661),(1114,136905372737752),(1115,544968544019193876),(1116,118211795820694),(1117,179775386009630),(1119,1148550409621127334),(1120,15704399981),(1121,1711436584387829820),(1122,3088753),(1124,3383679),(1128,3416405),(1129,544986138151632964),(1130,495210171447638951433953779737),(1131,1071985917823606954),(1132,25703686200),(1133,27918278712),(1135,544968543952085028),(1136,1153058408234655928),(1137,1121523864994226360),(1138,3416445),(1140,140754603090110),(1141,8781708644858772078762),(1142,118761551667395),(1144,210015244656719),(1145,1860056470931521615),(1146,25301082174),(1147,69827109044280),(1150,1121515067961417897),(1152,3449209),(1153,118761551667401),(1154,1324112719359836199),(1155,139104396091548),(1156,3416421),(1158,69827109437496),(1159,3416373),(1160,210015244394575),(1161,11364333889856939139108),(1164,1585335794821455904),(1165,113262516822174),(1166,130857454723273),(1167,130857454461097),(1170,208915598811228),(1172,1585329197751541792),(1174,12544222869319833788441),(1175,3383639),(1176,1121526613773295805),(1180,210015244214327),(1181,15973269575),(1183,115463853646305335274045495),(1184,8523817022),(1185,3407993),(1186,3121273),(1187,544982289659494420),(1188,77380144830929271770128542),(1191,9445818460806795624623),(1192,17114603694),(1193,136903627448473),(1194,131406673658014),(1195,38386604875560910487625753),(1199,264946674236744959268122492955),(1201,4132570630348928827422),(1203,1153060606049755323),(1205,140754603065503),(1207,7379454317789807525941),(1209,68727597834332),(1210,140754468511931),(1211,130855374209193),(1212,11363460092572981239833),(1217,195720251088973),(1218,616566683747421940270312759481),(1219,14295400517),(1221,139104396083425),(1222,213860850753570),(1223,1603340847549096009),(1224,7822230218754163810345),(1225,13577312605488510935113),(1226,210015244656747),(1229,195720318378020),(1230,130855172759715),(1233,123709488275652),(1236,25637150847),(1237,8560226109437798056007),(1238,3210116307782828728345),(1239,1585329197751697481),(1240,1531274456680013892),(1241,1531277205727518793),(1243,16040943774),(1244,4464548965035050205204),(1245,4746613749671752969906445811007544),(1247,11364149211492333846564),(1249,544997683829112905),(1251,132506923630790),(1252,1153058408234393753),(1253,11363739317399145783337),(1254,127557174870174),(1255,123709488275604),(1256,563016481123303480),(1258,563016481458847800),(1260,1062978718233239739),(1262,571989592027619350),(1263,2877899259225504448536),(1265,14698537114),(1266,130857454346403),(1267,118761551274137),(1268,1657393389933281360),(1269,230905831235613),(1273,4612194975768520573001),(1275,1603343596327903268),(1277,1139543212782231701),(1280,107214867447988),(1282,136903627808916),(1287,17114521774),(1288,77380661380308926557708457),(1294,140204444623063),(1295,140754468823221),(1299,1148554810352271576),(1301,136902688022681),(1302,112712626946228),(1304,210015244181535),(1305,131957302050973),(1306,1720475121737383995),(1307,107606351922296704683540516),(1308,3394592769463074332697),(1309,563016481123041336),(1310,572025879401054268),(1311,1711436585126076507),(1313,1153058407294771353),(1314,1053958868621434964),(1317,188022595969094),(1319,1396176911138742319),(1323,132507057873052),(1325,129758144454851),(1331,195720318378052),(1332,837768498012176421),(1333,1711466822836781115),(1337,210018935758907),(1339,210019204644991),(1341,13893140675),(1342,132507124703430),(1344,129206509322402),(1345,1085498367852232860),(1347,89464975092337560468619289),(1348,13135135721761327120452),(1349,1540278906014588953),(1354,98967321780281),(1355,12544222867120810532893),(1356,188022595969046),(1358,7017939052736485233372188291481618),(1363,837769594772856888),(1365,1765429197884588056),(1371,572011034249224247),(1372,544994935116832809),(1375,1270046982970499095),(1376,1153058407294894233),(1379,140754200207561),(1380,12765556771658043416595),(1381,132506923491529),(1382,139646097408056),(1383,27505866598602031528951835),(1384,1153058408905498777),(1385,139103993036956),(1386,117111142981787),(1388,140754200436920),(1389,544989437089210424),(1391,129758144192687),(1394,140754468823227),(1395,11437553315291949621270),(1396,14094708658021329199151),(1399,11363460092572981370921),(1400,76775349843705331554361545),(1401,1585320401255899209),(1402,118211795779737),(1403,1153058409375523029),(1404,210015244214303),(1405,572023677089415223),(1406,572019282264465481),(1407,14021056788617881100317),(1408,140754468872427),(1409,14227824723),(1411,213860716535842),(1413,8120975442),(1414,1531273906789957709),(1416,15705137349),(1417,11363577187812761837597),(1418,66527634800696),(1419,68727597662268),(1420,12765646848598930481178),(1421,1751970081485447198),(1422,75264413970637328915742882),(1423,13356510121307851538474),(1424,188022327517206),(1425,136903694680233),(1426,140754200109209),(1428,11274723365),(1429,1540278906820091977),(1430,131957099847791),(1431,1144045709810909342),(1432,140754200223945),(1435,1603340846676647972),(1436,4464526443736432287763),(1437,164712784203381060304669810682378391371804),(1438,98966449619093),(1441,102266125508775),(1447,210015244001311),(1448,188022326992915),(1450,77380144857966262831407275),(1451,155585995964444),(1453,195717969240100),(1454,132507124555945),(1457,129207314768059),(1459,1387139475112747028),(1460,140204713017569),(1461,140203504746662),(1464,8121049170),(1466,130305551278274),(1467,1585329197751640141),(1468,544997684500004920),(1469,76171108353383040204259500),(1471,16107151469),(1474,136903627808964),(1476,136901614280841),(1478,136903694655657),(1480,1589435),(1481,1153058407294886057),(1482,1153058409979240617),(1483,1482806),(1485,118761551470745),(1491,1711436585126027341),(1492,208915598680141),(1494,195721459228708),(1495,210023768522986),(1496,140204712927420),(1497,66528037658660),(1499,1720444884227645487),(1500,7464758664006353824778966415245360),(1503,1540278906819960863),(1504,14094852773211485650975),(1506,878300893853974677),(1507,23019143250),(1510,139104060137653),(1511,4612194975768654815305),(1512,100067236446375),(1514,11363577188362450542617),(1515,140204444623032),(1516,810737553594581141),(1518,1585335794821455952),(1519,11437553315291949621286),(1520,208923316428892),(1521,1080966173539803194),(1525,8670956120623252308167),(1526,17114521783),(1528,130857454461103),(1533,140754603040983),(1534,1013427027838517396),(1537,1139541563380416668),(1539,1067454278904684692),(1542,9335137999664885350570),(1545,139104395993275),(1547,140204713058491),(1548,117111143178397),(1549,139101912670395),(1551,13577871053491706536009),(1555,123709353566356),(1557,1878069771338784859),(1558,16175194270),(1559,130856313708710),(1560,130856313610415),(1565,141302345408708),(1568,140204713058485),(1569,1148547113166758089),(1571,7859195747451714076725),(1576,117659959255191),(1577,29017651170518961557438492),(1579,1711491017931202668),(1580,139104060276923),(1582,1720477324451766382),(1585,963886880972759098),(1593,206720401080441),(1594,138554573144173),(1595,76776087826070365852598456),(1596,119310435016898),(1598,129208186953897),(1600,136351657132089),(1601,1589429),(1602,986394983572717723),(1603,8634062623129380282530),(1606,959373385405841557),(1608,1603350194001715241),(1611,1062978718233223341),(1612,1585377027581288540),(1613,208922913775708),(1614,1603350193397997645),(1618,1080962877890748475),(1619,139104396075233),(1620,12483518613),(1622,959373384130732181),(1623,972894630520987810),(1624,13020446869),(1627,7859231816388424515733),(1628,25637666926),(1631,1144037463138140328),(1633,195719647174733),(1635,117111478722713),(1636,123709353795737),(1639,102266662002749),(1640,1711470125062791260),(1641,1153058408100339881),(1642,1080966177231274111),(1643,1144046259231162536),(1649,572023680713711672),(1650,15704498285),(1651,1053911040402096184),(1656,5192893617573409747063214485872798),(1659,1711496516295360637),(1667,131949516382244),(1676,756666866986532917),(1677,1121515067961319577),(1679,1121528813937500344),(1683,1153058409375260853),(1685,136904768757969),(1687,594278926082389320971288707157),(1689,1080994218401947820),(1692,136351656124469),(1694,1153061708313223393),(1696,139104395993269),(1697,756674562896650293),(1699,13577704420305493917793),(1703,136902687924377),(1710,210023768080566),(1715,83568722632727),(1717,15570952395),(1718,8855491120852920500334),(1722,16108044397),(1723,1071985917353828522),(1725,900812289283104805),(1726,7379260641565823656021),(1731,6198669020846197506101),(1734,13577812554525507960940),(1735,1157562009405563078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17dc5608bd700f1 0x1fe406f8267003e 0x2c9403c401f800e 0x10bc08240b38ff2) (w 0x1c05984ef144e 0x372059c7c3164a 0x2ce00380b30c06 0x2ee2a58bd109cd)) (q (w 0x11c43fa821b1935 0x13d4221801f03d6 0x6143fc80070166 0x2cc27a8443144e) (w 0x180c1a540b3800e 0x13d4598842b063e 0x37c50e80dc81bf 0x37605980070036))) (q (q (w 0x37e59885f50941 0x1c06f8a1d00f1 0x1d8206ec0dd0ff2 0x11c406fcc9b05ee) (w 0xfbc06e801f0ff2 0x3fe00380e30166 0x11c406f85830175 0x37400f80070ff2)) (q (w 0x1e07f80b307de 0x1c27784f500f1 0x16d417140078ff2 0x1afc18b401f84f6) (w 0xecc4d5827a80f3 0xdaa059c4b30fea 0x26c02e40bb91fa 0x94440183ef0b86)))) (q (q (q (w 0x6d4401405d800e 0x4b43a340dd8fba 0x1ff4031855b0a6e 0x333c06e8d1b0efa) (w 0x94421e80bb00ba 0x10f405d87b1000e 0x17600385c3000e 0x119c3fa88910f8d)) (q (w 0x1eb205dc7b10efa 0x1740db40dd8c1e 0x1ff449287610e36 0x26c0348cd481bf) (w 0x37406f84670fee 0x94440183ef0852 0x1f6468f40df800e 0x1f743d88271036a))) (q (q (w 0x2ec3fb809b00d2 0x1c128880301be 0x1a6003883f07de 0x1a43fe8b2d027d) (w 0xfbc00382511006 0x7ea034c7b10ba6 0x1c3d883ef04a2 0x26c11687f68177)) (q (w 0x94440187fd0176 0x20fc05dc3ef000e 0x34ac2d740df800e 0x13bc56c857304e2) (w 0x1a405d860f01be 0x2fac4524069800e 0x142c4e3833f1686 0x86466a40bb8ae6))))) (q (q (q (q (w 0x2b4430782511006 0x11042ad800700d2 0x1a206fc069000e 0x17406f801d0286) (w 0x3fe4f9878a803b 0x119c1ee89f30f79 0x7406f805d01fe 0x3fe3fb846707ba)) (q (w 0x203c0e085371131 0x17406f87f701fe 0x3fc04d8cd481ff 0x94440183ef003a) (w 0xfbc32f401d800e 0x3fc19387b281ff 0x29ac3b0871b0d32 0x92405d8ce51376))) (q (q (w 0x13bc56c87dd0852 0x1741f7809b116a 0x1c3078b9501be 0x25ba05dc01d00d2) (w 0x37c3fb83dd00ba 0x1a4003860f172a 0x763d880bb003a 0x1a628f81c30b59)) (q (w 0x7205dc71f0be1 0x1ff4008c0070022 0x1df414f87f481bf 0x1f7400382511006) (w 0x3fe3e383ef0136 0x143423381930c09 0x174c1f780ff0fee 0x35f207fc0df00ba)))) (q (q (q (w 0x1fd43fb846700ba 0x19240b58a30820b 0x11e451e829d0c7a 0x2f3c04f81ff08f6) (w 0x14dc3f8879705f6 0x1fd402e880307b6 0x94404d87dd0e3e 0x2c8c3e383ef000e)) (q (w 0x3fc220826d020a 0x37e00e800701be 0x7606f82110039 0x1743f889f30ff9) (w 0x4623383dd0022 0x4402ec4830fed 0xaca003c007003a 0x1c3f940119ad6))) (q (q (w 0x1d244648704803b 0x113a06fc7530e26 0x1a4207fc35308ca 0x162c50741058062) (w 0x5ae18f88be827f 0x2a0417283cb0071 0x60633b83670816 0x2420c2ca5b1721)) (q (w 0x7540b2803903c2 0x32da0c5c0190316 0x64e2018407060a 0x23240cfc5f10fb5) (w 0x6d63b0875b0d4a 0x1d2447983811115 0x4c411c41b78b76 0x16a425f85aa8263)))))) (q (q (q (q (q (w 0x7820e0c20b0a4e 0x3846574095812a 0x75651982b08387 0x1d0a070c0e10325) (w 0x53c31e849b115e 0x1d2c48788e5070a 0x235c22c41938b76 0x7ae2c180b90282)) (q (w 0x88a0c3c325030d 0x274451d8477037a 0xf601e861e83f7 0x311a017c02f0bd9) (w 0xbfa0ffc5e9052a 0x13544a3421b86f2 0xb6c28842238b62 0x8b634286d5033a))) (q (q (w 0x17b204ac095080d 0x5a427988030e72 0x1e5c6ae87491192 0x16ec3a488c9029e) (w 0x8e66c687fc8467 0x17b43b88737158e 0x342132c0b71006 0x1cdc3b7871b1a8e)) (q (w 0x149c13240d18ee2 0x174c0048ae50bc2 0xbb40594265829a 0x1b9c37987131362) (w 0x11742f6876f0ee6 0x7440040b38fea 0xa7e22e87f884e3 0x205c0df85b3100d)))) (q (q (q (w 0x12da0dfc82d1052 0x160c0bf42b3861e 0xb6e51f87f8859f 0x1e5c3fe84c10f61) (w 0x2afc1b88b5685c7 0x195c25a84b301b6 0x1bdc22784510e26 0x36e1f185ed0ee6)) (q (w 0x116a16ec07705b9 0x162459742f796c6 0x2b92192c11905ff 0x5d406d433f8bfa) (w 0x11843d8855f0fea 0xb6c29387f90a3e 0x9dc219843b036a 0x100c10c88031002))) (q (q (w 0xae417383630596 0xa2c10982f70fee 0xc9429241759722 0x5d6145821902ea) (w 0x188c044807f0f05 0x2d9c11581bd0c82 0x8ec3d8845f0452 0xadc02a812d0ff2)) (q (w 0x4ba03fc0d901f6 0x3d608680f50876 0x4361a88593089d 0x14942af80db0fe9) (w 0x8a411581bd021a 0x4b43fc807f0f62 0x2b4c07d82b700aa 0x1a6416b87c704ee))))) (q (q (q (q (w 0x1db437d876f0d4a 0xcfc40182190be2 0x5d413c80f504f2 0x84c17b87f70572) (w 0x1fe5c8828b0506 0xbfc29282e71709 0x2e44145807f0232 0x10dc6bb407f8432)) (q (w 0x1fa06dc4070816 0x2cf4140407f851a 0xb9c201843b178a 0x1fc1098b910a4a) (w 0xa444f140db81b6 0x3d60d480350072 0x4361f18bc70829 0x9e40bac6190945))) (q (q (w 0x128a140c0f5036b 0x3763d680dd0c06 0x1c41d682eb0802 0x1d5c53d42839506) (w 0x84c07a82190506 0x6d406d85191722 0xa0e06d807f01ea 0x5d6400800902e9)) (q (w 0x1eb2145cbdd0ff1 0xa36219860f184e 0xa3425186030bf5 0xc040ba85d3069a) (w 0x1fc07a821905d6 0x36c28c8b910426 0xb9420541758506 0x5d61418b9102ea)))) (q (q (q (w 0xa0606d807f0501 0xa0e38989190ff1 0x3ec08d82db0eca 0x1fdc06e84330802) (w 0x37409282b681bb 0xac1408801069a 0x86417583010606 0x2e4410980f5034a)) (q (w 0x14642938291050a 0x36c0d481750072 0x128c1f8855c81bb 0x10cc21d8bc5004e) (w 0x3d40d2840b0806 0xb9406d821300fe 0x3d40da8b9101ba 0x17ea06ec0db00fe))) (q (q (w 0x100c21984a31b1e 0x37428e886b05d2 0x36c5c8807f01ea 0x496435840281bb) (w 0xb9404280710269 0x1ea401584030602 0x2e4406e8425024a 0x36e10c80db034a)) (q (w 0x31da06ec0250f3d 0x11420f80a9027e 0x281418082e5167a 0x21ec52b84250806) (w 0x84c5c8829301ba 0x36c03f85171262 0xb9c64b40a9884a 0x109420181259722))))))) (q (q (q (q (q (q (w 0xc8c05a40a98152 0x2a4015830306ba 0x279c04240a99722 0x100c013830105ca) (w 0x8640548b91084a 0x17b41418772810b 0x17a407d88010236 0x1fdc142855f1006)) (q (w 0x101c219852301ea 0x102a054c0d501b6 0x2a65c880a905ce 0x1fd207ac0d50945) (w 0x1df208dc23d1ace 0x17b43b787f5068a 0x146c07a82511006 0x3e40388293030a))) (q (q (w 0x157c10c87c70152 0x21603f80db010a 0x2a629182e70805 0x2a40d288ed0055) (w 0x2141098bc50876 0x49401540a99722 0x214054840b0606 0x3e43e540859722)) (q (w 0x1572054c40b0806 0x223c0548303114a 0x145c28a829303a6 0x1fc5c88213010a) (w 0x1cdc11c407f81b6 0x200c2f68771010b 0x32421985890aee 0x149c03f855f01ba)))) (q (q (q (w 0x45400540a981b6 0x16142c38039006a 0xc04054800b81b6 0x3c43e540a980fe) (w 0x1fc054840b0806 0x2c03f40a98426 0x2a429182e715aa 0x2e5c8807f0522)) (q (w 0x188203fcb1d09c9 0x223c19940a98112 0x326005809b0bfa 0x6fc52581a70de9) (w 0x1fdc03f830f0636 0x36c191807e81b7 0x1fe0a6809b0432 0x2c06481a91722))) (q (q (w 0xec419940c9843e 0x26c2fe888f0a2e 0xdc03f40db8016 0x2c5c880db0192) (w 0x1fca03fcae5043e 0xd744ec40c9853e 0x17a403f8b911836 0x2c3f9407f80fe)) (q (w 0x1fc400800b800e 0x1fc005800880ff 0x131c3ae877c8017 0x1fec06488b31a9e) (w 0x26c3fb83dd0f62 0x53405b82130012 0x1fcc00388010016 0x1fec68c87fc80ff))))) (q (q (q (q (w 0x1fdc1ee800b0f62 0x2004109814d0136 0x1fe03f87f3000e 0x1e1a04dc5df1051) (w 0x1f1c420882903fa 0x36e3fb800b0432 0x131c29484110c8d 0x2dc3fe87890efe)) (q (w 0x19ec35c82c681bb 0x255409b80fd02c2 0x5fc11d8631047a 0xf6408686f90d52) (w 0x9dc1f180dd010e 0x1fdc13c814d02e6 0x12427b800b0096 0x1dc10c87c70bd6))) (q (q (w 0x36c13287f500fe 0x1dc10c812d158e 0x12c03f804904f2 0x131c3c440db8016) (w 0x3761f183d90c9e 0x3c637987f70fea 0x2dc02585ed0ede 0x17f4401800b029a)) (q (w 0x12406d82190f8e 0x37206dc07f00ee 0x1d8206ec7f50de6 0x1fdc67282db01e2) (w 0x2c10c87c71002 0x13403f807701b6 0x57408d404d8016 0x219206dc03310c6)))) (q (q (q (w 0x100c06d8b9105ca 0x1dc09684f70f8e 0x17b43b786a50866 0x2c03f87d3016e) (w 0x86402682511006 0x1fc44c987fc809b 0xb6c042876281b7 0x134024807e810b)) (q (w 0x2dc04287f6809b 0x136109804c810b 0x1fd4078c3d90ef9 0x1fec24b876c81eb) (w 0x84c1f785ed0f62 0x1f4c05b8009095e 0x944401800b00fe 0x20b419087a481fb))) (q (q (w 0x26a086c7bd1096 0x1ff208dc10d0fae 0x84c02685ed01a2 0x200c00580b701fa) (w 0x8743de40d18392 0x4963fc8d4704ba 0x1d8c38d87370392 0x1de440082db0ec2)) (q (w 0x3f4109804d01a2 0x2e12068c00b016e 0x18544708af7130a 0x3f4005804b00fe) (w 0x34606887f700a6 0x1dc438d87370249 0x2dc40185ed0ede 0x3f4400800b0426)))))) (q (q (q (q (q (w 0x46c1f04125809a 0x13409280530fee 0x34400580b701fa 0x1d8208dc2131002) (w 0x1fd416d83e3065a 0x34407e88010016 0x187464341258fee 0xa4012801b0ed6)) (q (w 0x14c06583c9043e 0x46c21b84f5024a 0x84c026807f0016 0x264c04d40cb81fa) (w 0x26e3fb83e1021a 0x17b43b7871b05c5 0x2dc109804d1006 0x19c4090410d8016))) (q (q (w 0x34cc05a411b8c46 0x17844ba830f0552 0x1cd437984130bca 0x2b1c3fa809b07c6) (w 0x12c3fb810d0bfa 0x2c05b80d10196 0x3f4109804d00fe 0x32e23087f88137)) (q (w 0x3f404d814d047d 0x1e5c64887b081a3 0x1d8438d804d0ff6 0x53440080d10bae) (w 0x34600582130136 0x100a086c8471055 0x13bc2e28b91082e 0x134109809b021a)))) (q (q (q (w 0x1292086c21900fe 0xd4188810d11c6 0x13403f80d10fee 0x86404d84ef01fa) (w 0x1eec2b287fc806b 0x84c2f6876f0e36 0x200c0a680b7009a 0x200429385e10bfa)) (q (w 0x2e005803519ca 0x21201ac3af0339 0x2004672825100a6 0x9440058cd6809b) (w 0x1fc5c4811680ff 0x1a943b78a72810b 0x2143fa877d014e 0x200c130826d0f8e))) (q (q (w 0x1fc00587dd04a2 0x924396407f8e5a 0x1ed43fb407f80fe 0x2e5a042c4330016) (w 0x1df404283e312ae 0x1fd43cb8ca50412 0x200c00587dd008a 0x1dda03fc07f04a2)) (q (w 0x1db43528113112e 0x1c7c12485f10ede 0xb7459180770f8e 0x200c004800b0fba) (w 0x2e3403f843304a2 0x2e32042c43300fe 0x157c030409b8866 0x1fd4022831f123a))))) (q (q (q (q (w 0x13dc3e3871f0492 0x2c12882dd1646 0x1fc042809b0866 0x2400387f30fa6) (w 0xb6005802c8013 0x1db2022c0090ff1 0x1b440040618002 0x15c641406d829a)) (q (w 0x7f43be407f884a 0x1fdc042c7c70ff6 0x3c204dc2090422 0x2f843b080a78de6) (w 0x824022880108c2 0x34610887c70fee 0x200c49c80a70edd 0x1f740688a1f0bfa))) (q (q (w 0x26c3fb800b0412 0x26e03682110f8e 0x2b1c3b8873701b5 0x31d405b86150bda) (w 0x14c40180450096 0x196c0c040a78012 0x29c10a8c8306ce 0x1b404d800b0412)) (q (w 0x1f1c6b389dc80db 0x1f74124826d04c2 0x168a04dc8030016 0x12c1b387df06c2) (w 0x103c18885a2814f 0x3440b7802c81a3 0x103c6418367014e 0xb6004806d0096)))) (q (q (q (w 0xb4400853718ad 0x24539876d11ca 0x1ff4401800b0fba 0x844036805303e6) (w 0x1b42488044805b 0x28ac053c02d0fee 0x26a068c14d0ffa 0x104a04dc5cf042e)) (q (w 0x103c25d80b30566 0x2ce022845d09ea 0x17f41678d270109 0x34428680b31006) (w 0x1fdc27a840f00da 0x1bec3404085805a 0x1f1c044876d156e 0x84425d8a990bda))) (q (q (w 0x172c25b85fd1006 0x11740428b890682 0xb43fb850d008a 0xca4207800b0fba) (w 0x1b405384f50136 0x5343fe806d0fe6 0x1fd4016c06d04e2 0x9c4212809880db)) (q (w 0x21410487f2810b 0x1fd41088801000e 0x8bc502402d805a 0x351a042c06d11c2) (w 0xef439840999182 0x82438e80450132 0x17f4401806d029a 0x1ea042c02d010a)))))))) (q (q (q (q (q (q (q (w 0x1fc108858109c6 0x1242128209010a 0xaac20f407b80da 0x11426787f280ff) (w 0x21603682d50fee 0x1fdc3f9862b0fe1 0x1c7403d804505aa 0x26e036802d029a)) (q (w 0x12643fb845d1931 0x15e43b987130fe6 0x1f1c4018c8310f2 0x13dc0c680e302de) (w 0x11400587dd0136 0xb40a6871d00f6 0x246b6409b80da 0x1b40a6871d00f6))) (q (q (w 0x26ba04dc02d0136 0x291436187f708ba 0x30c29d40a78096 0xf7418b8ab70e06) (w 0xb543fb87f308ba 0x1cdc3898d47014e 0x1db43b887730df6 0x17f43e3880310f2)) (q (w 0x27245158953023a 0x2c3ee807b0136 0x1ee036802d008a 0xb204dc2d50095) (w 0x1ec3fe40a78f82 0x323203dc02d029a 0x84450285810646 0x1032059c425042a)))) (q (q (q (w 0x24e45cb40c38abe 0x117464c870d1192 0x2c3ee88030fe6 0x29c04d87f7008a) (w 0x157c0dd80b309ee 0xb4036807b0186 0x2cc05380850bfa 0x30c27b814d016e)) (q (w 0x216016806d00f6 0x26e09e8c2f1905 0x300c012806f055d 0x214136811d0136) (w 0x157c05b80c309ee 0xb40a6806d00f6 0x1b62fe8270805b 0x31d400387d71009))) (q (q (w 0x29ca037c0b71002 0x2c3ee87b100c2 0x200c0a68801005a 0x1c3f9802d05ba) (w 0x24120814d1002 0x18600587dd005a 0x33942ee80dd0ec1 0xb40058ccf0f8e)) (q (w 0x11402987f708c2 0x180c57b8847024e 0x53440084ef00c2 0x1ec3e4815880f7) (w 0x180c27784fb15ee 0x200400387f300c2 0x1360268061829a 0x184005812700d6))))) (q (q (q (q (w 0x44198407b805a 0x152c2c181eb09ca 0x17f402680530016 0xf92026c00900f6) (w 0x2440087fd18ea 0x2dc00587dd005a 0x17f4091407b80c2 0xb4004800b00f6)) (q (w 0x1704355407b80c2 0x152c0f586530662 0x14c004800b00f6 0x361c3d8404d809a) (w 0x1edc2fe88010ffa 0x1f74026866d158e 0x136030802d0016 0x1f74004802d0481))) (q (q (w 0x136026807b8016 0x1fdc2fe866f1001 0x21600587dd00a6 0x134053c02d05b9) (w 0x2ce01687b0809b 0x1144227895f0ff5 0xa5c0a286bf059e 0x1bac35b86e31006)) (q (w 0x1e5c3d58ca505f2 0x2004224850d0efa 0x1edc0228061003a 0x1fd400587dd005a) (w 0x13427a80b31726 0x14465240b38cda 0x1f74030802d0187 0x17f4068c8030016)))) (q (q (q (w 0x13400e88010166 0x24064804d0fe6 0x14c068401d809a 0x1fc200ec01d0fee) (w 0x1fdc3fe87f50f1a 0x184022807b00a6 0x13400484450ab6 0x194c0ab40b3803a)) (q (w 0x2004004800b0bfa 0x91a068c061000e 0x156c0a180ab02b6 0x34403d84f702d2) (w 0x7401680b304ce 0x1ff200ec04d0fe6 0x91420f404d80c2 0x1094385832300ae))) (q (q (w 0x1cd438d856480af 0x15c05b87b10132 0x6c08b802d008a 0x74030811d014e) (w 0x1df200dc7f3009a 0x11422e83dd11aa 0x47407281c91a5e 0xb4030801b003a)) (q (w 0x12644e6404d8012 0x1fdc38584950646 0x12a026c01d009a 0x26443cb404b861a) (w 0x12c3fb83dd0fe2 0x3940038801009a 0x6c1f781c9023a 0xb43d8801d005a)))))) (q (q (q (q (q (w 0x1c8402a869e800f 0x2fec2b2814f140a 0x92c03087fd0bfa 0x1f1c01687b10f2e) (w 0x200200dc07b000e 0x1e5c125801b0e9e 0x1c3e3800b0fba 0x1843fe802d0f62)) (q (w 0x17f4035401b8092 0x184016800b003b 0x12600d80e304e2 0x1a8451a82c90bf1) (w 0x200c00587dd1192 0xf1a025c0070f8e 0x2d9c2378b07052e 0x1a541ff83fb17aa))) (q (q (w 0xbec031804b0dc6 0x1fcc3d887f10efa 0x13dc0248953025a 0x1c3e380450fba) (w 0x6c0e4802d0016 0x2c00e806e8093 0x724030802d008a 0x7602987f70036)) (q (w 0x6c00e806d17f5 0x18402487fd00f6 0x1fec2fe82208037 0x92c3a7863b1002) (w 0x1ec43fa879707c6 0x6c00387fd0f8e 0x14c3fb8061005a 0x7603d800b0fba)))) (q (q (q (w 0x1f7440083770b31 0xf0c01687b10016 0x12602280610ffa 0x7402485fd0f85) (w 0x1944036404b80a6 0x9bc02587f11486 0x65413e404b803a 0x27c36c89df052e)) (q (w 0x2741ed8b770d6a 0x1abc3b786f30e3e 0x1fc41e184b901ce 0xb43d8876d1a9e) (w 0x1c4c03087fd003a 0x12c40189390ee6 0x6c3fa800b0fba 0x12e00387c7008a))) (q (q (w 0x7402580770fe5 0x157c60f85e08097 0x1efc39b84a512d6 0x2140248a990dea) (w 0x93440180530fee 0x243d8800b0fba 0x1c3e38087005a 0x6c3fa804b0efa)) (q (w 0x1843fe80450786 0xa6400b80828013 0x28e4031846f052e 0x1bc200bc087135a) (w 0x17f454c88010002 0x93440180530fee 0x1fc400b87f319a6 0x4b43be80870012))))) (q (q (q (q (w 0x5cc3d887f50096 0x1c3e3801b003a 0x2c3ee8045005a 0x1c3088058800f) (w 0x2e2bd82b48013 0x1d2200bc0070ffd 0x339416d401b876a 0x863038020803b)) (q (w 0xb600382550ffd 0x2dac0fb82e911d5 0x4644a8891b03e2 0x842ba82d100a6) (w 0x181c2fd4021904e 0x1fd2010c5750042 0x13245674045859a 0x1bec1fe84550dfa))) (q (q (w 0x13cc39281708093 0x320c1d58323185e 0x1242d88215008a 0x147c1a88b97046e) (w 0x28fc293854101aa 0x1fdc3a5874911ca 0x843fc83770aea 0x230c400829d00a6)) (q (w 0x16dc3a588e519a2 0xddc3ee88010fee 0x12e01080530ff2 0x176a010c0210ff1) (w 0x239461589eb065e 0xddc2db874b1202 0x14c3fb82771002 0x1d2a026c0210096)))) (q (q (q (w 0x20043fb85b70362 0x15e029802106ee 0x40c062835108a5 0x1f1c69c866701aa) (w 0x8643778527096a 0x1bec61586a10e26 0x1d4c48082a30542 0x16dc58b874b0e92)) (q (w 0xfac3fa8acb0fe2 0x9dc3fb805707c6 0x841bb88010096 0x1ffc003804d00a6) (w 0x1392010c0070276 0x1c28140118022 0x13600384468097 0x184a02bc0071021))) (q (q (w 0x1c4294059800e 0x18e003827480c3 0x185a036c0071099 0x1c422406f800e) (w 0x1ee003818880ef 0x1ca041c00710c1 0x1c33a4073800e 0x1e0038c80810b)) (q (w 0x24c0b48119048d 0x1c124825b0efa 0x22846174087952a 0x2660b482470e16) (w 0x1ec45ae80871859 0x5ea043c007152a 0x1c4c1ab87eb169e 0x11dc23a88e51192))))))) (q (q (q (q (q (q (w 0x18b43a587490ea6 0x26204fc5b71386 0x26a41234097812e 0x24ec20c409982d2) (w 0x26403e8093136e 0x1fd40b489950ff6 0x2dac185407d812e 0x1fdc1f18a4b061e)) (q (w 0x1fd403e880300a6 0x1d24464892f012e 0x5a404387fd0b6e 0x9243d8825b0efa) (w 0x200a029ca95000e 0x17fc258407d8042 0x24e1318096810f 0x168204bc3dd01fd))) (q (q (w 0xe9419c40998c1a 0x2ae1d18af0814f 0x7b2059c29d0251 0x93c57440b7806e) (w 0x3461398664818b 0x1fda009c37f0025 0xd9c3fb40db86be 0x38e24a87f681bb)) (q (w 0x1fda072c3650fed 0x12243fb40f1890a 0x33e06787f681fb 0x1fda066c0cd0fed) (w 0x116c3fb40ff990a 0x43622484a28207 0xdb2089c44906d1 0x112406b41178892)))) (q (q (q (w 0x46622484ac81af 0x2c2a020c041040d 0x4763fa87f307b6 0x61a090c4350131) (w 0x30b2091c4f302d2 0x5542d581e10122 0xd1c106818b03a2 0x10fc18e801907a2)) (q (w 0x4965a886808123 0x17a2093c0890c3d 0x87c60d80e10a9e 0x44a094c1af0846) (w 0x1494006854d0752 0x4b609e81710a3e 0x4de2c186011a79 0x40a09dc4391205))) (q (q (w 0x38c01c413f9952 0x2c6c2f740e38b8e 0x1e603c86e28287 0xbaa01ac1df0069) (w 0x149c4c541458646 0x2fc03c83f6829b 0xbc445d407988d2 0x17b43f58bc1073e)) (q (w 0x33408140bf87c6 0x416082804082ab 0x264a072c0e50a39 0x17620abc5b7118a) (w 0x11d447288870372 0x15a44b9874b08ee 0xf0c0ab85b709a2 0x56e2b4820282b3))))) (q (q (q (q (w 0xee42b3876911e1 0x147406d802a82df 0x3962c280e482e3 0x2edc518827f0bd9) (w 0x5fe2b4827e82eb 0x3fa0c0c0dd0a39 0x60606681810356 0x101a0c2c3010809)) (q (w 0xe1c61d4187897a 0x6260c38b3d0206 0x5a0c5c253002d 0x1c7c4a0418d8b6e) (w 0x5c0cec5eb032b 0x2aac49441a58426 0x1bec38986210e06 0x1d4c02283e30ffa))) (q (q (w 0x310404580890e96 0x1fc40c687dd07a6 0x200c3fa87f90f8e 0x33241098cc7013a) (w 0x1160d2802d084e 0x1fd40c6801b07a5 0x84c022819d1006 0x6e00b802d084e)) (q (w 0x101a022c06f0bc9 0x241c037418d809a 0xa9c5e685e5033b 0x69e2bb8c0c834b) (w 0x70a00dc2110035 0x301a0d5c423042a 0x2dd4172802b00f6 0x4203dc40b071e)))) (q (q (q (w 0x30620d8c0d50b06 0x6d62f48ad316ea 0x100c03a84210339 0xa220cec0730816) (w 0x135c176819d0c1a 0x1d2c3a489091192 0x17a426385270b72 0x6c40187fb0bca)) (q (w 0xb942c0419d802e 0x6ee20185e916ea 0x6fe3a488c9175d 0x236414441c98b7e) (w 0x16fa0efc38d03a3 0xbb403941e1913a 0x5c00d852703c2 0x7860ce85e91762))) (q (q (w 0x5141c4849f022d 0x102c1e98215191a 0x157c533825c828b 0xb942c0840100f6) (w 0x1cdc0a282ed16ea 0x16fc3a587511212 0x5c00d81e1084e 0x149c620858d1762)) (q (w 0x1ee108819d0bd2 0x1bc5698075030d 0x1ec2f48a1f0a8e 0x4bc06b80fa828b) (w 0x84c0c68a0f0066 0xf4c5698075036a 0x84c1c8412f9762 0x17a45ba82e50d2e)))))) (q (q (q (q (q (w 0x109c039807b028a 0x51409781451762 0x2c44201407b80f6 0x35040e4412f827e) (w 0x17a20a2c0170036 0x514022c045120e 0x2c44081414580ea 0x102c1808c82831b)) (q (w 0x51603d8145033b 0x1ebc49780f507a5 0x8440a280170f8e 0x1ea0a2c07b0356) (w 0x331c0a2419d833a 0x1d40ce407b80f6 0x3d203ac07b15a6 0x1f1c2df8749125e))) (q (q (w 0x3d6097840680f7 0xa9c097c71f1599 0x6e00d801700ea 0x200c38f88f518e5) (w 0xa3c1188986828b 0x1d400b87fb1aea 0x320a0cec01b1882 0x153400d80d506ba)) (q (w 0x6e03a82ad033a 0x292a03ac5f110ad 0x7e440a88330626 0x3562df8749125e) (w 0x1ff200dc2110035 0x1a8446487db014a 0x2963fd8c730e92 0x5bc0528035114d)))) (q (q (q (w 0x131c38c81491462 0x1ff43e387fb165a 0x1c3d888030fe2 0x1d24464874b0c96) (w 0x6cc293827718e6 0x2920b7c1890ab2 0x17942f4816f0e3e 0x40a052c01b00ba)) (q (w 0x62444f896708fe 0x163c3fe416f9836 0x2940b7871f1006 0x6c63987491192) (w 0x62634b8c3a814b 0x17945698d5d02aa 0x1c2dd87491192 0x3572052c0a50036))) (q (q (w 0x1d2446480a502de 0x29600d80070b76 0x214441984c715b5 0x1d2446480070512) (w 0x28cc051416f98e6 0x17a414a88b68147 0x100c05182ed0106 0x5bc4e7842100aa)) (q (w 0x20e052801b000e 0x187c444804306e9 0x2c2c5e0817f0996 0x1fd41f185ed1532) (w 0x1ff4114822b037a 0x87c65682d70f62 0x10e06c800700aa 0x5fc1ba87010901))))) (q (q (q (q (w 0xf8c2f68bc108a2 0x130c07d80bd0fea 0xfbc02187fd080e 0x17c438f80d9095e) (w 0x174c56985e51006 0x1bec4878083014a 0x1d2449788c90e96 0x10e00d80070b76)) (q (w 0x1b5c16f87a70a39 0x157c0f2817f043e 0x14141f185ed1782 0x3543fa836f04ee) (w 0x306c44785f10ffa 0x23243a586fb0176 0x1c2dd8749125e 0x20c05280431006))) (q (q (w 0x2e4451640438036 0x6ec07c8bc5060e 0x273c21084030036 0x67a021c0170086) (w 0x16ec3a488c90d42 0x20e38f801b000e 0x5a04cc4210131 0x10c60980990106)) (q (w 0x101c59e818c8087 0x6c0b784030107 0x38204cc0430862 0x28e569821f004a) (w 0x3e41548bd901c1 0x29620380a38146 0x26402184310176 0x6c63987491192)))) (q (q (q (w 0x1c0ef40999006 0x2ee00d813905da 0x273c05d80a30289 0x10c218801b0132) (w 0x3dc15e4099802e 0x18341e8810f098a 0x10e02184310132 0x26600d80070391)) (q (w 0x29dc21a821f0129 0x1d2446480990086 0x200c00d80070b72 0x26634b8522812b) (w 0x2b4c43d82b1038a 0x25604a80168147 0x10e04a81210085 0x311a04ac01b0f61))) (q (q (w 0x13340038559071e 0xa5400d87b116d2 0x10c09b80431762 0x28045fe40bb802e) (w 0x2da45d889fb0aa2 0x10c05d8c130036 0x2ee0df85b68087 0x61a05ec2190085)) (q (w 0x3562f28189027e 0x3e407985a50815 0x178404c8c3a81b3 0x364158887b038a) (w 0x1dd206ac01b01aa 0x132c12c808105a6 0xc3c3d887eb0abe 0x17b454c88f30dfa))))))))) (q (q (q (q (q (q (q (q (w 0xb5c3fa83e31496 0x232400d80430e16 0x16dc3a4874b125e 0x200c05e80bb01aa) (w 0x3ce2af8cb881c3 0x35c01981ad1aee 0x2ff4261800d01f6 0x38402a840b080e)) (q (w 0x17945698027004a 0x3542db87491192 0x382012c0bb017a 0xcc08c40d780aa) (w 0x35dc0e381ad006e 0x2ff4079800d0d2e 0x9451680d70816 0x16dc3a488c901aa))) (q (q (w 0x9605e80bb0036 0x1c405e80a30175 0x10d400d8c270806 0x16ea012c017004a) (w 0xa243b7890100a6 0x10c407580428067 0x30bc3854025804a 0x157c6bb81ef006f)) (q (w 0x200c02981d1121a 0x100c33980170036 0x3ac02180250842 0x9601280430842) (w 0x1fac3d88b670101 0x2a6447987f102f2 0x1d2c48783e30efa 0x16ec3a4892f1192)))) (q (q (q (w 0x27ec4c5408180a6 0x28e012840b057a 0x299a05dcadb0f39 0x9465387fb029a) (w 0xbb42dd874b1212 0x5c00d80530146 0x2da435181d4804b 0x21c5d880ad099a)) (q (w 0x9600d8043004a 0x1840368afd00ed 0x2043fa404380ae 0x1bc5728bae80af) (w 0x14c2dd87491192 0x2b94021801b004a 0x10e012806f1006 0x6b2030c01b00d5))) (q (q (w 0x1c7c2af8d770a5e 0x200c0298941121a 0xc1c00682e5002e 0x74c43d80f90816) (w 0x1842f285e1145a 0x10c012806f0036 0x100c038804c8087 0x186066818d0816)) (q (w 0x1ec2035c18d0805 0x16ec3a5890f0452 0x1de0b284ea80db 0x6c02a805300d9) (w 0x940308045052a 0x214279807680db 0x31e44aa899d18a2 0xc2408580cf01fe))))) (q (q (q (q (w 0x101c205804d031a 0x184483804500da 0x43400d80250086 0x15da030c017004a) (w 0x36c0818181019e 0x1de1ae851c80db 0x17a460d810d00d9 0x10c01280610a8e)) (q (w 0x241c0ff87b080c3 0x14c07a840100e2 0x29a426d40818036 0xeb41f9824100be) (w 0x454252895514ee 0x20420582ed031a 0x1d2c3a489091192 0x10c00d80530b76))) (q (q (w 0x9403080f5009a 0x64465f405f802e 0x2bc058888d0b3e 0x2642058403009a) (w 0xac40e581c5039e 0x2c042a385e901b2 0x18402180250036 0x13402f8802809b)) (q (w 0x2d7414a814a809b 0x15402b8071008a 0x29dc2f6855f0086 0x16ec3a488c90f62) (w 0x9400d801700a6 0x2ea02bc061009a 0xbb426d814f16ba 0x29dc02180570816)))) (q (q (q (w 0x242426385ed0abe 0x23243fd87b10e96 0x5c02985bb0e92 0x136030801b009a) (w 0x1d2c48782331225 0x6c02987b10b76 0x10c026854700c2 0x2c7a021c803002e)) (q (w 0x1f1c16181ff006a 0x192c48482770a62 0x15ac26385f10e96 0x16ec3a488c90bda) (w 0x2d9c3fd801b00a6 0x63408183510432 0x16ec3a5890f167a 0xd602a801b00a6))) (q (q (w 0x11460d83031721 0x1ec401a8af500e2 0xd601280430036 0x6340aa82870089) (w 0x9401a840b0d2e 0x151c06d8c58806b 0x2b940d4806f034e 0x13401a8016809b)) (q (w 0x9402185c701c6 0xb0c44540359006 0x14c43be87c7023e 0x1ec43f8856b15e6) (w 0x1c4c3a589090ff6 0x23242f685f10fd6 0x14c2dd87530e92 0x9401a87f90432)))))) (q (q (q (q (q (w 0x20ec11440358036 0x4d402a8071120e 0xa242db874b121e 0x10c02980350f62) (w 0x6c02988d90036 0x1dc5c84035802e 0x17b42af85e91836 0x151c2dd87491192)) (q (w 0x14c01a8ae500de 0x200c00b801b004a 0x1360298aa6806b 0x24342af8169006d) (w 0x1343d887dd1a86 0x6c01280530ff2 0x200c00b80350086 0x17a40368c1a806b))) (q (q (w 0x2b9403780378a8e 0x19c07482268087 0xc545b381491516 0xf9c32a86c90c3e) (w 0x1bf413588730c9a 0x15ac3fa87c71462 0x1fac2f687fb098e 0x243c01a832907de)) (q (w 0x1d2449788c90e96 0x13600d80530b76 0x101c60d80710089 0x132022c4390276) (w 0x9402180950432 0x108c0418138809b 0x6c0218045009a 0x2a72021c035004a)))) (q (q (q (w 0xf8c05f800306aa 0x16442b740038ff6 0xc2828ae500de 0x2efc47980310e5e) (w 0xd419487f507c6 0x24bc3a586fb04ee 0x23242f885ed03ca 0x6c02985bb0e92)) (q (w 0xa22001c043004a 0x114052403186b6 0x108c012801b0062 0x14c46c80350006) (w 0xe40180170036 0x29dc3ee80510481 0x612018c0250036 0xc401a404381ba))) (q (q (w 0x16ec00187491192 0x200c00b801b00a6 0x274044811a8007 0x4043fa807b0f8e) (w 0x39c35682190063 0xf8c54c81791252 0x1fd43f887f90ffa 0x1d24497874b07a6)) (q (w 0x305c2dc87530e26 0x6c01280530006 0x11629c898e806b 0x4b201ac035002d) (w 0x8642c18b6b12ee 0xc2a026c54b07a6 0xd402683d307c6 0xf4c1f18413061e))))) (q (q (q (q (w 0x16ec3a4892f0006 0x1fd4012801b00a6 0x293c20e4035802e 0x21c426881490d9e) (w 0x2ecc5b8873d0a62 0x1d2c48487fb1aea 0x1ff42dc87490d42 0x12c0b38a0e809b)) (q (w 0x160c5c883ab185e 0x1ff43e383c3009a 0x1ec41e987f10ff2 0x6c0128053182e) (w 0x146001803517da 0x2e4418083190169 0x6bc24f83d3022e 0xc01a80510252))) (q (q (w 0x68c3fd4035802e 0x1d2400183d307c6 0x1fd400d80530b76 0xf041e1838280a3) (w 0x2de40a4804d0c36 0x1ff43fd8d070f8e 0xc2c1f583e90ff2 0x1ec41e983ef00a6)) (q (w 0x30bc1838c46809b 0xa54516891b02d6 0x15ec2f2849f12d6 0x14c3d885ff11d2) (w 0x13401a801b0006 0x94001805117da 0xe9c089404d8036 0x2e46018525004e)))) (q (q (q (w 0x9e2c183d30282 0x1b1c1cb89290629 0x1c0c26486210062 0x18d41fe8a4b1532) (w 0xec3ee87f50ffa 0x24bc38987f9004e 0x1d2c3a487530df6 0x9402983d30b76)) (q (w 0xd40018a010042 0xbca018c04d0036 0x293c2b8812b130e 0x1884231872b02ae) (w 0x1fc431a8979115e 0x1f743fe87c70efa 0x1a8438987f9026a 0x1d243a98909121e))) (q (q (w 0x3c45c85b90e96 0xc4013803b1962 0x14c3d883d30bd6 0x28040108505004a) (w 0x13400d80350006 0x5244c384da8063 0x27da028c63d0c36 0x25e4022805102a2)) (q (w 0x1d2c3be8909121e 0x22e42dc81350fe2 0x3c3ee87f50ffa 0xf8c1f480271962) (w 0x280401885b107d6 0x14c01a87b107a6 0xc02680210036 0x2bbc22f8ace801f))))))) (q (q (q (q (q (q (w 0xd443cb8457089e 0xc3c264839105a6 0xf8c52586ad0dfa 0x24bc3ee87f50ff2) (w 0x1d2c3a4890f0df6 0xf4c0078bed0b76 0x9402980350f62 0xc02685830036)) (q (w 0x3e3f98003802e 0x5c200dc05319c5 0x22c02d402590f6 0xc61ee8b0c804f) (w 0x23a01ac0fd0071 0x19a4179404587b6 0x84c01883dd0f62 0x192402287f500ba))) (q (q (w 0x1ff400187f30ace 0x17b43e382c30582 0x23243a588d11212 0x1fcc17d85b70e92) (w 0x13610c89410006 0x2c840eb83fd0079 0xf649783db02f2 0x1e417982110f61)) (q (w 0x1fd402e803107ba 0x159c0bf8649007a 0xbec3a588d11212 0x16dc3a488c9077e) (w 0xafc3fe80030fe6 0x13438f87dd0bda 0x16dc3a488c91282 0xf600b88030fe2)))) (q (q (q (w 0x1ff400b801b0ff5 0x317200dc8030426 0x5dc349404d8422 0xe540cc8197078a) (w 0xf3445385950b2e 0x1cdc4c1899b0b72 0x1dc438d89010c96 0x1f74026876f0eda)) (q (w 0x2cb43fd87fd1aea 0x13619484af0fe6 0xca028c0ef0ce5 0xc7c0284033809a) (w 0x5c0198802809b 0x6e01e80030036 0x17c45e080450d75 0xf6c13b85670ad2))) (q (q (w 0x16dc3a4892f1192 0x17b400187f30ffa 0x1fd42db87491192 0xa40ee4033802e) (w 0x472012c87b004a 0x1a843fa8ae70152 0x472014c5b70e92 0x24bc3fa8a4b05c2)) (q (w 0x3292022c5b70e92 0x92028c2430422 0x14c129802d04d2 0x11402887c70052) (w 0x2f040bf86290d96 0x16dc3a488c9125e 0x1f741ed85670ad2 0xc3f987fd0fea))))) (q (q (q (q (w 0xcc00d803d0652 0x84406140258abe 0x16dc3a488c918ba 0xcc01e80250fba) (w 0x19ca012c803002e 0x13b2014c31f0a5e 0x161c3394033863e 0x1b7c31040298052)) (q (w 0x28c40a78ab902fe 0x147c10985270f62 0x1e5c49f813d0fba 0x157c026831f0066) (w 0x23243a5890f0ffa 0x942dc87490d42 0xc3f9803d0036 0x23242f687c71006))) (q (q (w 0xa440185b90e92 0x11601e801b004a 0xa4016804f04a5 0xf400d8025008a) (w 0x966a0801b802e 0x183407880fd1291 0x152427980688053 0x2b7c2f38c1b079e)) (q (w 0xf62b985470c1a 0x23da022cc130035 0x6c4018d41000e 0x1e00b80450e3e) (w 0x1784014859d16b9 0x7d2014c4f30c1a 0x35040018029152a 0xf7458a402980ba)))) (q (q (q (w 0x1fcc022c7fb00a6 0x1c0148003004a 0x11a403240258036 0x4c2a2402987ba) (w 0x95c59b81e30dbe 0x1fc4589814f1396 0x243c36987b10f2e 0x1d2c3a8890911a2)) (q (w 0x2a5427887dd0b7a 0x174c01e88550142 0x3504282860d0b22 0x6c0038025001e) (w 0x4e0d28007802e 0x72200dc2a70bc5 0x28cc009802580a6 0x4c00d80248027))) (q (q (w 0x2dc2009c00700de 0xefc0cd887307be 0x192c46488a715f2 0x7a42db874b0e92) (w 0x2cb43fd87fd0fba 0x4c40187f30ff2 0x4e00b8003000e 0x287a00dc0070ff1)) (q (w 0x96009800700de 0x24e401ecae50fb9 0x2324009806f1006 0x1f1c00385b70e92) (w 0x2f04100888a809b 0x1ec454b814f02fa 0x5a43cb8a1f00a6 0x2ddc18784ed02ba)))))) (q (q (q (q (q (w 0x1bc3fa83db04f6 0x18bc3a588d10026 0x1d2449788c90ea2 0x1fcc2db87530e26) (w 0x157c026801b0006 0x1c40185690ace 0x5444df40518ffa 0x2c4c31c80931676)) (q (w 0x1d2c4878af91a86 0x1fcc2db87491192 0x94029803d0f62 0x200c2b3856900a2) (w 0xc3fe801300de 0x17b4026801b000e 0x200c2db87491192 0x30c40714013802e))) (q (q (w 0xf7a00dc5ed0abe 0x14c3d886fd0c72 0x28c42b588730426 0x23242f687eb14ee) (w 0xc3f9874b0e92 0x16dc3e387fb098e 0xf61ed86fc804b 0x232401e801b0fe9)) (q (w 0xc3f9874b0e92 0x16dc01287fb098e 0x12cc06f844c8037 0x1fec06480971366) (w 0x1c4c3f587f30ff2 0x1d4c46886fb1192 0x1c001874b0e92 0x16dc00d80130b22)))) (q (q (q (w 0x2f3200dc0171006 0x6c00981950a8e 0x6c01b8012804b 0x16ec3a488c914ee) (w 0x96401802500a6 0x1f7442a82110481 0x4c00380250432 0xe72012c0170036)) (q (w 0x16dc1ee874901be 0xc3f987f90192 0x6c2828591000e 0x5c40180250026) (w 0x3c1ee830a800f 0x287c009c00707a6 0x32200dc0070c02 0x1c00d83d30006))) (q (q (w 0xf7409287f4804b 0x5f41008048806f 0x5740c5879706a2 0xc7c01984f90722) (w 0x24bc2c180371886 0xbf426a86fb0c5e 0x2c2c3a587510e92 0x1fc42db88d3018e)) (q (w 0x1b943fc87fd0fba 0xc01287f307ba 0x1c009802107a6 0x5c10882130036) (w 0x4c02283d28027 0x5c003800f026e 0x2214111822a801f 0x26cc00f844e8037))))) (q (q (q (q (w 0x21b43fc80c90fea 0x24bc3a586fb11a2 0x1e5a00fc5bb0e92 0x186c02781b9002a) (w 0x1fc417a80d1110a 0x2ce41fb80310d5a 0x24b44dc89b30f56 0x18bc00f87f90192)) (q (w 0x1d2c46880290ea2 0xf4c3f980530b76 0xc1e98b030f62 0x5c009800f000e) (w 0x2e4418d89768007 0x3e27c80aa800f 0x1f8a009c56b1219 0xc400401587b2))) (q (q (w 0x29f418d870a803f 0x2f040db40258ae6 0x16ec3a4892f1192 0x13cc63e86728053) (w 0xce0f389508063 0x327431e8b071615 0x23941c289091042 0x1d2c31c85b70e96)) (q (w 0x4cc00d40378b7e 0xdc2d884cb0992 0x234448788e5070a 0x2ee200dc5bb0e96) (w 0xa432481b90db6 0x1d4439b80270742 0x2edc3a588e50bb2 0x9e2dc87491192)))) (q (q (q (w 0x1ec400f80530035 0xd6401f84568037 0x6c3f9402984b2 0x5fc48889e88037) (w 0x6c00b403790e6 0x2cac0f289628037 0xf8c2f885ed1782 0x97a01ec92f1192)) (q (w 0x3b426c8cc3037a 0x2324341803c808b 0x60c195867e8093 0x6f410084df0b36) (w 0x18bc39b874b1212 0x11ac15285b90ea2 0x3b40fc87cf0e8a 0x16e43a588e50bb2))) (q (q (w 0x582026c9d50a6e 0xaec5ef8ae90262 0x242444482a50cf2 0x1d2435088c90e96) (w 0x279c015404f8b72 0x64048834f060a 0x6621883d109e6 0xd644828ac90479)) (q (w 0x193436b86210cf6 0x16c42648a31006e 0x14dc0de8bad0e32 0x1cdc3a586fb1212) (w 0x23245db86a10ea2 0x275423585b90e92 0x3b40fc846b009e 0x16e43a588e50bb2)))))))) (q (q (q (q (q (w 0x10b2015c9d50a6e 0x1435884cb150e 0x76c102817d02c6 0x1b3c1ce4005829e) (w 0x237c518815f0baa 0x24240a7800502fa 0x23243a8862f121e 0x1b1433e852d0e92)) (q (w 0x191434882050c82 0x1d2c472884f0a82 0x1406285430b72 0x18bc48789090f2e) (w 0x1d2435088c90ea2 0x1b1432286910cfa 0x1d2c472884f0c82 0x7c2a185410b72))) (q (q (w 0xde3d8801b07de 0x21cc01f8b191219 0x16c44578a310456 0x53c55c800503b6) (w 0x1d4431786fb121e 0x18f444487491192 0x1b1432286910cfa 0x11ac47283850c82)) (q (w 0x11b42dc874b1212 0x7c1f7879713a2 0x200c3d8801b006e 0xf8c5e08048800b) (w 0x258a01bc92f1192 0x17b44798bc10fd6 0x1fd449788c907c6 0x6c1f78497007f)))) (q (q (q (w 0x125c3fd4049895e 0xfbc0248031009f 0x1472024c4af0036 0xecc14540518182) (w 0x7429385730b4e 0x13cc024805905b6 0x1d4c47287130ffa 0x143d8874b0e92)) (q (w 0x162dc8003003e 0x12bc2dc84970e95 0x214442e801b07de 0x12600187b100fa) (w 0xc42e88591091 0x215c03e8ce50092 0x16001800510ba 0x190436282d90435))) (q (q (w 0x126076837f01a6 0x26340fd8bc10589 0x24342f881e50292 0x1364254822a80af) (w 0x34c31e817900ae 0x24bc464890f1212 0x175c07683850e92 0x16ec3a588e50bb2)) (q (w 0x2ea429f87a080af 0x17e6bd8a3680b7 0xd60728adf0069 0xd4030c1070fb9) (w 0x34a032c52719ca 0xe142ec87970a7e 0x27443a5890911ca 0x7c03280678b72))))) (q (q (w 0x12bc3d8801b07de 0x3045aa806880cb 0x147c28e808d09e2 0x1a62938ce50ae6) (w 0x1fd43fc847500ad 0xbc24d817a80db 0x76c55c8729115e 0x1e5c31e814f1922)) (q (w 0x18bc46487130542 0x11d423b8909121e 0x1d443a487531476 0x16e403389d10e96) (w 0x19402c801f00d2 0x6c00287b107de 0x17c7fd0006 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229256563482677),(1,253),(2,9371756703905349328952),(3,130855374119081),(4,5152356033651175303939554662350997),(5,1153061708514468023),(7,9371954913972779032745),(8,1071984269025960136),(9,572023680310829112),(10,103371053621233904488210457),(11,120),(12,8892344070555640864921),(13,1736884),(14,1711496516294647899),(15,124),(16,17114734827),(17,58488303684595851873930635012559044633),(18,132506923376823),(19,95044101796695189119801102944269963342397648532856860),(20,3858478112176857039252163577660691957483380755),(21,2576175541247758906271572695613480),(22,12215058489),(23,76773431130070052540121144),(24,1085496717913809065),(25,9445881516150522249417),(26,1062978719776727130),(27,124835943014118539754397769),(29,13020446739),(30,124826276852666623003910217),(31,15237974445030852345947),(32,14094681636423095124008),(33,1058463023910903898),(34,881445952584314585860524376125),(35,8781695132410152673438),(36,58492968628904798627186371681153687596),(37,131957033337000),(38,2576175541247758906286965925511209),(39,15385638468512490618933),(40,8781713157805456367816),(41,12080586809),(43,172884214037709863044287239139787681497141),(44,141304291885280),(45,114861087954068936694800437),(46,15101255770),(47,7221340064497941170518525580214325),(48,837738258288279605),(49,101717040857240),(51,3407754334997292948749364683538485),(53,1053961074355945562),(54,2497974765045544149076854972042897944752881717),(57,8265105232453548146869),(58,1720514711739301950),(63,972895730301059224),(77,8781618553073337458856),(79,314474553374970572912904806424),(83,1013427578198433991),(89,38388006810105460289937467),(91,9445818460807869563055),(101,123153691680859),(105,29017651170518961222033452),(110,129206240960602),(113,14429831258),(119,1071967225521758377),(120,15101190234),(126,15100797018),(127,873801142919979098),(130,945824576286716071671379591198),(136,229256563744853),(145,8892299031259624317086),(147,14499532691390863786007),(151,1144016572148293688),(161,14353287334229856206878),(169,22971509232241996432949276),(170,111063225049178),(172,314474553374970578961829535784),(173,91883048272674323580682280),(186,1765621069173891127),(188,188022327418947),(191,1765480880501809182),(201,2535600816100924426463128978685977),(202,1144016572148342905),(208,109411771653782902739001379),(213,118211795820725),(216,9408902456312118034632),(224,72846562326919313876131949),(225,972894630990749858),(227,130857655943341),(228,1144046262451904568),(230,77380144857964063808143528),(232,1080992561953185848),(236,767545796013791509567739592732),(252,572023680713482296),(278,4337987688260583427149951919310364642023669794),(282,628946083328137066932733698104),(297,100066833408057),(300,66524010586132),(327,66527702114372),(333,1747465382212231196),(365,1711491012092592219),(403,1603340848153141321),(411,8855491066420986871864),(419,8560262144832692625603),(422,76171182144862936817533125),(427,1711436585461260333),(429,132505581297865),(446,8892375591904540614814),(448,4612231001816760426552),(450,208915598319661),(460,13577312606038266601520),(461,208915598368813),(489,2089050),(491,9298167936026592124982),(510,27716632611),(518,130857454723253),(531,118211795656857),(587,15385147566257502584885),(589,11363739314099469885459),(639,77380661380295731948413097),(645,132506923630758),(682,8670879544034544943271),(739,14429708378),(795,116556621914203),(798,213310356422684),(800,217708402933788),(801,138552692940891),(802,222656205258780),(805,3416427),(848,3383607),(854,27985068067),(861,2877975834164675854366),(866,3252549),(871,218259165700130),(872,1711436585461309485),(874,3187019),(893,3416411),(899,1711436584387567645),(900,1603340845535633449),(905,3514721),(911,139650460467263),(923,3481969),(928,9298240007917838893258),(930,1711436585461620827),(940,1071986469458288813),(960,118761551470749),(973,114856808255410536155144250),(991,1153061706232447158),(999,13909417057456738754619),(1013,25636626479),(1038,1013427027301310612),(1043,140203907621051),(1063,1711436583984865309),(1066,132506923229353),(1071,1039908021006678172207969394741),(1087,1044953875235848390),(1091,2804125800877313556508),(1092,216059135492124),(1111,26106159122),(1124,3383679),(1128,3416405),(1133,27918278712),(1138,3416445),(1140,140754603090110),(1144,210015244656719),(1152,3449209),(1156,3416421),(1158,69827109437496),(1159,3416373),(1167,130857454461097),(1175,3383639),(1183,115463853646305335274045495),(1185,3407993),(1186,3121273),(1191,9445818460806795624623),(1192,17114603694),(1222,213860850753570),(1233,123709488275652),(1243,16040943774),(1251,132506923630790),(1255,123709488275604),(1256,563016481123303480),(1258,563016481458847800),(1266,130857454346403),(1268,1657393389933281360),(1288,77380661380308926557708457),(1304,210015244181535),(1307,107606351922296704683540516),(1309,563016481123041336),(1310,572025879401054268),(1311,1711436585126076507),(1319,1396176911138742319),(1323,132507057873052),(1331,195720318378052),(1348,13135135721761327120452),(1356,188022595969046),(1372,544994935116832809),(1396,14094708658021329199151),(1404,210015244214303),(1405,572023677089415223),(1407,14021056788617881100317),(1418,66527634800696),(1421,1751970081485447198),(1428,11274723365),(1453,195717969240100),(1469,76171108353383040204259500),(1471,16107151469),(1485,118761551470745),(1491,1711436585126027341),(1492,208915598680141),(1494,195721459228708),(1503,1540278906819960863),(1504,14094852773211485650975),(1520,208923316428892),(1521,1080966173539803194),(1528,130857454461103),(1558,16175194270),(1565,141302345408708),(1577,29017651170518961557438492),(1579,1711491017931202668),(1585,963886880972759098),(1593,206720401080441),(1601,1589429),(1606,959373385405841557),(1613,208922913775708),(1623,972894630520987810),(1635,117111478722713),(1636,123709353795737),(1639,102266662002749),(1650,15704498285),(1651,1053911040402096184),(1656,5192893617573409747063214485872798),(1659,1711496516295360637),(1667,131949516382244),(1710,210023768080566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2451806 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x30b44f280ff00d5 0x10c41e8834701fa 0xe2032c85509e6 0x3f40788a3d0382) (w 0x339c42a85730e3e 0x30ea034c4f3199e 0x194031818f0676 0x59c10580ef129e)) (q (w 0x641e880f10072 0x6c07e8c2d09e6 0x16ec027874a8033 0x13e00d83ef0073) (w 0x440aa4063895e 0x18c01a803114ae 0x1a407e8c2d0032 0x299a00cc4f30f62))) (q (q (w 0x28ec3fa87fb0092 0x24bc4848ce51936 0xe143a987130e92 0xc62dd874b11ca) (w 0x1f740188573000d 0xd6c2dd874b0002 0x1ec2003c3ef0652 0x1b44e8403580c2)) (q (w 0x33c2018cce50062 0x13cc2e38c2d0246 0x524116863c8093 0xa3c0098ae910be) (w 0x1fec3e38bad1752 0x239432588c90d42 0x240415082a31212 0x28ec01c874b0e92)))) (q (q (q (w 0x339401880490b76 0x9dc00d800707de 0xe602885a68063 0x23945d480570fe9) (w 0x16ec3a587f10ff2 0x12405b80e28093 0xc42b980390a4e 0x6402c8007006a)) (q (w 0x6c1f784f3003e 0xc01780050f62 0x56a002c8030ffa 0x28dc4f4859b029e) (w 0x1a4436e86c5078a 0x11ac32288890c82 0x24240fc853713aa 0xd5c42787510e6e))) (q (q (w 0x1e2dc874b11ca 0x6c1f78329003e 0x6625780050f62 0x2a640bf81270d75) (w 0x17c43568bbf0fd6 0x11a017c3e30bda 0x22ba018c48f136e 0xbbc014c5b10052)) (q (w 0x1bec3d18a891572 0x213c484863d0daa 0xd62dc874b11ca 0xa2017c179005d) (w 0x1bec0a78ab916b6 0x1b542dc874b1212 0xc451887928053 0x122c210887f02fe))))) (q (q (q (q (w 0xa4020879d0b2e 0x18f43468035005e 0x1c23584971112 0x12bc1f7853713aa) (w 0x23243a8873703f2 0x213c0008749125e 0x16e43a588e506ae 0x14f423589d0800f)) (q (w 0x6c02580068053 0x142c880190f62 0x8643e34007803e 0x165c0bf8a310fba) (w 0x14dc444868d0082 0x1d2446487510e6e 0x23941ab884f0002 0xa43d885b90e96))) (q (q (w 0x1c0b98005003e 0x7c06589d4800f 0x19a003c005000e 0x1ec41f784af0a6e) (w 0x7c00d8007000a 0xca45948a368033 0x239402d801b07de 0xbe2dc874b1212)) (q (w 0x17c0ac8193013d 0xa8c32086c5005e 0x275402d85d901a6 0x1c00d83ef0a6e) (w 0x1d2c47283571212 0x1ec4002801f0b72 0x13c3d840198032 0x333a017c4af003e)))) (q (q (q (w 0x374457803b043e 0x157c02087410d16 0x314c1b789e90b36 0x176402282a301a6) (w 0x239439b88c906ae 0x1d2c3a887491212 0xfbc29b89d50b72 0x142c887b10036)) (q (w 0x12bc00c8173003e 0xbe0018007005e 0x23c45e085690209 0x20a42d889e90b36) (w 0xc629b804518a6 0x4243e6898d0829 0x5fc2f88175123e 0x28dc2cb81490abe))) (q (q (w 0x18f434886c50082 0x2ea432286411112 0xca427c800f0062 0xa8c1ab817307de) (w 0x1fc2007c5370bb2 0x24bc00787f902b2 0x242447287371192 0x16e43a587510e92)) (q (w 0xbc0b9853713aa 0x14003801f0032 0x15c2002c01b0f62 0x1cbc52788870732) (w 0x7642cb40078c8a 0x144014007800e 0x8441387e6800b 0x1d2c00084970ffa)))))) (q (q (q (q (q (w 0x1ec400d83ef0b72 0x3e257801f000a 0x1ff41e980210039 0x142dc874b11ca) (w 0x1df2007c00f003e 0x96424d8055103a 0x2ae438488af05da 0x1c3e34019829e)) (q (w 0x1f7400c8219000f 0x1d2c48789090bd6 0x1d2435087510e6e 0x125c3fc863d0b72) (w 0x41ab8745109e 0x239400f85370052 0xfbc00785b90e96 0x143d883d30036))) (q (q (w 0x2844053837c8003 0x1efc24689510926 0x209c279800b11d2 0x2e0018058800b) (w 0xf5a007c00316f5 0xc32140198006 0x76001834c8037 0x18f2001c0030011)) (q (w 0x2601b829b174e 0x28fc2eb84671035 0x5c02980008053 0x70a017c2250003) (w 0x1f52018c0010862 0x32c4e840358f9e 0xe61e9803799ca 0x254201dccc90001)))) (q (q (q (w 0x10630383d109fe 0x2f82023c01b13a1 0x1d2c47280498c6e 0x32c5f0404f8b72) (w 0x18f458d878880a3 0x2ea43838025121a 0x1dec3c38af90736 0x23243a588e50f1e)) (q (w 0x2012c5bb0e92 0xcd42044053998e 0xc6c0e68c8d067a 0x142c4e38bf102da) (w 0x4278857310aa 0x1fac2b5802280ab 0x200c3fc85ed08ea 0x1fec07687dd053a))) (q (q (w 0x15464d8ce50bb2 0x23243898053004a 0x1d2c3a4875311ca 0x2c2c883290b76) (w 0x16a43ac820e8047 0x13c42b9885517e2 0x239462b852719ee 0x2c01185bb0e96)) (q (w 0x8401c400b825e 0x844000400b8016 0x175a012c12f0047 0x181c019401b8036) (w 0x2e00583d1004a 0x320a012c7cf103d 0x9a019c0010086 0x1f8c631838115fe))))) (q (q (q (q (w 0x1fa43f08be30f8a 0x239446883290fde 0x9e00585bb0e96 0x563bd80150f89) (w 0x23943cd893f0069 0x1d2435088c90e96 0x1f3c00a4035846a 0x1f8200ac749125e)) (q (w 0x1ff2012c825004a 0x201cc5370016 0x5440140438356 0x31cc3a488c900ea) (w 0x331c011871f0016 0x5600080330086 0x1a845f0893f0031 0x1d2c3a488e51192))) (q (q (w 0x17440187dd0b72 0xc7c00a80230016 0x6401a85b88033 0x54011800b063e) (w 0x9c57d88028033 0x8c62b84af0f8e 0x642dc874b11ca 0x74200ac039002a)) (q (w 0x5640180150016 0x144018800d1905 0x2c2dc874b11ca 0x13c000801507a6) (w 0x2e00a83d30016 0x1d2446483d31ab9 0x147a006c0230b72 0x5600082110136)))) (q (q (q (w 0x1f3c017802b0f89 0xbc02640198b72 0x15cc279840c804f 0x149c00a402b8002) (w 0x2394015857305b6 0x52018c5b90e96 0xc4210878114ae 0x42b9800d0056)) (q (w 0x5408887f2802b 0x5600685b90e96 0x1d242c88505007d 0x200c00680150b72) (w 0xc20140158042 0x42108427139e 0x203c01e882c8007 0x5cc01180188057))) (q (q (w 0x119c01280030056 0x343a4805117c2 0x16e43a588e50a0a 0x1e5200cc0150016) (w 0xac3e78019004e 0x9400187490a0a 0x23940288be108ce 0x5400685b90e96)) (q (w 0x268a001c8030016 0x1445bf8047003a 0x16e43a588e5001a 0xc2c180150016) (w 0x2dfc36880068033 0x14140b980230fba 0x1d2435087510e6e 0x345f0846b08da))))))) (q (q (q (q (q (w 0x239400187fd0bd6 0x1e00a85b90e96 0x6c40e38555001d 0x1c02584e70022) (w 0xc2c180150016 0x50a001c0010032 0x4c57c863d0166 0xa7440187f91752)) (q (w 0x1fec3a488c90fba 0x1d2c47285d901da 0xc67289d10b72 0x12bc039400780ba) (w 0x131c533804505da 0x239464d800107de 0x28ec3a587fb1212 0x339400580070b76))) (q (q (w 0x84403f40078006 0x10845cd8caf0646 0x410a8003006e 0x243fa400d800e) (w 0x1f7414e87f11006 0x11b447285d90ff6 0x16e44e8874b0e92 0x16440018ce50016)) (q (w 0x1fca003c00d000e 0x24243fd87f1064e 0x3646d800999ca 0x724001800b000e) (w 0x112c0d040078006 0xdc3038004801f 0x1600383d30006 0x14001800b0019)))) (q (q (q (w 0x51c3678b14800b 0xa743cb8641175a 0x23942ec87fb0fba 0x1d2c236846b1212) (w 0xc67285b913a2 0x14005c00707a6 0x54c00783fc800b 0x1f7414e8d07098e)) (q (w 0x11ac005864b02e6 0x3b43fd874b0e92 0x1419b85b913a2 0xc672800707a6) (w 0x250a001c01f005e 0x65440140058012 0x264a28028800f 0xb2003c023000d))) (q (q (w 0x844129400b8422 0x331c00483d2801b 0x1c02483d28013 0x3e2db874b11ca) (w 0x3394008c94505b5 0x10400383d3003e 0x1a009c0070042 0x26000801f0012)) (q (w 0x2401d89450035 0xf4c00987fd0a6e 0xf4a004c01f000e 0x332400f80070022) (w 0x400f8ce50023 0x7c0038021000a 0x14dc00840058012 0x400f80050ffa))))) (w 0x3400f8005001e 0xc00580010006 0x5c00082130002 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h64 h96 h105 h110 h111 h113 h114 h115 h122 h123 h125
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
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u47 := (R u111 Z2382 111)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u25 := (R u89 Z1216 89)
  have good : Claims4 f s2451806 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4100 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1176,Z2158,Z3293⟩,⟨Z478,(R (R Z1453 u25 25) u61 61),Z2355,Z3510⟩,⟨(R u7 Z691 7),Z1721,Z2693,Z3739⟩,⟨(R Z975 u52 52),(R u6 Z1924 6),Z2841,Z4021⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4120,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u121 (R u89 Z1261 89) 121),Z2250,Z3320⟩,⟨Z532,Z1499,(R u111 Z2427 111),Z3572⟩,⟨(R (R Z760 u8 8) u32 32),(R u115 Z1784 115),(R Z2750 u125 125),Z3783⟩,⟨Z1032,(R u71 Z1988 71),Z2894,Z4040⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4142,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u89 Z1350 89),Z2268,Z3375⟩,⟨Z596,Z1552,(R u111 Z2471 111),Z3632⟩,⟨(R u89 (R u65 Z835 65) 89),Z1834,(R u50 Z2770 50),Z3839⟩,⟨(R u6 Z1077 6),Z2025,Z3095,Z4061⟩⟩,⟨⟨Z434,Z1405,Z2332,Z3434⟩,⟨(R u6 Z642 6),(R u1 Z1656 1),(R u115 Z2627 115),Z3697⟩,⟨(R (R Z921 u3 3) u51 51),Z1889,Z2808,Z3876⟩,⟨(R u7 Z1127 7),(R u57 Z2074 57),(R (R (R Z3205 u110 110) u122 122) u125 125),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4104,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1193,(R (R Z2167 u105 105) u122 122),Z3301⟩,⟨Z490,Z1462,(R u111 Z2412 111),Z3524⟩,⟨(R u7 Z703 7),(R (R Z1743 u66 66) u114 114),Z2712,Z3749⟩,⟨Z986,(R u70 Z1941 70),Z2846,Z4027⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4124,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1292 u25 25) u58 58),Z2255,Z3328⟩,⟨Z556,Z1516,(R u111 Z2432 111),Z3579⟩,⟨Z778,Z1799,(R u50 Z2754 50),Z3818⟩,⟨Z1045,(R u111 (R u71 Z1999 71) 111),Z2907,Z4046⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4146,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1375,Z2276,Z3382⟩,⟨Z609,Z1575,(R u57 (R u50 Z2496 50) 57),Z3645⟩,⟨(R u50 Z854 50),Z1848,Z2782,Z3858⟩,⟨(R u70 Z1095 70),Z2042,(R (R Z3099 u122 122) u123 123),Z4065⟩⟩,⟨⟨Z451,Z1415,Z2336,Z3443⟩,⟨(R u6 Z650 6),(R u65 Z1679 65),(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3712⟩,⟨(R u115 Z933 115),(R Z1900 u69 69),Z2815,Z3880⟩,⟨(R u71 Z1142 71),(R u57 Z2081 57),(R (R (R Z3209 u110 110) u122 122) u125 125),Z4086⟩⟩⟩,⟨⟨⟨⟨Z161,Z4110,Z161,Z161⟩,(R u121 (R u89 Z1246 89) 121),Z2185,(R Z3312 u96 96)⟩,⟨Z501,(R u89 Z1471 89),(R u111 Z2416 111),Z3550⟩,⟨(R u71 Z723 71),Z1748,(R Z2724 u61 61),Z3760⟩,⟨Z1003,(R Z1952 u110 110),Z2859,Z4032⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4130,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u89 Z1301 89),Z2260,Z3337⟩,⟨Z569,(R Z1528 u96 96),Z2450,Z3593⟩,⟨(R u1 Z795 1),(R (R Z1824 u44 44) u52 52),(R u50 Z2760 50),Z3826⟩,⟨(R Z1055 u69 69),(R u111 (R u71 Z2004 71) 111),(R u57 Z2926 57),(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u89 (R u65 Z408 65) 89),Z4161,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,Z1383,(R (R Z2299 u47 47) u61 61),Z3388⟩,⟨Z625,(R Z1581 u96 96),(R u50 Z2547 50),Z3654⟩,⟨(R u50 Z863 50),Z1852,Z2793,Z3862⟩,⟨(R u70 Z1102 70),Z2054,(R Z3103 u123 123),Z4069⟩⟩,⟨⟨Z460,(R Z1422 u96 96),Z2341,Z3471⟩,⟨(R u70 Z664 70),Z1698,(R u115 Z2679 115),Z3718⟩,⟨(R Z945 u67 67),(R u6 Z1909 6),(R Z2832 u51 51),Z3884⟩,⟨(R u71 Z1150 71),Z2124,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),(R (R Z4090 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z187,Z4114,Z187,Z187⟩,(R u121 (R u89 Z1255 89) 121),(R (R (R Z2195 u44 44) u47 47) u59 59),(R Z3316 u96 96)⟩,⟨(R Z521 u67 67),Z1487,(R u111 Z2421 111),Z3566⟩,⟨(R u111 (R u71 Z732 71) 111),Z1774,Z2736,Z3776⟩,⟨Z1019,(R u7 Z1968 7),(R (R Z2884 u52 52) u64 64),Z4036⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4136,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R (R Z1344 u25 25) u59 59),Z2264,Z3352⟩,⟨Z578,Z1534,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3609⟩,⟨(R u1 Z811 1),Z1828,(R u50 Z2765 50),Z3830⟩,⟨(R u6 Z1071 6),Z2017,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4055⟩⟩,⟨⟨⟨Z425,Z4165,Z425,Z425⟩,Z1390,(R u111 Z2317 111),Z3417⟩,⟨Z633,(R u1 Z1644 1),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3666⟩,⟨(R (R Z895 u66 66) u114 114),(R Z1875 u5 5),(R Z2802 u114 114),Z3868⟩,⟨(R u7 Z1116 7),(R Z2062 u72 72),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4075⟩⟩,⟨⟨(R Z469 u66 66),Z1430,Z2346,Z3500⟩,⟨(R u70 Z676 70),(R u50 Z1705 50),(R u115 Z2683 115),Z3724⟩,⟨Z968,(R u6 Z1918 6),Z2836,Z4017⟩,⟨(R u71 Z1156 71),(R (R Z2140 u44 44) u58 58),(R u111 Z3257 111),(R (R Z4094 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4101 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1184 u8 8) u32 32),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3295⟩,⟨Z480,(R u89 Z1455 89),(R u111 Z2409 111),Z3512⟩,⟨(R u7 Z694 7),Z1724,(R Z2699 u114 114),Z3741⟩,⟨(R Z977 u52 52),(R u6 Z1925 6),(R u115 Z2843 115),Z4022⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4121,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u89 Z1263 89),Z2251,Z3321⟩,⟨(R Z551 u44 44),Z1500,(R u111 Z2429 111),Z3574⟩,⟨(R (R Z763 u8 8) u32 32),(R u115 Z1786 115),(R (R Z2751 u113 113) u125 125),Z3801⟩,⟨Z1034,(R u71 Z1991 71),Z2896,Z4043⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4143,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u89 Z1351 89),Z2269,Z3376⟩,⟨Z599,Z1553,Z2480,Z3633⟩,⟨Z845,Z1837,(R u50 Z2771 50),Z3840⟩,⟨(R u70 Z1086 70),Z2028,Z3096,Z4062⟩⟩,⟨⟨Z437,Z1409,Z2333,Z3437⟩,⟨(R u6 Z644 6),(R u1 Z1659 1),(R u115 Z2630 115),Z3707⟩,⟨(R (R Z924 u3 3) u51 51),Z1890,Z2809,Z3877⟩,⟨(R u7 Z1129 7),(R u57 Z2076 57),(R (R Z3206 u122 122) u125 125),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4105,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1196,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3302⟩,⟨Z493,(R u89 Z1465 89),(R u111 Z2413 111),Z3545⟩,⟨(R u71 Z714 71),(R (R Z1744 u66 66) u114 114),Z2713,Z3756⟩,⟨Z1000,(R u70 Z1944 70),Z2847,Z4028⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4127,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R (R Z1293 u25 25) u58 58),Z2257,Z3331⟩,⟨Z562,Z1517,(R u111 Z2433 111),Z3581⟩,⟨(R (R Z786 u72 72) u96 96),Z1812,Z2755,Z3820⟩,⟨Z1048,(R u71 Z2000 71),Z2908,Z4047⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4158,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1377,Z2281,Z3384⟩,⟨Z613,Z1576,(R u57 (R u50 Z2497 50) 57),Z3651⟩,⟨Z856,Z1849,Z2783,Z3859⟩,⟨(R u70 Z1097 70),Z2043,(R (R Z3100 u122 122) u123 123),Z4066⟩⟩,⟨⟨Z454,Z1416,Z2337,Z3446⟩,⟨(R u6 Z651 6),(R (R Z1687 u105 105) u113 113),(R (R u115 Z2645 115) u123 123),Z3713⟩,⟨(R u115 Z937 115),(R Z1901 u69 69),Z2820,Z3881⟩,⟨(R u71 Z1144 71),(R u57 Z2083 57),Z3211,Z4087⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4111,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u121 (R u89 Z1249 89) 121),(R (R (R Z2191 u44 44) u47 47) u59 59),(R Z3313 u96 96)⟩,⟨Z506,(R Z1478 u125 125),(R u111 Z2418 111),Z3551⟩,⟨(R u71 Z726 71),Z1751,(R Z2725 u61 61),Z3762⟩,⟨Z1004,Z1958,Z2862,Z4033⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4131,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u89 Z1303 89),Z2261,Z3339⟩,⟨Z574,(R Z1529 u96 96),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3596⟩,⟨(R u1 Z798 1),(R (R Z1825 u44 44) u52 52),Z2761,Z3827⟩,⟨Z1057,Z2011,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),Z4051⟩⟩,⟨⟨⟨(R u89 (R u65 Z411 65) 89),Z4162,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,Z1384,(R (R Z2300 u47 47) u61 61),Z3390⟩,⟨(R Z627 u69 69),(R Z1584 u96 96),(R u50 Z2548 50),Z3656⟩,⟨(R Z866 u2 2),Z1860,Z2794,Z3863⟩,⟨(R u70 Z1103 70),(R Z2059 u72 72),Z3158,Z4072⟩⟩,⟨⟨Z463,(R Z1423 u96 96),Z2342,Z3472⟩,⟨(R u70 Z667 70),(R u50 Z1699 50),(R u115 Z2680 115),Z3719⟩,⟨Z951,(R u6 Z1912 6),(R u115 Z2833 115),Z3885⟩,⟨(R u71 Z1152 71),Z2126,(R (R (R Z3237 u47 47) u59 59) u61 61),(R (R Z4091 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4115,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u121 (R u89 Z1257 89) 121),(R u111 Z2201 111),Z3317⟩,⟨(R Z526 u67 67),Z1488,(R u111 Z2422 111),Z3568⟩,⟨Z739,(R u115 Z1775 115),Z2742,Z3778⟩,⟨Z1022,(R u7 Z1971 7),(R (R Z2885 u52 52) u64 64),Z4037⟩⟩,⟨⟨⟨Z368,Z4137,Z368,Z368⟩,(R (R Z1345 u25 25) u59 59),Z2265,Z3353⟩,⟨Z579,Z1547,(R u111 Z2466 111),Z3610⟩,⟨(R u65 Z821 65),Z1829,(R u50 Z2766 50),Z3833⟩,⟨(R u6 Z1073 6),Z2019,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4058⟩⟩,⟨⟨⟨Z427,Z4166,Z427,Z427⟩,Z1391,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3422⟩,⟨(R u6 Z635 6),(R u1 Z1647 1),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3689⟩,⟨(R (R Z896 u66 66) u114 114),Z1883,(R Z2804 u114 114),Z3873⟩,⟨(R u7 Z1118 7),(R u57 Z2067 57),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4076⟩⟩,⟨⟨(R Z472 u66 66),Z1431,Z2348,Z3501⟩,⟨(R Z682 u110 110),(R u50 Z1707 50),Z2690,Z3733⟩,⟨Z972,(R u6 Z1920 6),(R u115 Z2837 115),Z4018⟩,⟨Z1158,(R (R Z2141 u44 44) u58 58),(R (R Z3259 u123 123) u125 125),(R (R Z4097 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4102,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z1187 u8 8) u32 32),(R (R Z2165 u105 105) u110 110),Z3296⟩,⟨Z481,(R u89 Z1459 89),(R u111 Z2410 111),Z3517⟩,⟨(R u7 Z697 7),Z1730,Z2700,Z3743⟩,⟨Z982,(R u70 Z1935 70),(R u115 Z2844 115),Z4023⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4122,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1269,Z2252,Z3325⟩,⟨(R Z552 u44 44),(R Z1502 u32 32),(R u111 Z2430 111),Z3575⟩,⟨Z766,(R u115 Z1789 115),(R (R Z2752 u113 113) u125 125),Z3803⟩,⟨Z1039,(R u111 (R u71 Z1993 71) 111),Z2903,Z4044⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4144,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u89 Z1362 89),Z2271,Z3378⟩,⟨(R Z601 u5 5),(R Z1555 u32 32),(R Z2487 u110 110),Z3635⟩,⟨Z847,Z1839,Z2777,Z3841⟩,⟨(R u70 Z1091 70),(R Z2033 u8 8),Z3097,Z4063⟩⟩,⟨⟨Z440,Z1410,Z2334,Z3439⟩,⟨(R u6 Z647 6),(R u65 Z1670 65),(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3708⟩,⟨(R u115 Z928 115),Z1892,Z2810,Z3878⟩,⟨(R u7 Z1130 7),(R u57 Z2078 57),(R (R (R Z3207 u110 110) u122 122) u125 125),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4108,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1202,(R (R Z2169 u110 110) u122 122),Z3304⟩,⟨(R Z495 u3 3),(R u89 Z1466 89),(R u111 Z2414 111),Z3546⟩,⟨(R u71 Z720 71),(R (R Z1745 u66 66) u114 114),(R Z2721 u61 61),Z3758⟩,⟨Z1001,(R u70 Z1947 70),(R u115 Z2850 115),Z4030⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4128,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R Z1294 u25 25) u58 58),Z2258,Z3333⟩,⟨Z565,Z1525,(R u111 Z2434 111),Z3589⟩,⟨(R (R Z789 u72 72) u96 96),(R (R Z1820 u44 44) u52 52),(R u50 Z2758 50),Z3823⟩,⟨(R Z1051 u69 69),(R u111 (R u71 Z2002 71) 111),Z2909,Z4048⟩⟩,⟨⟨⟨(R u89 (R u65 Z402 65) 89),Z4159,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,Z1378,Z2283,Z3385⟩,⟨Z616,Z1578,(R u57 Z2505 57),Z3652⟩,⟨(R u50 Z858 50),Z1850,Z2787,Z3860⟩,⟨(R u70 Z1099 70),Z2049,(R (R Z3101 u122 122) u123 123),Z4067⟩⟩,⟨⟨Z457,Z1417,Z2339,Z3469⟩,⟨(R u6 Z653 6),Z1693,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3715⟩,⟨(R u115 Z939 115),(R Z1902 u69 69),Z2821,Z3882⟩,⟨(R u71 Z1146 71),Z2086,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),Z4088⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4112,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u121 (R u89 Z1251 89) 121),(R (R (R Z2193 u44 44) u47 47) u59 59),(R Z3314 u96 96)⟩,⟨Z507,Z1481,(R u111 Z2419 111),Z3563⟩,⟨(R u111 (R u71 Z727 71) 111),(R (R Z1769 u3 3) u51 51),Z2729,Z3763⟩,⟨Z1006,(R u7 Z1962 7),(R (R Z2880 u52 52) u64 64),Z4034⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4132,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1321 u122 122),Z2262,Z3341⟩,⟨Z575,(R Z1530 u96 96),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3602⟩,⟨(R u1 Z804 1),Z1826,Z2762,Z3828⟩,⟨(R u6 Z1063 6),Z2013,Z3052,Z4052⟩⟩,⟨⟨⟨Z421,Z4163,Z421,Z421⟩,Z1385,(R Z2301 u61 61),Z3413⟩,⟨(R Z628 u69 69),(R Z1585 u96 96),(R u50 Z2551 50),Z3661⟩,⟨Z872,Z1869,(R Z2800 u114 114),Z3864⟩,⟨Z1105,(R Z2060 u72 72),Z3178,Z4073⟩⟩,⟨⟨Z466,(R Z1424 u96 96),Z2343,Z3491⟩,⟨(R u70 Z670 70),(R u50 Z1701 50),(R u115 Z2681 115),Z3721⟩,⟨Z953,(R u6 Z1914 6),Z2834,Z4015⟩,⟨(R u71 Z1153 71),Z2135,(R u111 Z3245 111),(R (R Z4092 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4118,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u121 (R u89 Z1258 89) 121),(R u111 Z2214 111),Z3318⟩,⟨Z527,Z1490,(R u111 Z2424 111),Z3569⟩,⟨Z746,(R u115 Z1778 115),(R (R Z2747 u113 113) u125 125),Z3780⟩,⟨(R Z1025 u5 5),(R u7 Z1974 7),Z2888,Z4038⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4138,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1346 u25 25) u59 59),Z2266,Z3372⟩,⟨Z580,Z1549,(R u111 Z2467 111),Z3613⟩,⟨(R u65 Z830 65),Z1830,Z2767,Z3835⟩,⟨(R u6 Z1074 6),Z2022,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4059⟩⟩,⟨⟨⟨Z431,Z4167,Z431,Z431⟩,Z1395,Z2330,Z3425⟩,⟨(R u6 Z638 6),(R u1 Z1650 1),(R (R u50 Z2566 50) u58 58),Z3690⟩,⟨Z898,Z1884,(R Z2805 u114 114),Z3874⟩,⟨(R u7 Z1120 7),(R u57 Z2070 57),(R (R Z3183 u58 58) u61 61),(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨Z474,(R (R Z1450 u25 25) u61 61),Z2351,Z3505⟩,⟨Z686,(R u50 Z1710 50),Z2691,Z3735⟩,⟨(R Z973 u52 52),(R u6 Z1921 6),(R u115 Z2838 115),(R (R Z4019 u32 32) u96 96)⟩,⟨Z1163,(R Z2142 u58 58),Z3291,(R (R Z4098 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4103,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R (R Z1189 u8 8) u32 32),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3298⟩,⟨Z484,(R u89 Z1460 89),(R u111 Z2411 111),Z3519⟩,⟨(R u7 Z700 7),(R (R Z1742 u66 66) u114 114),Z2707,Z3746⟩,⟨Z985,(R u70 Z1938 70),(R u115 Z2845 115),Z4024⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4123,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1291 u25 25) u58 58),Z2253,Z3327⟩,⟨(R Z553 u44 44),Z1514,(R u111 Z2431 111),Z3578⟩,⟨Z772,(R Z1794 u67 67),Z2753,Z3817⟩,⟨Z1043,(R u71 Z1997 71),Z2906,Z4045⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4145,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1373 u123 123),Z2274,Z3380⟩,⟨(R Z602 u5 5),(R Z1558 u32 32),(R u57 (R u50 Z2493 50) 57),Z3644⟩,⟨(R u50 Z849 50),Z1846,Z2781,Z3854⟩,⟨(R u70 Z1093 70),(R Z2034 u8 8),Z3098,(R (R Z4064 u32 32) u96 96)⟩⟩,⟨⟨(R Z443 u2 2),Z1411,Z2335,Z3441⟩,⟨(R u6 Z648 6),(R u65 Z1673 65),(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3710⟩,⟨(R u115 Z931 115),Z1895,Z2814,Z3879⟩,⟨(R u71 Z1139 71),(R u57 Z2080 57),(R (R Z3208 u110 110) u125 125),Z4085⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4109,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R (R Z1210 u72 72) u96 96),Z2170,Z3307⟩,⟨(R Z500 u3 3),Z1468,(R u111 Z2415 111),Z3547⟩,⟨(R u111 (R u71 Z721 71) 111),Z1746,(R Z2722 u61 61),Z3759⟩,⟨Z1002,(R u70 Z1950 70),Z2856,Z4031⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4129,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u89 Z1298 89),Z2259,Z3335⟩,⟨Z568,Z1526,Z2435,Z3591⟩,⟨(R (R Z790 u72 72) u96 96),(R (R Z1823 u44 44) u52 52),(R u50 Z2759 50),Z3824⟩,⟨(R Z1053 u69 69),(R u71 Z2003 71),Z2910,Z4049⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4160,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1379,(R (R Z2297 u47 47) u61 61),Z3386⟩,⟨Z622,Z1579,(R u57 Z2506 57),Z3653⟩,⟨(R u50 Z860 50),Z1851,Z2788,Z3861⟩,⟨(R u70 Z1100 70),Z2051,(R (R Z3102 u122 122) u123 123),Z4068⟩⟩,⟨⟨Z459,Z1421,Z2340,Z3470⟩,⟨(R u70 Z661 70),(R u50 Z1696 50),(R u115 Z2678 115),Z3716⟩,⟨(R u115 Z942 115),Z1905,(R Z2829 u51 51),Z3883⟩,⟨(R u71 Z1148 71),Z2117,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4089⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4113,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u121 (R u89 Z1252 89) 121),(R (R Z2194 u44 44) u59 59),(R Z3315 u96 96)⟩,⟨Z510,Z1486,(R u111 Z2420 111),Z3564⟩,⟨(R u111 (R u71 Z730 71) 111),(R (R Z1772 u3 3) u51 51),Z2730,Z3775⟩,⟨Z1013,(R u7 Z1965 7),(R (R Z2881 u52 52) u64 64),(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4135,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1322,Z2263,Z3351⟩,⟨Z577,(R Z1533 u96 96),(R (R Z2459 u47 47) u64 64),Z3606⟩,⟨(R u1 Z808 1),Z1827,(R u50 Z2764 50),Z3829⟩,⟨(R u6 Z1067 6),Z2016,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4053⟩⟩,⟨⟨⟨Z424,Z4164,Z424,Z424⟩,Z1389,(R (R Z2302 u47 47) u61 61),Z3415⟩,⟨(R Z632 u69 69),Z1640,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3663⟩,⟨(R (R Z894 u66 66) u114 114),(R Z1874 u5 5),(R Z2801 u114 114),Z3866⟩,⟨Z1110,(R Z2061 u72 72),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4074⟩⟩,⟨⟨(R Z468 u66 66),Z1428,Z2345,Z3498⟩,⟨(R u70 Z673 70),Z1704,(R u115 Z2682 115),Z3722⟩,⟨Z962,(R u6 Z1915 6),Z2835,Z4016⟩,⟨(R u71 Z1155 71),(R (R Z2138 u44 44) u58 58),(R u111 Z3247 111),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4119,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u121 (R u89 Z1260 89) 121),(R (R Z2220 u105 105) u123 123),Z3319⟩,⟨Z528,Z1491,(R u111 Z2425 111),Z3570⟩,⟨Z752,(R u115 Z1780 115),(R (R Z2748 u113 113) u125 125),Z3782⟩,⟨(R Z1027 u5 5),(R u7 Z1977 7),Z2890,Z4039⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4139,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1348 u25 25) u59 59),Z2267,Z3373⟩,⟨Z590,Z1550,(R u111 Z2469 111),Z3620⟩,⟨(R u89 (R u65 Z832 65) 89),Z1833,Z2768,Z3837⟩,⟨(R u6 Z1076 6),Z2023,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4060⟩⟩,⟨⟨Z433,(R Z1400 u32 32),Z2331,Z3427⟩,⟨(R u6 Z641 6),(R u1 Z1653 1),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3696⟩,⟨Z900,Z1886,Z2806,Z3875⟩,⟨(R u7 Z1124 7),(R u57 Z2072 57),Z3199,Z4078⟩⟩,⟨⟨Z477,(R (R Z1451 u25 25) u61 61),Z2354,Z3509⟩,⟨(R u7 Z688 7),(R Z1715 u2 2),Z2692,Z3737⟩,⟨(R Z974 u52 52),(R u6 Z1923 6),(R u115 Z2839 115),Z4020⟩,⟨Z1170,(R (R Z2143 u44 44) u58 58),Z3292,(R (R Z4099 u32 32) u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
