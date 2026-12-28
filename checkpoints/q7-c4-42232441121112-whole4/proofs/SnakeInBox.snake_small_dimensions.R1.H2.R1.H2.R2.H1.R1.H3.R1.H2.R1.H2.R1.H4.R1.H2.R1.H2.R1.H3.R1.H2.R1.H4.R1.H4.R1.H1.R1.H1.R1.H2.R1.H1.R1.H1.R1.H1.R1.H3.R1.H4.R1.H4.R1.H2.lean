import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s2468074 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3309867) (lf 548883) (lf 548883)) (lf 88859811120685952352403462) (lf 69823216672799) (lf 6376103969)) (node (node (lf 927837191354318982) (lf 16912523388) (lf 927837191354318982) (lf 927837191354318982)) (lf 11611234469) (lf 1630279) (lf 1925227)) (node (node (lf 252215324504653832) (lf 136349643374616) (lf 252215324504653832) (lf 252215324504653832)) (lf 31339638579237) (lf 6241755205) (lf 140203907735759)) (node (node (lf 4228112407) (lf 139654083887216) (lf 4228112407) (lf 4228112407)) (lf 136901614297241) (lf 136903761928345) (lf 8523595838))) (node (node (node (lf 565253) (lf 3342663) (lf 565253) (lf 565253)) (lf 26940786663461) (lf 140200551833775) (lf 15504007363)) (node (node (lf 225194276496244755) (lf 13422878792) (lf 225194276496244755) (lf 225194276496244755)) (lf 7449600047) (lf 44535120453701) (lf 1941613)) (node (node (lf 1269787) (lf 119858847760436) (lf 1269787) (lf 1269787)) (lf 134702322458773) (lf 5436465223) (lf 62129789829200)) (node (lf 2214830105) (lf 270248416591036442) (lf 120410684874907) (lf 2040049))) (node (node (node (lf 79790579942186610048679940) (lf 3342703) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 6789194545579406164104) (lf 1515681) (lf 60480052543558)) (node (node (lf 1946361877) (lf 11274616849) (lf 1946361877) (lf 1946361877)) (lf 11216124826914795126800) (lf 128107668906181) (lf 132507057873101)) (node (node (lf 981871590655615122) (lf 109963645616186) (lf 981871590655615122) (lf 981871590655615122)) (lf 279253966913847318) (lf 14966972615) (lf 2007219)) (node (lf 15235080355) (lf 33539064504365) (lf 8389369933) (lf 3260685))) (node (node (node (lf 1679493) (lf 12214255621) (lf 1679493) (lf 1679493)) (lf 129204361715875) (lf 15235342531) (lf 1071984270166769830)) (node (node (lf 2080563219) (lf 16107315312) (lf 2080563219) (lf 2080563219)) (lf 3959873587) (lf 120410282221763) (lf 69826572574767)) (node (node (lf 10537361557) (lf 128657491050586) (lf 10537361557) (lf 10537361557)) (lf 66524279136297) (lf 1080978823360118928) (lf 68726792364093)) (node (lf 99517413499043) (lf 139100906021037) (lf 778271) (lf 3162395)))) (node (node (node (node (lf 1597573) (lf 3178809) (lf 1597573) (lf 1597573)) (lf 100617059377319) (lf 12819325103) (lf 6174670880)) (node (node (lf 401425) (lf 1105937) (lf 401425) (lf 401425)) (lf 12684992677) (lf 56630151028807) (lf 131407546245323)) (node (node (lf 119307280507029) (lf 100066832859176) (lf 119307280507029) (lf 119307280507029)) (lf 29140480991253) (lf 13758980293) (lf 131407411994799)) (node (lf 10805829783) (lf 101716973658265) (lf 136354006106264) (lf 17114587327))) (node (node (node (lf 1613957) (lf 3293515) (lf 1613957) (lf 1613957)) (lf 252227970163589128) (lf 12819341489) (lf 1053968771877191842)) (node (node (lf 14161191059) (lf 15436144742) (lf 14161191059) (lf 14161191059)) (lf 16040468655) (lf 43985364631560) (lf 7315742797)) (node (node (lf 10404224882845128286226) (lf 136351522422836) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9002839869819446395028) (lf 6375989323) (lf 62129655382064)) (node (lf 10805813401) (lf 103916399648939) (lf 990912328639266970) (lf 3195139))) (node (node (node (lf 6198790635083801870468) (lf 1105925) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560118009301034123400) (lf 4765294659) (lf 128108608643271)) (node (node (lf 86321931657363) (lf 12215001142) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849705) (lf 7969930299079227113608) (lf 1135039063399416012)) (node (node (lf 1286173) (lf 131953878499386) (lf 1286173) (lf 1286173)) (lf 100617327796375) (lf 1712209) (lf 134155586912434)) (node (lf 1351717) (lf 68723570860061) (lf 139103053766861) (lf 3211535))) (node (node (node (lf 918828892453732484) (lf 13422862408) (lf 918828892453732484) (lf 918828892453732484)) (lf 1053937981860438178) (lf 5167947843) (lf 132506789404841)) (node (node (lf 87421443301523) (lf 16912621692) (lf 87421443301523) (lf 87421443301523)) (lf 3959840787) (lf 129206509461699) (lf 69826438291535)) (node (node (lf 12684894365) (lf 139652607492186) (lf 12684894365) (lf 12684894365)) (lf 66524279119897) (lf 14698569875) (lf 68726725247036)) (node (lf 810742502000967812) (lf 16980091061) (lf 8523604059) (lf 3178785)))) (node (node (node (node (lf 1335443) (lf 3277117) (lf 1335443) (lf 1335443)) (lf 127005338427555) (lf 12819292319) (lf 811075)) (node (node (lf 1450129) (lf 11275395112) (lf 1450129) (lf 1450129)) (lf 1433647) (lf 98531217785703672605851654) (lf 130307900137643)) (node (node (lf 119307817394325) (lf 128654135607336) (lf 119307817394325) (lf 119307817394325)) (lf 270246767524986916) (lf 14832771277) (lf 140203773452463)) (node (lf 12819095707) (lf 16711622809) (lf 423388948615217178) (lf 17114833137))) (node (node (node (lf 319495) (lf 3342673) (lf 319495) (lf 319495)) (lf 92919941079177) (lf 12819243169) (lf 7315431461)) (node (node (lf 14161240211) (lf 16107233392) (lf 14161240211) (lf 14161240211)) (lf 12819226791) (lf 110514274869385) (lf 7584194637)) (node (node (lf 102814874558611) (lf 109963377180726) (lf 102814874558611) (lf 102814874558611)) (lf 34638441930775) (lf 7449862223) (lf 16175177937)) (node (lf 2886000675) (lf 105015911211163) (lf 8389369947) (lf 3326211))) (node (node (node (lf 368669) (lf 1089553) (lf 368669) (lf 368669)) (lf 10994520702001000833058) (lf 6644359235) (lf 128108608413863)) (node (node (lf 702645114753925252) (lf 13422960712) (lf 702645114753925252) (lf 702645114753925252)) (lf 16174686381) (lf 8560262142083443753096) (lf 1135039063399170220)) (node (node (lf 6241361947) (lf 119860189937736) (lf 6241361947) (lf 6241361947)) (lf 828762948696850582) (lf 62127843418185) (lf 138555110105268)) (node (lf 3557072931) (lf 11658900734477227884572) (lf 138553297944732) (lf 3326223))) (node (node (node (lf 1433745) (lf 15436128358) (lf 1433745) (lf 1433745)) (lf 7315234859) (lf 5167980613) (lf 136905372803273)) (node (node (lf 711652314142883974) (lf 98966247473176) (lf 711652314142883974) (lf 711652314142883974)) (lf 12148170899) (lf 1053955576194228418) (lf 110621361574202983892762670)) (node (node (lf 8117414157133615939732) (lf 138553901154406) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107974313) (lf 557076) (lf 16980549853)) (node (lf 30239724216359) (lf 139100905971869) (lf 8523603999) (lf 3293473)))) (node (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (lf 8486285992611741450374) (lf 105015911309471) (lf 6913024035)) (node (node (lf 1812111379) (lf 12214919222) (lf 1812111379) (lf 1812111379)) (lf 3154468903) (lf 127007486173379) (lf 1071986469458690218)) (node (node (lf 7969822190145161576596) (lf 139649252048936) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 270246767524872212) (lf 15906611405) (lf 1974385)) (node (lf 14966841503) (lf 33539064487979) (lf 121510733439131) (lf 2089201))) (node (node (node (lf 1368199) (lf 3162479) (lf 1368199) (lf 1368199)) (lf 128104447402121) (lf 12685025441) (lf 7248314404)) (node (node (lf 1677893651) (lf 16912539772) (lf 1677893651) (lf 1677893651)) (lf 1450033) (lf 128107668906183) (lf 8389501005)) (node (node (lf 120407194820755) (lf 131953610063926) (lf 120407194820755) (lf 120407194820755)) (lf 34638307581975) (lf 16040730831) (lf 811059)) (node (lf 11476967587) (lf 855787295844155546) (lf 6241869853) (lf 3227913))) (node (node (node (lf 1417361) (lf 11274616837) (lf 1417361) (lf 1417361)) (lf 102815948431523) (lf 13624713411) (lf 1071984270166999238)) (node (node (lf 1677910035) (lf 15436226662) (lf 1677910035) (lf 1677910035)) (lf 3691421747) (lf 12175328519692063703115) (lf 69826572574823)) (node (node (lf 4093878293) (lf 136352864600136) (lf 4093878293) (lf 4093878293)) (lf 31339772813353) (lf 114912858317001) (lf 16712016057)) (node (lf 3557138469) (lf 16980091067) (lf 6376087631) (lf 3277077))) (node (node (node (lf 1695879) (lf 16107217008) (lf 1695879) (lf 1695879)) (lf 4094009381) (lf 918844288368394372) (lf 1117024664621465800)) (node (node (lf 18143619768341) (lf 119856968712216) (lf 18143619768341) (lf 18143619768341)) (lf 12550824099) (lf 7315497035) (lf 132507192090799)) (node (node (lf 6375612447) (lf 138554169589866) (lf 6375612447) (lf 6375612447)) (lf 12416639129) (lf 770118) (lf 2089087)) (node (lf 56628540137507) (lf 69823216705591) (lf 122610177917086) (lf 3227943))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178801) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96218610196643) (lf 11732412989545260630046) (lf 6308986960)) (node (node (lf 1187857) (lf 17046683653) (lf 1187857) (lf 1187857)) (lf 12684992683) (lf 4899528771) (lf 495455339820105802)) (node (node (lf 252219172996694024) (lf 138548666662936) (lf 252219172996694024) (lf 252219172996694024)) (lf 31339638579221) (lf 7315497029) (lf 140203907735727)) (node (node (lf 6375596055) (lf 138555109113976) (lf 6375596055) (lf 6375596055)) (lf 12416622761) (lf 16644776136) (lf 69826371108926))) (node (node (node (lf 1122437) (lf 3162443) (lf 1122437) (lf 1122437)) (lf 2066251531580122365960) (lf 140200551833759) (lf 15504007331)) (node (node (lf 10134659219) (lf 14630469639) (lf 10134659219) (lf 10134659219)) (lf 11879702699) (lf 40136939708425) (lf 7584194667)) (node (node (lf 32437539397651) (lf 126455917625396) (lf 32437539397651) (lf 32437539397651)) (lf 6936804533563976614036) (lf 6376005711) (lf 62129789829168)) (node (lf 10625473221738958618640) (lf 279255615845777434) (lf 999920078253867210) (lf 139654890193136))) (node (node (node (lf 79791760533807327459983364) (lf 3252619) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560118009301034123428) (lf 1450145) (lf 60480052543526)) (node (node (lf 3556974613) (lf 11275477032) (lf 3556974613) (lf 3556974613)) (lf 11216124826914660876304) (lf 128106595131529) (lf 132507057873069)) (node (node (lf 981886983952629915) (lf 119859250413626) (lf 981886983952629915) (lf 981886983952629915)) (lf 279253416822489110) (lf 16040714439) (lf 1859795)) (node (lf 12013887651) (lf 33539064504349) (lf 8389369885) (lf 3293453))) (node (node (node (lf 1417373) (lf 12214902838) (lf 1417373) (lf 1417373)) (lf 129205167055019) (lf 8338874188302428700867) (lf 1071983720075411622)) (node (node (lf 3691175955) (lf 16643981329) (lf 3691175955) (lf 3691175955)) (lf 3691405347) (lf 129206375243971) (lf 69826438324327)) (node (node (lf 12684861595) (lf 131956025983066) (lf 12684861595) (lf 12684861595)) (lf 66524279136281) (lf 1080978823360086160) (lf 8389492828)) (node (lf 99517413531813) (lf 139100906021021) (lf 8523604047) (lf 3195163)))) (node (node (node (node (lf 1204359) (lf 3211577) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 12819325087) (lf 1859683)) (node (node (lf 663569) (lf 1187975) (lf 663569) (lf 663569)) (lf 15906218149) (lf 6912811079) (lf 131407546245291)) (node (node (lf 88520954929289) (lf 102265856147496) (lf 88520954929289) (lf 88520954929289)) (lf 33538930286629) (lf 14832738507) (lf 140203773485263)) (node (lf 12819112095) (lf 136901614280873) (lf 1794139) (lf 140203773386943))) (node (node (node (lf 1105927) (lf 3342667) (lf 1105927) (lf 1105927)) (lf 252227970163572744) (lf 12819341473) (lf 7315677253)) (node (node (lf 10403111059) (lf 15704342535) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 43985364615176) (lf 7315742765)) (node (node (lf 10404368998033204142098) (lf 138550545711156) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9002857884217955877012) (lf 7449731147) (lf 16175194349)) (node (lf 725166411895472272) (lf 103916399648923) (lf 999919527894007962) (lf 3219847))) (node (node (node (lf 7379382255801213173892) (lf 1089543) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560118009301034107016) (lf 5033730115) (lf 128108608643239)) (node (node (lf 99516071190675) (lf 12482723857) (lf 99516071190675) (lf 99516071190675)) (lf 16174686383) (lf 8560226109437932765320) (lf 1135039063399415980)) (node (node (lf 2214830107) (lf 136351925076026) (lf 2214830107) (lf 2214830107)) (lf 105015642742935) (lf 5436465225) (lf 16980582645)) (node (lf 29139809902627) (lf 68723570810925) (lf 139103053766813) (lf 3244303))) (node (node (node (lf 647199) (lf 14630469637) (lf 647199) (lf 647199)) (lf 1053944578930204834) (lf 5167947843) (lf 136904835915977)) (node (node (lf 100615582834835) (lf 17046683665) (lf 100615582834835) (lf 100615582834835)) (lf 12282405043) (lf 129207314800843) (lf 69826438291503)) (node (node (lf 12684861589) (lf 128658296356966) (lf 12684861589) (lf 12684861589)) (lf 66524279021593) (lf 6241689621) (lf 68726725247036)) (node (lf 810742502202318980) (lf 16980091053) (lf 6376087583) (lf 3211553)))) (node (node (node (node (lf 1597587) (lf 3309885) (lf 1597587) (lf 1597587)) (lf 127005875298467) (lf 17114325175) (lf 811043)) (node (node (lf 1712273) (lf 12080021511) (lf 1712273) (lf 1712273)) (lf 3288719399) (lf 113812943986883) (lf 131407411765419)) (node (node (lf 119309428007061) (lf 131952670539816) (lf 119309428007061) (lf 119309428007061)) (lf 270246767524986900) (lf 15906513101) (lf 8855513644349823500462)) (node (lf 14966579355) (lf 136901614182553) (lf 50583642390554) (lf 2089213))) (node (node (node (lf 581639) (lf 3318163) (lf 581639) (lf 581639)) (lf 128104447402149) (lf 1564849) (lf 7248560196)) (node (node (lf 7748434236364146507923) (lf 16643981319) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452263) (lf 119311039013063) (lf 7584194605)) (node (node (lf 120407060603027) (lf 119858981978166) (lf 120407060603027) (lf 120407060603027)) (lf 34638307680295) (lf 14027448523) (lf 16175177905)) (node (lf 3422871587) (lf 102816351084699) (lf 6241869853) (lf 3350935))) (node (node (node (lf 630829) (lf 1187973) (lf 630829) (lf 630829)) (lf 10994736881380318609451) (lf 6644392003) (lf 131407143526599)) (node (node (lf 810733704834072708) (lf 14630469649) (lf 810733704834072708) (lf 810733704834072708)) (lf 16174686377) (lf 1663051) (lf 1957999)) (node (node (lf 2214830101) (lf 126457259802696) (lf 2214830101) (lf 2214830101)) (lf 855785096552431766) (lf 7583965261) (lf 2039929)) (node (lf 29140078370853) (lf 12685107381) (lf 138553297830044) (lf 3178773))) (node (node (node (lf 1695889) (lf 15704342533) (lf 1695889) (lf 1695889)) (lf 3288703013) (lf 598085) (lf 136905372803241)) (node (node (lf 819738705199775878) (lf 100065759117336) (lf 819738705199775878) (lf 819738705199775878)) (lf 12550856883) (lf 1679437) (lf 132507192090855)) (node (node (lf 1302559) (lf 139653412798566) (lf 1302559) (lf 1302559)) (lf 101717107974297) (lf 6174572564) (lf 16980484317)) (node (lf 56628003282983) (lf 1564735) (lf 140202699612367) (lf 3178789)))) (node (node (node (node (lf 73733) (lf 3162439) (lf 73733) (lf 73733)) (lf 8486322024707362447494) (lf 140200551866551) (lf 7181459523)) (node (node (lf 3422724115) (lf 12482723847) (lf 3422724115) (lf 3422724115)) (lf 4228243499) (lf 927851487757353094) (lf 1071986469458493610)) (node (node (lf 7969822186296669536392) (lf 100067638165556) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716973740197) (lf 8707854109071898132676) (lf 62129856946257)) (node (lf 8191210140627843104918) (lf 33539064487963) (lf 121510733373595) (lf 16980582641))) (node (node (node (lf 1630343) (lf 3244399) (lf 1630343) (lf 1630343)) (lf 97318121808009) (lf 1548465) (lf 1892455)) (node (node (lf 1946329107) (lf 17046683655) (lf 1946329107) (lf 1946329107)) (lf 62125695688745) (lf 119310502125705) (lf 8389500973)) (node (node (lf 120409073901723) (lf 136351656640566) (lf 120409073901723) (lf 120409073901723)) (lf 279253966913945638) (lf 13893198023) (lf 802866)) (node (lf 15235063971) (lf 846779546229620890) (lf 761933) (lf 3178765))) (node (node (node (lf 1679505) (lf 11275378728) (lf 1679505) (lf 1679505)) (lf 129204227498147) (lf 15235326147) (lf 1071984270166999206)) (node (node (lf 30238650343447) (lf 15704342545) (lf 30238650343447) (lf 30238650343447)) (lf 3959857203) (lf 113813212455107) (lf 62129856897103)) (node (node (lf 6241361941) (lf 138551887888456) (lf 6241361941) (lf 6241361941)) (lf 31339772813337) (lf 132505178595529) (lf 16711884985)) (node (lf 88253503491431971867082756) (lf 103916399665325) (lf 8523604059) (lf 3162391))) (node (node (node (lf 1433759) (lf 16643981317) (lf 1433759) (lf 1433759)) (lf 7315234853) (lf 109964384813188) (lf 1117024664621465768)) (node (node (lf 18143619768329) (lf 126454038577176) (lf 18143619768329) (lf 18143619768329)) (lf 12550824083) (lf 5436448837) (lf 140203907735783)) (node (node (lf 2080595991) (lf 139653681234026) (lf 2080595991) (lf 2080595991)) (lf 16711622839) (lf 770070) (lf 69826438225983)) (node (lf 56628540203047) (lf 69823216705583) (lf 139652943790238) (lf 3309863))))) (node (node (node (node (node (lf 1204357) (lf 3211569) (lf 1204357) (lf 1204357)) (lf 100616656707747) (lf 11732696719070832476190) (lf 6308986912)) (node (node (lf 139273) (lf 17046741118) (lf 139273) (lf 139273)) (lf 15906218155) (lf 56629748359235) (lf 495455339820105770)) (node (node (lf 88520954929301) (lf 139648178307096) (lf 88520954929301) (lf 88520954929301)) (lf 33538661834789) (lf 7315628109) (lf 140203773485287)) (node (node (lf 6375858207) (lf 139654620758136) (lf 6375858207) (lf 6375858207)) (lf 12416622745) (lf 14564262040) (lf 17114718431))) (node (node (node (lf 1220741) (lf 3195211) (lf 1220741) (lf 1220741)) (lf 252227970163589156) (lf 9371806279240076607646) (lf 15772442819)) (node (node (lf 10403094675) (lf 14630838362) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 43985364631620) (lf 68727060930667)) (node (node (lf 50031738724379) (lf 128654940913716) (lf 50031738724379) (lf 50031738724379)) (lf 9002857885867424759972) (lf 7449747535) (lf 508967238280806448)) (node (lf 10805829789) (lf 105016045559979) (lf 999920078253867162) (lf 3162371))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560081976655523119240) (lf 855787295642878112) (lf 56631426072614)) (node (node (lf 3557007381) (lf 12080021521) (lf 3557007381) (lf 3557007381)) (lf 11879702701) (lf 128107668971721) (lf 139104127639757)) (node (node (lf 981886983818403986) (lf 126456320278586) (lf 981886983818403986) (lf 981886983818403986)) (lf 101717107859607) (lf 16040845519) (lf 1859763)) (node (lf 15235113123) (lf 68723570860085) (lf 8389369933) (lf 3326221))) (node (node (node (lf 1679517) (lf 12482723845) (lf 1679517) (lf 1679517)) (lf 129205167022243) (lf 1613893) (lf 136905372803303)) (node (node (lf 3691241495) (lf 16644186232) (lf 3691241495) (lf 3691241495)) (lf 3691405331) (lf 129207314784459) (lf 69826438324303)) (node (node (lf 14832345243) (lf 136354072559706) (lf 14832345243) (lf 14832345243)) (lf 31339638497305) (lf 1080978823225868432) (lf 8389492796)) (node (lf 774711505958748292) (lf 12685058221) (lf 8523603999) (lf 3244315)))) (node (node (node (node (lf 1335431) (lf 3309881) (lf 1335431) (lf 1335431)) (lf 127005875314855) (lf 17114325179) (lf 843875)) (node (node (lf 1187977) (lf 10201653272) (lf 1187977) (lf 1187977)) (lf 15906349229) (lf 6912794691) (lf 130307900334283)) (node (node (lf 119307817394327) (lf 119858042454056) (lf 119307817394327) (lf 119307817394327)) (lf 33538930286613) (lf 15906480331) (lf 140203773485231)) (node (lf 14966595743) (lf 12416524441) (lf 51683221266506) (lf 140203706269886))) (node (node (node (lf 73735) (lf 3178833) (lf 73735) (lf 73735)) (lf 97318121824421) (lf 1564861) (lf 7315677221)) (node (node (lf 14161207443) (lf 15704580202) (lf 14161207443) (lf 14161207443)) (lf 12819226795) (lf 119310502125765) (lf 68726792478765)) (node (node (lf 102815008792731) (lf 139650057355316) (lf 102815008792731) (lf 102815008792731)) (lf 9002857885867424645268) (lf 6375989319) (lf 16175194345)) (node (lf 1335331) (lf 103916399583387) (lf 1810525) (lf 3227907))) (node (node (node (lf 7379454313395251101828) (lf 1106053) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1400875) (lf 6644342851) (lf 131407277777095)) (node (node (lf 99516339626131) (lf 12483436602) (lf 99516339626131) (lf 99516339626131)) (lf 11879686313) (lf 8560262138234951729288) (lf 1080994218401956012)) (node (node (lf 1946378261) (lf 138550948364346) (lf 1946378261) (lf 1946378261)) (lf 855785096552530086) (lf 7583965263) (lf 16712114357)) (node (lf 2751766563) (lf 68723570810909) (lf 138553297944780) (lf 3260687))) (node (node (node (lf 9961593105864873607174) (lf 14630821978) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1417261) (lf 565315) (lf 136904835915945)) (node (node (lf 100615985504407) (lf 17046839422) (lf 100615985504407) (lf 100615985504407)) (lf 12550840499) (lf 129207314768067) (lf 110620845065368920025317422)) (node (node (lf 14832345237) (lf 131956831289446) (lf 14832345237) (lf 14832345237)) (lf 11511025036863824265240) (lf 753732) (lf 68726725247036)) (node (lf 1368103) (lf 16980091037) (lf 69825364451407) (lf 3244321)))) (node (node (node (node (lf 1597603) (lf 3277119) (lf 1597603) (lf 1597603)) (lf 127005875364007) (lf 17114325167) (lf 7181492323)) (node (node (lf 1204243) (lf 12080701492) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 127007083520195) (lf 129207851638955)) (node (node (lf 6789122479188201341064) (lf 136350717116456) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 252230719546621972) (lf 14832738501) (lf 9372026984762365821102)) (node (lf 12819095703) (lf 1531963) (lf 51683154018330) (lf 17114800369))) (node (node (node (lf 1122439) (lf 3195245) (lf 1122439) (lf 1122439)) (lf 128104984289447) (lf 1564833) (lf 7248560164)) (node (node (lf 1220629) (lf 16644104312) (lf 1220629) (lf 1220629)) (lf 16040583343) (lf 128107132035271) (lf 68727060930637)) (node (node (lf 120409073885339) (lf 126456051843126) (lf 120409073885339) (lf 120409073885339)) (lf 34638307680279) (lf 14027448519) (lf 16175145137)) (node (lf 3615787041520735256611) (lf 855787295844221098) (lf 6241869901) (lf 3178761))) (node (node (node (lf 9887797121271134814212) (lf 10200743941) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 102816082665643) (lf 441393450110713923) (lf 127008828350631)) (node (node (lf 1237015) (lf 14630920282) (lf 1237015) (lf 1237015)) (lf 8855234388183685070992) (lf 12175256455500821782594) (lf 62129856929895)) (node (node (lf 4093911069) (lf 128656283091016) (lf 4093911069) (lf 4093911069)) (lf 855784546461073558) (lf 7583965257) (lf 16712114409)) (node (lf 3020234789) (lf 12685107373) (lf 1826911) (lf 3195157))) (node (node (node (lf 1302663) (lf 15704563818) (lf 1302663) (lf 1302663)) (lf 4094042157) (lf 630853) (lf 132506789159081)) (node (node (lf 819742003734659206) (lf 102264782405656) (lf 819742003734659206) (lf 819742003734659206)) (lf 12282388643) (lf 5167996997) (lf 140203907735787)) (node (node (lf 2214846487) (lf 131957099724906) (lf 2214846487) (lf 2214846487)) (lf 136901614297269) (lf 6174572564) (lf 139104127525053)) (node (lf 56628540153895) (lf 34638576148527) (lf 140202699612319) (lf 3195173)))) (node (node (node (node (lf 172037) (lf 3211591) (lf 172037) (lf 172037)) (lf 8486322024707295297670) (lf 140200551866543) (lf 7181459491)) (node (node (lf 1812127763) (lf 12483354682) (lf 1812127763) (lf 1812127763)) (lf 4228243495) (lf 1035941177349128326) (lf 1062978719843958954)) (node (node (lf 7969822190145161576584) (lf 102266661453876) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 99517816152213) (lf 1695823) (lf 62129856946225)) (node (lf 1318945) (lf 279256166205636650) (lf 122610245066907) (lf 2072825))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (lf 128104984289445) (lf 1548449) (lf 61029808365639)) (node (node (lf 3556941843) (lf 17046757502) (lf 3556941843) (lf 3556941843)) (lf 62125695672361) (lf 119311039013061) (lf 110016824881924623630434348)) (node (node (lf 120409073868947) (lf 138550679928886) (lf 120409073868947) (lf 120409073868947)) (lf 279253966913945622) (lf 14966972619) (lf 2007267)) (node (lf 11476983971) (lf 855786745484361882) (lf 1024093) (lf 3195149))) (node (node (node (lf 1286277) (lf 12080021509) (lf 1286277) (lf 1286277)) (lf 129205167038635) (lf 13624729795) (lf 8781695141208057757862)) (node (node (lf 2080579607) (lf 15704662122) (lf 2080579607) (lf 2080579607)) (lf 3557187619) (lf 120410416455883) (lf 62129856897071)) (node (node (lf 6241624093) (lf 139651399532616) (lf 6241624093) (lf 6241624093)) (lf 66524279136309) (lf 132505178579145) (lf 1121530463204868280)) (node (lf 95119098552483) (lf 103916399665309) (lf 778319) (lf 3227927))) (node (node (node (lf 1695903) (lf 16644087928) (lf 1695903) (lf 1695903)) (lf 7315365933) (lf 112163408068740) (lf 1117020816129196200)) (node (node (lf 18143619751945) (lf 128653061865496) (lf 18143619751945) (lf 18143619751945)) (lf 6863008549520194945170) (lf 6241787981) (lf 132507192058063)) (node (node (lf 4228112411) (lf 136355548954736) (lf 4228112411) (lf 4228112411)) (lf 101717107875993) (lf 573462) (lf 8523726942)) (node (lf 88858040197222780681601030) (lf 69823216705567) (lf 139652943691934) (lf 3162411))))) (node (node (node (node (node (lf 1335429) (lf 3309873) (lf 1335429) (lf 1335429)) (lf 127004935774371) (lf 12819325111) (lf 6308888608)) (node (node (lf 270353) (lf 1187847) (lf 270353) (lf 270353)) (lf 11879686309) (lf 5302198343) (lf 495454789460115498)) (node (node (lf 101715094462613) (lf 98967321215016) (lf 101715094462613) (lf 101715094462613)) (lf 33538661834773) (lf 14027432139) (lf 131407411994831)) (node (node (lf 10805829787) (lf 139654889193596) (lf 10805829787) (lf 10805829787)) (lf 16711622837) (lf 16644776088) (lf 17114718399))) (node (node (node (lf 1351813) (lf 3244363) (lf 1351813) (lf 1351813)) (lf 252224121671548936) (lf 12819341497) (lf 15772442787)) (node (node (lf 12013707411) (lf 15435874311) (lf 12013707411) (lf 12013707411)) (lf 12819243183) (lf 40136872591368) (lf 8389501035)) (node (node (lf 50031738707987) (lf 131953475846196) (lf 50031738707987) (lf 50031738707987)) (lf 9002857885867424759956) (lf 5302214727) (lf 62129789599792)) (node (lf 10805829785) (lf 105016045559963) (lf 999920078253801626) (lf 3187075))) (node (node (node (lf 110512261243017) (lf 3219847) (lf 110512261243017) (lf 110512261243017)) (lf 8560118005452542083208) (lf 1597507) (lf 60480052314150)) (node (node (lf 83417800140907063963435012) (lf 12080783412) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879702697) (lf 8560262142083443769540) (lf 139104127639725)) (node (node (lf 981886983952621714) (lf 128655343566906) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015642841239) (lf 8781650092566125297862) (lf 1728691)) (node (lf 8338730055520019054755) (lf 68723570860077) (lf 8389369885) (lf 3162383))) (node (node (node (lf 1679533) (lf 12483338298) (lf 1679533) (lf 1679533)) (lf 837765199746654370) (lf 4899512387) (lf 132506789404873)) (node (node (lf 84022336846697872777953286) (lf 16912449553) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959840803) (lf 120410416439491) (lf 69826438324271)) (node (node (lf 10805813397) (lf 138553095848026) (lf 10805813397) (lf 10805813397)) (lf 66524279119913) (lf 14698569923) (lf 8389361724)) (node (lf 810740302977712260) (lf 12685058205) (lf 6376087631) (lf 3277083)))) (node (node (node (node (lf 1597575) (lf 3178813) (lf 1597575) (lf 1597575)) (lf 100617059360931) (lf 12819292335) (lf 876643)) (node (node (lf 1319057) (lf 11274616839) (lf 1319057) (lf 1319057)) (lf 8707709976289488486564) (lf 6912860231) (lf 130307900334251)) (node (node (lf 88520954912905) (lf 126455112319016) (lf 88520954912905) (lf 88520954912905)) (lf 31339638464533) (lf 14027432133) (lf 140203773452495)) (node (lf 10671579287) (lf 16711622825) (lf 51683221266458) (lf 17114833145))) (node (node (node (lf 188423) (lf 3211601) (lf 188423) (lf 188423)) (lf 101716168335525) (lf 1564857) (lf 6644342821)) (node (node (lf 12013756563) (lf 16107044871) (lf 12013756563) (lf 12013756563)) (lf 16040452267) (lf 128106595147973) (lf 8389533805)) (node (node (lf 120407194837147) (lf 102266795671606) (lf 120407194837147) (lf 120407194837147)) (lf 1499191) (lf 7449731143) (lf 16175177961)) (node (lf 2617548835) (lf 105015911276699) (lf 761947) (lf 3260675))) (node (node (node (lf 237585) (lf 1187845) (lf 237585) (lf 237585)) (lf 58827831877675) (lf 5033746499) (lf 131407277777063)) (node (node (lf 99516339658901) (lf 13422362641) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833321) (lf 8560262142083443769480) (lf 1135037413930401964)) (node (node (lf 4093878299) (lf 139650460008506) (lf 4093878299) (lf 4093878299)) (lf 855785096552530070) (lf 5436448841) (lf 16980549813)) (node (lf 3020202019) (lf 11658617006051033448476) (lf 121510666272924) (lf 3293455))) (node (node (node (lf 1302673) (lf 15435874309) (lf 1302673) (lf 1302673)) (lf 3020251173) (lf 5167980613) (lf 128108608430249)) (node (node (lf 100615985488019) (lf 92369177608216) (lf 100615985488019) (lf 100615985488019)) (lf 12148170915) (lf 981897982156300482) (lf 110621361578709332567638062)) (node (node (lf 14832607389) (lf 136354877866086) (lf 14832607389) (lf 14832607389)) (lf 12416639157) (lf 753684) (lf 16980549869)) (node (lf 56627600613411) (lf 139100905971885) (lf 8523604047) (lf 3277089)))) (node (node (node (node (lf 873787397950718084) (lf 3309887) (lf 873787397950718084) (lf 873787397950718084)) (lf 6715398561535624495238) (lf 17114325151) (lf 6913024067)) (node (node (lf 1543675923) (lf 12214255623) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 127007486189767) (lf 1071986469458690250)) (node (node (lf 7969714099905612644488) (lf 138549740404776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 270245118056103956) (lf 15906480325) (lf 9372026984762097385646)) (node (lf 14966579351) (lf 34638710399027) (lf 121510733439179) (lf 2089209))) (node (node (node (lf 1237127) (lf 3342701) (lf 1237127) (lf 1237127)) (lf 128105521160359) (lf 1548473) (lf 6577225764)) (node (node (lf 29138736029715) (lf 16912449543) (lf 29138736029715) (lf 29138736029715)) (lf 8781505959783715651750) (lf 114912455614601) (lf 68727060930605)) (node (node (lf 102815008776339) (lf 128655075131446) (lf 102815008776339) (lf 102815008776339)) (lf 30239992635415) (lf 14966989007) (lf 8892402629997261095088)) (node (lf 11208532131) (lf 855787295844221082) (lf 8389369947) (lf 3211529))) (node (node (node (lf 1286289) (lf 10201636888) (lf 1286289) (lf 1286289)) (lf 129204361732267) (lf 13356277955) (lf 131407143297191)) (node (node (lf 30238247673875) (lf 15435874321) (lf 30238247673875) (lf 30238247673875)) (lf 1466419) (lf 12175328513094859710530) (lf 69826572574827)) (node (node (lf 6241394717) (lf 131954818023496) (lf 6241394717) (lf 6241394717)) (lf 1515577) (lf 101553901283135817486237712) (lf 16712016089)) (node (lf 3557105701) (lf 12685107357) (lf 778331) (lf 3227925))) (node (node (node (lf 1433735) (lf 16107044869) (lf 1433735) (lf 1433735)) (lf 7315267629) (lf 112713432342723) (lf 136904835670185)) (node (node (lf 1253401) (lf 109961363914776) (lf 1253401) (lf 1253401)) (lf 12282388627) (lf 6241755211) (lf 132507192090831)) (node (node (lf 4228128799) (lf 136355146301546) (lf 4228128799) (lf 4228128799)) (lf 12416639145) (lf 6375923735) (lf 1139544861982818492)) (node (lf 56628003266595) (lf 34638576148511) (lf 139652943790286) (lf 3227941)))) (node (node (node (node (lf 303109) (lf 3227975) (lf 303109) (lf 303109)) (lf 1384489) (lf 140200551866527) (lf 15772475619)) (node (node (lf 3422740499) (lf 13422362631) (lf 3422740499) (lf 3422740499)) (lf 7449468967) (lf 1646665) (lf 1071985919098699946)) (node (node (lf 7969822190145161560200) (lf 109963242962996) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103915996881045) (lf 5436465227) (lf 62129722499121)) (node (lf 2214846489) (lf 279256166205636634) (lf 122610245001371) (lf 2072817))) (node (node (node (lf 40134926082057) (lf 3309935) (lf 40134926082057) (lf 40134926082057)) (lf 128104447385737) (lf 1515697) (lf 61029808136231)) (node (node (lf 29139004497941) (lf 10201735192) (lf 29139004497941) (lf 29139004497941)) (lf 11215841098488869093392) (lf 128107132035269) (lf 139104396091627)) (node (node (lf 837756402579759250) (lf 139650191573046) (lf 837756402579759250) (lf 837756402579759250)) (lf 252231819058266134) (lf 16040714443) (lf 2007251)) (node (lf 12013854883) (lf 1548349) (lf 761885) (lf 3244301))) (node (node (node (lf 1417349) (lf 12080685108) (lf 1417349) (lf 1417349)) (lf 102816082649251) (lf 14161600707) (lf 1044962122311188646)) (node (node (lf 3691192343) (lf 16107044881) (lf 3691192343) (lf 3691192343)) (lf 3557187603) (lf 129206509478091) (lf 69826572574799)) (node (node (lf 10805813403) (lf 126458467762266) (lf 10805813403) (lf 10805813403)) (lf 31339772715033) (lf 941365585509941392) (lf 2072701)) (node (lf 99517145063587) (lf 139100906021045) (lf 1040479) (lf 3277079))) (node (node (node (lf 1695919) (lf 16912449541) (lf 1695919) (lf 1695919)) (lf 11879686315) (lf 112163609419908) (lf 1117024664621220008)) (node (node (lf 252219172996694036) (lf 131951596797976) (lf 252219172996694036) (lf 252219172996694036)) (lf 1482805) (lf 7315529805) (lf 132507192058031)) (node (node (lf 6375596059) (lf 138554572243056) (lf 6375596059) (lf 6375596059)) (lf 136901614297257) (lf 6308806678) (lf 8523726910)) (node (lf 88859811084653856798556166) (lf 69823216672815) (lf 6376104017) (lf 3195179))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x262609f800500d1 0x197a4c5c1df0651 0x116434b498d841a 0x1f24036498f88b6) (w 0x1ea442387c89323 0x7ec4c9c00300da 0x139c231499583f2 0x26661fc877e932f)) (q (w 0xeda4c6c7451319 0x168a4cdc2ed07a6 0x1a24cec4eb0be6 0x19024cfc6c70d8a) (w 0x211441649a18916 0x21143dd49a38f8e 0xc4d2c0550f4a 0x1894276869c934f))) (q (q (w 0x26ae3d280029353 0x190a4d6c7a7017a 0x1eac3de49af8daa 0x1f244d9c0551363) (w 0x26de15881c6936b 0x1a7c146850d00d1 0xbec00b49b98d32 0xf8c4cf49bb85f2)) (q (w 0x26fe2e48068937b 0x27062b48567002d 0x269600181d91349 0x1d224e1c7a90005) (w 0x7d419d49c58c3e 0x272606f833c938f 0xeda4e5c46d0c65 0x4f42d249cd8816)))) (q (q (q (w 0xedc0cc85a4939f 0x274e05a856e93a3 0x275607280e31329 0x275e3a383ab0b49) (w 0xd541a6838101e1 0x276e28685a893b3 0x1a1a4eec1ed038d 0x188c00b49df8c1e)) (q (w 0x278e15a808093c3 0x279630786a70d05 0x1a7a4f3c74d0e91 0x19b432f49e98de6) (w 0x1a8c34249eb840e 0x99434f49ed8c1e 0x1c442a1808093df 0x278e2a189e293e3))) (q (q (w 0x1eac3d486110005 0x27d6306863493e7 0xc424fbc4730c6d 0xd424fcc2db078a) (w 0x15e24fdc2eb06ea 0x207a4fec5e7091e 0x28063e589ff9086 0x123c2bc85310c81)) (q (w 0x7c00e83149407 0x1982503c2db140b 0x1cea504c6670df6 0x210c3fc4a0b85ae) (w 0xbdc17a80168ff3 0x283e3068636941b 0x1d9a508c4890c81 0x1b643bf4a138b62))))) (q (q (q (q (w 0x1d341c5875c942b 0xbac1b88350942f 0x286e1f580689433 0x2876175836f069d) (w 0x266a50fc5db0f01 0x17543c04a21881a 0x8400e85709447 0xbac1ba834e944b)) (q (w 0x28a6179834e944f 0x1df2515c3df076d 0x14bc3be4a2d8dbe 0xfcc3c04a2f8af2) (w 0x28ce1ec83b69463 0x27d251ac5df0f01 0xbcc5194a378d5e 0x1f8e42387e29467))) (q (q (w 0x1dfa51cc2ed076d 0x1f8251dc7810a62 0x14943be47e1908a 0x28fe2f18607147b) (w 0x202520c4810c81 0x83450c4a438562 0x291e106865a948b 0x190a514c4071451)) (q (w 0x342524c60d0db2 0x292e192832907ce 0x1902526c60d0c89 0x294636c8a4f8c1a) (w 0x283a529c4131439 0x21bc52ac021003e 0x2966374877c94af 0x181a52dc13d0779)))) (q (q (q (w 0x12aa52ec5550baa 0xb6418a4a5f8aaa 0x298e357876294c3 0x28d2532c7450d31) (w 0x29a650e8a6787e6 0x181a535c5d70b1d 0x1ecc3e84a6d8aaa 0xb4c22247b380da)) (q (w 0xf4c19247d18706 0xb1c2224a6f85da 0x28f62918a3c94e3 0x29ce00f801d14c1) (w 0x268253ac6af0ec9 0x20f440a4a778c2a 0x1b420188158f9a 0x29ee30f865894f3))) (q (q (w 0x28d253ec6a710e5 0x175c3024a7f87f2 0x2a0e0f686629503 0x1dfa542c6d30ef9) (w 0x2a1e24c86630da6 0x29ca544c74f0eed 0xbac1a84a7386ba 0x2a3624b86589517)) (q (w 0x26fa547c3e9064d 0x145423e49bf8b96 0x2a4e1bb834c9523 0x92250dc3ed1435) (w 0xca254ac377041a 0x11f254bc1b7068a 0x208a54cc4590a12 0x20cc41f4823908a)))))) (q (q (q (q (q (w 0x20fe03686ed0f9e 0x234454dc4730c65 0x2a7e3528762953b 0x15e2550c6a70ec5) (w 0x1e9c4d54aa38916 0x2a961f983b49357 0x1d8a553c5a311a9 0x2aae3538aa98b7a)) (q (w 0x15ba556c8e911ba 0x160445f8aaf8186 0x2ace55088dc9563 0x134c2ea85db154d) (w 0x1a8c36b86830efa 0x1e4c3cf88ed11c2 0x2a9e307873f0ee2 0x2ab255ac2db0e75))) (q (q (w 0x1cea553c8dd154e 0x2ade16d8aad8c1e 0x169255cc7bb00a9 0x7b43214abb8baa) (w 0x265255ec2450da6 0x213c04180d701b6 0x122c3224abf910e 0x2b0e23988d09583)) (q (w 0xc4a562c0c30ae1 0x1e6447640bf817e 0x9040f686430dc6 0xe0c3078091011a) (w 0x13e426a4ac791ba 0x1cea27cc6870d0a 0x1ea4001868785be 0x61403687c90f56)))) (q (q (q (w 0x12243be877f053a 0x91433a88d1090a 0x20c321864103da 0x221c4278091011a) (w 0x7443cc88ed0dc6 0x23743078ac7118e 0xb6419e44898392 0x20c40282be8f93)) (q (w 0x5742b74ac78526 0x15416f80bb0626 0x1eac3d487bd0006 0x13ec1208357158e) (w 0x1c8439181ed0892 0x23404186430c82 0x87c443884f0122 0x11405c81008f7b))) (q (q (w 0x2afc3d287b70006 0x22fc46487a70f56 0xe241b887f30fea 0x1ef41ab88c703b6) (w 0x128429082730482 0x1c8c0f681af0892 0x18cc32186410e42 0x213c048808d0106)) (q (w 0x1b5410f81c9110e 0x183c24488e10d46 0x1b3c39b448991ba 0x16c02c86fb0f22) (w 0x15f2367c0930122 0x12042be47bd81be 0x162433784cb0fe7 0x1d4c049808d01ee))))) (q (q (q (q (w 0xfcc16b8342957f 0x192c4e0878d0e92 0x90412582070c9e 0x244046888b10a6) (w 0xcfc16c88c68c97 0x235432583570712 0x17542ef85d711da 0x192e55f88bf0af6)) (q (w 0x234125866f0b05 0x26d40364abf8122 0x1eac23689c2936b 0x1d4c1c68abe8f57) (w 0x119432580df117e 0xe342c4464b8392 0x7b412282410cde 0x724048808d0c96))) (q (q (w 0x1ea22c4c75311b2 0xddc120464b908e 0x2342c488c9041a 0x23640e48aa70122) (w 0x1a8c31945898912 0x1e7c47447a98c1e 0x183c31986a71387 0x162446e87a911c2)) (q (w 0x19b41c7824a8b13 0x122446c858911ca 0x12260e48091011a 0x23342c4c2e10e75) (w 0x3044d34abf87be 0x221c42780830172 0x2b26172873a958f 0x282c19483751192)))) (q (q (q (w 0x1e94001809501a2 0x16fc02a87bb0f4e 0x11d42368ac70ade 0x11cc4688581117e) (w 0x213c041805710a6 0x23743078aa7110e 0x231c0e681d50392 0x2b1e24488c303ae)) (q (w 0xca2565c6a70ec9 0x183c5058571016a 0x1d6c55388dd159b 0x75c46381c9158e) (w 0x18ca3adc4891186 0x1aa630786a908ea 0x2b1e17782f1002d 0x1dda567c3e90655))) (q (q (w 0x2322568c6a10b5a 0x44c1b9832b157e 0x2b4e174873a957f 0x11b41ef8003119a) (w 0x1e9455f8acd064a 0x23a402a87bb0f4e 0x213c04185bd0b7e 0x1e963078a0b110e)) (q (w 0x2afc1df876911d1 0x18c405a83290656 0x161c3d2856d0ade 0x1aa43078a0b0392) (w 0x7340eb88c70eb6 0x2a9c24488c303aa 0xfa4463448991ba 0x1da6353876a8eb7))))))) (q (q (q (q (q (q (w 0x18ca3d2c5d50b45 0x1b8c32147a788e2 0x2a9e1ec88cc8f77 0x1c8255fc5550e51) (w 0x11cc52f4acd8aaa 0x2b562ef877c94bf 0x1e844704ad78dae 0x2b6e2de856e95b3)) (q (w 0x16aa56ec6e30c81 0x183c31a4adf89e2 0x2b8e36b877c95c3 0x198a572c2130cbd) (w 0x1e5c4764ae78426 0x183c244863495d3 0x1a9c3cd88e895d7 0x2bbe2b4813e95db))) (q (q (w 0x1d22578c6d30c81 0x175c3014af38376 0x2bde239856c95eb 0x2bb431a4af991a2) (w 0x183c2ef8ae311c2 0x2bb647688dd0912 0x2bb257dc5ad15ed 0x37c2bd4afd8f2a)) (q (w 0x2c060eb831495ff 0xc62581c1d7141d 0xefc3b34b0583ae 0x17f43c985d2960f) (w 0x1cc037805b00ae 0x2b0e2648ac29613 0x222c429862113c1 0x127423e84ca93c3)))) (q (q (q (w 0x1cc445805b10a6 0x132a585c093011a 0x18a2586c46108b6 0x190a587c0110026) (w 0x1a5a588c60d03f2 0x15543014b138c3e 0x2c5e0fa8642962b 0x30c18a4b198c1a)) (q (w 0x2806500806c9637 0x1a5a58ec6a10c65 0x11942644b1f950a 0x2c8e0eb89f49643) (w 0x2bc2592cb0f0e91 0xbcc1da4af18902 0x27be31389ee964f 0x1df2594c4071199))) (q (q (w 0xf143b34b2b8db2 0x2cbe38b8696965b 0x15fa598c0d50af5 0x18ca599c48101aa) (w 0xecc2d54b358d5e 0xece3a384ed1352 0x234259bc6a30c69 0x4f456f4b398992)) (q (w 0x72431b4b3b8026 0x2cfe371877c967b 0x1f3441e87ef0345 0x122c2be4b4180da) (w 0x1f2e3e5806c9687 0x2baa19cc3390c8d 0x2b82575c8dd0d46 0x122c5274b458d46))))) (q (q (q (q (w 0x26ee4dd8266968f 0x2d2624585550949 0x1cea5a5c4810af1 0x16c2e74b4d8c1a) (w 0x2ac1db4b4f80ae 0x2d4e23984a496a3 0x15d25aac38d0889 0x1abc54d4b5788e6)) (q (w 0x4fa5adc60d16b3 0x1bc02b82f305ee 0x214c4458a0c96bb 0x2d7e3c988ec941b) (w 0x15c5b0c0af027d 0x1a541de4b6380de 0x13b40e189ba96cb 0x70e3a486970d32))) (q (q (w 0x16aa4ddc1550c09 0x28365ae8a0d08ba 0x2382367c6cf15d9 0x1e3c3cd88ed15ae) (w 0x16c02b85d295db 0x2bb646e8aed16bb 0x2a6a5b3c2f30e91 0x2dae3078b698d46)) (q (w 0x2bee3358afb11a1 0x2b1e429888b158d 0x24c0468ab109a1 0x11f456388c715f2) (w 0xeca558c85300b6 0x13b42d58b630ee6 0x2c242d687491562 0x2d7457d8aed0c3e)))) (q (q (q (w 0x1dd41dd43b3969e 0x27623bac2650d3a 0x1e0446483f30426 0x1bc47685df14fe) (w 0x16643ba88cd0ad2 0x214c44589c10b2e 0x187c5ae83b30e8e 0x2d743c78aed169e)) (q (w 0xecc3a585d28767 0xd521d9c05700b6 0x183459a477585e6 0x12042458b389383) (w 0x2d724ecc093011a 0x3e42b74ab18f36 0x177c59588e095db 0xecc46c88ed1562))) (q (q (w 0x2ac635986348767 0x2be62aa848b16a5 0xece5ae878f0765 0x276457dc4650ad9) (w 0x2d762ef85791673 0x4fc5b1c41b06a9 0x117446485ab141a 0x3544ea80130ace)) (q (w 0x19142be849d03da 0x276446884c91406 0x15b4232847308da 0x15c445884f00e6) (w 0x24c046808300de 0x2766306863b110e 0x23b2506c0d50af9 0xc424eccb5d13b2)))))) (q (q (q (q (q (w 0x1e7c33d4b5d85b6 0x15bc05a8115071a 0x15ec23280d50996 0x1e4c47685df0ada) (w 0x18ec049808f011a 0x2c244ec85830b0e 0x12045a783b30b5a 0x1f3441e87de96db)) (q (w 0x17843efc06d01ce 0x15e414f89d5012e 0x190450186450afa 0x2db42b6846d0ade) (w 0x18344ec858701ee 0x221c041884f0b5a 0x27665a783b31612 0x1dc434b85970385))) (q (q (w 0x2bac30f87050ee6 0x214c445879111c2 0x70e5a7807100b2 0x207c42187ed0345) (w 0x14840ba81530922 0x15e42bd86030c0a 0x1fb607b88870106 0x45c40fc4811419)) (q (w 0x177c47681c30992 0x23442b780b50fda 0x15b4232847308da 0x24c047808d0b5a) (w 0x177c5af41c391b2 0x234426484810af2 0x70c23284730b0e 0x24c04685ad0ada)))) (q (q (q (w 0x20e20e1c9d90766 0x10343c643b3908a 0x20e622c84f08fdb 0x25aa3e3c8450f8d) (w 0x24ba4ecc60d0c1e 0x2502506c2db05b2 0xe45214b0995ee 0x254623989509487)) (q (w 0x2a6a250c4a10c05 0x3b41a74b4f8c1a 0x1a943904b6d8822 0xd32352c5550daa) (w 0x15e25b7c437085a 0x17743038b718a42 0x14d42a1873696e7 0x188c5724b758936))) (q (q (w 0x2dde2f8878095cb 0x26ec3b34b798802 0x122c2bf49bb8b86 0x19403186cc96f7) (w 0x2dfe109835496fb 0x206a5c0c20d0699 0x2c4592481b908a 0x1b2403386ca8163)) (q (w 0x1b2e1e984448d93 0xef41da81631371 0x2c9630686429373 0x9025c1c3bf0ec9) (w 0x2e1639181c90572 0x2e1e23285490991 0x2e260c3815f0355 0xed25a8c2fb16a1))))) (q (q (q (q (w 0x9941da4b8b85da 0x2e3e2ed877c971b 0x268e2ab89a300d9 0x1b7403688150809) (w 0x1c143c644058db6 0x20562d887628db7 0x2e4602385810239 0xed25c9c74d14dd)) (q (w 0x6f41da4b9584d2 0x11c08a4b97837e 0x2e6e0dc81e89733 0x2e76052816101a5) (w 0xed25cfc0a90e91 0xa4c19d4ba184c6 0x29941da4ba3852a 0x1544d8880494cb))) (q (q (w 0xa5d2c2bf1363 0x17043b1464b8c96 0x2ea62f48578974f 0x1f0e02a88330f85) (w 0xcea5d5c61f0cc5 0x1d9a5d6c2a1053e 0x181a5d7c5c3079a 0xa141344bb18a92)) (q (w 0x1f1e3e3806c9767 0xed25dac15b0ecd 0x1b0c0344bb784ba 0x64c1db4bb98d82) (w 0x2ef634885a89777 0x151a5dfc047023d 0x1c1c34b4bc189d6 0x2f16275861f1787)))) (q (q (q (w 0x168a5e3c5590991 0x11c08e4bc989d6 0x2f361798b809797 0x2f3e0ef81e304d1) (w 0xd040f687f30cc1 0xa454c4bd181be 0x20e628488389533 0x2e225cec0251739)) (q (w 0x9c0f34b89811e 0x79601381e483cf 0x11fa0f4c02703d1 0xa423c447f8052) (w 0x11f6014847c88f3 0x87210cc0390431 0x9c0f5421d8072 0x3d601b80f483d7))) (q (q (w 0x86a10bc039042d 0xdc079421b8072 0x3c601b80f081e7 0x6aa4f1c03b13c5) (w 0xd402541ab811e 0x12601a80488097 0x34a16ac09105a9 0x9406840d3804a)) (q (w 0x1586049856081a3 0x15922afc0930abd 0xd402645658126 0x11ee014847a809b) (w 0x127224dc03b0935 0x24c2b1449d8076 0x2a460148a908ac7 0x2e6a5c9c3871725)))))))) (q (q (q (q (q (q (q (w 0x740634b9b8502 0x11600d8044818f 0x1022abc08b0aad 0x6c02140418036) (w 0x10e31189ea8037 0x802248c0330921 0xc40fe42018062 0x7fe01881fe83fb)) (q (w 0x76a073c02f01cd 0x22415f41db803e 0x68e04381a2857f 0x27a2161c0890585) (w 0x22416049e98c3e 0x27ae01d89f08583 0x2db24f8c2ed1455 0xe4c5c84a2b86f2))) (q (q (w 0x2dfe17a8b7e96db 0x2a5a53bc6d514ed 0x15a459d4a9785ea 0x2c605780b09677) (w 0x26525bac03b16e9 0xbc4ea49958062 0x101636c840493ab 0xa5c8c36317a1)) (q (w 0x1ebc00147ad8f5a 0xe3d880028f5f 0x1523d8c7c100a9 0x1f1402a47bf8f7e) (w 0x1f063e6806c80ab 0x1f6a036c7cf00d9 0x21143fe47c5908a 0x1f3e42387d48f9b)))) (q (q (q (w 0x1ffa3eac8470fe9 0x211c41247db908e 0x1ff642388348feb 0x1f5a3dcc8430f71) (w 0x210c3ee47d79086 0x1fde42187f68fbb 0x1eba3d6c8430f59 0x20f43d847af907a)) (q (w 0x1f0641e87c08f63 0x20a23f8c8330fe1 0x20cc03647ff9066 0xe40c800280db) (w 0x5a02ac81900a9 0x1e400b4037806e 0x2066424801680f3 0x5a015c02b002d))) (q (q (w 0xe400b4035806a 0xee01d80168073 0x5a03ac075002d 0x222400b407780ee) (w 0x20a64458016904b 0x5a419c8a5002d 0x224400b4835913a 0x210e4548016907b)) (q (w 0x5a422c88d002d 0x228400b4847912a 0x222645680169093 0x5a445c8bd002d) (w 0x22e400b488d916a 0x225644c80169123 0x20200bc8b1002d 0x34040400b8016))))) (q (q (q (q (w 0x3e0078080801b 0x112040c84d0101 0xb40204045805a 0x6e016801a8083) (w 0x102022c0850089 0x21400d4041810a 0x12e011804a8037 0x132024c0230091)) (q (w 0x9c5cd404d8046 0x206600c8818909b 0xd2015c84b0055 0x214441240358046) (w 0x20a64298828904b 0x28ca040c8530101 0x21b44194899880e 0x20d643388349067))) (q (q (w 0x210a41ec85b1079 0x215c422484390e2 0x211e42f8846908b 0x2222424c8691091) (w 0x2214445486d90ea 0x222e43e888c9113 0x2252446c8811121 0x21e400b489190c6)) (q (w 0x22560ea89f4802f 0x227634b82850d3d 0x1d72450c4ed08c5 0xa240f248a58cd6) (w 0x27e2454c329064e 0x227436848ad83ae 0xe433148b18d2e 0x9419648b58076)))) (q (q (q (w 0x19409f48b9804e 0xdc01c8352917b 0x16c441949f985fa 0x23e406f89329467) (w 0x136046804c91f3 0xc9c19682ef03c9 0x2f4631086589737 0x1a5a5e9c19701e1)) (q (w 0x17f2397c72d0e5e 0x17da5eac07900ea 0x1d222fbc5fb00fa 0xca22fdc62705de) (w 0x17f25ebc027004a 0x151438b8bd980f6 0x2f761fc878097b7 0x2f7e35786a712e9))) (q (q (w 0x21b45f0c60f0c65 0x2f96353863297c7 0x2f844bd4be793b2 0x2fae0c9813e97d3) (w 0x2f7449c8ae3126d 0x2fbe353897a97db 0x18543dd4be997d2 0x150429e84628f77)) (q (w 0x2fce333865897e3 0x2fd634f889d04cd 0x1a5a5fbc07f0a7a 0x2ee434c4bf99772) (w 0x2f744c24bfb84ca 0x198a5fec93b1296 0xacc0e34bff8422 0xfc1154c01855e)))))) (q (q (q (q (q (w 0x1a9c49b4c0386d6 0xd8c1b088ee980b 0x24241b588f2980f 0x37c2bf4c07980e) (w 0x154c2a689b49813 0x180c0d0819f1817 0x238c4be89010c0a 0x26e2606c87b1166)) (q (w 0x15042674c0f84ca 0x95c34d4c118a6e 0x3056170833a9827 0x305e2ef85d712d1) (w 0x3066483835d1211 0x30641b083671235 0x28fc2dd89b49833 0x1f8c4c84c1b8c0a))) (q (q (w 0x68c0a5858e983b 0x181451e87c10fde 0x15ba60fc5af0c06 0x175c4904c218b5e) (w 0x30961708b4c9847 0x16ec613c4750ad9 0xf044d58ab91853 0x184430980c5017a)) (q (w 0xb6c39d831516ba 0x181c2df81a29857 0x2082616c555162a 0xcc29384910006) (w 0x149e3d887ee8007 0xbd410c4c2f8346 0x30ce1fd87de9863 0xe30686130005)))) (q (q (q (w 0x4a416e87ad0fc9 0x15ec001817b0e76 0x30740944c358af2 0x75c1b38c2a983b) (w 0x2c00688329857 0x163246ac8d5001e 0x181a61ac58f186a 0x124261bc08b010e)) (q (w 0xfec3be852f1402 0x26c41604c398066 0x30ee3a2834e9363 0x30f61fe83fb1369) (w 0x126a61fcaff1271 0x185439d4c418a86 0x31161fc833c9887 0x1eea623c0c31841))) (q (q (w 0x6bc1004c4983ea 0xc42625c22b0452 0x180a626c3c103a6 0x15243014c4f8a9e) (w 0x186e30d873a98a3 0x20de35e8055106d 0x2bda55fc6a1157d 0x16ec6274c538b5e)) (q (w 0x315e1b28b1a98ab 0x313262cc6d91331 0x316e1b38c4d85b6 0x31762df85bb1365) (w 0x196262fc6d71331 0x16d46134c618de6 0x318e29e8838984f 0x2d72632c1d70c71))))) (q (q (q (q (w 0x154c3904c6783ae 0xfc2554c698d62 0x3c005803898d7 0x15ce2d6857298db) (w 0xb6c1e180c50625 0x31c6062856e98df 0x96c34c4c738b7e 0xaec6054c758c4e)) (q (w 0x18e215dc7230e42 0x28f43014c7788e6 0x1fac3e38c5d18f3 0x11a42b64c7b8fd2) (w 0x31f605e856e88d3 0x2ae462e84690f5a 0x31fe3e387cb1322 0x2ae462e84750ae9))) (q (q (w 0x1cea640c7c71322 0xa7c1124c83889a 0x183c4bb4c85852e 0x6c1608222990f) (w 0xe8c2a785530362 0x31740d1812b0c12 0x1fa44018ab90fc6 0x31fc3e389910f6a)) (q (w 0x1e042f285e3190a 0x31346378a050efe 0xb6c18a80c3017a 0x31ec0d18c1a8447) (w 0x306e23985708a9f 0x1f7407380bd0922 0x31ee3d987cb1042 0x1ee40f7801b044d)))) (q (q (q (w 0x2ae43df89ab0f73 0x30ca644c0c5017a 0x6f41334c3387fa 0x323662e8aae9917) (w 0x15ea647c5010ae1 0x324e06a8c918bbe 0xd3a100c6130401 0x184c4f94c959926)) (q (w 0x18dc17387aa93e7 0x15e23d5c9f30e76 0x11a43254c978a5e 0x15bc06080b91572) (w 0x11a63e3899118ba 0x249a64cc60d13ed 0x248a64dc9250dae 0x31e264ec9270db2))) (q (q (w 0x16f45964c798bc6 0x32862f78a58993f 0x4aa517c5ef145d 0xb6c6378313017a) (w 0x319e1b38c669947 0x1812652c1a316e5 0x181a653c18502ee 0x1fac4c88a3d0346)) (q (w 0x31344d989910bc6 0x32ae04e857a9953 0x32b6019802f0afd 0x32a61fd83fd1951) (w 0x68a657c0970af5 0x30bc3034cb18fde 0x178c63c8a3d0b82 0x313a659c9b31322))))))) (q (q (q (q (q (q (w 0x29cc4304c4f8b82 0x32de006888a996b 0x12a265cc00d1079 0x8a265dc54b090e) (w 0x2740954cbd852a 0x16c4596409d82f6 0x3c00688468257 0x157a0bdc8c70016)) (q (w 0x1aec3b24cbf8a0e 0x26cc661c3c71983 0x224c42e83fb1322 0x13fc4da4cc5918a) (w 0x1d8c3018c79078e 0x1e041fd83fd0ece 0x31161708c44998f 0x12a2664c6bb1129))) (q (q (w 0x2642665ca3d0a5e 0xe72666c3fd07f6 0x9c61e3876504e2 0x333e481879f11fd) (w 0x88a668c36718dd 0x26ca111c36703ae 0x1e7c3f588af0aa6 0x181430188b70346)) (q (w 0x316c6688a070a9e 0x1e041fd83fd06ce 0xe84126869899a7 0x5241e1814b133e) (w 0x187c16d86050346 0x1f1c4b7814b8fd2 0x2b8c36f86d912ee 0x2394459879f12fa)))) (q (q (q (w 0xff4669898310fa 0x1df4369878107f6 0x243a66ac5df186e 0x1b6448887c70296) (w 0x1e7c4898ae30dbe 0x1df41fe83fb0da6 0x216c44785df0f02 0x335448b88c11186)) (q (w 0xbc01681008297 0x281c18a81cb08d2 0x30c1b282db18b6 0x22c0438608805b) (w 0xd9416d8b0099ab 0xf0c05f4cd78186 0x31e401640bf85b6 0x72c18a402d99aa))) (q (q (w 0xf0e07b8c0c8397 0x1e7c1e181d318ad 0xff416d802d1306 0x302a016c78107f6) (w 0x31bc18986030782 0xda4061879f1226 0x230442c888f122a 0xff41fd802d122e)) (q (w 0xb6c0a585df0f02 0x30dc656854e805b 0xff41b38c5b140e 0x30e20a5c78107f6) (w 0x15e430384510aaa 0x153e4f9873a8787 0xc5c05e8c330af5 0x264462e83c103a6))))) (q (q (q (q (w 0x238c3cf897d0dbe 0x52c4c1887b1166 0xff45ee82db0b7e 0x52e3be878107f6) (w 0x52a503cc4d18b9 0x9bc1d0414b99ae 0xf0416d8b5d1946 0xff41e1873a981b)) (q (w 0x68c3be86d90f02 0x223c36f87c10fde 0x23043c083fb07fa 0xda460643c38efa) (w 0x26443f18c5d0786 0x16fc3cf89130dbe 0x230442c888f122a 0xff41fd814b122e))) (q (q (w 0xb42ef87810efa 0x1822016c2db0b16 0x1e7c0d189631816 0x33343e08c5d0fde) (w 0x316c668822307f6 0x24344b3896519ae 0x178c43588a311a6 0x334a0a5c5db0bca)) (q (w 0x238c60f4223986e 0xff411189651166 0x32a2111c78107f6 0x228c469896506ce) (w 0x16bc2df85bb10d6 0x88e66b87810446 0x24342d78aaf183d 0xfec11188c1111e)))) (q (q (q (w 0xb40a5878107fa 0x52e3cf8938805b 0x198a111c20f0699 0xfc66543c3842a) (w 0x30360c985a89183 0x165260fc4d70b29 0x163a27bc58f09ee 0x189c3a44125824a)) (q (w 0x55c3034c3385ea 0x149a626c555162a 0x180c0ba81a30aa6 0x16cc09245278c0a) (w 0x15a417b8748824b 0xb664f802c98af 0x328e1bd879d1279 0x16a2606cc0d0b45))) (q (q (w 0x14d42b04ca997d6 0x33345038b14995b 0x281e1b2877d0dbe 0x2292665c4510921) (w 0x3bc1a748a58b02 0x8544468c6d05ee 0x196c24a84970426 0x23a4440866b0cb2)) (q (w 0x256c5038c2c9103 0x25c430f87ef1102 0x1b7c36c89790f82 0xfec49e8ca30da6) (w 0x1df457183f307fa 0x239c45b878117ba 0x177c3d0897f10fe 0x281e0f68a489103)))))) (q (q (q (q (q (w 0x2206016879d1101 0xb4440879d122d 0x30dc5a08606805b 0x30b61e28a749103) (w 0x1c8a605c08b1815 0xb2651c2bd0d6e 0x18344b9402d993e 0x120e241857899a3)) (q (w 0x334e2a985030e41 0x335e30181790c11 0x22ec4418c2b1309 0x1e74016891911d6) (w 0x319a615c02d130e 0x29d44c04c67878a 0xf1463389850f42 0x30ae01689191856))) (q (q (w 0xfec36f81571101 0x1e043be860707fa 0x116428484789103 0x894100863499b3) (w 0x80615e86b303aa 0x336e30c81ef0c85 0x31742b684491871 0x1f2c3fc82010af2)) (q (w 0x1df436c86df199a 0x2314449885d120e 0x177c1fc83fb07fa 0x24b451a879f124e) (w 0x30e2100cc2b1256 0x15ec2bc80e70002 0x1b6436f87cb0fba 0x1e043be83fd07f6)))) (q (q (q (w 0x249c2ef88c51126 0x8041b0836b0f3e 0x24a44958907125a 0x9ec39442019856) (w 0x1b7c61e82bd1806 0x1e043be85bf1102 0x177c2aa8c55162a 0x224c42e879f124e)) (q (w 0x8044948907118a 0x1e74615892b125a 0x8a2100cc2b1256 0x196c0f6857f01f6) (w 0x1b9429789250c3e 0x1d9215ec6d3147e 0x21041e386ed0d5a 0xfec1fe87b3187a))) (q (q (w 0x89c13989b08d5b 0x196c0f6857f01f6 0x14bc15e89250c3e 0x199c3568a3f0dca) (w 0x1b4c1fd87191246 0x224c4dd8cc70b82 0x30f215ec85d118a 0x170415e86e91986)) (q (w 0x224c42e89bb198e 0xbdc51542bd918a 0x85424a88b518da 0x187c32d8bf30426) (w 0x217c28e86e5124a 0x1f7633386d3118e 0xb0402880530d59 0x200c3fc801b1896))))) (q (q (q (q (w 0x1f743e387cb0f6a 0x2314449885d1246 0x246c1fd83fd0e32 0x146478891f07f2) (w 0xb02356c63f0af1 0x1ab4114822704e6 0x1f1c3da88030036 0x224c15e80510dd2)) (q (w 0xfec1fe8719118a 0x330c6594051923e 0x26ec66385c1057b 0x224c42e805106d6) (w 0xfec1fe8929118a 0x3312028c9070efa 0x313c3be83fd1182 0x26ec62782bd1376))) (q (q (w 0x224c42e890700a2 0x177c1fd83fd118a 0x24b43d185df0f02 0x146100875f1856) (w 0x1d9215ec5bd14c5 0x1ade1e386ad8d6e 0x1f764dd8c4f1571 0x298c2e085c31879)) (q (w 0x231436f885d0d6e 0x24b410089271126 0x30ac496877d1856 0x806615892d0f02) (w 0x1d9a111c2f50445 0x1d8a440c5c30792 0x2ae42e0c5c10d6a 0x80235ac6b71102)))) (q (q (q (w 0x1e84615892d0bbe 0x1ac4632420180a2 0x15441848c188ea 0x300e3da801a9363) (w 0x15f2615c6d70efd 0x28261cc033005e 0x49e16d80bd024e 0xfec625c6e10efd)) (q (w 0x22c0448726998b 0x337605a85708113 0x25aa66fc3c10625 0x33863be8ae30db2) (w 0x472671c1d71689 0x14ec24d4ce59662 0x35c3d54ce788ba 0x1eae0618c1a81af))) (q (q (w 0x15ba674c54f1321 0x12442be4ceb8b5a 0x33be061831299db 0x30f2678c5e912cd) (w 0x17b43be4c8f991e 0x33d6379865a99e7 0xda2f6c5ed14b1 0x2fd267bc00d001e)) (q (w 0x18544d74bf58e8a 0x2dc16f8312935f 0x8341bf824699f3 0xcf414e833e99f7) (w 0x33fe0c2899099fb 0x188c4364d018a5a 0xe145374d038c42 0x341e4d98d009a0b))))))))) (q (q (q (q (q (q (q (q (w 0x341a684c6d915a9 0xdd41a64d078066 0x184c16e873a9a17 0x33061e58cc09a1b) (w 0x2692630c61f18c1 0x142c03449a583a2 0x1cfc2d285ab02de 0x344639c83109a1f)) (q (w 0x28e41dd82ad1765 0xedc14183bc9a27 0x345622b849c8507 0xfbe1f783f100d1) (w 0x345e246848f1325 0x185c19f80e30f59 0x7645704d1983ea 0xfa41ec82fc9a37))) (q (q (w 0x45217ec007000a 0x9401181a701da 0x347e29e85a89a3b 0x1d9a690c70717e9) (w 0x298c00b4d238b7a 0x1e7444685bd0f42 0x349600280070012 0x269a693c6af002d)) (q (w 0x34ae23a8d2988da 0x7640e88d2d818a 0x19dc3ae4d2f98fa 0x19ac24d4d318b02) (w 0x133465684d09a67 0x32b6014802300c2 0x223269ac6bf0d2d 0x34244214d378f3a)))) (q (q (q (w 0x34ee33588709a73 0x34f63088613134d 0x20f269ccd39002d 0x199433988431606) (w 0x34fe0048007000a 0x26aa6a0c7931109 0x27da6a1c6110c26 0x212c00c88c11a7a)) (q (w 0x85a69ec1d710a2 0x351632c865f0dfe 0xee26a3c2d30495 0x18d26a4c1990326) (w 0x9c6a34d4b83ae 0x171457b4d478046 0x2b860eb8ae09a9b 0x15d26a7c1771369))) (q (q (w 0x354e18a8d518c62 0x1d8c39d862b0ad9 0x355e2b583149aab 0x15c26accc6503ae) (w 0x357639d8d5b8c5e 0x1a626afc0c3062a 0x353c3024d6184c6 0x643bd82a11376)) (q (w 0x1df43c088511096 0x2eb43bf4d4f98f2 0x26cc4c88d6387fe 0x218c1ae8baf1acb) (w 0x6417682f3108e 0x222c16b88511096 0x2400380051a4a 0x1ae46a785e518f2))))) (q (q (q (q (w 0x16f43b1876704fa 0x2eb26b3c799110a 0x22e43bf886306ae 0x26cc61e899105d6) (w 0x219c1e2888110be 0x31e46a785e51ace 0x1d8c1df827d0d72 0x214442580190ece)) (q (w 0x1e6444282d70e82 0x1e7c4464d4f8b7a 0x1c0028d4f1acf 0x1a441dc4d4f8012) (w 0xfcc1fc85a9106a 0x38c050833d0242 0x1416b87470ad6 0x1ddc3668009000e))) (q (q (w 0x1e8c17e87410b5a 0x17c19787791a4a 0x22e26b4cd4f00c2 0x2e442f8857070a) (w 0x35a44194d6b817a 0x35ac2b8856f0b5e 0x353c3d182fd0e82 0x14692832f0ef2)) (q (w 0x217a6b4c009000e 0x35a41ab835d1172 0x222c3a087a305fa 0x2400380051a4a) (w 0xbf63bc832f1a9e 0x1c0028d4f1a4d 0x60c4c848b98012 0x22e43b14d699366)))) (q (q (q (w 0x35b63c9888c9ad7 0x1417e88851ad6 0x35b26b5c009000e 0x2400380050b7a) (w 0xbf617e88851ad6 0x32ac41985ad1575 0x2f405081270ade 0x94011811b01aa)) (q (w 0x262443382d70e8e 0x211c1b488571a3a 0xd5c692888b05d6 0x1c17e889105e6) (w 0x17c03080050012 0xd4a093c85300ba 0x169255dc209081e 0x16b42d788331a3e))) (q (q (w 0x34744c4874718fa 0xbac423836910ae 0xbcc1ab8d251116 0x2400382fd1122) (w 0x17402f8061000a 0x43455d808110a6 0x215c68e836710b6 0x222c175884706d2)) (q (w 0x1417e88911a4a 0x49c1ab80070012 0x16ac29f878c824f 0x177c0408833110a) (w 0x15ec16385d50bae 0x3541a483470482 0x8c0138127022a 0xd9c42d8747004a)))))) (q (q (q (q (q (w 0xda442b8d1d1312 0x349444582eb108e 0xbf444882f306ae 0x1840028009000e) (w 0x49e429805d00be 0x21b21a3c3c50ec9 0x1a8435186d30d32 0x99c2aa87290e4e)) (q (w 0x19bc15c82c710d2 0x9c10682470482 0xbcc3a2805f0046 0x22441bb8d4f002e) (w 0x14004800705fa 0x31bc66f8c8e8693 0x1df42f180bd18fa 0xd244218a150db2))) (q (q (w 0x212c00c8885005a 0xbcc43382d710a2 0x353c00b82eb108e 0x1c17e8891024e) (w 0x49e3c980050012 0x49c1a4cc9f1119 0xbac179884710ce 0x1c00282fd1122)) (q (w 0x22e455441278012 0xf1616382b685fb 0x28b2429c0df01fd 0xbf444648b98bde) (w 0xbf60048007000a 0x642a749898f26 0x49e09382d71096 0x212c09388b91321)))) (q (q (q (w 0x146a7801710a2 0x2642516c009000e 0x10045164127824e 0x212c0934a2d87fe) (w 0x2624442412790a2 0x5642b74a2d945a 0x221266fc15d191f 0x28b44c48d1d946a)) (q (w 0x347e5d18726945b 0x33ba692c0c319d5 0x1b7c0934d6b86d2 0x2dde1fe8b76824f) (w 0x353c00b8cc5024d 0x2244179886716ee 0x140048007145a 0x28b63378848824f))) (q (q (w 0x49e4c481271109 0x1e4c0938ad51109 0xf4c1da412785fa 0x940138ace85fb) (w 0xf641da4989824e 0xf3a6a7c40d159f 0x5a6b6c7b11022 0x35c64468d6f857a)) (q (w 0x1c00287930f32 0x16f46aa4d738012 0x35de072857a9aeb 0x8c21584270229) (w 0x112c26a4427804a 0x135635c8ba68857 0x219a4c4c74f1311 0x218c6b9888514fe))))) (q (q (q (q (w 0xedc0c780f49af3 0x1406a833d07e6 0x218c1ae82d9024e 0x151a6bdcd7907b2) (w 0x1944434856514ba 0x874275866f0e0e 0x50415582690102 0xcec1f983b7076a)) (q (w 0x9c120824b03da 0x17c02e802300c2 0x35e41ec8863024e 0x1c002879f002e) (w 0x125c26546518012 0x1ca42a485551092 0x187c38386970d42 0x1c0028235043a))) (q (q (w 0xae401480230012 0x21a455f869694bb 0x2afe337861f0e0e 0x177c24689d50af5) (w 0x183436c8a490c82 0x29741238abf1086 0x2040a0851d09d6 0xb1c1db83b504d2)) (q (w 0x69c32882b90862 0x9c6bd8115033a 0x17401280230032 0xb64093885100be) (w 0x35e41ec886306ba 0x1e7c00b8d73110a 0x240038005071a 0xf443d8881080bb)))) (q (q (q (w 0x15c40ae85010863 0x30c4288019155e 0x33bc18a82790ca3 0x29761ae82d90186) (w 0x163c1f98121076d 0x297255fc5db0f02 0x223402e8845072a 0x35e40048007000a)) (q (w 0x2d34421405d90c6 0xf2c35c8d6494bb 0x1d8c5d78b7918f2 0x214442580190ece) (w 0x2214431835d05b2 0x1292677c05d1ae6 0xcf26b2c47109fa 0x1ab206dc40101b6))) (q (q (w 0x16f467746ad8796 0x1d846ac405d80ba 0xd740eb82d90622 0x35ee16c8d5499df) (w 0x35ea6bec0990251 0x14043b14cef99de 0x360635c8c651aff 0x100419e81830f01)) (q (w 0x184c30889ac9b07 0x1f0c2818637135b 0x6413e83d11026 0x36160ac88511096) (w 0xc446c289ad1a95 0xb644258019062a 0x6a4d6c1d706ba 0x319423987b50186))))))) (q (q (q (q (q (q (w 0xf4413a827d0456 0xb6418a831102b2 0x26b440781d706ba 0x1f1a4d6c39519de) (w 0x26b441e4cef8dca 0x24003800500ba 0xed202ecd7910c6 0x35e41e98323085e)) (q (w 0x217c0138127004a 0x1a9c5f149ad80ba 0x1c002887517c7 0x85c3314d858012) (w 0x361413186f31b0f 0x11cc01f84a70902 0x240038005107a 0x1bcc10b865a9b0b))) (q (q (w 0xaac32d4d8984c6 0x199c6c482690dfe 0x1c0028d851092 0x35b202fc05f0012) (w 0x26b26c2c8510032 0xaf443c873d00be 0xcac1c18385108a 0x49c01283d30646)) (q (w 0x217c4c4888d004e 0x17400280070012 0x171c6c2405f9af2 0x1d943b188950b8a) (w 0x26b6060856e912b 0x1ae435d87611b0a 0x26440b980809b0b 0x171c41989b309d6)))) (q (q (q (w 0x98c6c287670b6e 0x1bac43686990d2e 0x1436986e90dc6 0x212c00480070032) (w 0x1aec350839510a2 0x7d444a86430d72 0x211402f88430c1a 0x1cf41c18385107a)) (q (w 0xf4c446832b0646 0x9c02e885f1312 0x940048007000a 0x218c6b98885024e) (w 0x2c0202ecd79072a 0x17e061835b05b2 0xe3c44ac6731a8d 0x342443c805f10b6))) (q (q (w 0x19b46a38d6e90f3 0x240038005071e 0x35bc02f883c9adf 0x35cc442887910e2) (w 0x17443e8b93108e 0x1400480271af2 0x34ea431c863000e 0x1e8400b8cad1a12)) (q (w 0x2400380050b02 0x32b62de8af690f3 0x215c43cc87910d2 0x21f46b9888510c6) (w 0x16f42b6486380ba 0x35be3358d389a77 0x17443e88631a6d 0x1760048007000a))))) (q (q (q (q (w 0x3402431c5d715fd 0x62407a4d738c96 0x10741de4d79823e 0xaac34c4d8584c6) (w 0x362e10586609b13 0xcaa6c6c5b70add 0x148c2ab4d8f87be 0xac410c4d918c12)) (q (w 0x365603d80f09b27 0xd546cbc37901e1 0x366e396878c9b33 0x36760bb81790f01) (w 0x367e38585f30f19 0x36862d185450d2d 0x22346d1c3bf1a45 0x369642f89890646))) (q (q (w 0x1c002802706d2 0xd5c09380250012 0x2624691888c9b4f 0xefc0048007000a) (w 0x145c08a5c9b53 0x1740938009000e 0x109c1a5824094bb 0x17401180270852)) (q (w 0xf6443382db14ba 0xd9c42d8da3111a 0x1c0028da9108e 0x369c42b83570012) (w 0xfcc2098d1c884f 0x1acc00b442980ba 0x1eb444687bf0f3e 0x141423685bd0b7e)))) (q (q (q (w 0xc0c4fa86370ade 0x1ce416f82dd0602 0x10a45c08a5d1086 0x174428884b0032) (w 0xc8c423836710b6 0x240138127004a 0x109c1ab8007000a 0x9c3368cfa8607)) (q (w 0x15c2213c05d0046 0x2f5c4238a5d861e 0x11cc4fb888d0e96 0x19dc00b886916b6) (w 0x18341ab81270ce6 0x1400384271086 0x1d341944bd78012 0x33ee0938025004e))) (q (q (w 0x347627586f70d2d 0x5a6d3c3571a8d 0x210c6d38da99a12 0x1c0028b8117ae) (w 0x21f41ab81270012 0x34da5ebc05d0606 0x20f41b2885710f2 0x21f467d884717ae)) (q (w 0x1400483570606 0x1e741a44365800e 0x211c02e840710ce 0xd5c181887d19f6) (w 0xd9400380050012 0xd243cb88848693 0x2212181c30310fa 0x15ea1a4c7971a12)))))) (q (q (q (q (q (w 0x19ac26543658bae 0x1e342ea8b3090f3 0x190c52486d3110a 0x15ea598c60d03da) (w 0x15242654bd78bd2 0x2f40628d3c9a6f 0x22344c488470ae2 0x1c00286af0d66)) (q (w 0x22326d3c4730012 0x217c4c483231706 0x9c2398da718ca 0x940048007000a) (w 0xb744d54da7824e 0x119c30886369b57 0x146d3801688cf 0x1cda6d3c009000e))) (q (q (w 0x129411285490572 0x318432d848103da 0x183c438886d0de6 0x18dc50786a10c16) (w 0x24003800518ca 0x25c2be44a583ae 0x318455c84811356 0xc54438886d02b2)) (q (w 0x184c306860f0622 0x1c00c80050e72 0x212e428884b0012 0x7b411282b916e9) (w 0x1bcc30f8c610cb6 0x1444334b758012 0x1d4c02e84070826 0x2934251822680a3)))) (q (q (q (w 0x210c028834d03da 0x87c02e812716ea 0x14004800710d2 0x89e371877e80a3) (w 0x14443a86a71acd 0x2400380050d42 0x2232028c1d705fe 0x21b46608b750d7e)) (q (w 0x18d4438860f1096 0x1294238805113ea 0x1c00281d708ce 0x21a46d383030012) (w 0x1c00280271b4a 0x14609380250012 0x7b4421848b1499 0x14442d8247041a))) (q (q (w 0x240038005004e 0x146434805d0046 0x22544218349002d 0x240038005084e) (w 0x109e69d888c8693 0x1400380090f3a 0x21a4028887d08e6 0x2f43598d3c80a3)) (q (w 0x306c6328017018a 0x2400380051a7e 0x211c1a4883d08e6 0x1c002800919f6) (w 0x11c620880f08693 0x21a2251c34d06a2 0x1e8a028c0510692 0x15b21a4c4450e6a))))) (q (q (q (q (w 0xacc6c444a58b6e 0xc8c06188468e6b 0x9c2de8da316ae 0x940048007000a) (w 0x1eac423484b824e 0x14425888d1312 0x1a62425c009000e 0x18b439d485b84ce)) (q (w 0x3546488d4090cf 0x16f442b888d0236 0x11cc2b685831096 0x1c002886900a2) (w 0x14601280230012 0x49c44284291929 0x210a214c79300ba 0x8340f680171492))) (q (q (w 0x1401382471a8e 0x1740118009000e 0x14214888c9097 0xc8a214c009000e) (w 0x9c456885f1b46 0x10a41818127004a 0xa5c14a877e90d3 0x8943e188070582)) (q (w 0x75c6c08cc1175e 0xc8a00cc8510032 0x49c012802707a6 0xa5c00c8846852f) (w 0x20d4203834d03da 0x24003800510d2 0x10a4181805d024e 0x1cd410c40198e32)))) (q (q (q (w 0x1400c883c852f 0x356200cc009000e 0xc8c4238d4b0e72 0x9c5318765077e) (w 0x1abc1818127004a 0x20f400c80170852 0x660048007000a 0x212c33a866f1a71)) (q (w 0x2400380050032 0x19d46a3401980a2 0xd34598834e804b 0x210c0288025002e) (w 0x6444284131702 0x14003812700ba 0xd9441940258012 0x9e0cb80810be6))) (q (q (w 0x19ec10a864f0f1a 0xd3c06a834d0f32 0x140128797024e 0x22142098009000e) (w 0x9a040c05d0032 0x3540048007000a 0xb062b084ca804f 0x9c3c686570e1e)) (q (w 0xa40118061042a 0x1204160402780ba 0x210c10c8a4d00fe 0x1840028799004e) (w 0xa40118009000e 0x2040f6805d0826 0x104c1a7834d004a 0x49c0288019110a)))))))) (q (q (q (q (q (q (q (w 0x2ec4264401980ba 0x962eb85788047 0x1d8432840278916 0xb6c31a856f04fa) (w 0x75c18a83190e72 0x140618377107a 0xc0c02e8009000e 0x19a452340058032)) (q (w 0x260c780f0800f 0x64002836f10bd 0x1c246b0400580ba 0xde442b40298c3e) (w 0x1602e8019000a 0x104c00cc37706a5 0x74416e831480a3 0x22445b1883480bb))) (q (q (w 0xdc16b82d905b6 0x2f32030c0050072 0x1efa040c377080e 0x337c31a87ad04fa) (w 0xc5418c873905be 0x15c40eb805d08da 0x7540e689a6824f 0x15ec0bc80fe8583)) (q (w 0x321432140ff81ba 0x14b42bd430383e6 0x136422a44298afa 0x280c39ac48d0ca3) (w 0x187c379865c9097 0x11d423689a48cbb 0x215e2ef860290a3 0x1dfa0ffc1b103fd)))) (q (q (q (w 0x1403b8bb3154a 0x210c516824890bf 0x18e44fa843308e6 0x5840e481e513e2) (w 0xe401a832714de 0x1417683f10e9e 0x21c621789f090d3 0xe0c0f2832b02c2)) (q (w 0xfc43a782ed10d2 0x1b645d5884287e3 0xfc441a89990da6 0xfc600280390076) (w 0x2244175836f06a1 0x1401c803707e2 0x21a6176842487e3 0x7921f8c3f11111))) (q (q (w 0x21d6193832b0716 0x1b4c36c88b51085 0x1a843c983f090fb 0x267c35f80170d8e) (w 0x198a1f8c0051052 0x33fa442c61f0e0a 0xb6418848958a46 0x794192498986ba)) (q (w 0x28b60b680d0934b 0x1b5c4218bab10d9 0xfe44cc8a150da6 0x2a9600280390076) (w 0xed44df82810655 0x20a451681650282 0xbb44f8874f00ea 0xfc45d94b31800a))))) (q (q (q (q (w 0xbb459883b50eee 0x10bc4488aa5106a 0xfa403b838506de 0x22243cf80170e9e) (w 0x21b2552c0050f26 0xbb41f8885f0dae 0x50414089be90bf 0x1417689f1076a)) (q (w 0x217c3bb816d14ce 0x143a780751052 0xfa41768a6f064e 0x22243cf80170e9e) (w 0x20d2598caa50f26 0x22245988b5794fe 0x21f2598c7931122 0xa04133487d800a))) (q (q (w 0x2a945458b3096eb 0x2a2e0028039006e 0x15ba0b1c163027d 0x144de4aa59a5e) (w 0x267e002899e937b 0x26fa034c00500d1 0x1450d49bf800a 0x292e0028a4a9437)) (q (w 0x26e2598c0051771 0x1445a49b9800a 0xee002803a916b 0x1e201cc0050071) (w 0x144fc4079800a 0xde002803693f3 0x2fe203ac00500e9 0x145ea4bb1800a)))) (q (q (q (w 0x1de00280769773 0x2fea5e6c005181d 0x146364bd5800a 0x2fee0028cf697f3) (w 0x343a1f7c00507dd 0x11242bc4005800a 0xca40548a4a981f 0x128e3a384a298db)) (q (w 0x154e2a985bb10ad 0x2112642c2d91699 0x22fc006800f0016 0x2f4e0568bd2908b) (w 0x266419d86d31505 0x18b46884a8387f2 0x2b2417187ac8c5b 0x1254109803a992b))) (q (q (w 0x18e267bc65b0cb2 0xc8a67dc021003e 0x2242191c32d0e82 0x2324006800b001e) (w 0x33fe24a865e865b 0x18142a581551369 0x1e9a2a5cc4f0c06 0x82c32d47a78d72)) (q (w 0x5f40a88c1c9a1f 0x268a0a8c5950b1a 0x31e4301817d0542 0x11d4239858f0f02) (w 0x30762ed8b8f0ada 0x4a4697c2e70e75 0x26443f387ad13e6 0x53415087c10f96)))))) (q (q (q (q (q (w 0x1e04295817d0132 0x5020bec58d0b1e 0x5bc03447c182be 0x1f438a4d398a32) (w 0x219a69ec2b5084a 0x19b450b48678612 0x312e14a8c4a942f 0x34fe17c82fb1121)) (q (w 0x1a2414589b71371 0x176c2c849b78c4e 0x14bc24845918b62 0x26e62ef877d0af2) (w 0x20fa6a0c7b31081 0x32440c085790a5e 0x1a26a3c2a10bbe 0x1a726acc3db07ba))) (q (q (w 0x4c0684d6784ca 0xd446c9834e9b03 0x253c62489469b13 0x1a8c3414da5925e) (w 0x36b61ef8b8a9b4f 0x11126d7c3ed133d 0x6f40af81e5045a 0xc8c1a683b5076e)) (q (w 0x36c6031840706de 0x101c6d881611335 0x24404786ca9b63 0x292433a88e08d97) (w 0x36ce526848b11a2 0x36d603687fb03f9 0x1274230845d0d2d 0x133c68a84d09b6f)))) (q (q (q (w 0x18dc39c83149a2b 0x2dec2ab86069b73 0x36f635087369b77 0x47c08e80a301e9) (w 0x38c19a854e9b7f 0x3706443884f0a9f 0x370e1ff86e10f05 0x23520e5c2dd0395)) (q (w 0x2ac2ea8dc58b4a 0x3d42bd8365015a 0x15bc05a811701aa 0x1c403780730b7a) (w 0x85a6e3c08f011a 0x2ca44644dc9972e 0x11e2594c2d905b6 0x4f42d44dcb88b6))) (q (q (w 0x1abc3ce88e89b9b 0x120452888d89b9f 0x23426884c90c92 0x116c23e4dd18126) (w 0x374c6e88ae89ba7 0x16f454f4ae980b6 0x373c5748a9c9ba3 0x2c2a54ecad90c16)) (q (w 0x23b256cca9d0eae 0x23a2574c78f14a2 0x23442458ae916b6 0x2b6646c862515b2) (w 0x2ba646e8489166d 0x182c574861f15b1 0x187c5744ad9953a 0x1d5c54e4ae98c16))))) (q (q (q (q (w 0x2c2c23084ca8eaf 0x187c33286ce9617 0x1b3e56c88e1153a 0x24439b86a1169d) (w 0x177c4764b378126 0x2cdc37a85791b9f 0x238454e8afd0916 0x1d5c36788d915b2)) (q (w 0x23443388b0a8eaf 0x23402d8dd30eae 0x1b3c56c88e10126 0x1d5e4d885568d9f) (w 0x1e6447049b182a6 0xd3a56cc2bd153b 0x17f257ec74506ee 0x2b6656c806f00e6))) (q (q (w 0x1224585c6a70c69 0x2ae259bc60b11ba 0x191422489ab0b8e 0x1404461824103da) (w 0x18cc59181d903a2 0x20c42787630c6a 0x182c4438091011a 0x18943138829012a)) (q (w 0x23426eac61f11b2 0x90433a81ed1582 0x182c048808d0496 0x94c0da4ac191b2) (w 0x1eb43e682dd1baf 0x20c42787bf1572 0x2ed418c47cd910e 0x7bc3d64bb5879a)))) (q (q (q (w 0x20c3df88870f9a 0xc0c5da846d109e 0xd9c45681d70c6e 0x1aec4708ac11186) (w 0x7a46ea86af0d72 0x1bc02c807302f6 0x254340860b00e2 0x236431286271052)) (q (w 0x1f3636788e50c3e 0x2d40528d8d1b89 0x1bc03988a91583 0x1d143a1873d00e2) (w 0x1cc5604bb595b2 0x2b643a1807100de 0x132c57887369583 0x27dc56cc8d10cea))) (q (q (w 0x18dc47086a108ca 0xca40e48a370c6a 0x2343e68bb51582 0x1cf430580930122) (w 0x189431388290e8a 0x2b623e6c61f11b2 0x18d44fb88e10d42 0x24c048808d146e)) (q (w 0x10dc1954ad98c16 0x1cf402c838303ca 0x20a456087cd0e8a 0x2cdc560c6250c4e) (w 0x230c55e8736976b 0x1a8435781d711c2 0x372c31986370982 0x244046805b08ca))))))) (q (q (q (q (q (q (w 0x187c46c860b0126 0x17146944abd966e 0x1742b785710b8e 0x34a64438083109e) (w 0x219e31988670c6d 0x32244614dc58c16 0x11cc236885115b2 0x221c041884f1b8a)) (q (w 0x30c6608d29018a 0x2af426a8cc11a52 0xd5c5da817b03d2 0x236441480950f9a) (w 0x2cdc30f86270c4a 0x1c4037805900e6 0x1f340758dc68f9b 0x2b6659c857c957b))) (q (q (w 0x2362559c6271565 0x35455e89e115b2 0x1f342de808d022e 0x118456149e1811e) (w 0x2af62328093011a 0x2344314866709a1 0x24c04684731582 0x23843e68abd08ca)) (q (w 0x231c2b68a631566 0x22fc2de856f0186 0x1f362de89d313c2 0x174a4f0c13d0775) (w 0x1f3402d80570ebe 0x2ace20988ec8f9b 0x2af61aa8237069d 0x8dc6d98ab3069d)))) (q (q (q (w 0x7b40e08219043a 0x8de31d874500e2 0x15ac0ae8b290625 0x20c4278aa510a2) (w 0xe0c1204ab3910e 0x1dda560c091011a 0x19ec35f8ac3885a 0x1cf455988c71582)) (q (w 0x1b3c3e688e90386 0x189441480950392 0x19ea559c4890c4e 0xfa4222879f0706) (w 0x23a43678091011e 0x2b6631d8ac18f9a 0xb642b5815d0625 0x2b640bd8aa510a2))) (q (q (w 0x25455983551192 0x122431386251052 0x213c039863313ea 0x221c041807100de) (w 0x25631d87450c16 0x1eb441185af1095 0x31405e87bf1572 0x1a042b685710a0a)) (q (w 0x1224318827b03a2 0x182c4438083109e 0x12245ae8aa68913 0x1cf43508777077e) (w 0x1d6c3e688e90386 0x8dc04a86a10eee 0x1f3447481c30e7a 0x109442f8776812b))))) (q (q (q (q (w 0x189c31280cb11da 0x4543c98ac107d2 0x238445f88c715d6 0x23243cf836306ba) (w 0x23c046807100de 0x1f3447481c30e7a 0xd5c36788e50c76 0x23845248b5e846f)) (q (w 0x7b40e08d930cea 0xd5c11b8351069e 0x1f344748745012a 0x118424e40958c76) (w 0x23a43c88dce846f 0x2ac2d244898f9a 0xd94312882911aa 0x12244708aeb0c4e))) (q (q (w 0x25406a857b0baa 0x1c403784cb0992 0x70c3a18093011a 0x16c6e987cd11d2) (w 0x256039863b046e 0x35940ad829f1ad1 0x15c432086450afa 0x122c551827b0ada)) (q (w 0x23444fb8a9b08e6 0x20c4278a03012a 0x292a04ac60b110e 0x236214fc3290146) (w 0x270a244c09515d2 0x1224367c8e10f9a 0x134432484c88913 0x16c6e98093011a)))) (q (q (q (w 0x16e244809511b2 0x187c46e860b16d1 0x16c468809511b2 0x36463d405b8d9e) (w 0x6044c889f31b82 0x1df43c086e10dbe 0x20c427860d08a2 0x2362bc857b110e)) (q (w 0x168a049c3050e75 0x14c4390409589da 0x15a44e743058a46 0x19262988c968913) (w 0x15ea367c3771701 0x1dfa3adc0dd0be2 0x212e37087cd87fe 0xd4a42fc5670e91))) (q (q (w 0x1b2a463c34f1862 0x6042bd46cb880e 0x1c5c34c48e58f02 0x221c0418a789387) (w 0x2a9662e87b6939f 0x164414813d04cd 0x99409f482980e2 0x1bc02b88290022)) (q (w 0x9240db81e89053 0x1acc55c4aa78496 0x2b060db81e49567 0x18d41df81c90649) (w 0x2b66353860f1596 0x20a2574c2eb1a15 0x13fc304482989da 0x177c2bc4aeb8a0a)))))) (q (q (q (q (w 0x2cde30686329653 0x1c403782eb10d1 0xe14533844490d3 0x2ce61f48091011e) (w 0x3425afc1c90c69 0x10bc1938b69973e 0x1de402d805710d2 0x21a659c874f07d2)) (q (w 0x1b7c19e80d71321 0x23344cc83f9198a 0x6e439c83b516f2 0x72418d81e50c6a) (w 0x221c0418059109e 0x23241c18b39117e 0xd5c3cf88e106de 0xfa40488869088a))) (q (q (w 0xcaa02cc6a1011e 0x1d3c02d805716d2 0x35e1f480591672 0x2b1c46684951505) (w 0x234446c80d705da 0x18d463b89f50e72 0xd5c1b788c900b6 0xfa40488869088a)) (q (w 0x11a206bc6a1011e 0x266418dccc50dbe 0xb5c17680db119a 0x23464438083109e) (w 0x23344cc8b770635 0xcac06880a5076e 0x35c0ea81cd11a2 0x20c02b884f00b2)))) (q (q (w 0x2ce445f874f110e 0xe0c461879f11c2 0x11141ab836f1192 0x23c1f4809110d2) (w 0x70c1f4874f0eee 0x22042ef8cc680af 0x23344438083109e 0x16602b88e90b7a)) (w 0x2352048c36f0d95 0x1cc26985911052 0x35e090807100de 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,29923681371371338769514500),(2,74054897792156997778620560),(3,8892402627248079167657),(4,85222352937106),(5,927837191354343568),(6,927837191689978000),(7,927848737300267152),(11,1080970574069645424),(12,855784545857093782),(13,145140366901257),(17,65289410742128094160338976),(18,745542),(19,6912958537),(20,1062978720179380399),(21,106663500726279),(22,92367500042293),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(32,145138219417609),(33,1121523314097201315),(34,145140367032329),(36,92369178460297),(37,109961364504713),(38,13423149193),(40,1148518521636176022),(42,15089778950057228369924),(43,139100368806015),(44,102266729275519),(45,1859729),(46,30789882634260),(47,30240126869529),(48,9408713264989821378611),(52,112161730035856),(54,14942214005766452543494),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,127006143865001),(68,7584202769),(70,5350127800657497538613),(72,102816619602065),(73,53880163835941),(74,8670969634721743126723),(78,1270064574820999191),(88,1099006967375159443),(95,265743167897444377),(99,10182836931263069331474),(104,85772108734610),(105,98966516703378),(107,71031882050654148255277181),(109,4685725226541284319257),(115,10256632915856673923090),(120,86871620378770),(121,100065759912082),(122,100066162565266),(127,30788406157332),(146,51683153895453),(147,188183812888391936987237498884),(149,68725584126005),(165,139100435644470),(168,15620274842887707389361493037923041286),(177,851282594758877330),(189,927840490963058740),(190,21103746013312080854872293915387543556),(209,1297054836638056472),(213,88521290514584),(229,252230718942634004),(237,10773132750418941878306),(242,94569275629730),(243,98967322140834),(244,98967590576290),(245,98967590600869),(254,10846928735012546469922),(255,10847144907794861588519),(256,139650057699387),(267,819750800968704162),(268,1035923583082487970),(269,1035927981531660455),(270,1035927981531652258),(273,855785096552505507),(275,69826169856062),(283,126459072594119),(312,562984042241605677),(321,855786745484386458),(331,71335294362929935181734050),(335,73751264213560904868102295),(349,18777576772926686570938946650474856452),(350,1024113),(351,1369121227842879528),(352,1541626550355567458638367574507524),(353,1369155862660481064),(362,1080961229026328744),(382,855786745685754026),(385,3800470662737129971748),(386,62129655504975),(401,846777897163456660),(406,927841590474686518),(412,4058747605464855797783),(419,68726724976693),(420,628949711434243405026099134624),(434,745494),(473,3187055),(481,8781690634857772146863),(482,8781505959233624285350),(503,1139522868595826832),(504,76473302905768810835624082),(514,279808000370303285935342747654),(531,1135013769598091332),(532,647190),(533,12175256455500821782597),(536,307032101584110996091390001156),(563,4899495972),(564,1582141852867883077532843281268740),(568,860288144343490706),(572,112163609419970),(573,13423386818),(574,13691822274),(575,13691846853),(577,6308831299),(580,999920078253678739),(584,12027736546106405347394),(589,113263121064130),(590,126457663250626),(592,423388947407233093),(593,7785354762053322211474),(594,8389353540),(618,1024077),(635,51683154042906),(636,817073675336435017756311044138),(659,2292145045746941700126663139000324),(677,170156803755582145712699315724878335754244),(679,14499424598950345228292),(681,8523751501),(683,12396716465226540220488),(687,114912791199944),(688,131955422773452),(689,131955422773448),(690,131955422757064),(697,14831616020),(708,6577152055),(736,8389533773),(758,69825901322319),(763,17047478490),(765,1099007515789009059),(781,7181197362),(790,490946789235949621),(804,909391),(805,14499438098204019703812),(808,6693457642115383086335111113244739),(814,8892389116999288537254),(835,6577102867),(850,563012083009773641),(852,876621),(854,68727060471853),(858,14315236413278399889412),(859,68727060521005),(868,138554573168874),(871,1040435979809603753),(877,1148547113099706558),(919,1085496718450770122),(922,6693457643626835562802872377180227),(939,2271830445472209030954462866440196),(941,8523079705),(948,68726658138172),(954,855786745819873430),(978,990912328639266911),(979,68726054035529),(980,7584178244),(981,4899381273),(982,14647012050793696116740),(983,14794586003383372529668),(984,14794631044877875544068),(985,15089787958356128956422),(988,982955523689030385706866073624),(989,69826169856038),(990,4698071065),(991,14610163604140780027908),(992,981873240057274514),(993,14942204997467551956996),(994,3186967),(995,14351918195407746891782),(996,279253966913970198),(997,14610172612439680614406),(998,69826370789423),(999,3219733),(1000,8892186430823445373088),(1002,3219749),(1003,3252501),(1005,3219755),(1006,117270416612015957434564612),(1007,1582161660512826952449269436645382),(1008,3186971),(1009,3219739),(1014,140203706269883),(1016,3318049),(1017,1630230),(1018,3219787),(1019,3252517),(1020,3252519),(1022,3219821),(1023,3318091),(1034,8389492827),(1036,106663500726277),(1037,3187015),(1039,1630359),(1041,3187019),(1042,106663500726289),(1049,981891382267494490),(1050,873800593164091450),(1051,2515296122368746694291070814126084),(1052,128656686538949),(1054,873790697559441448),(1055,2271904730338006148787891343589382),(1057,1035934577795940454),(1058,927837191354384408),(1059,873797294629208116),(1060,900826588974825544),(1061,69826572116015),(1062,12080996517),(1064,170851745053677543913395634180),(1065,252231817850200084),(1067,8523579472),(1069,589330793994185904398825521314),(1071,1099002568590778546),(1073,6107357209),(1075,53880633597973),(1078,1053948976305422442),(1080,1139513522478555290),(1082,616567890975906890394845331604),(1084,75264155603631956639121544),(1086,68311466874590560183525487),(1088,8389091357),(1090,1148547113099509926),(1092,1144020968852832382),(1093,1116999371088609400),(1094,1135013769598091388),(1096,873798394140835894),(1098,118478235568433871456436230),(1100,139100771770522),(1102,1071985919098699949),(1104,71032730817084561135534275),(1106,9187577554023518503065),(1108,73751264213560905136619668),(1110,562982392772861993),(1112,76171182144862937689981130),(1114,8781690634857503539346),(1116,8523751503),(1118,923340188796805266),(1120,62127574786089),(1123,69520245219352135603650710),(1130,981897980142665818),(1138,8523595807),(1148,981884784526180375),(1192,119860189937733),(1220,544968543952085028),(1221,73751264213560905203736724),(1222,8560329690579088072873),(1223,1071986469458452675),(1224,14462598659850004201478),(1225,1582191371073917402547305542893572),(1226,2089281327771555914135819929124868),(1227,68312389428000567644946627),(1228,69826370822199),(1229,104466155479194),(1230,9408897944465281007823),(1231,1139541013624488080),(1232,60480052543561),(1233,2271830445472209030955562512285702),(1234,604171565474004530247731839138),(1235,1541626551262151142884897198227460),(1236,1062978719374139562),(1237,14351864145614343290884),(1238,6174253081),(1239,62129588461606),(1240,18610835009308336381578962550992797700),(1241,14499483139698522718212),(1242,1582216129875072045039775274549252),(1243,39383146244045170677085402582375227536),(1244,1468243304356839490),(1245,8389378077),(1246,9335119983614021296272),(1247,1139532216457855120),(1248,68727060881476),(1249,5152326321881675633144491138203818),(1250,1099007517198532786),(1251,3800308533151081578537),(1252,279253966913945625),(1253,7248560195),(1254,846779546229530778),(1255,43826438936864472258953246),(1256,544759813722670512407171031194),(1257,1220700),(1258,255039224581488759049312927748),(1259,8191345281054270775475),(1260,15705358435),(1261,8744747603266966757530),(1262,8338730055519884828711),(1263,60480320782378),(1264,8080520683831013228691),(1265,1076469725167599760),(1266,68726859587658),(1267,1121520566123536562),(1268,1085496718316355754),(1269,9408915964909761839248),(1270,62129789820970),(1271,1071985917487964323),(1272,1139515171880214682),(1273,1769969080590188548),(1274,7248601124),(1275,6577266724),(1276,480378166082176798266108428434),(1277,1121496924677259414),(1278,6912958543),(1279,3252551),(1280,12064521930267762491398),(1281,6913015887),(1282,30789882757125),(1283,91817744670823),(1284,9408924972109151125670),(1285,1466466),(1286,102266795630643),(1287,6912770084),(1288,495452590436900937),(1289,8389353532),(1290,69826572509246),(1291,1121523315305259177),(1292,824258248953872534),(1293,139101912670352),(1294,104465887043734),(1295,8523571262),(1296,140200283381914),(1297,14966317118),(1298,5),(1299,1121500773102297238),(1300,102816686727318),(1301,100617260621977),(1302,121506236637330),(1303,1040463),(1304,12818833502),(1305,8043654203535315148893),(1306,1040446),(1307,68727060881444),(1308,855787295844245658),(1309,8523472958),(1310,8523489359),(1311,8523472928),(1312,109408789782626),(1313,927846537807249552),(1314,1040432131384615062),(1315,8781695141208057634985),(1316,69826572509222),(1317,73751264213560904868102290),(1318,6912786470),(1319,7382818886),(1320,69826572509254),(1321,140200014946454),(1322,843781),(1323,1884165),(1324,69825901346895),(1325,8080529691030267969683),(1326,37387220983845),(1327,7583899656),(1328,252231819259576340),(1329,8389533788),(1330,71939794188723605458084010),(1331,1564799),(1332,100617461874815),(1333,6174760986),(1334,62128715800608),(1335,1098981125765111972),(1336,7010609525906390458528),(1337,66524144902149),(1338,8389533756),(1339,62129588461641),(1340,193137688850243785514731831302),(1341,1071985919501590726),(1342,128651249950725),(1343,8523309111),(1344,6174760992),(1345,571996609764136556332776349746),(1346,16040058974),(1347,69823804943418487947124798),(1348,1139540462862303413),(1349,1139517370500661394),(1350,8781695141208057831625),(1351,9335151480773329436820),(1352,14832672962),(1353,855784546461098150),(1354,8560329682332281020552),(1355,73751227320066710067929236),(1356,1663173),(1357,7248560201),(1358,17113948272),(1359,68727060914268),(1360,8389484636),(1361,6912983113),(1362,1193505031496794116),(1363,70124486750212318741995656),(1364,1024108),(1365,1024107),(1366,876594),(1367,6174449689),(1368,62128984006692),(1369,117269973957713831009583108),(1370,6577152053),(1371,7181131829),(1372,14315015698961427202052),(1373,828762948495548566),(1374,8597038522895112151190),(1375,6936818042710168141915),(1376,94569275646117),(1377,1139544861982818495),(1378,4563836953),(1380,6577119251),(1381,8389484604),(1382,62129789829193),(1383,1139515171880190122),(1384,1139544858760683613),(1385,6577152019),(1386,1040494),(1387,8523751531),(1388,9002839869819446075499),(1389,1024020),(1390,572015983461154886),(1391,579423041849166354041907200154),(1392,59380808982569),(1393,69826572542046),(1394,1044962120432017571),(1395,8781690634857772146851),(1396,1121500773102297254),(1397,7315496992),(1398,50579749675031),(1399,8080624266071344644251),(1400,131404995027042),(1401,1098993769746047139),(1402,6174761040),(1403,753737),(1404,7584145481),(1405,1613916),(1406,1022421581300048022),(1407,6308683801),(1408,252230719546662932),(1409,56629412667433),(1410,270246767524913172),(1411,12684599388),(1412,109963645780026),(1413,68726658187300),(1414,8560311681679344820360),(1415,128658297348243),(1416,60480052191267),(1417,1071986469458731210),(1418,62128715956297),(1419,495452590436704297),(1420,60480052191273),(1421,252230719546621977),(1422,15905603652),(1423,8707921672961711399006),(1424,7969930299079226622021),(1425,59380540547113),(1426,7382818854),(1427,855787295844262058),(1428,1040454),(1429,69826572509278),(1430,68725651234869),(1431,5152326321881675633144491138433198),(1432,1085497818096042128),(1433,13355901022),(1434,68727060840516),(1435,7248601156),(1437,70730351788226115544768659),(1438,11073765444),(1439,69826169856094),(1440,193132549993065123368197554182),(1441,6912811030),(1442,7584178212),(1443,7382818889),(1444,62129319780420),(1445,1630302),(1446,843826),(1447,7248601161),(1448,855787295843999891),(1449,5369307206),(1450,7010609521507941220505),(1451,7158174459200237723703),(1452,68727060840521),(1453,68727060881481),(1454,270248416993779748),(1455,11073847394),(1456,837767947586076827),(1457,9408681751339450286230),(1458,71032767638504118662086810),(1459,1099002567986733239),(1461,7584178249),(1462,9187383865151929393302),(1463,103916131205286),(1464,6308896847),(1465,647200),(1466,837765199679496354),(1467,8523309087),(1468,8523276319),(1469,56631157661718),(1470,131957302050973),(1471,1040435979809480854),(1472,8523251547150365376681),(1473,12684599404),(1474,455613017697830243396192403493),(1475,7969898772228406386757),(1476,10805797016),(1477,855787295844245674),(1478,8670825501939333480611),(1479,8523726939),(1480,71939646596718675664232473),(1481,136901748498596),(1482,579413369298807706251911594146),(1483,855787295844130979),(1484,60755311598650549368701076),(1485,73751411801025943231070356),(1486,12080865429),(1488,8670825501939333480623),(1489,252231819058356271),(1490,188181697009966716149051817988),(1491,8389492813),(1492,8523571270),(1493,1071985919434211494),(1494,499930348655099951),(1495,8389042205),(1496,72846562340430664325890192),(1497,1067481766225600674),(1499,8670825501939333480621),(1500,1144036913919049874),(1501,8228103644170304241823),(1502,71637525772793750729613466),(1503,65289410679062857581273236),(1504,71939757236704607144108230),(1505,8707921675712101736650),(1506,1062978720179642575),(1507,65289632134584929007206536),(1508,8670969634721743126735),(1509,65289410679062857581273238),(1510,589330491430527478378198753424),(1511,8633891473697612832933),(1512,1071984270166769859),(1513,122609707712663),(1514,596759038692807993911825105040),(1515,8523571222),(1516,139652943691951),(1517,1144046262788341983),(1518,69825297080375),(1519,131957099831405),(1520,7248633924),(1521,70729318513819818398670916),(1522,68726658187332),(1523,1053968765031374916),(1524,1144042956669296708),(1525,1004404981955256466),(1526,8855491097757471195195),(1527,1144042956669296749),(1528,8338932739496235008195),(1529,8892402627248079315142),(1530,71939757146614470708412578),(1531,71939757254721204609564834),(1532,7600842276523591581840),(1533,7600842271575050961040),(1534,9372062984418836283486),(1535,8781690634857772081315),(1536,8818561578617231671459),(1537,213310087823369),(1538,1053942376752324662),(1539,819747501359702073),(1540,51681744576537),(1541,279798931323641768027426439172),(1542,990912328639266975),(1543,6308798531),(1544,8560293671679284551816),(1545,8781713157803979694253),(1546,279255616248537126),(1547,17047437407),(1548,819754099503210553),(1549,598036),(1550,4685977448464133521414),(1551,817072465930968525416092418074),(1552,745492),(1553,119858847801396),(1554,6912696375),(1555,745549),(1556,77),(1557,69826572542014),(1558,68727060521013),(1559,188180185373013794954013704196),(1561,1099007515789025443),(1562,127961457930101946042142434174429724459012),(1563,770065),(1564,7),(1565,1022421581367271574),(1566,21103076649220553042591711637287256068),(1567,1080963973644009497),(1568,131405062922434),(1569,7181492274),(1570,571989592027619350),(1571,6107340825),(1572,572015983460802601),(1573,69826572066863),(1574,62128715800605),(1575,68725785600073),(1576,14026522716),(1577,745545),(1578,6308864073),(1579,1099002568590680211),(1580,572019281995718711),(1581,544967994061987881),(1582,1769965783800217604),(1583,572019282264154167),(1584,1085496718383702214),(1585,128657827389637),(1586,59378191736873),(1587,563016477834649641),(1588,7584202829),(1589,360328106927792153),(1590,73752260351253334273065112),(1591,32439351549981),(1592,6174449693),(1593,434205),(1594,1071986469458256035),(1595,7248355364),(1596,8523579471),(1598,6174449683),(1599,12961048040515706352129054648999919620),(1600,1582141852867735494570305571045380),(1601,4631060530),(1602,6912663605),(1603,136355146301539),(1605,837765199746654375),(1606,14499379556906891870212),(1607,6174515229),(1608,1040406),(1609,1237119),(1610,119989503455858208060522500),(1612,6912811044),(1613,8855491096657959706676),(1614,8855473082259450224692),(1615,8389091381),(1616,8523669583),(1617,563012083210625065),(1618,1297080125405495320),(1619,6174531615),(1620,552187756521978178479307587730),(1621,6308454419),(1622,1024073),(1623,6308405267),(1624,1801457994903552024),(1625,172884213124847912410340576285265223532548),(1626,100063678734341),(1627,614080526323379183558149144696),(1628,510089935508051612032952303656),(1629,5302198280),(1630,2324541980707811278856),(1631,114912791191752),(1632,8389042221),(1633,8389091373),(1634,69826572148783),(1635,2576175533086734716491146108911620),(1636,68726389317673),(1637,12027736557651680100423),(1638,118479416146543790858043398),(1639,83571206127640),(1640,139653412798563),(1641,62129789575237),(1642,753681),(1643,6174670879),(1644,13624737989),(1645,60480052076579),(1646,1220676),(1647,499741),(1648,1053968765165641822),(1649,62129588052009),(1650,7969822190145161461854),(1651,13624737991),(1652,193133759398500078415725510660),(1653,1810452),(1654,12027736546106405306390),(1655,963155738054457713162245505030),(1656,1135026961388634207),(1657,69826371084367),(1658,8892389116999288766630),(1659,71939646596776409353871506),(1660,270246767524782099),(1661,884741),(1662,252231819058339862),(1663,8560329705973458952358),(1664,118478235523397875182731270),(1665,1053969321632612458),(1666,1098981125563646105),(1667,1927017100693637863179502787624964),(1668,8523751527),(1669,9187334333254019203238),(1670,434211),(1671,8781695141208057569449),(1672,445889352217042980),(1673,586854307718535750471763902618),(1674,70126184012814281074090120),(1675,2089263990565602016948735816286212),(1676,65965028624144681084252041803456364548),(1677,59380808982573),(1678,8892393622247847977167),(1679,34156213048128250493419567),(1680,581901641568073349944506171554),(1681,1024060),(1682,14831493145),(1683,8855310942778535420013),(1685,170849024859902946555495235588),(1686,1399617497595567998504921670402052),(1687,6577152035),(1688,9187577537529703112857),(1689,9187528014427953094850),(1690,9335137999664885547210),(1691,8560194582591139020881),(1692,1067474620406661264),(1693,1024068),(1694,76775645059173299799933110),(1695,873801144262352950),(1696,13540261456164526620678),(1697,1751954682080706564),(1698,596757225156504625426975752354),(1699,314470623997090421444612063238),(1700,1004406083547381919),(1701,59380205002793),(1702,8389238857),(1703,1148557005751206058),(1704,59929558032404),(1705,4021804570024283095060),(1706,8389361714),(1707,3431405176874147921956),(1708,918838240383246480),(1709,6644080660),(1710,3355746324),(1711,30789882757145),(1712,8781713157805590405295),(1713,571987942693027887),(1715,8707921672961711890595),(1717,544968543817842713),(1718,188185324230183448801647394820),(1719,616566683710384323187499483263),(1720,1135039060513144978),(1721,15786022664454862723915522857144205316),(1722,1024050),(1723,6308683807),(1724,534845714274290528294783828104),(1725,68725651202101),(1726,10404224882845128286229),(1727,68726725124165),(1728,107212853936277),(1729,571987942693027871),(1730,9408897926320587399322),(1731,589329282504743889796995547298),(1732,69520023853916902279889046),(1733,8781695141206178521257),(1734,8389353492),(1735,76473560944005913628672148),(1736,101553901346193908850819104),(1738,96217469214866),(1739,833266546981920914),(1740,57430802551258757817680018),(1741,1148550411768807614),(1742,8523096095),(1743,1148547112294277310),(1744,584378731273521082861757259978),(1745,1548413),(1746,76775423459525041825726505),(1747,508967238213845066),(1748,8855310942778535436391),(1749,117570471166459235906142212),(1750,1139515171880214698),(1751,1139541013624758416),(1752,6936818045462571794589),(1754,1582161660513195954890786157494278),(1755,8781713157805858996423),(1756,306275564543836180),(1757,831929560123177414784297730070),(1758,8892402627796626964589),(1759,65288783480752204265234568),(1761,572019281391706159),(1764,57430913249739798144680103),(1766,8117553796212875288723),(1768,8389533803),(1769,15235383493),(1771,49515893021059882311932294552961187875)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2468074,get4 s2468074 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2468074 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b4c3798b1911b1 0xed44cd80d70d2e 0x1d8c55086a111ba 0x232453387d11186) (w 0x1641e982ed0122 0x298c470805b011e 0x15e02b88e90b7a 0x1834307808d1a8d)) (q (w 0x20c51a877d0e76 0x1bc02b817b110e 0x1662ef807300e2 0x60415082db139d) (w 0x1df45178059066a 0x5ec2ef857b146a 0x1cc038806f00ae 0x153436f872080af))) (q (q (w 0x1dfc14e8b2480b3 0x1a8c390405b8dd6 0x1bc2038c55500df 0x6bc31a40739a82) (w 0x117424d40838c26 0x23e16c833e811b 0x6fc048c1b71495 0x4404840d78022)) (q (w 0x6fe15e88e88123 0x34a0e1c6af1645 0x8141a6431b8022 0x1b2e13286988b23) (w 0x6fc02b8a9d11d9 0x1bc652084c8837f 0x15c4768793037d 0x1d3c1ef877680af)))) (q (q (q (w 0x20a60dc81e4837f 0x892427c0d506c9 0xc4a434c27904ea 0x3622443c0c306b6) (w 0xbac525829f0022 0xbcc20d834c917f 0x176c2d886028837 0x23261fc8c149187)) (q (w 0x261a466c5dd0af1 0x345fc48d19922 0x237602b8a4291b3 0x2c007800d1169) (w 0x2ac00448e180ae 0x23a654688e08013 0x34005800f1085 0x187c68148ed80ae))) (q (q (w 0x29060dc8b74939f 0x2aea521c2ab1915 0x189c6b34a8d86ee 0x2aee3118bfe953b) (w 0x2252563c0331a01 0x185456e48958116 0x2ce62a28bf695bb 0x369a001c4530005)) (q (w 0x21c5a044538c1e 0x21d63a688749683 0x21425b4c0331a2d 0x7c1604851803e) (w 0x2dd63bc82008583 0x149a5cfc7391929 0x1942e84527986e 0x1aac68d45cd8b9a))))) (q (q (q (q (w 0x2ed63408be68ba3 0x2a0a5f3c21f16e9 0x15c46c4a8385c2 0x9225fbc2b311b3) (w 0x11c1254bf9808e 0x30c60ca89e297ff 0x31ee350869717bd 0x1334267850f08f9)) (q (w 0x2232645c49d1913 0x15c006800f0016 0x325e15a8712992b 0x174a680c4171929) (w 0x16ac2d181650a2a 0x141c2b04d039532 0x14442e94d178a66 0x16ac2d181651a37))) (q (q (w 0x12dc28d4d299a2e 0x2c5fd44b18962 0x2ac09f4d4180ae 0x359635789489a8f) (w 0x4fa6b3c0630ba5 0x35a62d585a302ca 0x13c26c9c1d71215 0xb8448d4da78a16)) (q (w 0x183c5f24db3923a 0xa84295883e97cb 0x14ae3c0877d0b1a 0x4f403489b700ed) (w 0x15c27684e5026a 0x300414483b4936f 0x9844db8699056a 0x13b40bd8069108e)))) (q (q (q (w 0x1d0439e84eb09ca 0x15c09e81350276 0x6dc1e281ea936f 0x1d2c555892a878b) (w 0x134c4f24dc18e9a 0x371e10382469b8b 0x249a6e5c2091525 0x2aa44954dcf9a12)) (q (w 0x24ac357874d0e96 0x32fa6eac74d0e96 0x26dc1db45338a66 0xe5c4908697123a) (w 0x11b40be86a1077e 0x15b42b787630ece 0x224c3a0873d0e76 0xfcc2ef85bd0c1a))) (q (q (w 0x248c56a86d3146a 0x1d2c495885d118a 0x37544938795125a 0x5f63a68dc1124a) (w 0x5f43328b4b18c1 0x37044928dd5124e 0x654059417d8e9a 0x24b42ef817c872f)) (q (w 0x1d346ea89270f2a 0x1e562d6856c82fb 0x164c2c6817f1af9 0x224e0be875082ff) (w 0x26de0fa81f903b5 0x2ab2449c7931125 0x6442d24cbf85c2 0x37061b1891a9afb)))))) (q (q (q (q (q (w 0x24926eac67517f1 0x299c4964dd98dc6 0x4d41dd48939126 0x35f60cc8d7c9bb7) (w 0x30726a3c18f1a8d 0x30765c785af0db2 0x3c26eec7110f19 0x1fc24d8ddf8026)) (q (w 0xbe44234de180f6 0x48c0504de385f6 0x2864d9864b0176 0x2ee00a84e904d1) (w 0x189c091c2ad04cd 0x20d26f2c6970d36 0x15c006800b001e 0x1a5c15782669bcf))) (q (q (w 0x19c0f44de98d3a 0x4c008847d1bd7 0x2f4415982169bdb 0x18da6f7c7450cbe) (w 0x6645dd4df183ae 0xed4157878c9777 0x5946a34df3883a 0x197c618865a9beb)) (q (w 0x32e2618c05706a2 0x168a65cc057001e 0x159c03489bf09c2 0x267c34c4df780ae) (w 0x16040244df980ae 0x15c33584cb098e 0x36741508b409bf7 0x18145578c790f02)))) (q (q (q (w 0x177c2de8ad5175e 0x31c3e787ea9bfb 0x32bc0a980f90346 0x2e6a6ffc56f0c0a) (w 0xc8a5cdc0cf070a 0x3562700c28d0516 0x3c65b4d5980ae 0xa240f44cb780ae)) (q (w 0x2c2e3078b0a9c07 0x3c006803b0cc1 0x381602b88d90016 0x381e4b38a1f130d) (w 0x1bf4704c4970cc1 0x9f41884e0b8cce 0x1a2706c1d913ea 0xed41db825d026a))) (q (q (w 0x35b2707c0570e82 0x15c4de4e1184fa 0x267e02b899e937b 0x278a034c05700d1) (w 0x15c02549e380ae 0x12602b80488097 0x26fa4f5c05713d5 0x15c50d49bf80ae)) (q (w 0x2cc602b8b309437 0x2a007c057001d 0x15c006400b80ae 0x2ec602b8bb0801b) (w 0x2f525e6c0571799 0x15c5fd4bd580ae 0xfbe02b83ee97f7 0x34e2002c0570009))))) (q (q (q (q (w 0x15c6d74d3980ae 0x36be2d7896480af 0x1a7415786f71971 0x189c41e4e138d2e) (w 0x2a709ce130c4a 0x48a70ac6f70df2 0x9641da4e178762 0x1dfc51d883e9c33)) (q (w 0xf8c1f08068907f 0xf5c1ea80689c37 0xeec0c881409c3b 0x986130800c9c3f) (w 0x197a679c6df19e5 0x291a620c65b1882 0x3b43a2898d13d6 0x83420980511526))) (q (q (w 0x38863a5874893d7 0xe257ac5af15e9 0x2eda711c4a3040a 0x22745214e2587c2) (w 0x1a2713c7430d3e 0x16942d1813509ca 0xf9c1f280689c53 0x164e2db859287cb)) (q (w 0xc9a715c20d06a1 0xde45144e2d819e 0x1b9e3738cee9c5f 0x1a6c34b81c504cd) (w 0xbc41778888838b 0x38c60f2832299df 0x3502547c74f151d 0x126a719c70f0e22)))) (q (q (q (w 0xa1c16a4e358a6a 0x196c10a88e8850f 0x38e603181e49c6f 0xda71dca4b01a2) (w 0x1e3271ec6230c42 0xdc45c04e3f8e16 0x13b46f44e4185d6 0x1fde3fb87be9c87)) (q (w 0x391637e86ff1a81 0x391e38487071a81 0xd42724c0b90581 0xbac1b7840f1a82) (w 0x2222725c41111ba 0x1b3a726c00b001e 0xddc3348e4f9862 0x101c1db4e51841a))) (q (q (w 0x39561bb8e2a9ca7 0xd4a72bcbf70cbd 0x1c3c7044e5981da 0x396e16382409c13) (w 0x263633784951319 0x1d272ec7e10251 0x2a642654e5f85ea 0x398e0a98b409cc3)) (q (w 0xca2732c1e30645 0x371a733c73d0e8a 0xf947164dc783be 0x141c2314e2d80d2) (w 0xcaa734c4770996 0xbb46c74cef99de 0x19a41244d8f8e9e 0x1abc31a4e6b85a6))))))) (q (q (q (q (q (q (w 0x39360068e4c9cdb 0x39be1fa83f71321 0x39ba04ac5670129 0x2ac07a4e6f8c96) (w 0x35646ed4e71831e 0x1a643608b311bb7 0x13945d84e7385da 0x9f44da4e7580d2)) (q (w 0x273c4214e778d72 0x21f643e86d90dae 0x151a73cc3e300d1 0x11f423d850f095e) (w 0x1cfc1d387769cf7 0x23f273ec5a30b4e 0x333e5628ccf0f52 0x25e273fcbdf1551))) (q (q (w 0x18da740c97f0f52 0xe240684e838c1e 0x1d22742c3250656 0x39fc7404e878ea2) (w 0x10bc08f8cce9d13 0x1ddc0698893086a 0xe9c744875f037e 0x3a2e54e80110b52)) (q (w 0x3a364bf8b4512f1 0x3a24747c3d90eed 0x13042618e8b0e7e 0x2a6423d8065153a) (w 0x3a2e00a846508fa 0x261c748cad712f1 0x86a749cd3b12fe 0x3a560e3821b880e)))) (q (q (q (w 0x3a5e4b6848b12ad 0x26044b687bb12e9 0x25e453b89709d33 0x3a6e2ef898094ef) (w 0x24644b981c31259 0x3a762ef89868387 0x25c448b8b031255 0x25d474b8adc9607)) (q (w 0xc9274bc98112da 0x33845f44e9f8716 0x29dc4bf4e979d2e 0x34140684a7792b6) (w 0x352c4964ea18656 0x1e04751c91917de 0x3a82581c9d91606 0xfcc3bb8b0315e6))) (q (q (w 0x2462579c2f90022 0x2cf40e34ea59be2 0x17cc579873d0436 0x168c1d883a70baa) (w 0x276417c807f0b52 0x1c0473d421b953a 0x3a8c4c347018be6 0x2a643968e7a95e7)) (q (w 0x24b273dc0151d16 0xe9474a4ea39d4a 0x3a845814e9585f2 0x441f98e950eee) (w 0x2c0e2ea82f900fe 0x7ac0dc83d30775 0x1c0473d859d1606 0x19d410d87430e7e))))) (q (q (q (q (w 0x1940338a9d0cce 0x119423e8a9908f6 0x86e74582f9002a 0x261a581cd3b130d) (w 0x1a9c6a54be997d2 0x24940eb89109cf7 0x3a2e4ec8637176a 0x17543cf87811605)) (q (w 0xfcc23287010b4e 0x17cc2d34e959532 0x37945618e929d4b 0x169c2d485450e7e) (w 0x3a9403384651d2a 0x5423e8065027e 0x86c03e8a990022 0x3a4e1b783248437))) (q (q (w 0x286c3bb4e9587ca 0x3aa6100894c9d4f 0x2522755c161027d 0x253c4a28ead9a12) (w 0x39ec4a34eaf8402 0x39ee016894d1216 0xab42d48747038d 0x4400688dd027e)) (q (w 0x6640c885a69d63 0x11ea758ceb11d67 0x276459e4eb5802a 0x3ae64ec86369d6f) (w 0xad434b8abb1d6d 0x3acc0328eb1001a 0x54232847d1532 0x3ac610d8eb5095e)))) (q (q (q (w 0x3ad615a82ad0d31 0x3ade4a58d6b11e9 0x2a640328ca90b45 0x44758874308fa) (w 0x10240064eb1802a 0x3af62d3813b1d77 0x2f7c4bc86a312fd 0x3b063c08be89d7f)) (q (w 0x66475d4ec38baa 0x3ac410d8a991d7a 0x3ac612f81c68437 0x3af64bd87a91301) (w 0x11ea762c1e1051d 0x11fa763c4af08ae 0x22f2764c4bf0a1e 0x3b2e23d847f0026))) (q (q (w 0x1d92766cd0912f9 0x15a403b4ecf97be 0x2947554ed18ace 0x3b4e0e482409d57) (w 0x17f276ac7811d79 0x1ec76885a3082a 0x3b5e54c821b00fe 0x261c4c0860f16b1)) (q (w 0x22a25acc97b12ba 0x22f423e4ed986de 0x2ed245ec00f0016 0x1d0c3c5886d0cc6) (w 0x3c00588dd192a 0x3a9675285a90b4e 0x3b6e2b3856900f1 0x3a9276ec5f30b46)))))) (q (q (q (q (q (w 0x2a6476e8465117a 0xe421783509d4b 0x1d1c2b38569006e 0x168a76fca990b52) (w 0x3b7c45e8edb1d86 0xfcc2328ea5084a 0x3a9654c8eb31d8e 0x3b7445e87890b4d)) (q (w 0x3b52770ca991d66 0xbac5474ee387e6 0x17543cf8ee29dcb 0x3b7c45e8edb0b46) (w 0x3b5c7528ee1084a 0x2a64759821b08ca 0x3b7e3aa87489d4b 0x21b2770c1f5135d))) (q (q (w 0x2c64a8be397c6 0x3acc2328edd001e 0x199c5da4ee39532 0x159c23d888d10da) (w 0x2a6423284890b46 0x3ba63d480169dcf 0x3b0c7734eeb90da 0x159c7754ee788ca)) (q (w 0x3b9c76184890b46 0x3b8c54c83f308ca 0x3b0e10d8ea51dae 0x35be23d8d6f1111) (w 0x361a76bc00b002d 0x4f45dc4d878cda 0x15a45dc4ee38b52 0x3a8a773ca991dc6)))) (q (q (q (w 0x160a776c97b0c1e 0x39c466781190982 0x1cfc44985a9173a 0xf6421784350eee) (w 0x6fc3af8465080e 0x333e7528a991d86 0xe9c77385670b51 0x1e2466787550eee)) (q (w 0x2a647528ec31cfa 0xe2419343a78436 0x251c3d489488eab 0x25e43718970999f) (w 0x3a963538ae09cfb 0x251c4a6890b123a 0x2ac0784ec38402 0x24fc1ae892c9dcf))) (q (q (w 0x37666ec89229ddf 0x2472778c201199d 0xbac1944d939b26 0x3bd603f85fc9de7) (w 0x3bde41c845900f1 0x245a77ccaff11e9 0x3aac2d34efb97ce 0x3a541b785091de6)) (q (w 0x326e64d892c9dfb 0x245277dcefb1299 0x3bfe4a5898517ce 0x242a780c71511c1) (w 0x25ca6d2c9451b4a 0x261c4ae89810d4a 0x312448b46a592f6 0x31264bc893d12e2))))) (q (q (q (q (w 0x14f46e6c5691b99 0x3bdc2d14f038016 0x1e044444ef78912 0xad46098de49e0b) (w 0x1d0c0338de89827 0x22f400785a908fa 0x19c6f248bd9532 0x168c59c85451ba6)) (q (w 0x3acc60988bd1db6 0x3b344b74b399532 0xb6c1894c13930a 0x2ce26e9c94f125a) (w 0x169259cc3a70436 0x37960c880750ad2 0x3b362b48bc90015 0x169c3a183b10d39))) (q (q (w 0x263c03b4f078b46 0xec42d4498f856a 0x3c2634b869b0e86 0x3c2e338866b0e2d) (w 0x151400785d51e09 0x3c1c4c78f090f16 0xfcc54c8eb31b9a 0x86e59c83a70436)) (q (w 0x18ca0e1c1c31301 0x16aa1d3cebf13b2 0x11943ca478b8ace 0x2f8a10dc21b131f) (w 0x2ce6007800d0016 0x1fc2124be3992a 0x3c1e1f283269e0b 0x3b62784c51508fd)))) (q (q (q (w 0xbac74a4ed985d6 0x3c1603e8f049d2b 0xcac192837301a1 0x3c3e100894e9e1b) (w 0x1d242fd82f100e9 0x3c4e1b089c69e23 0xc9419182f101a1 0x1a7427587169e2b)) (q (w 0x3c5e75a825d0d32 0x2f062f9870b1781 0x11e20f3c2f903cd 0x2cd44c344798cea) (w 0x97434e4b359302 0x79e17681e69e33 0x3c6e4b686e312e9 0x3c6c36c86d712d5))) (q (q (w 0x3c76005813e9e37 0x2f8e2f985f517c5 0x2af278fc1d71255 0x364c7414f219a8e) (w 0x30145f04f23928e 0x2f944a34f25926e 0x24f4371899897cb 0x3c9e4a6897112f2)) (q (w 0x369462485891e49 0xfe45f24da593b2 0xfe449e4be59e4a 0x2f943c04f25929a) (w 0x3b0a793cbe91e4e 0x8641a98f2986de 0x64c00885fd00fe 0x16a40328beb1a8e)))))))) (q (q (q (q (q (q (q (w 0x3cae548847d1532 0x39ec3be836f1bb1 0x17547934dd993b2 0x199c33a8f2b08ca) (w 0x340c3cc821b08f6 0x2fec46c83549e57 0x8541aa4bfb8016 0x3b045f28f249e5b)) (q (w 0x3b062c4893e97cb 0x2faa797ca990b45 0x64c7554f318162 0x1d3c1008f229d57) (w 0x1e6433a84650e92 0x2fac3338b0f015e 0x11f454c85a900ca 0x3cac5488f2f08f6))) (q (q (w 0x3b0c50e8da4815f 0x351e2d38d4717d2 0xd3c1a68cdd152d 0x17545dc8ec31bb2) (w 0xdc1078d40952f 0x2fa26d2c34f069a 0x351c2ea8f27152e 0xdcc5e94a9780ca)) (q (w 0x2f4e3a38355069a 0x199c33a879f152d 0x2a4423e847b1532 0x2bc39f87470ad2) (w 0x2be10d84650f32 0x1d2506ca0d1b65 0x86c6cd4a9798ea 0x19f43798b129a8f)))) (q (q (q (w 0x3aac2d44d9b99b2 0x6f403a4db38b46 0x37660c7813906aa 0x4bc09c8a9700d1) (w 0x3b0e17880b2952f 0x189c791cef504cd 0x19c2d186970d36 0x1a62795c47d1532)) (q (w 0x271a799c62704c2 0x1e6479549c787f2 0x3445e4f2b815e 0x2bc79586f90dee) (w 0x3c8e791869a917b 0x2512795c67508f5 0x3cd61008d93141e 0x2a4445e8a991819))) (q (q (w 0x1d0c54c872e917b 0x2fa2057c0af117a 0x14fc41c48bd97ca 0x3ce678d877c9e6f) (w 0x342449c4f3b9d7a 0x3cfe2328e889e7b 0x3cde3c68f370b45 0x198a7a0c0af1e7d)) (q (w 0x3b9a7a1c7110416 0x8241a6835506fa 0x9846f44bfb97f6 0x2a64033869d181a) (w 0x187c5e28a9108fa 0x364c6b286389dcf 0x2382754cea90402 0x1e1444286990556))))) (q (q (q (q (w 0x1b6c30f8bc50bea 0x2bc773867a9e8b 0xbdc72f4f479e82 0x3d2609c80749cbf) (w 0x3d2e4a48b2d124d 0x1ec38b4f4d94c6 0xe0c59e83289e9f 0x35943b083a0967b)) (q (w 0x240a1d0cf4d0c66 0xe843b0c92b158a 0x37b45068241071a 0x290c1518bfb167a) (w 0x37a434d860b049a 0x2d8478e80110e1a 0x16a46d9812117d6 0x11f454c806500ce))) (q (q (w 0xe862fa84651522 0x23b400689c1002d 0xe824e0c00b192a 0x12fc5e084c30436) (w 0x2bc33c84af1a06 0xe867a08f471dce 0x16a434b870d1e39 0x2a4423e8a9900ca)) (q (w 0x2f042fa83a10e7a 0x3b9c33c84bf095e 0xe8668180af1e82 0x12fe34d807f04cd) (w 0x2fac0088bdb1e45 0x19403385a9181a 0x2cf6548847d1532 0x23b40068da91c99)))) (q (q (q (w 0x2cd66688b3497f7 0x2efa5fdc00b17f5 0x2f7449a4cd18352 0x2f744a44da9928a) (w 0x36a436c89391e47 0x340c1d08b3c9e8f 0xe867a080af1dce 0x3d461ae836911e5)) (q (w 0x1a727a9c2ab0cc5 0x169a7aac697055e 0x3d5e09f82610a8a 0x298c7acc5ff0e41) (w 0x1dfc74d8f250d5e 0x169a7adcb030efa 0x3aa47ad8bd31bb2 0x1b4c3a387050cde))) (q (q (w 0xca61c1832897a7 0xca43b085bd1e99 0xe0c08e4117822e 0x63c08b80d301a2) (w 0x1c5c2fa85a7030e 0x1d1c39f8bd30cf6 0x3d5c03e8a410ad2 0x1a747aa8de9037a)) (q (w 0x19c26084c30d2e 0x11f423d8a9900ca 0xe843a185691522 0x2bc10d84651e82) (w 0x3bc2194c793022f 0x3bc21d0c7490e9e 0xe823b0c77707d2 0x16a45b087610e7a)))))) (q (q (q (q (q (w 0x11ec54c80650cde 0x2a44057846508fa 0x24e21d0c329022e 0x3cea5e9c9370f52) (w 0x2bc23283a10f26 0x45c5488f2f0baa 0x2f4c1fc8cce8743 0xe825e9cebd1daa)) (q (w 0x1e4c59e4ccf9dce 0x37665488a990b46 0x3762754c0a3006d 0xe8408b80af199e) (w 0x333e77c892e8743 0x376649f8aff1209 0x11f276ac0e316d1 0x1f4606883909ca))) (q (q (w 0x22d21d0ca910742 0x2f4a773c8e11576 0x1d840698bbf1c46 0xca41f48437087a) (w 0x1cfc3bb80af08ca 0x169c2ea847b0982 0x15a423e8065027e 0x45c1d08a991522)) (q (w 0x1a747ab8de89de3 0x1d0c5488ef10d2e 0x19c0328a990ad2 0x1cea778c3a108fa) (w 0x19bc71189d9141a 0x10f4069811f0ec2 0x1cfc3bb83e9086e 0x130c05784650f26)))) (q (q (q (w 0x11f4032847b0982 0x45c54883a10ad2 0x15c40ad856c8ec3 0x1fde3fb81da9c47) (w 0x28341008eb71239 0x2dbc33780d3023e 0x1c5c1f48437087a 0x1a5c34e81bd0652)) (q (w 0x1f403d80750ec2 0x19426084c31de2 0x11f423d8a99077e 0x1cfc3a385690eee) (w 0x45c54883a10e86 0x1dc13340af815e 0x3b4208bc0630266 0xd52194c7471802))) (q (q (w 0x2172107c747041e 0x17d46a343a1940a 0x1c9c13b87208ec3 0x23641078038940b) (w 0x23f2107c74706aa 0x17cc41c4d4795fe 0x83a41cc5a50b52 0x83e3a38da51b2e)) (q (w 0x365e17583710649 0x3ade01b80390031 0x271e1708361138d 0x95c162c2c5051d) (w 0x36862758da09de3 0x1df277ccae31291 0x63c2d34f419e8e 0x3d5e2ef89849e8f))))) (q (q (q (q (w 0x25327a3c1971e8d 0x2ac01b4f5b8b7a 0x251c01689249ebb 0x252401689269ebf) (w 0x2fb477c89469ec3 0x23646a0835297db 0x3d8e69d89789df3 0x3d8c3718d3b12e1)) (q (w 0x1b8c4d04f638efa 0xd3408383549ecb 0x3d9e0c08990820f 0x3d847afcad71ebd) (w 0x3b46a04f699e1e 0x25fc5a4895a9ed7 0x30345b04b4992e2 0x25c27b6c7470b52))) (q (q (w 0x16f44bf4f6f8b7a 0x3dce3cb80ae9ee3 0x3bcc3a481bb1151 0x11ea0ddc2eb06ea) (w 0x3d1c08e4ef38cd6 0x3dd61c3843d1b7e 0x2cbe7aa8da1165d 0xefc34b8ecf1d01)) (q (w 0x2b0477e832517b6 0x289c1758d0b1e8e 0xe1c3a68a9908ca 0x29047ba8a4a9583) (w 0x2cbc7aa869d0ad2 0x312277ec3870e9a 0xefc77e8ebf0eca 0x6e434e8eb89893)))) (q (q (q (w 0x312419281c903ca 0xe1c59a874d1eda 0x19c0328a991582 0x2cf47984ac188ca) (w 0x2b043a185a30b52 0x2a447b9821b0e9a 0x130423e80651532 0x19ac33b86710986)) (q (w 0x19ac75780af08f6 0x2bc23d86710cee 0x8541a644c39ee6 0x1e403a8bfa9583) (w 0x12fc0584b3d80ee 0x2f6c5f585fd0022 0x2c62d185a9181a 0x2fa453b85df1d2d))) (q (q (w 0x29de03f8bd8897f 0x2be057879d0985 0x130e34b8f550e2d 0x3a825ecca9d00f2) (w 0x32624c2ed07a6 0x16c4da4e979d62 0x7940dc82fc9d43 0x1d44e04eb185da)) (q (w 0x3ae603b80791383 0x119475c8a9d074d 0x2bc0df8a991b9a 0x15d40ac87669dfb) (w 0x3412f82fc9e63 0x109c17687010ec2 0x11940df8dcd1dfa 0x1c0610d80af1532))))))) (q (q (q (q (q (q (w 0x1cfc2d185d51ec5 0x1945f48eb11892 0x11f42138a9d00ce 0x1c040df84651b9a) (w 0x86c54c8efd0cea 0x3a22213c0af08f6 0x109c3338d71153a 0x2a646e681bf08ca)) (q (w 0x3d92213c47b015e 0x25c44bc895b0c2a 0x44c1924701930e 0x2a4421341138656) (w 0x1d863be8888884f 0x3862624c2650779 0x1d47804d7187aa 0x25e270cc07700f2))) (q (q (w 0x2b8648b892b15c2 0x5c41e86af18c9 0x3a2454e8847111a 0x2a642b480af08ca) (w 0x109c23d866f0cce 0x3ac639f80af1d1e 0x27021d3c465074d 0xe9c54e8f551782)) (q (w 0x2a642b4874308ca 0xe9c5ec8e88874f 0x15a43a180af08ca 0x3ac47638a991d92) (w 0x270678f8916874f 0x2f064ec86371d16 0x109c23d867508ca 0xe9c3978eb1074e)))) (q (q (q (w 0x2bc7478a990e86 0x338c48443a78e7e 0x2f6617c8e188e5f 0x188c74b82110019) (w 0x198c1ec8b969d17 0x3a5e31185451d12 0x3a5c745c2f91d15 0x30342d181eb1dd6)) (q (w 0x3b1c033866f1b9a 0x119423e847b1532 0xe9c05784270436 0x15042a286629d2f) (w 0x24dc0eb89889d63 0x3b1e4bb89251222 0x3a0c5f086a71381 0x3a5c333847a9d93))) (q (q (w 0x3d14257849a9d2f 0x1df2775cbc50436 0x5c4448efd90fa 0x3c7c54c8dcc9e3f) (w 0x3d16284847c9e3f 0x3c7a7b2c3a70b46 0x3bac0578f650baa 0x19a46cd4f1f9d2e)) (q (w 0x4ec1de4d9b8cce 0xbe4132800d1ee7 0x2f140148d9b1e3e 0x366e057821b1d2e) (w 0xd5c1ae83531121 0x1a274bc0370072 0x168c2d28509026a 0x3d8e7b18b029e3f))))) (q (q (q (q (w 0x11947744f758baa 0x3bdc6318dcd10da 0x11943c88be29dd3 0x318c6e68ee900ee) (w 0x2f8e05783a71dee 0x21b45f18b3f1111 0x17546318dcd1086 0x366c1d380af1dee)) (q (w 0x97c6a78f3e97c7 0x86c79b85f3001a 0x20e409d8be305f2 0x20e63cc80af074e) (w 0xbe4631cd711e3d 0x353c2ea8f3a9a9f 0x2f8c1d3821b08ca 0x353e6cd8839015e))) (q (q (w 0xbe41d3821b18c5 0x261a5f1c0af17c6 0x3d8a631c97b176a 0x17546cd883908ca) (w 0x1e7c6a7483997c6 0x361478148399072 0x2f8e2fa82fb027a 0x31226a7c1970165)) (q (w 0xeb434e4c4985f2 0x1a62774c5a91ae3 0xbec1d48889150a 0x1a5c54288889e3f) (w 0x1dc4e14f379b9a 0x22221d4c2fb0752 0x270e42180171656 0x5ac4e18d4f1e05)))) (q (q (q (w 0xef412e826300d2 0x31246d085d50752 0x2ee20b5cee90b3e 0x3cdc2cf83b705f6) (w 0x2bc10d87990baa 0x211a1d4cf651072 0x1a5409e8e131be2 0x1d141da83b71776)) (q (w 0x86c23283a90c16 0x3d9441c80af084e 0x270e17c8b8c8753 0x86c4e18f2b0751) (w 0x1a21d4c839015e 0xef41ebc25d07ae 0x3ba42cf85d51e3e 0x1bd41eb8698971b))) (q (q (w 0xf5e7748509171a 0x2d963a2859f16c9 0xd540eb89891121 0x211c01c8037107a) (w 0x1d145b28dcd1116 0x31221ebc3bf07ae 0xf5a41eca9d0b3e 0x3d9441e83a7084e)) (q (w 0xea410d80af1072 0x1b4c37a876087af 0x37342d483ad0d36 0xea41eb84790a12) (w 0x3d9441e85d5074e 0xea610d80af1072 0x3d1426187850d2d 0x20e47b283a71b42)))))) (q (q (q (q (q (w 0x3ae21ebcd9b0752 0x1cf45b287771b9a 0x3d9441e846507ae 0xea410d80af1072) (w 0x2f8c75c43d79b36 0x386c41e816b084f 0x5ae2328ee90a12 0xeb434d87850e2d)) (q (w 0x37342d4807700f2 0xea41eb816b16ca 0x2bc10d8f65107a 0x5ae41c8d9b074e) (w 0xbec59e43a98f42 0x167c66c83b70cd6 0xeb46e68d6e875b 0x86c05789c302d6))) (q (q (w 0x3bac21343ad8752 0x270c23283ad07af 0xeb61d4821b015e 0x3362213c74b0eed) (w 0x97453287971e16 0x168c714807700f2 0x270c21383ad0912 0x5ac1d380af0436)) (q (w 0x3ba430f8b3c875b 0x20f41d38a991b9a 0x11941eb821b015e 0x2bc41e83a9075a) (w 0x142477143d78436 0xf8c1f080690f1e 0x2bc10d883d07ae 0x3d941d6816b074e)))) (q (q (q (w 0xeb679c8c62815f 0x3bcc2ea84650752 0x5ac3cb816b015e 0xe9c797816b0f3a) (w 0x24e457f88fe815f 0x36847aa800e82d7 0x3dd21d3c567181a 0x85c75843a988ca)) (q (w 0x1f721ebc015001e 0x152a1f1c6ed0766 0x24dc66085bd16f2 0x22ac4bc89551d8e) (w 0xe84764892511b6 0x30643a8874905ae 0x245223cceed0baa 0x24a44c189771d4a))) (q (q (w 0x2d9c1eb829108f2 0x116c2b384650ea2 0x19c7a9826887af 0xf5c17683b508fe) (w 0x116c22b80150436 0xea433486670e5a 0xeac22d8e868753 0xf4c22c85670b52)) (q (w 0xe9c2b38c0d0752 0xea6057845908b6 0xf5e2ea84651e75 0xb161ea82550589) (w 0x3cfc3cc83a90f45 0x2bc22c845b074e 0x207223cc79f0753 0x28942bc849118ba))))) (q (q (q (q (w 0x3af479c863b186e 0x3c28e84790ada 0x1ddc3a083b504aa 0x11fc13683e1093e) (w 0x111c10d846500d2 0x116c1d38c0d0baa 0x159c2d481350752 0x198a1f0c0af08b2)) (q (w 0xed413482ab055e 0x19e41ec87770e82 0xf84033847708f2 0xe9c22b80150436) (w 0x2bc22c83a908b6 0x22f21d4c3a90f26 0x19f4169844506ee 0x2fa47948be487c3))) (q (q (w 0xf861a483e10cd2 0x19d479a836f1e4d 0x17541a483e10cce 0x57c606816308ca) (w 0x159c2d4801317d6 0xea422c845b074e 0x1e643d1821b015e 0x116c22c83a71e7e)) (q (w 0x19bc7b4415f815e 0x16a4765879f07ae 0x1ddc3a78793181a 0x16a460683a702c6) (w 0x159c00983a902be 0x57e057845b08b2 0x25e21a4c6a7128d 0x57c2d143a98c1e)))) (q (q (q (w 0xf5e05784590ace 0x7942328b931781 0x19cc00a847f00ce 0x2bc22c845b074e) (w 0x1e6c1eb86650ce2 0x19465443e187ae 0xf5c1f0867108fe 0x2bc009856708b2)) (q (w 0x11946c383ac87c3 0xeb622d8457002a 0x9a41da83bf1d9d 0x3a04335847f00ce) (w 0xbcc1bd834d0432 0x115e00a8465075a 0x115c33b866d097d 0x1754232800f0a8a))) (q (q (w 0xe9c1eb821b1dea 0x159c60683e108b6 0xf5c3cb80af08b2 0x11e62a2871488af) (w 0x1d340f28b831e19 0x3da4032806705d6 0x11947408ebf08fe 0x8645748eae897f)) (q (w 0x4c1d684bf0cd6 0x3ce45ac43ad802a 0x11e41d686770cda 0x3a444bf43ad8baa) (w 0x86c53b83ac88f3 0x116422d83a707ae 0x1e5c22b83e1015e 0xeac0b1421b87ae))))))))) (q (q (q (q (q (q (q (q (w 0x109c2d48c0d1dbe 0x58c10d85a282c7 0x159c22c845b07ae 0x2be4c780af0026) (w 0x3c320b1ce1d0771 0x1d64222421b85d6 0xeb654f886c8757 0x25aa1ebc3ef1e19)) (q (w 0x3afc3b143e19542 0x3c09d85aa884f 0xab413444578ace 0x359a22cca390776) (w 0x139c00744bf80ce 0xb740f781b48ccb 0x7be75a8ba0836b 0x34fa338c6f91ac1))) (q (q (w 0x1d1c1de467385e6 0x1d661aa88908e5b 0x1d862b3856900e9 0x38b23c2c00b196d) (w 0x141db478f870a 0x163a082830e82 0x16ac0b7850b0ba5 0x1e6e09e8489076e)) (q (w 0x1a23eec4d30b45 0x16942d1813509c2 0xacc38b48398ace 0x9940e384eb0d32) (w 0x150c261483d953a 0x22f627684630d2e 0xbec4f04b658ace 0xebc27385aa93c3)))) (q (q (q (w 0x139e7818488875f 0x394a5b3c5bd12b5 0x3c6c3bf4b8d85e6 0x1d1c34883ba9743) (w 0x2e325e0ce290b4e 0xd844974be39c3a 0x5e40814be59216 0x7ce0f98cbc8207)) (q (w 0x2fa61b3836b11e1 0x1692081c1830205 0xdbc77c4beb8266 0x24c2631c07500ee) (w 0x2d0a654c91f06ba 0x1c9a19cc48b0672 0x185c3204b43857e 0x32f60678322996f))) (q (q (w 0xd3a66cc0eb006d 0x37142d14d3f9c96 0x6d26a7caa10b5a 0x1efc40087ad04a6) (w 0x16f45d78c7d0f86 0x94e16c873a836b 0x1b463788170806 0x89c0c2829d1a0e)) (q (w 0x14b43dd85d10d52 0xdbc1a64d6195ba 0x1cfc3ee4d6785d6 0x2a8456c89e50b5a) (w 0x27943a38d4e93cb 0x1b9461e83ce93cb 0x1ec4408877d0f02 0x11d435c86329adf))))) (q (q (q (q (w 0x171c66f87669b37 0x331c70887669b8b 0x37c655485bd1376 0x2da440b82e70805) (w 0x27c2bc833500da 0x100e2bd873b0302 0x2ba40bc2811051 0x181a414c465163a)) (q (w 0x20c44c885571b3a 0x146a02ac0551366 0x26fc7144b1d89ca 0xcc01886449c27) (w 0x1ae46bf8b368067 0x38b612e80689aff 0x15b4729c5050c65 0x18944504e8788ea))) (q (q (w 0x3a460aa86089143 0x15b275cc5570c11 0x4d47164ec78c62 0xbb4716c3b7076a) (w 0x100c3c04ec99ab2 0x1ba43758a550066 0x100e30685df0efa 0x181c765c82d0aad)) (q (w 0x220461e4ee38f8e 0x177c61b8402987b 0x296435d80548807 0x26ec6bf8aa900b6) (w 0x38b47128e789dd3 0x11d427f86329cf3 0x36743e3882d0aae 0x26c2775c6050c06)))) (q (q (q (w 0x15bc302860304da 0x19024d8c5ad137e 0x32e2776c6e90a42 0x3bb44d84cb98016) (w 0x16b42b6860309f6 0x1aec15080549363 0x1df43c08c790d72 0x1c647b789bb1552)) (q (w 0x21bc45388d7093e 0x177c201879f12e2 0x96c76244038cfa 0x1ba424786408cfb) (w 0x3bb617d879a9d8b 0x2a744e184e51c39 0x189c17c8bcc9de7 0x9740f1828e979b))) (q (q (w 0x3c621edc3db059e 0x2bda2cbc7430b2e 0x1a277ac9531ede 0x1a726edc2ed1bb6) (w 0x2a781cddb09ca 0xe5e17d879b072e 0x256a3cdc4e51539 0x256a786c971169e)) (q (w 0x1042554f1f95ee 0x77412d828e9e4f 0x96e16d8b4c83bb 0x1a62794cab51255) (w 0x2ec2795c2570e7a 0x1894276846315e2 0x3cbe37c8f3295e3 0x390e00a86251c85)))))) (q (q (q (q (q (w 0x189c68e8f2f0019 0x3cce71188369e5f 0x3cd63b183471eb5 0x9744f081dd1115) (w 0xf6e36183da9e6f 0x2964775cb671dd5 0x227c306871900b6 0x100c2ef8675119e)) (q (w 0xe0c39e8324913f 0x3b240328e7507a6 0x1df43c086d307e6 0xf6c17689f70392) (w 0x177c201889f0c1a 0xf6e20186751dea 0x30f244fcd7f1be1 0x30dc44f48cf9986))) (q (q (w 0x177c3068a550066 0x152c3b3489f85fe 0x1e0415083fd1ede 0x254c4a28cc30efa) (w 0x227c46b88a710de 0xf6c2ef84030cea 0x1ff462a86bc87fb 0x27dc13d8781199a)) (q (w 0x3c344a6860d14b2 0x22dc473897112b6 0x19d438c83db07fa 0x9ee34085df0806) (w 0x1cec1edc3090ae1 0x11cc4fb8df107fb 0x30dc7758d7f0c1a 0x295402d803314b2)))) (q (q (q (w 0x152e30686750e32 0x76478f85051e65 0x3c34495847313ee 0x152c43f88e712b6) (w 0x1a0433a87190c1a 0x14bc2928b528a97 0x353455c83b30dda 0x2ebc3be87810542)) (q (w 0x254c4b889231982 0x9ec2a588d710de 0x177c20186750e32 0x3874716427b8d02) (w 0x149617984070767 0x22c042848b0951 0x12a617a8590810b 0x1aec31a82790ec9))) (q (q (w 0x164659f89548a97 0x1af61f98019126d 0x1e0424189d503da 0x29540428add149a) (w 0x29642458b7b01aa 0x24c6b740858b22 0x152c5508acb02ba 0x25ac35386350f4e)) (q (w 0x235c453886f12a6 0x9ec38089d9010a 0x1e7c20186750bbe 0x9ee3db8f26810b) (w 0x902201cac50081 0x169a245c38303c6 0xeda2c8c5a315de 0xbe41dd4701855a))))) (q (q (q (q (w 0x4d45988f2e8ffb 0xbe44e183bb0322 0x122404a888904ca 0x19d454d895c913f) (w 0xba417389aa94b3 0x323a577c46d0e76 0x220c4758d6d0b5a 0xbfc3b38b53872a)) (q (w 0x33242d6860d1b36 0x30f604289731232 0x2d3c35d8b531a45 0xbfc61e867512ba) (w 0x2144b9860d1b36 0x35b25a9c085130e 0x2a8456582790b8e 0x2fbc4bd8d9b0c6a))) (q (q (w 0x220c4758b53113e 0x2144c389730c1a 0x2d4e1e982ff072a 0x75c23683030369) (w 0x257433a89191d46 0x220c4758cc115ee 0x18346cd892d1176 0x2bc474b41b59542)) (q (w 0x270c2cc8165027a 0x6d47778407171a 0x26144148aa112f6 0xe544c389730c1a) (w 0x16b40428b53125a 0x16b40428987160e 0x2fbc52c8af2987b 0x1b043cd4a59930e)))) (q (q (q (w 0x25470e88890f37 0x30f452c8489113e 0x2144b9860d16a6 0x296656989aa913f) (w 0x11b452c82e71aa9 0x1d8c45d8ec70c6e 0x220c47583c71572 0x22044b9860d1b36)) (q (w 0x261c569c5bd0ece 0x1e7c042889f129e 0x2bce129893e913f 0x7d41a081751bfd) (w 0x28e449f83f306c2 0xf4c17f85d5171a 0x2bc4797888896a7 0x167409a813d1662))) (q (q (w 0xbb41e98bbb16a6 0x24b41b381b495e3 0x2a84302897b15e2 0x18344c285bd1052) (w 0x227c2ea808512e6 0x21448c8987072a 0x6d4569894e836b 0x25ca0dac085130e)) (q (w 0x257444f85d51546 0x1e7c04281b50cea 0x59c0b48326810b 0x6d67b78a6282d3) (w 0x71a44fc96d12e2 0xd743e44ad384ca 0x2bc642682408f93 0x1cec14e81b31b69))))))) (q (q (q (q (q (q (w 0x80c72d4b538efe 0x30f659589708407 0x25fc4b68e9b1dd1 0x315646f8877115e) (w 0x2caa647cd09113d 0x323c62a4d6f9d3a 0x31560428679093e 0x1b460588071685)) (q (w 0x35b45778ab89687 0x1d943b182790b8e 0x24b40498764991f 0x1d8c2808c8e8127) (w 0x220c47582ff191f 0x2cd4357860d1176 0x25cc0428981146e 0x28dc0498c55130e))) (q (q (w 0x261c35789730c1a 0x24e0428c551302 0x36b259ac1e300d1 0x33c4cf4c5587e6) (w 0x1d563a787770eaa 0x36d626e84e10939 0x8723eec7dd08a5 0x122c7788e9503ba)) (q (w 0x26fc3b981e3059a 0x37c61f4874f0b92 0x6a40b88e711731 0x1d544cf82eb019e) (w 0x1d3c0238df10eee 0x3c526f8c38307d2 0x1d3c4df85cb03c6 0x376a6ffc38307d2)))) (q (q (q (w 0x2a2a6edc135177a 0x376c0668db309da 0x1ddc362899f0d8e 0x2d7a6edc3e90e9e) (w 0xbbc6ed4b5f8d42 0xfa43a783250646 0x28063708a009bb7 0x22e43be89b90eb6)) (q (w 0x229c4b685df11f6 0x18d44fa861111ae 0xc943a38dda8eb7 0x1a843ad81c91cb7) (w 0x127c6f88dff0eee 0x21433d83830cf2 0x1d6e049874f07d2 0x8741558773051d))) (q (q (w 0x122c74a832505de 0x17244df81e3059a 0x3a8e1c183e90e9e 0x44410e82b10889) (w 0x1b3426482cd0916 0x345c54c850d08ba 0xbc47b682ef1516 0x34146cb83250646)) (q (w 0x3a8c3bb8b7d16be 0x1d3c1f48383008e 0x177c5f64ea393b2 0x2d7c5378d971d8f) (w 0x27647518dff0eee 0x19ec1f483830eb6 0x24c3a780850cf2 0x3a8e0f183248eb7))))) (q (q (q (q (w 0x1d3c1f48b5f0eed 0x20a43784b5f9cb6 0x1524378c60d0db2 0x268a72dc6d90e42) (w 0x181430484750bca 0x47405a819d0aea 0x127c2d68c930236 0x13224d1c8af11be)) (q (w 0x2cbc6d08d171b6e 0x2bc3bb873d0e7e 0x179423a80549b6f 0x18d40ec8c81166e) (w 0x5240d4811f016a 0x268c6db86a1133e 0x18341c68047093e 0x249c457887711be))) (q (q (w 0x15637586e90da6 0x7bc41e840b1dad 0x21343a0873d1c1e 0x1cfc5b286991b42) (w 0x20f63bb8b1d0e7a 0x21444d980e11321 0x18d459b814903b2 0x252441e86a1133e)) (q (w 0x26c46148c91156a 0x15426284c11d36 0x127c36986e90dd6 0x22bc43b88df0c1a) (w 0x3a6c3be4055924e 0x2efa02ac05501c3 0x130c3a18db3087a 0x2bc28d84c50ab2)))) (q (q (q (w 0x286c02b85c909ca 0x1561c6805507b2 0x1544ba8e9b167d 0x19ec33c80930eb6) (w 0x213434d4055810a 0x345c2b082410a72 0xb3452486f103da 0x1d6c2e489bf0d8e)) (q (w 0x19e4049838d008e 0x1bc602a80850cf6 0x345c264848114a1 0x1ddc39e873f165e) (w 0x19e40498047015e 0x1bc402a80850cf6 0x1bc43508e5a8de3 0x21433d8679008e))) (q (q (w 0x1d0c05846f180aa 0x146c2ac84c30e7a 0x15c2e484e5015e 0xf6450d83eb07da) (w 0x21433c80930de2 0x18140a9852687db 0x1bc62ef8c910ade 0x20f62d689bf04da)) (q (w 0x3d9c3c149a381ee 0x177c648829118ba 0x1a6438b848f0de2 0x9b41668241109a) (w 0x1bc636c838d01ee 0x10cc38b8e7910b5 0x216e0f48241058e 0x8f438b82b50889)))))) (q (q (q (q (q (w 0x2d0a4d8c1c70d32 0x15343598783053a 0x169439387230baa 0x9040b9812f0572) (w 0x216c4d8884d04c2 0x1bc403481490352 0x22452a838d043e 0x294430680330db2)) (q (w 0x36843a08a4903da 0x2c743bb873f0e7a 0x1b645c289f484c3 0x29544d182608de3) (w 0x286c2e48b1c84c3 0x7b437886a104c2 0xfb426284c11492 0x24c1c680470eb6))) (q (q (w 0x154042867b0cf2 0x3544ea86bc84c3 0x3244762848d0f06 0x7b437886a30bbe) (w 0x29540448a4914a2 0x19ec33c838d008e 0x15436c860d010a 0x21bc41e405584c2)) (q (w 0x12040ce802284c3 0x15ec06a8579023a 0x267c0d48ce48047 0x11c2ef8023015e) (w 0x102c4764023871a 0x1d0439e8e0f03de 0x28ac46e8abc87db 0x36841f68da906a2)))) (q (q (q (w 0x3a9c39e873f0e82 0xfb61c68b1d1436 0x1df44dc81811401 0x15c423688b9146a) (w 0x267c0d48b99016a 0x15ec13080d507da 0x8c26284c10bbe 0x235c1c680f7093e)) (q (w 0x1e92011c96d114e 0x9862298ae309a6 0x8c1f6c5df1e71 0x19ec33c809300aa) (w 0x2d944454023810a 0x3a3c6e68a9d0e7a 0x1af655a894a80ab 0x165c79b86251179))) (q (q (w 0x165e1ec89bf059a 0x27d442880e31921 0xaac0de821c8de3 0x249c55788fe8f4b) (w 0x24741b488f4907b 0x17944cc8b529117 0x1a5a45ec52d123a 0x268e68b85610a72)) (q (w 0x2142d68d091079 0x216a41ec0230eb6 0x3c5c00684e7006a 0x383c0f7842f11ba) (w 0x286c75387410e7a 0x249c55a894890b7 0x383c205885a9363 0x1cfc39e8da11436))))) (q (q (q (q (w 0x22f43be485b9d4e 0x36414e8b68917b 0x324407f805d0f06 0x23d444580c30bbe) (w 0x292404488bd156a 0x216c4d886d914a2 0x1cf45b28a550066 0x2bc41e860d1d4e)) (q (w 0x87c049875b0046 0x2c207fc0850cf6 0x130c39e87431d1e 0x19c2728b1d0ab2) (w 0x20f407f80b180ca 0x2bc04980850cf2 0x20f669288fa81ff 0x35ac58d827918fd))) (q (q (w 0x2ddc66280bf1172 0x216a45ec36905b6 0x3684261885b89ca 0x35f46d088ec8987) (w 0x383c39e873f1d6a 0x22f2500ce1b0eee 0x251416d873b0c26 0x21bc45388d71402)) (q (w 0x23ec41e80b112da 0x21433c80ff1246 0x2bc011875b0126 0xda46b0877c8163) (w 0x21dc45788ff12ea 0xa646b940ff91be 0x89c63e808308da 0x1a8c3d489ed167e)))) (q (q (q (w 0x29445248aaf11fa 0xa6652a80890066 0x2c604280b107d9 0x2924423824d13b9) (w 0x1d1c2b3856913da 0x18d40e482610e86 0x98649389250d46 0x38207fcf1b01fd)) (q (w 0x1fd456340e19e36 0x89c45c842b1896 0x114c3918a511e72 0x2314492856d0d52) (w 0x3fa423cf1b124e 0x3fe78d88470532 0x276407f883d1245 0x162c2d689bf0d8e))) (q (q (w 0x20c3fb42998d42 0x1c8c6348a4904e6 0x3274462885d0c6a 0xf42041c60d124e) (w 0xe543e18cf91026 0x1d7c4d8847510a2 0x21dc46f899f0292 0x18d40ec8369115e)) (q (w 0x183459b86a111fe 0x1a844cf81490106 0x24c3ad80230162 0x204e042867b043e) (w 0x1f0c3fd86f103f9 0x29240e881d90526 0x2243918cd30066 0x183452a89f5166e)))))))) (q (q (q (q (q (q (q (w 0x20c40986f18db2 0x1a8410f899f0292 0x19ec049875b0162 0x18341304083810a) (w 0x1bc42df80fe84c3 0x984070860d043e 0x1a842c580831e36 0x1d6c01180b10532)) (q (w 0x20e042867b0126 0x35ac58d827908d1 0x24d416c8dc301b6 0x4d45e085d5171a) (w 0x17445e8945137a 0x21bc45388d70186 0x1b1c4cf836912da 0x23ec4b686a100b2))) (q (q (w 0x1d6c01182991246 0x24c04180850162 0x10ac3fa889481c3 0x1dfc27d8a3d1896) (w 0x1c84391845315c6 0x276478d896b0c66 0x20c453896d01c2 0x2142c580b10d42)) (q (w 0x19ec2cb86bc8107 0x18343ad89290126 0x20c057896f010a 0x13b442d80548163) (w 0x2144319405580aa 0x15435e40e193ea 0x24a4049867b0162 0x25bc042860d0eb6)))) (q (q (q (w 0x24ea02ac0af0106 0x2f045c685d515fe 0x183407040b1826a 0x183405886bc81c3) (w 0x267c36385cb00ae 0x1d6c494809300aa 0x20c4b780231202 0x1567ab8b3e8047)) (q (w 0x25da058c7ff100d 0x20c4b7802300aa 0x19e46f8867a8047 0x130a02ac093010a) (w 0x3a3c39e873f16ca 0x3fe34380e08107 0x2d7a130c0bd10a1 0xfa41c180551bfe))) (q (q (w 0x24c042867b0e9e 0x15601189730c1a 0x264214cc25b1259 0x11a636e871b19ae) (w 0x2c92261c5270af5 0x11a44d5899103ee 0x3844d98ab90bc2 0x31450184c31852)) (q (w 0x23ac2b6856f08da 0x3dc30688bb1106 0x9b449685ad18fa 0x11a64c08973137e) (w 0xc54293c6310ae1 0x253c14c89728b2f 0x21433d84690106 0x2bc02a80230126))))) (q (q (q (q (w 0x24b469289048533 0x165c06c80e088d3 0x32343db80450202 0x374c16d80bf0782) (w 0xda42348083129e 0x87c14c89050186 0x24c33c849f0cf6 0x25cc45d888311d6)) (q (w 0x1544968085130a 0x1c8a022c0af0046 0x20e36e8b250526 0x267c0a4860d01fd) (w 0x15449680450d42 0x25cc45d88eb0126 0x31f40ed40458046 0x20144d587d518ba))) (q (q (w 0x9cc15f81af1006 0x3af439189af08da 0x220c4758b450106 0x25ec36a86a31176) (w 0x19ec10f80451302 0x8e042802312e6 0x2282022c73d064d 0x8fc19140558ace)) (q (w 0xe9a042c3890236 0x1da049c62509da 0x2b7a07fc41d179a 0x25e2080cf1d001e) (w 0xcdc39d42998b7a 0x1e6401143378c8a 0x251c2c48936874f 0x25342c4893c88d3)))) (q (q (q (w 0x1bc65988d1c8b2f 0x3bb23adc50b0b55 0x12fc4ce47b78ad2 0x1d0c31382670ff7) (w 0x1c2c03f86970d36 0x1642133c4eb0046 0x1fea2c8c0650a32 0x164445886d10e86)) (q (w 0x8c38584eb04ce 0x165a133c07d074e 0x3afc20987fb9552 0x2d8479047ff93b2) (w 0x3b6c2d58edd02ca 0xddc3c684a90a7e 0x8c3ff87fb00fa 0x99c75f89d90cf6))) (q (q (w 0x3b4c7364267874e 0x3401a80170c1a 0x3c00588ed11b2 0x105420b8433085e) (w 0x1ffe6b287628ff7 0x3402409c2cd0889 0xd3241ec78d082a 0x1e32423c3771cbe)) (q (w 0x1fee33d80230ff6 0x252242dc3a704ce 0x162449c48a1857a 0x6d60da896c914f) (w 0x20f245ec3831e0d 0x20f6133802310b6 0x216e1c181df0645 0x2316005800d1a4d)))))) (q (q (q (q (q (w 0x2c9445381ed108d 0x231446bc60d0d5e 0x22843b186a11c86 0x12fc2d6870d0da6) (w 0x26c64628aa8933b 0x1d8a4decf5b0ffd 0x323c59b48d791ae 0x1abc51b8033068e)) (q (w 0x3dc4044860d14aa 0x2544d889bd11ae 0x1b4c33d81b5133a 0x8c41e870d0f0e) (w 0x165a46bc3a704ce 0x9cc391499d8c1a 0x28435986351363 0x123c246899113aa))) (q (q (w 0x24f41708b1103f6 0x7b42408055108e 0x31a40b986411052 0x253464a860d164a) (w 0x21fc45b88e712e2 0x1c343c388d712fe 0x19ec011883d0da6 0xa62414c3a704ce)) (q (w 0x1d8c2d68f710fba 0x283462147dd9d7e 0x3b44194846903be 0x1d0c2b38569041e) (w 0x6d403d86d30fba 0x19ec3fd8c970e26 0xe9c41489d904ce 0x93c05882be836b)))) (q (q (q (w 0x1c84391851f0856 0x3a0435486830d0a 0x25344bc86d50106 0x3afc0da897f12e2) (w 0x87c2c5882913b2 0x472058c3a70cf6 0x27520c5c18b032a 0x13ac45841b5891a)) (q (w 0x93e209878c841f 0x26a2133c4eb1139 0x1ec38944698502 0x118c03c451f80fa) (w 0x3c2341c5430a7e 0x78c6cb47dd86e6 0x20a630689228ff7 0x8a41ec5011ca5))) (q (q (w 0x1e32058c0b10f26 0x14fc27848d78842 0x9860628260937b 0x27562d18df50b55) (w 0x27921acc3591251 0x1e8405849dd8dc6 0x36243128ea893cb 0x17ec17581bb0e92)) (q (w 0x36920ddc3750e9a 0xe2500c2eb1c96 0x7244fb4a51836e 0x1b4c7138d0a94ab) (w 0xbac51a8ad507e6 0xe1c5158a0109d6 0x2af62b3856905d6 0x2af445f81b70945))))) (q (q (q (q (w 0x6ec2b48567167a 0x6ee1c387790e9a 0x22fe74d8bdd1271 0x6ec55ec7791a12) (w 0x34244ee89748377 0x2a8a4eecabd06ea 0x1de468489571d36 0x3ab40dd89dc958f)) (q (w 0x27940588ac70cee 0x2b7e15e898093bb 0x2c44f289dd0f2e 0x25fc6b7898693bb) (w 0x83e2c8820e9687 0x2d225a9c7971685 0x2d4a5a4c95b08e6 0x27764f280b113ba))) (q (q (w 0x25725a9cead129d 0x2d3c4ab4b5f88e6 0x22a2352c6a51a12 0x3476b4b4f9d52) (w 0x3c6c36a897a96c3 0x27744f28eae970b 0x2b1c57b895c93bb 0x323628c86d09783)) (q (w 0x261a647c07d1e9d 0x87264bc97f0db2 0x3afc3524cd38562 0x2d9c5ad8f708d4b) (w 0x19dc4f28bc11692 0x2c24eec9dd0162 0x279444f89dd0f2e 0xc9405380d093bb)))) (q (q (q (w 0x27724f2c28b1c02 0x2a8a058c0b10f3a 0x2e7408a49dd8bbe 0xb5c4e9832696b7) (w 0x2f061c9875c96cf 0x296052816101a1 0x159c2518a511495 0x1a2251c2eb0ad2)) (q (w 0x16043ae4a4b8512 0x2b7c563874d0162 0x142c45e4cd78f42 0x390c1a78ea913aa) (w 0x3ce41f981bb0bf6 0x2d4c56f85df146a 0x128c3d084bf191a 0x3396175874d19ae))) (q (q (w 0xd3c2d280ab1679 0x3ce41f980950bf6 0x177c25182eb146a 0x2b7c66b8abd19ca) (w 0x335e3d08b530e9a 0x2d0a672cc970ef9 0x134266bc7a119ae 0x33e639f8d031a52)) (q (w 0x34062c080470eba 0x2b7c2de8d091e95 0x24aa685c7a119ae 0x342c4a68d2584b6) (w 0x1e8444f4cd799ae 0x3aba66bccd71a17 0x2b7a693c387071e 0x349c66b4abd957a))))))) (q (q (q (q (q (w 0x131a66bc7970f42 0x1a72693c4810a92 0x2cb26b0cf551482 0x2be44ae4d6f9ede) (w 0x34257cc98112e6 0x128c3a48327161e 0x1b32587c37505d6 0x3a6c61f4d738a1a)) (q (w 0x37c6484c3f91fe 0x34de2408d369afb 0x2cfa66bc79d19ad 0x18f439d4da58bbe) (w 0x177426c4db78efa 0x190a22ac4550af2 0x2ffa26cc6dd03ee 0x13644d54bff871a))) (q (q (w 0x37364d98ab91322 0x1f0269cc28d1a71 0xbb46f14187830e 0x10ae27a842a8f83) (w 0x3b9205dc07f0175 0x1d0c19444f586de 0x2f563138bd48653 0x72a6d8c2eb1b61)) (q (w 0x1d3474f41cb86ce 0x2b9e3118ae69ba7 0x2e1208bc135022d 0xb342454b858c76) (w 0x3fe38680fe8917 0x37926f1c0151bdd 0x1e46314de58332 0x211e208884698c7)))) (q (q (q (w 0x1362462c00f1189 0xbfc5f344d98c32 0x344e1768d1297cf 0x2fea5cdc0631735) (w 0xbb422c4bfb801e 0x2f663a28bd888b3 0x128a500c36f1401 0x21341e244a38e7e)) (q (w 0xf5e3a783d6878b 0xaea1cbc13d072d 0x289409342bb8112 0x331e61b8cc6824f) (w 0x2e126d8c3dd1b61 0xf9c5cd4b858e32 0x2f6617d8bd89737 0xf5a1e2c3c503d1))) (q (q (w 0x186468c43d785d6 0x1acc0ec89f49a33 0x26cc62e8c709bdf 0x15826f8cc291bde) (w 0x344244df58a26 0x2db26ffc00b001e 0x30442fe8197031a 0x2db62c080470cee)) (q (w 0x2d4a713caaf1209 0x394e3cb87a1156a 0x394e7298ab51289 0x18344a28d6f12e1) (w 0x1af46b7ce530f3a 0x1af66b7896f0c1a 0x2c1e39d8b0716cd 0x249c3cb8b2b1259))))) (q (q (q (w 0x35be66b85d50f42 0x2af63cb87a11579 0x2af4672cce5130d 0x1e5c3d08cd70baa) (w 0x146434d4abd8f3a 0x14f445e85a91482 0x35047548009053e 0x1d245138625032e)) (q (w 0x28d40dd85fb07e6 0xe1c2518ad51e36 0xbac66b8bdb14ee 0x6ec79c429f95be) (w 0x2b7c563829f16da 0x2af46728cd70baa 0x1e5c3d08cd70baa 0x1e5c3d08b530f3a))) (q (q (w 0x342a0ddc17d1ade 0x6ee35e81bb0f3a 0x92c12382a50439 0x260c15e897c853f) (w 0x6ec3c98799054b 0x1e0461488ce8bf7 0x328445988e310f6 0x22ce568856e8d7b)) (w 0x260c3cf8b2b12f9 0x252c7ab896f0d7a 0x6ee0dd85fb130a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,3652793136153727483908),(2,9039904515644231999642),(3,8892402627248079167657),(4,10403119255),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,855784545857093782),(13,145140366901257),(17,1144050660432199899),(18,745542),(19,6912958537),(20,1062978720179380399),(21,106663500726279),(22,92367500042293),(25,6913015815),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(32,145138219417609),(33,1121523314097201315),(34,8375668587361300005012),(36,11275534473),(37,13423018121),(38,13423149193),(40,1148518521636176022),(42,1058466322244468931),(43,139104127639741),(44,69826572550223),(45,8523669551),(46,30789882634260),(47,30240126869529),(48,9408713264989821378611),(52,13691617436),(54,14942214005766452543494),(55,62129789821008),(56,62129789821001),(57,2555858464789129534723152861593606),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,127006143865001),(65,62129655570479),(66,576945347238037414244772921492),(68,7584202769),(70,113263322398919),(71,252231819259592726),(72,73751264213560905069519000),(73,1062978719441445059),(74,1058467972988494019),(78,1270064574820999191),(80,534936509804460347144059603698603129880580),(82,10403119253),(87,129758010237125),(88,1049465171914481850),(93,932356736383549611),(95,265743167897444377),(99,10182836931263069331474),(104,85772108734610),(105,98966516703378),(107,9002839869818708189336),(109,4685725226541284319257),(112,32644797397580346506215430),(115,10256632915856673923090),(120,86871620378770),(121,100065759912082),(122,100066162565266),(127,9408897930169482076306),(128,38884422113922013366774196199052525724),(129,427872753006354440),(131,7010587004609114611861),(137,73752481730196617297166489),(139,8080547696631610581147),(145,860289794953273506),(146,51683153895453),(147,22971656846727531370512390),(149,68725584126005),(165,139100435644470),(168,15620274842887707389361493037923041286),(175,74962108728771123229712581),(177,918838790138970266),(180,9002839869819446370461),(181,1080963976328511582),(189,927840490963058740),(190,16712114228),(191,85232664893609171287769109),(195,119857573224594),(197,7969853728537095381128),(209,1297054836638056472),(213,88521290514584),(218,255039224765956199786408443908),(221,126458535559288),(223,1139540462862295221),(225,76775645018611214795653245),(226,71939794188730202393526444),(229,544964694721716244),(237,10773132750418941878306),(238,71335294173751263377039523),(242,94569275629730),(243,102816351060133),(244,98967590576290),(245,98967590600869),(247,71335294344894647226482863),(249,3800313036750172004360),(254,10846928735012546469922),(255,10847144907794861588519),(256,139650057699387),(257,6789190041979644567688),(263,2810220605636443004335868971033290198536896670),(267,819750800968704162),(268,1035923583082487970),(269,73751411796522343066730642),(270,1035927981531652258),(273,855785096552505507),(275,69826169856062),(283,126459072594119),(295,140203706269879),(297,6577119285),(301,6912696373),(304,2545889393294543290374),(307,8781708649257691111597),(312,562984042241605677),(317,14462607681895216250904),(321,855786745484386458),(323,1080961229026295973),(331,71335294362929935181734050),(332,138554169442397),(335,574473698252265855907775398024),(338,138555110064248),(349,2292184664663902169304070635962372),(350,1024113),(351,1369121227842879528),(352,188186834760201105790816354310),(353,1369155862660481064),(354,1062952328142102692),(362,1080961229026328744),(382,855786745685754026),(385,3800470662737129971748),(386,62129655504975),(397,98966986522773),(401,846777897163456660),(404,1076480721626194084),(406,927841590474686518),(411,463924642386993175),(412,495452588759048247),(419,68726724976693),(420,1053944575775580218),(428,9150395774467387613225),(434,745494),(459,5111716931694100839933007115747475),(464,98959805005829),(467,1117025214377279707),(468,138554169589859),(469,9187527991886756577440),(470,70729318513819818398720092),(471,549711573879897606298606723251),(473,8670956115124821647538),(481,8781690634857772146863),(482,8781505961982738923685),(491,76472085186465617415471250),(493,37386952532005),(496,1053968765031333980),(497,1393949039853733156279489446469296824544002052),(498,13691756725),(502,131957100691583),(503,139101912670389),(504,76473302905768810835624082),(510,53880633597989),(513,1188987688578252809),(514,279808000370303285935342747654),(525,1148520721666203814),(531,1135039063197196380),(532,647190),(533,1486237360290619461),(536,307032101584110996091390001156),(553,62129789821002),(554,817072466078537973306227195971),(555,67103463590368790980288686),(556,70729097265500169176367258),(563,4899495972),(564,8707921669112951316645),(568,860288144343490706),(572,1135039063197212796),(573,13423386818),(574,13691822274),(575,13691846853),(577,6308831299),(580,999920078253678739),(581,815246651652620424),(584,12027736546106405347394),(589,113263121064130),(590,126457663250626),(592,423388947407233093),(593,8080624264973510942872),(594,8389353540),(596,855785096552456355),(600,71334740848004541286244489),(607,16913244333),(609,34155622806354488434294788),(618,1024077),(620,62129319567395),(627,8117553783566612283539),(634,139100503318676),(635,51683154042906),(636,817073675336435017756311044138),(655,1080995317913796767),(658,1058466322647048375),(659,7315169300),(661,21103766325435267874738477549570097158),(665,14027415752),(677,8389410861),(679,14499424598950345228292),(681,8523751501),(683,12396716465226540220488),(687,114912791199944),(688,131955422773452),(689,131955422773448),(690,131955422757064),(697,14831616020),(708,6577152055),(712,71637046152936537535758494),(713,68725584248858),(715,1135009372893577314),(736,8389533773),(742,16913244378),(744,7181082669),(758,69825901322319),(763,17047478490),(781,7181197362),(790,490946789235949621),(804,909391),(805,14499438098204019703812),(808,6693457642115383086335111113244739),(814,8892389116999288537254),(818,986399931912011934),(824,8892393622247847714991),(825,106665178718262),(830,71335294173754012357468323),(833,72241656596165144261968018),(835,6577102867),(850,76776087785534671073902695),(852,876621),(854,68727060471853),(858,14315236413278399889412),(859,68727060521005),(868,138554573168874),(869,8781713157805590405283),(871,1040435979809603753),(877,1148547113099706558),(883,117572721930475793989894150),(888,8892389113699948421276),(896,6936818042713390014618),(918,950363987530563738),(919,6715371509697263091765),(922,6693457643626835562802872377180227),(938,626468692387718947242868285593),(939,2271830445472209030954462866440196),(940,480378165786947818395911995446),(941,8191349784655307579546),(944,120410684539039),(948,68726658138172),(954,855786745819873430),(962,1117005968963780728),(965,999919527357079706),(967,9002929941811993870489),(970,1810500),(973,8892389109850718036131),(978,126456052408487),(979,68726054035529),(980,7584178244),(981,4899381273),(982,14647012050793696116740),(983,14794586003383372529668),(984,14794631044877875544068),(985,15089787958356128956422),(987,9298158932676165722259),(988,982955523689030385706866073624),(989,69826169856038),(990,4698071065),(991,14610163604140780027908),(992,106665178718260),(993,14942204997467551956996),(994,3186967),(995,14351918195407746891782),(996,544969643463712790),(997,14610172612439680614406),(998,69826370789423),(999,3219733),(1000,8892186430823445373088),(1002,3219749),(1003,3252501),(1005,3219755),(1006,6826119565520749650066),(1007,1582161660512826952449269436645382),(1008,3186971),(1009,3219739),(1014,140203706269883),(1016,3318049),(1017,1630230),(1018,3219787),(1019,1541591888941272553707278082113540),(1020,3252519),(1021,9002857885317668905129),(1022,846779545692692634),(1023,1080966173539663930),(1033,7010609525906256240800),(1034,8389492827),(1035,11476992165),(1036,106663500726277),(1037,3187015),(1039,1630359),(1041,3187019),(1042,106663500726289),(1044,126455917600820),(1049,981891382267494490),(1050,873800593164091450),(1051,2515296122368746694291070814126084),(1052,8191345281054673428652),(1054,6577430605),(1055,2576143350272859703850055873200134),(1057,1035934577795940454),(1058,927837191354384408),(1059,873798944366575775),(1060,900826588974825544),(1061,69826572116015),(1062,12080996517),(1063,1237083),(1064,20855925909872747059740678),(1065,252231817850200084),(1067,8523579472),(1069,846776247090700436),(1071,1099002568590778546),(1073,6107357209),(1075,53880633597973),(1076,274750366615412774),(1078,1053948976305422442),(1080,1139513522478555290),(1082,75262569062031781549850772),(1084,75264155603631956639121544),(1086,7158066364011812626543),(1088,8389091357),(1090,1148547113099509926),(1091,270246217769173017),(1092,1144020968852832382),(1093,6862999526923884249145),(1094,1135013769598091388),(1096,873798394140835894),(1097,134702993670196),(1098,14462675240287337824262),(1100,139100771770522),(1102,1071985919098699949),(1103,138554573111398),(1104,131953878605882),(1106,9187577554023518503065),(1107,1080963973644042299),(1108,73751264213560905136619668),(1110,562982392772861993),(1112,76171182144862937689981130),(1113,1139544858760683540),(1114,8781690634857503539346),(1116,8523751503),(1118,9002929941811993845908),(1119,9372026953419103010875),(1120,62127574786089),(1121,69827377717328),(1122,8855364992571938938989),(1123,69520245219352135603650710),(1124,571989592027619366),(1126,647238),(1128,139654889177110),(1130,981897980142665818),(1131,1148548761762848943),(1132,113261375971486),(1134,113262516822174),(1136,8781690634858308944030),(1138,8523595807),(1140,71939646596776409353797790),(1142,1035941175671111782),(1148,981884784526180375),(1192,119860189937733),(1220,544968543952085028),(1221,73751264213560905203736724),(1222,8523301092793580413097),(1223,1810629),(1224,14462598659850004201478),(1225,1582191371073917402547305542893572),(1226,2089281327771555914135819929124868),(1227,68312389428000567644946627),(1228,69826370822199),(1229,104466155479194),(1230,1135009372893577319),(1231,139104127639708),(1232,60480052543561),(1233,8855500134100428792012),(1234,604171565474004530247731839138),(1235,1541626551262151142884897198227460),(1236,1062978719374139562),(1237,14351864145614343290884),(1238,6174253081),(1239,62129588461606),(1240,508967238280519717),(1241,14499483139698522718212),(1242,1582216129875072045039775274549252),(1243,88255385108873683681992741),(1244,1468243304356839490),(1245,8389378077),(1246,1076488967493869762),(1247,139103053766828),(1248,1135006073419169829),(1249,1058450378654703779),(1250,1099007517198532786),(1251,4686017986905946644521),(1252,279253966913945625),(1253,7248560195),(1254,846779546229530778),(1255,127008827916394),(1256,544759813722670512407171031194),(1257,1220700),(1258,8191340772507713486999),(1259,8191345281054270775475),(1260,15705358435),(1261,8744747603266966757530),(1262,8523669577),(1263,60480320782378),(1264,986391685037899923),(1265,131404995747998),(1266,604186374962882274493014966424),(1267,1121520566123536562),(1268,1085496718316355754),(1269,9408884439711296594073),(1270,62129789820970),(1271,1071985917487964323),(1272,1139515171880214682),(1273,1769969080590188548),(1274,7248601124),(1275,6577266724),(1276,480378166082176798266108428434),(1277,1121496924677259414),(1278,6912958543),(1279,3252551),(1280,7600932357313507082386),(1281,6913015887),(1282,62129789599789),(1283,91817744670823),(1284,9408924972109151125670),(1285,1466466),(1286,102266796671027),(1287,6912770084),(1288,495452590436900937),(1289,8389353532),(1290,69826572509246),(1291,1121523315305259177),(1292,824258248953872534),(1293,16980213949),(1294,104465887043734),(1295,8523571262),(1296,140200283381914),(1297,14966317118),(1298,5),(1299,1121500773102297238),(1300,102816686727318),(1301,100617260621977),(1302,121506236637330),(1303,1040463),(1304,12818833502),(1305,8043654203535315148893),(1306,1040446),(1307,68727060881444),(1308,855787295844245658),(1309,8523472958),(1310,8523489359),(1311,8523472928),(1312,102266259726501),(1313,102266125508775),(1314,1040432131384615062),(1315,8781695141208057634985),(1316,69826572509222),(1317,112162870960284),(1318,6912786470),(1319,7382818886),(1320,106663836426386),(1321,140200014946454),(1322,11073765449),(1323,1884165),(1324,117571651816631147593515012),(1325,8080529691030267969683),(1326,37387220983845),(1327,7583899656),(1328,252231819259576340),(1329,8389533788),(1330,71939794188723605458084010),(1331,1564799),(1332,100617461874815),(1333,6174760986),(1334,62128715800608),(1335,1098981125765111972),(1336,7010609525906390458528),(1337,66524144902149),(1338,8389533756),(1339,17047478447),(1340,193137688850243785514731831302),(1341,1071985919501590726),(1342,128651249950725),(1343,8523309111),(1344,6174760992),(1345,69823804902848700724215863),(1346,16040058974),(1347,69823804943418487947124798),(1348,1139540462862303413),(1349,1139517370500661394),(1350,100617059377302),(1351,1139511872942653588),(1352,14832672962),(1353,855784546461098150),(1354,8560329682332281020552),(1355,589330793994154389098380648603),(1356,1663173),(1357,7248560201),(1358,1062978718233223331),(1359,68727060914268),(1360,8389484636),(1361,6912983113),(1362,1193505031496794116),(1363,70124486750212318741995656),(1364,1024108),(1365,1024107),(1366,876594),(1367,6174449689),(1368,62128984006692),(1369,117269973957713831009583108),(1370,6577152053),(1371,7181131829),(1372,14315015698961427202052),(1373,1071983718196175011),(1375,6936818042710168141915),(1376,8523251547150365376687),(1377,1139544861982818495),(1378,4563836953),(1380,6577119251),(1381,8389484604),(1382,62129789829193),(1383,1139515171880190122),(1385,71032730672951778725888163),(1386,1040494),(1387,8523751531),(1388,9002839869819446075499),(1389,1024020),(1390,69826169856070),(1391,139654083887229),(1392,9298212954429740515436),(1393,69826572542046),(1394,1044962120432017571),(1395,1071983718196240547),(1396,1121500773102297254),(1397,7315496992),(1398,50579749675031),(1399,14352008280046624096260),(1400,55617229322867031479206024),(1401,1144014369366753333),(1402,745552),(1403,753737),(1404,1144046262184116350),(1405,1613916),(1406,1022421581300048022),(1407,6308683801),(1408,252230719546662932),(1409,139654889193540),(1410,270246767524913172),(1411,9002839869815889084508),(1412,109963645780026),(1413,8389484580),(1414,8560311681679344820360),(1415,41377170856174257252420929343066439832),(1416,60480052191267),(1417,1071986469458731210),(1418,62128715956297),(1419,495452590436704297),(1420,60480052191273),(1421,252230719546621977),(1422,71335294317890093301997764),(1423,8707921672961711399006),(1424,7969930299079226622021),(1425,59380540547113),(1426,7382818854),(1427,855787295844262058),(1428,1040454),(1429,69826572509278),(1430,68725651234869),(1431,42207857228854686786719679103767298250),(1432,132507057873052),(1433,13355901022),(1434,918833841128644764),(1435,7248601156),(1436,8634004063687424319556),(1437,70730351788226115544768659),(1438,9372026979811878781074),(1439,69826169856094),(1440,23575750731575332442406918),(1441,1144052859924349031),(1442,7584178212),(1443,7382818889),(1444,1135039062929375356),(1445,1630302),(1446,843826),(1447,604173378862733952191225413783),(1448,855787295843999891),(1450,7010609521507941220505),(1451,7158174459200237723703),(1452,9372081028507650031742),(1453,55617229250800640274382984),(1454,270248416993779748),(1455,139651399532613),(1456,8855365003568129228912),(1457,9408681751339450286230),(1458,5152326321881675633144492010799299),(1459,9002857885867424055347),(1460,255037108223340089959562477572),(1461,7584178249),(1462,9372067508360704237721),(1463,103916131205286),(1464,6308896847),(1465,647200),(1466,98967321829435),(1467,8523309087),(1468,8523276319),(1469,56631157661718),(1470,131957302050973),(1471,1040435979809480854),(1472,8523251547150365376681),(1473,12684599404),(1474,1144042955796766823),(1475,7969898772228406386757),(1476,10805797016),(1477,855787295844245674),(1478,103366643867802),(1479,8523726939),(1480,71939646596718675664232473),(1481,136901748498596),(1482,579413369298807706251911594146),(1483,855787295844130979),(1484,60755311598650549368701076),(1485,1098977826156290201),(1486,12080865429),(1487,14647012062340782800900),(1488,1080992568865447998),(1489,252231819058356271),(1490,188181697009966716149051817988),(1491,8389492813),(1492,8523571270),(1493,1071985919434211494),(1494,499930348655099951),(1495,8389042205),(1496,8892402629447102578844),(1497,1067481766225600674),(1498,126452226678852),(1499,8670825501939333480621),(1500,1144036913919049874),(1501,1004406083547447455),(1502,71637525772793750729613466),(1503,65289410679062857581273236),(1504,9187577554574280827033),(1505,8707921675712101736650),(1506,1062978720179642575),(1507,65289632134584929007206536),(1508,8670969634721743126735),(1509,65289410679062857581273238),(1510,1071985916682657955),(1511,8633891473697612832933),(1512,1071984270166769859),(1513,76775645036628912779280452),(1514,8892402629444485013660),(1515,8523571222),(1516,76775645036653652596973747),(1517,1144046262788341983),(1518,69825297080375),(1519,131957099831405),(1520,7248633924),(1521,112162736890010),(1522,6863008542919232012345),(1523,69822948220969),(1524,810731503931039785),(1525,8191345281055679815827),(1526,8855491099960185708638),(1527,1144042956669296749),(1528,8338932739496235008195),(1529,8892402627248079315142),(1530,71939757146614470708412578),(1531,131405465313438),(1532,70125113957525223174881433),(1533,9372026979812684185758),(1534,9372062984418836283486),(1535,8560194570494699405465),(1536,8818561578617231671459),(1537,213310087823369),(1538,1053942376752324662),(1539,819747501359702073),(1540,51681744576537),(1541,279798931323641768027426439172),(1542,990912328639266975),(1543,6308798531),(1544,8560293671679284551816),(1545,1144050660901961848),(1546,279255616248537126),(1547,17047437407),(1548,819754099503210553),(1549,598036),(1550,572013783631921158),(1551,817072465930968525416092418074),(1552,745492),(1553,119858847801396),(1554,6912696375),(1555,745549),(1556,77),(1557,69826572542014),(1558,68727060521013),(1559,188180185373013794954013704196),(1560,574474002033287802400930152614),(1561,1099007515789025443),(1562,127961457930101946042142434174429724459012),(1563,770065),(1564,7),(1565,1022421581367271574),(1566,9298194910891220017246),(1567,1144046258962497648),(1568,8560329705973391835302),(1569,7181492274),(1570,571989592027619350),(1571,6107340825),(1572,1058450378587398298),(1573,69826572066863),(1574,62128715800605),(1575,68725785600073),(1576,14026522716),(1577,745545),(1578,1139513522210029631),(1579,1099002568590680211),(1580,572019281995718711),(1581,544967994061987881),(1582,1769965783800217604),(1583,572019282264154167),(1584,1085496718383702214),(1585,7158192485145968394386),(1586,59378191736873),(1587,563016477834649641),(1588,7584202829),(1589,360328106927792153),(1590,73752260351253334273065112),(1591,32439351549981),(1592,6174449693),(1593,434205),(1594,1071986469458256035),(1595,7248355364),(1596,8523579471),(1597,8855509136350269907053),(1598,6174449683),(1599,12961048040515706352129054648999919620),(1600,1582141852867735494570305571045380),(1601,4631060530),(1602,6912663605),(1603,136355146301539),(1604,8560262138234951712904),(1605,70126184012813181226860680),(1606,1135039063399309484),(1607,1144046262788341919),(1608,1040406),(1609,1237119),(1610,1135020367473262716),(1611,9372081028500267327591),(1612,6912811044),(1613,9372026982009962094644),(1614,8855473082259450224692),(1615,8389091381),(1616,8523669583),(1617,563012083210625065),(1618,1297080125405495320),(1619,6174531615),(1620,7379517383580169338937),(1621,6308454419),(1622,1024073),(1623,6308405267),(1624,1801457994903552024),(1625,172884213124847912410340576285265223532548),(1626,100063678734341),(1627,60480052314179),(1628,927837192025522216),(1629,5302198280),(1630,6936804533563037032601),(1631,7181131831),(1632,8389042221),(1633,8389091373),(1634,69826572148783),(1635,314474552378751796446673027076),(1636,68726389317673),(1637,12027736557651680100423),(1638,118479416146543790858043398),(1639,837769596450357306),(1640,65289410679062857379946644),(1641,1035932929870848162),(1642,753681),(1644,873798943896707223),(1645,60480052076579),(1646,1220676),(1647,499741),(1648,1053968765165641822),(1649,62129588052009),(1650,9372081028500267262046),(1651,13624737991),(1652,193133759398500078415725510660),(1653,1810452),(1654,12027736546106405306390),(1655,628947291590153148874473242750),(1656,1135026961388634207),(1657,69826572410959),(1658,8892389116999288766630),(1659,71939646596776409353871506),(1660,5111773883283580249216887905919112),(1661,884741),(1662,252231819058339862),(1663,8560329705973458952358),(1664,41875732781497504008266433266816721049),(1665,1135029166586609861),(1666,1098981125563646105),(1667,1927017100693637863179502787624964),(1668,8523751527),(1670,434211),(1671,8781695141208057569449),(1672,445889352217042980),(1673,71637488735172821102379162),(1674,70126184012814281074090120),(1675,16107839691),(1676,8052371658220786265167485571481604),(1677,138553297871004),(1678,8892393622247847977167),(1679,34156213048128250493419567),(1680,581901641568073349944506171554),(1681,1024060),(1682,1135006070466207803),(1683,8560262138234816569415),(1684,9298239999120672178385),(1685,170849024859902946555495235588),(1686,1399617497595567998504921670402052),(1687,6577152035),(1688,9187577537529703112857),(1689,9187528014427953094850),(1690,9335137999664885547210),(1691,8560194581487600410695),(1692,15906611389),(1693,1024068),(1694,76775645059173299799933110),(1695,7600887321317233541270),(1696,113261375897751),(1697,1751954682080706564),(1698,596757225156504625426975752354),(1699,1053925882802716727),(1700,1004406083547381919),(1701,59380205002793),(1702,8389238857),(1703,8191340772502545481835),(1704,59929558032404),(1705,4021804570024283095060),(1706,8389361714),(1707,3431405176874147921956),(1708,112162871140533),(1709,6644080660),(1710,3355746324),(1711,30789882757145),(1712,8707921672961711882405),(1713,571987942693027887),(1714,1080966173539803194),(1715,104465887043750),(1716,67103463608383188885553298),(1717,544968543817842713),(1718,188185324230183448801647394820),(1720,71335294344902343942168731),(1721,1080994218401947820),(1722,1024050),(1723,6308683807),(1724,534845714274290528294783828104),(1725,68725651202101),(1726,8523276313),(1727,8389451853),(1728,107212853936277),(1729,571987942693027871),(1730,9408897926320587399322),(1731,5050909321196418182810300444950690),(1732,69520023853916902279889046),(1733,8781695141206178521257),(1734,8389353492),(1735,1139513522209980564),(1736,101553901346193908850819104),(1737,837768498012176421),(1738,96217469214866),(1739,9002857885317668872356),(1740,57430802551258757817680018),(1741,8389410893),(1742,8523096095),(1743,1148547112294277310),(1744,71335294344912241560273103),(1745,1548413),(1746,8523702375),(1747,1053963822665654466),(1748,8486340043501166444638),(1749,117570471166459235906142212),(1750,1139515171880214698),(1751,136354072559709),(1752,102816619602077),(1753,8117553796212875280533),(1754,1035948324577435847),(1755,572013783833698354),(1756,306275564543836180),(1757,831929560123177414784297730070),(1758,8892402627796626964589),(1759,65288783480752204265234568),(1760,6715425557287482589209),(1761,572019281391706159),(1762,1024029),(1763,70126220762172394527023240),(1764,57430913249739798144680103),(1765,855784546461147305),(1766,10323003935430875534498645089957017381335975641092),(1767,1080962875139088436),(1768,8389533803),(1769,9187325324955051434148),(1770,72845197051658138817970329),(1771,49515893021059882311932294552961187875),(1772,1144014371111813214),(1773,626468692387858574774638125220),(1774,1148544913472209071),(1775,107212988154007),(1776,900829338626359447),(1777,70126220825230486764150952),(1778,8117553787416043864223),(1779,927843789497942074),(1780,71335294344902343740719266),(1781,112712022794402),(1782,108313976283283),(1783,62129319616557),(1784,14499649805322006167556),(1785,9408839380075791401135),(1786,131957301846222),(1787,9335052420823920246940),(1788,9335124487216131555484),(1789,75264155603631956639121576),(1790,69827377405958),(1791,927851486079336520),(1792,1067454278904684692),(1793,103915929772194),(1794,8781695141206715383966),(1795,1144052858447953982),(1796,9408884439712907468966),(1797,1085494517682479270),(1798,463901551501918253),(1799,74055377407511161772409019),(1800,269893900405549592242462785540),(1801,76473229060259466683310252),(1802,1085498917607686291),(1803,860282098304696475),(1804,628946084140266739667064602770),(1805,139101912670395),(1806,13691756731),(1807,539799590273130441112164728978),(1808,1139547610090717362),(1809,557085),(1810,9335110951675620638893),(1811,1143997876692287541),(1812,71032583247640519694049452),(1813,8523224525002509721750),(1814,71032472495102539003814066),(1815,102816619372694),(1816,56826302738952798155849876),(1817,1148549312122437783),(1818,114912388505794),(1819,71939646596776409353871518),(1820,92370051023005),(1821,4949363559935925738530310989193362),(1822,127008827957394),(1823,1148547112495603902),(1824,1040435979809628329),(1825,8707921669112951423148),(1826,1085498917339250839),(1827,1076489519061254295),(1828,1541626550355567458642216200830982),(1829,113262516953269),(1830,1144027566728003710),(1831,574474002033256276653447127206),(1832,8892371099299022782633),(1834,1040432131183288470),(1835,72241878051680066983215262),(1836,7010591510957521100953),(1838,14351828114618972332050),(1839,106664910282911),(1840,8560226110537645736072),(1841,23575750731575332173946886),(1842,6936804533563641110676),(1843,1022418282630906004),(1844,574472490285780533497394913416),(1845,8892371076208338976904),(1847,12961311753935049406152310165994520580),(1848,12215083159),(1849,596759038692808011505621967018),(1850,72846562340430665466871964),(1851,20771398409923192490702219710784651268),(1852,76473229046740420121813170),(1853,76170960549710032267919413),(1854,9298212981914779746415),(1855,16108044413),(1856,1135039063197188164),(1857,7181205540),(1858,604171565363310550058253123730),(1859,802893),(1860,138554573144132),(1861,8523323606392395554974),(1862,1135039063197188132),(1863,1139544861982818491),(1864,50582904086557),(1865,9002857885317668946084),(1866,1098990471546839204),(1867,58639912743720936706351157),(1868,9372026982013317546022),(1869,139654083772511),(1870,139654889177183),(1872,21103583714416332946942206356913963012),(1873,73751411801025943633764521),(1874,68726657818665),(1876,106663500767381),(1877,122608030015637),(1880,1040455773703495846),(1881,990912328102305951),(1882,1062978719843868847),(1883,7158192485145163088018),(1884,101553901332675413387313184),(1885,927846539149467806),(1886,1144046262451945540),(1887,138554573144173),(1888,1144014369366753339),(1889,7748447747163028619411),(1890,69825901379663),(1891,1080992565913108607),(1893,14315177848892333588552),(1894,71032583247640517277892755),(1895,131957099831356),(1896,120410684645538),(1898,2089263993286127850960416537706500),(1900,9002835366219147919508),(1901,120410684907682),(1903,1121524415488213170),(1904,508965588677615657),(1905,18611098680633183853303480515362422790),(1907,589329282504779927391449628818),(1911,9371765743541136859193),(1913,8707921669112615887011),(1915,579423041886100376784526074018),(1916,7600914343464887763102),(1917,9297996781647626756220),(1918,7158066364011812626526),(1919,9372062984418702459000),(1920,628946084140266739667870007454),(1921,584378731273516561667997401258),(1922,1144028117624897718),(1924,14832697541),(1925,76775977100566077822804142),(1927,1144016572014461054),(1928,73753145984136000673587359),(1929,4464575970687882510377),(1932,8707921672961711890605),(1933,1080992568865448047),(1937,8855274894737781014583),(1938,9297996782744386895935),(1940,1135006070466166843),(1941,9039976582587138564269),(1942,8523251546600273993878),(1943,8892393622247377756318),(1944,68725651308573),(1946,1135009369068240949),(1948,1080992568865448030),(1950,1080963974650716214),(1952,8855473085561676226654),(1953,9408879933363896836265),(1955,990912328102043799),(1956,986394981894971547),(1958,1080966177230921820),(1960,819738703185780789),(1962,1062978719843958959),(1963,139654620708959),(1964,508967238280929373),(1965,138550948110394),(1966,106663500800151),(1967,8633913994994082898033),(1968,8855274923878597517424),(1971,118477608298061224646672390),(1973,927842140230459543),(1974,8117553791813754970268),(1975,138553900974173),(1976,138554572144733),(1977,8080529691030267969695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2468074 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2aa22fdc0e51da9 0x217a35ec98717de 0x1b4c5e6485f8c4a 0x233e3c0877d07e6) (w 0x1a7a471c4bf1919 0x98c07f862509da 0x13b422b40ff8e1a 0x160433b8bc088af)) (q (w 0xbec09e8d84957b 0x68430240ff81fe 0x8aa563c5bf0343 0x1ed455c801b03a6) (w 0x74e2468cb68037 0x9a2115c2f30699 0x19cc5b142838506 0x23640078d41065a))) (q (q (w 0x2d4e2cd83b895a3 0x276e3688c8d13b5 0x2d8e37c82631ce5 0x2f0606580e90165) (w 0x4ec1dd879b1ab1 0x2d8c73986f7001a 0x1e6e176862704ca 0x2e7a5b1cadb12fd)) (q (w 0x2f6c34b4cb788da 0x335e06a88d097b7 0x342e33b8b6d1a01 0x389a5a1cb4312e1) (w 0x101c2548eb701d6 0x2c8c48c4d6f9452 0x25cc4c086af1ade 0x217c06a8c91125a)))) (q (q (q (w 0x16f4179837b1452 0x342464289269647 0x35ec49a4d6f9e7a 0x35be2de8d6f1246) (w 0x2be41c78d311c4d 0x2c8c6b7892d0386 0x2d0c2de87530376 0x324c5144b238f3a)) (q (w 0x35be6b78d8586f6 0x70c1c78d0b1c4d 0x2c8c0be8d6f15f2 0x1d4c0dd8b430b7a) (w 0x2d0a0e1c7970f3a 0x70c3ce8ebf1552 0x270c75441c38f2e 0xc9c2038a2710be))) (q (q (w 0x1d341c382ed07a6 0x2c8e57f890295f3 0x205c1da83f30f05 0x325c5a48b231a62) (w 0x2e4c4c38e9d127a 0x1d4c0dd82ed07a6 0x70c3ce874d070e 0xf4c19380b515b6)) (q (w 0xe1c3a981bb05da 0x15ba5a1c1c30e9a 0x34c440b4d0b9ede 0x2be458783b50d4a) (w 0x342c5a18db1080e 0xc9c05a879d1726 0x1d4c0dd82ed07a6 0x1e5c0e1874d070e))))) (q (q (q (q (w 0x2f3c40b41bb8f42 0x1a965a98f188387 0x2be601b803906a1 0x276a587c51708fd) (w 0xa240f5428d851a 0x133422d8c8893b7 0x16ac6d385a49687 0x1334287856096a7)) (q (w 0xac41da4d31899e 0x7a414f4d6f8556 0x1d9435382989b4f 0x1a9c4924e538ece) (w 0x1c0638083ba9cb7 0x92264ccc9912e1 0x39ce1648e6d8412 0x26d274fc35b1635))) (q (q (w 0x3a9e43988ab11b6 0x1b4603280630da1 0x373e4918dcf1259 0x115e03d807d08ad) (w 0x4ec3db8c4900e9 0x3cf449a445788ae 0x34e41dd4ead927e 0x23ec68488fe9a73)) (q (w 0x221e16c88869d5f 0x97c12a883900ed 0x1cb42d24ec98912 0xa2c0f4472d9d92) (w 0x296e17d8a5a9da7 0x1c044f082f900ed 0x25d430a86849dab 0xa8c1da468592da)))) (q (q (q (w 0x4ec0ca80049daf 0x19dc1c98bf8800b 0x126c01c865e8727 0x196c2a1865e97f3) (w 0x14fc29d86589dbb 0x126c0218bf89dcb 0x2fdc32c4bf98cda 0x1b5c0384ee98cbe)) (q (w 0x273c44480171092 0x1dda424c6230c42 0x1d2470989d70d8e 0x1ddc6b885a69113) (w 0x1d1c73c86c509ca 0x97435248899112 0x386c4df85cb133e 0x345c26546a58b92))) (q (q (w 0x168c77b803b006a 0xe046ca49d78912 0xe065bf834d0e2a 0x198c77381bd1ee5) (w 0x33dc109838096ff 0x3dcc70243818cd6 0x33de32d8211037a 0x37ea6b8c4951bc5)) (q (w 0x3bdc424803b1a2e 0x18843a184890b46 0x36560dd861f0c46 0x1c246ff8cad1929) (w 0x3b9a6f1c49b1dce 0x1c240064e1b9cae 0x146c5254e57979a 0xca409a85a1076a)))))) (q (q (q (q (q (w 0x2dfc38a872d1d92 0x2f6470c847b0e92 0x82c32f4a4b8376 0xacc38a4e798cda) (w 0x378a775c65f0cb2 0xec70d4eed801e 0x115c014800f001a 0xd443c4ef18f6e)) (q (w 0x21246818d290076 0x21e63a186210c46 0x1c1c04a8bcd00f1 0x19942d14d298912) (w 0x199603f807d0ace 0x3bd65e286a511c5 0x197c77bcf0b1bc5 0xe401d88b500ee))) (q (q (w 0x25471483d51386 0x4ec3ce84890376 0x1b241624f078b4a 0xf5473c83b503ce) (w 0x3b243ce883908ba 0x2ca4229897a83cf 0x1b4c6808481187e 0x2a4c3368bf90086)) (q (w 0x19c0f583c5071e 0x13c44f38e8b0422 0x3c040f38bd91c32 0x1694269813b1e0e) (w 0x1e7424481bb0b46 0x22d477b8e1a83cf 0x159c0dd8ed10076 0x6ec22b8e570423)))) (q (q (q (w 0xb160f3879d0912 0xf1674e8b231279 0x12242b1849b1495 0x1b240f385670e7e) (w 0x92241cc79d058a 0xf5425881eb071e 0xed42d083d31c3a 0xaa419482af0e5a)) (q (w 0x3bac67b86570e2a 0x386436488390cd6 0x79c3a38567058a 0x79e3ce84890376) (w 0x3654424866d13ad 0x1d0c31086230c3e 0x198a162c4890376 0x2b9c3368e1d1b92))) (q (q (w 0x14fc77284dd0a76 0x2b5c4aa432980fe 0xefc72944b192ae 0x14d433144dd88f2) (w 0x964034851b0a72 0x11ec26e8b97076a 0x1e743648bd916b2 0x25e414c876284b3)) (q (w 0x245c671892a8b43 0x3afc2d08e5312fe 0x29445cb8b93077e 0x19ac24b8edd0086) (w 0xca42d3813504b2 0x79c69486651c32 0x6ec244879d058a 0xa43358eec8087))))) (q (q (q (q (w 0x1edc22b88e31de2 0x79e02181bb0f3a 0x120424a8b2916b1 0x1d8c23c42599dd6) (w 0x19ac2d0cb590653 0x3afc2d68e1904b2 0x6ec3ce87b70086 0x1d8c1e2425983ce)) (q (w 0xed41e981eb0726 0xaa460082af0702 0x33dc24d86570e2a 0x12fc75f85ad1dd6) (w 0xbe400a81bb0f3a 0xed4157871483d7 0x2d6424d84dd16fe 0x5417c81eb0cd6))) (q (q (w 0x1e743db81e704b2 0x6ea0f3c0430376 0x12644cb41eb90f2 0x3b6c70c8d0304b3) (w 0x2d62154c1eb0376 0x125c6fd42af89ba 0x81c70e8511055e 0x54548879d172e)) (q (w 0xedc2cc8ede8703 0xe0476e866b055e 0x79c77a82a905f2 0x1e743db81eb0086) (w 0xec32f40438376 0x1e8402141e78072 0x15a417d8e208087 0x23744f1865a8703)))) (q (q (q (w 0x15a40f343939dd2 0x1d46f143c58ace 0x174c75a816d072e 0x169428584ed11c6) (w 0x19ac3ce80430b56 0x238c4d443978376 0x4f41d88de3012a 0x1e7402183970276)) (q (w 0x8421cbc1bb0cd6 0xe5c2b3856900ea 0x10241c98f010f3a 0x84602181bb0816) (w 0x10c108840b1d75 0x4f43ad8b3a8423 0x1d0c30f81eb058a 0x7ae0dd879d0422))) (q (q (w 0xe0471083af00f1 0x238c2d142119db6 0xb160dd8bc509d6 0xaa21c0c49908c5) (w 0x84416285ab027a 0x84602181eb1db6 0x14fc772853b1b0d 0x10c0dd84070422)) (q (w 0x2b9a108c1eb00fe 0x27ba154c53f0a76 0x3afc2d042c58e0e 0xb1627582c4872f) (w 0xa621d7c77f1605 0x2d641cb8f711856 0x14ee1c888a4872f 0x14e46fd8465075d))))))) (q (q (q (q (q (q (w 0xe5c24b88e90da6 0x1fc03e8edd040e 0xe5a1d7c1bb058a 0x1e7416283af0cd6) (w 0x10c1f981bb0422 0x5bc4f0404383d6 0x1e7425f85d304d2 0x4f424485ab0a16)) (q (w 0x1884311861f00f2 0x7ac03f80430e86 0x2dfa021c7a10376 0x4403d840b0e2a) (w 0x27820b7c2f9002a 0xa0c1de41eb84d2 0x13b41468ed48423 0x1c24131869f0b3e))) (q (q (w 0x126c55d42838052 0xef41c982b50cd6 0x196212fc00d04be 0x17f4146c5410a8a) (w 0xebe0dd8043072f 0x85a2ccc2590bf9 0x29dc26e8eb1171a 0x386409e8b590bfa)) (q (w 0x19ac33680430b32 0x6ec1d786c9015e 0x137417c8ede89bb 0xabc1dd44dd875e) (w 0x386412f8eb1037a 0x1d1c2b385690b3a 0x6ec1d7866b09ba 0x3b7a12fc79d0086)))) (q (q (q (w 0x19b4758821705e6 0x5a1d7c79d0506 0x37fc36988c5159a 0x238464a800f0016) (w 0xe5c141866b075e 0x6ec021825f0f3a 0xe5c162800c872f 0x1e7402181bb0506)) (q (w 0xb142fe428384be 0xa0c2b385691772 0x97e02181bb04be 0x16b475f83290d79) (w 0x1f4775845d181a 0x4ec1088bd90f3a 0x97c0dd807b0332 0x9fc13442838086))) (q (q (w 0x19ac1578d490756 0x1e740c6807b0506 0x6ec021825f0332 0x5bc6998cf68507) (w 0x1f438a801505f2 0x1d1c141416f80f6 0x1ec0dd816f0422 0x10c12f81990276)) (q (w 0x14ec3be8dd882df 0x145470e8be31c1e 0x4ec2ea849508c6 0x12fc64686970da6) (w 0x6ec0cc879d181a 0x5bc276804304be 0x260458a895c8507 0x33ac60642af8efa))))) (q (q (q (q (w 0xecc05a84e5058b 0xa0c03a82fb0166 0x4ec0b78c49032e 0xa0e021825f0332) (w 0x13b42318f091819 0x1a4c05a82c48653 0x1d417d8a5b0166 0x6ec0cb86590652)) (q (w 0x66409d816f1892 0xb16021825f0506 0x323434b86d3055d 0x117460685ad097e) (w 0x175414182c50936 0x97c0b7879d00fa 0x323434b42838086 0xca4606864d097e))) (q (q (w 0x3b7c17d8bb909da 0x6ec3ce82830cd6 0x66409d816f1892 0x31243b0804304be) (w 0x97c09d819902de 0xbec108416f8086 0x5ba12fc07b00ea 0xaac52d416f8f42)) (q (w 0x10b425f81ea8507 0x4f427382110f3a 0x1d140218a771772 0x5bc30f86230c42) (w 0x85433041eb8376 0x4ec0cc825e855f 0x1884311861f03d6 0x10e0dd804302de)))) (q (q (q (w 0x2f420b7cb6b12b5 0x7ae3888077092a 0x1c52162c7970085 0x1dc0f386610c3e) (w 0x1a7a194c03b0072 0x38ec45443978e12 0x3b9422e8ee88757 0x8341bf8e4e875f)) (q (w 0x126e3848d0e86ff 0x13762f985f5001d 0x2f42210c4211e59 0x2c544aa44e788ba) (w 0x25dc35389828b33 0x16860d38b548b3b 0x9663108259001d 0x3772349c50d0eed))) (q (q (w 0x188c03a472d882a 0x8bc147475b8c42 0x2382117c2cd088a 0x4e45a94761882e) (w 0x92c14587368273 0x78c1254839859e 0xdcc1a742cf859e 0x21e63e386b49093)) (q (w 0x13940978b31152d 0x229604a85a30b4a 0x26bc3918273136d 0x19bc12148b58daa) (w 0x18843118076932f 0x275e24a8462936f 0x180a4f0cf291299 0x302a27dc50109f6)))))) (q (q (q (q (q (w 0x1d409f419f833e 0x2f2a09fc06509c2 0x37044784501871a 0x293c4b848f19ea2) (w 0x40609c81009497 0x15e209cc61f11d1 0x362a527c9570942 0x34344d54a5b8cde)) (q (w 0xb0421089089523 0x11b416b82e905c2 0x2d143d486a90e76 0x73c31a44218c1e) (w 0x38c6e68b690d66 0x26ba549c48d01ca 0x15c20daca03036a 0x27fc0638491181e))) (q (q (w 0x15e44c887cb0f9e 0x38c0728aff1872 0x167c1de47cf8af6 0x1dc33184630556) (w 0xf821deced1136e 0x3e45a04a979ede 0x5bc4bf4acd82ea 0x34ec54f8a4e82df)) (q (w 0x16620b7c16f0b7a 0x5be0b789750532 0xbb44cd813d0779 0x2aa457043bd9576) (w 0x1b2475f80af077a 0x17542bc848114b6 0x7ac1418660877b 0x120455d816f077a)))) (q (q (q (w 0x1e6420a85d50af2 0x260a0f5c7930e22 0xa0e4bb897d1ba2 0x1e4c3cc85d502dd) (w 0x2b8450e859682df 0x10847ad43bd8752 0x1d8c66f8f710532 0x105475f83bd1d9e)) (q (w 0x3542408a5b0f26 0x15ec61c8579186e 0x5bc38887990baa 0x229c4a4416f83d6) (w 0x25c40da893c83d7 0x6d40f68774836b 0x37444b88615135e 0x165a0dac0d5144a))) (q (q (w 0x37444f043bd9ba2 0xef606a83bd14a6 0xef430a8dd112e1 0x15ec2bc8c37036a) (w 0x123c0ba8e62836b 0x15ec2bc860501f2 0x22ac4b582990ade 0x2b3430241b5836a)) (q (w 0x26ec2b78a030af6 0x3dc44bf896d0c2a 0x1e4c0da88af12ea 0x5bc20a82910baa) (w 0x1e64141416f8f32 0x161c0248c88836b 0xef63d6883a8507 0x302a210c0cb1d85))))) (q (q (q (q (w 0x180c0728cdf10d2 0x24bc5f2890b0eca 0x28944a4894d1eb6 0x181c3248b408b33) (w 0x31cc62d8c0b0576 0x108449542bb9872 0x2bfc07289030576 0x3544bf893d122e)) (q (w 0x3b9c2cc8aa90af6 0x1a7c35084ed0b3e 0x3b440f682ab0d32 0x120455d88851e86) (w 0x28942bc857b1872 0xa442fa85f30baa 0x1e643c9870d01fe 0xf0a15dc16f0c3e))) (q (q (w 0x1c342ea82bb1696 0x355215dc16f0c3e 0xaec15243c385c2 0x15ea152c7930f32) (w 0x1cec30c85790bf6 0x253449e82e10577 0x1086473897110fe 0x180c30285211599)) (q (w 0x15bc2bc857b1872 0x10842ccc5bd1376 0xa943c985d50522 0x34922cfc16f01fe) (w 0x25342bd80d514a6 0xa9407f859f12e2 0x16642ea816f0f26 0x126a0b7c2910baa)))) (q (q (q (w 0x1f7a152c61f0cda 0x1e5c0b7459f805e 0x2c00683ac82df 0x37fc2398b38875b) (w 0x16f41d680171412 0x23644428793192a 0x3426e800b0076 0x17ee0b785f30bea)) (q (w 0x30a454986dd1649 0x123407289950c1a 0x31cc388c0e3091e 0x15ec2bc8a8b02f6) (w 0x209440c802b0baa 0x17d400684dd0016 0x1e4400b47758be6 0x1374005832d0eea))) (q (q (w 0x1dd62f985f5001a 0x19ec1bc85871a61 0x37fc20980511df2 0x23642ea87191546) (w 0x2c01d80351a82 0x23b43ba800d09ba 0x5bc2f985f50bf6 0x19ec3cf80168cf7)) (q (w 0x17d400684dd0016 0x1c4233dc16f0be6 0x15ec2bc860502a6 0x314426547118ade) (w 0x2a8c2b68dff08ca 0xd43888017074e 0xec41288190056 0xe9e476800d0016)))))))) (q (q (q (q (q (q (q (w 0x379c5008c9f02f5 0x16f41d3832d15a2 0x17542fd867b192a 0x17cc0b784dd0016) (w 0x2faa0b7c7970bea 0x187c34c8df90ee6 0x345c73043a78ad2 0xd343ee835489bb)) (q (w 0x11b422a45f385d6 0x31cc3ea81da88ab 0x9cc15f8ba5100a 0x1aa40d787230442) (w 0x26bc0448b450d46 0x26520d7ca250daa 0x15dc071864508aa 0x1cb20edc5e10c1a))) (q (q (w 0x17846bb422182de 0x15de54b897088ab 0x6be0d78aab12fd 0x17d64bc82bd12e9) (w 0x15de1488577035e 0x25b44b88dd112d5 0x3fc11085768bf7 0x1c0c3c640ff8f26)) (q (w 0x3fe07f841d02de 0x6be14881af12f1 0x3d6c36a839913d9 0x3b3c3b18f710532) (w 0x276475f873b035e 0x267444f41af913e 0x183415e81ea8733 0x6bc38688d70732)))) (q (q (q (w 0x5bc07f8793113e 0x165a07fc7990442 0x25620d7c9790c2a 0xa54605422188e6) (w 0x1a8c03785d10e46 0x26ac071842880df 0x3b442442958f8e 0x7ec592441d85d6)) (q (w 0x2d146f888b48853 0x7ec4c887d50d46 0x280c4d78a2508aa 0x22636a80890c2a) (w 0x9a20fdc48f1199 0x27640f5448f8502 0x3744044893c83d7 0x4ec20f83b68aef))) (q (q (w 0x1cf431188a8883f 0x1bc07187c88b2f 0x239c7408e8d10a2 0x25fc4bc88b710fe) (w 0x1fb4369892b127a 0x1154639816f0f32 0x2782037c93d1256 0x1be4bc806f0c1e)) (q (w 0xbb4387841f1929 0x5bc07f87ed07a6 0x19ee1d4873a8c8b 0x1eb414a80e319f9) (w 0x19ea14ac7bf1572 0x1bc322894d05c2 0x2dba037c793127a 0x4ec20f82110426))))) (q (q (q (q (w 0x19ea20fc41305e6 0x1c44ad464585b6 0x12432786571a62 0x390420e834d0b0e) (w 0x1914495836f05d6 0x1c3c64a841f129a 0x1bc209824f0da6 0x1e4c07f897912fe)) (q (w 0x94a037c16f0f32 0x3afc554441d8c1e 0xeb600783ac883f 0x191649c835d124d) (w 0x1e4c327c799083d 0x1e644bf406f80de 0x22dc4bc89710aee 0x11d413c8ea68aef))) (q (q (w 0x56422a8083146e 0xf843b681fb126e 0x3afc2b6856f1ba2 0x15da041c5bd0e32) (w 0xf863c9806f0c9e 0x7ac04181af12e1 0x2ffc0db821c8107 0x104c6cc841a835f)) (q (w 0x190c2fd441b85e6 0x7b4369857793b2 0x147c3c987b70836 0x5bc3cc84130f1a) (w 0x3c220dc3e100de 0xd541bc89d50ad2 0x7b439d82d7069a 0x14fc20d89d90aee)))) (q (q (q (w 0x1e6436987130a3e 0x1bc1f084130f1a 0x6d43c980ff02de 0x1a94444406f8f26) (w 0x5c15e8c94836b 0x1e34007800d0dea 0x1bc22b80ff1b3e 0x10343c9816f0f6e)) (q (w 0x2544c7805487c3 0x187c21188e08837 0x85a22bc6db0e0a 0x187c3b0451f837a) (w 0x3fc0b786db0e0a 0x22844a6457780de 0x10a636e84288bf7 0x28435989b113e9))) (q (q (w 0xe62050c2e11622 0x229a1ccc3e10f26 0x16f4327c60d14c6 0x227c2fd83990cf7) (w 0x15dc3c983e10f32 0x397c51582828733 0x12040f6841b108e 0x32545258b49164a)) (q (w 0x2c940fb8a588507 0x2ae40b989910c1a 0xf1c46285031366 0x220466a87670ec6) (w 0x7ec14185bd1a76 0x2c40e98a250bf6 0x1e34369889f1872 0xe6422b84130f32)))))) (q (q (q (q (q (w 0xf8403780ff02de 0x2d45cc40b18f26 0x231c5cc858281ff 0xde407681a70232) (w 0x2f143cc820e83a7 0x13ac385807d0c3e 0x1bc1f087930162 0x18fc050416f82de)) (q (w 0x76c2be8343091a 0x10843d989911056 0x21fc4738c290852 0x11544a682e1116e) (w 0x162c49e897112fe 0x367c1f9851d0d02 0x227c33d85fa8143 0x2c40b787990142))) (q (q (w 0x104c03783e10f26 0x1be03780b11b3e 0x28625f8c8d1c85 0x35a4005813f09e1) (w 0x1ba058c00b16a6 0x11544da406f8f2e 0x38346398c2903f6 0x2dc4390413f86ba)) (q (w 0x34436416f860a 0x2d820edc00f0016 0x2fb44bd41f7801e 0xa0e6398850841f) (w 0x1d3c6828cbf129d 0x7240718283125a 0x3af45a2857b1bb2 0xa0e45d893f12f6)))) (q (q (q (w 0x3a9c4f981d90c69 0x22ac43980591322 0x3a9c3f58ca480b3 0x31cc02c86b31366) (w 0x1f3a02cc55310e6 0x15c42b784730b7e 0x2a3c2fe80b50a3a 0x24941c282ed1776)) (q (w 0x38c0728d4700b2 0x24dc6488dc315fe 0xa0c5f68ae307b2 0x1bc31d85d5186e) (w 0x15ec19a873a80b3 0x260449c85d50f02 0x1644ba860f00de 0x24e420e892680b3))) (q (q (w 0x2cfc4b6428392ea 0x25ea1a1c98112ea 0x25cc45d893f0112 0xd0c2ea8ce100de) (w 0x1662ea806f00b2 0x261c4bc8ae312fd 0x1662ea806f00b2 0x2260bb81750679)) (q (w 0x390a1a1c6d708a5 0x21e44a1439988d2 0x15c21f0c8a311a6 0x5644d3441b90a2) (w 0x119469b44218136 0x114e2b680250c06 0xda416f80b70629 0x115e0d38b98816f))))) (q (q (q (q (w 0x1a8431a446981d2 0x127400980f4891b 0x77c10282468aef 0x19ee01b863f81ea) (w 0x7ae1078b4503d5 0x87403f807b0aed 0xf9473280688aef 0x13340d4850f0deb)) (q (w 0xe340238bbf099e 0x92446e84448e07 0x1c3603f807b058e 0x924222834b0439) (w 0x1cfc231470f8e1a 0x3ac1758af9117a 0x16ac2e64713871a 0x5c417880ad151e))) (q (q (w 0x14dc3898e7101ea 0xe3425e856100fa 0x2bec26544bd821a 0x16b426e84bd0e27) (w 0x1a4387817105a6 0x4341c6804707ca 0x39c40ef81e30212 0x16f42d78966897b)) (q (w 0x3a242b68b2f0e5b 0x924159821c8ec3 0x2a3c3b082d30e6e 0x145401b82f1015a) (w 0x119454c84770a2e 0x25ca3b0c1df0996 0x23446488e9b146e 0x207c3b0476d8af6)))) (q (q (q (w 0x2a3c3b686750aba 0xe3402382f101d6 0x1d860e4810901aa 0x19d42ae881f0995) (w 0x207c7344775808e 0x3d40ca85a1047a 0xfa454784f50e8e 0xdc084838d008e)) (q (w 0x1db23e4c1df0ec2 0xdc3e484770eea 0x77c0e480d50ec2 0x2cc470a87368ec3) (w 0x2c3401b862908d2 0xf941f387610aba 0x37545ff81b70e1e 0xe3402382d30cea))) (q (q (w 0x1db21f3c10d0212 0x1d147338a8f0392 0x8f440f84bc8c53 0xbc407a81950b42) (w 0x1db41f28a8f09ea 0xf9c31481c90ec2 0xf9e1c680d50212 0xefc1f48d2311a1)) (q (w 0x42406a83e70646 0xd944b343e7871a 0x1bc06a84bd9a46 0x18a61f483bf07ce) (w 0x1a42a384df0105 0x1c3c0b884c50972 0x104c2198d411ce2 0x1e243c38415082e))))))) (q (q (q (q (q (q (w 0x1e6419181e310b6 0x151e03787930b9a 0x259c2d785d708a5 0x14dc2a0871288a7) (w 0x1c42213c4271c7e 0x193c44f45cd8bae 0x17ec2138d4103a6 0x8f416384530b7a)) (q (w 0xc8c0378547088a 0x11c31487930f32 0xe342c08109021a 0x8b42f941d387ce) (w 0x11145a88e71031e 0xc8c0e9840d1472 0x4241c683e70c52 0x38f467f41d3821a))) (q (q (w 0x38246a080e900ea 0x23a4178804487cf 0x11143c3841701ea 0x43438683e7045a) (w 0x4241c680471b8e 0x1160e9866f13d6 0x1cdc213cd231d19 0x156409c84cb0a2e)) (q (w 0x4e66a08e33092e 0x65c3cc86db084d 0x9241058139082e 0x8b41f341398cde) (w 0xfa41f28139058e 0x371c0e48045077e 0x74c337838d008e 0xefc1f484bc808b)))) (q (q (q (w 0xe3403780450646 0x12f2022c10901aa 0x2a641df80d50b52 0x196437e87a28273) (w 0x1c341938d410e7a 0x2b40558a8f0272 0x145401b82f108d2 0x4342c08477095a)) (q (w 0x19bc1c680471b8e 0x2b608481d3008a 0x125c09cc5590995 0x109e116865e87cf) (w 0x1d471e8445092a 0x1c346a080e9032a 0x11c6e3810d0646 0x4240e9866f071a))) (q (q (w 0x39a42b384bc895b 0x3a403a8e3d092a 0xb1c12444bd81aa 0x2b41f345478416) (w 0x2b60e9866f008e 0x11f4265855b0f45 0x3d400982f1151e 0x151c6a08497152a)) (q (w 0x1d1445e45f38cde 0xc8c116865f0e7a 0x125c05683e50be6 0x11408485811a82) (w 0xe340e9866f0a8e 0x12f41f24045808e 0x1f425683bf07d2 0x74c3378dc7008a))))) (q (q (q (q (w 0x1a2022c38d008e 0x143c056c3e51026 0x125406784cf099a 0x6540d38075177e) (w 0x11c6e3804501d2 0x3d20e9c66f071a 0x32c29c8b43148e 0x350424b8703099e)) (q (w 0x11c337854703a6 0x1c3a0e9c045071a 0x11dc1f28069059a 0xb1c73644ad9d52) (w 0x13342498d4101ea 0x41431f8ea9095a 0xe3402380cb019e 0x15da25ec1d3008a))) (q (q (w 0x2ffc12481df0412 0x74c1c68047058e 0x922104c0450e06 0x44075821d0886) (w 0x8246a084930cf6 0x11c25e8bbf0e06 0x8260e98045071a 0x35843bb841f08a5)) (q (w 0x14442898f47076e 0x8dc22e80690fa2 0xc740f18321063e 0x3aa4256829f099a) (w 0x1f468a818f032a 0x33c0e980ed008e 0xe3410481a7177e 0x546454237808a)))) (q (q (q (w 0x11c104807d046e 0x3a12104c1d3008a 0x77c17783e90e9e 0x12b62328570846f) (w 0x3d1c25ec72d0add 0x12b42648d170a22 0x6540568675046e 0x12f41f48a888aef)) (q (w 0x144428985071e8e 0x15dc75484770992 0x15de0ca80ad016a 0x276411e8a0b1d09) (w 0xfa43a7899f088a 0x2b47a3851b097a 0x127422e8ceb032a 0x33c2bb84af096a))) (q (q (w 0x3a40d38bbf016a 0x1141c6804700fa 0x8a074c20903a6 0x2e1c30444af80de) (w 0x12044b385bd1a76 0x2a3c25ac57d06ca 0x3d40ce810505e2 0xe3402380e91b7e)) (q (w 0x19dc257804501aa 0x12d2074c1d30412 0x11c5df84f5033a 0x12bc02280d5071a) (w 0x3a40e982090cee 0x15de25784bc896b 0x74c10485f38cee 0x2f1a0e9c4b5016a)))))) (q (q (q (q (q (w 0x111423b8e4b0926 0x3aa40f1823d00d2 0xfa43a782370436 0x12d4067810503a6) (w 0xe3402380e901d6 0x3342022c209008a 0x1a2074c38d019e 0x874264848b08ee)) (q (w 0x1dda082c07f0a6e 0x19d42ac8df50a22 0x74e23b84cd0992 0x1fc6fa8b2119b9) (w 0x19d41478047043a 0x2ffc337821d0556 0x78c24582cd1d2a 0x1d3c1f481d300d2))) (q (q (w 0x32c07482371516 0x11c1c680450236 0xa3e556820e8413 0xb5c15982ab0d3e) (w 0x11743a78e850482 0x61c4f88a8d08c2 0xb1c1f48793182e 0x14040d38493001e)) (q (w 0x32c07482371516 0x11c1c680450236 0x12d418e8748896b 0x2a2c230845f0e9e) (w 0x46c06580e9046e 0x10d40228047071a 0xa7a25ac0450a02 0x6ec6fb802303c6)))) (q (q (q (w 0x1e7c25a44c980de 0x124c0078a8d0992 0x14040d38209092a 0x32c07482371516) (w 0x11c1c680450236 0x17e403785fc8413 0x12d22fcc493096b 0x2ffc1eb866f020a)) (q (w 0x74c03481e3059a 0x8dc54582090bf2 0x32c07483e90e9e 0x69c023838d0236) (w 0x32082c0450a02 0x12d20e9c1df0406 0x80e0228501034e 0x80c608866f0be5))) (q (q (w 0x11c1c6811b016a 0x12f2101c105008a 0xe3408d8209816a 0xf5e0828045008e) (w 0x17ce0f182cd17fd 0x125c267855900d2 0x17e607480470cde 0x124c5a18e6900d1)) (q (w 0x6dc01c81e31db6 0x32c074824917fe 0xe3408d81bb095e 0x17f62fc8045008e) (w 0x1a42ac84ad09a1 0x6ec25785fd059a 0x46c05a80e907ae 0x17e4023838d008a))))) (q (q (q (q (w 0x168c68d8d1487af 0x117410481bb095e 0x74c01d849508be 0x41410183d7034e) (w 0xe3408d80cb01d2 0x80e0228501008e 0x34c428782cf00d1 0x3222104cd15099a)) (q (w 0xe343378547001e 0x11428081a7008e 0x822256c20307ae 0x12b425e81bb095e) (w 0x2d408283d70406 0xe34023811b01d2 0x11dc01c40e9808a 0xb4c2ae8dd50996))) (q (q (w 0x132a082c38d008e 0x3b4423b85a30a22 0x4145fd84dd167a 0x1604023806f095e) (w 0x44437a84bd096a 0x11c1c681d301d2 0xb3c08280688407 0x2ffa082c38d008e)) (q (w 0x454163870d063e 0x2fec0228047071a 0x12f403784af020a 0x74c07485810406) (w 0x1a6a0e9c047071a 0x13743db80830b22 0x145c2654083897a 0xaac041855d0e6e)))) (q (q (q (w 0x12d412488dd17ee 0xb1c54685770016 0x74c065800b0dea 0x1604022838d008e) (w 0x6bc124408381d2 0x1c9a0d7c38d008e 0x3dc42de8549192e 0x15c4232856f0996)) (q (w 0xb4c25e806f1a16 0x16820e9c5770572 0x6bc18f82038822 0x16042bb81d317fe) (w 0x69c08a807b01d2 0x8260228047071a 0xe3406781a91731 0x10d450e43d7808a))) (q (q (w 0x2e642bb81d3035e 0x1604022838d008e 0x824041807f01d2 0x4143d144ad87ae) (w 0x6bc5ff81b714a6 0x11c2bb81d30492 0x1fc2c08045071a 0x32c1eb82090106)) (q (w 0x872041c0e9095a 0x3a720e9c22d0406 0x1bc2b785790b7a 0x20e0418481097a) (w 0x2ffa101cdaf0add 0xe345cc83230872 0x10f45cc4209808a 0x20c05a8045071a))))))))) (q (q (q (q (q (q (q (q (w 0xac425a878c895b 0x294c0d7807f0566 0x2aa422944cd808a 0x117435085190b46) (w 0x4142ae873708be 0x6bc3d182b314ee 0xf5c37a8047143a 0x69c104822d099a)) (q (w 0xe3404180b51732 0xe40748581008a 0x4e624981388a03 0xe423b850111ba) (w 0x69c1eb86f5008e 0xe3404180b51732 0x4e40074493808a 0x23144fa413988ee))) (q (q (w 0x4e4446884300f2 0x124c12482d3058e 0x11c10481c903be 0x2e640d383d70dea) (w 0x1141c68083016a 0x5c5198a628927 0x1abc40a4501911a 0x10a451083e08a1f)) (q (w 0x24cc4af89630bc2 0x305c2918a530bae 0xf862de86050c12 0x148e4b385af1501) (w 0x19d4257818707c2 0x7407485810926 0x20c05a8b99033a 0x70a249c045071a)))) (q (q (q (w 0x1e346f9800b0e16 0x10341e983b50646 0x18140a185d5182e 0x12bc29185bd07c2) (w 0x6ba0e1c2f10cea 0xf4c5148df30886 0x18140a185d5182e 0x70c17885bd07c2)) (q (w 0x2e640ce81a70926 0x160402283d7003a 0xe3404180b501d2 0x18143578e9a87c3) (w 0xf8403785bd0ec6 0x2d40228b99033a 0x18121f0c38d0106 0x1bc31b8e9d0ad6))) (q (q (w 0xf844b884530c1a 0x124c0e182090392 0x11c5cc819d034e 0x3a42c083d7003a) (w 0x20c05a838d008a 0x27d43698dbc87c3 0x3dbc3024453964a 0x164439b445388a6)) (q (w 0x132c24e8db50a86 0x4f422985d51a06 0x6ba229c55d0026 0x114c0a18a291ade) (w 0x12b4193873f0166 0xf841698dd503da 0xbc40e182090392 0x2e640ce81a70926))))) (q (q (q (q (w 0x20c00e80b50dea 0xf5c022838d008e 0x2a2a041c0e90b02 0x144c3bb41438196) (w 0x70e3a783e90a22 0x294438681d30271 0xfa407480cb0222 0xe3402382490106)) (q (w 0x2ffc0f1806903be 0x2d1410741d387ae 0x37e42648c171d32 0x1dc15982ab14ee) (w 0xbc417681a7099a 0x2a3c5cc81af0e8a 0x7240ef81d309ea 0x11c1248bff03da))) (q (q (w 0x1e7c1eb8045071a 0x4e454541d38106 0x2e6442d82f1034e 0x1141c68047151e) (w 0xc7414f41ed87d2 0x132c22f874905d6 0x2a2c0e18477161a 0x1a40f680cb046e)) (q (w 0x11c0e982cd058e 0x20c3a783d7071a 0x86c1198a1883a7 0x11646758754841f) (w 0xfa418e8793084a 0x1d1c231421b816a 0x86c22243e18e8a 0x136c1f08113047a)))) (q (q (q (w 0xfa41c6800f0282 0x2a2c08880670e9e 0x712089c0cb046e 0x102c0f5899f09c6) (w 0x19c0e4823d088a 0x1e4c60b807d0e2e 0x10cc0cd421b895e 0x86c5378241028a)) (q (w 0x87408987930bee 0x1d3c1f4838d041e 0x8dc5458111095e 0x18946fc41138196) (w 0x90460b81c903d6 0xad41568409082a 0xb1c54684450562 0x44411b8a8b0226))) (q (q (w 0x12bc1f4838d0196 0xf8428586928227 0x2a3c42d82f11516 0x1d3c1f4838d0226) (w 0x2b46cb8cd28227 0x4440f1848b046e 0x44c37a80690196 0x1e7c0e984c10972)) (q (w 0x11c04183e90e9e 0x3a42c08045071a 0x19bc2f9408387ae 0x11dc26540ad8106) (w 0x7b40658a8b092a 0x19bc6e385470386 0x1a4041838d008e 0x2d8a089c3d7015a)))))) (q (q (q (q (q (w 0xae46f48ebf0e4a 0x19bc6e38bff14de 0x2b4041838d008e 0x105c3d141458226) (w 0x51418f822d088a 0x1cfc5e8865f0da6 0x1604310813913ae 0x1374089838d0a8e)) (q (w 0x19bc26585130a92 0x2b403480470106 0x3a408880b507ae 0x44656a8e4c81d3) (w 0x1404702806f0da6 0x3a422b414580ea 0x1141f381450272 0x11c3378dc70a8e))) (q (q (w 0x2b40348083071a 0x512074c11307ae 0x4e6337847700f2 0xf9c07484950289) (w 0x19bc6e385470272 0x1a4041838d008e 0x3a608983d7015a 0x1c1c75f8aa91d19)) (q (w 0x44c193873d0cb2 0x8240e4849705e2 0x3a406584690016 0x20c337838d0a8e) (w 0x32c5cc843d008e 0x3a6022838d01d2 0xf9c37e85170e6d 0x125452841138aba)))) (q (q (q (w 0x69c08a80cb020a 0x39ac5ff811311b2 0x2b403480e905a6 0x20c33785471b8e) (w 0xe34023804507ae 0x2ffc10381e8808b 0x114169838d1cd6 0x305c3c04083808e)) (q (w 0x318435e8101015b 0x3a6009819907e6 0x3a432b84b31071 0x1e7c08a80d30152) (w 0x62c0ca840b082e 0xa2c1408289045e 0x69c6f5808300c6 0x39ac5ff820711b2))) (q (q (w 0xe342a3804505a6 0x2ab449b4083808e 0x224c18a820306ba 0x13c450687490b56) (w 0x132c32a86571bf2 0x4c0548ded014e 0x724033806301a6 0x29043d181e9016a)) (q (w 0x6640c88581022a 0x62c0ca840b082e 0x2a541248bff11b2 0x151c0228433086a) (w 0x29e0418047071a 0x92412382cd03d1 0x1e04556897a81d3 0x1f7c00084908203))))) (q (q (q (q (w 0x1ecc410857b0af2 0x44e0cb84b4820b 0x255a09ccee509e1 0x354529414598a6) (w 0x1e744bf41c386ca 0x7ae336837e83a7 0x1e5c4c041ed8c3e 0x1d0439e81ea8407)) (q (w 0x22bc60e89628413 0x682107c96d11be 0x1ac455941a18b66 0x8762ed89328437) (w 0x15c4117c47312b5 0x2582158cd8d0513 0x261a15ac9670d4e 0x301449e431f97de))) (q (q (w 0xf5e2de893c86ff 0x15a40f382071881 0x44a0f3c7430ace 0x28c1d543e78a7a) (w 0x1e470243ab9152 0x1056311875b136e 0x24ca229ccf1130d 0x177c2eb893f00de)) (q (w 0x163c29484d688af 0x116600080990b26 0x1cea04dc09b1aa9 0x26c06383071a86) (w 0x140c55c87b10fb2 0x1d8c2b6827d02b2 0x1bc475409b9426 0x1e644b1446991a6)))) (q (q (q (w 0x1e3a245c06f08ef 0xdac49f890505d6 0x84c1d5449386c2 0x16f44c3449d943a) (w 0x1d9c63c8e76895b 0x2de41ff89bb1552 0x206401585bd0f02 0x2c006800f104a)) (q (w 0x18c12e8df88967 0x1cec030817a8973 0x39342ef8efc8983 0x155457a883300de) (w 0x2c00787a1002e 0x294c44844c9801a 0xca63358328899b 0xca447686d90221))) (q (q (w 0x3c3d080171c9a 0x13246ff800d0016 0x19a432e43298f2e 0x221430781da8993) (w 0x3c005803b11b2 0x9c46a44db801a 0x16bc2e6402780de 0xac0d782d3002e)) (q (w 0x3400588251032 0xcb403788d5001e 0x18ec6a088d900a2 0x1bc43188d489e3) (w 0x10a400b4501865a 0xac2788675027e 0xca43c288251032 0x350446c8051065a))))))) (q (q (q (q (q (q (w 0x37fc022817b00c2 0x3c006800b004e 0x23640288501108a 0x16c41d640279a82) (w 0xeb654584c080a3 0x1e6400b8051111a 0x9c476888509b6 0x34007800b0076)) (q (w 0x9e46c806f11aa 0x14663c8b410c09 0x13062ed85b1175e 0x136e3cf887d002d) (w 0x360c43184c1111a 0xa8475b832d05b2 0x176c50f877d07e6 0x3c006800b0056))) (q (q (w 0x2d4a260c0271c9a 0x1d1c3a08745036a 0x1a945de877689e3 0x1d7c3cf84f100b2) (w 0xee43a387410e8a 0x18141ff8b408773 0x16b42ef8a3518f2 0x2ebc6c184b50b4a)) (q (w 0x27e419683b9192a 0x9c726802b1d6e 0x3c0bd84c11066 0x21141c6800b001a) (w 0x39321dcc2d70e8e 0x1dda278c02714ce 0x14a63528501933e 0x5c2948ad703b5)))) (q (q (q (w 0x34005888d0f3e 0x177c2cc4529801e 0x4d42948a3507fe 0x3adc4fc83b9065a) (w 0x39343a2874109e2 0x5ec2608833004e 0xe34005800d001e 0x1b4c3e643b9908a)) (q (w 0x1a841e586971966 0xac2de8aa90ece 0x360c5d788251032 0x3c006800b05b2) (w 0x273c0118da68a53 0x97427984e50a52 0xca401a83b51c5a 0x130441980271c9a))) (q (q (w 0xee4422838d02f6 0x3c0058eb7065a 0x902279c681001a 0x9a4140c2cd0502) (w 0xd446c83b509e6 0xe34007800d0016 0xcb45ab83b9108a 0x3c006800b1d6e)) (q (w 0x393453380271c9a 0x3c26d44f3804e 0x393426dc00d0016 0x158c58e4529804e) (w 0x3a4257866f015e 0x26fc1348069133e 0xed41db81170502 0x1e7c2948999106a))))) (q (q (q (q (w 0x393401a88d909e2 0x13044198329004e 0xee4422838d02f6 0x3c00584f3111a) (w 0x299c75b40e9801a 0x3934007800d0016 0x10e408a4117804e 0xc4c0e480b50482)) (q (w 0x3a41c683bf0622 0xd46a088d9108a 0xb64005800d001e 0x3a60bd8117065a) (w 0x34007800b10f9 0x2ae2140c0271c9a 0x72418883cb1afe 0x1ba41228baf0f8e))) (q (q (w 0x1e7c4768023192a 0xa040fb82d30992 0xd440c802b11b2 0x20cc06d803b104a) (w 0x3c005800d0982 0x45c19682d9175a 0x8e19480271c9a 0x23b40fb86690cc1)) (q (w 0x8c0ed86e30dae 0x2c01d88d90da6 0x9c726800d001e 0x8c01381108047) (w 0x2242011c17b01d2 0x5ec011835d022e 0x1e14007800d0016 0x12cc19640238652)))) (q (q (q (w 0x39345458c95022e 0x340058023004e 0x9c72685df001e 0xec30f8ee68047) (w 0x9e007800d0016 0x135a01ac67306a9 0x17a40a88579089e 0x18c1ee8b9481d3)) (q (w 0x5ec3e082110282 0x446007800d0016 0x2da44d58c0303e5 0x336c19c80df01c6) (w 0xcec0c086170c8e 0xd843218739067e 0x34643e5411783ea 0xfdc17089fd0b12))) (q (q (w 0xd840fa8c1507ea 0x2c30683ac83e7 0x1daa0fbc00f001a 0x15b423686310842) (w 0x7342db8d8d1b36 0x332441288190056 0x325439d80231972 0x183403788d503ee)) (q (w 0xa06007800d0016 0x14bc22483bd0ddd 0xb941718303149a 0x18341b081f5162e) (w 0x2c2c5078a37099a 0x20640158d410502 0x5ec3bc80231972 0x7dc64a873b00c2)))))) (q (q (q (q (q (w 0x2c19487850c1a 0xd2030c00f001a 0x2f9c41a4035880e 0x3c006800b03ef) (w 0xa060bd80231972 0x236401ac0351121 0x3c006800b1a82 0xac3bd81170607)) (q (w 0x18472688251032 0xca43c280231972 0xcb6006800f0016 0x20642bd83350575) (w 0x34007800b104a 0x3934196877d0dd6 0x350446c803500c2 0xcb6006800f0016))) (q (q (w 0xb8c19b818316d1 0x3c4c1a0873905ca 0x1bac181836103ea 0x2064196877f0f02) (w 0x32e40308e4d104a 0x2c19487850046 0x22420c1c00d001e 0x20d414089c71402)) (q (w 0x3c006800b0306 0x8c65c83290f0a 0x2352030c0611c9a 0xb643ac4183971e) (w 0x13ec2b6428185ae 0x18401388ec85c7 0xa0439d40278da6 0x5ec6a088d90c1e)))) (q (q (q (w 0x2c007800d1516 0xa0626d877f07e6 0xc440ac827d0861 0x1bcc7734303862a) (w 0x34007800b0076 0x60a194c06111da 0x384c0c141b5836a 0x6d439f87411c4a)) (q (w 0x1dfc3be83f30baa 0xa044e781db09b6 0x7dc005806111da 0x340058a8b02f6) (w 0x60e0118cb9001e 0x343a1861f0161 0x3b9c03088ed001e 0x1b4c2ea85e91066))) (q (q (w 0x23b401d877f0f02 0x3c005800d00c2 0x5ec63188908163 0x2c41f98be707f2) (w 0x3c006800b106a 0x35b2058c0231972 0x2a84136815d107a 0x187c1da82691596)) (q (w 0x2064470860b139e 0x325403088ed104a 0xf4c3e083950306 0x3400783f30162) (w 0x4420dac00b02f6 0x4460ed87431a9e 0x1e9c0ae81d51ad9 0x2b2c5508b0b0c1e))))) (q (q (q (q (w 0x4446a286671bfe 0x209440c81db0e2a 0x23b40118cb90076 0x3c631839500c2) (w 0x1b4c005817b001a 0x57427e8d6c8223 0x231453187650e42 0x328c1ca88251032)) (q (w 0x175408886f3002e 0x1de405883f30efa 0x23b4006800f0016 0x1b4c0118cb900c2) (w 0x4460c18c95036a 0x2c2c0ae81d5079d 0x1b9c4078acb1542 0x8c65c88250056))) (q (q (w 0x3c00580b1072a 0x1e043bf85f1001a 0x6d60c18c950222 0x1b4c0da89cf11c1) (w 0x23b400581110efe 0x31a44d9411180c2 0x17bc4c886ad175e 0x61441288190056)) (q (w 0x2c401a83ff0efa 0x2364013877f1a82 0x187c47086f3002e 0x2c007806111da) (w 0x60c64a8111001a 0x9c75281da804f 0x32540118cb90222 0x16dc55040278306)))) (q (q (q (w 0x1bc46a81db0057 0xec03088ed110a 0x3934006800f0016 0x223201ac8d9004e) (w 0x3c00580350f22 0xd60138e4d001a 0x5c6718a8b02f5 0x393444281db006a)) (q (w 0x18447688d9004e 0x34007800b0076 0x325200bc0231972 0x22140ed80170056) (w 0xec03088ed11b2 0x2c007806f11aa 0x2e0138e4d001a 0x2c52006cb6b126d))) (q (q (w 0x387c6d6400f8b5e 0x8e58a8930802f 0x5e17683df002d 0x9e3be82a10f01) (w 0xbc018808f112d 0x192c22485708057 0x19c28b8de8805f 0xb52018c45b002a)) (q (w 0x1ac248403584fe 0xee2bd857901ce 0x3c3a030c61f19e9 0x125c5f9408f9cf6) (w 0x1bfc37e800a8163 0x834334806081cf 0x1cdc28386968223 0x5ee379861f0d82)))))))) (q (q (q (q (q (w 0x157c04187bd1209 0x1cdc32c84810a6a 0x44449f86f30c3e 0x60e33482d302f6) (w 0x261a0dacb5f1a75 0x7de25681db8ec6 0x60e0c186bf0d42 0x2f72140c7631c0d)) (q (w 0x259449d894b0bd2 0x1dc005432d930a 0x2e4449f407780f2 0x1d403b4079920a) (w 0x1de7258e4080eb 0xcde33482d30485 0xce64b08b4512c5 0x18d219dc6d712f9))) (q (q (w 0x72405487490c16 0xfa4547832501a2 0x305c147433f8e9e 0x1d1c16b82ed181a) (w 0x12c2a3800b067e 0x3862147c0770706 0xd563a282ef05e2 0x2fb44c08b4512f5)) (q (w 0x2f3c1dd8c0d182e 0x1e21d6c1c90016 0xcb415b83f30f02 0x16a41358653182e) (w 0x2a41d68d130e92 0x3440ef82310476 0xd545478325014a 0xa3c26884c7092a)))) (q (q (q (w 0xfa41c186a100ee 0x1e4c3b9879f0e9e 0x145c03380650b0e 0x1e7436285130a1a) (w 0xe0c350833e80f3 0xe041aa426b80ca 0x1e413587450e8e 0x1e4c28b850d0d8a)) (q (w 0x279436640798f3e 0x1d3c1f4838316fa 0x376203cc0790f3e 0x1114135c3f30f02) (w 0x117c32f820d045a 0x77c1e283f1182e 0xfa41c183250e92 0x33430f87930e9e))) (q (q (w 0xa3e03c899f02ce 0x187c00583af1a41 0xadc518819a856f 0x376c2fb8c171bb2) (w 0xbac18e83f101e6 0xa3c3a382ef05da 0xe0c0b080cd02ce 0x126c4cf87930ee6)) (q (w 0x196a079c0790c3e 0x305c1168dd9150a 0x5c40c8812f088a 0xbc41f882b7034a) (w 0xc9c42d84f505da 0x267c24d80f30646 0xfa41c180790c3e 0x1e63b987930e9e))))) (q (q (q (q (w 0x3ce49c836311fd 0xfe42b785af1265 0x1e041f989f1199e 0x30320b0cc171bb2) (w 0xbc4005807509da 0x16430f87491d62 0xe9c1f8428f94ee 0x35cc27686910d12)) (q (w 0x1d3c3af828f0b46 0x159c03a428f8ee6 0xa3e147832d8ad2 0xcfe14581df0466) (w 0x1d1c2d28ddb00b1 0xcfc1918325014a 0x1d3c1f4875f0706 0x1e43b9879f0f26))) (q (q (w 0x2d4052816080b3 0x1b4c5a5866282c3 0x8cc3a28dd90efa 0x58460b8323064e) (w 0x1d3c1f4838300b2 0x11c202cc79300f2 0x291472084f50146 0x2fb45af405980b2)) (q (w 0xd8c49f407997a6 0x50c5474161920a 0x50e3a286210c46 0x72476d83650671) (w 0x365c03b874901aa 0x36fa19cc2eb148a 0x4261c18109032a 0x8fc08485830239)))) (w 0x402084c0450706 0xb5c22e8f6d182e 0x203 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,3652793136153727483908),(2,9039904515644030443671),(3,8892402627248079167657),(4,10403119255),(5,13825851550),(6,1053942375946723382),(7,62128715948105),(11,76472601713314080195051666),(12,855784545857093782),(13,528130862587728608763308392004059899494404),(17,7379517346744718032950),(18,745542),(19,8523595823),(20,1062978720179380399),(21,100059316658183),(22,92367500042293),(23,118779581367929166826094596),(24,8670893063630996660410),(25,6913015815),(26,1080961229026320552),(27,106663500767378),(28,106663836401810),(29,6612753856283363941994009861488658),(32,145138219417609),(33,139654688628923),(34,110513066680473),(36,11275534473),(37,13423018121),(38,13423149193),(40,314465183129655625249953349638),(42,1058466322244468931),(43,139104127639741),(44,9335119981414461022360),(45,8523669551),(46,30789882634260),(47,30240126869529),(48,1085496718383702182),(52,13691617436),(54,14942214005766452543494),(55,2089179),(56,62129789821001),(57,2555858464789129534723152861593606),(58,13020446866),(59,1040444775902650537),(60,76775645036636609629831262),(64,127006143865001),(65,72846340961476386118508697),(66,576945347238037414244772921492),(68,252231819058225183),(70,113263322398919),(71,628949710917522896280844255285),(72,73751264213560905069519000),(73,1062978719441445059),(74,1058467972988494019),(77,309512818472611724547940466692),(78,1270064574820999191),(80,76171182131344441756639418),(82,10403119253),(83,4706091019217080967890390918381721),(86,139652607500350),(87,129758010237125),(88,8892402627248079364297),(91,544964694386090003),(93,932356736383549611),(95,265743167897444377),(99,10182836931263069331474),(104,85772108734610),(105,98966516703378),(107,9002839869818708189336),(109,4685725226541284319257),(112,32644797397580346506215430),(115,132507192058014),(116,3679795838814065491658518570914565929669099526),(120,86871620378770),(121,8855256894083771007033),(122,100066162565266),(127,60755311598650549368700949),(128,5152311461764172606901389559562302),(129,427872753006354440),(130,16949563685900829422271319307379146758),(131,7010587004609114611861),(132,41210794143718150709517082957486170261),(136,1085496718316200105),(137,14966964375),(139,299614738767378428532627652612),(145,860289794953273506),(146,51683153895453),(147,22971656846727531370512390),(149,68725584126005),(156,70730720777161780380655810),(159,2454426594314630509412482199633924),(161,9335092957617874968729),(162,131954818023515),(165,139100435644470),(168,15620274842887707389361493037923041286),(175,74962108728771123229712581),(176,9371765728147974070329),(177,918838790138970266),(180,9002839869819446370461),(181,1080963976328511582),(183,62129789829199),(189,8892389116999288594608),(190,16712114228),(191,85232664893609171287769109),(193,9372031486162768306302),(195,119857573224594),(197,7969853728537095381128),(207,2292112845403273377191477546893316),(208,51683153649689),(209,1297054836638056472),(213,88521290514584),(215,574473698879455158262861996185),(218,139651399532669),(221,16711991515),(223,1139540462862295221),(225,140200014946395),(226,71939794188730202393526444),(229,544964694721716244),(233,136905304801392),(237,1144052852273807452),(238,71335294173751263377039523),(242,94569275629730),(243,8560329702125839384745),(244,98967590576290),(245,9187519004478375608489),(246,9187537021625664159913),(247,71335294344894647226482863),(249,2454426605195184269388278644391940),(251,139654889193580),(253,843855),(254,10846928735012546469922),(255,10847144907794861588519),(256,139650057699387),(257,136905304817776),(260,1121531012893302953),(263,1080990369036886128),(264,70729171052474814881349786),(267,819750800968704162),(268,1035923583082487970),(269,14315182367881767813124),(270,981884782848499766),(272,136352864600133),(273,855785096552505507),(275,69826169856062),(277,855786745887121574),(279,138551887888453),(283,9334867745749259747474),(295,140203706269879),(297,6577119285),(300,69823546702512806597869726),(301,6912696373),(303,70729318639943150436868250),(304,2545889393294543290374),(307,8781708649257691111597),(309,1144019320927617118),(312,562984042241605677),(317,14462607681895216250904),(320,9372081016404565524542),(321,1080992565644656752),(323,1080961229026295973),(324,138551887888404),(326,1044962122311393487),(327,345768926495405335121837932450369512980642),(330,847518161394742433962626944524475050959618052),(331,71335294362929935181734050),(332,138554169442397),(335,574473698252265855907775398024),(338,1121525515335098537),(340,1040445327000658083),(343,8781695141206178586799),(344,138551887618068),(346,1135035763588440154),(347,4766940730859032116776687470133406),(349,31133308090688029027598340),(350,1024113),(351,1369121227842879528),(352,188186834760201105790816354310),(353,1369155862660481064),(354,16711901371),(359,72846340749793457857699976),(362,1080961229026328744),(369,6308986957),(382,855786745685754026),(385,20605244905497411524121488118362800132),(386,62129655504975),(397,98966986522773),(399,1144052859521712237),(401,846777897163456660),(404,8892389113699075735710),(406,14698569890),(411,8892371076208338976932),(412,40546322229170572714883674830613586082),(413,9150665994297548857451),(417,69826572542026),(419,68726724976693),(420,1053944575775580218),(426,76775645036653652596924595),(428,9150395774467387613225),(434,745494),(447,1135035761172521014),(457,8560329705973794463902),(459,8671010170415783207082),(460,8707921669112951423141),(464,98959805005829),(468,138554169589859),(469,604170356437490934879188353175),(471,8560329705973593170078),(473,8670956115124821647538),(481,68725651234871),(491,138550679674934),(493,37386952532005),(496,909835989534924979),(497,1393949039853733156279489446469296824544002052),(498,13691756725),(499,14966939799),(502,131957100691583),(503,139101912670389),(510,53880633597989),(513,1188987688578252809),(514,279808000370303285935342747654),(522,8781695141208124833938),(525,16019632295067076962418694),(526,7181099061),(527,138554573144189),(528,12629004750034642023317240070635831300),(531,70126220951332925262340261),(532,62129319632943),(533,1486237360290619461),(536,307032101584110996091390001156),(553,1144052858447954015),(554,450591),(555,12214591542),(556,817078208771338063420154093587),(563,4899495972),(564,8456454161),(571,140202363191386),(572,1135039063197212796),(573,13423386818),(574,13691822274),(575,13691846853),(577,6308831299),(580,999920078253678739),(581,17113677914),(582,15905603620),(583,1053937981793280162),(584,12027736546106405347394),(585,5152336215728590849645936627884073),(589,8671014676765800259753),(590,40546139578531209927904404935361749144),(592,423388947407233093),(593,8080624264973510942872),(594,8389353540),(596,855785096552456355),(598,139654889193565),(600,1080992566852182088),(602,14966964382),(604,9335124487216131694765),(606,16913219604),(607,16913244333),(609,34155622806354488434294788),(618,1024077),(620,62129319567395),(622,8855482102108055453832),(627,1071984270166810819),(634,139100503318676),(635,51683154042906),(636,817073675336435017756311044138),(640,9335151508813493272732),(647,8389533787),(655,819750801170038951),(657,138553095847968),(658,1058466322647048375),(659,7315169300),(661,21103766325435267874738477549570097158),(665,14027415752),(669,1121530463137636505),(675,8560329682881969725576),(677,8389410861),(679,14499424598950345228292),(681,8523751501),(683,12396716465226540220488),(687,114912791199944),(688,131955422773452),(689,131955422773448),(690,131955422757064),(697,14831616020),(713,68725584248858),(715,69823841733316148160954516),(716,8389378094),(718,1135043461243666541),(719,193134968324319696343904960528),(720,7010609521507941212313),(736,8389533773),(744,7181082669),(758,69825901322319),(762,138554573144170),(765,138554572750906),(781,7181197362),(790,490946789235949621),(802,8855256909476933795897),(804,909391),(805,14499438098204019703812),(808,6693457642115383086335111113244739),(818,999920078253842627),(824,8892393622247847714991),(830,71335294173754012357468323),(833,72241656596165144261968018),(834,72544183288993740881756202),(835,6577102867),(852,876621),(858,14315236413278399889412),(859,68727060521005),(868,138554573168874),(869,8781713157805590405283),(871,1040435979809603753),(872,138554573168797),(877,1148547113099706558),(888,8892389113699948421276),(890,7527100343922078220436),(896,846779546229661850),(918,16913219677),(919,6715371509697263091765),(922,6693457643626835562802872377180227),(939,2271830445472209030954462866440196),(948,68726658138172),(965,999919527357079706),(967,9002929941811993870489),(970,1810500),(973,8892389109849510027427),(978,126456052408487),(979,68726054035529),(980,7584178244),(981,4899381273),(982,14647012050793696116740),(983,14794586003383372529668),(984,14794631044877875544068),(985,15089787958356128956422),(988,982955523689030385706866073624),(989,69826169856038),(991,14610163604140780027908),(993,14942204997467551956996),(994,3186967),(995,14351918195407746891782),(997,14610172612439680614406),(1003,3252501),(1005,3219755),(1008,3186971),(1009,3219739),(1016,3318049),(1017,1630230),(1018,3219787),(1019,1541591888941272553707278082113540),(1020,3252519),(1021,9002857885317668905129),(1022,846779545692692634),(1023,1080966173539663930),(1033,7010609525906256240800),(1034,8389492827),(1035,11476992165),(1037,3187015),(1039,1630359),(1041,3187019),(1044,126455917600820),(1051,2515296122368746694291070814126084),(1052,596759038582046463027678879880),(1054,6577430605),(1055,2576143350272859703850055873200134),(1061,69826572116015),(1062,12080996517),(1063,1237083),(1064,20855925909872747059740678),(1065,252231817850200084),(1067,8523579472),(1069,846776247090700436),(1071,1099007516393103538),(1073,6107357209),(1075,53880633597973),(1080,1139513522478555290),(1082,75262569062031781549850772),(1088,8389091357),(1091,32989040255001),(1093,6862999526923884249145),(1098,14462675240287337824262),(1100,139100771770522),(1102,1071985919098699949),(1103,138554573111398),(1106,596759038692789997659016020127),(1108,73751264213560905136619668),(1110,562982392772861993),(1112,76171182144862937689981130),(1113,1139544858760683540),(1116,8523751503),(1119,9372026953419103010875),(1120,62127574786089),(1121,69827377717328),(1123,69520245219352135603650710),(1124,571989592027619366),(1127,1058448727709048926),(1128,139654889177110),(1134,113262516822174),(1137,138554573168861),(1138,8523595807),(1140,71939646596776409353797790),(1144,819754098429468729),(1148,981884784526180375),(1192,119860189937733),(1220,544968543952085028),(1221,73751264213560905203736724),(1222,8523301092793580413097),(1224,14462598659850004201478),(1225,1582191371073917402547305542893572),(1226,2089281327771555914135819929124868),(1227,69822882502621565881204900),(1228,69826370822199),(1229,104466155479194),(1231,139104127639708),(1232,60480052543561),(1233,8855500134100428792012),(1234,604171565474004530247731839138),(1236,1062978719374139562),(1237,14351864145614343290884),(1238,6174253081),(1241,14499483139698522718212),(1243,127008828154002),(1244,1468243304356839490),(1245,8389378077),(1246,1076488967493869762),(1247,139103053766828),(1248,1135006073419169829),(1249,1058450378654703779),(1250,1099007517198532786),(1252,279253966913945625),(1253,7248560195),(1254,846779546229530778),(1256,544759813722670512407171031194),(1257,1220700),(1259,69823804956933137469309123),(1260,15705358435),(1261,103915929796773),(1262,8523669577),(1263,60480320782378),(1264,1135009372759359586),(1265,131404995747998),(1267,1121520566123536562),(1268,1085496718316355754),(1270,62129789820970),(1271,1071985917487964323),(1273,1769969080590188548),(1274,7248601124),(1275,6577266724),(1277,1121496924677259414),(1279,3252551),(1281,6913015887),(1282,62129789599789),(1283,91817744670823),(1286,102266796671027),(1288,495452590436900937),(1289,8389353532),(1290,69826572509246),(1291,1121523315305259177),(1293,16980213949),(1294,104465887043734),(1295,8523571262),(1296,140200283381914),(1297,14966317118),(1298,5),(1299,1121500773102297238),(1300,102816686727318),(1301,100617260621977),(1302,121506236637330),(1303,1040463),(1306,1040446),(1308,855787295844245658),(1309,8523472958),(1310,8523489359),(1311,8523472928),(1313,102266125508775),(1314,1040432131384615062),(1315,8781695141208057634985),(1316,69826572509222),(1317,1135033558256959558),(1321,140200014946454),(1322,11073765449),(1323,1884165),(1324,117571651816631147593515012),(1325,8781690621113876734121),(1326,37387220983845),(1327,7583899656),(1328,252231819259576340),(1329,8389533788),(1330,71939794188723605458084010),(1331,1564799),(1332,100617461874815),(1333,6174760986),(1334,62128715800608),(1335,1098981125765111972),(1336,7010609525906390458528),(1337,66524144902149),(1338,8389533756),(1340,193137688850243785514731831302),(1341,1071985919501590726),(1342,128651249950725),(1343,8523309111),(1345,69823804902848700724215863),(1346,16040058974),(1347,69823804943418487947124798),(1350,100617059377302),(1351,1139511872942653588),(1352,14351864156059703754756),(1354,8560329682332281020552),(1357,7248560201),(1358,1062978718233223331),(1361,6912983113),(1362,1193505031496794116),(1363,70124486750212318741995656),(1364,1024108),(1366,876594),(1367,6174449689),(1368,62128984006692),(1370,6577152053),(1371,7181131829),(1372,14315015698961427202052),(1374,1121530461124108441),(1375,6936818042710168141915),(1376,8523251547150365376687),(1377,1139544861982818495),(1378,4563836953),(1379,6308470809),(1380,6577119251),(1381,8389484604),(1383,1139515171880190122),(1385,71032730672951778725888163),(1386,1040494),(1387,8523751531),(1388,9002839869819446075499),(1389,1024020),(1390,69826169856070),(1391,139654083887229),(1393,69826572542046),(1394,1044962120432017571),(1395,1071983718196240547),(1396,1121500773102297254),(1397,7315496992),(1398,50579749675031),(1399,14352008280046624096260),(1400,55617229322867031479206024),(1401,1144014369366753333),(1402,745552),(1403,753737),(1406,1022421581300048022),(1407,6308683801),(1408,252230719546662932),(1410,270246767524913172),(1411,9002839869815889084508),(1412,109963645780026),(1413,8389484580),(1415,15906439365),(1417,1071986469458731210),(1418,62128715956297),(1419,495452590436704297),(1420,60480052191273),(1421,252230719546621977),(1423,8707921672961711399006),(1426,7382818854),(1427,855787295844262058),(1428,1040454),(1429,69826572509278),(1430,68725651234869),(1432,132507057873052),(1433,13355901022),(1434,918833841128644764),(1435,7248601156),(1439,69826169856094),(1440,23575750731575332442406918),(1442,7584178212),(1443,7382818889),(1445,1630302),(1446,843826),(1447,604173378862733952191225413783),(1449,70730351788228314702299290),(1452,9372081028507650031742),(1453,55617229250800640274382984),(1454,270248416993779748),(1455,139651399532613),(1458,5152326321881675633144492010799299),(1459,9002857885867424055347),(1460,255037108223340089959562477572),(1461,7584178249),(1462,9372067508360704237721),(1465,647200),(1466,98967321829435),(1467,8523309087),(1468,8523276319),(1469,56631157661718),(1470,131957302050973),(1472,8523251547150365376681),(1473,12684599404),(1474,1144042955796766823),(1476,10805797016),(1477,855787295844245674),(1478,103366643867802),(1479,8523726939),(1483,855787295844130979),(1484,60755311598650549368701076),(1485,1098977826156290201),(1486,12080865429),(1487,14647012062340782800900),(1488,1080992568865447998),(1489,252231819058356271),(1490,188181697009966716149051817988),(1491,8389492813),(1492,8523571270),(1493,1071985919434211494),(1494,499930348655099951),(1495,8389042205),(1496,8892402629447102578844),(1497,1067481766225600674),(1498,126452226678852),(1499,8670825501939333480621),(1501,1004406083547447455),(1504,63475284052850869712134291),(1505,8707921675712101736650),(1506,1062978720179642575),(1508,8670969634721743126735),(1510,1071985916682657955),(1512,1071984270166769859),(1514,8892402629444485013660),(1515,8523571222),(1517,628946084214071732561583530186),(1518,69825297080375),(1519,131957099831405),(1520,7248633924),(1522,6863008542919232012345),(1523,69822948220969),(1524,810731503931039785),(1526,8855491099960185708638),(1528,8338932739496235008195),(1529,8892402627248079315142),(1530,71939757146614470708412578),(1531,131405465313438),(1534,9372062984418836283486),(1539,819747501359702073),(1540,51681744576537),(1541,279798931323641768027426439172),(1542,990912328639266975),(1543,6308798531),(1544,8560293671679284551816),(1545,1144050660901961848),(1547,17047437407),(1548,819754099503210553),(1549,598036),(1550,572013783631921158),(1551,817072465930968525416092418074),(1552,745492),(1553,119858847801396),(1554,6912696375),(1555,745549),(1556,77),(1557,69826572542014),(1558,68727060521013),(1559,188180185373013794954013704196),(1560,574474002033287802400930152614),(1561,1099007515789025443),(1562,127961457930101946042142434174429724459012),(1563,770065),(1564,7),(1565,1022421581367271574),(1566,9298194910891220017246),(1567,1144046258962497648),(1569,7181492274),(1570,571989592027619350),(1571,6107340825),(1573,69826572066863),(1574,62128715800605),(1575,68725785600073),(1577,745545),(1578,1139513522210029631),(1579,1099002568590680211),(1580,572019281995718711),(1582,1769965783800217604),(1583,572019282264154167),(1584,1085496718383702214),(1586,59378191736873),(1587,563016477834649641),(1589,360328106927792153),(1590,73752260351253334273065112),(1591,32439351549981),(1592,6174449693),(1593,434205),(1594,1071986469458256035),(1595,7248355364),(1596,8523579471),(1597,8855509136350269907053),(1598,6174449683),(1599,12961048040515706352129054648999919620),(1600,1582141852867735494570305571045380),(1601,4631060530),(1602,6912663605),(1603,136355146301539),(1606,1135039063399309484),(1607,1144046262788341919),(1608,1040406),(1609,1237119),(1611,9372081028500267327591),(1612,1135033558256656420),(1613,9372026982009962094644),(1614,8855473082259450224692),(1615,8389091381),(1616,8523669583),(1618,1297080125405495320),(1619,6174531615),(1620,7379517383580169338937),(1621,6308454419),(1622,1024073),(1623,6308405267),(1624,1801457994903552024),(1625,172884213124847912410340576285265223532548),(1626,100063678734341),(1627,14647025573139664912388),(1629,5302198280),(1630,6936804533563037032601),(1632,8389042221),(1633,8389091373),(1634,69826572148783),(1635,314474552378751796446673027076),(1636,68726389317673),(1637,12027736557651680100423),(1638,118479416146543790858043398),(1639,837769596450357306),(1641,1035932929870848162),(1642,753681),(1643,139654889398396),(1644,873798943896707223),(1646,1220676),(1647,499741),(1649,62129588052009),(1650,9372081028500267262046),(1651,13624737991),(1652,193133759398500078415725510660),(1653,1810452),(1654,12027736546106405306390),(1655,628947291590153148874473242750),(1656,1135026961388634207),(1657,69826572410959),(1660,5111773883283580249216887905919112),(1661,884741),(1662,252231819058339862),(1665,1135029166586609861),(1666,1098981125563646105),(1667,1927017100693637863179502787624964),(1668,8523751527),(1670,434211),(1672,445889352217042980),(1675,16107839691),(1678,8892393622247847977167),(1679,34156213048128250493419567),(1683,8560262138234816569415),(1685,170849024859902946555495235588),(1686,1399617497595567998504921670402052),(1687,6577152035),(1690,9335137999664885547210),(1692,8744752089272260313242),(1693,1024068),(1694,76775645059173299799933110),(1695,7600887321317233541270),(1697,1751954682080706564),(1701,59380205002793),(1702,8389238857),(1704,59929558032404),(1705,4021804570024283095060),(1706,8389361714),(1707,3431405176874147921956),(1708,112162871140533),(1709,6644080660),(1710,3355746324),(1711,30789882757145),(1712,8707921672961711882405),(1713,571987942693027887),(1714,1080966173539803194),(1715,104465887043750),(1717,544968543817842713),(1718,188185324230183448801647394820),(1720,70126220838741285646262440),(1722,1024050),(1723,6308683807),(1724,534845714274290528294783828104),(1725,68725651202101),(1726,8523276313),(1727,8389451853),(1728,107212853936277),(1729,571987942693027871),(1730,136901748514943),(1732,69520023853916902279889046),(1734,8389353492),(1735,1139513522209980564),(1736,101553901346193908850819104),(1737,837768498012176421),(1739,9002857885317668872356),(1741,8389410893),(1742,8523096095),(1744,71335294344912241560273103),(1745,1548413),(1746,8523702375),(1748,8486340043501166444638),(1749,117570471166459235906142212),(1752,102816619602077),(1753,8117553796212875280533),(1755,572013783833698354),(1756,306275564543836180),(1757,831929560123177414784297730070),(1761,572019281391706159),(1762,1024029),(1763,70126220762172394527023240),(1764,57430913249739798144680103),(1765,855784546461147305),(1766,10323003935430875534498645089957017381335975641092),(1767,1144046262183952436),(1769,9187325324955051434148),(1770,72845197051658138817970329),(1771,49515893021059882311932294552961187875),(1772,1144014371111813214),(1775,107212988154007),(1776,900829338626359447),(1778,8117553787416043864223),(1780,71335294344902343740719266),(1783,62129319616557),(1784,14499649805322006167556),(1790,69827377405958),(1792,1067454278904684692),(1793,103915929772194),(1797,1085494517682479270),(1798,463901551501918253),(1800,269893900405549592242462785540),(1803,860282098304696475),(1806,13691756731),(1809,557085),(1810,9335110951675620638893),(1811,1143997876692287541),(1812,71032583247640519694049452),(1813,8523224525002509721750),(1815,102816619372694),(1816,56826302738952798155849876),(1818,114912388505794),(1819,71939646596776409353871518),(1820,92370051023005),(1822,127008827957394),(1824,1040435979809628329),(1825,8707921669112951423148),(1826,1085498917339250839),(1827,1076489519061254295),(1828,1541626550355567458642216200830982),(1830,1144027566728003710),(1831,574474002033256276653447127206),(1832,8892371099299022782633),(1834,1040432131183288470),(1836,7010591510957521100953),(1837,1053941277240696884),(1838,14351828114618972332050),(1845,8892371076208338976904),(1847,12961311753935049406152310165994520580),(1848,12215083159),(1849,72846340749794557503545480),(1850,72846562340430665466871964),(1854,9298212981914779746415),(1855,16108044413),(1856,1135039063197188164),(1857,7181205540),(1859,802893),(1863,1139544861982818491),(1864,50582904086557),(1865,9002857885317668946084),(1867,58639912743720936706351157),(1868,9372026982013317546022),(1869,139654083772511),(1870,139654889177183),(1871,247727119919251481),(1872,21103583714416332946942206356913963012),(1873,73751411801025943633764521),(1874,68726657818665),(1875,579387977797812130688010534940),(1876,106663500767381),(1877,122608030015637),(1878,1144046262183968822),(1879,1080990364607701016),(1881,990912328102305951),(1882,1062978719843868847),(1884,101553901332675413387313184),(1886,1144046262451945540),(1887,138554573144173),(1888,1144014369366753339),(1890,69825901379663),(1891,1080992565913108607),(1892,8191345281054136459435),(1893,14315177848892333588552),(1894,71032583247640517277892755),(1895,131957099831356),(1897,130304208838818),(1899,7010609527555859292335),(1900,9002835366219147919508),(1904,508965588677615657),(1905,18611098680633183853303480515362422790),(1906,1044962122311262411),(1908,8560329705973794521246),(1909,628946084140271246017618886854),(1911,9371765743541136859193),(1913,8707921669112615887011),(1917,9297996781647626756220),(1919,9372062984418702459000),(1921,584378731273516561667997401258),(1922,1144028117624897718),(1927,1144016572014461054),(1928,73753145984136000673587359),(1932,8707921672961711890605),(1933,1080992568865448047),(1937,8855274894737781014583),(1938,9297996782744386895935),(1941,9039976582587138564269),(1943,8892393622247377756318),(1944,68725651308573),(1946,1135009369068240949),(1948,1080992568865448030),(1952,8855473085561676226654),(1955,990912328102043799),(1956,986394981894971547),(1958,1080966177230921820),(1962,1062978719843958959),(1963,139654620708959),(1964,508967238280929373),(1965,138550948110394),(1966,106663500800151),(1967,8633913994994082898033),(1968,8855274923878597517424),(1971,118477608298061224646672390),(1973,927842140230459543),(1974,8117553791813754970268),(1976,138554572144733),(1977,8080529691030267969695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2468074 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198c11c818b11b9 0x34f478285830202 0x10d40848a6f064a 0x33c022838307e6) (w 0x40606580750672 0x82c11a85a10015 0x47660b80788213 0xce40d38813051e)) (q (w 0x40408482ed008a 0x1dcc06780cb046e 0x1e741c181430f26 0x62e1f480590e9e) (w 0x43e222810f0481 0x4240c5800b058e 0x33c06582370202 0xe0c0a187930ee6))) (q (q (w 0xfa43a7879d00b2 0x96408e418b863a 0xbb40c5807d00fe 0x32c11b80750672) (w 0xfa43a783830286 0x1140678b0f0f26 0x50c3a7874900b2 0x1e20c5c0590706)) (q (w 0x8f42228187076e 0x1d1c2b38325182e 0x1d419c80450316 0x33c06582370202) (w 0xe0c0a187930ee6 0xfa43a7879d00b2 0x19643418eea8203 0x11747b6811c8317)))) (q (q (q (w 0x1d43a482ed0316 0x62e587874f023b 0x82c5d9801700f1 0x79c22f8c170cbe) (w 0x1d419c81010316 0xfa406780cb046e 0x1640a180450e9e 0x5e3b987930706)) (q (w 0x8fc2c18d790109 0x2c3c3a382f1023a 0xc9c42d84f516fa 0x1e4c3b980170646) (w 0x1143ce874f07d2 0x5e1c180590286 0x8ec15b818f0229 0xe5a03cc2c7047a))) (q (q (w 0x644212814709da 0x5c403c84451c2e 0xbc403a87930ee6 0xc8c42d84f505da) (w 0x1b1c0d480cf0f1e 0x1e7c00b86c5133e 0xfa43a780590286 0x305c3be40178706)) (q (w 0x1e63be898680b3 0x25a4042cb5f0949 0x1e603c877d0203 0x114c080c77f0201) (w 0x1a7c369870500f2 0x187c1768f6d0246 0x31dc4ad411d87e6 0x51e205800a8287))))) (q (q (q (q (w 0x402091c123055a 0x1b4c4f18eb30e0a 0x12640a181230d3e 0x474193873f08c6) (w 0x216c022861f00ea 0x11141f983230392 0x6445e0411d8706 0xe5c005418b85e2)) (q (w 0x198a11ac61f0246 0x1fcc119c6590466 0x1a7c70b80b301aa 0x1cfc0c582350e0e) (w 0x111408e82f1064e 0xe0c191885b0c3e 0x197c40f8114823b 0x47411e822d0476))) (q (q (w 0x114587861f0d42 0x14341918e01191a 0xe0c00b86d10dea 0x1e8c25a86da823b) (w 0x216c0058235054a 0x1cb43b181428317 0x12642a080751d9a 0x114350818b00fe)) (q (w 0x7247008c8d10b6 0x1b4437a850d0646 0x4740d38383002e 0x1c1c384800a8317) (w 0x4740d3818b0466 0x47630f83830646 0x109a0c5c40b0769 0x4040a1422d847a)))) (q (q (q (w 0x217c116844507e6 0x77c190831d00ea 0x11430f83830392 0x71a080c1a70196) (w 0x1cfc2318075040e 0xf847884143864a 0x4040a187410e8e 0x2c065861f0706)) (q (w 0x1a2438287090d16 0x5c58786a10da6 0x2542080c11d008a 0xa242b882810b6e) (w 0x2c02a83f3082e 0x82c10380390212 0x1a8408086590cc6 0x11400b8b0f0c3e))) (q (q (w 0x15608e80cb016a 0x118c1f0873f0649 0x198c103803909d2 0xe0c02a87070466) (w 0x32c0228b0f0c3e 0x36344a84039823a 0x303402ac2890ae2 0x187c45885190203)) (q (w 0x47405a8017008a 0x82c005845d08be 0x2a084c0390932 0x48c08782c70202) (w 0x22c434f889d0a32 0x5c022861f0212 0x117c00a811d016a 0xe0c01c849908ba)))))) (q (q (q (q (q (w 0x303460b80788203 0x2c12182cd191a 0x1c14384864d0cae 0x1141c181010da6) (w 0x126422e845f002e 0xc744e240798072 0x47422f80790642 0x36cc02a40398072)) (q (w 0x1a44132873f191a 0x77c0e38325050a 0xe403a820705de 0xe0c08e80b50196) (w 0xe600b80450c3e 0x1564bf8d8d12c5 0x31b203cc9d70b09 0x792080c73f0e8e))) (q (q (w 0x185c39d41098516 0x1bac1fd877e821f 0x48e13287fc823b 0xd3a0a1c1690355) (w 0x33944b8416981d6 0x25424480748357 0x82e16c8e9e838f 0x2e3a116c9951649)) (q (w 0x2c544a942338db2 0x34244a9423592da 0x16bc4b4423792ae 0x1a7c28684ee8473) (w 0x14fc34e423b8d32 0xbb41dd423d8d32 0x192c23589b2847f 0xc640ae8d2a8487)))) (q (q (q (w 0xda402e8631016e 0x30c35985710186 0x1efc3dc8d2a8503 0x1bdc37c800a8513) (w 0xa3e1be8e588517 0x39ac03b84970095 0x391471e866101d6 0x291472081951862)) (q (w 0xab6106866906e2 0x265c25b8ed30e6d 0x382c00582c91ce6 0xb2610686690cc2) (w 0x12c41c81e9048d 0x198407582c91c6a 0x30c47228e3d0c46 0x19a45c08e2b032a))) (q (q (w 0x65c00542c9841a 0xbec03a431d8a82 0xc862a284b485f7 0x1d219cc0a5064d) (w 0x176c57140cd819a 0x33c1b98326867f 0xbbc17880748703 0x177c037892c872f)) (q (w 0x67c30143a79846 0xe2465e419f8c0a 0x2464016890a8713 0xb521d6c413080e) (w 0xed216ac2f31dae 0xbcc22282d504fe 0x6741df890b05ab 0x16c43028767165a))))) (q (q (q (q (w 0xb540b481868773 0x80448583d91132 0xeb41dc89170f26 0x5a648685d7120e) (w 0x8043c9850f122d 0x244c0b482f31216 0xaf44894169921a 0x270c0498e96830f)) (q (w 0x2b5c48843b9933e 0xef603789191226 0xef471289bf0771 0xf6444c8135027a) (w 0x242c1798187122e 0xeb40b4806f0402 0xda44778c1906ae 0x223c6fe4169920e))) (q (q (w 0x5a43cf89171232 0x24420b4c90700de 0x84c13441878d4e 0x38ba1d6cac1069a) (w 0x23bc0b4890d109e 0xee660c890706d2 0x8040958793122d 0x5a448683b91216)) (q (w 0x3bc01b412b920e 0x253c16d892c806f 0x2ce059807481df 0x2c0768411118d) (w 0xee6757890482d3 0x7ae3a3874303d5 0x2812007c5db001d 0x26dc1d743bd8dc2)))) (q (q (q (w 0x14fc38a89bd00f6 0x139c20a8138875f 0xe2c4c54139875e 0x18843118074875f) (w 0x96612c8074878b 0x18c03380d10de9 0xbc41f28dd2879f 0xe2c03381e3079e)) (q (w 0xf7656d8986879f 0x3afc5f687651d39 0x10b47208ebf03ee 0x6ec3d08043077e) (w 0x3a721f8c79d00de 0x1bc0218bed1552 0x29143ce87a11d7e 0xbc41f888750146))) (q (q (w 0x7dc0dd83cf0022 0x1e743d08ebf00de 0x1bc27081388147 0xd541d7807483ef) (w 0x1e2178c7a10e9a 0xf1450b879d1a06 0x28c05282f10ace 0xbc40fb806f0376)) (q (w 0x1e84336806f014a 0xbc203cc0a30376 0x4e40fb806501a2 0x6ec3d0866d00de) (w 0x28b43c582f081a3 0x1bc0dd80790b4e 0x1d203cc0a301a2 0x161425d84951b8e))))))) (q (q (q (q (q (q (w 0xf1403c828d1dd6 0x1e8450b838b0146 0x1e60dd866d00de 0x28e20f83a913c1) (w 0x3465ac841f08f1 0x1bc03c80430145 0x2ca2021c7a10f3a 0x1bc06840798902)) (q (w 0x33e2051c79d0f42 0x14ec023858116da 0x1e7403787a10146 0x10e0dd866d0086) (w 0x12f2051c1990725 0x237c45788770136 0x3464b1897f0b62 0x131c0d385391dd1))) (q (q (w 0x35424081190cb2 0x14ec39e8c910af2 0x11cc4ab85810cd6 0x34ec2b78465016a) (w 0x3a6c1c889811ee2 0x4e63ce897f0f2e 0x15ba0fbc06f12c5 0x22bc43b809b8136)) (q (w 0x25fc2db80f711be 0x1e7409c81bb12c6 0x5540ae86048273 0x3b4075825885e3) (w 0x3b6013859881d7 0x1d141a881c11b11 0x1fa440d84908383 0x180c60781a30a42)))) (q (q (q (w 0x9662bc856d0c0a 0xd561ff8bad0f05 0x237c4578b411dc5 0x175c0fb8e9a8717) (w 0x13a45e1820e83ef 0x57c608420f8126 0x2fc4086810b08fe 0x50422286651712)) (q (w 0x9a4033806304fe 0xaac0058075041e 0xd34055818f172e 0x1cfc3b8876f1452) (w 0x2b3c44c83d90e7a 0x2ae3c98981080e 0xb5c1d68f1b0d09 0x1a8412682d91272))) (q (q (w 0x13dc26b410b850a 0x14743d688270b2a 0x1d400585db088e 0x98c096813112c6) (w 0x1b144cf85251386 0x21dc3bb810b0d02 0xf6416f82dd115e 0x22640908407159e)) (q (w 0x24e405587931302 0xb5c16d894905b2 0x258c2ed858e8157 0x1812085c5ad137e) (w 0x9fc222819d1d36 0x260405585ad0216 0x226456781210f26 0x252449c83d9080e))))) (q (q (q (q (w 0x2ae16b82db05b2 0x249c54785ad13a5 0x1dda085c2d70156 0xc940e48739091a) (w 0xfa416b810b0e9e 0x23a2055c0ab124e 0xbea085c00b0e0e 0x4cc03a410d85f2)) (q (w 0x42e24d810a8267 0x57e62b8c3300e9 0x63e4c38c970efd 0x6aa107c13911fd) (w 0x175c4b341ab88a6 0xa162f58d7684ff 0xbee2da846f0ad9 0x3c207ac01101e9))) (q (q (w 0x440a040f18022 0x50600981408023 0x1d2009c01301a5 0x2a403a40d385ee) (w 0x4f609e80748153 0x1d2065c0cb00e9 0x4dc03a40c98192 0x1d60988074826f)) (q (w 0x2634069c2f501a5 0x160cb80048263 0xe0217bc7051625 0x4dc12f438185d6) (w 0xe461cb8b4e84bf 0x2d92075c32d01d5 0x74210439380de 0x5600a82b6875b)))) (q (q (q (w 0x373215bcdb70af1 0x15544bf43af8066 0x18843118ea8878b 0x18cc0e88242879f) (w 0x2472121c9f30c6a 0xfc63a78d931312 0x230443288cb0605 0x1d2c4a5836705b2)) (q (w 0x1d3c48e821f1b26 0x9d400d4303929a 0x184c1facd431a56 0xc0c31a8c6518ee) (w 0xc541058159017a 0x232c44d83f11182 0xd9c10f8d9310ca 0x247416c874b1296))) (q (q (w 0x30d2105c94d0e9e 0x15b463e846d0bae 0x250c2d78c7315ee 0x2474432889b00de) (w 0x1ce41408d4a8607 0xd9c0eb8b1b155e 0x1f1440d803a87e3 0x1acc10d846d0512)) (q (w 0x75c6a589f70c6e 0x3d9a01dc8c106ce 0x27cc45c8a35004e 0x177c64880bd0076) (w 0x253c63983f1024e 0x226c1b388c10606 0x1d3c48e88651196 0x250201dc74b1296)))))) (q (q (q (q (q (w 0xd3463b8c310cde 0x8346a1837d0436 0x2c6c4a280bd11ea 0x226c39c860d062a) (w 0x1d0439e88651196 0x2472093c74f123a 0xa264a6874f1a1a 0xc0e16f80bd0629)) (q (w 0x11b418182891355 0x49c31a86370436 0x247443288cb1136 0x1cea093c94d0e9e) (w 0x226c6a1841b0612 0x30a409381d91572 0x1d3c48e8c7310ca 0x3572144c8cb129a))) (q (q (w 0x49c14482df017a 0x1d3c48e8c731216 0x281c4a24127929a 0x324c3a08e5506a2) (w 0x1e4c4a7428986ae 0xec485892f0512 0x2534497803b024e 0x104468e83288077)) (q (w 0x251c546834f0d7e 0xddc6488da501aa 0x39444a28c1d1286 0x232c44d87410e7a) (w 0x253a093c949129a 0x25244a681270f22 0x20dc13e862c824f 0xd9c63286371d06)))) (q (q (q (w 0x1ce413e8d4a8513 0x72c18a83191a56 0x36ac00d41cb86ce 0x9de13e82770622) (w 0x226c13b8d0d1a55 0x11cc18188651196 0xfd4688427788da 0x30c13b86350c26)) (q (w 0x226c14484730396 0xd9c18188651196 0x242c6c98c2918e6 0x252c48e803b024e) (w 0x24bc4a6874b0e9e 0x1cec2268a908077 0x1d9c1e583071572 0x31cc43288cb1136))) (q (q (w 0x2aa428185bd0ada 0x16f463e856f0ada 0x72e66f8e10824f 0x232c3b38aa90d72) (w 0xec09385bd10ca 0x17946ce86048077 0x9de6ce81a2824f 0x33f2183cd7f1d41)) (q (w 0x26cc3df8991173e 0x4a403584d68633 0x1a9c2c7858d08b2 0x208c3f0858d0896) (w 0x140c465827d1572 0x1d9c0ac856d0ec6 0x1ae43285af0ade 0x31da194cd651029))))) (q (q (q (q (w 0x28d21bec6b303aa 0xf2e44d88650a9e 0xaea1f8ca0d1559 0x2194465892f141a) (w 0x1ae035894c8577 0x3c21fac79d1eb5 0xd344fd83f7832a 0xfee1ba82eb0426)) (q (w 0x3cd20afc61f02bd 0x1e843ff44158ebe 0xfd63ce894d07ea 0x83436783771861) (w 0x239220bc7410e7a 0x1204012441b8be2 0x1bc38289430cb2 0x1d3c1f8441f8e7a))) (q (q (w 0x143c20f894d128e 0x25240378943065e 0x26421f8c03b0f32 0x2bfc1e587eb194a) (w 0x1d3c48e8c730af6 0x370c5bc88cb1136 0x1c644a785fb0bbe 0x12045428bf28797)) (q (w 0x177c1e589490af2 0xfc44a7803b0e7a 0x15b463e8d2c8797 0x18bc6ab43f18ade) (w 0x7e426c8dd6883f 0x1f0c69588371002 0x31413080e11c1a 0x15bc63e8c4308ea)))) (q (q (q (w 0xd7430685af0ada 0x1d7c3a7891d141a 0x252c43288cb1136 0x38601d832f07ea) (w 0x7e64a686bb1551 0x26cc2e18e910ecd 0x1ecc418855703f2 0x16c5bc8ca11322)) (q (w 0x226c4a68d091afe 0x7e601d88651196 0x9c0fc874f0575 0x7e601d832f0bbe) (w 0x250c2eb80e100d5 0x127c0fc894f00de 0x7e61e5894501c3 0x199c48e874f0bf5))) (q (q (w 0xaee0fc80e1128a 0x1d443af820b0075 0x242c1fa82bb05fe 0x251433389490cde) (w 0x1cda01dc1f901c2 0x38633482d30a66 0x15c20fcc6e91421 0xec4a08473018a)) (q (w 0x11cc2e38f308417 0x24743a7894d0577 0x82e01d89410416 0xf2e7ad803b1611) (w 0x13f41218c6504f5 0x219a029c0530a0a 0x24ba121cab91a86 0x2624379890b000e)))))))) (q (q (q (q (q (q (q (w 0x9f44a289490512 0x18e44a3860d0d66 0x1cf40ec85d113ee 0x15c405e80530ebe) (w 0x2474239856d158a 0x252c10583cb0e9e 0x219401d894107ea 0x14c121889b1196)) (q (w 0x15b45628571017a 0xf2c3a7891d08e6 0x226c01d89410416 0xd32003c8651196) (w 0x76431c403b9862 0x307a029cab90436 0x3a60748cab0002 0x3afa105c6a711f9))) (q (q (w 0x9ee2ce82438f42 0x245c481828986d6 0x82c14481868797 0xbac69f42898796) (w 0x103c208800a8797 0xbac66b834e8843 0x3afc3cc831f14ce 0x1e842ce442586ae)) (q (w 0x10941bf8361084f 0x109a212c9171d7e 0x1094495842786ce 0x2552212cebf122e) (w 0x109c72d44398d4e 0x109e21281871d7e 0x1aec46d830712d5 0x1d9c2e3844d8d4e)))) (q (q (q (w 0x113222dcc39144a 0x28bc20d845b19be 0x109418f8a251872 0xc7a22dcebf0f32) (w 0xd841bf841314ce 0x10940c382430b3a 0xad405780ea8827 0x2f443cc831f17ae)) (q (w 0x2c1098cd90932 0x2874560834d01aa 0x116c51580e70826 0x16741b0837f05d6) (w 0x10940c384270486 0x3afc35083570512 0x1a9c35d8ea6815f 0x1aec43983e281d7))) (q (q (w 0x3ac0c08b7b0d4e 0x9c3c08bdf0e32 0x3ec13b42438efa 0x1aec3d88cbb0fde) (w 0x28fc24388730afe 0x1df42e182430dca 0x3ee2ef8505186e 0x313c07d8c790485)) (q (w 0x3ee2ef8c371376 0x3aa121c2d30e6d 0x31e46278ca71376 0x9de2ef8781004e) (w 0x26a144c1df066d 0x1e845ef43378b6e 0x104e353896a87c7 0x9c3028d9d01d5))))) (q (q (q (q (w 0x10962d885db1376 0x39cc52d84b70e6d 0x65400580e7054e 0x4c43338b811c56) (w 0x2f7c1bb820d1c16 0x10cc39b42a78d42 0x1e6404744278ab6 0x3d742cb82111cb6)) (q (w 0xf3c10a83450696 0x19845e8860b0e8a 0xa9c3af80e717e6 0x23e5ef866715ca) (w 0x1b4c37d8ad5063d 0x23c01b821197a2 0x1d7c5ef866715ca 0xc7c2ef857e811f))) (q (q (w 0x3545ef875f0f32 0xc7a047c08f0902 0x2ca418f42158f32 0x1d7c01282b500de) (w 0xcb45a943458902 0x64418f8a1f056a 0xd3c1f981990846 0x199c57280d3011e)) (q (w 0x6661b7875f17be 0x199c572841904bd 0x22b44a3425f97be 0xa9c05781870d4e) (w 0x66472d825f0ebe 0x39c157800a830f 0x10e43338345030e 0x199c108418797be)))) (q (q (q (w 0x61c3af8bdf092a 0x10fc61d41878872 0x2f7c10a8a3507e6 0x2c42ad87370ebe) (w 0x199c04781870dfa 0x23e5ef86a10872 0x19820c3c02701d5 0x2f7a0ccc669041a)) (q (w 0x3ec18f42118f32 0x23e3af808f0422 0x2f7c33380fb0871 0x97e455883e81f7) (w 0x1d7c10880fb063d 0x13c353825e81f7 0x2f7c38c85e501d6 0x13e51d87810d72))) (q (q (w 0x61e35c8b79030d 0x1a212fc13b1335 0x95476487370a22 0x95600584b50596) (w 0x177c13b85c3030d 0x372213bc75f063e 0x10e4705855b0486 0x95403f851d04ee)) (q (w 0xf4c4cd83b5026a 0x1d7c047837f05da 0x1a845ef80fb01ce 0x1aec659424380de) (w 0x30dc075852f1812 0x2de44dd80270056 0x1ae42ef8ad514e6 0x1d7c1bf835d063e)))))) (q (q (q (q (q (w 0x23c121802b9cb6 0x109c21c424380de 0x1024005851d04ee 0x1d7c047837f0486) (w 0x1a845ef80fb01ce 0x29fc1bf424380de 0x13a12ac75f063e 0xb841fc863b1ac6)) (q (w 0x1d7c047837f0692 0x90c12a8348809f 0x230a121c08f00de 0xad416587370a92) (w 0x1d7c3cc831f0486 0x2f7c07386a101f6 0x2c28e842484ab 0xad43cc831f04aa))) (q (q (w 0x1ae45ef875f0486 0x26ec63c81868487 0xdfc0c3c5db0b62 0x303212ac75f011e) (w 0x14cc2af851103ce 0xb4c10587370106 0x2f7c35080af06c6 0x3ec3af808f06fe)) (q (w 0xaa07dc24300fa 0x3ec027840b04be 0xad43bc8243011e 0x1d7c10a875f04aa) (w 0x2ebc72d402b97be 0xfcc1ff825f01d6 0x1df43bf83490bc6 0x1d7c0c382b51332)))) (q (q (q (w 0x23c1bf81730d72 0x1bec18f86d30486 0xae3af8bdf0056 0x1d7c01583e30b39) (w 0x13e16283f48057 0x3972047c02b0825 0x5d404f8ab90736 0x181466a873b0b1e)) (q (w 0x1d9c13e857b05e2 0x276453e86b9013f 0x1bc15a85b10056 0x16c404f40fb8ebe) (w 0x1bc15a809f8bae 0x26ec3ab8606830f 0x170c4168eb883cf 0x79c2f283070f8e))) (q (q (w 0x1d9a0f3c05b1942 0x367418385c302aa 0x1a9c35d88db03ce 0x29f435c8bdf0e32) (w 0xc7c0478ca1093e 0x1cea0aac75f0422 0xcc0aa41e78666 0x556047802b13b2)) (q (w 0x10e43c0818116f5 0x29f4226808f02aa 0xc7c01589d90066 0x7e4047875f1376) (w 0x10e401589d9063e 0x3ec04781550ebe 0x5544d084388067 0x3ee01589d9011e))))) (q (q (q (q (w 0x16c2f282bb01d5 0x1d7c21c86b9063e 0x3ec298808f02aa 0x1ae43af81870066) (w 0xce01589d914fa 0xfd2047c4070455 0x38e46c040eb96ea 0x279c45481010152)) (q (w 0x311c49340fb8e9a 0x13a0aac963041e 0x4ec4e8404f8402 0x16a429e800a830f) (w 0x61e0c387010b4a 0x2f820fcc6f30d31 0x325c4b8420b88e6 0x25cc3358b588423))) (q (q (w 0x25ca10ac981170a 0x19ac78d86d50f2e 0x8ac3cb897a8457 0x80a115c66b1e36) (w 0x80e115866b1e36 0x80c4ae8b6b1301 0x1b5c10589568457 0x1e5c75f82030456)) (q (w 0x25e440a89608457 0x82a115cebf0456 0x1b5c10189571d7e 0x8ac03782150bea) (w 0x1b5c4b042038f3a 0x12045d4420b92c6 0x215c38d8aa8842b 0x1b5c3ce89790532)))) (q (q (q (w 0xeac5338a268457 0xfec03c8661041a 0x8ac09c8f1b0da6 0x80c1ba82eb0e9a) (w 0x1de445f83f480f3 0xb145eb820a8407 0x1e449c80df0406 0x82a03cc22b041e)) (q (w 0x326c06182c51b1a 0x8ac107877900f2 0x3d8402180548407 0x326c061875f0406) (w 0x8ac107877900f2 0x261a02ac22b03a6 0x1e63ce80550f2e 0x74e03c8bdf1552))) (q (q (w 0x37606e80d91325 0x3622078c0f10721 0xe1c3a683510122 0x377c078420385d6) (w 0xe1c3a684110406 0x289c04883aa81e3 0x3c617580f115d2 0x1e74101cadf130d)) (q (w 0x35c41cb420b8f42 0x12b43b1420f85d6 0x90e19689e68457 0x11943018d270af1) (w 0x8cc4b842558ada 0x1cb43b1897f12ce 0x82a119c1bb1d7e 0x2b6414c425f8efa))))))) (q (q (q (q (q (q (w 0x3afc1c3874d0ec6 0x82c02a825e84ef 0x15413b8e9c80ab 0x82c3ce8233041e) (w 0x97c2ef820a80ab 0x196c04880fa8467 0x1d742c082330da6 0x83c30f83870e9a)) (q (w 0x2bfc756405580aa 0x6ec1dc80f1182e 0xe1c3ae858100aa 0x183458340558e9a) (w 0x1cb40d58a6312da 0x15433581bb0f3a 0x39d202ac3870e9a 0x24637c869904ae))) (q (q (w 0x24344908be71285 0x2b047b5834e81e3 0x9d46a1801a81f7 0x75c1b384311562) (w 0xb74695856c8037 0x8ce3098d2e8357 0x4ec2058bbb0335 0x163a08005034e)) (q (w 0x5e63d881791961 0x10247aa84e50765 0x246472489048337 0x2d41918383070a) (w 0x97e0e488eb1176 0x2e7c192836f127d 0x1cec44188bb05ae 0x72447588830f7e)))) (q (q (q (w 0x24b43a783e90c6a 0xe7213ac63308da 0x253c16b8ac91cde 0x365c5378325127e) (w 0x1ca448c854d0706 0x9e413981cf03aa 0x22ec236827504de 0x72431988eb1106)) (q (w 0x1d3c1f489810c6a 0x21420e7c203125a 0x23ac45d81cf0d0e 0x18cc23a86330c6a) (w 0xe144e98322839f 0x9bc4d6890484df 0x31cc496820307d2 0x18d40e481cf0b7e))) (q (q (w 0x3042368318839f 0x15bc2b685dd01be 0x23ac44188bb06c6 0x24fc35886b3130a) (w 0xfa43bb85ad08aa 0x9be49f874f0d42 0xc9c40b89a9072d 0x11460b89d30646)) (q (w 0x16b41378905070a 0x25ec35083e90eee 0x15ba137c74f0d46 0xd840448c2f02a6) (w 0xe140228b671232 0x2264758883120a 0x8a411280fd1aa1 0x2bb467e40fd83e2))))) (q (q (q (q (w 0x3f448c838316ce 0x2245638363033e 0x9bc30186050e3e 0x261444188bb127e) (w 0x1ddc2d686b10d66 0x2263a786a107d2 0x16b404489d309e9 0x1d3c35083e90eee)) (q (w 0x2261018981039e 0x31f463981ab0e75 0x23ac44188bb0472 0x2bcc49640fd925a) (w 0x13b44eb83928357 0x336471341f18c4a 0x34aa0f8c32d03e2 0x31f40f881ad18e6))) (q (q (w 0x119447588831176 0x2c941498726835b 0x178464084910dba 0x15ec2ee857d0bfe) (w 0x15ac2df8c5d103a 0x22ec23681ab035a 0x25ec35088eb1106 0x354496895d0d46)) (q (w 0x3f64c086b301fa 0x24b407e83fd0c6d 0x3f64ae8089039e 0x368439e8ac31875) (w 0x6b62d68239065a 0x17845e283af12e5 0x15b4302846d182e 0x31cc475888318fa)))) (q (q (q (w 0x34c1a741f196e6 0x10842d682390126 0x34341f8422986f2 0x25ec35088bb0452) (w 0x260435988eb0d46 0x5e40f842299106 0x31cc47588830986 0x1a740de835082f3)) (q (w 0x6b4275862705ea 0x3f411481790472 0x1ac435986a1093e 0x26040e786a312f6) (w 0xde407b892d0406 0x104552856c81fb 0x15544fb84ab03ae 0x3dc07e895d16be))) (q (q (w 0x73c35988eb1106 0x2aba07ec92d1302 0x24b407e89050502 0x260447588831176) (w 0x15ca07ec1cf130a 0x13d43bb8b5f016a 0x3f41f4874f0112 0x6ac10181cf0d42)) (q (w 0x15ac0298d430113 0x23ac44188bb017a 0x24b42df85bb1302 0x5e65af857081fb) (w 0x6b610681311c9d 0xd9c48c81bd8cde 0x107c4b983571dde 0x22430587390c1a)))))) (q (q (q (q (q (w 0x24b407e81790ae2 0x128c4e24089930a 0x214a07ec2eb06de 0x24fc4828dd90c02) (w 0x97c2b5863882f3 0x2e6c24980fd02f2 0x140436386c51232 0x183c4b9897b002e)) (q (w 0x1a840e7860d0c22 0x2241f4874f0eee 0x16b42dd85bf0472 0x180a044c9850406) (w 0x273207ec54d0bb2 0x2d42ba41798276 0x24620f8c3ef0656 0x15e2114c93f06c2))) (q (q (w 0x26a001c58d0006 0x16dc47588831176 0x187c0fc409b930e 0x28e14680a283f3) (w 0x2a12fcb4d12d9 0x38741dd426f806e 0x4f43a2869509ca 0x2a139c6250c4e)) (q (w 0x9ce27582730ce2 0x2e342178b070355 0x1cf4312813d076e 0xa2c13986970c16) (w 0x80c3b383bf02f2 0x35520d5c75f095a 0x1d7c25681ab05ae 0x102c2758e4c8357)))) (q (q (q (w 0x189c7798a9d0336 0x2f320cdc1ab05f2 0x6ae34484eb028e 0x80a139c40b1ee5) (w 0x6ac4f782730516 0x6ae0cd875f04ca 0x66c3af872b0405 0x61c2d681da84e7)) (q (w 0x9cc34f83a50762 0x1d7c2058e4d09d6 0x6ac196819b0d42 0xecc3608202830f) (w 0x61e0cd875f030e 0x98c2048b830769 0x61e0cd86a1030e 0x1a3c09e8d390b51))) (q (q (w 0x1d0c31286270d1a 0x80a0c3c19b030e 0x16b42d481351662 0x1d1c08684ed0ec6) (w 0x1d7c0cd86a1030e 0x1a843af822a830f 0x6ae6c886048337 0x2ae42b6862b15dd)) (q (w 0x1d9c35c86bb0792 0x220c45d88eb0ec6 0x8ae2d68187129e 0x319c4968ed91d81) (w 0x183410589851232 0x169408980b284e7 0x3474048800b1e92 0x24b41cb82730e7a))))) (q (q (q (q (w 0x61c4a7891918ce 0x8ac049820b130a 0xf72139c32d0336 0x19f41398275816a) (w 0x19c03182d107ca 0x319c496819b0ebe 0x61c4a7891912e6 0x9d2139c20b130a)) (q (w 0x6940b842758ebe 0x69603483e5025e 0x1b4c08b8a1d127d 0x139473a8eb31e8e) (w 0xcb479781a500ca 0x220c45d88eb0e86 0x33ba08bc20b130a 0x1cf440b88a9086e))) (q (q (w 0x3cbc1458de90d36 0x9de0498397181a 0x4cc718844102e1 0xf94099c1a51e5e) (w 0x45c13b84e500d2 0x25cc633892d04ea 0x26140c3894f1232 0x66c11580930416)) (q (w 0x24c099411784e6 0x39d434b84e507ca 0x8ac13a86f30c3e 0x3762099c1170336) (w 0x2cc22280cb06de 0x22942ea8197031a 0xcb40058f491bca 0x4cc1688c7504ae)))) (q (q (q (w 0x8ac049839707ca 0x1a5c2728699178a 0x45c30f819b0de6 0x2cc633892c8167) (w 0x61c4a7820b130a 0x312c15f40b39232 0x198c7238350822f 0xcc3b141338c3e)) (q (w 0x6362ed8f38830f 0x33520cdc79311d5 0x66c47384690b62 0x1d3c1f48e928337) (w 0x177c30341a585d6 0x21e0cd80870116 0x375203ac07500d1 0x15e2045c2d3071a))) (q (q (w 0x81c701419b88ae 0x8ae21d82490496 0x266412bc4570ef9 0x16416283f504e7) (w 0x1b4c5a5865880b3 0x82430f866d00b2 0x105202cc7970416 0x305c74d86af058a)) (q (w 0x1d2c3cb80591d3a 0x1a202cc7a102fa 0x97409b812d09c6 0xf3c193420984ca) (w 0x39041b88a451862 0x33a213ac2eb041a 0x28bc3c08027066a 0x9de043857b01c6))))))))) (q (q (q (q (q (q (q (q (w 0x28ac146c0e71c6d 0xfa46d189168527 0x308448642a7808a 0x245c0578aa8855f) (w 0x24445a289130f3e 0x205c08482af1352 0xa9c1c283250392 0x2be06580b5008a)) (q (w 0x2c25f80051c85 0x1cf437880910126 0x244c3b180330d42 0x1d3c48b85bd14c6) (w 0x36344864005808a 0x2bc3a78917000a 0xa9c05a80cf0196 0xcdc4864005808a))) (q (q (w 0x11442c80f70123 0x2f92049c0871872 0x1c244cc800b0316 0x244434c8bc50da6) (w 0x42440b81c91616 0xc8c049806f1232 0x2a3c48b83270e7a 0x24241538385000a)) (q (w 0x2de411640af808a 0x11b476286990da6 0x18d456486370066 0x2464057890f0c1a) (w 0x205c084809300de 0xc8c48b873d0392 0xe140028a8f064e 0x114153890910b2)))) (q (q (q (w 0x21640484005810e 0x242a048c0871872 0x244c019879b0786 0x2442de8a630ec6) (w 0x24e022890901ee 0x2be5eb8331143d 0xaba049c0930009 0x2d14488422d808a)) (q (w 0x26fc3cf85011226 0x2d40e481e1045a 0x1d3c54783251736 0xa9c0028093122e) (w 0x242a002c045070a 0x24e02282ed14fe 0x1bc3c98091122d 0x242407b80931232))) (q (q (w 0x24d2002c045000a 0x24e16b8091969a 0x24fc223849f1371 0x22e466287b31042) (w 0x83c3338939045b 0x24fc5bb80930c76 0xbb45f283970f26 0x141b0893d008a)) (q (w 0xb5c6ba80871872 0xefc1eb8766841f 0xd841f482a7927a 0x2d454742af800a) (w 0x3dc19b856f127a 0x16bc1078861070a 0x21c61c800506c2 0x26fc0f080ca856b))))) (q (q (q (q (w 0x24dc280899f1352 0x33c0e48817168a 0xe143a78a8f064a 0x3b449e82bb8296) (w 0xad4499806f127e 0xd8410782af08ae 0xaea002c045000a 0x2ddc116420f87d2)) (q (w 0xe5c49780930c76 0x24fc49c820f05da 0x30e4022806f0f3e 0x4945a04093810e) (w 0x2ddc63c8605004e 0x83e61c8933043a 0x16bc1078793127d 0x24cc176892f01ee))) (q (q (w 0x2d4610420f8126 0x24c499820f151e 0x115c0764093870a 0x24cc037820f927e) (w 0x30e443080f7066e 0x24e049893d010e 0x272116ca631271 0x2761ce83a3029e)) (q (w 0x53e0438a250395 0x3a20e5c7530f45 0x1b5c3d985531056 0x25244a184010dbe) (w 0x2f743c0877d004e 0x962074cc39010e 0x496092845503e6 0x24644b48239129e)))) (q (q (q (w 0x30e460b80e91106 0x8e44e940e9810e 0x1e0440b8c5483e7 0xbb46828a8f03e6) (w 0x3dc0e5874f01d2 0x11424f8c17070a 0x1ac4a140e98126 0x9c4dd805080d7)) (q (w 0x5345a040519872 0x163c5178c210a46 0x9c200805112ce 0x30e460b872d0f02) (w 0x26a0e5c0f70f3e 0x3a40e589690f3e 0x6aa04dc09301ee 0x140c4d98c2f105e))) (q (q (w 0x76c6e2845504fa 0x1c64059897b0ed2 0x80c25689870ada 0x2ab2059c0871106) (w 0xfa43a7838516ce 0x1e7c3a9808901d3 0xe5c08483988357 0x72e19182ed05de)) (q (w 0xe1404489d3151e 0x25ea044c79f07d2 0x127c05980890356 0x2263a9804501ee) (w 0x2ce6158e9b0f01 0x28bc2dd85bf0715 0x3d6457141ab9d36 0xffc20081ab0dae)))))) (q (q (q (q (q (w 0x16b43bb86a10166 0x22407b849f01d2 0x1e7c1f4874f0126 0x177c13b40b38136) (w 0x21cc64880e501d3 0x26c04980890166 0x2e6c28040b39872 0x12420d5c3e90e9e)) (q (w 0x303c2bc82b71042 0x28bc2b685df0f66 0x360c6b180871872 0xfa43a7838516ce) (w 0x127c05981ab0b5a 0x24c04d8089008a 0x289407440b3800a 0x2d9c074cc391b06))) (q (q (w 0x54e0a9825883b7 0x205c3cd88e31e05 0x1c05a83231c62 0x1cf407482e10ade) (w 0x7ce2d684bf03b6 0x175436982671c51 0x1e0411cc77f0016 0x205c5c583f30812)) (q (w 0x1c05a81790646 0x1d0407482e10ade 0x9660ed873d0e7e 0xfcc2048239004d) (w 0x1f4c0bc8b8b0f8e 0xb9417080c71eb6 0x1d0439f873d05fe 0x8e661c808702b6)))) (q (q (q (w 0x38c2be8b4d0921 0x1f4c41080c70002 0x8e46b187c70f66 0x2d40ad8323102e) (w 0x30e45178b7905fe 0x38c676415b810e 0x20844f9860d0473 0x1cec64187b31322)) (q (w 0x28bc5bc8a251ac6 0x1f2a133c0871872 0xabe0438c39196e 0x9c00585d51791) (w 0x3d6c0bc82af0522 0x56c2b8826705c2 0x2de4512873f0e82 0x56e0f98259145e))) (q (q (w 0x13ac36989ef038d 0x9c005877f0baa 0x5e4157829107fe 0x99c16b82e11eb6) (w 0x2de4512849f0ae2 0x72c1934179945e 0x9640ad8179016a 0x169a0adc49f03e6)) (q (w 0x2f741cf85d50242 0x16b47ad82e107f2 0x3a4170894c82f3 0xf4c27281790ece) (w 0x56e0ad83bf07ca 0xefc1e987671299 0x1e040c38e9c82f3 0x1c40b8b8b07e6))))) (q (q (q (q (w 0x2d40bc81db0646 0x3a607482e10ade 0x177c51a83350af5 0x208411c87ac82f3) (w 0x187430a87b30f96 0x2de439d8a2f144a 0x186c0438c391ac6 0x56c074829902f2)) (q (w 0x3dc24f80890166 0x24c0028045070a 0x21fc09240058136 0x30e43968967122e) (w 0xb843968d55010e 0x2246aa827e8113 0x53a044c72d05c2 0xbfc3b387630b82))) (q (q (w 0x1bc13f806f0e5a 0xd615180348137 0xd4222819d0c09 0xf4c176840d076a) (w 0x344044809b00d6 0x127c3cc806f0e5a 0x14022838501ee 0x1600287930126)) (q (w 0x2e3c10e89991285 0x187c085406b8efa 0x18340e740898cde 0x36a44b9409392e6) (w 0xd441fb834c8137 0xea411786368167 0xac3b140d19616 0x3a61e9818a8057)))) (q (q (q (w 0x42e4878d091225 0x49661c80870809 0x26ca0a7c0871571 0x21c3df415b810e) (w 0x62e04387b082f3 0x1b661c808700d9 0x71e61c80870f65 0x72e0438c390f8d)) (q (w 0x73e61c80870f95 0x76e61c80871321 0x1eb20f9cc391355 0x30e4325421d9872) (w 0x96661c87ae8473 0x302a133cc39198d 0x30e45a0427f9872 0x30e40438cb28523))) (q (q (w 0x30e40438ccc8533 0x21c61c8c808547 0x30e40438c7e855f 0xade61c89f2856b) (w 0x341a15dc08718b9 0x21c5b442bf810e 0xb4661c88948597 0xb0661c80870581)) (q (w 0x54661c808702a1 0xb5e61c80870a55 0x350a16ec0871c21 0x30e441f42ef9872) (w 0x21c6b642f1810e 0x21c61c82608633 0xc7e61c8a5884c3 0xeba19ac0871749))))))) (q (q (q (q (q (q (w 0x21c2cf4345810e 0xd2e04386b48693 0x4fe61c8087027d 0xa5661c80870529) (w 0x1fda1a7c0871be1 0x21c6954351810e 0x21c08243719872 0x30e403941059872)) (q (w 0x21c1d64073810e 0x30e40cf437f9872 0x86e043821a833f 0xa0661c80870501) (w 0xc1a017cc39005d 0x29e2183c0871872 0xfc21c3cc39010e 0x14a1c5c0871872))) (q (q (w 0x21c06e4053810e 0x21c19b40dd9872 0x30e400d43379872 0x21c617401b810e) (w 0x9de61c8276810f 0xd0606f835f0681 0x53a1afc1cb029d 0x9643f3439183e6)) (q (w 0xe4e10e81ce84b3 0x306448a83591275 0x175c037896486b3 0xcec4bb43999eae) (w 0x24941ae89368677 0x1b8c439439d92ee 0x29c21cfc88310de 0xe8e03f83770842)))) (q (q (q (w 0x1a720e9c1d30675 0x1fd40ed433b8c4e 0x187c383869e874b 0xe961d284d6875b) (w 0x7f2059c2f50165 0x12d217ac1cf0ff2 0xbf203dc07f00f6 0xf8408642fd85da)) (q (w 0xec63ce8966875f 0xec43d08a6312c5 0x3aa1d8c79d0e5a 0x1b7c0ed43b380aa) (w 0x259c3968a628793 0x125c2ad84ce87bb 0xf8e1b38b0087c3 0x1dda0d6c3770359))) (q (q (w 0xec21f8c3e9002e 0x177c2eb820b00de 0xfee6ef8ea887ef 0xe4605e80c50721) (w 0x2521fec7db03b5 0x7ac0af40958142 0x6dc10c40a180b2 0x7ae155851e82bf)) (q (w 0xaae39684531629 0x101651e81cb1d95 0xaaa209c2b703b5 0x1e844bf895b0b16) (w 0x29fc4c344158f2e 0x259c16283f50f2e 0x25fa20ac93d082a 0x299c1a642ab8556))))) (q (q (q (q (w 0x11e430f82430426 0x6ec3d08797130e 0x90e20a837505d6 0x540cb80a30031) (w 0x7b430f82a5012a 0x284106866d0222 0x5616281bb0086 0x105400a8243009d)) (q (w 0x1e8415540438f2e 0x10e3cb895b0086 0x13e3698a7b00f1 0x1df203cc137076d) (w 0x13c3cb898719e2 0x33c42bc84810cd6 0x13e0218797130e 0x33c402782110ef9))) (q (q (w 0xeca027c797130e 0x24f200ac2c5002a 0x10c74e801517ba 0xb141fa8797130e) (w 0x5aa00ac7a1009e 0xec42ed87a10a1e 0x10e0be8abd0416 0x1e842de8bdd0459)) (q (w 0x10c16283f507ee 0xfd464f80438416 0x1e846bd8eac809f 0xeda04ac0430b7a) (w 0x12ec08681370456 0x233c3698659092a 0x2243ae840b0efa 0x1e8473f80590c3e)))) (q (q (q (w 0x10c17f8677071e 0x13c16283b10bb6 0x1962021c0950416 0x85a027c61f150a) (w 0x1b4c32d823b04c6 0x125c24a877d119e 0x187c07582c5009e 0xfdc3d08e7f00aa)) (q (w 0x13e33580430416 0x1662de8aaf0771 0x373c02c850f0271 0x1e840dd83b100aa) (w 0x2f72021c04f0086 0x24c2027c20b07ee 0x10c2de804f15ee 0x512027c2c507ea))) (q (q (w 0x10c3d080558a1e 0x4a2021c04f0762 0x8d2027c099029a 0x1662de82371546) (w 0x28d41f98c93144d 0x3d3204ac0430416 0x361407540998102 0x82c02180950132)) (q (w 0x299c10540998b7a 0x86455e80088143 0x28a40478263076e 0x299417989c306f6) (w 0x327c35083bf07ea 0x1b4c2de87630ece 0x373c02c81870efa 0x264050820b0b7a)))))) (q (q (q (q (q (w 0x10e02183f7012a 0xfd416282bd02a9 0x10c3a6817d193e 0x2ec2021c7970f42) (w 0x67408c40599736 0x25626b817e811f 0x188c31080cb0b2d 0x236772808c8133)) (q (w 0x28649280c311f9 0x1112051ccc1029d 0x1b440340eb8e66 0x99c27f82dc80db) (w 0x26ec30187630ece 0x4a609380508233 0x1a64647853f17ed 0x10c00a41378d3a))) (q (q (w 0x10e17c8ad2802b 0x4e651784d506bd 0x31e2b88e23018d 0xcf40a2c1850af5) (w 0x19240b740e581ca 0x55630c821c829b 0x15ba0acc1590631 0x1d920b5c767061a)) (q (w 0x8cc18f416f8616 0x25a460b80ec82fb 0x1d7c1ee89630f32 0x33140e5834a82ff) (w 0x50c0c483ca8377 0xdbc1758421088a 0x21ac39681188287 0x22e40dd41898ebe)))) (q (q (q (w 0x51e20481468377 0x7b607182b70e75 0x2c26f80bb00e9 0x1d6131825d0412) (w 0x358a05dc739083d 0x2946c7420985b2 0x5160c08144842f 0x8666508cc3060d)) (q (w 0x25a2116c88116ee 0x1e7c4b18ad70f26 0x259c3968186846b 0x1aa11ac681046a) (w 0xfa43a7832705da 0x1e4c4b4895f0db2 0x8de1c1879f12c6 0x18d43508ceb037d))) (q (q (w 0x18340358a6f0392 0x25a44af86d90e9e 0xe0c3cf89630f26 0x8e2035c237016a) (w 0x2c644864097812e 0x258c4af86d900d6 0x24cc3c989690f3e 0x2c540a9860480d7)) (q (w 0x305c2b78b7915fe 0x1ac31d815392d2 0x1e7c4b187931266 0x23e464841bf8b5a) (w 0x1e4c4b481bf0356 0x54a0dfc23512c2 0x18ec0df83f10b5a 0x258c3a7893300d6))))) (q (q (q (q (w 0x29a2035c7930f3e 0x25a460b857b01aa 0x122a035c06b0f26 0x6220a9c06b07ba) (w 0xbfc0a98969182e 0x792035c06b12ce 0xbb419583270706 0xaf423b415387a6)) (q (w 0x6fe14e83868313 0x20bc3c081811b75 0xc1c0ad85e51b3a 0x2ebc65084d51982) (w 0x21ac15e818912d2 0x250a0c4c06b1242 0x8d6035892104b6 0x15c209fc429027d))) (q (q (w 0x129c27f84850722 0x76454d84730956 0x100c30689f703a2 0x18344fb81d708e6) (w 0xd3c14e81da83a3 0x21ac0a28125164a 0x8d41ca806b1242 0x2b44b4412583f6)) (q (w 0x6244b381250f26 0x6244b3879f12c6 0x2760ff809c815b 0x9da092c793182d) (w 0x25a45bc812510d6 0x21c30341898f26 0x62449941ff84fe 0x250c03a88988313)))) (q (q (q (w 0x34d41008ae70d32 0x187c08886f30d7e 0x2b44af879300d6 0x2ab44b042358312) (w 0x4942bc8481046a 0x2eac5998018846b 0x28d410686d307e6 0x257c03580f10efa)) (q (w 0x258c5718961015a 0x9c20d81da81e3 0x2c657851d056e 0x267c09683e31a96) (w 0x98c44c886b0d42 0x101c17983d9076a 0x2044868ae312c2 0x25a4035892101e2))) (q (q (w 0x257c0c481250f26 0x259411a8963015a 0x270c03a8b1f0762 0x101c1798899076a) (w 0x258430f80f107b2 0x49411a896315c6 0x257c0c4879312d2 0x28bc1c340ad815a)) (q (w 0xb6c51a80270836 0x4940358921015a 0x624197879312d2 0x1ac0bf896680d7) (w 0xdc43eb80c680d7 0x2cd419240ad82f2 0xbac3a783ef0702 0x3c65758ba6818f)))))))) (q (q (q (q (q (q (w 0x1b2a092c6870595 0x82c4c2412d8c4e 0x6261fa894a82ff 0x10a105c2f31389) (w 0x1e7400a40438c4e 0x8d61fe8250802b 0x37a20dcc1b9091d 0x1d1404c42378c4a)) (q (w 0x8ee037806a8133 0x15b42b780c106e1 0x90e0e388408183 0x163a03cc10d00f1) (w 0x1be037806b0e5a 0x94630886130529 0x96e4b88c251279 0x1962133c4d30b19))) (q (q (w 0x27c40a408d811a 0x9fe010856c813f 0x19e2152c0150cfd 0x544b742ab802a) (w 0xb7600a8900858b 0x256217cc0151251 0x544c14307802a 0xc3600a87508617)) (q (w 0x25f218fc0150f45 0x5449d4327802a 0xd2e00a8976867b 0x21ea1a7c0150b0d) (w 0x5448a435f802a 0xdee00a858286eb 0x304a1c7c0151dfd 0x5411043b1802a)))) (q (q (q (w 0x2ae00a80aa8443 0x2ff21d9c015190d 0x541cc43b5802a 0xd6600a83588733) (w 0x80200ac0150739 0xd361a6836f06ee 0x3ad21cecc3d12fd 0xb221dcc73d0ede)) (q (w 0x66452384610e8a 0x16ac03541998cd2 0xfbe2d3806a87bb 0x6621fac5a300d5) (w 0x4ac1ba40e781ce 0x666777817e8257 0xc1a1fbcbe50311 0x222c0c443fd9952))) (q (q (w 0x60e3cc81828807 0x1d2204ccb506bd 0xe0c37a407584ca 0xc628480308817) (w 0xf2a058c6fd0161 0xbb407443cb86de 0x6b633781ac81d3 0x31a1f0c66707c1)) (q (w 0x103c6e540c786e6 0xd4600f8350881f 0x20a1b8c02106e1 0x289406e40838cde) (w 0xfc63a783f081bb 0xb221c8c01d0721 0xde40b442c981a6 0xa4e333829282d3))))) (q (q (q (q (w 0x29a20ac3951e81 0x16dc22c40a78cde 0xb561bc82d48833 0x822115c4370455) (w 0x1ce4128420986ba 0xcb6196806a84a3 0x1aa20fc4e500d5 0x13ac035442389da)) (q (w 0x109e2e4806a884b 0x1aa09dc13b00d5 0x4bc0354135826a 0x10a62cd806a825f) (w 0x1aa218c5cb00d5 0x1694035413d827a 0x1ae2d4806a886f 0x420a0c58b0281))) (q (q (w 0x162c2e740118b16 0xb5620382d48873 0x342076c5df01d9 0x45c16140d18d02) (w 0x7c63a781f0822f 0xee31182130075 0x106c01382bb03b5 0xb0e2ef856f145e)) (q (w 0x8ec3c9850f1255 0x11043cc89268883 0x93c1f38a528883 0x1104350870505ee) (w 0x93c3cc8ebe849f 0x33647158098849f 0x188c31082eb06e6 0x93e3c9824e85ef)))) (q (q (q (w 0xdce1a586a3064d 0x1aa1f3c0b906e1 0x26b2223c3f51d56 0x1e7c1b9444d8b7e) (w 0x4ec1db427b84f6 0x13e42278adc86e7 0x76c3fa860f13be 0x8fc38081b888a7)) (q (w 0x50400880ca8373 0x116621380688283 0x460b2801103c2 0x6e222dc5db0231) (w 0x10c422c41b9814a 0x8d614d823488b3 0xb7214dc24d05f9 0x83400c435b86b6))) (q (q (w 0xede0a383b68033 0xd9e17f83670255 0x117606a83a70af5 0x11741ae84570af5) (w 0x2bd41f7445d81aa 0x2a9c262811b173a 0x19c2888047058e 0x15842b1800b096a)) (q (w 0x11741ac88f106ae 0xfba08dc5491a2e 0x181c2d6819d16b6 0x8ec0cc85df10ae) (w 0x11c22fc35715ea 0x345c22e835911e2 0x118608d85370a92 0x2e742ef808f14d9)))))) (q (q (q (q (q (w 0x2bd411d83ef0332 0xdec1fe85650a22 0x117408d853708c2 0x152432288f106ae) (w 0xd941f7408f9a2e 0x23c422f80d51ce2 0x2a457a806a8237 0x64c08a831b0026)) (q (w 0x1444023811b032e 0x69c2b0856300ca 0x152468b808f00fa 0x4e1ac88f106ae) (w 0x5d404383bd0521 0x29b451288b90af6 0x154c2ef8555189a 0x1f609a806a80cb))) (q (q (w 0xff2044c0891269 0x354250819d1732 0x15ec2bc8605016a 0xd641ab856d0ade) (w 0x115c2d7833d11e2 0x1c640a5408f8476 0x299464f892e8153 0x334c49e89f50066)) (q (w 0x20e42ad8083126a 0x19d412581b70392 0x2a4045804705a6 0x6bc37e80828153) (w 0x22c33a82d30566 0x213476980a88107 0x6dc48d8aa71c06 0x22c02382d30496)))) (q (q (q (w 0x23c404183570cea 0x2e62041c359067a 0x132c06a846519ba 0x11c1ab80131922) (w 0xd6404181990cde 0x4e047833d11e2 0x4e00984810335 0x4c49a86d904ad)) (q (w 0x20c322808f0332 0x2cac0444013867a 0x6641ac8ad7002a 0x69c0418645011e) (w 0xcf447884570026 0x20e53a893c8027 0x2f463b81f30435 0x21842338317018a))) (q (q (w 0x22600983fd1236 0x3872045c22b06b1 0x2b2c497801502f6 0x246c3cf893d193e) (w 0x1912054c43b077e 0xcf401e80a914be 0xf6045801307fa 0x22e38c814b054d)) (q (w 0x20c1ec8a0d0121 0xcf401e808b0c8a 0xefc041403d877e 0x8cc18780888107) (w 0x246c00983fd1836 0x20c1ec8a0d125e 0x33141484083877e 0x742044c8b916ee))))) (q (q (q (w 0x2ddc08e81cb0f6a 0x24d4430891b1942 0x8ea045c01307fa 0x22c49f809198a6) (w 0xf64497801307fa 0x20c49c8669054e 0xfd201ec359007a 0xf5c1c54083883e)) (q (w 0x24f466088611a1a 0x4a2045c91b0f3e 0x45a054c5db0b62 0x1c9c5028c4b00da) (w 0x1b62f285e30ef6 0x1acc35886e103fd 0x111415c87290e4e 0x29b40ce815702ee))) (q (q (w 0x46e2aa806d162a 0x23c0cc84570f01 0x46e1f9811a8253 0xd6410f83570252) (w 0xff448d836910c2 0x23c0cc803d0026 0x4e19e808b0c8a 0x1aa01ec4250d2d)) (w 0x5c419680c90846 0x45c1350246 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,29924382437729127798816772),(2,905323592807555193),(3,16443195450),(4,10403119255),(5,13825851550),(6,1053942375946723382),(7,69826572410953),(8,76472712366748128125370523),(9,100067638190134),(10,1053942380443287609),(11,1139541013356257449),(12,1040435979809530006),(13,11327987038219267693487300229837608219092011073540),(17,7379517346744718032950),(18,745542),(19,8523595823),(20,1062978720179380399),(21,128658363621468),(22,92367500042293),(23,14499460616202290872324),(24,1058458625595957434),(25,15704498285),(26,131953275003048),(27,873798943896756375),(28,594282856382804848253833912473),(29,8560329682882506670243),(30,8781713157805590569050),(32,145138219417609),(33,1058448727910678691),(34,110513066680473),(36,11275534473),(37,13423018121),(38,13423149193),(39,1270046982769172501),(40,4686035996358868189208),(41,117269973809090646937665540),(42,131954818130011),(43,139104127639741),(44,4949504702329700391445288684159129),(45,8523669551),(46,30789882634260),(47,30240126869529),(48,1085496718383702182),(50,69826572263448),(52,13691617436),(53,990907380299677786),(54,4685981953712290521128),(55,140204644745242),(56,62129789821001),(57,38085258972482823352860702),(58,1058457525413044379),(59,1040444775902650537),(60,7158192487895150117023),(61,1826991),(62,8117513259417175564378),(64,127006143865001),(65,8670969634721139105882),(66,1144024264971624539),(67,22971214034791723016847364),(68,4685981933917926817816),(69,581898316321025566623774482522),(70,8781695141208057798856),(72,2089033),(73,1144046262183510124),(74,449219581772653416516420346535970867478549),(75,14499438098204355371012),(76,8523418180336443785369),(77,9371981919625543467102),(78,400218920854903678837517294263458528026647),(79,563003835598602244),(80,1053941279052611605),(81,14315236392937032220676),(82,10403119253),(83,571991169893429534628620026009),(84,69827377717272),(85,1139542659469017139),(86,188182603630499408232482750468),(87,69825095737399),(88,1085494518957596873),(89,828762947891519640),(91,544964694386090003),(93,445907495031341109),(95,265743167897444377),(96,3394399086639537340420),(99,9334971336238478729369),(101,873797844385079445),(102,873797844385112213),(104,138551887749156),(105,13020618931),(107,9002839869818708189336),(109,4685725226541284319257),(110,2877989338365145849879),(112,72846562344937012799799465),(114,30790016974879),(115,72846303856306410419986590),(116,102816485294239),(117,8892398101105913299104),(118,1040509),(119,1144016572014116915),(120,8389238816),(121,8855256894083771007033),(122,100066498166935),(125,69823066997088299727077529),(126,62128581730383),(127,60755311598650549368700949),(128,950360688592978072),(129,427872753006354440),(130,252568180648994884226788868120),(131,7010587004609114611861),(132,130303403532450),(133,1080990365681442856),(134,13020651699),(135,6912761906),(136,1085496718316200105),(137,14966964375),(139,1369164108997689384),(140,4686035996358868369412),(141,3813548605808535125365790873944068),(142,69825901060143),(145,1058449279075770522),(146,255045269395045269582056243204),(147,8523579423),(149,98967321255976),(150,1071986469458370723),(151,87421711769690),(152,1040442027123564713),(153,581901641235950890175106957470),(154,102814874558554),(155,628946084214071732561583095975),(156,38388006665972677813174276),(157,102815008776282),(158,873801142919979098),(159,36574175471404192639631364),(160,54709723211336026663592027),(161,73752075901828095400083608),(162,516127),(163,13825990843),(166,7584186447),(167,1747438439814627332),(168,232760233326073101004384354322),(169,9002853380617925836948),(170,14647178719717258051588),(172,22971841336692315527487492),(173,1769956437951479812),(175,1035923583082487973),(176,9371765728147974070329),(177,918838790138970266),(180,8486430116046624325785),(181,68725651218485),(183,563009330874851365),(188,1783467236833591300),(189,8892389116999288594608),(190,1751954135546552324),(191,17046683768),(193,1085496718316085374),(195,15704498268),(196,12483231802),(197,1805985234970443780),(198,1080992568865448027),(199,9372081028500267262014),(204,1144014372990861369),(207,279802862029664985249359273988),(208,51683153649689),(209,1297054836638056472),(210,139100503318692),(213,9335110968167892320409),(214,1040455772226904233),(218,139651399532669),(220,579412764798977389191536771221),(221,4686036006802014060548),(222,8523413686082866700457),(223,2877975834164675797022),(224,8486524692189158899862),(225,140200014946395),(226,71939794188730202393526444),(227,224855362748446),(229,213860246470686),(231,217708537167902),(233,1080992561953177711),(237,215509513912350),(238,71335294173751263377039523),(242,94569275629730),(243,53880298070055),(244,98967590576290),(245,100067035119783),(246,1769944893482000388),(247,71335294344894647226482863),(248,76472085177456768892764228),(251,16107044959),(252,1085497268340842666),(253,843855),(254,10846928735012546469922),(256,139650057699387),(257,139654890127486),(260,572023676820955183),(261,9003069580890380656823),(263,139650191564854),(264,9372081028507380973679),(266,13355704411),(267,9334894773944160837784),(268,38388006922686102910500868),(269,1747458785141817348),(270,1787965338231652356),(272,13422755909),(273,855785096552505507),(275,69826169856062),(276,9371765736944067092537),(278,572025879065485316),(279,138551887888453),(281,483363),(282,23576378033471526839533598),(283,71335294236812104393130146),(284,1769950939722170372),(285,2089050),(286,1062978719843999914),(287,846779546430947482),(289,201765618565150),(295,1148544910854299700),(296,245135099435361030810590478340),(297,6577119285),(298,1044953874295406684),(300,1274554980711415812),(301,1135033562149388347),(303,131956831289394),(304,37936708231189),(307,111606739206235),(309,1144019320927617118),(311,7600932357313037353111),(312,562984042241605677),(313,100064081854523),(314,73753035326177461187027113),(315,572008833413791748),(317,15704457325),(319,753669),(320,36574175498446681124577284),(321,1080992565644656752),(322,6107357215),(323,1080961229026295973),(324,72846303856305310170136739),(325,132507192090782),(326,72846340961487381234901150),(327,7010586999661312336025),(328,2877899259225504448536),(329,72846304045467490575597721),(330,12629004737656450777689023979372904452),(331,71335294362929935181734050),(332,2576175527644871360217639450509316),(333,104466155479083),(335,574473698252265855907775398024),(337,1765480878152605755),(338,131957033337000),(340,1040445327000658083),(341,131957033582792),(342,8892371075659388567721),(343,23575750781114928343449604),(344,138551887618068),(346,193134666092927848579422453764),(347,216060678782980),(349,216060276342788),(350,1024113),(351,235231579674516340720154148868),(352,2804202359321729925138),(353,69821941317636),(354,15436021862),(356,72846303901342956650922153),(357,31132459499919444575141892),(359,72846340749793457857699976),(360,1765463286167887918),(362,72542485994923212181602457),(363,314470623812604961912907325470),(366,10201530392),(369,6308986957),(375,213861655527428),(376,38387527320874626991898654),(378,23576045938032805247467550),(379,1040456320774742169),(380,12080578612),(381,6107537481),(382,104466155479210),(385,30789882642451),(386,62129655504975),(387,13422755912),(389,16912449656),(390,16913440948),(396,22971841336692315527544836),(398,122608902586519),(399,17047716080),(400,16040845470),(401,846777897163456660),(403,16107110512),(404,1080966173539655738),(406,14161297498),(410,22971398560786952654913540),(411,68725583839236),(412,73751411801025943633617048),(413,1062978718233084067),(414,12214796342),(415,69826572542043),(416,279253416218509337),(417,69826572542026),(418,153824745646579199053326921015337368567812),(419,68726724976693),(420,23576045938027306682605586),(421,15704457322),(422,9371801773990913294395),(423,1777816),(424,22971509232241996432949276),(426,4685896363877215911983),(428,100067639099449),(429,684613117883637813),(431,983045),(434,745494),(435,92367097372725),(440,310772565826306066),(441,7010609527555859144794),(442,11275272232),(445,1777864),(446,62127306285097),(447,22972025817643301749407765),(448,9002857885317668774041),(451,2877975834164675854366),(452,6936791016167085154457),(453,414360305729290244),(455,1144016572014461048),(456,2804202365919269502997),(457,23576488659887275137712132),(459,13020602547),(460,983135),(462,9298240003512543969374),(463,1144042963648503813),(464,98959805005829),(465,846777347005030560),(466,32039412254177979615526942),(467,12080373812),(468,138554169589859),(469,604170356437490934879188353175),(470,1058472919918264490),(471,909835989534859443),(472,139654084739192),(473,15704457315),(474,1144016572148285534),(475,927844889882149018),(476,1139545411671285935),(481,68725651234871),(482,1135039055814860873),(484,14462819373070820950046),(485,113261980065942),(487,127008827957397),(493,37386952532005),(494,999914579554418778),(496,8892371093803075444872),(497,544964695325745172),(498,13691756725),(499,2545848859249099350037),(502,131957100691583),(504,1139537714083176617),(506,999920077649821786),(507,837769597523804217),(509,729670011254399125),(513,837768496938434617),(514,38387527208270343327563806),(516,12214247429),(517,918833841128571028),(519,100617260753065),(521,3652806632656206970884),(522,8855473083358961713211),(523,1103509467558240425),(524,99740992281656927681945619),(525,1040415),(526,7181099061),(527,129206375243866),(528,13825990839),(529,129206240960602),(530,129206509461594),(531,139103053652058),(532,121509659238490),(533,1486237360290619461),(536,139103053258842),(539,999920077649428570),(540,121509726355547),(544,17114234932),(547,8117513259417108389978),(550,237593),(553,2576138398814971036839143815856158),(554,450591),(555,12214591542),(556,139103053381722),(557,4686035995259289632772),(563,4899495972),(573,13423386818),(574,13691822274),(577,6308831299),(590,40546139578531209927904404935361749144),(596,855785096552456355),(598,139654889193565),(600,1080992566852182088),(602,14966964382),(604,9335124487216131694765),(609,34155622806354488434294788),(618,1024077),(622,8855482102108055453832),(634,139100503318676),(640,9335151508813493272732),(647,8389533787),(659,7315169300),(675,8560329682881969725576),(677,8389410861),(689,131955422773448),(713,68725584248858),(720,7010609521507941212313),(736,8389533773),(744,7181082669),(758,69825901322319),(765,138554572750906),(808,6693457642115383086335111113244739),(852,876621),(859,68727060521005),(868,138554573168874),(871,1040435979809603753),(872,138554573168797),(919,6715371509697263091765),(922,6693457643626835562802872377180227),(967,9002929941811993870489),(970,1810500),(978,126456052408487),(979,68726054035529),(980,7584178244),(981,4899381273),(989,69826169856038),(1009,3219739),(1016,3318049),(1018,3219787),(1020,3252519),(1021,9002857885317668905129),(1033,7010609525906256240800),(1034,8389492827),(1035,11476992165),(1041,3187019),(1044,126455917600820),(1054,6577430605),(1061,69826572116015),(1063,1237083),(1073,6107357209),(1080,1139513522478555290),(1088,8389091357),(1091,32989040255001),(1100,139100771770522),(1103,138554573111398),(1113,1139544858760683540),(1116,8523751503),(1120,62127574786089),(1124,571989592027619366),(1128,139654889177110),(1137,138554573168861),(1144,819754098429468729),(1220,544968543952085028),(1228,69826370822199),(1229,104466155479194),(1231,139104127639708),(1233,8855500134100428792012),(1234,604171565474004530247731839138),(1244,1468243304356839490),(1245,8389378077),(1248,1135006073419169829),(1249,1058450378654703779),(1250,1099007517198532786),(1252,279253966913945625),(1253,7248560195),(1260,15705358435),(1261,103915929796773),(1262,8523669577),(1268,1085496718316355754),(1270,62129789820970),(1274,7248601124),(1275,6577266724),(1279,3252551),(1281,6913015887),(1286,102266796671027),(1289,8389353532),(1290,69826572509246),(1293,16980213949),(1294,104465887043734),(1295,8523571262),(1296,140200283381914),(1297,14966317118),(1298,5),(1301,100617260621977),(1303,1040463),(1306,1040446),(1308,855787295844245658),(1311,8523472928),(1313,102266125508775),(1314,1040432131384615062),(1316,69826572509222),(1317,1135033558256959558),(1322,11073765449),(1323,1884165),(1326,37387220983845),(1327,7583899656),(1328,252231819259576340),(1329,8389533788),(1331,1564799),(1333,6174760986),(1334,62128715800608),(1335,1098981125765111972),(1343,8523309111),(1345,69823804902848700724215863),(1347,69823804943418487947124798),(1351,1139511872942653588),(1354,8560329682332281020552),(1357,7248560201),(1361,6912983113),(1363,70124486750212318741995656),(1364,1024108),(1366,876594),(1367,6174449689),(1368,62128984006692),(1370,6577152053),(1371,7181131829),(1375,6936818042710168141915),(1376,8523251547150365376687),(1378,4563836953),(1379,6308470809),(1383,1139515171880190122),(1387,8523751531),(1388,9002839869819446075499),(1390,69826169856070),(1393,69826572542046),(1400,55617229322867031479206024),(1403,753737),(1406,1022421581300048022),(1407,6308683801),(1410,270246767524913172),(1412,109963645780026),(1417,1071986469458731210),(1418,62128715956297),(1419,495452590436704297),(1421,252230719546621977),(1426,7382818854),(1427,855787295844262058),(1429,69826572509278),(1432,132507057873052),(1435,7248601156),(1439,69826169856094),(1442,7584178212),(1443,7382818889),(1445,1630302),(1446,843826),(1454,270248416993779748),(1455,139651399532613),(1461,7584178249),(1465,647200),(1467,8523309087),(1468,8523276319),(1476,10805797016),(1478,103366643867802),(1479,8523726939),(1484,60755311598650549368701076),(1485,1098977826156290201),(1488,1080992568865447998),(1489,252231819058356271),(1492,8523571270),(1494,499930348655099951),(1495,8389042205),(1498,126452226678852),(1499,8670825501939333480621),(1501,1004406083547447455),(1514,8892402629444485013660),(1517,628946084214071732561583530186),(1518,69825297080375),(1524,810731503931039785),(1529,8892402627248079315142),(1530,71939757146614470708412578),(1539,819747501359702073),(1543,6308798531),(1549,598036),(1552,745492),(1554,6912696375),(1555,745549),(1556,77),(1557,69826572542014),(1558,68727060521013),(1567,1144046258962497648),(1570,571989592027619350),(1571,6107340825),(1574,62128715800605),(1577,745545),(1580,572019281995718711),(1583,572019282264154167),(1584,1085496718383702214),(1586,59378191736873),(1589,360328106927792153),(1591,32439351549981),(1592,6174449693),(1593,434205),(1595,7248355364),(1597,8855509136350269907053),(1598,6174449683),(1602,6912663605),(1608,1040406),(1609,1237119),(1612,1135033558256656420),(1613,9372026982009962094644),(1614,8855473082259450224692),(1615,8389091381),(1616,8523669583),(1622,1024073),(1632,8389042221),(1633,8389091373),(1634,69826572148783),(1636,68726389317673),(1637,12027736557651680100423),(1639,837769596450357306),(1641,1035932929870848162),(1644,873798943896707223),(1646,1220676),(1649,62129588052009),(1651,13624737991),(1657,69826572410959),(1661,884741),(1662,252231819058339862),(1666,1098981125563646105),(1668,8523751527),(1670,434211),(1672,445889352217042980),(1679,34156213048128250493419567),(1693,1024068),(1701,59380205002793),(1702,8389238857),(1705,4021804570024283095060),(1708,112162871140533),(1709,6644080660),(1711,30789882757145),(1712,8707921672961711882405),(1713,571987942693027887),(1714,1080966173539803194),(1715,104465887043750),(1717,544968543817842713),(1722,1024050),(1726,8523276313),(1728,107212853936277),(1729,571987942693027871),(1734,8389353492),(1737,837768498012176421),(1741,8389410893),(1752,102816619602077),(1756,306275564543836180),(1762,1024029),(1775,107212988154007),(1776,900829338626359447),(1783,62129319616557),(1806,13691756731),(1809,557085),(1810,9335110951675620638893),(1815,102816619372694),(1816,56826302738952798155849876),(1824,1040435979809628329),(1834,1040432131183288470),(1845,8892371076208338976904),(1854,9298212981914779746415),(1856,1135039063197188164),(1857,7181205540),(1859,802893),(1863,1139544861982818491),(1868,9372026982013317546022),(1870,139654889177183),(1873,73751411801025943633764521),(1874,68726657818665),(1876,106663500767381),(1879,1080990364607701016),(1886,1144046262451945540),(1890,69825901379663),(1891,1080992565913108607),(1895,131957099831356),(1904,508965588677615657),(1917,9297996781647626756220),(1927,1144016572014461054),(1932,8707921672961711890605),(1933,1080992568865448047),(1937,8855274894737781014583),(1938,9297996782744386895935),(1941,9039976582587138564269),(1948,1080992568865448030),(1952,8855473085561676226654),(1962,1062978719843958959),(1965,138550948110394),(1967,8633913994994082898033),(1968,8855274923878597517424),(1976,138554572144733)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2468074 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9c3c083310af5 0x4c1ae8441125a 0x3263508aa8811f 0x10c404541298616) (w 0x29fc0c4414b8352 0x5d60d4808b02e3 0x16bc63e80030e75 0x127c16c835f0bb6)) (q (w 0xc21881748007 0x4a417c899f00ae 0xe009808f0332 0xc02bc3b304a5) (w 0xe04782f90026 0x8ec193850f0615 0x1e4c047800302eb 0x35407f40038006))) (q (q (w 0x3fe2d7857b0ade 0x8ec3c988150615 0x18e20bbc08f0d42 0x5bc350819b8442) (w 0x56a0b7c6a10616 0x267c0a48c7703b2 0x1a842a8873b0766 0xbe416c832706be)) (q (w 0x23c00183070026 0xa441cc8606835f 0x3dc1d9899f0292 0x1ca40ec8116836f) (w 0x200c0d781b70c6a 0xc9c35081cb03b6 0x87c17c800302de 0x23c0bb819906b2)))) (q (q (q (w 0xc9c42588b916f2 0x23c0bb81990026 0x45e52e8c768007 0x4c478835b05f1) (w 0xffc200829882df 0xc3cf812882ef 0x9e41a8412982de 0x6be31986390c26)) (q (w 0xc3cf80c91255 0x4a4009835d02de 0x28bc5bc81da8007 0x107c034412982b6) (w 0xf20e8c697036f 0x1df201ec61f0e0e 0x7ce4258b790792 0x1e20ffc6e10791))) (q (q (w 0x107c0a3800b1c3a 0x4b434b84250846 0x66a03cc0290c3e 0x4b618586af03b2) (w 0x212c3be82d10efd 0x4b43b283cd02b6 0x1abc183835f0aa2 0xbe435787210616)) (q (w 0x23c18583270026 0xd1c0c4412d8332 0xc9c35780af00f2 0x74c36c82c50616) (w 0xc0cc812d0da6 0x23c193801305f2 0xbe2096c08f02ea 0x540478013083a))))) (q (q (q (q (w 0x66e3c9812c82eb 0x16ec1e8818b1021 0x2774162418b8b7e 0x66c0cc808f060e) (w 0x51c1b9800a8457 0x1e401487410e0e 0x6da03cc3d91d1e 0x4bc0c883f51026)) (q (w 0x288c21b412f8326 0x4be00581a7025e 0x111420f81a900d1 0x1c241dc8f2b1eaa) (w 0x1cfc097861f058e 0x11ea097c03d0eee 0x286c20f851b0062 0xfe401e8563025e))) (q (q (w 0x1c2018c0790312 0xc1c038c01503a6 0x66c0cc808f064e 0x4c1ac83570062) (w 0x664096800302de 0xc6047822b0336 0x187c36984b902e1 0x3c213843100d2)) (q (w 0x4be009808f060e 0x3c640a3842902c5 0x4bc4cc416384ba 0x187c01e81630312) (w 0x3c213843100d2 0x23c0018013060e 0xc1c007803100e2 0x23c193822b025a)))) (q (q (q (w 0x91a018c19b0332 0x187c6b0869d1486 0x19bc5a584ca80e3 0x176c0b78359008e) (w 0x4b45a682c4825b 0xb6421385110a2a 0x23c018801305f2 0xbe2096c7930332)) (q (w 0x23c1628013190a 0x6463d28af0825f 0x6443a08acf0769 0x10d421e84430eee) (w 0x23c001835906ae 0x107c03841938f26 0x52038c06700f2 0x3fc038401595c6))) (q (q (w 0xd5c5538443002a 0x6640338047064e 0xc1cc866f0f26 0xc40968359025e) (w 0x2e62038c16f011e 0x10e40d4816d109e 0x2c05385a081ff 0x151c30f803d1346)) (q (w 0xeea053c0470cde 0x4b63a28625027a 0x4be096823d02c5 0x77405383b50322) (w 0xc9c1ab8399002a 0xc0188047011e 0xb343bc8a1b02de 0xd64038843100d2)))))) (q (q (q (q (q (w 0x5bc018835701fe 0x1e4c0cc807106b2 0x29e03c8170802b 0x204c12e823d028d) (w 0x64c1da808b00d2 0x1cf41cc80af014e 0x1e4c0cc81750eee 0xd5c0388a1b002a)) (q (w 0x11c04780130006 0xe0b783590062 0xbe400ac5bd02d5 0xe04780030616) (w 0xc621186250d2d 0x17a42d88b7900a1 0x5bc07b87990332 0xc2a028c0030026))) (q (q (w 0xc04780510f3e 0x33040bb8a3480a3 0x3dc00984d51376 0x66417c835f02de) (w 0xc3cf830b0732 0xe028823b011e 0x4f2009c0e11625 0x14609a803117aa)) (q (w 0x51c005813b1471 0xa61e9803d0052 0x2692038c41f0d39 0xfd2045c73d0c4e) (w 0xe64571408f884a 0x2be10980b2814f 0x10da070c2050165 0x1e9412240ff8226)))) (q (q (q (w 0xaa41d641138556 0x5b611a89ec82d7 0xc9c053c0a70695 0x14409d828a82df) (w 0x1894271869680a3 0x4227815082eb 0xe7c68681248003 0x44dc863b0c7a)) (q (w 0x51451781cf13fe 0x6150877b1752 0x5b2092cb5f1d79 0x30ac36b8305030a) (w 0x90c376415195c6 0x5de09a812282db 0x25a0c9c99f03a1 0x120c2bd8c1b0466))) (q (q (w 0x1cec1ed89f6812f 0x34342e881508333 0x66e308839082a3 0x25220dbc46d0725) (w 0x7464ba8927156e 0x2cda0d9c1b303f9 0x72c0ad821b08ea 0x187c0de41d383b6)) (q (w 0x6fe0c281be837b 0x31c20fecd6305e1 0x17440a742058b72 0x18da115c205184e) (w 0x8d616f837107b6 0xd0a121c33f1249 0x272a122c7a90856 0x102442e42479996))))) (q (q (q (q (w 0x7c6dc885c8497 0xe1a00ec021003a 0x1cec199829d05b6 0x18342f285e30efe) (w 0x109c041401f9492 0x94e0ea86348107 0xbc20280f90c0d 0xba417380970692)) (q (w 0x1cec61481db070e 0x9c20d8c910af2 0x15bc027858e805f 0x183c3558252809f) (w 0x15c41848e8281f3 0x343439d82df06e2 0x1dda129c5d10c1e 0x16ec171425788b2))) (q (q (w 0x10dc2188068854f 0x112c1d242a98106 0x15b42c680270bda 0x176c09382d7054e) (w 0x13a159c5af054f 0x15b42368d0d04b2 0x2eec25a425998fa 0x48c0ef8216858f)) (q (w 0x356c18a421787be 0x2eb403942d18722 0x43c0aa873a80e7 0x5561028252821f) (w 0x2a0c2ea8ce707e9 0x38c2be42d797ba 0x73c4ff821d1996 0x1cec4258d0d0c22)))) (q (q (q (w 0x7fa071c2d916f2 0x360c4cc8c4503da 0x209c2f3809483db 0x15ac10e82590fca) (w 0xc5418186390782 0x9440ec86b30622 0xb6439d8d0d0c22 0x9661428205184e)) (q (w 0x23a0a8c6a302a1 0x103c0998421063a 0xddc1068e550d9e 0x14bc0c0816c8267) (w 0x287c2bc857b0542 0xb2142c5e9171e 0x9c1f983870d9e 0xcbc2f4841b143e))) (q (q (w 0x253c0408918805b 0xa863078ab519c6 0xc0c189827907a1 0x2552171c75f017a) (w 0x2f417742f19836 0x11cc60d805380a6 0x249c642896c860b 0x79c50a43099272)) (q (w 0x246c4148c9d0c86 0x14c2b8430f9246 0x4ae5f4812a80a7 0xc4e49c81f71e45) (w 0x247a18ac2b70c65 0x23da18bc927001e 0xc5c62388ff001e 0x4340a38ace862f))))))) (q (q (q (q (q (q (w 0x1f421184250d22 0xc6e1ec87770a02 0x97416681dd025d 0x10c4213899f00d2) (w 0x5dc196412f87b2 0x5de1ec831b0a02 0xb1a0eec12f0ede 0x4d403e82a9084a)) (q (w 0x1d0439f83d900c6 0x10fc089406382ee 0x389456781e9053e 0x1f615583d91386) (w 0x10cc0a381910479 0x77403c807d085e 0x4bc0bb873d0e82 0x23cc3d5893080fb))) (q (q (w 0x2f7466741139236 0x1f408985df0323 0x28d203ec04b062e 0x44e13984150ef6) (w 0x9220f4c5df199d 0xa2124c2ab19a6 0x10cc1248017143e 0x2a3c052899b07e6)) (q (w 0xe0c02582ed042e 0x314c4a0421780fa 0xa9c5ee80228493 0x3d02011c2490bb6) (w 0x8c2d683f10bb6 0x8e10b807d0d02 0x64a124ca9b1281 0xc421883971d46)))) (q (q (q (w 0x1d3c30f801707e2 0x44c00bc38307d2 0x8c0f482730da6 0x192011c07d042e) (w 0x12c400685df15fe 0x2a3a006c023187e 0x1d3c1768a6f0372 0x1f8c0ff402387d2)) (q (w 0x49c153804f0efa 0x2a03ec5af0bb6 0x44e04784370276 0xc8403184b90325) (w 0x1d040f781131776 0x7740bb873d0e7e 0xf6403e8063825e 0xf72089c681072a))) (q (q (w 0x1b6400f41278846 0x64e4a4891d128a 0x23cc5628c0f1371 0x27fc2ef81911236) (w 0x2ddc45c86d9039e 0x30fc0f48cc504e6 0x44e006849f0226 0x2b1c13c818b033d)) (q (w 0xb641aa8d6b1636 0x2b8c49b88fd124a 0x64612580030ebe 0x1df413c86e5055d) (w 0x35ac06d8b1b158e 0x23fc16c83550186 0x64449c8975124e 0xe542ef824b0006))))) (q (q (q (q (w 0x44c763811301b7 0x287c09781768227 0x2a3c052899b07e6 0xe0c3a782ed0046) (w 0x19bc12a40238226 0x4be7a085af069e 0x9cc20a86d3002d 0x44c011812f03d2)) (q (w 0xfe404e400d801a 0x31644648c4505c2 0x2760d9873a802f 0x3b1a006c5df0019) (w 0x23fa006c00d0046 0x54a011c93910c6 0xbb44cd8e25014a 0xe5403e41138e9e))) (q (q (w 0x2ac41b8407d8d02 0x17405b8db90e72 0x30c0eb8ac707c6 0x301c48d88f31212) (w 0x4be5bc8276816f 0x2de0068a25016e 0x389411f842f0671 0x10c4213806904ba)) (q (w 0xf643a782ed02ee 0x249c02f88fe82a7 0x54c05b89391226 0x362ef800d00fa) (w 0x246a03ec2811a95 0x36a05bc9370e5e 0xa6c4f640db801a 0x64661586d707e6)))) (q (q (q (w 0x23f20cfc5af157d 0x36c00681911afa 0x6e40c889368373 0x2bfa006c0db001a) (w 0x3449c88ff03ee 0xfe46be88f4801b 0x13a06dc00d146a 0x16bc5bc81f30fc6)) (q (w 0x3746078314809f 0xd9410d823301b2 0x86c12340d98342 0x2b1c59580971372) (w 0x76c4ff84570af2 0x2ddc45c81cb039e 0x218449788f3198a 0x34189800d01b6))) (q (q (w 0x13e2ed804e801b 0x13a031c3d900c5 0x64603180db872a 0x9c1c3818106c9) (w 0x6440d0c5db143e 0x646031839519e6 0x31cc39d82e3056d 0xf640a541b985b2)) (q (w 0x109c0b180688297 0x267c30f8079007a 0xc3c40781b880f3 0x212c5bc81cb03b6) (w 0x52c03c801d1172 0x36e006839501b6 0x4450f812d0479 0x3a411f83f3028e)))))) (q (q (q (q (q (w 0x34144cf881705fa 0xf643a78b9b0356 0x3a667981a08023 0x24d436c801f1655) (w 0x246c074814b00f2 0xe54006801101b6 0x44001401f8322 0x460068191003e)) (q (w 0x2e3c50f811b0001 0xe3410f80f70486 0x9144924001803a 0x76c407882b0372) (w 0x212c5bc81cb038e 0x400fc01d1172 0x246a000c39507b2 0xc000893702a2))) (q (q (w 0x60088395001a 0x2d406dcb4505e1 0xbb46828a8f0392 0x43a780050237) (w 0x6008800d071a 0x90c0278155126d 0x4b400f80b6825b 0x46a00fc3950006)) (q (w 0x7c3a78005070a 0x6008800d0002 0x28bc31d820902d9 0x24e45c7830916f2) (w 0x97a008c681124e 0xb64008814b00f2 0x449c800d124e 0x7e2398cdc8023)))) (q (q (q (w 0xe141768957151e 0x40068011000a 0x2de00082830023 0x146828a5512ad) (w 0x25d430780b70e9e 0x600680010022 0x462ed8bdd009d 0x1fe400b81b91239)) (q (w 0x76c0e7880f0fc6 0x22e44258d830396 0x2834008821f003a 0x6a027c0010006) (w 0x31cc00dc73b060a 0x24744c483031852 0x13c1008d931216 0xc506801d0ebe))) (q (q (w 0x13e00680f70002 0xad41e081d916b9 0x33145bb88b91a1a 0x13c497891b18de) (w 0x13e0008003003a 0x10405bca5f1281 0x1f8c3da87f9002e 0x212c0ed81cb039e)) (q (w 0x2c2200bc8b916f2 0x87c0d585ad14fe 0x1407b8011002e 0xdf415d856c8023) (w 0x72c25587b50082 0x2ddc239855503b6 0x21844978931198a 0x3dc45c8011002f))))) (q (q (q (q (w 0x3402780050002 0x10453f80b68023 0x2de442581cb0f6a 0x22e400880f706c2) (w 0x4027800d000a 0x407b88b9002e 0x36006804f000a 0xc4c00680011d8d)) (q (w 0x5cc1c340018002 0x177c0698ddf004e 0xfcc19786cf0032 0xa742f28386801b) (w 0x344a28a491656 0x23ea006c8b9065e 0x2e3c2ed86d901b2 0x331445c8b770396))) (q (q (w 0x339c6f08bf48023 0xfcc33186cf0032 0x8343be87810da6 0x3840de861f0102) (w 0x18a00bc5df06ee 0x661ec82f3033e 0x3447d82db1abd 0x1df43c08b2b193a)) (q (w 0xf04157400d802e 0xb6c63780c31ad6 0x20a404e8b248083 0x23ea027cc9d1246) (w 0x13c16d8b4d0082 0x64c66281cf0ff2 0x87c197800d0bca 0x22e400c801714ae)))) (q (q (q (w 0x6cc524400d8002 0x13e49188290e76 0xda416d8b4d11f5 0x2ddc0e787f9009e) (w 0x22e40068403198a 0x6400b821f065e 0x1f4557400d8002 0x23d448e8b1b0e72)) (q (w 0x5e0958d931216 0x189434b85450105 0xcb4005899f00d2 0x6609d8135027a) (w 0x2b3c1318075033e 0x226417989c31c4a 0x7400b83d9080e 0x4006812b0402))) (q (q (w 0x251c0a8891c801b 0x24941218244809f 0x10412988fc80d3 0x22e4662801d18de) (w 0x8ac122404196ee 0x1041b4885511fa 0x76c0e587f500d2 0x22e40278cc516ee)) (q (w 0x12a4134404f8102 0x2e2456783a31026 0xf64203889905e6 0x1fd4034407d86ee) (w 0x22e40c982a30082 0x13c03e8f391742 0x23f2020c00d0002 0x1fd4034824506d2)))))))) (q (q (q (q (q (q (q (w 0x2e8402084030546 0x13c0c6807d1172 0x62a020c00d0002 0x75c39c856f1562) (w 0x28448883e3160a 0x4ac00e875f02a2 0x326c4f68924809f 0xbcc567824d009e)) (q (w 0x80400e8017080e 0x400680410256 0x98c03a8018801b 0xbcc4e18e25159e) (w 0x5e1ec84071132 0x66197839501d2 0x9c03281450209 0xcbc31d85df0f02))) (q (q (w 0x2caa020c8b901ee 0x6402089450326 0x41200cc001001a 0x22e42ef8b2b00ca) (w 0x3dc1978cc516ee 0x6600680010032 0x1060408ad7128d 0x4020801907d9)) (q (w 0x324c71740418032 0x3400080411ebe 0x55c04440418032 0x15540368a6d162a) (w 0xfcc36781310962 0xfb407b8a35043e 0x3400080410402 0x10441fd400d8032)))) (q (q (q (w 0x44a00cce41148a 0x1a8412b4041880e 0x251436c8b8f13ea 0x1fec0ef80190082) (w 0x72427a83e90e9e 0x101c5674041834a 0x3084057832c809f 0x2d41b7874f138a)) (q (w 0x400682eb09ea 0x27d435982c280cb 0x13c4328065128a 0x2d41758041102e) (w 0x340d281c909ea 0x11244dc40418002 0x2cac04b85790ae2 0xcb405282a90baa))) (q (q (w 0x73c0ed89ff0022 0x295c6628b771172 0x1d3c3fd81df0032 0x13d405a81a507d2) (w 0x460208001001a 0x205c11e816b0211 0x2b0414340418c3e 0xbac02084210286)) (q (w 0x4dc1a9406586de 0xbac08483ab0382 0x35c0594069902e 0x19451a83f300d2) (w 0x6941f4874f0022 0x46000800d06de 0x32c0ba86d3171d 0x13d406381df084e))))) (q (q (q (q (w 0xe04280899f034a 0x1a63a783e90002 0x104036c42101f5 0x1a7421c84228083) (w 0x32c0f2862500ce 0x142c3c74075902e 0x205c03a81e10676 0xe044cf850100d2)) (q (w 0x13d417583e90e9e 0x44034c001034a 0x2a1c7544011801a 0x1dc10683f3079e) (w 0x251a03bce41148a 0x34244b5407d968a 0x13d403b8083968a 0x6940ef80110392))) (q (q (w 0xd3203bc001001a 0x177c3c083f3093a 0x13c03e836f0e9e 0x441758077102e) (w 0x400681a50392 0x340d281c90106 0x41203bc0110002 0x28bc595802716ee)) (q (w 0x13c5a289470bbe 0x36c24f8045102e 0x13d405a82eb065e 0x3dc00881a50392) (w 0x36006800100ee 0x23fc0de87ab12ad 0x97c0008377001a 0x41bb80ab124e)))) (q (q (q (w 0x6c417a4011801a 0x328414e818508a6 0x3a640c68ba11e72 0x13e4ba8f1b12da) (w 0x4403bcaad12e9 0x3400083770156 0x1f662380168023 0x1f44ba844d04a5)) (q (w 0x449380111ec2 0x97a008c00d11fe 0xdbc05584f50032 0x440d281df001a) (w 0x19412f40198002 0xdbc05583e90e9e 0x400881a50032 0xdbc0558077001a))) (q (q (w 0x4600680010022 0x1e0451780970545 0x6f44a489570033 0x97c1bc88770102) (w 0x441bc80ab03ee 0x74203ec00d0002 0x87c03e804f0102 0x13e0068001065e)) (q (w 0x28fc03ec41b070d 0x7dc0ce80270f02 0x3d8410083d905aa 0x4008832f009e) (w 0x1a403b404f801a 0x441bc80ab009e 0x1e2000c001001a 0x902006c1770862)))))) (q (q (q (q (q (w 0x1c420f8a431ac2 0x4650d83eb0876 0x44828863127d 0x1a65af8ac4809f) (w 0x1de06182811aa5 0x11b423a84550529 0x1746ad80770c66 0x221c0618b1b0782)) (q (w 0x220c031894f017e 0x24b449f82d90006 0x13c00089051302 0x13c02f8918809f) (w 0x4496893f120a 0xc4418258809f 0x44c0892d127e 0x30a4182405d8d02))) (q (q (w 0x149c530405f8e76 0x2a9c13683348107 0x22610f82b91746 0x1ce0a680730e45) (w 0x72c5cc80d519f9 0x2c5b980b5034e 0x86c01e80870106 0x22403986a10d66)) (q (w 0x30a44b9866f0a8e 0x25740238455027e 0x18c4a78c6f00be 0xb640018883071a) (w 0x1a044c0892d127e 0x4027805d01ee 0xc0c062801a80bb 0x75c1f188c10622)))) (q (q (q (w 0x3dc02e89190402 0xc441875f009e 0x2604496893f05b2 0x31cc129401b8002) (w 0x4496801b12f6 0x1a40de80928037 0x3c3c077837700ee 0x6c4c08883002e)) (q (w 0x24b44828c4706d2 0xa84049404f8002 0x13c02ec97b0d46 0x6c000892d1302) (w 0x25cc6f784c2809f 0x16bc4ae81bd0bae 0x3dc4418c53040a 0x31cc02f406986f2))) (q (q (w 0x17841a2405f9106 0x31f42b684c308da 0x37bc3068c2918e6 0x336457e407383f6) (w 0x10b400886250c4e 0x4600b83790eee 0x2c2128bdb011d 0x1cfc3a08a2b081e)) (q (w 0x1cc2d680110e7a 0x6f44b980930d42 0x3bc02f895d008e 0x24b44418069002e) (w 0x6c027837901ee 0x29aa008c0011302 0x5c44c85af0242 0x400d80111e1e))))) (q (q (q (q (w 0x24b44c0801b00ba 0x218c48240118002 0x16bc2b68b5f000a 0x6e0088001127e) (w 0xfc43bb86a10125 0x36040028b5e809f 0xc9405a83970aea 0x10c421381e30816)) (q (w 0xfa43a785ad08b2 0x1d3c00d804f0706 0x176000801107d2 0x31ac48287950355) (w 0x2d7c4ae81250aaa 0x17448c89810022 0x332c558405f8002 0x73c15f89ff03aa))) (q (q (w 0x11342ee857d19fa 0x2bfc06f89c91852 0x344a7845505c2 0xd844c0874f1106) (w 0x6c49f805d1232 0x14482849f0c76 0x36000801100be 0x113414a82e50581)) (q (w 0x11b40e6888308aa 0x3af45a286a901f2 0x14482800d12f6 0xd844c0801100be) (w 0x449f805d1232 0x72431881f0801b 0x109c0188225072e 0x1ddc369871d0b5a)))) (q (q (q (w 0x7d43508b1712f6 0x25cc049860d1dc2 0x24641b0801b001a 0xfa43a7893f00ba) (w 0x3600089810022 0x1d3c3fd8459009d 0x104032401b87d2 0x24a018c36f05d6)) (q (w 0x25ec00d80311166 0x2d40e48c21168a 0x260400684f5034a 0x441f4874f0002) (w 0x6a4067811e8003 0x1e4c000400d870a 0x30a463980528003 0x18c0b840118e76))) (q (q (w 0xc9c183800f0037 0xcf43c9817f0002 0x2dac1a5400f8002 0x41938307001e) (w 0xebc1ec8abe801f 0x15b45ee84650312 0x13e24080010b5e 0x120402384dd0036)) (q (w 0xe6457f857905ba 0x5fc007866f067a 0xc9a007c7930002 0x1e4c0bf401b95ae) (w 0xd2c000801b008f 0x42007c001001e 0x2d427a82f905b6 0xd7c19382210ae2))))))) (q (q (q (q (q (q (w 0x6f400080810312 0x5fc0b7800f06ee 0x1df2007c0010f26 0x4616286d90732) (w 0x11c0008327001e 0x67a007c79f0002 0x5c0bf82f307b2 0x5e000800f071e)) (q (w 0xc9c00b8ce30695 0x417c800f06ea 0xc9c0188010802f 0x3c0d283e90e9e) (w 0x29c000817f002e 0x1e4c000832702fe 0x1e7c00040118f3e 0xcf402b82f88003))) (q (q (w 0x13a00bc0010022 0x6e2d7857904ce 0x1e416281f51491 0x35f416e801b0296) (w 0x1e7c1938399071e 0x4419e817f002e 0x1e4c000800f06ea 0xcac0528870802f)) (q (w 0x18d40e48d05064a 0x6e1f4874f05da 0xc9c00d8c5f0311 0xcf400b817f0f3e) (w 0xecc1a5827b0022 0x5fa00dc7930002 0x41f48793033e 0x2a3a018c01705da)))) (q (q (q (w 0xe1468281e100ea 0x54c3b984590862 0x3c176803102ee 0xed400d80170e9e) (w 0xe6400880010f26 0x19a454a40018002 0xcb44e2400f85a6 0x18424a821301a6)) (q (w 0x1bcc30f866717e6 0x4410a8bf28023 0x4e2008c6f30c3e 0x39412840178836) (w 0x141413e83908037 0x27dc57b84671a22 0x245c4e08c1b18ca 0x256c1178d0d0002))) (q (q (w 0x2ad44a640318002 0x1cea023c0010752 0x34346608baf046a 0x25c43068198809f) (w 0x15e000895b045e 0x2f40cc82ef0145 0x2ebc57b8c1b0b8a 0x176437895308e6)) (q (w 0x15c02e860d009d 0x4d4598805080af 0x16dc13f833680a3 0x89c14e82ca80bb) (w 0xc2a02fcadd0f76 0x4162860d009e 0x196180863680c7 0x24ac22080ed1259))))) (q (q (q (q (w 0x28bc01740698002 0x261c74e80738f02 0x289416c8739009e 0x1a438c80758002) (w 0x2534040893c80ef 0x135416840798002 0x37408240838c22 0x4bc517841b08a2)) (q (w 0x15e40138d0d0e76 0x44c38e9d11a2 0xe8431d8069093e 0x184c041402780ee) (w 0x9c66080838e76 0x9e3cc806900ee 0x44b880751699 0x20c39c804e80eb))) (q (q (w 0x1e6403a80779982 0x1a401380758e32 0x6b431082c8804f 0x2ad402d807c8107) (w 0x183474e8a2f0f02 0x4197898712e2 0x9c00a806880fb 0x1a41b3808300fa)) (q (w 0x1e6401383570006 0x24ac656891e802b 0x20402340278002 0x3a7413b40478222) (w 0x44c38b7910fe 0xc4023893d00d3 0x1dc0008015004e 0x9c03a8015004e)))) (q (q (q (w 0xa3a023c799002a 0x12c10680e70822 0x9c1b38057001e 0x11c0018357002a) (w 0x16f40088186801f 0x46000817f0616 0x416c8d750615 0x1e6417c8011067a)) (q (w 0x3c18682f900c6 0x34ec18540118002 0x3c00882210002 0x82c4e1832c801f) (w 0x276c0214011880e 0xb419682131386 0x3bec17984070416 0x28bc4bc861f035a))) (q (q (w 0xc344bf898715ae 0x5603b8001001e 0x261c49e8a2f01c5 0x1dc0008a2512fe) (w 0x3c24f863b002a 0x331405e8412802b 0x15c40cc8a2f0836 0x25fc4c3803100f2)) (q (w 0x7403b895b045e 0x66a00ec001001e 0x66468686b10d66 0x8bc4bf81171836) (w 0xe1a013c00112b6 0x14b40e981e718de 0x18346f7805b030a 0x2c943bf8a4b0efa)))))) (q (q (q (q (q (w 0x8444bf898712e2 0x249a016c00114ae 0xc6000892b057a 0xc400a80690039) (w 0x209c04a4015801e 0x344410e83c10fca 0xe2c130846d1562 0x309c07e8c7d0ada)) (q (w 0x16bc610820502aa 0x8ec00a401d9a1a 0x25fc43f8031003a 0x6b200ac001001e) (w 0xb6c013873b0c16 0xc1b3835d00f2 0x560078031002a 0x5400780770061))) (q (q (w 0x20464f85fa804f 0x54013800306ce 0x56000800f0062 0x21fc00e823b0059) (w 0x19200ec00112fe 0x343439d82df06e2 0x18346f7801d18e6 0xc400a897f12e2)) (q (w 0x80a00ec001001e 0xe2a013c00101da 0x16dc6868a571982 0xc400e80270476) (w 0xd2a00ac00f002a 0x20400883751d4a 0x14a008c0010616 0x1d8c5d7804f0176)))) (q (q (q (w 0xbe41af85c10d5e 0x54185800f064e 0xefc008401d8002 0x1abc61687650312) (w 0x1abc40a80010616 0xbe418680010616 0x54001800f064e 0x8ea001c01d0002)) (q (w 0xc9c000830b0a1e 0x3c00a80030762 0xfe46c181fc8007 0x20ac3288238801f) (w 0xb2c0e381db1752 0xf72008c2e90836 0x44a640158baa 0x9e0008916803b))) (q (q (w 0x174a016c0010d91 0x44ad40318002 0x11e00089868087 0x25fa027c00112e1) (w 0x448140538002 0x18e000830a80af 0xc7a032c0011279 0x44bc40758002)) (q (w 0x1f6000887e80ef 0x3c92041c00111a1 0x47ad40878002 0x24e0008e808113) (w 0x3dc204ac0011cf9 0x474e40978002 0x286000889e813b 0x238a051c0011931))))) (q (q (q (q (w 0x42fd40a78002 0x2ce00083a88157 0x8ba05bc0010959 0x415840bb8002) (w 0x2fe00083c4817b 0x842061c001031d 0x406840c58002 0x32e0008202818f)) (q (w 0x1ba068c0010da1 0x412d406f8002 0x6000839c81a7 0x1eea06bc407164d) (w 0x3661138b3f037e 0xeda06dc0ed0039 0xf742118425021a 0x2a8c4a040dd80a2))) (q (q (w 0x2a8c02140df8bbe 0x56a071c09d009e 0x39645c81db0b82 0x5a073cbad1a3d) (w 0xf545db40179b8a 0x3be17f800281d3 0x30207cc5b108b5 0x16dc6c682330172)) (q (w 0x284c0ac8d8c8173 0x16c00b40c181de 0x21944a7860d0a96 0x175404740fb928a) (w 0x23e1f984210f02 0x5f45da80b90e69 0xdc450180ad1046 0x366c44082e9029e)))) (q (q (q (w 0x295c2a582330e76 0x2b607780fb0c1a 0x2b605680ed12e5 0x4204dc5df0135) (w 0x3a1c08e805f036e 0x183476282e90836 0x7403e873b0466 0x2b4027860d008e)) (q (w 0x17e07780f88023 0x42056c54b0631 0x2b644a340b98f32 0x8ea003c0070006) (w 0x3dc52b8011066e 0x3ee43b833681f3 0xc11d81c301a5 0x34e07c801d0022))) (q (q (w 0xdfc1cd844b0b25 0x208c20c810f05ce 0x15b4281814f02f2 0x2204509827d1b1a) (w 0x205401986810b62 0x8ec1948a570142 0x8ea050c0b90022 0x19205cc0030386)) (q (w 0x15c11d80b910c6 0x4600880d30142 0xc17582f70525 0x34e0f4894e8143) (w 0xa3424a80370795 0xec30f8c610162 0xc33382eb06de 0xc20b82748163))))))))) (q (q (q (q (q (q (q (w 0xf2c00480fe81f3 0xefc07c804907c2 0x16b440a8765065a 0xdbc01d81870066) (w 0x2841a7866705d6 0xf0a024c0030162 0x34c076893f016e 0xc0088049000a)) (q (w 0x1a8440a40d38f32 0x3dc02e803c81f3 0x331400b40fd8022 0x33ec1e380cb012e) (w 0xcc7678763000e 0xe1417580d3000f 0x1b407e8003000a 0x44002838505d6))) (q (q (w 0x65c09340178006 0x84c005832d006e 0xf2c6b38ac10012 0xdbc175803d0842) (w 0x17c065400b8006 0x143c1428980806f 0x34c34080110c76 0x25e00880170016)) (q (w 0x1adc6628b7701c9 0x1d940ae81e9144a 0x32c18986af0ec6 0xcb40ef810081cb) (w 0x34c07240fd8006 0x25e00b809701ff 0xdc2080c5bd030d 0x1a086c23305d2)))) (q (q (q (w 0x34c04b836f05d6 0x1e00b80ff0006 0xc8c212873f088d 0xbac020806d064a) (w 0xf2a00bc00306de 0x36042238ea9084a 0x2bc084832d0646 0x16b43b283bf002e)) (q (w 0x1a841b781ad0ec6 0x1c06880110c3e 0x392020c00301a6 0xc0698041000a) (w 0x3e400380d3005a 0x93c40a4007800e 0x8a016c0ef0476 0xb4002823b0a1e))) (q (q (w 0xc00880d3000e 0x2c01e806c800f 0x2e001836f05d6 0x4a007c2e1001d) (w 0xcb416b40138de6 0xe240ef820f0112 0x16b4003823b0022 0x2344f440238006)) (q (w 0x8c0258e6b1486 0x1a8459886c30ec6 0x60c0bd83e50026 0xe0c088866905a6) (w 0x1c00886f30c3e 0x7ac33140238006 0x1a5c34c800b19ce 0x4401186f30c3e))))) (q (q (q (q (w 0x59c075402d800e 0x2bc1968e31011e 0x6d43b1800d0b5a 0x13411d836f06f6) (w 0xf943618b310d42 0x3d2006c0030d82 0x4540758e31032a 0xc1c281a9019e)) (q (w 0x83c00781e8807b 0x10638c80110c76 0xfc57f810304a1 0x24fc1e38d4d1536) (w 0x253c4ae8919120a 0x1c51287650082 0xf94006803d0292 0x1a843608b310d86))) (q (q (w 0x44011804d005a 0xc11d8681000e 0xb653f820e8047 0x2c01ec0cb0156) (w 0xfe11d80230022 0x17046e2837d04a1 0x24bc124890b16f2 0x253c4a489411aca)) (q (w 0x24e2020c007144a 0xb840f6400f801e 0x2ddc0dd800e8097 0x18cc170801a801f) (w 0x390420881328037 0x6ba026c00305d6 0x25244a085c108e6 0x3bc3b1876502ba)))) (q (q (q (w 0x2d7c2e081ae8113 0x134044800f1302 0x87c1c1803901fa 0x33ec34080110c76) (w 0x16b43b2815d077e 0x1c01f86a10ec6 0xc077823b0046 0x111c344808c809b)) (q (w 0xec19681090646 0xc30f82eb06de 0x24fc2e0801a8077 0x3c1e3898116be) (w 0x134152803b0082 0x1d8c1df815d0b5a 0xfc3508cfb0eca 0x1c34080110c76))) (q (q (w 0x212007c23b0046 0x1a04003863b050a 0x443cc8719001e 0x6c02a800e8037) (w 0x16f40154007800e 0xda003c0070022 0x274039400f944a 0x1f419780b10166)) (q (w 0x19200dc719008e 0x4400d802380d2 0x27400c4011800e 0x10c00cc04700fa) (w 0x1c00e80110037 0xae04e87808023 0x20c06a8a1d07e6 0xde0038003008e)))))) (q (q (q (q (q (w 0x1f401b804b00c9 0x440298047003a 0xde3cc8011800e 0x8ec002886300ad) (w 0x4405c800300ca 0xa44536403b800e 0x313422a848701ce 0x9405f88630bae)) (q (w 0xec11d804300a6 0x2e403282e1006e 0x1e0088007003a 0x220447d88550431) (w 0x218410c401196ee 0x2ddc0088363126a 0x56a012c1611102 0x22040d180f11986))) (q (q (w 0x1fc452b80db16ee 0x3dc1b6880b101a 0x3bc10f832f000e 0x1ac0048a1c806f) (w 0x462004c003011e 0x16b40188165002a 0x2894004801581de 0x38413783ca8013)) (q (w 0xc600182eb081e 0xc201dc0e1046e 0x3f40048423084a 0xec37b81c48013) (w 0x107c00182eb081e 0x40400480670d82 0x260038357006e 0x257440587a702b5)))) (q (q (q (w 0x87c07b804506da 0xc600180ef1106 0x34ec11983e70add 0x152c0188905016e) (w 0x25cc4a7860d1102 0x2619780070012 0xc8c6b3807b02bd 0x54223808f07ea)) (q (w 0x16200ac00307ca 0xa2c00a87430e7e 0x5600182eb1456 0x5a41e5822319b1) (w 0x1094018c0030842 0xc200ac0150846 0xa2c0ba81c500fe 0x1b0403382eb1456))) (q (q (w 0x40400a841f0006 0x2452b800706ae 0xdac116890e802b 0x295c00a80db0022) (w 0x1cea008c009000e 0x18346648d3b021a 0x253c4b989191102 0x27a004c0090022)) (q (w 0x180c4b984ff0c1a 0x175c2d8881500be 0xdac42c401194ae 0x2200ac0a900be) (w 0xfe413840098022 0x3c41b6829905c2 0x2ddc0e582911012 0x295c06f8881023a))))) (q (q (q (q (w 0x328400380f7000a 0x4600180ef0136 0x9447a8363125d 0x309449f4025800e) (w 0x940088973129e 0x8b2008c009043e 0x8a404d83f714ae 0x260048011000e)) (q (w 0x4648c836b1209 0x328404e802f1469 0xcbc023807d004b 0xc027860d000a) (w 0xbe00480e30e32 0x11c03e87190049 0xbc02b860d06c6 0x26004804f000e))) (q (q (w 0x96013836b00ad 0xbe00182eb0559 0x54080800d0015 0x2401780070092) (w 0x94050801a801b 0xbc003800d003a 0x2840da400d8012 0xbc00680470022)) (q (w 0xa22006c009000e 0x15a008c003040e 0x19200ac06506c6 0x7e200dc02706c2) (w 0x134200ec4cf0e62 0x125434c847d0e62 0x39ac1678a43003a 0xb4c334817b0c3e)))) (q (q (q (w 0x334598401d8006 0x12dc11887370646 0x187c0088bf300c2 0xb4c334817b07ca) (w 0x125463040118006 0x46334801d0022 0x1c00681010029 0x743798010803b)) (q (w 0x1c1ab8005069e 0x460018009001a 0x7602380870055 0x61c3b186a10025) (w 0x34008801d0b7a 0xb400d40098012 0x1c1fb80118452 0x2004c009001a))) (q (q (w 0x3606585df01da 0x299c72040138012 0xc00480130196 0x2401e801c8027) (w 0xdac08540138026 0xefc00b401d9d5e 0x1c1c63d80a70eca 0x3c08084250016)) (q (w 0xd5c006806d0132 0x2ac009801105d6 0x5e00180070012 0x645bb8cc50209) (w 0x147400b8053013a 0xbac006863b00da 0xd5c07b8011065e 0x2ac0658013000e))))))) (q (q (q (q (q (w 0x2a008c0030012 0x7400781010192 0x32c0088025180e 0x260048013000e) (w 0x2e47f836b1225 0x22008c0b90011 0x298c07d40138f32 0x2400bc23b0b6e)) (q (w 0x10a009c01301ee 0x2411d801318a6 0x3ca00cc003008a 0x542db8a630f32) (w 0x6400880090476 0x70c00d4011800e 0x2411d80070026 0x2a009c0030022))) (q (q (w 0x8ec2d8879914c6 0x440098009004a 0x1440804007800e 0x1e64071805d171a) (w 0x1141e980f70102 0x372004c003000e 0xfcc19687810baa 0x1444cd8123036a)) (q (w 0x174001800707a6 0x1e64011800b8202 0xc07b80450012 0x20f40ae80ac8013) (w 0xcc0c389d90eca 0x3bc52b8007072a 0x38c414b81068023 0x3a44e18b310116)))) (q (q (q (w 0x101c6d880a10022 0xe141e982ed000a 0x2c00180070012 0xe1a004c79901ee) (w 0x1df43c081810dd6 0x2740278ca10af6 0xe54002832f0142 0xc0038799008e)) (q (w 0x1a45c68064800b 0xc00383d300a2 0x72400f83228017 0x314c0058077018e) (w 0xc021800707a6 0xe143cc8009000a 0xe401440058006 0x32004c00307a6))) (q (q (w 0x3c0044013800a 0x1400381010026 0x3e00280f7002e 0x2402780c5168d) (w 0x2600180450086 0x1e4359884b0251 0xc8c0e480a318ee 0xbec05e8e23016a)) (q (w 0xe5402380930012 0x14c03e838507a6 0x3c02180bb000a 0x2440018007008a) (w 0xc022800f0086 0x33c0d381408013 0x205c01a8323088a 0x8ec510840d05fa))))) (q (q (q (q (w 0x1d4001838507a6 0x1600380050012 0x189c6ac86c100e1 0xc02882650246) (w 0x3e1c180028013 0xa009c3d30005 0x266c00140158646 0x661b78002802f)) (q (w 0x46200dca210005 0xa4001401d81de 0x8428180c08007 0xe543b3856d04fa) (w 0x9aa00fc5b7000e 0x3745c680170baa 0x3c00980fd00a2 0x1d8a007c007000a))) (q (q (w 0x3200fc5b7003e 0x3e008801f001e 0x3c010c01f0475 0x24140fa8340801f) (w 0x1e04107891912e6 0x2e3400b85d507e6 0x14007801301ba 0x1c004832d00a2)) (q (w 0x84008800d003e 0x1c06480028013 0x52001c01f0012 0x35c00c80a5102e) (w 0x160028007171a 0x2a001c0030201 0x1a0400180470566 0x79c1c340098e32)))) (q (q (q (w 0x6142968a4900b6 0x406280c30c82 0x11c003839500a6 0x6001804f0c1a) (w 0x2c9411381e701b1 0x11c00383951d8a 0x11c04a80030c1a 0x13c000800900ee)) (q (w 0x20400240018006 0x401180070026 0x175c03740018006 0x1c00d81210476) (w 0xe03180018002 0x16f40bf83990039 0x1e640008a250006 0x140008326800b))) (w 0x415e80028003 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h32 h42 h43 h44 h48 h50 h52 h58 h59 h61 h64 h96 h107 h112 h114 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2468074 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3524,(R u1 Z16 1),(R u1 Z16 1)⟩,Z924,Z1553,(R u48 Z2439 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3936,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1089 70),Z1746,Z2700⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4029,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1271,(R u6 Z1923 6),Z2840⟩,⟨⟨(R u7 Z703 7),Z4164,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1411,Z2269,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3651,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z952,Z1578,(R u121 Z2528 121)⟩,⟨⟨(R (R Z391 u41 41) u137 137),Z3956,(R (R Z391 u41 41) u137 137),(R (R Z391 u41 41) u137 137)⟩,(R u7 Z1130 7),Z1800,Z2753⟩,⟨⟨Z580,Z4054,Z580,Z580⟩,Z1315,(R u7 Z1965 7),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u48 Z752 48),(R (R Z1453 u61 61) u157 157),Z2320,(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨⟨Z162,Z3825,Z162,Z162⟩,Z998,(R u128 (R u96 Z1632 96) 128),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u42 Z434 42),Z3981,(R u42 Z434 42),(R u42 Z434 42)⟩,(R Z1187 u32 32),Z1839,Z2782⟩,⟨⟨(R Z628 u69 69),Z4078,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z2002 71),(R u121 Z2934 121)⟩,⟨(R u65 Z834 65),Z1486,(R u48 Z2343 48),Z3376⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3909,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1043,(R u65 Z1682 65),(R Z2645 u123 123)⟩,⟨⟨(R u43 Z487 43),Z4008,(R u43 Z487 43),(R u43 Z487 43)⟩,(R u57 Z1229 57),Z1883,Z2815⟩,⟨⟨(R u70 Z664 70),Z4135,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1384,(R Z2061 u112 112),Z3178⟩,⟨Z876,Z1516,(R u48 (R u43 Z2389 43) 48),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3581,(R u65 Z23 65),(R u65 Z23 65)⟩,Z929,(R u96 Z1562 96),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3941,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1100 70),Z1752,Z2729⟩,⟨⟨Z557,Z4033,Z557,Z557⟩,Z1277,(R u70 Z1938 70),Z2845⟩,⟨(R u71 Z717 71),Z1415,(R (R Z2274 u107 107) u112 112),(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3668,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z976 u52 52) u148 148),(R u96 Z1615 96),(R Z2537 u114 114)⟩,⟨⟨(R u65 Z403 65),Z3968,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1146 71),(R (R (R Z1824 u44 44) u52 52) u164 164),(R u50 Z2759 50)⟩,⟨⟨(R Z601 u5 5),Z4060,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1319,(R u7 Z1973 7),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u96 Z777 96),Z1459,(R Z2327 u125 125),Z3319⟩⟩,⟨⟨⟨Z188,Z3896,Z188,Z188⟩,Z1002,(R u1 Z1644 1),Z2623⟩,⟨⟨Z448,Z3986,Z448,Z448⟩,Z1196,Z1847,(R Z2800 u114 114)⟩,⟨⟨Z633,Z4086,Z633,Z633⟩,Z1362,Z2011,(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨Z845,Z1491,Z2363,Z3384⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3916,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1053 u69 69),(R u42 Z1698 42),Z2680⟩,⟨⟨Z501,Z4012,Z501,Z501⟩,(R u57 Z1235 57),Z1890,Z2823⟩,⟨⟨(R u70 Z673 70),Z4139,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1391,(R u121 Z2109 121),(R (R (R Z3182 u61 61) u64 64) u190 190)⟩,⟨(R Z896 u114 114),(R u96 Z1520 96),(R u43 Z2394 43),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3602,(R u65 Z31 65),(R u65 Z31 65)⟩,Z937,(R u96 Z1566 96),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3946,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1110,Z1769,Z2736⟩,⟨⟨Z566,Z4043,Z566,Z566⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1946 70),Z2850⟩,⟨(R u71 Z726 71),(R u96 Z1420 96),(R (R Z2300 u61 61) u173 173),(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3696,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z980,(R u96 Z1621 96),(R u50 Z2560 50)⟩,⟨⟨(R u65 Z412 65),Z3972,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1153 71),Z1829,(R u50 Z2765 50)⟩,⟨⟨Z612,Z4065,Z612,Z612⟩,Z1328,(R u7 Z1978 7),(R u128 Z2899 128)⟩,⟨(R u1 Z804 1),Z1468,(R u48 Z2332 48),Z3327⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3901,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1025 u5 5),(R u1 Z1656 1),Z2630⟩,⟨⟨(R Z469 u106 106),Z3992,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u96 Z1204 96),Z1851,(R Z2805 u114 114)⟩,⟨⟨(R u6 Z642 6),Z4104,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1372 u123 123),Z2023,(R (R Z2998 u106 106) u114 114)⟩,⟨(R u50 Z854 50),(R Z1505 u32 32),(R (R Z2378 u106 106) u112 112),Z3390⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3928,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1067 6),(R u50 Z1705 50),Z2690⟩,⟨⟨(R Z522 u107 107),Z4016,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u121 Z1252 121),(R Z1901 u69 69),Z2832⟩,⟨⟨Z682,Z4156,Z682,Z682⟩,Z1403,(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170),(R u128 Z3196 128)⟩,⟨Z903,Z1526,(R u43 Z2401 43),Z3473⟩⟩⟩,⟨⟨⟨⟨Z35,Z3613,Z35,Z35⟩,Z947,Z1572,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z373 1),Z3950,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1122 7),Z1784,(R Z2748 u125 125)⟩,⟨⟨Z576,Z4047,Z576,Z576⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1951 70),Z2859⟩,⟨(R u71 Z732 71),Z1433,Z2309,(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3818,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z987,(R u96 Z1627 96),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u42 Z425 42),Z3976,(R u42 Z425 42),(R u42 Z425 42)⟩,Z1163,Z1833,(R u50 Z2770 50)⟩,⟨⟨Z619,Z4073,Z619,Z619⟩,Z1339,(R u71 Z1994 71),(R u57 Z2927 57)⟩,⟨(R u65 Z824 65),(R Z1478 u125 125),(R u42 Z2336 42),Z3353⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3905,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1035,(R u65 Z1673 65),(R Z2641 u123 123)⟩,⟨⟨(R u43 Z478 43),Z4004,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u57 Z1220 57),(R Z1876 u5 5),Z2811⟩,⟨⟨(R u6 Z650 6),Z4110,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1377,Z2038,(R u128 Z3096 128)⟩,⟨(R u50 Z863 50),(R u96 Z1511 96),(R u48 Z2384 48),Z3417⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3932,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1074 6),(R Z1742 u114 114),(R Z2694 u114 114)⟩,⟨⟨Z528,Z4023,Z528,Z528⟩,(R u121 Z1260 121),(R u6 Z1915 6),Z2836⟩,⟨⟨(R u7 Z695 7),Z4160,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1407 96),(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59) u171 171),Z3211⟩,⟨Z913,Z1547,(R (R Z2430 u107 107) u112 112),Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3545,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z925,(R Z1555 u32 32),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z315,Z3937,Z315,Z315⟩,(R u70 Z1091 70),(R u43 Z1748 43),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4030,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1272,(R u6 Z1924 6),Z2841⟩,⟨⟨(R u7 Z704 7),Z4165,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1412 96),(R (R (R Z2270 u106 106) u107 107) u112 112),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3661,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z972 u148 148),Z1579,(R u121 Z2529 121)⟩,⟨⟨(R u65 Z396 65),Z3961,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1139 71),Z1803,(R u50 Z2754 50)⟩,⟨⟨Z586,Z4057,Z586,Z586⟩,Z1316,(R u7 Z1967 7),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R Z760 u32 32),(R (R Z1454 u61 61) u157 157),(R Z2323 u125 125),(R u128 (R Z3311 u112 112) 128)⟩⟩,⟨⟨⟨Z163,Z3854,Z163,Z163⟩,Z999,(R u128 (R u96 Z1633 96) 128),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u42 Z437 42),Z3982,(R u42 Z437 42),(R u42 Z437 42)⟩,(R Z1189 u32 32),Z1841,Z2783⟩,⟨⟨(R Z630 u69 69),Z4081,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z2003 71),(R u121 Z2942 121)⟩,⟨(R u65 Z835 65),Z1487,(R u48 Z2345 48),Z3378⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3910,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1045,Z1687,(R Z2646 u123 123)⟩,⟨⟨(R u43 Z490 43),Z4009,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u57 Z1231 57),Z1884,Z2817⟩,⟨⟨(R u70 Z667 70),Z4136,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1385,(R Z2062 u112 112),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z882,Z1517,(R u48 Z2390 48),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3582,(R u65 Z25 65),(R u65 Z25 65)⟩,Z931,(R u96 Z1563 96),Z2488⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3942,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1102 70),(R u43 Z1754 43),Z2730⟩,⟨⟨Z558,Z4034,Z558,Z558⟩,Z1280,(R u70 Z1940 70),Z2846⟩,⟨(R u71 Z720 71),Z1416,Z2276,Z3257⟩⟩,⟨⟨⟨Z88,Z3670,Z88,Z88⟩,(R (R Z977 u52 52) u148 148),(R u96 Z1616 96),(R u50 Z2547 50)⟩,⟨⟨(R u65 Z405 65),Z3969,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1148 71),(R (R (R Z1825 u44 44) u52 52) u164 164),(R u50 Z2760 50)⟩,⟨⟨(R Z602 u5 5),Z4061,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1320,(R u7 Z1974 7),(R u128 Z2887 128)⟩,⟨(R Z787 u112 112),Z1460,(R Z2328 u125 125),Z3320⟩⟩,⟨⟨⟨Z189,Z3897,Z189,Z189⟩,Z1003,(R u1 Z1647 1),Z2624⟩,⟨⟨Z450,Z3987,Z450,Z450⟩,(R u96 Z1198 96),Z1848,(R Z2801 u114 114)⟩,⟨⟨(R u6 Z635 6),Z4087,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1365,(R u48 Z2016 48),(R u121 Z2973 121)⟩,⟨Z847,Z1499,Z2365,Z3385⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3921,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1055 u69 69),(R u50 Z1699 50),Z2681⟩,⟨⟨Z503,Z4013,Z503,Z503⟩,(R u121 Z1246 121),Z1892,Z2824⟩,⟨⟨(R u70 Z676 70),Z4153,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1395,(R u42 Z2135 42),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨(R Z897 u114 114),(R u96 Z1522 96),(R u43 Z2395 43),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3603,(R u65 Z32 65),(R u65 Z32 65)⟩,Z939,(R u96 Z1567 96),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3947,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1116 7),Z1773,Z2742⟩,⟨⟨Z569,Z4044,Z569,Z569⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1947 70),Z2855⟩,⟨(R u71 Z727 71),Z1421,(R (R (R Z2301 u41 41) u61 61) u173 173),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3756,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z981,(R u128 (R u96 Z1622 96) 128),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z417,Z3973,Z417,Z417⟩,(R u71 Z1155 71),Z1830,(R u50 Z2766 50)⟩,⟨⟨Z613,Z4068,Z613,Z613⟩,Z1333,(R u71 Z1988 71),(R u128 Z2900 128)⟩,⟨(R u1 Z806 1),Z1471,(R u48 Z2333 48),Z3328⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3902,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1028 u5 5),(R u1 Z1659 1),Z2632⟩,⟨⟨(R Z472 u106 106),Z3997,(R Z472 u106 106),(R Z472 u106 106)⟩,(R u96 Z1207 96),Z1852,Z2806⟩,⟨⟨(R u6 Z644 6),Z4107,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1373 u123 123),(R u48 Z2025 48),Z3052⟩,⟨Z856,(R u96 Z1508 96),(R (R Z2381 u106 106) u112 112),Z3412⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3929,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1069 6),(R u50 (R u42 Z1707 42) 50),Z2691⟩,⟨⟨(R Z524 u107 107),Z4017,(R Z524 u107 107),(R Z524 u107 107)⟩,(R u121 Z1255 121),Z1905,Z2833⟩,⟨⟨Z686,Z4157,Z686,Z686⟩,Z1404,(R (R (R u42 (R Z2142 u41 41) 42) u58 58) u170 170),(R u128 Z3198 128)⟩,⟨Z905,Z1534,Z2422,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3642,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z949,Z1573,(R u57 Z2505 57)⟩,⟨⟨(R u1 Z376 1),Z3951,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1124 7),(R Z1794 u107 107),(R Z2750 u125 125)⟩,⟨⟨Z577,Z4048,Z577,Z577⟩,Z1297,Z1952,Z2862⟩,⟨Z735,Z1434,Z2311,(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3821,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z989,(R u128 (R u96 Z1628 96) 128),Z2594⟩,⟨⟨(R u42 Z428 42),Z3977,(R u42 Z428 42),(R u42 Z428 42)⟩,Z1170,Z1834,(R u50 Z2771 50)⟩,⟨⟨Z622,Z4074,Z622,Z622⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z1997 71),(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u65 Z828 65),(R Z1479 u125 125),(R u48 (R u42 Z2340 42) 48),Z3372⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3906,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1037,(R u65 Z1676 65),(R Z2642 u123 123)⟩,⟨⟨Z480,Z4005,Z480,Z480⟩,(R u57 Z1223 57),Z1879,Z2812⟩,⟨⟨(R u6 Z651 6),Z4111,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1378,Z2043,(R u128 Z3097 128)⟩,⟨Z866,Z1512,(R u48 Z2385 48),Z3422⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3933,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1076 6),(R (R Z1743 u106 106) u114 114),(R Z2695 u114 114)⟩,⟨⟨Z532,Z4026,Z532,Z532⟩,(R u121 Z1261 121),(R u6 Z1918 6),Z2837⟩,⟨⟨(R u7 Z697 7),Z4161,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1408 96),(R (R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59) u171 171),Z3231⟩,⟨Z916,Z1549,(R (R Z2431 u107 107) u112 112),Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R u65 Z21 65),(R u65 Z21 65)⟩,Z926,(R Z1558 u32 32),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3938,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1093 70),Z1749,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z554,Z4031,Z554,Z554⟩,Z1274,(R u6 Z1925 6),Z2843⟩,⟨⟨(R u7 Z706 7),Z4166,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1413 96),(R (R (R Z2271 u106 106) u107 107) u112 112),(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3663,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R Z973 u52 52) u148 148),Z1586,(R u121 Z2531 121)⟩,⟨⟨(R u65 Z399 65),Z3962,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1142 71),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2755⟩,⟨⟨Z590,Z4058,Z590,Z590⟩,Z1317,(R u7 Z1968 7),(R (R Z2883 u64 64) u184 184)⟩,⟨(R u96 Z768 96),Z1456,(R Z2325 u125 125),Z3317⟩⟩,⟨⟨⟨Z164,Z3866,Z164,Z164⟩,Z1000,(R u96 Z1634 96),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u42 Z440 42),Z3983,(R u42 Z440 42),(R u42 Z440 42)⟩,(R u96 Z1191 96),Z1842,Z2787⟩,⟨⟨(R Z631 u69 69),Z4084,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1356,(R u71 Z2004 71),(R u121 Z2943 121)⟩,⟨(R u65 Z837 65),Z1488,(R u42 Z2346 42),Z3380⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3911,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1048,Z1693,Z2678⟩,⟨⟨(R u43 Z493 43),Z4010,(R u43 Z493 43),(R u43 Z493 43)⟩,(R u57 Z1232 57),Z1886,Z2820⟩,⟨⟨(R u70 Z668 70),Z4137,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1389,(R Z2063 u112 112),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z894 u114 114),(R u96 Z1518 96),(R u48 Z2392 48),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3586,(R u65 Z26 65),(R u65 Z26 65)⟩,Z933,(R u96 Z1564 96),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3944,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1103 70),(R u43 Z1760 43),Z2732⟩,⟨⟨Z560,Z4039,Z560,Z560⟩,Z1281,(R u70 Z1941 70),Z2847⟩,⟨(R u71 Z721 71),(R u96 Z1418 96),(R (R (R Z2297 u41 41) u61 61) u173 173),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3689,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z978,(R u128 (R u96 Z1617 96) 128),(R u50 Z2548 50)⟩,⟨⟨(R u65 Z409 65),Z3970,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1150 71),Z1827,Z2762⟩,⟨⟨Z609,Z4062,Z609,Z609⟩,Z1321,(R u7 Z1976 7),(R u128 Z2890 128)⟩,⟨Z792,Z1462,Z2329,Z3321⟩⟩,⟨⟨⟨Z190,Z3898,Z190,Z190⟩,Z1004,(R u1 Z1650 1),Z2626⟩,⟨⟨Z453,Z3988,Z453,Z453⟩,(R u96 Z1200 96),Z1849,(R Z2802 u114 114)⟩,⟨⟨(R u6 Z638 6),Z4088,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1370 u123 123),(R u48 Z2019 48),(R u121 Z2976 121)⟩,⟨(R u50 Z849 50),Z1500,(R (R Z2376 u106 106) u112 112),Z3386⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3922,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1057,(R u50 (R u42 Z1701 42) 50),Z2682⟩,⟨⟨Z506,Z4014,Z506,Z506⟩,(R u121 Z1249 121),Z1895,Z2829⟩,⟨⟨(R u70 Z677 70),Z4154,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1396 u32 32),(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z898,(R u96 Z1523 96),Z2396,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3610,(R u65 Z33 65),(R u65 Z33 65)⟩,Z942,(R u96 Z1569 96),(R u57 Z2499 57)⟩,⟨⟨Z368,Z3948,Z368,Z368⟩,(R u7 Z1118 7),Z1775,Z2745⟩,⟨⟨Z574,Z4045,Z574,Z574⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1949 70),Z2856⟩,⟨(R u71 Z729 71),Z1428,(R (R (R Z2302 u41 41) u61 61) u173 173),(R u128 Z3295 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3811,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z984,(R u128 (R u96 Z1623 96) 128),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z421,Z3974,Z421,Z421⟩,(R u71 Z1156 71),Z1831,Z2767⟩,⟨⟨Z616,Z4071,Z616,Z616⟩,Z1334,(R u71 Z1991 71),(R u128 Z2903 128)⟩,⟨(R Z814 u145 145),(R Z1476 u125 125),(R u42 Z2334 42),Z3351⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3903,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1032,(R (R Z1661 u41 41) u161 161),Z2636⟩,⟨⟨Z474,Z3998,Z474,Z474⟩,Z1212,(R Z1874 u5 5),Z2807⟩,⟨⟨(R u6 Z647 6),Z4108,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1374 u123 123),(R u48 Z2028 48),(R u128 Z3089 128)⟩,⟨(R u50 Z858 50),(R u96 Z1509 96),Z2382,Z3413⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3930,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1071 6),(R u50 (R u42 Z1710 42) 50),Z2692⟩,⟨⟨(R Z526 u107 107),Z4018,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u121 Z1257 121),(R u6 Z1912 6),Z2834⟩,⟨⟨(R u7 Z691 7),Z4158,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1405,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3204⟩,⟨Z907,Z1545,Z2424,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3644,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z950,Z1575,(R u57 Z2506 57)⟩,⟨⟨(R u1 Z379 1),Z3952,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1127 7),(R Z1798 u107 107),(R Z2751 u125 125)⟩,⟨⟨Z578,Z4049,Z578,Z578⟩,Z1303,Z1958,Z2863⟩,⟨Z739,(R (R Z1450 u61 61) u157 157),Z2315,(R u128 (R u96 Z3303 96) 128)⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,Z990,(R u128 (R u96 Z1629 96) 128),Z2606⟩,⟨⟨(R u42 Z431 42),Z3978,(R u42 Z431 42),(R u42 Z431 42)⟩,Z1176,Z1836,Z2777⟩,⟨⟨Z625,Z4075,Z625,Z625⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z1999 71),(R u121 Z2932 121)⟩,⟨(R u65 Z830 65),(R Z1480 u125 125),(R u48 (R u42 Z2341 42) 48),Z3373⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3907,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1039,(R u65 Z1679 65),Z2643⟩,⟨⟨(R u43 Z481 43),Z4006,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u57 Z1225 57),Z1880,Z2813⟩,⟨⟨(R u6 Z653 6),Z4112,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1379,Z2049,(R Z3102 u123 123)⟩,⟨Z872,Z1513,(R u48 (R u43 Z2387 43) 48),Z3425⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3934,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1077 6),(R (R Z1744 u106 106) u114 114),(R Z2697 u114 114)⟩,⟨⟨Z538,Z4027,Z538,Z538⟩,Z1263,(R u6 Z1920 6),Z2838⟩,⟨⟨(R u7 Z700 7),Z4162,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1409,(R (R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59) u171 171),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z919,Z1550,(R (R Z2433 u107 107) u112 112),Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3550,(R u65 Z22 65),(R u65 Z22 65)⟩,Z928,(R u96 Z1561 96),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3940,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1095 70),(R u43 Z1751 43),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z556,Z4032,Z556,Z556⟩,Z1275,(R u70 Z1935 70),Z2844⟩,⟨⟨(R u71 Z714 71),Z4167,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1414 96),(R (R (R Z2272 u106 106) u107 107) u112 112),(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3665,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R Z975 u52 52) u148 148),(R u96 Z1614 96),(R u121 Z2532 121)⟩,⟨⟨(R u65 Z402 65),Z3967,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1144 71),(R (R (R Z1823 u44 44) u52 52) u164 164),(R u50 Z2758 50)⟩,⟨⟨Z599,Z4059,Z599,Z599⟩,Z1318,(R u7 Z1971 7),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u96 Z771 96),Z1457,(R Z2326 u125 125),Z3318⟩⟩,⟨⟨⟨Z187,Z3868,Z187,Z187⟩,Z1001,Z1640,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z442,Z3984,Z442,Z442⟩,(R u96 Z1194 96),Z1846,Z2788⟩,⟨⟨(R Z632 u69 69),Z4085,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1360,Z2005,(R u121 Z2944 121)⟩,⟨Z840,Z1490,(R u42 Z2348 42),Z3382⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3912,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1051 u69 69),(R u50 Z1696 50),Z2679⟩,⟨⟨Z495,Z4011,Z495,Z495⟩,(R u57 Z1234 57),Z1889,Z2821⟩,⟨⟨(R u70 Z670 70),Z4138,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1390,(R u121 Z2107 121),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z895 u114 114),(R u96 Z1519 96),(R u43 Z2393 43),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3598,(R u65 Z27 65),(R u65 Z27 65)⟩,Z935,(R u96 Z1565 96),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3945,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1105,(R u43 Z1763 43),Z2733⟩,⟨⟨Z564,Z4042,Z564,Z564⟩,Z1283,(R u70 Z1944 70),Z2849⟩,⟨(R u71 Z723 71),(R u96 Z1419 96),(R (R (R Z2299 u41 41) u61 61) u173 173),(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3690,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z979,(R u128 (R u96 Z1620 96) 128),(R u50 Z2551 50)⟩,⟨⟨(R u65 Z411 65),Z3971,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1152 71),Z1828,(R u50 Z2764 50)⟩,⟨⟨Z610,Z4063,Z610,Z610⟩,Z1322,(R u7 Z1977 7),(R u128 Z2896 128)⟩,⟨(R u1 Z795 1),Z1466,(R u48 (R u42 Z2330 42) 48),Z3323⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3900,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1013,(R u1 Z1653 1),Z2627⟩,⟨⟨Z459,Z3991,Z459,Z459⟩,Z1202,Z1850,(R Z2804 u114 114)⟩,⟨⟨(R u6 Z641 6),Z4089,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1371 u123 123),(R u48 Z2022 48),(R u121 Z2979 121)⟩,⟨(R u50 Z852 50),(R Z1502 u32 32),(R (R Z2377 u106 106) u112 112),Z3388⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3927,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1063 6),(R u42 Z1704 42),Z2683⟩,⟨⟨Z512,Z4015,Z512,Z512⟩,(R u121 Z1251 121),(R Z1900 u69 69),Z2830⟩,⟨⟨(R u70 Z679 70),Z4155,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1402 96),(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170),(R u128 Z3195 128)⟩,⟨Z902,Z1525,(R u43 Z2399 43),Z3472⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3611,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z945,(R u96 Z1570 96),(R u57 Z2502 57)⟩,⟨⟨(R u1 Z370 1),Z3949,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1120 7),Z1778,(R Z2747 u125 125)⟩,⟨⟨Z575,Z4046,Z575,Z575⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1950 70),Z2857⟩,⟨(R u71 Z730 71),Z1429,Z2307,(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3817,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z986,(R u128 (R u96 Z1626 96) 128),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z424,Z3975,Z424,Z424⟩,Z1158,Z1832,Z2768⟩,⟨⟨Z618,Z4072,Z618,Z618⟩,Z1336,(R u71 Z1993 71),Z2908⟩,⟨(R u65 Z821 65),(R Z1477 u125 125),(R u42 Z2335 42),Z3352⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3904,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1034,(R u65 Z1670 65),Z2639⟩,⟨⟨Z477,Z4003,Z477,Z477⟩,Z1216,(R Z1875 u5 5),Z2808⟩,⟨⟨(R u6 Z648 6),Z4109,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1375,Z2034,(R u128 Z3095 128)⟩,⟨(R u50 Z860 50),(R u96 Z1510 96),(R u48 (R u43 Z2383 43) 48),Z3415⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3931,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1073 6),Z1720,Z2693⟩,⟨⟨Z527,Z4020,Z527,Z527⟩,(R u121 Z1258 121),(R u6 Z1914 6),Z2835⟩,⟨⟨(R u7 Z694 7),Z4159,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1406 96),(R u43 Z2188 43),(R Z3209 u125 125)⟩,⟨Z911,Z1546,(R (R Z2429 u107 107) u112 112),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3645,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z951,Z1576,(R u121 Z2525 121)⟩,⟨⟨(R u1 Z382 1),Z3955,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1129 7),Z1799,(R Z2752 u125 125)⟩,⟨⟨Z579,Z4051,Z579,Z579⟩,Z1312,(R u7 Z1962 7),Z2875⟩,⟨(R u48 Z746 48),(R (R Z1451 u61 61) u157 157),Z2317,(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨⟨Z161,Z3824,Z161,Z161⟩,Z993,(R u128 (R u96 Z1631 96) 128),Z2613⟩,⟨⟨Z433,Z3980,Z433,Z433⟩,(R Z1184 u32 32),Z1837,Z2781⟩,⟨⟨(R Z627 u69 69),Z4076,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z2000 71),(R u121 Z2933 121)⟩,⟨(R u65 Z832 65),Z1481,(R u48 (R u42 Z2342 42) 48),Z3375⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3908,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1041,(R u65 Z1681 65),(R Z2644 u123 123)⟩,⟨⟨(R u43 Z484 43),Z4007,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u57 Z1226 57),Z1881,Z2814⟩,⟨⟨(R u70 Z661 70),Z4134,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1383,(R Z2059 u112 112),Z3158⟩,⟨Z873,Z1514,(R u48 (R u43 Z2388 43) 48),Z3427⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3935,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1086 70),(R (R Z1745 u106 106) u114 114),(R Z2699 u114 114)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4028,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1269,(R u6 Z1921 6),Z2839⟩,⟨⟨(R u7 Z701 7),Z4163,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1410,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z921,Z1552,(R u48 Z2437 48),Z3519⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
