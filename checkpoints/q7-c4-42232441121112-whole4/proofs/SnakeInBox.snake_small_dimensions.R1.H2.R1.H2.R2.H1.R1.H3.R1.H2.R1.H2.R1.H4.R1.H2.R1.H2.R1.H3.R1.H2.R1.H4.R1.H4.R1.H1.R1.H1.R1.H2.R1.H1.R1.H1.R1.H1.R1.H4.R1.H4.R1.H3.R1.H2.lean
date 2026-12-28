import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2468324 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 123157516910646) (lf 548899) (lf 548899)) (lf 8560118009301034107016) (lf 6241755205) (lf 141303419347177)) (node (lf 1695879) (lf 16174686381) (lf 1630359) (lf 3195139)) (node (lf 50031738740763) (lf 68723570860061) (lf 53332488618016) (lf 139269)) (node (lf 3422855203) (lf 111063963566275) (lf 1941613) (lf 10200743953))) (node (node (node (lf 565253) (lf 119860189937736) (lf 565253) (lf 565253)) (lf 1417261) (lf 7449747535) (lf 2072825)) (node (lf 3422724115) (lf 34638307581975) (lf 121510733373595) (lf 3293455)) (node (lf 1946378261) (lf 16980091037) (lf 6913024067) (lf 14630469637)) (node (lf 774711505958748292) (lf 56629748359235) (lf 132507057873069) (lf 15435874321))) (node (node (node (lf 79790579942186610048679940) (lf 128657893703776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906218149) (lf 53331750395977) (lf 68726725247036)) (node (lf 30238650343447) (lf 66524279021593) (lf 68725987057693) (lf 3211569)) (node (lf 14832345237) (lf 17114325151) (lf 130857454854342) (lf 139271)) (node (lf 127005338443943) (lf 43985364631560) (lf 69826438324271) (lf 119856968712216))) (node (node (node (lf 1679517) (lf 139654083887216) (lf 1679517) (lf 1679517)) (lf 12819226791) (lf 8855446076609906933904) (lf 17249067261)) (node (lf 252215324504653832) (lf 33539064487963) (lf 1843407) (lf 3342667)) (node (lf 12819095703) (lf 17248526513) (lf 1117024664621465768) (lf 14630469639)) (node (lf 252227970163572744) (lf 58829979607107) (lf 140203773485231) (lf 138549740404776)))) (node (node (node (node (lf 1597573) (lf 136351656640566) (lf 1597573) (lf 1597573)) (lf 102816082665643) (lf 13758980293) (lf 141303419314385)) (node (lf 927837191354318982) (lf 3691405347) (lf 16711885001) (lf 3326211)) (node (lf 102815008792731) (lf 12685107381) (lf 15101304993) (lf 10200743941)) (node (lf 11208532131) (lf 5167947843) (lf 7315742797) (lf 1474577))) (node (node (node (lf 1613957) (lf 131954818023496) (lf 1613957) (lf 1613957)) (lf 4094042157) (lf 14027448519) (lf 2039929)) (node (lf 10403094675) (lf 279253966913847318) (lf 6510321755) (lf 3227927)) (node (lf 4093911069) (lf 69823216705567) (lf 7315431461) (lf 15435874309)) (node (lf 56627600613411) (lf 13490512067) (lf 139104396091565) (lf 16107044881))) (node (node (node (lf 7379454313395251101828) (lf 139653010145376) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228259887) (lf 101553901283135817486237712) (lf 16980484285)) (node (lf 87421443301523) (lf 101717107974297) (lf 139103322218715) (lf 3178809)) (node (lf 4228128799) (lf 140200551833759) (lf 130857387475110) (lf 10200743943)) (node (lf 127005875298467) (lf 128107132035269) (lf 110621361578709332567638062) (lf 131951596797976))) (node (node (lf 385041) (lf 1450033) (lf 6107586627) (lf 17249067233)) (node (lf 84122774184073) (lf 279256166205636634) (lf 17114603679) (lf 3318163)) (node (lf 53328528793625) (lf 1153025970829459632) (lf 61030211084363) (lf 15435874311)) (node (lf 128104984289447) (lf 129207314784459) (lf 9372026984762366017710) (lf 13423247432)))) (node (node (node (node (lf 1335443) (lf 119859250413626) (lf 1335443) (lf 1335443)) (lf 129205167038635) (lf 15906513101) (lf 8892402629997261095088)) (node (lf 401425) (lf 11289668611578869858322) (lf 1794139) (lf 3195149)) (node (lf 102815008776339) (lf 103916399665325) (lf 123709890961617) (lf 1474565)) (node (lf 1351717) (lf 598085) (lf 7584194605) (lf 12482723857))) (node (node (node (lf 319495) (lf 123159932829786) (lf 319495) (lf 319495)) (lf 7315365933) (lf 1695947) (lf 141303956185273)) (node (lf 1677893651) (lf 104465954168998) (lf 8389369947) (lf 3178785)) (node (lf 6241624093) (lf 12819325111) (lf 59380205125668) (lf 16107044869)) (node (lf 56628540137507) (lf 15503794375) (lf 1135039063399170220) (lf 16912621692))) (node (node (node (lf 237573) (lf 138553901154406) (lf 237573) (lf 237573)) (lf 7449600047) (lf 132506252353743) (lf 1040494)) (node (lf 12282175639) (lf 12416622761) (lf 139103322218701) (lf 3277119)) (node (lf 279240771163602966) (lf 12819308721) (lf 136904835915977) (lf 1474567)) (node (lf 8486322021408760414342) (lf 7969930299079227113608) (lf 132507192090799) (lf 100066832859176))) (node (node (lf 647199) (lf 11216124826914660876304) (lf 6241689621) (lf 17249050849)) (node (lf 88520954912905) (lf 105015911211163) (lf 17114554575) (lf 3342703)) (node (lf 123705863954589) (lf 1153024871049330848) (lf 131407546245323) (lf 16107044871)) (node (lf 128104984289445) (lf 981897982156300482) (lf 1974385) (lf 15704948842)))) (node (node (node (node (lf 1089541) (lf 131953878499386) (lf 1089541) (lf 1089541)) (lf 129205167022243) (lf 8707854109071898132676) (lf 811091)) (node (lf 1450129) (lf 12148056213) (lf 414381199000682522) (lf 3162383)) (node (lf 837756402579759250) (lf 12685058221) (lf 876643) (lf 12482723845)) (node (lf 10773096719422698307588) (lf 109964384813188) (lf 8389500973) (lf 14630469649))) (node (node (node (lf 1368199) (lf 136354072559706) (lf 1368199) (lf 1368199)) (lf 11879686309) (lf 1958095) (lf 68726792364093)) (node (lf 99516071190675) (lf 104465886920854) (lf 6510321741) (lf 3211559)) (node (lf 14832345243) (lf 12819292335) (lf 60480052543526) (lf 16912449541)) (node (lf 96218610196643) (lf 8486430125394151096454) (lf 69826572574799) (lf 12080840728))) (node (node (node (lf 1679505) (lf 138554169589866) (lf 1679505) (lf 1679505)) (lf 16040468655) (lf 132506252353737) (lf 17249067247)) (node (lf 6715326495144419672198) (lf 1531963) (lf 1135030266232406172) (lf 3227975)) (node (lf 1319071) (lf 17248542881) (lf 136905372803241) (lf 12482723847)) (node (lf 2066251531580122365960) (lf 8560262142083443753096) (lf 140203907735727) (lf 126455112319016))) (node (node (lf 1433745) (lf 132503030849705) (lf 50583038361620) (lf 17248952545)) (node (lf 7969822190145161576584) (lf 103366643761306) (lf 1144037465285836958) (lf 57349)) (node (lf 15100813469) (lf 5570650179) (lf 130857723322538) (lf 16912449543)) (node (lf 8560118009301034123428) (lf 6241755211) (lf 62129789599792) (lf 17047126142))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126456051843126) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1400875) (lf 7315497029) (lf 132507057856721)) (node (lf 1433759) (lf 16174686377) (lf 14497136790) (lf 3219847)) (node (lf 50031738707987) (lf 1423171021246398492) (lf 6510215200) (lf 1187845)) (node (lf 2886000675) (lf 1613893) (lf 7584194667) (lf 10201735192))) (node (node (node (lf 1122437) (lf 123158724870216) (lf 1122437) (lf 1122437)) (lf 3020251173) (lf 7449731147) (lf 2039989)) (node (lf 1812127763) (lf 279253966913945638) (lf 14698504347) (lf 3227925)) (node (lf 4093878299) (lf 1564735) (lf 6913024035) (lf 14630821978)) (node (lf 810742502000967812) (lf 56630151028807) (lf 139104127639757) (lf 15436226662))) (node (node (node (lf 110512261243017) (lf 131956428636256) (lf 110512261243017) (lf 110512261243017)) (lf 15906349229) (lf 62128917192781) (lf 17249050861)) (node (lf 30238650327059) (lf 1405154423445192728) (lf 8389369933) (lf 3260721)) (node (lf 14832607389) (lf 140200551866551) (lf 130857454854310) (lf 1187847)) (node (lf 127005875314855) (lf 43985364615176) (lf 69826438291535) (lf 123155503644696))) (node (node (node (lf 1679533) (lf 138555109113976) (lf 1679533) (lf 1679533)) (lf 16040452263) (lf 745555) (lf 141304358969585)) (node (lf 252219172996694024) (lf 34638576115755) (lf 2089185) (lf 3178833)) (node (lf 1302679) (lf 17248493745) (lf 1117020816129196200) (lf 14630838362)) (node (lf 97318121824421) (lf 12175328513094859710530) (lf 140203773452495) (lf 139649252048936)))) (node (node (node (node (lf 1204359) (lf 138550679928886) (lf 1204359) (lf 1204359)) (lf 129204361732267) (lf 15906480331) (lf 141303419314353)) (node (lf 1187857) (lf 3691405331) (lf 14564270233) (lf 3227913)) (node (lf 120407194837147) (lf 12685107373) (lf 15101272225) (lf 10201636888)) (node (lf 11476967587) (lf 565315) (lf 7315742765) (lf 1474705))) (node (node (node (lf 1105927) (lf 136352864600136) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 1712335) (lf 17249018089)) (node (lf 10403111059) (lf 279253416822489110) (lf 68725987057755) (lf 3277079)) (node (lf 6241394717) (lf 69823216672815) (lf 7248560196) (lf 15436128358)) (node (lf 30239724216359) (lf 127007083520195) (lf 1135039063399416012) (lf 16107315312))) (node (node (node (lf 237585) (lf 128658296356966) (lf 237585) (lf 237585)) (lf 7449485359) (lf 101553901350691461298487312) (lf 16980353213)) (node (lf 10268893331) (lf 12416639145) (lf 123709890977949) (lf 3178813)) (node (lf 2080595991) (lf 9371806279240076607646) (lf 136905372803303) (lf 10201653272)) (node (lf 127005875364007) (lf 128107668906181) (lf 132507192090855) (lf 138548666662936))) (node (node (lf 647185) (lf 62125695672361) (lf 6241804357) (lf 17249050873)) (node (lf 101715094462613) (lf 270248416591036442) (lf 1794255) (lf 3195245)) (node (lf 53328528777241) (lf 1153025970829459616) (lf 495455339820105802) (lf 15436144742)) (node (lf 128105521160359) (lf 129206509461699) (lf 8855513644349823500462) (lf 14631207002)))) (node (node (node (node (lf 1597587) (lf 123157785346106) (lf 1597587) (lf 1597587)) (lf 102816082649251) (lf 14832738501) (lf 9445818464107209818288)) (node (lf 663569) (lf 12416622757) (lf 50583642456138) (lf 3244301)) (node (lf 120407194820755) (lf 103916399665309) (lf 123709890896033) (lf 1474693)) (node (lf 24741763391523) (lf 630853) (lf 68727060930637) (lf 12483436602))) (node (node (node (lf 581639) (lf 126458467762266) (lf 581639) (lf 581639)) (lf 11879686315) (lf 16040714443) (lf 136904835801273)) (node (lf 1946361877) (lf 104465954168982) (lf 6241869853) (lf 3277089)) (node (lf 10805813403) (lf 12819325103) (lf 7248314404) (lf 16107217008)) (node (lf 56628540203047) (lf 127007486173379) (lf 1957999) (lf 17046683665))) (node (node (node (lf 9887797121271134814212) (lf 139653412798566) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879702699) (lf 123709085556937) (lf 8523726910)) (node (lf 10671546515) (lf 12416622745) (lf 139103322218653) (lf 3350935)) (node (lf 10805829787) (lf 17248542905) (lf 136904835915945) (lf 1474695)) (node (lf 8486322024707362447494) (lf 8560226109437932765320) (lf 140203907735783) (lf 102265856147496))) (node (node (lf 647215) (lf 11879702701) (lf 6174687300) (lf 141303956250849)) (node (lf 6789122479188201341064) (lf 104466222637226) (lf 17114554527) (lf 3252619)) (node (lf 10805829785) (lf 4765294659) (lf 131407546245291) (lf 16107233392)) (node (lf 128105521225897) (lf 1053955576194228418) (lf 62129856946257) (lf 16107602032)))) (node (node (node (node (lf 73733) (lf 136351925076026) (lf 73733) (lf 73733)) (lf 837765199746654370) (lf 1695823) (lf 811059)) (node (lf 1712273) (lf 846777897163456660) (lf 50033282596890) (lf 3211535)) (node (lf 981871590655615122) (lf 12685058205) (lf 811075) (lf 12483338298)) (node (lf 99517145063587) (lf 112163408068740) (lf 110016824881924623630434348) (lf 14630920282))) (node (node (node (lf 1630343) (lf 138553095848026) (lf 1630343) (lf 1630343)) (lf 12685025453) (lf 1712209) (lf 8389492828)) (node (lf 99516339658901) (lf 1515577) (lf 8389402717) (lf 3227943)) (node (lf 12684894365) (lf 12819292319) (lf 56631426072614) (lf 16912523388)) (node (lf 100616656707747) (lf 1646665) (lf 69826572574767) (lf 100065759117336))) (node (node (node (lf 1417349) (lf 139653681234026) (lf 1417349) (lf 1417349)) (lf 11745452199) (lf 8265082710607389065360) (lf 17114718399)) (node (lf 1253401) (lf 34638710399027) (lf 1843419) (lf 3260743)) (node (lf 10671579287) (lf 12685090993) (lf 132506789159081) (lf 12483354682)) (node (lf 252227970163589156) (lf 1663051) (lf 140203773485287) (lf 128654135607336))) (node (node (lf 1695889) (lf 16174686383) (lf 6174572564) (lf 9482770506747171700960)) (node (lf 7969822190145161560200) (lf 104466155389082) (lf 1843297) (lf 1105925)) (node (lf 15100813465) (lf 13356277955) (lf 1071986469458493610) (lf 16912539772)) (node (lf 8560081976655523119240) (lf 7315497035) (lf 62129655382064) (lf 102266795671606))))) (node (node (node (node (node (lf 1204357) (lf 128655075131446) (lf 1204357) (lf 1204357)) (lf 58827831877675) (lf 7315628109) (lf 132507057856689)) (node (lf 1695903) (lf 8855234388183685070992) (lf 15101272265) (lf 3227907)) (node (lf 10404224882845128286226) (lf 1423205656064114732) (lf 53332488618016) (lf 1089553)) (node (lf 3422904355) (lf 4899512387) (lf 68727060930667) (lf 11274616849))) (node (node (node (lf 1220741) (lf 126457259802696) (lf 1220741) (lf 1220741)) (lf 7315234859) (lf 7449731143) (lf 2072757)) (node (lf 3422773267) (lf 279253966913945622) (lf 120960977551514) (lf 3277077)) (node (lf 6241361947) (lf 69823216705591) (lf 7181459491) (lf 15033171973)) (node (lf 810742502202318980) (lf 12027628456416746422278) (lf 139104127639725) (lf 15704342545))) (node (node (node (lf 6198790635083801870468) (lf 136354475212896) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8707709976289488486564) (lf 62128917192777) (lf 141304224653533)) (node (lf 10256524826167014998022) (lf 12416639157) (lf 8389369885) (lf 3309873)) (node (lf 8117414157133615939732) (lf 140200551866543) (lf 127558852591782) (lf 1105937)) (node (lf 100617059360931) (lf 128106595147973) (lf 69826438291503) (lf 126454038577176))) (node (node (node (lf 918828892453732484) (lf 139654620758136) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040583343) (lf 680003) (lf 17249067257)) (node (lf 252219172996677640) (lf 34638576115739) (lf 1843359) (lf 3211601)) (node (lf 1564831) (lf 17248428193) (lf 1117024664621220008) (lf 15033171975)) (node (lf 101716168335525) (lf 129206509478091) (lf 140203773452463) (lf 12215287862)))) (node (node (node (node (lf 1335431) (lf 139650191573046) (lf 1335431) (lf 1335431)) (lf 102815948431523) (lf 14027432133) (lf 9445818464107210014928)) (node (lf 139273) (lf 3959840803) (lf 123709622395033) (lf 3293449)) (node (lf 102814874558611) (lf 12685107357) (lf 15101206689) (lf 11274616837)) (node (lf 11476983971) (lf 5167980613) (lf 8389533805) (lf 12214255633))) (node (node (node (lf 73735) (lf 138551887888456) (lf 73735) (lf 73735)) (lf 4094009381) (lf 16040730831) (lf 17249018041)) (node (lf 84672462880915) (lf 101717107859607) (lf 53332555816989) (lf 3195163)) (node (lf 4093878293) (lf 69823216672799) (lf 7248560164) (lf 15704342533)) (node (lf 56628003282983) (lf 13893181639) (lf 1135039063399415980) (lf 16643981329))) (node (node (node (lf 368657) (lf 131956831289446) (lf 368657) (lf 368657)) (lf 4228243495) (lf 114912858317001) (lf 1153060608667254972)) (node (lf 100615985504407) (lf 12416639129) (lf 139103053766861) (lf 3277117)) (node (lf 4228112411) (lf 12819341497) (lf 132506789404873) (lf 11274616839)) (node (lf 6715398561535624495238) (lf 128106595131529) (lf 140203907735787) (lf 139648178307096))) (node (node (lf 253959) (lf 11215841098488869093392) (lf 6241804309) (lf 141304224686305)) (node (lf 88520954929289) (lf 279255615845777434) (lf 2089179) (lf 3285391)) (node (lf 10625473221738958618640) (lf 1153025970829394080) (lf 495455339820105770) (lf 15704342535)) (node (lf 128104447402121) (lf 129207314800843) (lf 9372026984762365821102) (lf 15033860192)))) (node (node (node (node (lf 1597603) (lf 126456320278586) (lf 1597603) (lf 1597603)) (lf 129204361715875) (lf 15906480325) (lf 9445818464106941382832)) (node (lf 1187977) (lf 103915996881045) (lf 50583642456090) (lf 3260685)) (node (lf 120409073901723) (lf 139100906021037) (lf 9445746396616225063072) (lf 12214255621)) (node (lf 2751766563) (lf 112713432342723) (lf 68727060930605) (lf 13422362641))) (node (node (node (lf 1122439) (lf 128657491050586) (lf 1122439) (lf 1122439)) (lf 11611234469) (lf 1695943) (lf 1153058409375531192)) (node (lf 10182728842672787832836) (lf 101167352037526) (lf 68725718605901) (lf 3195173)) (node (lf 10537361557) (lf 12819325087) (lf 1892455) (lf 16643981317)) (node (lf 88859811084653856798556166) (lf 15503777987) (lf 69826572574827) (lf 17046839422))) (node (node (node (lf 1286289) (lf 131957099724906) (lf 1286289) (lf 1286289)) (lf 11879702695) (lf 132505178579145) (lf 1040446)) (node (lf 12282159251) (lf 12416524441) (lf 1008927827197264028) (lf 3162439)) (node (lf 10805829783) (lf 12819243169) (lf 128108608430249) (lf 12214255623)) (node (lf 8486322024707295297670) (lf 8560262138234951729288) (lf 132507192058063) (lf 119858042454056))) (node (node (lf 9961593105864873607174) (lf 132503030849709) (lf 6174687252) (lf 17249018097)) (node (lf 7969822190145161576596) (lf 104466222637210) (lf 2089167) (lf 3187075)) (node (lf 15100813471) (lf 5033730115) (lf 130307900137643) (lf 16643981319)) (node (lf 128104984289417) (lf 1053962173398221003) (lf 62129789829200) (lf 16644472952)))) (node (node (node (node (lf 172037) (lf 138550948364346) (lf 172037) (lf 172037)) (lf 1053937981860438178) (lf 5436465227) (lf 679987)) (node (lf 1543675923) (lf 1499191) (lf 14832853195) (lf 3244303)) (node (lf 981886983952629915) (lf 16980091061) (lf 811043) (lf 13422362629)) (node (lf 99517413499043) (lf 112163609419908) (lf 139104396091627) (lf 15033171985))) (node (node (node (lf 1122313) (lf 139652607492186) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 53331750412361) (lf 8389492796)) (node (lf 702645114753925252) (lf 66524279136297) (lf 6510321693) (lf 3309863)) (node (lf 14832378013) (lf 17114325175) (lf 60480052314150) (lf 17046683653)) (node (lf 127004935774371) (lf 43985364631620) (lf 69826438324327) (lf 102264782405656))) (node (node (node (lf 1679493) (lf 136355548954736) (lf 1679493) (lf 1679493)) (lf 12819226795) (lf 8855378520966094717072) (lf 140754603065534)) (node (lf 18143619751945) (lf 34638710399019) (lf 15101288655) (lf 3195211)) (node (lf 12819095707) (lf 12685090977) (lf 136904835670185) (lf 13422362631)) (node (lf 252224121671548936) (lf 58829979623499) (lf 131407411994831) (lf 131952670539816))) (node (node (lf 1302663) (lf 11879686313) (lf 1777815) (lf 3162371)) (node (lf 1269787) (lf 1548349) (lf 6510313552) (lf 1089543)) (node (lf 8264866511433774596240) (lf 13624713411) (lf 129758144315562) (lf 17046683655)) (node (lf 8560118005452542083208) (lf 6241787981) (lf 132507192107241) (lf 109963377180726))))) (node (node (node (node (node (lf 1335429) (lf 131953610063926) (lf 1335429) (lf 1335429)) (lf 58827831894059) (lf 14027432139) (lf 141303419347153)) (node (lf 1695919) (lf 3959873587) (lf 15101272217) (lf 3260675)) (node (lf 10404368998033204142098) (lf 1423205656064000028) (lf 17248821469) (lf 1187973)) (node (lf 3615787041520735256611) (lf 4899512387) (lf 8389501035) (lf 11275477032))) (node (node (node (lf 1351813) (lf 128656283091016) (lf 1351813) (lf 1351813)) (lf 3288703013) (lf 14027448523) (lf 16913465524)) (node (lf 10134659219) (lf 252231819058266134) (lf 1810525) (lf 3211543)) (node (lf 2214830101) (lf 69823216705583) (lf 7315677253) (lf 15033475168)) (node (lf 1368103) (lf 12027736546106338197510) (lf 139104396091597) (lf 15704662122))) (node (node (node (lf 7379382255801213173892) (lf 138553498501216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1433647) (lf 101553310987325458780586000) (lf 16980484317)) (node (lf 10256632915856606773254) (lf 101717107974313) (lf 123709890977997) (lf 3277107)) (node (lf 1302559) (lf 140200551833775) (lf 1071984270166769830) (lf 1187975)) (node (lf 127005338427555) (lf 128106595147913) (lf 110620845065368920025317422) (lf 128653061865496))) (node (node (node (lf 253969) (lf 139654889193596) (lf 253969) (lf 253969)) (lf 8781505959783715651750) (lf 679955) (lf 17249067249)) (node (lf 88520954929301) (lf 279256166205636650) (lf 17114603727) (lf 3342673)) (node (lf 1318945) (lf 855787295642878112) (lf 1925227) (lf 15033491552)) (node (lf 128104447402149) (lf 129206375243971) (lf 9372026984762366017742) (lf 12483723322)))) (node (node (node (node (lf 1597575) (lf 109963645616186) (lf 1597575) (lf 1597575)) (lf 129204227498147) (lf 14832771277) (lf 9445818464107210014896)) (node (lf 270353) (lf 3959840787) (lf 1117015867454455960) (lf 3178765)) (node (lf 120409073885339) (lf 16980091067) (lf 17248821409) (lf 11275378728)) (node (lf 93469629776035) (lf 5167980613) (lf 7584194637) (lf 12215001142))) (node (node (node (lf 188423) (lf 139651399532616) (lf 188423) (lf 188423)) (lf 7315234853) (lf 13893198023) (lf 16712016057)) (node (lf 1220629) (lf 105015642742935) (lf 6241869901) (lf 3244315)) (node (lf 6241361941) (lf 11732412989545260630046) (lf 6577225764) (lf 15704563818)) (node (lf 56628540153895) (lf 127007486189767) (lf 1135037413930401964) (lf 16912449553))) (node (node (node (lf 630801) (lf 136354877866086) (lf 630801) (lf 630801)) (lf 7449468967) (lf 132505178595529) (lf 2089087)) (node (lf 10671562903) (lf 16711622839) (lf 139103053766813) (lf 3309885)) (node (lf 4228112407) (lf 12819341473) (lf 132506789404841) (lf 11275395112)) (node (lf 8486285992611741450374) (lf 8560262142083443769540) (lf 132507192090831) (lf 12080971816))) (node (node (lf 647175) (lf 11216124826914795126800) (lf 5570600981) (lf 17249050865)) (node (lf 101715631349911) (lf 103916399583387) (lf 1794207) (lf 3309935)) (node (lf 10625756950164884652048) (lf 1153025970560958624) (lf 495454789460115498) (lf 15704580202)) (node (lf 97318121808009) (lf 129207314768067) (lf 9372026984762097385646) (lf 15436513382)))) (node (node (node (node (lf 873787397950718084) (lf 128655343566906) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167055019) (lf 15906611405) (lf 9445818463007429755056)) (node (lf 1319057) (lf 12685058213) (lf 50583642390554) (lf 3326221)) (node (lf 120409073868947) (lf 139100906021021) (lf 843875) (lf 12214902838)) (node (lf 3020234789) (lf 918844288368394372) (lf 8389501005) (lf 13422960712))) (node (node (node (lf 1237127) (lf 131956025983066) (lf 1237127) (lf 1237127)) (lf 15906218155) (lf 16040714439) (lf 2072701)) (node (lf 86321931657363) (lf 855785096552431766) (lf 68725718605853) (lf 3227941)) (node (lf 12684861595) (lf 17114325179) (lf 60480052543558) (lf 16644087928)) (node (lf 88859811120685952352403462) (lf 15503843527) (lf 69826572574823) (lf 92369177608216))) (node (node (node (lf 1417361) (lf 136355146301546) (lf 1417361) (lf 1417361)) (lf 12819243183) (lf 132506252353741) (lf 8523726910)) (node (lf 12282224791) (lf 9150418326558640242840) (lf 1135028616763637916) (lf 3211591)) (node (lf 12819112095) (lf 17248542897) (lf 136905372803273) (lf 12214919222)) (node (lf 1384489) (lf 8560262142083443769480) (lf 132507192058031) (lf 123156577386536))) (node (node (lf 1302673) (lf 11879702697) (lf 5503483924) (lf 17249018081)) (node (lf 7969822186296669536392) (lf 855787295844155546) (lf 2089119) (lf 3219847)) (node (lf 10805813401) (lf 5033746499) (lf 130857723322570) (lf 16644104312)) (node (lf 6789194545579406164104) (lf 1679437) (lf 62129789829168) (lf 16912908412)))) (node (node (node (node (lf 303109) (lf 139650460008506) (lf 303109) (lf 303109)) (lf 1053944578930204834) (lf 5436465223) (lf 6577340466)) (node (lf 1812111379) (lf 34638441930791) (lf 14832853147) (lf 3260687)) (node (lf 1286173) (lf 16980091053) (lf 7181492323) (lf 13422862408)) (node (lf 99517413531813) (lf 1630279) (lf 132507057873101) (lf 15033573472))) (node (node (node (lf 40134926082057) (lf 126458870415456) (lf 40134926082057) (lf 40134926082057)) (lf 12684992677) (lf 62128917192783) (lf 8389361724)) (node (lf 1237015) (lf 66524279136281) (lf 68725987057741) (lf 3178801)) (node (lf 12684861589) (lf 17114325167) (lf 128108608413863) (lf 17046741118)) (node (lf 100617059377319) (lf 40136872591368) (lf 69826438324303) (lf 109961363914776))) (node (node (node (lf 1417373) (lf 138554572243056) (lf 1417373) (lf 1417373)) (lf 16040452267) (lf 8855446076609906966672) (lf 141304359002353)) (node (lf 252219172996694036) (lf 34638710399003) (lf 15101288607) (lf 3244363)) (node (lf 1302683) (lf 12685025441) (lf 1117024664621465800) (lf 13422878792)) (node (lf 252227970163589128) (lf 58829979639883) (lf 131407411994799) (lf 136350717116456))) (node (node (lf 1433735) (lf 132503030833321) (lf 14564253847) (lf 3187075)) (node (lf 50031738724379) (lf 68723570860077) (lf 6510313504) (lf 1106053)) (node (lf 1335331) (lf 13624729795) (lf 130857655943338) (lf 17046757502)) (node (lf 8560118009301034123400) (lf 7315529805) (lf 141303419363561) (lf 119858981978166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15da434c0d10905 0x1a6c03a486b86fa 0x1a0437b869a90db 0x6cc437c00300ea) (w 0xe4441148718362 0x21d6192865290e7 0x19243bc30905e9 0x1b8a2d1c5a50b46)) (q (w 0x1a3a2d2c6990dea 0xc029867d0dea 0x19f633e800290f3 0x14c348c6830d21) (w 0x120a34dc69b10f7 0x102c032487d8916 0x21fe2bc857f0486 0xa440c4cd00c9))) (q (q (w 0x6bc15148838d02 0x221e10482f6910b 0x2222b7c5190add 0x172c2bf488984ca) (w 0x14642c1856c9117 0x10de21b8888911b 0x1a0c340851b0005 0x223e231861e9113)) (q (w 0x14ba448c5170a59 0x107c1e148938722 0x189439c4895877e 0x8400d8894912f) (w 0x22662318476912b 0x1b6244dc51f0c3d 0xec42a246d98de6 0x11dc30c852e913b)))) (q (q (q (w 0x1aee37986ba913f 0x7c450c5170a5d 0xe8c29b48a38042 0x2296255863e8747) (w 0x192453c2c70569 0xa0c1b848a9863e 0x22b616282b29157 0x2262457c33710ed)) (q (w 0xad244cc021003a 0x174c32e48b18386 0x22d625d847a9167 0x1c3245bc1dd0e19) (w 0xa0c1b741d983b2 0x22ee18782f49173 0x1ab245ec58d1121 0x16a403246ad8dee))) (q (q (w 0x108621086508b53 0x16ec03a48bf8a06 0x98404448c18b72 0x23160e188a69187) (w 0x150a463c3b10a81 0xcc415948c98386 0x145c2db85389197 0x233e28b853a919b)) (q (w 0x16a2468c33d1159 0x169c30b45a98b4e 0x234e45187288b4f 0xf0a46ac5c30ca1) (w 0x163431d48d7888a 0x236e311871091b3 0xd9a46ec4450a05 0x22dc46fc2d10506))))) (q (q (q (q (w 0xa8419287190612 0x13ec33d86550646 0x3940b38637003e 0x7446d8735057e) (w 0x230245bc64f0036 0x1a6432887010df2 0x19e435887310cfe 0x1c0445b872502de)) (q (w 0xafc07280c100a2 0x6c00e88db0e6a 0x7445a40518e22 0x19a439286b18042) (w 0x1c4444b80510e7a 0x9a416881d880a3 0x1c64184836d06d6 0x6c19182a1064a))) (q (q (w 0x3940b38655003e 0x7446d8735057e 0xb4445541d98036 0x1c4402881d88543) (w 0x76616888b880a3 0x225c35884e30e49 0x14638880510e7a 0x1cf4358c3230ca9)) (q (w 0x2fc38888ad067a 0x1b42028c0510e2a 0x1d4197869f0dda 0x1b462c3872c865f) (w 0x152239ac1c90569 0x17542a04897834e 0x22d60dc81fc9157 0x227a45bc28306d1)))) (q (q (q (w 0x227e010801f003a 0x120a460c5b30ca1 0x133c44048db8762 0x2386209839a9103) (w 0xac2455c3b71155 0x71c2a148e38596 0xc8445448e58bae 0xb2c0e181fe9153)) (q (w 0xdf4204839a91cf 0x1a8437486ee91d3 0x14aa475c0750b8e 0x23be2c388ed8722) (w 0x184a478c5870c75 0xbf41b648f38b5e 0x19fc33e48f58646 0x23de19182f28cfb))) (q (q (w 0x1e7c47cc4bb0c75 0x23f6347805291f7 0x150247fc6250f15 0xcf432e49018aaa) (w 0x1a6e34d80749207 0x1a0e341838b1105 0x14aa340c6f70d01 0x241628c88838b06)) (q (w 0x22c05880b310f1 0x18f2483c7430e06 0xe4c29549098b0e 0x21e22c4c5190b12) (w 0x14ea485c46508ce 0xe3c295490d835e 0x24462de8538921f 0x235a489c4450be9)))))) (q (q (q (q (q (w 0x7242a248d78722 0x245e0e48548922b 0x194248cc66f0c25 0x16cc29b491b8b6a) (w 0x24761c884728a6f 0x18fa48fc3090695 0x6c429c492185fa 0x136c26b49238a2e)) (q (w 0x249602c805509b2 0xdb2493c0d101f1 0x25c32a8323063a 0x141c49287b50132) (w 0x111427e45078f16 0x24ae0d785389253 0x1604295492d8a2e 0x24c62db8650925f))) (q (q (w 0x1e9c32388c10aed 0x15426a849d1236 0x1ed4492850700b2 0x185432286108c8f) (w 0x14a322c09b0132 0x23b423d822f024e 0x14642c483911126 0x1a3c322854d0f2e)) (q (w 0x52403a86990cfe 0x16fc2de87a309fe 0x194432a85b304a2 0x129c3a187030116) (w 0x191233fc7a70f6a 0x17fc2bb46459182 0x184a322c6450b3a 0x264322868f9182)))) (q (q (q (w 0x1eac33f859d0136 0x1e7c26a849d0c8e 0x16402a87b50a0e 0x13b426a4507924a) (w 0x16402a850709c6 0x13562d9865c80b3 0x1582283c39f0a6d 0x145c48645378762)) (q (w 0x191e2c0863a8c8b 0x19fe3d385cd0c25 0x14aa492c4a70c7d 0xc9432a49338b1a) (w 0x24de2de8650926b 0x5b249cc5b30c25 0x1d434f86ed0d66 0x1a7634e80748d3f))) (q (q (w 0x194a49dc4631239 0xfc0ee493d8b66 0x250628b861e927f 0xef24a1c3230ca5) (w 0x251622283bd8722 0x23b24a3c2d506cd 0x252e28b89498b1a 0x13fa44bc5b3112d)) (q (w 0x145c499494d8252 0x25462c8852c929f 0xfca1a1c3430571 0x1bd434c43f386fa) (w 0x145c28c884a8d33 0x255619f865c92a7 0xd1432e49578bb2 0xe446149598bb2))))) (q (q (q (q (w 0x256e1c888209187 0xaca4aec51711d9 0x1924afc33b019a 0x18fa269c4d109a6) (w 0x238a4b0c4c1129a 0x70c15849638386 0x1b5637a86d492cb 0x16ae2d580630b59)) (q (w 0xd9a2d6c5810af1 0x4dc43f46f58612 0x14e24b3c2fb05e6 0x116430a49698a2e) (w 0xfac1c0496b8cf2 0x25be17e863c92db 0x54e0a9813302f9 0xbca4b8c4ab11b1))) (q (q (w 0x169403a49738432 0x18d24bac4490b4b 0x12ac31d44898912 0x25de0c682f28c6b) (w 0x68a4bcc58d12dd 0x85c179497b8316 0x14c34886c092fb 0x1a04001469184da)) (q (w 0x24061d889008d03 0x25fe30784110c29 0x14aa4c0c3090c4d 0xa7c46649838c32) (w 0xcb432a49858ca6 0x94412782a2930f 0x262e4b783689313 0x1d24c6c2370439)))) (q (q (q (w 0x84417946998d32 0x167c2d08064931f 0x264e0af82f49323 0x3ea4cac13306d5) (w 0x12141e749978086 0x17742bb49998762 0x10b430b499b87da 0x5dc1b8499d8c1e)) (q (w 0x26861db8548933f 0x3e24d1c44d07a1 0xa447449a58086 0xfce20483f291d3) (w 0x6820a9c09702a5 0x9c0d141a1804e 0xe76014839c8347 0xe6a1cbc029072d))) (q (q (w 0xe40e7439b8052 0x75601c81d4839f 0x6920e8c03903a1 0xe40e641a5804e) (w 0x74e01c81d2839b 0x10da06cc03701b1 0x25c0be44378076 0x11e01a804682fb)) (q (w 0xa12022c0350089 0x9405e42858132 0x117604d845c817b 0x116a22fc09b08bd) (w 0xd4024445b8136 0x1260148398806b 0x11821ccc03b0771 0xa447043b98136))))))) (q (q (q (q (q (q (w 0x238611a897a88c3 0x112205ac01d0169 0x24c22544498126 0x10600d80408897) (w 0xe9a223c093088d 0xcc1d243a78066 0x6de01881b6874b 0x31a0dac0310369)) (q (w 0x7c0cc40c7805e 0x9b6048826c8333 0x5b20b7c08f02dd 0x244138416d811e) (w 0x9be048826e84e3 0x257a062c02f0189 0xc4438495f859a 0x25ee28c888e90e3))) (q (q (w 0xa342c6850005 0x1a2400146878d0e 0x1a2634a80528007 0x14a349c69300a5) (w 0x1a8403a40538d2e 0xa46363829080eb 0x1b7234ac6f70d69 0x1bdc37546978dee)) (q (w 0x1a2e379868a8d43 0x1aa2351c6f30d45 0x1bcc35b46a98de6 0x1a1637986848d6b) (w 0x1b6a35bc6ed0d85 0x1bb434346c38dda 0x1a2637686888d0f 0x1d2346c6e90d19)))) (q (q (q (w 0x1b4c00140758dd2 0x14e36980528007 0x5a01bc037002d 0x1bec00b40818102) (w 0xae01580168d8f 0x5a01cc039002d 0x1f400b403b8076 0x1fe03f801680fb)) (q (w 0x5a369c745002d 0x1d8c00b46db8e8e 0x1ba63ad80168dbb 0x5a375c74f002d) (w 0x1d2c00b46ed8ed6 0x1bde3a980168de7 0x5a37dc75f002d 0x1dfc00b47458ede))) (q (q (w 0x1d2e3bb80168e8f 0x5a3a7c767002d 0x1d5c00b47538ef6 0x5e3b980168eaf) (w 0x222005c00b0111 0x3c044400d801a 0x22637f8088801f 0x106046802d0081)) (q (w 0x112023c023008d 0x8c01a40458046 0x1bfe01388e0806b 0xaa363c0190d8d) (w 0x1c14369402b8dfa 0x1b6e38386da8da7 0x22ea044c7070111 0x1c8c36e47078662))))) (q (q (q (q (w 0x1ba638d86e88dbb 0x1bb2375c70f0dd5 0x1c2c37946ed8e56 0x1bde38986f68de7) (w 0x1d1237dc71f0df5 0x1cfc3a3470b8e5e 0x1c8e39b874a8e1f 0x1d4a395c7270e9d)) (q (w 0x1c5c3ab473b8e76 0x5e39980168e8b 0x15fa3a3c1971121 0xac23a5c577046e) (w 0x1d2c2d8474f831a 0xe42a447538aee 0x18408c47578076 0x1b74255872a8eb7))) (q (q (w 0x1d8e11985788ebf 0xd23b3c0d50565 0x19144064035812a 0x2152322c7e310a6) (w 0x14aa3b5c58d0b0e 0x1dce385876f8a32 0x254c3bbc5870a55 0x1dfe3b7885a8ef7)) (q (w 0x201245dc15f0231 0x238649a88071236 0x1dfc4d3c58710b5 0x210425588348eff) (w 0x147e28f89109353 0x244601d80370905 0x86a4d5c54d0a81 0x21c218857f0e96)))) (q (q (q (w 0x26be4c88576935b 0x26c610c89910af1 0x63a4d9c1c70a91 0x5f24dac25f04c6) (w 0xfc0f049b782b2 0x161c40249b98582 0x26f61be84a49377 0x1ede15f82bd0f6d)) (q (w 0x1edc3e882c10f75 0x110c21f869a8f6f 0x270610c8966937f 0x270e215843507ad) (w 0x271627a84f7001d 0x1f924e3c2870545 0x21ba4e4c7cf057a 0x147427e809f083a))) (q (q (w 0x11d424a84930a36 0x21b220ec4a90c3e 0xe4c239486f8d5a 0x1aca4e6c4b91397) (w 0x4120b6c16d0d12 0x3436e486f90de 0x1e6e3cd800f0016 0x273e049808f0a05)) (q (w 0x1a6a4e8c10310f1 0x116a4e9c329064e 0xc9415249d58852 0x2766254847493af) (w 0xaca4edc1af0a3d 0x59c1b649dd81a2 0x110622084fc93bf 0x184a234c4690c3d)))))) (q (q (q (q (q (w 0x1da434d49e18502 0x12a448e49e38f42 0x11024f3c46313cb 0x119c33e49e98972) (w 0xb3415949eb88ca 0x16dc43a49ed81a2 0x1864237852e93df 0x12f425c887a88df)) (q (w 0x20fc2db88428973 0x27ce2e5854093e3 0x10724fac4af1395 0x1954080832705ca) (w 0x1fac2548463092a 0x1fb438887510f12 0x10c41f9441d8ff2 0x27e61da854893ef))) (q (q (w 0x14024fdc03f0785 0x100413489df93be 0x163c22185330bf6 0x1d443d86ef0b8e) (w 0x2c01c444390da 0x5641b649fd801e 0x27fe1c8853282b3 0x11ca500c42109f9)) (q (w 0x11ea1c4c4650712 0x21b447e84b90726 0x93c0ed4a038d32 0x9ac0ed424f8496) (w 0x147428b81b70b8e 0x11da2e3c61f0a32 0xc8c4ee4a058722 0x7241db89fc940f)))) (q (q (q (w 0x236e24588da9413 0x282e0e484eb13f9 0x86a506c0d111b5 0x119c3404a0f831a) (w 0x34415b4a1188ca 0xda413481db034e 0x16f44204a13859a 0x6de28e81b6942b)) (q (w 0x8c40ed852d1122 0x1ae436583070452 0x147428d86810cfa 0x2cc058846f0c3e) (w 0x4a42108a02860f 0x8c423584ff09fa 0x1ae630c852d0a5e 0x110c35e86ef0b8d))) (q (q (w 0x16743f985b900ea 0x146428b864d0fe2 0x11d430f84a7097a 0x1ee432883070d72) (w 0x1c4417e82db1426 0xc8c3fb87890ea2 0xc943f283270652 0xc1e28e888885b7)) (q (w 0x187c297828d0d05 0xec42a44443860e 0xf040d387e90d07 0x1fbc2d9842503ba) (w 0x108446a865101ba 0x11bc221886d117e 0x1e243a887110162 0x41c11282ea81bb))))) (q (q (q (q (w 0x31c06f816b1406 0x186430e84670a5a 0x1a74354886d0d5a 0x8942358a00844b) (w 0x171a112c6190a5e 0x110c35e86ef051e 0xbae43680751406 0x1fcc221c54d118d)) (q (w 0xbac46a85b90fde 0x11dc25e83910fd2 0x19442d9822508ea 0xb6c4f687b901ba) (w 0x1e243a887110922 0x1f9419383290646 0x1a5c43640dd864a 0x23f41c48680844b))) (q (q (w 0x11d216dc0b30162 0x21b425c82db1422 0x22a432642db8d32 0x1fc42ce857707d2) (w 0x16e42df84a70fe6 0x108432884fd0b66 0xb6a175c78b0e26 0xb0406e8195032e)) (q (w 0x1f944f687b905d6 0xc8c1948325064e 0x1fdc3c487510e22 0xbae28b889281bb) (w 0x19521c4c391077d 0x3763f687cf01ba 0x11be3f885b50fe5 0x171e3f985b70fdd)))) (q (q (q (w 0x1fd235cc5190fe1 0x1fe43fb80dd0c42 0xb3450340dd883a 0x6c02880e0883b) (w 0x5b4281401b803a 0x21b45008421097e 0x12fc220405190f6 0x1af600687228883)) (q (w 0x38a377c00d0dd5 0x41a0a7c14f0292 0xa051c14b0146 0xf8c37080530e82) (w 0x21b42cb887a8007 0x1d443888329064e 0xbfc18086550f12 0x12ec31f863b1402))) (q (q (w 0x3437b41078fda 0x52e3c5800b001e 0x18f2370c40708b5 0x21ec391c2ff0b32) (w 0x107620e87e48f17 0x1c44193878b10d9 0x1a6a3c5c7890ea2 0x13f450082ff07fe)) (q (w 0xc9c194863f0c76 0xa1c4eb48898caa 0x275e2cc8746917f 0x280e21084250781) (w 0x37606e81070ff1 0x41e194832710d9 0x284e049808f0a09 0x9b250bc3c10f29)))))))) (q (q (q (q (q (q (q (w 0x11142fa85f90456 0x286e0e282b09433 0x280a50ec1cb0a91 0x57c2524a03807e) (w 0x288601f83be943f 0x126a503ca070ca9 0x12521fcc49507f2 0x1292256c4ad01fe)) (q (w 0x10a422f4a239176 0xe161c283a6944b 0x17da4dfc093137d 0x284a513c26b0b2a) (w 0x145c4294a138976 0xdf420483969453 0x76c0db852c9457 0x6de1358591032e))) (q (q (w 0x147427e85f30a59 0x6dc16d84b9032a 0x16e4436869d0d76 0x194419483270b6e) (w 0x1d4438889350caa 0x14e20dbc7cf0f12 0x1fca135c5230352 0x3743fb866f036e)) (q (w 0x10720dbc7ed0ff2 0x6dc32a87b9064a 0x281c3dc41b78ff2 0x6dc15d89c90582) (w 0x19ac3fa87cf0ff2 0x231a0dbc0dd0fee 0x1fbc16dc54d0b66 0x170c39189d2883b)))) (q (q (q (w 0x258444484bf083a 0x1fb43c487510e22 0x1c8c028441d8fd2 0x107620e86508973) (w 0x19441948a030f15 0x110425c89610882 0x1fb43e7841d12c2 0xca43c487510e22)) (q (w 0x37433d8655064e 0x10760db86370ff2 0x18f225cc4bb11b1 0x23f22cac2ff0b2a) (w 0x274a335c9610882 0x165446c84bf0982 0x1d443c485b90e22 0x1fe43f681b70fe6))) (q (q (w 0x1fe432a87f90ca2 0x1e2e180863e836f 0x164c31d4a2d8982 0x165451688fd097e) (w 0x28c62dd8652945f 0x37420e8675036d 0xb34243892681bb 0x1acc0b741b782f6)) (q (w 0xe34257847282df 0x3fc2578878883b 0x40e24d84930206 0x194a257c0530dcd) (w 0x160432646b38b6a 0xe444824927894e 0x28d61938a309467 0x28de04980910bf1))))) (q (q (q (q (w 0x28e627284e113f9 0x28ee48d85b71095 0x10ac22e4a3d8ca2 0xfc1c4445d8a2a) (w 0x12d425b89d2947f 0x8ee11d8284896b 0x244520c58d0bf5 0x16343ee4a438126)) (q (w 0x291e0bd836a948b 0x1452524c4630929 0xf0c3ca4a4b88ae 0x150a526c093011a) (w 0x3c01b4a4f8b96 0x56c06c4a51801a 0x34005872a94a7 0x9744c64a558f3e))) (q (q (w 0x16ba4c6c2f505f2 0x18fa2d7c06100be 0xe2c43c4a578976 0x176c32e4a598726) (w 0xf5451283d894b7 0x2896014802300ba 0x11da52ec9310dd9 0x297400b4a5f8c32)) (q (w 0x13d419f808894bb 0x298e32e8a6189ee 0x299628d851d0cf9 0x8c01382830401) (w 0x29a624380fa94cf 0x149e30f852708e5 0x18ea535c5cb0885 0x13d40444a6d8a4e)))) (q (q (q (w 0x29c610b857894df 0x29ce19589890ca5 0x29d60df8339056d 0x99a53bc5e50111) (w 0x11c42954a7984ee 0x29ee27686dc88e3 0x195253ec5b90ca1 0x9641424a7f8652)) (q (w 0x2a0e18482f29503 0x1414386e90e26 0x222542c009000e 0xcdc3744a878872) (w 0x1c0028287150a 0xc3c1794a858012 0x29ea545c3371513 0x24003800508c6))) (q (q (w 0x1c44d86ec94f7 0x29ec5428009000a 0x97c2f285e10e5e 0x236244dc717150e) (w 0x1b34181475f8ebe 0x13dc44d4a7b8d12 0x298e3308a629137 0x298a542c5190c3d)) (q (w 0x1d7c39d4a639136 0x13b400280070012 0x19743348667002e 0x1c0048a631136) (w 0x1c5a44dca61000a 0x226c39f871b126a 0x2986261863a8e37 0x298e39d86250ded)))))) (q (q (q (q (q (w 0xbd245bc66f116d 0x195424a832301fa 0x116424283d8950f 0x18ea014c0290046) (w 0x16fc34c4a8d8802 0x2a4617e8924951f 0x10a42b2888b11e5 0x150c2a483af085e)) (q (w 0x194c0e680890b66 0xccc19a835306a2 0x16c02e82f30646 0xc2414d82d10c52) (w 0x189401380250e36 0x226c39f80070e26 0x1cbc2c3877280bb 0x1cbe0048007000a))) (q (q (w 0x85c2e581cd0a91 0xfc1df839f0e5e 0x1c00286eb0722 0x7342a148f38012) (w 0x150a549c2170b96 0x2a4c10e85d704b6 0x1447986fb0a9a 0x1bee02d8009000e)) (q (w 0x29ea446c5b51119 0x1692479c7050032 0x26e42dc8447130e 0x8a4513824f0bf6) (w 0x131431e88f3032e 0x23642c684bb0986 0x1722d2c7050dfa 0x1bcc2d287330df6)))) (q (q (q (w 0xaec16886eb05a6 0x9c01283090536 0x2438986250e76 0x1c6c16c8005000e) (w 0x17638b889b0e7e 0x1d1c26184c511e5 0x21b22d2c63d0c76 0x14a406081871422)) (q (w 0x11d423d80df0c3a 0x18e447980b30252 0x166438286fd0032 0x51c04440c18b2e) (w 0x1b7443d83ed10da 0x30431f84b1098a 0x15e42bb8203042e 0x170c2de85c50e16))) (q (q (w 0x1c00c80050b66 0xb6438286fd0012 0x165c2cc85810a2e 0x145c0d785a50a72) (w 0x1bac379805d0dda 0xa6c15d82d105a6 0x1c4c31283090e76 0x240038005004e)) (q (w 0x1c5c44d873f004a 0x1bda00cc71b05b2 0x2400c87370c46 0xbea00cc007000a) (w 0x15e202ec217068a 0x178c53b40c184b6 0x61e0e0854681bf 0x169623184b108e9))))) (q (q (q (q (w 0x11ca379c4b10c7d 0x297c47646fb8716 0x107c22546fd8722 0xa2c233861e883f) (w 0x1c5e33389028e0b 0x73a38dc263039d 0x344465473784c2 0x52432a489b859a)) (q (w 0x240e21c857691e7 0x289e1f6863d0b02 0x189414d89790e75 0x1c00280270e26) (w 0x295a4bcc0250012 0x173c2bb4a5f85fa 0x37c38d4a7787da 0x58c53740df800e))) (q (q (w 0x29be1d083be8e37 0x14ba549c4510c19 0x5a1c3c3870a36 0x9a4308497992f2) (w 0x16f43294a958876 0xd9c305867a952f 0x12c42394a9986d6 0x13ac36e8a9b88c6)) (q (w 0x2a760048007000a 0xce419d808914c6 0x2400380050032 0x30254fc71f0722) (w 0x2242c080c184c6 0xbf43978a9d0c7a 0x1c4c312829b0e76 0x240038005004e)))) (q (q (q (w 0xac406b8391004a 0x1c7c00c8a9f0566 0x5c46686ec8e3f 0x7f453381c3034e) (w 0x240038005004e 0x298a011c0190046 0x1cbe0048007000a 0xa6c52f80290e4d)) (q (w 0x1c7c01280270e26 0x3040e740298e5e 0xce419d80888183 0x1b7451380c10562) (w 0x242425885810e16 0xa6c17e863f0c7a 0x240038005004e 0x1bdc3978019004a))) (q (q (w 0x1438f80290a9a 0x144bc8009000e 0x5a012c009000e 0x155452e40279262) (w 0x1401280230ab6 0x1638f8009000e 0xacc00c81bf0e35 0x1439f833d0562)) (q (w 0x199424440098032 0x73c131865c8047 0x19940118551004b 0x1c00c833d0562) (w 0x72c142898a8047 0x16c2f8858d0ac2 0xa600c833d0562 0xa4399854d0049))))))) (q (q (q (q (q (q (w 0x1cbc00480230562 0x1cfc19e80070e3e 0x1c6a003c019000a 0x1c33385610396) (w 0x2401182b30562 0x1439f833d0e3e 0x11f451240078032 0x37a011c6670cd2)) (q (w 0x1c011865d02c6 0xcf415982b10012 0x6438f80050e7e 0x199c2e6865c800b) (w 0x2606b82b8800f 0x29ba011c4b70c7d 0x153c4644025807e 0x16e2e585768053))) (q (q (w 0xfc4fd841f077d 0x1c4a06fc6e50113 0x1600c8005058a 0xada00cc5df14e1) (w 0xcc44b241cf8596 0x65443c43bf8596 0x60c0da441f832e 0x122616282b4836b)) (q (w 0x16cc2db87570dd9 0x1c6e2ed85488e27 0x462389c0050e25 0x4e417b471f826e) (w 0x199c45947278286 0x168e00285a28e5f 0x192399c00510fd 0x144404065800a)))) (q (q (q (w 0x21fe00288a88e7f 0x26422d4c0050b51 0x144b34881800a 0x134e00284d29153) (w 0xea3abc0050ead 0x14488403b800a 0xe600280389167 0xda040c0050101)) (q (w 0x1403e4037800a 0x233600289ae80fb 0x270203fc00500fd 0x144d84911800a) (w 0x25e60028a0a92cf 0x28224c8c00513f9 0x1452849af800a 0x160028a389363))) (q (q (w 0xc9443a88970545 0x1c1414486848547 0x8400f8532912f 0x116433c85149383) (w 0x19bc141861693fb 0x2c00787449413 0x2552505c78f001a 0x4a434d4a258bca)) (q (w 0x110427e84ff087a 0x243e2cb890e944f 0x153c51cc1c10a85 0x534092886e94a3) (w 0x25d2092c49b0926 0x280427e814d04a2 0xe4c1c88a490caa 0x12437c65108e6))))) (q (q (q (q (w 0x542a085450bae 0x151c12a861092eb 0x13945054a5d8bae 0xe6c20a8a5d09c2) (w 0x1e3c1d8899912ea 0x1924bac4590a9a 0x23f24ccc4170286 0x18ec31f85930602)) (q (w 0x28c61248a3094bb 0x19252fc4ab092d 0x15f2531c3110626 0x1cdc1594a678432) (w 0x276c40b4737856a 0x15aa537c7fb103e 0xc842d14a718b06 0x2a7e141860e953b))) (q (q (w 0x4cc0d081e306cd 0xac417982f5031a 0x17c19882c50536 0x2a8409a88769543) (w 0x25c37a4aa18662 0x1a1c14846f58132 0x1a1e4bb81cc8523 0x2642c085870cfd)) (q (w 0x45c252467f8136 0x2a96258863a9547 0x1942257c4af0891 0x18ea553c4930ad2) (w 0x1a8c05a4aa98b2e 0x2aae2c3852c8d47 0x13fa33fc6670cfd 0x8b44834aad82d2)))) (q (q (q (w 0x14cc28d851d0986 0x23b437e863d0c76 0x163455249078722 0x136c3d5879b155f) (w 0x1dc03d848513fa 0x1ec402c809700f2 0x19e4347405991fe 0x16042c687ab1563)) (q (w 0x26402c8797120e 0x1ed447f87b10136 0x194a02cc78309c6 0xcac32940998b8a) (w 0x11d23c1c5bb0137 0xe342394797815e 0xb4c0a5438d8986 0x3ec03c807700f6))) (q (q (w 0x1e6c2588475015e 0x1e403b807b09b6 0x23fc3d88097012a 0xcc437a409580b2) (w 0x16424380948deb 0x118c26d879a80b3 0x16403c807700f6 0x2561bf839880b3)) (q (w 0x15c36d81170435 0x86408c405780f2 0x1dc02a80570022 0x15e2c888fc80ab) (w 0x23c21ccc1890341 0x12a427f46db8956 0x1561f78054920f 0x14aa4c1c98308e5)))))) (q (q (q (q (q (w 0x28b44444ab38a2e 0x1e7c3a1808b0e06 0x1e7c25d879300b2 0x22e02c86250f62) (w 0x1e6a37ac2c50de9 0x1ec1ed8a5f00aa 0x1643cf807900ee 0x24b43d1405581fa)) (q (w 0x1542bb85b30b96 0x16043d382f310ee 0x237c3c3863b11e2 0xc2437a878f0d62) (w 0x23643d580970116 0x1e7c31287b10976 0x9344b4405580b2 0x52a045c5c50ca6))) (q (q (w 0x1ec03c807700aa 0x1de19e88e280ab 0xf6203cc6250295 0x541cd407b8736) (w 0x16425c879e812f 0x23ea1ecc8ff0f62 0x1543da867f00b2 0x23fc3d883d90f56)) (q (w 0x16619b865c80ab 0xac21ecc5cd0cce 0x25bc1b841bb8376 0x1bd610c85788cff) (w 0xac2381c18b0341 0xb2415a4743867a 0x12ac27e478781a2 0x8c44798a268f1f)))) (q (q (q (w 0x11ea3c9c63f09fe 0xc944e3479f815e 0x1d0e16287428f47 0x230a3d3c00d1321) (w 0x343ab47ab80aa 0x1d5e02a800b001e 0x34005800f0dd9 0x2ac52947b180aa)) (q (w 0x25621780948f6b 0x29d2461c25b141d 0x175c52848fb8596 0x24b621c89ac91ff) (w 0x278a4c8c51914e1 0x23c34f49ad8e52 0x107e00f841e8d3f 0x40a44bc61b112d))) (q (q (w 0x21c2f4410388c6 0x159c3bd45e78bce 0xa8e14382a28bd3 0x282c01c80370571) (w 0x13dc4e2800d0016 0x1543d3477b80aa 0x8024e2c2630f4f 0x58421b49e38086)) (q (w 0xf5c206839a941f 0x2c39d4a5187aa 0x294e02a800d001e 0x255252fc5e10cb9) (w 0xd1c52f49558bc2 0x15410b88a894bf 0x12ec25888309153 0x15400589b094e3))))) (q (q (q (q (w 0x29d605581189363 0x136255ac58d1031 0xa1c3f24ab780be 0x14643bb4ab98fce) (w 0x94421188ea8eef 0x2aee32a86510926 0x1cca55ec33f0295 0x9541b4836f0276)) (q (w 0x1f9416782b104b6 0x188c45487e7126a 0x136c3f5413b80aa 0x23c2167c7ed0962) (w 0x28cc3f44abf8976 0x1fdc25d82ce9467 0x1fda167c6230c42 0x52a560c62111e2))) (q (q (w 0x188c561c4e509c2 0x2b061678ac0958b 0x7f2563c8ed0fd1 0x188c5604ac9837a) (w 0x188431d87f69583 0x1634565c2cf0c46 0x188c3f986210fee 0x10c412e814a959b)) (q (w 0x2b043f885770af2 0x2b2a567c1650c46 0x198c32e8acf0b02 0x6fc4714acd959a) (w 0x5e4440861291c7 0x4ea568c0550a1a 0x1fe456087f10ce6 0x1fcc2c08acf159a)))) (q (q (q (w 0x18843fb8acb0b1a 0x18b40fc413b8c46 0x4ec06e85590c1e 0x96c12982170fce) (w 0x1fdc2c687f3159a 0x16042bc86ff0c42 0x188c56087f11596 0x163433a87f28277)) (q (w 0x188c56586210fee 0xb3c49082f48c5b 0x57c56786210fee 0x15dc218813b0296) (w 0x2b043f88acb0b02 0x156454f46738c46 0x2b3433987e701ba 0x2b2c2c687f30b02))) (q (q (w 0x2b1431186210fee 0x1fca09dc62d0276 0x3743f3462d9262 0x2b1632887f88ce7) (w 0x2b043f885b30b9a 0x1fca09dc6230276 0x1fdc167813b11b2 0x247209dc6230c42)) (q (w 0xaaa167c9330c32 0x1f92155c325050e 0x118c3f54ac1864a 0x109c3704acb88e6) (w 0x191e25d86468dc3 0x1932069c0d300f9 0x101c1f8887f0992 0x1542ce85770c1a))))))))) (q (q (q (q (q (q (q (q (w 0x134c43f864c959b 0x183c306828108ae 0x1dbc3f84acf80aa 0xed43f48391159a) (w 0x16042a088ab0886 0x13245654acd959e 0x115c43f864d094e 0x2b0a301c0550c06)) (q (w 0x180c3098acb84f6 0x2b342a687e90722 0x2b3e28c88ec8c07 0x180c2c0859d0fe2) (w 0x180e566854d0fd2 0xdba560c2b91581 0x2b0a566c17502ca 0x52a301c6030bae))) (q (q (w 0x2b0e1b78acd04ca 0x195c23e81a71581 0x10e4561834d12d2 0x145456586130b66) (w 0x192432586030fde 0xc3c3f3887f08ae 0x21d43f2464b80aa 0x16cc21c89c50562)) (q (w 0x2b060d389688caf 0xd7c1ae86570c25 0x115c3258175069e 0xc3c324887f0fce) (w 0xa041b8434f80aa 0x154269850906bb 0x16f44a1836a86bf 0x16742d487f102f2)))) (q (q (q (w 0x180c3f7835f0c9a 0x2af21a7c055069e 0x156c30b435f8682 0x180e09d86268a13) (w 0x1f921afc4f506bd 0x16f43f8464b857e 0x250e08782f88caf 0x2af61af86b10ff1)) (q (w 0x2a92561c5850fe1 0x56c53a4acb8b02 0x118c2db886e94eb 0xae2437c6510952) (w 0x155444e4acd81aa 0x541f5821c913b 0x10bc1bf83f095a7 0x2b5612e821a86ff))) (q (q (w 0x34005800f0dd1 0x97c10d4ad780aa 0x264a56cc57d0aee 0x283c2a1499382ca) (w 0x283e02a82b50a8a 0x1bbe02a800f0ddd 0x2b6e12182410535 0xae2531c05514c5)) (q (w 0x1af256ec65d138a 0x68a35ec055001e 0x14645554adf847e 0x84408780649557) (w 0x2b8602a82f305ea 0x168a571c23114f5 0x15439945a380aa 0x19602a80648e67))))) (q (q (q (q (w 0x11a21bc055086d 0x154022404780aa 0x1cfe02a873e808b 0x16a243fc05510fd) (w 0x15444045a980aa 0x134e02a84d29103 0x2a007c055001d 0x154006400b80aa)) (q (w 0x233602a88cc801b 0x259a488c0551221 0x1544bc496780aa 0x26be02a89ae92f3) (w 0x2662002c0550009 0x15454e499980aa 0xbc61788ad480ab 0x2a7618b831500c9))) (q (q (w 0x2b96186830b00c9 0x297210ac2150019 0xca42ca84b50d32 0x12d651a865514fa) (w 0x230a573c315131d 0x118c4ec4ae98e96 0xc6c18c806493b3 0x182c300824495d7)) (q (w 0x2bbe258849895db 0x257c578c4e10f55 0x1972579c78713ba 0x17045474af58682) (w 0x2a3e12a82848b83 0x2ec57bc1a10535 0x178c2f289b095f3 0x2bee11c82848bc7)))) (q (q (q (w 0x38249fc2c1127d 0xea57ec2c1007e 0x2bfe1da83b70016 0x2b624b2c2c712c9) (w 0x1ad43494b0187de 0x17542eb89b08d6b 0x177c2ee89b09607 0x2c1e0068afe960b)) (q (w 0xb1419c89b10569 0x32584c33b0f56 0x2c2e21c816504ca 0x2c36005800f0e1d) (w 0x258a587c2570c25 0x21fc3264b11941e 0xb2c2a78b109627 0xcc417a4b118386))) (q (q (w 0x22c616588b0962b 0xedc19d8339160d 0x261a48008960f 0x178c4fcc9f9006d) (w 0x2600482b9159a 0x2272566c3b50075 0x9dc0fb4b178386 0x2c6e15785489633)) (q (w 0xae400484811365 0x199c32e40098396 0x2c7e06580ac963b 0x2742590c2610399) (w 0x67c14d49d181fe 0x2c962ed88c69647 0x2b22593c28f0c3d 0x101c1c04ac98336)))))) (q (q (q (q (q (w 0x2cae1ca83d31653 0x2cb62e785d11361 0x2cbe141854f03fd 0x292a598c33906dd) (w 0x345864a4b8cf2 0x2cce27284e1161b 0x250a59ac2d10535 0x15e42cf888114c6)) (q (w 0x2cde1f488cc9287 0x8c434d4b3980ca 0x241442c4b3b8b2e 0x14642974b3d90be) (w 0x28f651e877e967f 0x21425a0c4bb08e5 0x2d0e43388590a3e 0x184a3bfc77f10cd))) (q (q (w 0x1dfa1a8c35306a2 0x19543bf4b458d62 0x2d2606e881c968f 0x20625a5c1350231) (w 0x207c40a8b4d9262 0x184a5a8c0dd169f 0x2afc4244b538cf2 0x15e25aac86710b6)) (q (w 0x216a5abc26504ba 0x160c42f4b3f967e 0x63a5acc76b10b2 0x195459f4b5b8426) (w 0x216c4828860967f 0xc8c1c18b3e96bb 0x9740c7819109da 0x5940068b5704c2)))) (q (q (q (w 0x6741224b5f89d6 0xf141bd804896c3 0x2d96206861296c7 0xf261e4840d0739) (w 0x1241ce80130eb5 0x214c4d3895c96cf 0x18f25b4c82f10ce 0x220c42f4b6b8ed6)) (q (w 0x2d2c07d488390b2 0xd6424180ab0f6a 0x184c19c835116db 0x95c13283c916c6) (w 0x20c5b383cd0796 0x195451e886086a3 0x2d2a51ecb3d0a92 0xe0c51e4b4b8152))) (q (q (w 0x9841328b630646 0x23a42528351067e 0x28f632a8b5c86a3 0x7da5b6c35316d9) (w 0x18943268adf069a 0x18842a4856116da 0xf341a883391232 0x95c2528b670796)) (q (w 0x2d7c041826504c2 0xd361e48b6311d2 0x219c43085191291 0xe6a1a8c85b105e) (w 0xf36007800b0eb6 0xf323adc8e90949 0x5943ad894989d6 0x205c48288188eb7))))) (q (q (q (q (w 0x28f61918a3c95bf 0xccc1a6c34d0eb5 0x18bc01b87368eb7 0x5a5b6c4a5022e) (w 0xf2c4594b6f8016 0x13ac0074b718092 0x129408b8b7116e7 0x23a43ad816516be)) (q (w 0x1ddc385434d869a 0x2dc62de88508eb7 0x64459f4b7590b2 0x195e32b87ee967f) (w 0x1fe200dc01b0e11 0x29bc3e9446f88de 0x10c45514a6f902a 0x19543874b778016))) (q (q (w 0x2dee132857696f3 0x24b447483cd0949 0x2d7c474816516f6 0x21ac03f43cd869a) (w 0x3c5bc492d84ca 0x24b42bb865b0872 0xc8c47481651546 0xd361e6834d16be)) (q (w 0x3a1e6c63b1105 0x2d140b284f1067e 0x196e1a684610706 0xc8c43f8b3f0489) (w 0x24b639f825704ba 0x28f459fc2811231 0x1cfc496800f0872 0x118432d84ed02ca)))) (q (q (q (w 0xd3420983830792 0xf365ac83cc8cb7 0x3c006800b0eb5 0x21c1a5475b94a6) (w 0x28f61328b0e925b 0xe6a587c4130739 0x12742758b7b001e 0x196c1a6841302ca)) (q (w 0x196e042892c869b 0x207a496c4eb0019 0xaf44424b4581ba 0x21844998866910b) (w 0x2d7e108857c9267 0x2de612e82570489 0x28ec42685bd10a9 0x46600581189477))) (q (q (w 0x1d6e27884f30eb5 0x1dba5bdc27b0c25 0x205a402c8051376 0x16f443a4b7d8eee) (w 0x207442888591016 0x20141928b7c96ff 0x2074192880a900b 0x2dfc402865496fb)) (q (w 0xb143394b7f8efe 0x2e0e53a84829703 0x20165a3880516f9 0x2e162eb827b16a5) (w 0x2dc62f48b710ca1 0x2e0a5a5c15f1695 0x23a42528061078a 0x118402483cb0736))))))) (q (q (q (q (q (q (w 0xdc0e289b09707 0x158a0e2c2b30562 0x129202dca2b00b6 0x8542bc4b879696) (w 0x2e2e49888069713 0x1f25c6c9b51365 0x253c00b41138226 0x2c52987b1001a)) (q (w 0x340138b0c929f 0x28a449940278f62 0x9e00580269267 0x200a514c177132d) (w 0x20625c7c815126a 0x16dc5c8c807126a 0x96c2a44b93971e 0x15dc12f857c972b))) (q (q (w 0x2e6625d883e972f 0x2022053c0a7006d 0x4bc2394b9b850e 0x1ad40cc412f88ee) (w 0xdb416a81528d6b 0x273c3ce415386d2 0x29545a08a52973b 0x4de09b89949683)) (q (w 0x8ae2fc822b0be9 0xfce25284f107e5 0x73e01b8039039d 0x240a2fac2730489) (w 0x7cc1b6499587da 0x246c40c41f39532 0x2e4e5c98650973f 0x2e8640e84bb1025)))) (q (q (q (w 0xda561cac30fe5 0x2e7c40b40ab8156 0x26c415b48e191c2 0x3ac15c42b78f4e) (w 0x246c3f840eb8562 0x2d145d1c7f3173f 0x33606689b0968b 0x210a5cccb9910a1)) (q (w 0x1225d2c85f0976 0x72c1584ba78aa2 0x20403e80269753 0x2e5c2f74bab80fe) (w 0x2d6c00645ef8aee 0x2eb6057847696b7 0x253a5d7c08b0d35 0x253e03f808100fa))) (q (q (w 0x9c10981b914f1 0x13b42f38a1f09d6 0xe0c2b0894f14ce 0x18941a688e91546) (w 0x4b431f40279706 0x119c20f8a7988f6 0x12ec5a0852f08ca 0x20403e872b0a2e)) (q (w 0x1fc01586d30e76 0x2a0a5a0c6eb0dda 0x287c275800d0426 0x136c013855b1682) (w 0xd344748aa30706 0xfdc5c186250092 0xa5c17940278736 0x340e3821316b6))))) (q (q (q (q (w 0x1cec25c872a852f 0x6342a44b41802e 0x20c08a85ed05f6 0x13ac14b4bb1810a) (w 0x13b45a08a671762 0x1894013854d09b6 0x2e0c1a688e91546 0x11843118b630092)) (q (w 0xa5e3da8482804f 0x17aa3dac21905f5 0x17ae32e84f1136a 0x241600b89050e15) (w 0x13ac5ad81c70019 0x287c0d289051683 0x23a403185551546 0x9c1c1839b0092))) (q (q (w 0xe0c4824b639706 0x10d421c8548920b 0x18c0d28b409763 0x153c55186f7072e) (w 0x15345158a1f004e 0x19421cbcb8316c6 0x5c38787138e26 0x2d044748aa29683)) (q (w 0x2d8e460870e9683 0x2d062768b411705 0x16e2a6854f00b5 0x864006811505f5) (w 0x266c00c805b1682 0x16e5c1834d072e 0xe5e4fb8aa31209 0x1d6c32f830f0c99)))) (q (q (q (w 0x2a8c1cb807f0706 0x1c3a1cbcb8313ee 0x1bb43858397126e 0x16c5c189f71546) (w 0x17643338b7a872f 0x1d6e51d86508cbf 0x241617982131259 0xe0c59e8b6b05fa)) (q (w 0xe5c4fb8a1f061e 0x2d6a496cb83069a 0xbcc4bb86ff09d6 0xd344fb8a1f125a) (w 0xe5e5c18397004e 0x219a496c0270c4d 0x19324bbc85b0bd2 0x2d061878a3b8cde))) (q (q (w 0xe5e4968b83072e 0x13cc08b805d16ed 0x24b60b180ac80bb 0xbbe25282ef0af9) (w 0x2d6e5518b630aed 0x4fc5d5892d16ed 0xbec108821700ca 0x4fe17784a30f6a)) (q (w 0x1c5ad840915c1 0x25cc1cb8b83069a 0x1e1cb8b83069a 0xbec108830d00c9) (w 0xbbc20482ef0946 0x299c25187b485f7 0x2e0c17d83968f6b 0xbd2003c007069a)))))) (q (q (q (q (q (w 0xd345c182fb8946 0x1964326894e8947 0x128c55185ef0aee 0xe5c3da8383132a) (w 0x16c003834d1706 0x4fc02e894e8947 0xbbc2048a9d0f6a 0xd3400384a30706)) (q (w 0x1e1cb805b1706 0x28ac55180270ded 0x25cc0038b830aae 0x2eaa02dc34d1706) (w 0x1c17d8aa3174e 0x16c1a68b8312e6 0x23a4177405b89da 0x1d1202dc05b1706))) (q (q (w 0x1bb43758b6d13b6 0x1564551870b0e1e 0x155c024405d8a96 0x5c2c28772827f) (w 0x2a8c1c1870b0e76 0x4fc48282fb93ee 0xd3431089f7143e 0xe5e02d80071706)) (q (w 0x13b44fb805d05f5 0x4fe09f800680bb 0xe0c09f875b12ed 0x4fe003805b174e) (w 0x69217dc66312b1 0x17ac11f80490aba 0x3417d8ba70c56 0xd3402e813f09e2)))) (q (q (q (w 0x27dc50f8007004e 0x18845c1839700b6 0x2e5c0074007800e 0x192013ca1f132a) (w 0x126104825f16ca 0x16e21584390c25 0x16c02ec23305e5 0x4fe00a821d001e)) (q (w 0xbcc09f82530091 0x287c1a686270612 0xdf401384a5021e 0x8245b94049800e) (w 0x13fa0d2c065027f 0x2dc442c88410976 0x158c33c88df02ce 0xbcc1c181a5072a))) (q (q (w 0xd341c186270efe 0x8721cbc10f1302 0xbcc0d28063172a 0x43c1bd8015069a) (w 0x1244c083970bfe 0xdf40138a1f094a 0x8242fa4049800e 0xe5e33d8152834b)) (q (w 0xe5a251c20905e5 0xe542b2827709b6 0x3c1a684a300ca 0x1244c0810f09d6) (w 0x1c1be84a5143e 0xc3c51d804989da 0x4fc17943978092 0x287c1a68065062a))))) (q (q (q (q (w 0xdf4252810f0092 0x97c2a4413f800e 0xbcc10e855984b6 0x16d62da89128b0b) (w 0xe5c2af830f0b09 0xd3409f8063072a 0x124013837b002a 0x99a024c00706fa)) (q (w 0x4fe13b836703d6 0xd9c16588050efd 0x3a0f5c5630506 0x19e426e836d04f6) (w 0x1dfc5c08804872f 0x7ae54c81eb0a9e 0x156c33982c516fd 0xe5c54c81eb0a9a))) (q (q (w 0x287c38f838303d7 0x129400988bb0266 0x1c024837d004e 0x20145ae4397869a) (w 0x3c13b83670596 0x19ec0f9458589ba 0x2a3c2a441f38b0a 0x136c33d836d1502)) (q (w 0xdec1c181f30ac2 0x22ec099805f0e3e 0x287c1a683970026 0xdf42528049004e) (w 0x25220f9c4ed000e 0x4fe2f38561027e 0x19c409f85551689 0x287c2528b670cde)))) (q (q (q (w 0x193410f86250cc2 0x22ec38f805f0266 0x7cc2528a1f004e 0x54009834d0092) (w 0x205a024c00706fa 0x146442c413f8b0e 0x87e5b384a483e7 0xbee27882fb001d)) (q (w 0x13ac007827b0d1d 0xbec5b483c90cea 0x1c1be8027143e 0x1884024854b0aae) (w 0x4dc45d42fb8092 0xe740308a22872f 0xdf402482fb0aae 0xdb217dc0070026))) (q (q (w 0x69403244f184f6 0x94c1b441a595ca 0x14641e6458585e6 0x21021e6c855174a) (w 0x16d442345e78976 0x20022dac859105a 0x2dac2da45eb8976 0xe541a88b59079a)) (q (w 0x18bc2c282fd15ca 0xd345b983830c56 0x287c17d80270092 0x13b426d800706fa) (w 0xf3621c85ec86a3 0x16d627584ef001d 0xe5c09986330a29 0x87a1cbc6771176)))))))) (q (q (q (q (q (q (q (w 0xe5c252421f8106 0xe5e1be80130792 0x15442f6c62316a1 0x16d41cb821f0aba) (w 0x1c1be8049069a 0xe7210fc35105f6 0xe5e1f988bb00c2 0x19941b68a810cb9)) (q (w 0x17c09983970aba 0xfcc27988bb0e3e 0x4c1a68351043e 0x1c1be80270092) (w 0x1e024862105f6 0x2e5c2da404988c2 0x4ce0248007093a 0x2cf210fcae505ed))) (q (q (w 0x7aa17bcb590c76 0xe0c27684ef05ea 0x4cc024849f069a 0x136c26c8143027a) (w 0xe0c17b80070826 0x7ae0998007094e 0x120a17dc315110d 0xdb41b489b701de)) (q (w 0xe741e5866f10fe 0x1324267837b0826 0x1cfc02485b504ea 0x3be1a6800703d6) (w 0x287213ac75b16b9 0x2d7447086510b66 0x3bc1bd838304ea 0x1cfc02485b505f6)))) (q (q (q (w 0xd34003849f03d6 0xe72024c13309da 0x12400384130aae 0xdb4318836681df) (w 0x7ae58780068267 0x50c39382530265 0x1cfa099c4d9027a 0x26c42f6813305f6)) (q (w 0xf142ae85510906 0x13ac27781eb0796 0xd3407784db09da 0x124003849f0826) (w 0xbe412e821c800f 0x18c55b404985ea 0x1a6435f826e81df 0x12ec3c988f88267))) (q (q (w 0x1cb442c88271082 0x19441288b9d0eda 0xccc278413d8caa 0x7ae5ab897c8287) (w 0xe02137c00b0d79 0x9ec13342758752 0x12ec41142fb8bb2 0x1f4c15e87fa862b)) (q (w 0x1fc16282b6869b 0x2ec14d42b780fa 0x131426188fc86a3 0x206443a880686f7) (w 0xaec1a887b686fb 0xe5e58482b286a3 0xbca1e2c3a90075 0x24dc3f743cb8662))))) (q (q (q (q (w 0xb1415843f38fe2 0x1276312885088c3 0x19542df89d30605 0x4c434486cd0ca2) (w 0x23c448481970802 0x1da43d08aab0bd2 0x24dc3ec849d0e52 0x165c295449d87e6)) (q (w 0x2b8c31f44f18726 0x23e425d89611112 0x13cc26d884089e7 0x1cb43b687a509e2) (w 0x8d4381455190b2 0x254c31285508aaf 0xe0c49780068aa3 0x112447985028b6b))) (q (q (w 0x14c43d86e710da 0x17b625f8aa88bd3 0xfce1f9849d0aa1 0x127601980310a75) (w 0x15462cb8a8d1565 0x167c1f484c70831 0x17d610880648bdf 0x25a2313c4050a55)) (q (w 0x14120d6c1ad0b8a 0x23c315c79d0976 0x1d9c0e2462f8126 0xb141d683a91612) (w 0x167c00385ee8c63 0x11cc096890a8bdf 0x18ce0ca852908f6 0x194c124824d03b5)))) (q (q (q (w 0x18943f641db849e 0x93631287888493 0xdb2127ca6315c1 0x174413d833315a2) (w 0x1996262878a8cc7 0x19de409867593a6 0x275c27987ed049e 0x145c24e88a30aa2)) (q (w 0x2cda35ec6550646 0x18241e846bf80c2 0x22b41b4804508fa 0x2df4162863113ba) (w 0x9ec1918aeb049e 0x11f627784eb14a6 0x11f45a48ae512f9 0x1af427584ef14a6))) (q (q (w 0x195419185170b6a 0x19442d985c30d7e 0x11f626d83f30ac6 0x11f2304ca2d13a5) (w 0x17a223ec4db173a 0x23e404588d50b32 0x136c3eb89610aa2 0x1c343a687850fc2)) (q (w 0x158c1dd85f108fa 0x19342f7887e88fb 0x1674264866d08b2 0x2b8406e88128cdb) (w 0x14aa35ec87f0c4a 0x1b8c224839307fe 0x13fc27e88f30d32 0x129c3378b128727)))))) (q (q (q (q (q (w 0x16742f886bd0726 0x195419188d50a2e 0x115426684188727 0xe4a224c59d07d2) (w 0x145c32885c5093a 0x1c22483bb173a 0x1bba003c66d0b3a 0x1c23e43938016)) (q (w 0x2dea003c3f30ac6 0x137432887b10b66 0x112633c845909be 0x195431e8ad111e9) (w 0x11242c086050bfa 0x9442f444498cf2 0x195450085970b32 0x2e644b088f90ca2))) (q (q (w 0xeec2f88449107e 0x214439487690f42 0x11f631287ee8893 0xfcc2b180070892) (w 0xfce1918ae0800f 0x1182224c20f16c1 0xfcc32a45e9834e 0x18943fa43f395ca)) (q (w 0x8440cf82448bfb 0x1caa13fc31104fe 0xfa4533466d8976 0x21444ae882c8d7b) (w 0x1b9e1f7874a8d7f 0x1bae16a817b06e1 0xfbc1c085071199 0x1bb633c82a08a0f)))) (q (q (q (w 0x2c02377c5d11711 0x1bbc00646f7802a 0x168413f46ef94ee 0x93c0308b3884ff) (w 0x194432a85b30646 0x13ca127c00704fe 0x1d7438e882309e2 0x115c2f7427f8f2a)) (q (w 0x19e457583688bdf 0xc8c381c28305a2 0x9fc38ec5ef0caa 0x9fe28b80070ab6) (w 0x19da38ec71d000d 0x145c476859909e6 0x182233bc6550aa2 0x2e7433b46098e46))) (q (q (w 0x235438e88a3093a 0x9fe127851704fe 0x18fa33bc5ef0e05 0x19dc5cc883f144e) (w 0x195419182510652 0x209440a87230ca2 0x9fc3d087690e52 0x9fe12780070ab6)) (q (w 0x1a8442389e90b35 0x195419181070cee 0x145c46a8893045e 0x214441686bf103a) (w 0x93c13f87790f5e 0x159c003855b0be2 0x93e2f783f2820f 0x2e742a884f30fd9))))) (q (q (q (q (w 0x145c12788a3093a 0x18641c6424f8fee 0x19d43f3427f921e 0x293424e86550b32) (w 0x224c00f855111da 0x1fa428b88d50722 0x1fbc12787ef0fee 0x41e003855b020e)) (q (w 0x4f2127cb750ca1 0x4f632885bd09b6 0x4f441288ef1095 0x18f209ec24f12a6) (w 0x93e2cc852d045a 0x41c003855b0279 0x2cfc53b845a820f 0x6ec3b381ce827b))) (q (q (w 0x13342ce813c8377 0x4f62d984c90e7e 0xfce1f4859d1625 0x21fa09ec13d0ca1) (w 0x193448c8577080e 0x19442d9866f0506 0x1c2ce855b027a 0x18943f84007820e)) (q (w 0xe44526413d926e 0x4f609e847c8b37 0x7da003c007020e 0x2f2083c2d1033e) (w 0xccc1b6447d8022 0x3c52a45bd95ca 0x1142da83d08bdf 0x19d61b6850b02f6)))) (q (q (q (w 0xbbc5cb83210231 0xfcc32684a5143e 0x2b4208cc59d14ee 0xbd2177c27b0ba2) (w 0x5940ac43f384ba 0x19de10882f882b3 0x836106819d15d9 0x187c147828d0cf9)) (q (w 0x1af2350c38b08d6 0x2c9c33e46bd8b3e 0x10941d246bf93d6 0x6a60d4826b119e) (w 0x18cc297838b0d7e 0x1df42b187e30776 0xbfc47e86d50c76 0x145c278873d0f66))) (q (q (w 0x9ae4248a2d10a6 0x1912319c6250ff1 0x161433a82c5073e 0xccc42985170612) (w 0x1fe426e84df161a 0x19e422c8b0d04f6 0x1c2b184dd09be 0xccc2758b0c8ceb)) (q (w 0x1c76184899305ea 0x220428386ef0e1d 0x264c38e810f022e 0x23c442d87f90612) (w 0x214c28b84bb0b6a 0x219c33a8849000e 0x9ac31f4507800e 0x136c424881f0976))))))) (q (q (q (q (q (q (w 0x9ae00388670a0e 0xbf40578b350ff1 0x224c31f847b0322 0x136c42484bb0722) (w 0x219c135855b105e 0x9ae00388530a2e 0x1e13580070c65 0xc3c199815305e9)) (q (w 0x21445cc88d884d7 0x1bfc0fb4507909a 0x6e60dc8b188b6b 0x13ca33ac9311085) (w 0x1dc439887a90aa2 0x13ce42f8843109a 0x13ce27989310a0d 0x1fba37fc93110a1))) (q (q (w 0x1c763f9870f9262 0x13ce00384db09e5 0x131453d86a111f9 0x100431e863b045a) (w 0x1df439e87b30c76 0x22f4499858d0a2e 0x219c429800710c2 0x12e443344f389e6)) (q (w 0x13ca350c84910c2 0x6340ea44f38c4a 0x1c316471f84b6 0x13cc3f7400789e6) (w 0x19c43264007800e 0x1c27987f88c5b 0x13ce34a8198800f 0xbea393c0cb006d)))) (q (q (q (w 0xfbc01342fb867e 0x17641a3865c804f 0x1cae2f388588bb3 0x29da003c4ed000d) (w 0xc44106473f9102 0xc4613e8366841b 0x1d9e168819b0535 0x1dce0ab816101f1)) (q (w 0x29ea3a9c3ed0ea5 0x145c3f7477f8f22 0x189e20086268f17 0x36232bc6570ff1) (w 0x2c240e240d98026 0x1e4e5a6881e838b 0x2dba3dac391105d 0x105c2d84805801a))) (q (q (w 0x217c2db886690ab 0x22ee13081d4910f 0x2a605481350179 0x2f641f86751091) (w 0x187a33ac92b0fa5 0xb544f148df92a6 0x23be121899891c3 0x2cca47ac08715a5)) (q (w 0x72c4d7490589c6 0x41e13e81069217 0x25e208cc66f0231 0xb24579492b8396) (w 0xade04082b6925b 0xbba1a8c3511391 0x13d43bd42ef8a1e 0x262f280088a1f))))) (q (q (q (q (w 0x4ca2c2c3330b09 0x1c643bf41338122 0x71616281c48bcb 0x9aa1a7c625069d) (w 0x273c444426b84ee 0xc4e1898aa08ef7 0x223bfc46315dd 0x19c41a74009868e)) (q (w 0x22262ca8a5c869f 0x2b5a2d3c4550b4d 0x752497c81712aa 0x7f610081fd04aa) (w 0x8061b8825706d5 0x1e9c4d883431415 0x19408780488687 0x85c4a1494994c6))) (q (q (w 0x324056494f8ba2 0x1af453149598172 0x173c006811505f2 0x1af610c894f1286) (w 0x117a4a1c4150739 0x253e1eb83d5081a 0x1caa13cc27903fd 0x257631f863d0b0e)) (q (w 0x1fc24bbc0d71361 0xfcc17c49798b0e 0xbae175885087e7 0x1cb43b687a50d35) (w 0x18402f85b08d37 0x20345c588028b63 0x1f1449887c892fb 0x265612982f29303)))) (q (q (q (w 0x15ea4a5c94b10c1 0x15024cccb2d1102 0x209a4d7c545138a 0x10dc2a149b793fe) (w 0x245a21bc9af0f56 0x1fc2217c433085e 0x26da4e2c7f31466 0x97c2a149b79556)) (q (w 0x9542a149cf84b6 0x10e42a0425984b2 0x239400649e3886a 0x27a62ef857e91cb) (w 0x218a4fbc5df1471 0x251a50fc8570b0e 0x199c512494782e6 0xd9c0f282449447))) (q (q (w 0x5a44df41e584fa 0xd161a284a2848b 0x1ee2251c2d51349 0x6fc03b464b8c96) (w 0x269652287e080ef 0x61a512c54d000d 0x154c4fb41878aaa 0x52c453839293ef)) (q (w 0x25164a287e8944f 0x752515c3911055 0x732519c8e10312 0xa1c4a04a39831a) (w 0x16541bd88889283 0x20745d088d886f7 0x23643fb48899032 0x291619f83689477)))))) (q (q (q (q (q (w 0x1c2a2c9c59314c1 0x1c2e007800b001a 0x289e4d887a7144d 0x183a402c00f1009) (w 0x27e23b1c5a10ec6 0x118c41e49f98196 0x2840968878949b 0x2bac591806490f3)) (q (w 0xf540bb840d14ab 0xb54021899707ae 0x7fc3d5836694bb 0x2986043808304ee) (w 0x7fc1b382af03a9 0x199c1504a6194c2 0xebc22683d294cf 0x2a060f1854487a7))) (q (q (w 0x2a360e0827703fd 0xc46575831100c9 0x2ec1eb83d5081a 0x5cc03e89970756) (w 0x2b2424580c902c2 0x3262aa82d50086 0xebc1eb842d118d 0x155454680c91362)) (q (w 0x32624582d50086 0x2bac032827d14c1 0x29420b0c0a7072a 0x66c45a800d075a) (w 0xea41ea43ab802a 0x39c1d580a702c2 0x122c16a80430176 0x120452e41618192)))) (q (q (q (w 0x58606781610916 0x1c8441b86bf145d 0x119441d87610f32 0x11dc444861908c6) (w 0x19ec05e836b0612 0x6e44d884f509c2 0xe54053817f0336 0x265c05780bb0622)) (q (w 0x156c24582d50086 0x157406480cf000e 0x24ca053c1610706 0x1d9c18484f51726) (w 0x41c032417f806e 0x541ca81d50757 0x5fe1c1808702fe 0xe5401b819b0371))) (q (q (w 0x5dc0bf89b114aa 0xb5402180a701ce 0x32c06481610ab6 0xf42053c0cf01a2) (w 0x6e44d883ad0856 0xc420bfc0370336 0xc4616a80bb01ce 0xc444cb817714a9)) (q (w 0xf44594848b05aa 0x10c053817f0752 0x33c065848b05aa 0x101c21383f4814f) (w 0x28a2188c3c90702 0x7521e4c2d50176 0x1940cf810716f2 0xc441e8839515d6))))) (q (q (q (q (w 0x1c02180150752 0x34406481610aba 0x220a0cfc48b0792 0x254c27082f714e2) (w 0x66c1c181b91362 0x16ac0cf803702fe 0x1c2ad82d50086 0x157406480cf0196)) (q (w 0x5fe053848b02c2 0x67e19f84f51361 0x19401b83951345 0xc2417c82110432) (w 0xbde4d8834b075a 0xdc1ca83e704e9 0x7dc083819b00ca 0x67c17b827704c2))) (q (q (w 0x46c06882d50086 0x1574003848b0792 0x33c06580c902c2 0x29e31280a702fe) (w 0x3260cd81b90019 0x3241e280a70905 0x10c16a80f70172 0x32605384a302e6)) (q (w 0x20cc083c931106d 0x13d423b8463107a 0x157400383d10706 0x10d4215855b0aaa) (w 0x3dc05780c91386 0x29e053804305aa 0xb540218a3303fd 0x1cec3af80168193)))) (q (q (q (w 0x29e24580a6802f 0x2cbc47081bd0345 0x10c053828305aa 0x794245877281ef) (w 0x3dc1208235047e 0x2cbc47087a702e6 0x10c16a8a8d0506 0x3de292861e8087)) (q (w 0xad415984e515e1 0x20ec254884682c3 0x163c02b417f94e2 0xfec0918ae280af) (w 0x20b20cfc63b0c7e 0x79623b81b98722 0x161c41a41ff8b4a 0x269c433423f9076))) (q (q (w 0xbde4dd880a84eb 0x18f2188c4b11021 0x17ac40543c58b02 0xfd604f8a488793) (w 0x1a9405a80a114d9 0x8c409684030d12 0x118c379863b08e6 0x1e6427687b28143)) (q (w 0x20d42e6871687f7 0x103627687ff106e 0x236c22180cf1605 0x20ec0bf82ce884f) (w 0x2cc23a42cf8722 0x26bc0b18482886b 0x32c472803682c7 0x12ec4334037819e)))))))))) (q (q (q (q (w 0x18fc5008b3a8197 0x261c195896111f2 0x1b1c015866d0caa 0x2c006800f0da6) (w 0x280c34c452589f6 0x11044b0866b00a2 0x110622c83d080a3 0x157623184b11239)) (q (w 0x3c005800d1165 0x1c5e19882b88cd7 0x1d7e141855b12d5 0x3400587131209) (w 0x247c0ec4713801e 0x142c0a58a270dda 0x201433c81d70cd6 0x142e482864f0e26))) (q (q (w 0x13b43cd89070bdd 0x128a335c50b02ce 0xbf453344a38916 0x189452986f3002e) (w 0x34007800b0296 0x19ac276879b0a16 0x280434f84fe802f 0x2c35881ce8cd7)) (q (w 0x5c586800f001a 0x73c2928a0a839f 0x5c586862514a6 0x5e0a5850b0bde) (w 0x86c34988970685 0xfc43bf80630242 0x17342bb857907b6 0x2aac296870b0b02)))) (q (q (q (w 0x275c36986c70056 0xe4c28b84f10b4a 0x12c446c8805002e 0x1e6c007800d0016) (w 0x21e432041cf89da 0xe2c0e781950a52 0x12c42d284f108e6 0x275c36986c70056)) (q (w 0x294c30f80170726 0x145c276879b00f2 0x118c007800d0016 0x3720e7c4ed0f36) (w 0x235434e4343915a 0xadc505832b065a 0x2c369802b0646 0x73c586800f001a))) (q (q (w 0xade0e78b0d0caa 0x52a285c7170e89 0x136c33642b7856e 0x169423a85258dba) (w 0x14841538685013a 0xac30c861b0a46 0x49429245ef8d8e 0x225c1b9837708e6)) (q (w 0x1b4c363802b0c3e 0x14ec32885c511aa 0x3c0058705035e 0xe4c0e78b0d001a) (w 0x125802e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,17613853160288775911932482322849480708),(2,123706736435362),(3,136355080093915),(4,140203236188335),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,113261375987870),(12,1062978720179380399),(13,10201006085),(17,68725584134173),(18,3800358079344857653273),(19,1062978719441445059),(20,1085498367583641769),(21,106663500726279),(26,13423149193),(27,72846340961476385648615575),(28,106663836401810),(29,109414427410578),(32,145138219417609),(33,72846340961476386118508697),(34,11275534473),(35,13423018121),(36,8633923006041897058458),(40,1416267479735161054719661752277563620192206852),(41,15089778950057228369924),(42,139104127639741),(43,14315182367881767813124),(44,140754603065531),(45,1153054011597381808),(46,855787295844212909),(50,13691617436),(58,14942214005766452543494),(59,140200014897321),(60,139102046765214),(61,70125667467949220828823688),(62,106663500832914),(63,106664373272722),(64,113812473921682),(68,831929559864841930209755471897),(69,8523669551),(74,126457461932231),(75,13691822243),(76,69825901084719),(77,69826370789423),(80,37782326473707485906731012),(81,1270064574820999191),(83,110513066680473),(84,10403119253),(85,106663500800151),(90,1243008891927830546),(94,1144046262184312928),(96,8707921675158453280930),(98,1252017190694215698),(99,1252030385236402194),(100,574473698879455158262861996185),(101,1144052852273717341),(102,927842140230459543),(105,106663500832919),(108,878301993499820183),(110,1144037462735388731),(111,970578844264804520998457384985),(117,855784545655660693),(119,138553499295917),(123,58829375422499),(129,1845882509007569182479040422920196),(131,1080983765860016218),(137,986394981894971547),(140,1139543212648267995),(146,540402629820872239434103317201333550268471),(151,5503483933),(153,33852800861986789043453958),(155,1153025970560802971),(157,249),(158,139103926272127),(159,1053944575775580218),(161,9445818436616130519200),(165,113261778682014),(167,283757564930498568),(169,77379517452468584166269083),(172,140750106263711),(176,123707407655062),(177,1044962121640165574),(182,188180185373013794954013704196),(183,1801492629721169948),(190,1008894837821505688),(191,138553499271261),(195,8781690621113876734121),(204,1315075283132653602),(207,37782326401668583969128452),(208,94569275629730),(209,98967590576290),(210,8707782039930974535836),(212,12027741046407094935587),(214,69825900961833),(218,10847144907794861588519),(219,123707340300424),(220,138551887888453),(221,873802793664045225),(226,7600932357313507082386),(230,819750800968704162),(231,1148531166355374183),(232,1035927981128999074),(233,1035927981531660455),(234,1035927981531652258),(236,9445818437715239444640),(237,571987942156083236),(242,1135017065582313492),(245,1062978717293699247),(249,138554169589859),(254,574473698252265855907775398024),(255,1135017063367720980),(256,1153024871049322656),(262,77682376290324982141395107),(266,1058459173606678686),(271,918838790138970266),(274,12212095882857438904326),(277,62129789599789),(285,1080967826297438376),(287,1135035763588440154),(290,18777313034753681551416683047986184196),(292,16980377696),(294,2072593),(295,8389410861),(300,127558852419759),(309,9445872499602868265129),(310,1369121227842879528),(311,1117005968963780728),(312,1369155862660481064),(314,1144052859521712237),(316,72846340749790159054356616),(319,8389238857),(322,1080961229026328744),(328,163425616602532670644250787844),(331,972886383378260120),(336,9445818436615727816864),(337,8523287544602980450359),(341,571989591960371222),(347,1783538713814614119),(359,9298167939320496472137),(365,132506654941295),(373,1135033558256656420),(375,1085496717913481377),(376,860282098304696475),(379,1135035761172521014),(381,1148550407876067494),(387,1769969080590188548),(392,981886981737521210),(393,102816619602077),(394,1008916276083138632),(407,193137688850243785514731831302),(417,76775054542658520262819899),(418,1148521271623278765),(422,6863008542919232012345),(423,1139543211976884351),(424,56826228893425309376782393),(430,9445818436615929176224),(431,17114325172),(445,14315236413278399889412),(446,8855274924975357558894),(447,119860459299015),(450,12027736546106472456261),(451,4899495972),(452,4899520520),(454,68724980293705),(457,927837192025522216),(459,927842690590482582),(460,94569275646117),(461,13691822274),(462,13691846853),(465,495452590436900937),(466,1468216364308684866),(467,1468229558850871362),(469,7527086826525925015688),(476,1080987069898670280),(478,5369307206),(479,127006143865001),(482,15905824828),(484,1135030263614251062),(485,103366643867818),(486,1144046262788374702),(489,70126220865768382243831944),(492,140203907702971),(505,103366643802266),(506,50583641956371),(508,50033282621466),(509,8456454161),(518,1148479484744908854),(526,50033282621513),(527,188186834760201105790816354310),(528,8523489359),(531,132506654941337),(535,1040445327000658083),(538,50583038042137),(539,1044962120968954014),(544,72846082639502610794053768),(545,132507124949193),(547,12396644407632502292552),(548,71335294173754012357468323),(549,12396716473473078771788),(557,1008921229322191048),(558,633897843965317322347101356192),(559,1080987069898670284),(560,104465887043750),(564,53882177216562),(567,1144046262452387951),(568,59380205330453),(574,89620667891861),(580,100617462005910),(590,6913015815),(593,905316444572688534),(598,436899197137412125),(599,2271830445472209030954462866440196),(602,314474553079723567647203311620),(604,8389533793),(617,139103322218668),(618,140754602672239),(632,8389410893),(633,1769938845497073698),(643,1135039062929571942),(644,77380144848943669944123561),(645,58639802081279690998431798),(647,140200484651062),(655,69826169856038),(659,59929558401074),(667,9150666052577101668520),(680,8389451853),(683,11476992165),(684,127006881996971),(686,8389353545),(695,60480320782378),(706,1153024871250722991),(708,876621),(713,8389533773),(714,68727060521005),(717,13422370833),(721,139104127639708),(722,8389353492),(723,77380587593332631518388400),(724,139104396091548),(725,138554573168874),(726,130857655681133),(727,138554371817629),(728,138554573168797),(730,55617229322867031479206024),(734,9445651802879423799456),(736,117572721930475793989894150),(739,1080990366486749295),(748,1153061708514123951),(753,1148549312122437783),(754,6862531102530630680604),(755,1053965466496483421),(756,104465887043623),(757,1008906380478488630),(758,8389402701),(759,65966874479426261749942757783945797670),(762,1058458075168858268),(766,16980574328),(769,2064564),(772,21104029974469940420186047504741089284),(787,6577430605),(789,1008875041376698385),(790,1139540463198109884),(791,15033409553),(792,905332938790838430),(793,17047724158),(794,68726725288027),(802,9371981917425580884038),(803,15905824865),(805,819754098429468729),(811,1144042963649069167),(813,1144028117624897718),(815,1148550411970019503),(817,77380144844449415293264047),(818,8389091357),(821,314466089824020336221834379270),(825,1144037463138140328),(826,56221249213541613469909047),(827,1058449279075852442),(830,14351864145614343290884),(831,9445561724838488285292),(832,14499438098204019703812),(833,130857387499686),(834,14647012050793696116740),(835,57430913249739798144680103),(836,14794631044877875544068),(837,3252489),(838,3318025),(839,9445818463005818880127),(840,188181697009966716149051817988),(841,14610163604140780027908),(842,3219749),(843,3219787),(844,14351918195407746891782),(845,579387977797812130688010534940),(846,14610172612439680614406),(847,23575750731575332442406918),(848,1144052859925168254),(849,1787944446839660562),(852,3252503),(854,3219739),(856,1564799),(857,69826572542014),(858,188180185631299740482142339076),(859,3285297),(860,15704948835),(861,3252519),(862,8892389109849510027427),(863,117571651816631147593515012),(865,3285319),(867,106663500726277),(872,128651249950725),(873,106663500726289),(874,3187015),(876,3252551),(877,68726658179163),(880,123159329726664),(883,1071985918628880557),(884,873800593164091450),(885,9445746379021354344601),(886,8892344056810403340448),(887,8892393622247377756318),(889,8389353532),(890,1071986469458370723),(891,8707921669112951423148),(893,6174687299),(894,7248355348),(895,1135033558458400881),(897,8892344065607100440745),(898,6577119251),(899,139100771770522),(901,1053955574180593770),(903,126455917830257),(909,1148547113099509926),(910,131956831846527),(911,126456052408487),(913,8389091373),(915,106663500783767),(917,1135035763991068765),(919,140203907670206),(921,1071985916615409820),(922,1040432681274597526),(923,8486331036854419472534),(925,1135013769598091388),(927,1085496717511090332),(929,140200014946470),(930,873798394140835894),(931,59380540481577),(933,130857655943341),(935,855785096552472739),(937,76171182144862937220243660),(939,1071983718733037726),(941,131957100691583),(943,1085498367181136041),(945,9445818464107142906029),(947,846776247090700436),(949,131957099831405),(951,7248633924),(953,7969853728537095381128),(955,8389484612),(957,314474552489432260888930336772),(959,68725584248858),(961,69826572116015),(963,100617462005913),(965,15436513379),(967,68725987041360),(969,1144046259230531642),(971,9999974482),(973,981897980142665818),(975,9999974468),(977,571989592027619366),(979,113261375971486),(981,113262516822174),(984,1035941175671111782),(986,139651399532613),(987,819747501359702073),(1066,1135039063399309484),(1076,118760544854169),(1077,1071986469458452675),(1078,14462598659850004201478),(1079,4685936918816266256390),(1080,2089281327771555914135819929124868),(1081,123158724870213),(1082,69826370822199),(1083,104466155479194),(1084,12629004750034642023317240070635831300),(1085,14499483139698522718212),(1086,110514207400086),(1087,16980213949),(1088,132507057873052),(1090,4464575970687882510377),(1091,9372081028500267327591),(1092,1135039062526607418),(1093,1085496718316355754),(1094,69826572541994),(1095,6577414194),(1096,7248601124),(1097,6577266724),(1098,5302198277),(1099,14647012062340782800900),(1100,745477),(1101,12550856857),(1102,127007083274406),(1103,5),(1104,6912770084),(1105,843781),(1106,68725987041340),(1107,824258248953872534),(1108,1071985916682657967),(1109,132506722296015),(1110,104465887043734),(1111,140200283381914),(1112,127005875314838),(1115,9335137973273452019881),(1116,9445818437715440771232),(1117,1035932929870848162),(1118,68727060881444),(1119,571989592027619350),(1120,1958015),(1121,102266125508775),(1122,1040432131384615062),(1124,1071984270166646953),(1125,102816686727318),(1126,1085498367852232860),(1127,6912786470),(1128,140200014946454),(1129,1884165),(1130,8523669583),(1131,62128917127176),(1132,8389533788),(1133,127007083143318),(1134,62128917127200),(1135,128658296160306),(1137,104465886994601),(1138,8892375605648972603550),(1139,8560329682332281020552),(1140,1663173),(1141,2271904730338006148787891343589382),(1142,7248560201),(1143,15906611389),(1144,8389484636),(1145,8523096095),(1146,932356736383549611),(1147,103366643761215),(1148,8389492833),(1149,100617059377302),(1150,14315015698961427202052),(1151,132506654728361),(1152,130857387499689),(1153,129758144356554),(1156,8389484604),(1157,1040440927611838622),(1158,463924642386993193),(1159,68726054035529),(1160,1071985916682657955),(1161,508967238280945737),(1162,1044962120432017571),(1163,1071983718196240547),(1164,9335137999664952508592),(1165,8523751531),(1166,6174687305),(1168,12684599388),(1169,60480052191267),(1170,14832083004),(1171,1153060605445120093),(1172,62128917282889),(1173,1040451922728116382),(1174,123707340529817),(1175,77380661222657647476293690),(1176,8523751527),(1178,8523309111),(1179,8523702375),(1180,9445818463005818880111),(1181,6174761033),(1182,16040058942),(1183,4464440851153048338457),(1184,56630352240695),(1185,15906439365),(1186,900818889104695366),(1187,7010609521507941212313),(1188,70730241040197231972810914),(1189,9372026922632643141705),(1190,53332488462365),(1191,594281344819634416248291901576),(1192,62128984006692),(1193,15705358435),(1194,140754603040943),(1195,140754603090095),(1196,815238954064486547),(1197,119860189937733),(1198,1135035763991224380),(1199,12282224793),(1200,8389402653),(1201,127006345191593),(1202,1040435979809628329),(1203,8892402629444485013660),(1204,7382818854),(1205,8892402627797768020144),(1206,1058459725174702275),(1207,12684599404),(1208,68727060832347),(1209,1058450378654703779),(1210,8892371098750474960950),(1211,113261980008599),(1212,128654941069421),(1213,7181393970),(1214,1144046262183968822),(1215,9445818464106941358256),(1216,1080990364607701016),(1217,7248511044),(1218,4685981961960171184183),(1219,8523276319),(1220,499930348655099951),(1221,9445588750835372761196),(1222,8744810636617775857818),(1223,1058450378654703789),(1224,62129789821002),(1225,12617998495),(1226,855787295844212911),(1228,72846451511316645086986391),(1229,1062978720179642575),(1230,9445818463007429746864),(1231,9445579743636118282393),(1232,130857387548838),(1234,1135039058767880232),(1236,8634085152667758051421),(1237,1085498367583789254),(1238,569483248557709473859642834972),(1239,1044962120969011358),(1240,113261375897751),(1241,1071983718196175011),(1242,131403384914083),(1243,1053952272356966436),(1244,4464440855001540362265),(1245,1053942376752324662),(1246,990912327766794394),(1247,2292152470062705267505270049783812),(1248,884741),(1249,1044953874698936456),(1250,131957100445876),(1251,279255616248537126),(1252,819754099503210553),(1253,6174687309),(1254,6510231629),(1255,127558852403371),(1256,15121510078609214046209153087049875460),(1257,21103076649220553042591711637287256068),(1258,1008921229187940551),(1259,68726389317673),(1260,6510305300),(1261,572015983460802601),(1262,104465954168985),(1263,77378263064857770290020432),(1264,9445818464107209818285),(1265,15571149007),(1266,53332421525577),(1267,6510305353),(1268,1058472919582498986),(1269,1751945887061426180),(1270,12752183449),(1271,572019281995718711),(1272,8855473106448706035808),(1273,1085496718383702214),(1274,6107578445),(1275,1121525515335098537),(1276,8781690601870007148695),(1277,360328106927792153),(1278,8892344074404938457248),(1279,7248355364),(1280,69825498677327),(1282,5503524884),(1283,101167351931007),(1284,9335137998565172445353),(1285,927841590474686518),(1286,127007083389081),(1287,8560329686730864517286),(1288,1769960285570908164),(1289,8389402641),(1290,8634085102639039438944),(1291,900763910636969992),(1292,91882531750321765860360232),(1293,855785096552505507),(1294,1071983718196240559),(1295,1135043461243666541),(1296,328801260268757017),(1297,140203907670191),(1298,1117025214377189577),(1301,136352864600133),(1302,68725986779165),(1304,69826572066863),(1306,69826572148783),(1307,7584202769),(1308,819750801170038951),(1309,138550545621084),(1310,9445818463005819003055),(1311,40136872370201),(1312,68727060693040),(1313,8389533713),(1314,9445881487010712387759),(1315,9445746380121671401625),(1316,6174760986),(1317,8892344074404938490016),(1318,139652607492179),(1319,1085496718383702182),(1320,8560262138234951712904),(1321,1135020367473262716),(1322,7527100343922078220436),(1323,8389402684),(1324,170849024859902946555495235588),(1325,1153061708111863998),(1327,1153061708111470767),(1329,112162871140533),(1330,1751954682080706564),(1332,8301863583471933489288),(1333,132506923622601),(1335,76775423657685629755785274),(1336,123159933067357),(1337,571987942693027887),(1338,102265051635863),(1339,1085497268340744399),(1340,68725651308573),(1341,22971841336687916407193604),(1342,8523751503),(1343,8523309087),(1344,8560329690578685337765),(1345,104466155479210),(1346,7181320242),(1347,6936818014670272815186),(1348,139100973129898),(1349,140204712616106),(1351,1080961228892078247),(1352,14832607357),(1353,77380144857966264442429647),(1354,8892402629997260054577),(1355,69826169856062),(1357,8389353540),(1359,9445818464107210014889),(1362,8389492827),(1363,4685963945911656341586),(1365,8389484580),(1366,53332488216601),(1367,8389533787),(1368,8892393616749081526399),(1369,7248601156),(1370,1080966173539803194),(1372,102266796671027),(1373,21103766325435267800946992707302195206),(1374,1564852),(1375,8389484641),(1376,11208081511),(1377,1080992565509988461),(1378,17047126126),(1379,109963243257954),(1381,15905824859),(1382,127006948999314),(1383,7248633929),(1386,860289794953273506),(1388,8707921659766498492578),(1389,1067454278904684692),(1390,77380661222659848177696918),(1391,1080992565912174650),(1393,32946032764349313848573956),(1394,13691756731),(1395,1139539911093215405),(1396,8781708636061336690855),(1397,13691756725),(1402,140754603065503),(1403,56826302738952798155849876),(1404,465521072037501322492722258073),(1405,1080961229026295973),(1406,4464440851152175808532),(1407,1040440927007817886),(1410,1076489519061254295),(1411,127006949236919),(1412,113262516953269),(1413,16040583331),(1414,1144027566728003710),(1416,132506654793897),(1418,103366643867802),(1419,127007083389097),(1421,8781690619464139595927),(1422,140203907727550),(1423,84672664207507),(1424,860287595661549730),(1426,1148547113166889161),(1428,941365035351441603),(1429,8560212598639050645640),(1432,9445561728687853133984),(1436,8892402629446632571036),(1438,1135039063197188164),(1440,1139543212715376827),(1441,9372081025208846090278),(1443,1144052859521237054),(1445,12483518613),(1447,1144046262184001594),(1449,8892402629996791333040),(1450,1144052859522515070),(1452,138554573144173),(1455,1062978718233223341),(1461,131957099831356),(1466,9298212981914779746415),(1468,8707723493685574607012),(1470,9297996782744386895935),(1474,8892393620048757522607),(1475,990912328102264981),(1476,8781713157804248031390),(1478,1040440377319129251),(1479,1035930181091450982),(1480,1080966177365155952),(1481,1080990366889853055),(1483,129758144315567),(1485,1116992771199557683),(1486,1835025),(1487,128654941085809),(1488,1135030263882686522),(1489,131957100281983),(1490,1135039062526001245),(1492,1040435979876753583),(1494,9999892548),(1495,21103583714416332946942206356913963012),(1496,15503843494)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2468324,get4 s2468324 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2468324 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24fc0ef81930265 0xa9c1d280c5007e 0x49430e8a1108ca 0x1b1c2f7853b0e0a) (w 0xb6415b86d90d52 0x21b40d782bd1262 0x2c369802b065a 0x19442e2800f001a)) (q (w 0x2c3400b839311aa 0x142c09d826f039e 0x3c00589b10f4e 0x73c5868655001a) (w 0xaf40d787a28057 0x3140e28744818b 0x2c01586e90296 0x4ec137800f001a))) (q (q (w 0x73c58680170726 0xac03c873a8057 0xae005800f001a 0x16cc01587570f61) (w 0x12c447840c58ca2 0x1c6c385807914a6 0xec01587b10f4e 0x2c00784ed0f36)) (q (w 0x2e0628b0d001a 0x253a006c4a91251 0xe443df400f9386 0x1e61a4800a8077) (w 0x1952062c2d51171 0x15fa092c65104a2 0xb244ee41339186 0x64e11982848297)))) (q (q (q (w 0x222a0e2c3af1355 0xf642188bb115d2 0x21fc1b541cf8baa 0x175400542338ce2) (w 0x12c441e42518bae 0xade26f837e84df 0xd26572833506d9 0x5c40de80830436)) (q (w 0x2c2d0897f0a86 0x1144307888111fe 0x20e2a785cb0c2a 0x172c2bf82b713e5) (w 0x114447f800b0106 0x153c2e5897f0c2a 0x167c22b860c8107 0x19e4141808282e3))) (q (q (w 0xade20385768107 0xdde2e5859f0c22 0x1504214844308b5 0xddc04185cb0c22) (w 0x219a1bfc54f0506 0x32c31d43938c76 0xdfc2c0859d10ce 0xe02041c0831092)) (q (w 0x1fc005437f959a 0x7e203ec07d0102 0x1f203fc54f0506 0xafc3e4408186fe) (w 0xafc406437f900e 0x251c00543af8f9a 0x7da1ecc1c103d2 0x2a203c36701e2))))) (q (q (q (q (w 0x2b5412e8429866a 0x2063b380808887 0x2a0aec15d12b1 0x1522221c44313d2) (w 0x2c7a0f3c54103ce 0x110c2ee857f05e2 0x1d9c1b3808102ba 0x11fc07d408185a2)) (q (w 0x78c0f7854501e6 0x29c4a1808103e2 0x2954205829b15b6 0x20616886250b62) (w 0x47456689f90159 0x85c1b4867b09da 0x9dc0e089f713d2 0xb4400584430bbe))) (q (q (w 0x102c56d83b70ece 0xb4431285b114aa 0x3ce040817302f6 0x79c2ee85df0015) (w 0xa6c040817301e6 0xcd4179408185a2 0x5760f88a8081e7 0xe0403e81bd031d)) (q (w 0x15c42b980b90532 0x78e04080a71286 0xd041b884870cf5 0xf64005877302e6) (w 0x154c0e081e903da 0xb440f185410a92 0x25b401c41e38c4a 0x78c2ee8549037a)))) (q (q (q (w 0x20405c80a71286 0x11dc2d2895a8073 0xed401c41e383ca 0x5940fa840683cb) (w 0x79e067817301f2 0x118c41b82cf1041 0x8540f3848703c6 0x150c42a8b87076e)) (q (w 0x8dc2ba82190ae6 0x1f40de819b031e 0x2bc05c803903ca 0x189405382d10102) (w 0xcd408882f48073 0x2b341db800b0612 0x78e1be88608103 0x4ce2ed81330e35))) (q (q (w 0x6820f2c9e3135d 0x13840b141e78482 0x150a0f6c3b503d3 0xaa0e3c1c7136a) (w 0x11a2015c341067e 0x24d440941ef8a42 0xc9c32941f19002 0x86417c41f58b8a)) (q (w 0xb3e27b800a846f 0x2092178c87112d1 0x1a7a1bec8291262 0x17744d043d98252) (w 0x15e4219857c880f 0x173c2e8800a8887 0x11a6274800a88b7 0xdac1b882570509)))))) (q (q (q (q (q (w 0x11a6273846888ff 0x139e27a8a5f059d 0x13f207fc0ff05d1 0x1452122c4ff048a) (w 0x2cc2285c17b091a 0xc7c1ae452584f6 0xd762438514863f 0xa1218fc31f09a5)) (q (w 0x1761b3805d132a 0x1832142c5870fb5 0x27b21b0c61106c2 0xcfc1b7453b867a) (w 0x1764234455384f6 0x1e1c4af892a8ae3 0x5ec33c83708ae7 0x2b6056807c8aeb))) (q (q (w 0x24622d0c4630fa9 0x134443f45c584f6 0x17be4c087cc8bb3 0x74a320c91d105d) (w 0xed42a041d384c2 0x20fc50a88488cdb 0x2c1c19d81e48d3f 0x58e1da81628d53)) (q (w 0x223a363c33706d5 0x3440b046d38a2e 0x95e12b8afa82c3 0x14aa099c74b0265) (w 0x11ae30c863b08d6 0x1b76158825508d1 0x1ba643388870ca5 0xdaa065c0cb1091)))) (q (q (q (w 0x117212bc37104ae 0x297c234445d82f2 0x118c20e470b8cd2 0x46008811a883b) (w 0x1f2009c0130235 0x2e403e4117822e 0x2de05b807c8173 0x1f206ac0d500f9)) (q (w 0x43403e41118222 0x4362ed813280fb 0x7a208dc01d10f1 0x19a42854133890a) (w 0x1c4e31287e683d3 0x25845714717903a 0x1e4431f88f90b2e 0x169239dc4bb0e32))) (q (q (w 0x1cec38b40a18142 0x23cc27f473b9026 0x1d2e31187e68e8b 0x25c440c47579036) (w 0x1e9e2a88bae8ee7 0x10d23d8c0af0159 0x99400b47bf898a 0x5e421c815906da)) (q (w 0x156c3af86170b52 0x2a9200bc28308b2 0x24ec4074805956a 0xec409948258962) (w 0x189444441338e76 0x13dc49748558fce 0x236440c86670db6 0x204c389881d0956))))) (q (q (q (q (w 0x138c27a84ed1022 0x586166816090e3 0x2a9437987bf15c5 0x1e4426d881108c6) (w 0x15440b087bd0e32 0x1c5c09988150ff6 0x8b426285e4859b 0x1c66448863b0c7a)) (q (w 0x185c2d982830ce9 0x154438c85810c1a 0x20743c9867908b2 0x4cc40a85170c4a) (w 0x136c44788108c2f 0x21c428b86171572 0xb3414e8133102a 0x5ec33c80c48267))) (q (q (w 0x4ce099873a818b 0x282400bc649002d 0x4b42d242cd88b2 0x13c431d82310bca) (w 0x207428b84b10de6 0x1c40887e70c4a 0x185e3a581330a6a 0x2364188c4db0621)) (q (w 0x1f9c312881d1112 0x185c40a854d1032 0x19e437041338266 0x153c1418a9f0c22) (w 0xe8e2e183a28c2f 0x20741c884c514f1 0x4cc40787e70c4a 0x18fc2cc85e48b87)))) (q (q (q (w 0x9fc1c885c31306 0x4ce099880f103a 0x207409983111741 0x283c15841338e26) (w 0x170e32f84688623 0x2ae055815b0025 0x2ae055815b0021 0xb1419888cb10ee)) (q (w 0x174c02c415b8626 0x113c30640598cce 0xa1c54245e58a9a 0x1c4e14080648ceb) (w 0x2bac1b5836902f2 0x161c3e347198cf2 0x1d2e09d8a1e8e77 0x1f843e587938582))) (q (q (w 0x1cec3c982848f7f 0x2a5c13a47938f7e 0x21440a58323067a 0x2a9a3dfc79310b2) (w 0x8fc0bf827508c6 0x52c0db8573067a 0x1e4c01a87bf10b2 0x1efe19e814a836f)) (q (w 0x17945a147c78f26 0x16043c381a70872 0x1f1c0db8b590f26 0x1f1e584814a836f) (w 0x21c619c833b0015 0x6de3c981b70f8d 0x9d43e3c6b10295 0x1e4c5ac81b70cce))))))) (q (q (q (q (q (q (w 0xaf43118a1e836f 0x1fdc3f081b705ee 0x209e2c38826836f 0x212a43cc979036d) (w 0x161c2cc87a50f4e 0x222e24689fc9107 0x9d2420c5871081 0xc8c19e88b38caa)) (q (w 0x287c15e82f7116b 0x52c0db82850276 0x4ec50f82bd05ee 0x1e4c0db828510f2) (w 0x161c2cc869a836f 0x21e612886108f27 0xde1da83b7006d 0x22e624180cf03c9))) (q (q (w 0x3da03fc19b00fd 0x239406a40f78512 0x66e1da83b701ae 0x944005827b0c1d) (w 0x94433680d4918f 0x94454988c69197 0x12c405048c78cf2 0x212e2c3884a91c3)) (q (w 0x23c627784eb0015 0x157631b855d047d 0x1e943968609102d 0x18262c385970eda) (w 0x179422783570c21 0x59412885470f56 0x25e22f2c54d0762 0x1dac2f28817915a)))) (q (q (q (w 0x35c46545e58b02 0x15341d889150bca 0x122f2c8270ed6 0x9d2002c5470396) (w 0x1dac2a3c5d31182 0x22d440b45d38c6e 0x4943c948178c6e 0x18fc0b48405116b)) (q (w 0x199c17e884104ea 0x49c1b783670cf2 0x384071826902ce 0x2c01f841b03be) (w 0x6dc0d382ad055e 0xa42a48a1d050a 0x2fc06b80d10e76 0x17943b58637102e))) (q (q (w 0x245c00240298ba6 0x1384272800a800b 0xab6583802882d3 0xffc21081270f25) (w 0x2bf41e080e3029e 0x1cec50f8285007e 0x34415d854b0a9e 0xac412380bf0336)) (q (w 0x18dc485800b0572 0xedc1cf85e50ed6 0x49e32a82ad0052 0xfc0ef8a950781) (w 0x53c4af873a829f 0xacc15d876b0b02 0x179406b82b9034e 0xa1429f839f0ba6))))) (q (q (q (q (w 0x49c06b82b90386 0x143a014c029055a 0xa413a829d0012 0x142014c637055a) (w 0x1bc44a86510b32 0x1e3c420405180d6 0x197c11f843b09c6 0x1dac31b858109da)) (q (w 0xb5c14981a480df 0x2b940bd81790b0a 0x19e45c284570b7a 0x1443c9412784f6) (w 0x4cc093884112c2 0x160432a8935065a 0x18a401482f70b2e 0x91c2a68827050a))) (q (q (w 0x1dac2a7806f04ea 0xde400140518c6e 0x60c0618497092a 0x271c15286390602) (w 0x1c414382e905da 0xd2c276823f0202 0x18dc17b8597028e 0x1664396813f0646)) (q (w 0x1a6c18080fe8007 0xd0411f800b0836 0xc8c2cb863709da 0x271c0d588b30b32) (w 0x4fc14385870006 0x6dc028802905ee 0x1dac2a782850c6e 0x2eb414d40038646)))) (q (q (q (w 0xfc184873b05a6 0x77c0c8852912f2 0x6ac0ed824b0c3a 0x9d201fc82714e6) (w 0x18dc00180590d62 0x157441340038ed6 0x1c63b5854d00df 0x30e2cb89871169)) (q (w 0xa1c329803f027d 0x89201fca730656 0x108c2b483e30eda 0x48c24b849506f2) (w 0x3fe02584b70c7e 0xc08a88770fe1 0xa417b8935027e 0x1c431b84ed04ea))) (q (q (w 0x2c20d88ea8007 0x17c43b687a50006 0xcb4328803f0a6a 0x6dc2a680510caa) (w 0x9d43b5854f050a 0xa417b807109da 0x2392001c5870c6e 0x94433681171156)) (q (w 0x1b8420784a4807f 0xbd4572836108aa 0xc4638251007e 0x2a01fc5810ed6) (w 0xc01f83331156 0x113c005403f8ed6 0xbdc49a813e80a3 0xfc038c6370052)))))) (q (q (q (q (q (w 0xfe31b84ed04ea 0x1844080c43b0f1d 0x18dc01f823f04f6 0x160400188c71082) (w 0x22aa01fc76b04a2 0xfc005876b0006 0x258450080c2807f 0x18dc01482f70956)) (q (w 0xcd408a82f4824f 0x18fc03882fd029f 0x18dc093823f007e 0x40430640718976) (w 0x9d42768667047e 0x1dac2c0863700e2 0x42417a40718006 0xc8c192813f15ca))) (q (q (w 0x19427482750caa 0x183430784570502 0x160403888410cf2 0x18dc01482f70ed6) (w 0x1dac2a3803f0006 0x188c4bc40038c6e 0xe31b8003143e 0x2c13d88c10c1d)) (q (w 0x1c26f84dd04ea 0xc2c0863709da 0xa63b586790c52 0x53421180ff0f25) (w 0x19540928a490926 0x118c25885970ca2 0x1bc22c85c304ea 0x160431b8029047e)))) (q (q (q (w 0xc42540298ed6 0xa0c22c8508807f 0x13d4167406f8cf2 0x1dac2c0865f00e3) (w 0x18fc17e89de81ff 0x10ac015807104f6 0x199c01f80ff0876 0x13b411f84ab0ed6)) (q (w 0xae01488410c6e 0x23544b084af0a05 0x1304094863e81ff 0x1e9407f88f30f4e) (w 0x1dac2f885870b32 0x23541dd86d10b2e 0x18dc0158275007e 0x254c24e80291082))) (q (q (w 0x13f2080c03f0006 0x10f413a84ed1352 0xc4a986370746 0x872093c841007e) (w 0xa0413d83630e9e 0xd84306861105e6 0x140c4d4843b000e 0x18244798aad05ee)) (q (w 0x16cc44180c30646 0x9d432889610caa 0x16042c381270056 0x127431486d10ed6) (w 0x18dc0148841104e 0xc4a9803f0202 0xc8c4f682f6800f 0x1cec31b8655130e))))) (q (q (q (q (w 0x12743688883000e 0x258413a800312a6 0xfc31b80291082 0xc4a982750746) (w 0xfc0808637104e 0x18dc3a580078056 0x217c44688588053 0xfe44388508057)) (q (w 0x120a061c6230ff1 0x10cc1f8410181aa 0xd22093c5790afa 0x9541b3412982ea) (w 0x5364988832827f 0x17442bc820b1671 0x2ea406682b28307 0x66e146861e819b))) (q (q (w 0x10fc27e41a58a3a 0x203415e87e28357 0x18c02f84d683b7 0x1ecc39e80a08417) (w 0x28f2050c8670962 0x5ec2ba836f11de 0x1ea2112c27b0cf2 0x154c234423f9482)) (q (w 0xa1613e80648497 0x2d4a149c2d30ae9 0xa960ba851308b6 0x28dc2fb822714f5) (w 0xb3e518826c855b 0xad62a48b050569 0x1e52174c0d71609 0x153411f42f78b36)))) (q (q (q (w 0x24404987af05ee 0x21c41b5423f849a 0xaec1a88795038a 0x77c1e0839902f2) (w 0xe7c3b18aeb00ca 0x27cc33c8171034e 0x290c3d485cb149e 0x18bc048808d0126)) (q (w 0x8fc0eb86230f5a 0x5c63c4824d0f5e 0x18ea11fc5f90f51 0x18943d7432d8052) (w 0x1ebc17e89088683 0x1a6c16986250536 0x1a4025806702e2 0xd26026806b009e))) (q (q (w 0xa4196851908e1 0x1a6c046808f01ca 0x1a4025806702e2 0xb04026806b009e) (w 0xd261a083490f02 0x2afc3cc84db0f39 0xd24057869b0b4a 0x12c0b886250f5e)) (q (w 0x13c033806900d6 0x188c3d64349809a 0x1a6a1a4c7890692 0xd240c881711556) (w 0x19c034806b0096 0x1e241a0804d009e 0x6bc3a1878c82e3 0x24404681df034e)))))))) (q (q (q (q (q (q (q (w 0x12c0278171135a 0x19c034804d00d6 0x1e021a4c7890f66 0xaf4160878d0f7e) (w 0x4ec3d687890692 0x9343d743498f66 0xd862db8a36849b 0x1e340d387870f11)) (q (w 0x24404681df035e 0x12c0278171135a 0x19c034804d00d6 0x2fc244878886f3) (w 0x1e340d3808f01c6 0x24404681df035e 0x12c0278171135a 0x19c034804d00d6))) (q (q (w 0xd220b8c3790f02 0xaf43c687890f8e 0x1eb40b882c10f02 0x155450b41718276) (w 0x70c2a488c9073e 0x23404985b70f42 0xd262d981710f0a 0x1eca1bcc07708d1)) (q (w 0x5c43c283790692 0x16cc3af82f68693 0x5c43c283490f52 0xbf41e286128693) (w 0xc8c38c836908ae 0x1ebc14183490ca6 0x1e142b887b30c4a 0x18f21bcc67902e2)))) (q (q (q (w 0x5d417e845b0052 0x194c19181d906d2 0xde40ecc6790506 0x15c431287b30f5e) (w 0xd240b887850cf2 0x24c3c48349047e 0xd0211fc2bb0122 0x92a1a4c7a91486)) (q (w 0x24e4329424b8cf2 0x19543d94379882e 0xd2406283230496 0xafc3c4878102f6) (w 0x5c43c2823f0f1a 0x29c17b423f8576 0x1e7450983408497 0x14ba11fc789047e))) (q (q (w 0xe9400083730332 0x1a5418386c3119e 0x229c35386ab034e 0xa743a08701018e) (w 0x1e1405f88c5135a 0x1ac025804f02e2 0x2740338069009a 0x23c1dd80e501c6)) (q (w 0xbdc3c0823f011a 0x1e240b887850496 0x27616a8a46811b 0x1ba03ec07d00c9) (w 0xd843d94017802e 0x31e33786610f52 0x4641928a970d35 0x129c254879907f6))))) (q (q (q (q (w 0x156c166879d0a0a 0x5c43c2808f0126 0x12c063808d0f1a 0x13c033806900d6) (w 0x138c5ce40c7809a 0x1ea42fc85b70f66 0x31e0488093018e 0x16cc2e688750f65)) (q (w 0x22442c08007153e 0x1e2416881f90322 0x1e14141808d0f1a 0x19e4315400782e2) (w 0x290c3d4855b000e 0x23c04980c70f5e 0x18ba003c1710f0a 0x644448858100de))) (q (q (w 0xa0c2ad82d103f2 0x9343c481710f0a 0x1e742558500818f 0x197433086690f5e) (w 0x16dc3d983fb066e 0x31c3d485f90b66 0x23c04980070f22 0x22743d040078122)) (q (w 0xbdc0b88785000e 0x23e228800a800f 0x24c2fd858d0499 0x264c57f40918122) (w 0x1c0de81c115ca 0x153c141837713e6 0x1cba049c1710f0a 0x1e8c4e387b30646)))) (q (q (q (w 0x1e3411f80930f22 0x1ea400381a7011a 0x22a40ea40938122 0x25a42d9808d1222) (w 0x1c0d38093135a 0x19c034806b0096 0x1d9a063c04d009e 0xc343c482f9026a)) (q (w 0x1e1406388bb12ce 0x1c7c04887a902e2 0x26b44b485b3011a 0x12c00381a70126) (w 0x13c033806900d6 0xc8c58e40c7809a 0x1e443d189c70f66 0x26b44b485b3018e))) (q (q (w 0x69c046878d0126 0x1a4035804b000e 0x8fc026804f00ce 0xfea049c0910f52) (w 0xa1c3d1861f08c6 0x2343c6823f0f22 0x1a6c28c8007034e 0x19c034806b0096)) (q (w 0x25a2046c04d009e 0x16419b89ad09aa 0x12c00381a70cce 0x13c033806900d6) (w 0x24c04687b3009a 0x1e6202cc0910f52 0x1c0e08aa511e2 0x1e8401481710f0a)))))) (q (q (q (q (q (w 0x24c34d80590a3e 0x19c034806b0096 0x1c0d3804d009e 0x188c3c44007849a) (w 0x272a003c0070f5a 0x156c54f404b8986 0x13e31085fc809b 0x44408483e700c9)) (q (w 0x204202cc2190422 0x1952033c81d0de6 0xcc467406985be 0x188c3a8406b8062) (w 0x2463128778811b 0x24e27687610962 0x31e1d8848b1171 0x1b6c3bc40e58aaa))) (q (q (w 0x1db427687610c4a 0x24ec3b04119964a 0x24e3a8809309da 0x1da427181190ec9) (w 0x25c4048411980d6 0x1d8408c854d0ee2 0x1d74271876509da 0x1d4403587690126)) (q (w 0xb401983888123 0x1314156863c8067 0x15343b888d90b1a 0x1a1c2a485450b66) (w 0xbcc3bc85590096 0xec418486f90c4a 0x1d7403587690eb2 0x1d4430e83230066)))) (q (q (q (w 0xa7415582a70552 0x75c048877d005e 0x12e016803103ba 0x1bcc17e87970535) (w 0x5ba049c4630962 0x18fc1fb84bb0d12 0x2bc14d82fd15d6 0x1d2407080e30166)) (q (w 0x1de404987610ae6 0xbc37c82c50c4a 0x89c035876900da 0xc40ee819103be) (w 0x1c0258755005a 0x1f1c3a8404b8ea2 0xaf416087550e92 0x1df404687750096))) (q (q (w 0xcc3ae404b8122 0x1d34035876901ca 0x5741b3406d8096 0x59c18482d10536) (w 0x1d643a88323015e 0xaac15480e101c6 0xec458b8755057e 0xb401780330eba)) (q (w 0x1df403587690062 0x1d24025874d0122 0xb6046877500da 0x12ec3eb817b1115) (w 0x18fc4d2802f894e 0xc743f082fd0c7a 0x264c37b4031814e 0x60c013800b01de))))) (q (q (q (q (w 0x18ec01485810e7e 0x1f5c25d88d90fba 0x29c31284db0fc2 0x9c2d287d4804f) (w 0x2ec05c86250fc2 0x9e0538031015e 0x36c019c8e10fa9 0x12e00380a70e1a)) (q (w 0x21d400580f30699 0x15e44cd85b30bbe 0x155c0c88aab0fb6 0x12c27687e303ce) (w 0x9c31287e10536 0x29c3e8803105a6 0x16cc4c382f080d7 0xa41c588d50af2))) (q (q (w 0x145c29687050a5e 0x13b43f1806b0fb2 0x6442ab81e70096 0x9c312829b0fc2) (w 0xc43e8870d05a6 0xca013c007014e 0x1e9a018c0070e1a 0x1af40a387d30602)) (q (w 0x8c42c080290dde 0x1f74386863f0c76 0x1c27687e31262 0x23543ee802f005a) (w 0xc427687e31262 0xbe05380db0fb2 0xc425d84db0fad 0x29ac014403181b6)))) (q (q (q (w 0xc446c863b0fba 0x9e013802f014e 0x29c01386250fc1 0x11641128168804f) (w 0x2c5758200805f 0x139428584e108a6 0x11fa018c17b05a6 0xbc4fe40338416)) (q (w 0x11fa017c48d02f6 0x7a2025c371047a 0xbf45758453124a 0x5ec234833f06d6) (w 0x202c035c66905a6 0x1b601382bd0c4a 0x1452046c8d9100d 0x282c21584dd0416))) (q (q (w 0x11fc1b58b7902ca 0x1ffa048c04b04ae 0xd3428a84c7096a 0x244575830908a6) (w 0x202c0bd8715014e 0x2034169848d0c4a 0x9c2f882bd00da 0xdaa048c02d000e)) (q (w 0x27f454880938d62 0xb4c0bd8091100e 0x1894405806d101a 0x1b601382bd091a) (w 0x202c26d8aaf0ffd 0x1b433c88070c4a 0x18fa036c027057a 0x202c03682fd0792))))))) (q (q (q (q (q (q (w 0x24601382bd063a 0x1b440085eb09fd 0x3860b38027057a 0x384071c6251015) (w 0x38a070c027057a 0xaf438a80db11c2 0x2362071c007004e 0x201c312880b0792)) (q (w 0x60c2778a0a81df 0x116a079ca7706a2 0x155c07a8579019e 0x16044dd80f30532) (w 0x3fc47983d881e7 0x26ec5358803035a 0x8c42f887150776 0x23e207fc007005a))) (q (q (w 0xaf4400880b01e6 0x38c3ff80ef0c4a 0x29c169809101c2 0x122c01382bd00da) (w 0x28042cb80fe804f 0x13b440688f90c7e 0x1c5406d88e10ffe 0xf2407780071002)) (q (w 0x189440580a70fa2 0x1ffa048c4db00db 0x189440580910962 0x2034034819e8123) (w 0x1c540358493092a 0x202c048863f08c6 0x1ffc003806d0c4a 0xd9a034c06d09b6)))) (q (q (q (w 0x1ae19982f304a6 0xb9c17681230145 0x246557886080db 0x19aa051c83d10ce) (w 0x386016812512c2 0x38e30f863f03e5 0x64a077c3090d8d 0x2e457b40f384a6)) (q (w 0x5cc14080130022 0xcdc077813706d2 0x13b41698309115e 0xc242c240ef8cce) (w 0x1a8449a888881ff 0x1a416980ff09da 0x13b431286290cf6 0x84c08b40ff91e2))) (q (q (w 0x2c19983f305e6 0x46618483a9075a 0x2bdc08b80f11655 0x82410b82131292) (w 0xb4c19983f305e6 0x4644788309014e 0x23a45c3412382e6 0x4d624580f107aa)) (q (w 0x29d439389bd07a9 0xa6c0ce848301da 0x2bac26c8065026a 0x4d60bb848b05a6) (w 0xf5c09bc0ed0905 0x48c245813508aa 0x24d43224135944a 0x29c276815d8266))))) (q (q (q (q (w 0x18a4512812300d2 0x3fc09a83b1073e 0x2e1a091c6250c52 0xe7c1e784090826) (w 0x2894276848b02ba 0x129209ac4550c52 0x18453a84090826 0xf3c1cf815c82df)) (q (w 0xb4c09a80f502de 0x13b42458069014e 0x109c22a8629144a 0x1ae03588f0826b) (w 0x4d616981350612 0x5be05c872701e9 0x4d6091813501fd 0xec40ae814f0231))) (q (q (w 0x13b403480a7073e 0x29bc49a8b548233 0x9ec3038370829f 0x5c622f800b0dde) (w 0x5c4227842d0ea5 0xe6c1e7806b029e 0x29c1698015018e 0x2bac08c84ef00d2)) (q (w 0x18942768123026a 0x19545aa40158916 0x192035c4ed0dce 0xc8c132806b15f2) (w 0x29c07f827b06ce 0x540b784eb0016 0x2bac245862509de 0x561698123026a)))) (q (q (q (w 0x18a400a8a2501fd 0x1a8433d8092802b 0x182c1b3406b8c52 0x28441e409386d6) (w 0x1ac04983230caa 0x2a3c2a4856080d7 0xd9c049865904e6 0x1ac038833f06d6)) (q (w 0x29c16980db0c52 0x19ea035c0150c4a 0xdc45bc833f0c02 0x194139819d06ce) (w 0x3ec06780bb0016 0xeb41e3816f01f2 0xb4c314806b0752 0x99a035c6250916))) (q (q (w 0x2c106820903a2 0x15341cf83ad02ba 0x39c24140a18bfe 0x293430f40c78536) (w 0x29ba073c287126a 0x15ec4a980e705e6 0x13e421880c7046a 0x18041ac85ff0142)) (q (w 0x122c03480a705a6 0xa042a6801502e6 0x31c120805a8143 0x28427c848b075a) (w 0x5cc00a82d30502 0x31c11c836880b7 0x13e432a83ad0646 0x18a402d86a10cf6)))))) (q (q (q (q (q (w 0x54312848b05a6 0xa1c56f405b82e6 0x69c1c1886b054e 0x99c39383d110ee) (w 0x67405f80ed0156 0x31c24182350482 0x9cc16981770916 0x199c32c845f0a6e)) (q (w 0x1c4139833f06d2 0x29c169862909ea 0x19402d817700ca 0x1a4013806b02ee) (w 0x25c0d0405b802a 0xa6c24083cf00d7 0x117c03280bb01ea 0xdac1b3866704e6))) (q (q (w 0x13d424580a705a6 0x3a04bc071067e 0x286245848301da 0x39e14d819d0159) (w 0x47407380f100f5 0x2841d48481068a 0x9cc1b4866708be 0xcfc04b817700ca)) (q (w 0xb4c27a807109ee 0x1c4c33d407b8916 0x3d41b583670176 0x13e4240817302ca) (w 0x122c31483ad05a6 0x5402d807b0c4a 0xd9c17c865a812f 0x17c11c82350156)))) (q (q (q (w 0x1ac169829b002a 0x10ac07483cf0536 0xb4c06784f91386 0x16c03d848b014e) (w 0x122c2418097002a 0x4dc4e1405f812e 0x25c02f817309f2 0x54245805b00f6)) (q (w 0x2ec42bf814e80b7 0xbe427c84310872 0x33c07a405f8022 0x24342d0406b82e6) (w 0xd94133407b8c32 0x1ec46f85e112aa 0x236c241839f0a0e 0xbec19f848b01ea))) (q (q (w 0x1f7445e87e0812f 0xf4134850703c2 0x1584050800f06ce 0x1522007c6290916) (w 0x25c240800f0bc6 0xcfc17d8133050e 0x4402f82f900e2 0x9c05382d300d6)) (q (w 0x54312848b00d2 0x62414c805b00c2 0x29c0d081910316 0xf42007c05b00c6) (w 0x158201ec3951652 0x113422a800b171a 0x19644d9807080bf 0x1ae23f85610cf6))))) (q (q (q (q (w 0x15dc12e8071168d 0xc8c0e98b0b031e 0x1024035854d0126 0x17c1e88383082a) (w 0x3a401e816f14a2 0x18a40638483019e 0x18c312848b014e 0xb4c007829b00b6)) (q (w 0x199c13d8a44807b 0x3e40b984f90016 0x102c5c4405f8902 0x1ec46f82150afe) (w 0x26d40998507050e 0x184008800b07e6 0x5cc06780f880d7 0x17e1cf805f00d6))) (q (q (w 0x11fc33d84f700d5 0x154a035c0630c52 0x1ee00584f90cce 0x1ec4c984f702b9) (w 0x2e402f80f100d6 0xe7c1d883a9075a 0x16c007829b007a 0x122c03480a705a6)) (q (w 0x20ea007c0150c4a 0x5fc283863f0da6 0x214414386d2807b 0x5fc31f80671076) (w 0x230c399405b884e 0x24d41c9871b0bb6 0x20ec23180e30a4e 0xa1c17e817f0c7e)))) (q (q (q (w 0x19c143803d0762 0xc6c18c82fd00b6 0x189400a800f0612 0x27bc433400f80d2) (w 0x5642f881d10a2 0x125414382df1109 0x207c4298a4d04de 0xf65c987e3107a)) (q (w 0xf431f8b9304dd 0x1a405384e3002a 0xc200ac00f0c4a 0x5ec05382d30066) (w 0x85c47b40318c4a 0x13843ad86550016 0xc433480a309ca 0xb4c01780150612))) (q (q (w 0x3c26d800f0c4a 0x26cc590813e802b 0xec432885b30a92 0xb4c053800f02f6) (w 0x138400580a3002a 0x189427282d3005e 0x19a018c00f09b6 0x136c1d880a30546)) (q (w 0x9c01882fd0612 0xb4c017862500d2 0x138c00ac00f002a 0x16340f1400f801e) (w 0x156c1e740278c76 0xc65c78852805f 0x14ba019cb9b1035 0x18ea01ec1f30372))))))))) (q (q (q (q (q (q (q (q (w 0x2aac01e40038006 0x16e0168290807b 0x17e3ec89310fb9 0x21ea033c00711f9) (w 0x1c3494069800e 0x14e003805280d7 0x1d203dc0070d11 0x1a6203ac02d000e)) (q (w 0x1a72049c007005a 0x21b204bc02d000e 0x19f2050c02d000e 0xb434240a3805a) (w 0x31e01686808157 0x26fa071c02d0ef5 0xb44e940e7805a 0xb418340e9800e))) (q (q (w 0x3c601689ea81db 0x40a07ac02d1421 0x107a07fc02d000e 0x21ba081c02d000e) (w 0x2aea08cc007005a 0x2b8a08ec02d000e 0xb425a4123800e 0x1c2e04135800e)) (q (w 0xb45324137805a 0xb400389d0827f 0x5760038a7a829f 0x1a420b8c02d0d7d) (w 0x1c1bd4183800e 0x62e00386b48313 0x63e016800714b1 0x46e01680070235)))) (q (q (q (w 0x15a0c9c02d0489 0xb43d34057800e 0x1c1974199800e 0x1c470419d805a) (w 0x1e003816c833f 0x19a016c02d112d 0x2ac04b40a38146 0x686107806482db)) (q (w 0x214a0d6c9c90fe9 0x298c1f941d192d2 0x1e61a3807883a7 0x15fa0eac6970141) (w 0x7541f141dd8bba 0x77e06a873683ab 0x2820f0c87f0c59 0x188c3f541e38b72))) (q (q (w 0x115c094800a83d3 0x2362094cb5308a2 0x1634421420182fe 0x82e11d836a8413) (w 0x24a2106c25b1471 0xf32107c84702fe 0xce458d88710bba 0x83e107885e8427)) (q (w 0xbd2113c17f1275 0x81405141118222 0x15b414683e107ba 0x1b8a051c61f0ad6) (w 0x484082420582e2 0x53c02d4105813e 0x26004807080b7 0x76010801d08f1))))) (q (q (q (q (w 0x2a090c4b10659 0x21c438c414f89c2 0x8d6162845708a2 0x204211cc2d5133d) (w 0x7b4080423b926a 0x4061d8854d122a 0xcc41b5867900b9 0x1760bd82c90612)) (q (w 0xeaa080c4850201 0xa840ab81790f56 0x115c33c870315d6 0xffc091423d88a2) (w 0x13f431d863f01c6 0xa3c05140e392c2 0x55c12840a38c3e 0xa0c1b482a1153e))) (q (q (w 0x3863a280e082af 0x67211fc2170015 0x18420cec7451402 0x273c10e42418b96) (w 0x2c416987c0843b 0x1fac0c581030536 0x4bc057851d0a36 0x1bf447682fd045a)) (q (w 0x1c841c6863d0722 0x9162c6846b0322 0x20c2125c5230155 0x4b40ae424d91f2) (w 0x94e496800e825b 0x27fa12bc2830ae9 0x762122c58d048a 0x24c0c441d98b66)))) (q (q (q (w 0x9144104189946a 0xc8c32a883c848b 0x976068814b11a2 0x2bc23689210535) (w 0x2fc49f8afd0322 0xb1415888ad034e 0x1ac419e883c84cb 0x9960f4883904ca)) (q (w 0x1c84418817f01c5 0x84c5d442678c6e 0x4041d8848302d2 0x2a109c2c5090a) (w 0x26645a983e504aa 0x956030845b0b3e 0x230c12a851f1069 0x1c640d380d700c6))) (q (q (w 0xb1415888ad02b6 0x8d432782131066 0x9be19c816884ab 0x20cc1378255020d) (w 0x1ffa083c64f0426 0xa5c43b42138476 0x7a441c800f0762 0x20dc0a684850426)) (q (w 0x84e312883a829b 0x95627189311079 0x22b40c4841b12ed 0x1c8419183291752) (w 0x9544198655058a 0x95610984e3107a 0x95612a815b1021 0x9542f8814d0489)))))) (q (q (q (q (q (w 0x1ac4271883d0426 0x5a20a6c4e3107a 0x9160a6883704f6 0x2d4a12ac59700d1) (w 0x2bac31e84570b02 0x8a44dc426f85fa 0x57441087d504e7 0x20cc200854d0a9e)) (q (w 0x20e439088910a66 0x572148c13103d2 0x1c84148822d0986 0x160431d863d0262) (w 0x1f0433c861516a6 0x9bc149823b05b2 0xa46109814d106e 0x4c40ae822d04e5))) (q (q (w 0x9ce31d863d0802 0x1604094850d0285 0x8f43ea89fb04e6 0x10ec22c8821008e) (w 0x1f0411d82d90522 0x1c84122826f0526 0x19e410981e91072 0x4a6460814d106e)) (q (w 0xda20ecc2d103b1 0x14ba0f4c28305a2 0x4fc03488ed045e 0x2c409fc6e30dca) (w 0x9fc23b812f0112 0x1f54390839104ca 0x208211dc25d0f82 0x53427d823b020e)))) (q (q (q (w 0x41e10981290ffe 0x5e454b88811069 0x7a437688330646 0x2d4c30a826f0a9e) (w 0x8d4083828303b2 0x19e410981290ffe 0x20f2083c14d106e 0x10a2083c10709c6)) (q (w 0x41c3f541298666 0xda40bc8284820f 0x536338887f0466 0x1f20bcc411056d) (w 0x16400583e511ea 0x49a02cc2170422 0x1c8c0cc407d8bea 0x7662c6824c824f))) (q (q (w 0x1c8c53f8a2d0331 0x28b409341999022 0x20ec538832c8427 0x8ce2b38625020e) (w 0x8ee333895700e1 0x2354390815b0331 0x20ec41981071062 0x5fc0c941998c4a)) (q (w 0x28b42ca8071048e 0x52c0ad87c11022 0x66441e840d067a 0x8cc08388310e42) (w 0x56e312883b053a 0x66641d81070401 0x189441d810704cd 0x56e0ad8009107a))))) (q (q (q (q (w 0x15220ccc6250331 0x86430b81cd0102 0x172c00c85790aee 0x5fc31d408194d6) (w 0x20dc08380810b02 0x20f449a88110332 0x56c3ff86251076 0x1e6a040c233106a)) (q (w 0x288c33381cf15ea 0x66441b85cb0102 0x84a040c233106a 0x20ec08388310e42) (w 0x66604088330c4a 0x1643cd81091199 0x25cc5418877042e 0xc2411988350252))) (q (q (w 0xf941f5807c839b 0x16040918577023e 0x5fc2a888f90c7e 0x20ec08388310e42) (w 0x73411988351022 0x20cc46a81991022 0x56c3ff89870102 0x1f611d883d0c4a)) (q (w 0xc2403e899308b5 0x261c46a81991022 0x8cc41a823b107a 0x204419815b0ffe) (w 0x20dc08381d880fb 0x1f6312883b00fa 0x8c4365894d0605 0x26619580988103)))) (q (q (q (w 0x14e429e85210749 0x1c412f8a8a820f 0x1f43f541238cba 0x101c438896280fb) (w 0x6d4036415b8386 0x39c003850280db 0x39e1c18ab2800f 0x1ec11682310a61)) (q (w 0x186423380b50d4a 0x2a0ccc47308f6 0x1a8c03541b5875a 0x30e06188648387) (w 0x19a0aac15502f9 0x13b403e41cd82e2 0x766105836e839f 0x2941f083dd00b5))) (q (q (w 0x11d4059818e80b7 0x2dc05640a588e6 0x1f40bf8a488167 0x2504405417f89da) (w 0x10942e4420190a2 0x6c60d88923119e 0x1cd2105c3e30931 0xce41a1421381ae)) (q (w 0x4ec2b1423391f6 0x91609d8564847b 0x213a123c13b0abd 0x4ec3fa424d8276) (w 0x99609d848e84bb 0x218a133c13b1055 0x4ec33d426f8276 0xa1609d885c84e7))))))) (q (q (q (q (q (q (w 0xb5a148c13b1011 0x4ec42b42938276 0xa6609d8844852f 0x28aa150c13b0fbd) (w 0x4ec01942a78276 0x4ee09d81ac8067 0xac416282cb01b9 0x2ce39380b2835b)) (q (w 0x217a154c72710f9 0xd343ab42ab8dfe 0x20e11d8082855b 0x25d202cc21900b1) (w 0xb4452a41018202 0x7162ea81c48433 0xe5a00bc671002d 0xce447142b1858a))) (q (q (w 0x7e00f818a856f 0x10a0c5c021031d 0x19c418f40438aaa 0x1e603c8adc831f) (w 0x89a164c06108b9 0x18dc4ae42278922 0xb5e25883f4859b 0x55a107c491041d)) (q (w 0x40d4415785a2 0x6a620783788003 0x1f216fc3e900f9 0x13ac03e42e787de) (w 0xbc61f6807c85db 0x1f2179c4c700f9 0x132c03e42f78992 0xbee26d807c85f3)))) (q (q (q (w 0x1f2181c4dd00f9 0x13bc03e430789be 0xc66266807c861b 0x1f208ac11500f9) (w 0x127c03e410f821e 0x42e085807c8637 0x1f218ec4a100f9 0x45c03e431f899e)) (q (w 0x44e089807c822f 0xfc203ec4a500f9 0x1244009432b8922 0x4624880108027) (w 0x55a0ffc46303fd 0xb1436e41578a9e 0xf62b3803c865f 0x52a138c2cf04e1))) (q (q (w 0xc420a5c78704c2 0x1ae444741c98392 0x296c3c5888e84c3 0xd7c1308661039e) (w 0x2fc03c4261839e 0x4ac04b8151028e 0x28c17182070156 0x2a2c24a87e7051e)) (q (w 0x88c1ef83e100b6 0x26442968203030a 0x1c440e785830ada 0x16cc14e861d0c36) (w 0x198419e865d0872 0x16c27387f080b7 0x48c55c405b8cc2 0x984330805b06be))))) (q (q (q (q (w 0x16c4b887f680b7 0x31409d405b839e 0x16c3f940798c96 0x16e11d84e30fda) (w 0x1f2051c0b10315 0xcc30f40ab9696 0x2fe25e84348067 0x99a091c04f0e95)) (q (w 0xbb40054147923a 0x45417a4151861a 0x81e4ed8290830b 0xc3c5a0831b05e9) (w 0x4c00880b88447 0x4e027826e8023 0x13e13d825f0c25 0x97e17982f900c9))) (q (q (w 0x5c2130c3b50701 0x94450e41718336 0x25dc159419b8016 0xae40e5816884df) (w 0x9be5d4826e8573 0x1452167c10f00f9 0x322179c67109a6 0xa0c043844f10f2)) (q (w 0x12ac07040878ab6 0x163c2dd80068193 0x9a42fd85f90b22 0x59c095814906ce) (w 0xc8c222892911ba 0x4ae24381ec800f 0x8e20a4c2f10aed 0x8a40c141ed8642)))) (q (q (q (w 0x18f42c985f70f06 0x17ec134867e85f3 0x111427d87f704e6 0x9f412186ea8623) (w 0xc6e06784a28487 0x12fc0c182290c79 0x17ec2dd88d90982 0x14ca190c4451226)) (q (w 0xe3c360851d09e6 0x8a40c18271121e 0x1c4449a815c8453 0x9c61fe81310ff2) (w 0x18ec138822d13fd 0x1f9402d87f70c7a 0x4c411485fb0b02 0x16040eb863b0c7a))) (q (q (w 0x1fe42dd87f70e22 0x1fa43f9813b00b6 0x236426282f88453 0x16040eb87f70452) (w 0x4ec02d87f90fe6 0x192114c7e50e22 0x19c417982c90822 0x2af40a642c989a6)) (q (w 0x90c24382c8829b 0x8a409d817b0ce2 0x15400386548487 0x8a42c0891308de) (w 0x90c3f687f30fd2 0x1c4406d805b0ff2 0xb9c03e40558576 0x43c11b8145016e)))))) (q (q (q (q (q (w 0x1fe4072870e816f 0x1543f9813b00b6 0x5dc18f80b680ab 0x2c10a89e8816f) (w 0x8a6325825c842b 0xa0c2d4866f03d9 0x1474116801e83db 0x1fda11bc52b0a66)) (q (w 0x8a402a81ed0c8e 0x25bc2ba42438276 0x7b43fb82430fda 0xaec2c080550506) (w 0x1e202ac2290276 0x1e602d87f90d62 0x1e603c8a570fd9 0x1fdc18789350fcd))) (q (q (w 0x1f9402d87f900f2 0x90e55e88b680f3 0x1fb41218a570fed 0xaec14180790aea) (w 0x1fca03cc13b0452 0x1fb2164c0790972 0x18fc25882c905f6 0x19c417b864c8593)) (q (w 0x155446b87e88673 0xa7c083433f8276 0x1fbc2e386531432 0x1b643628041067e) (w 0x261c04b80750d16 0x8a406d81d714fa 0x4ec02d87f90f06 0xdaa03ac7e50fe6)))) (q (q (q (w 0x21d419187e7061e 0x5e417941078ca6 0x16cc237814d00c6 0x5ec3388487020e) (w 0x8a415d80750fda 0x4ec02d87f900f2 0xa7e3f282c90fee 0x534268817906b9)) (q (w 0x16c15d85b308de 0x8a40bd80790276 0x41c16487f70ce2 0x8a415d817b0ce2) (w 0xb243fb805b0ff2 0x16c56241078fca 0x15041cf8944829b 0x16cc2e380e502f3))) (q (q (w 0xa7c08387ed029a 0x4ec02d87f90452 0xc8203cc0790fe6 0x41e38887f70b1a) (w 0x24c03383010101 0x22c46a89870b32 0x1fdc2a884bb11f2 0x15d43f687110486)) (q (w 0xbf415d82290506 0x1f9402d87f900f2 0x26120a6c7ef0276 0x1fbc0a687f30b8e) (w 0x5363f2805b0ff2 0x1bac326827d09a5 0xaec121429f8ce2 0x90e09d807905fa))))) (q (q (q (q (w 0xf0c1e080730709 0x1a3435b804104da 0x1b2c36786cd0daa 0x21d411585f9060a) (w 0x16cc03a81788083 0x75c3f484450082 0x18dc0a6853501b6 0x90c3f9805b0ff2)) (q (w 0x1e417e829f0fda 0x1f9409d822900aa 0x4ec114814d01ca 0x10c04280868083) (w 0x186427881988087 0x10c3f48391123a 0xa0c2ba87ed0976 0x15411480db0576))) (q (q (w 0x4ec0a682fd0e22 0x1e402087f70602 0x1fcc0208a3a8087 0x9c42fd40738086) (w 0x18e417c85bb0306 0x1c440eb80730986 0xbfc09d805b0ff2 0x1f9402087f70602)) (q (w 0x10e02187f300f2 0x4ec0a680e50451 0x163455282fa80e7 0x1043fb87f300eb) (w 0x4ec11482bb04ae 0x1412043c07905fa 0xdac2fd81670c72 0xa0c3f98273088a)))) (q (q (q (w 0x1e417e82bb04d2 0x4ec02d80410fee 0x1cc3f480870fda 0x184421d850281cb) (w 0x9cc0b382510a9e 0x3941b48367128e 0xbf402a82290576 0x16c020814d00f2)) (q (w 0x1e604387ed0276 0x1fca072c54f1339 0xd641aa80e5020e 0x1fe4020805503ae) (w 0x21c3f6813b00b6 0x4a40a680730fd2 0x39602187e700f2 0x2b0c083c5dd0291))) (q (q (w 0xaec3f983110192 0x53402a822901b6 0x16c3fc80410fee 0x1cc3f480870fda) (w 0x10c3f380790252 0x9442a0404181ca 0xedc020854f00ab 0x4ec03c83350252)) (q (w 0x10602187e7029a 0x1e0c4c381e30ca1 0x1ce2dd81e28087 0x4a40058ae50221) (w 0x15dc17882e705be 0x97203cc0190dea 0x61400540418082 0x1e400c85dd0252)))))))) (q (q (q (q (q (q (w 0x87a03cc30f0033 0x8445af8129063a 0x1f40af8214810f 0x39608382df15b2) (w 0x21a088c71f0b69 0x5cc18d40878886 0xddc4ea82408277 0xb9c2bb414d93e6)) (q (w 0x59c4b3811682cf 0xc2400c4179821e 0x181430083688033 0x7e42ad8046830b) (w 0x2764423419983ee 0xf5c154804483c7 0x116433681871366 0xec424285d70a9a))) (q (q (w 0x91c38f81fa83ef 0x77621781dc83f3 0x15bc1f083df02d9 0x7a0fdc28f05c6) (w 0x45422d401f8302 0x2a44c6417982f2 0x118c4fa418188fa 0x87e181800a842b)) (q (w 0x19a114c2df0831 0x28740b4422b82e2 0x177c0b442418762 0x118c33a42418482) (w 0x43c1f9821e8487 0x97618385a90c92 0xf8425981030a59 0x29241fc81fb0ad2)))) (q (q (q (w 0xa3414782e50936 0xc9c28c8463150a 0xfcc0a841fb8652 0x9b618b810f04d3) (w 0x2922138c1970a59 0x9c214fc475020a 0x2138c5190b16 0x40c36a80f11126)) (q (w 0xaa6233846500ce 0xa7a0a5c14b02a1 0x1bec016429f88c6 0x654449402d8c3a) (w 0xdd40ea40018002 0x11cc249812511aa 0x118c3a2811d139a 0x28a0eac4a9023b))) (q (q (w 0x41410540a3817e 0xa1c01686af0dbe 0x11d444c82150c3e 0xb623184730716) (w 0x2fe0f7824b0c3d 0x168a082c61b158d 0xcd432682f50212 0x18943f94109861e)) (q (w 0x82e3128b9e83df 0x5a20f7c63303de 0x24d43f38a89042e 0x92e31287e5157a) (w 0x1600282e90571 0x1ee43e78a3f0fd1 0x9143548005073e 0x92c0b0815b0482))))) (q (q (q (q (w 0x1c72002c1ef0c4a 0x42411f41ef8c4a 0x1fe400281ee847f 0x134c11f40058c4a) (w 0x19c40948ae71512 0x1fcc00687e883df 0x844043400d8fda 0xc7c18c85a300ca)) (q (w 0x7ae0f58150810f 0x846187826d0b46 0x42416782f10015 0x21c32185a304d6) (w 0x7f41b181f88213 0x25cc5738a890346 0x110a0d1c247061e 0xd4c1ab81290222))) (q (q (w 0x42432680790346 0x1f92043c30f010e 0x11c0438133126a 0x27143128005001a) (w 0x1ab4039400d8c4a 0x1d1408e829f0ca2 0x7aa039c7ed0952 0xb6418780730212)) (q (w 0x2402043c567000a 0x345c986510b66 0x363128ba3010e 0x22fc143832500d9) (w 0x1ca036c9ef0f46 0x142b382d90c4a 0x18943f98b9f0422 0x118c2548a8680e7)))) (q (q (q (w 0x10c356829e810f 0x19ca021c4a9130e 0x1400680730c4a 0x1ce16c8042801b) (w 0x1e205bc30f016d 0x1cc05b870f0b46 0x1f94002800d0492 0x18943f9820b0c4a)) (q (w 0x1ce49a8042801b 0x1ab435d806d0fcd 0x1e0c4c380a1012e 0x7c403981d714fa) (w 0x19cc002800d0082 0x18943f28005001a 0x1aca006c6250fe6 0x56c38e404185ba))) (q (q (w 0x168c481406d801a 0x21c08a810f0016 0x1c1c544821700b2 0x1fb43f3830f0662) (w 0x14006806d01ba 0x122c4344005973e 0x4ec47d81b4801b 0x2a22006c0d1001a)) (q (w 0x7740f340598662 0x17a2036c5570886 0x189400240738646 0x1e643880cc800b) (w 0x143f9406d80da 0x21c413740058c4a 0xec418681e4816f 0x143fc40cd8aaa)))))) (q (q (q (q (q (w 0x223a002c05b0c4a 0x189400241099572 0x44447f81688223 0x4ee47f8150823b) (w 0x118c3f689e50fd1 0x47608e81110276 0x94430a818700a1 0xec42d3887f02b2)) (q (w 0x153c141866f023a 0x7bc08440518222 0x14442414085810a 0xcac04a81e101b2) (w 0x24642bb845708a2 0x16743c5808508b6 0x5d419d836e810b 0x2c2288918812b))) (q (q (w 0xb2c15b809508b6 0x3662ce82830cde 0xa0c06c808505f5 0x216088801700a2) (w 0x129c23983910fd1 0x118c30f8ab91682 0x187c2c0810481b3 0x254c17d846301b2)) (q (w 0x1440888017010a 0x6440d3819881b3 0x1fa43f788930a3e 0x254c00b82830fe2) (w 0x14408880850596 0x44411d87f901b2 0x63c52581e0802f 0x5ec0f682d5090e)))) (q (q (q (w 0x171200bc111002e 0x16742e88b970dc2 0x56422d408582a2 0x169c43f859d009a) (w 0x136141855b0cde 0x1fb206cc2b702a1 0x134042410583aa 0x159c2f88104810b)) (q (w 0x4160888017010a 0x2124084c9e7105d 0x8ec0268085020a 0x14409e80170222) (w 0x1894088823b0ff2 0xc3c12e8338802f 0xec418689ae809b 0x5b2028c1c50a9a))) (q (q (w 0x1d1407b809f07c2 0x27640ce8a490926 0x49432a84a908c6 0x1c44042c6510b7e) (w 0x37400285f103aa 0x1fb4002823b002e 0x27e002823b0ff2 0x16a207bc5bf0ca1)) (q (w 0xc3c11182f5021e 0x4141768128820b 0x73c00280dd0266 0x163128017013e) (w 0x2b3c1c8892708e5 0x27e18787e908c6 0x5a206ec1010cad 0x3742b68581009e))))) (q (q (q (q (w 0x164101864f0ce2 0x19c404f84590a32 0x1952027c7f10fca 0x13c3f3871103f6) (w 0x5c3e787f1000a 0x16612187e6809f 0x1400b8293069d 0x1643f8409f853a)) (q (w 0x50c0b44059809e 0x27c0bd8059061e 0x13e02780050ce2 0x4a4005817506d5) (w 0x16e02d87f880b3 0x115c558404f809e 0xbdc19c81e106b6 0xe2c0ca81cc813f))) (q (q (w 0x16a43b7852d023e 0x9c42c4809f0b02 0x1340998711069e 0x13c3f88519000a) (w 0x5e00b87cf00b6 0x7841ad84570d1d 0xdb2026c6710c9a 0x17642698281054a)) (q (w 0x19c41a78abd009a 0x5c02d80050b3a 0x239a002c6250222 0x98200bc2830a9e) (w 0x14301404d85ce 0x2acc117801e809f 0x23c5a9401f8a5e 0x2540cc845b037e)))) (q (w 0x16e33c82830596 0x116428a82ef02d1 0x22040bc408f890a 0x14940b4409f821e) (w 0x2fa06ec67902f6 0x153430640bf88c6 0x4940ce410188b2 0x1058caa)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1468230109948616739),(1,128658363621468),(2,253),(3,3813548605808535233457681032478724),(4,17114652855),(5,13825851550),(6,110513200898201),(7,905323592807555193),(8,54709723211336026663592027),(9,1015928),(10,9371851313037259776121),(11,1085494516071604360),(12,8707921675709484277850),(13,10201006085),(14,6174687237),(15,31133455759226106819182620),(17,68725584134173),(18,3800358079344857653273),(19,76775644820453927817166940),(20,15704498285),(21,9298240005711567224874),(22,32040150196007318933921822),(23,72845750562080487003160745),(24,1144040761673039974),(25,837769594302906450),(26,13423149193),(27,8892375605648502759575),(28,594282856382804848253833912473),(29,109961363890200),(30,138551887749156),(31,9372081028507380973679),(32,4685981960308085186603),(33,4685981954812540305463),(34,11275534473),(35,13423018121),(36,8633923006041897058458),(37,77380107959948125895196832),(38,1058472919180009562),(39,180),(40,132506654941274),(41,1842014031989407748),(42,1085495069048881310),(43,1747458785141817348),(44,77379554418014326361620654),(45,596758434229893680798989844632),(46,8301877106917078532249),(47,1080990365681442856),(50,13691617436),(51,1747438439814627332),(52,1769956437951479812),(53,1783467236833591300),(54,71032915126884465852588185),(55,1085497267669508265),(56,2089134),(57,100617461162023),(58,15100518513),(59,140200014897321),(60,1040444775969775769),(61,1805985234970443780),(62,120959836307546),(63,72846303856305310170136739),(64,14315164346890483900474),(65,1085496718316085374),(66,4685954933214776082436),(67,846779542806470747),(68,831929559864841930209755471897),(69,8523669551),(70,1080963974516408374),(71,9445818462457204277449),(72,1144046255204180059),(73,213860246470686),(74,9445746376822800908447),(75,217708537167902),(76,69825901027375),(77,69826370789423),(78,9445746380121671278745),(79,1085496715363180634),(80,215509513912350),(81,29319476702455411679371285),(82,27808319315341636364550148),(83,110513066680473),(84,10403119253),(85,990902981179383898),(86,873787398487720084),(89,873787398689079449),(90,1243008891927830546),(91,127007418941623),(92,873797844385079445),(94,1144046262184312928),(95,14647178715318137798660),(96,8707921675158453280930),(97,17046683768),(98,1085491218006483097),(99,1769950939722170372),(100,572025878663094296),(101,1144052858850623581),(102,127007083274330),(105,106663500832919),(106,106664910143639),(108,12282306650),(110,1085491217603944601),(111,970578844264804520998457384985),(112,572025878663102488),(113,572025878663102468),(114,584378731457988515900660482138),(115,13221331047),(116,314460346836157933512206548996),(117,855784545655660693),(118,216060678782980),(119,9408924947918552891545),(120,213860581916676),(121,131953275003048),(122,216059605172228),(123,8523702351),(127,27505792811625736690745348),(128,77380144857966264375320777),(129,2804202359321729925138),(130,572010485164490806),(131,1062978720179544154),(132,1144024264971395163),(133,87421711769690),(134,9408897950511454011578),(137,873787398823305306),(138,102815008776282),(139,873801142919979098),(140,69825901371483),(141,22972025817643301749407765),(144,15704498267),(145,15704457325),(147,314474552710730139378796167172),(148,13825990843),(149,1044962122244055193),(150,2804179850669911613444),(151,5503483933),(153,1523770),(154,4686036006804161781764),(155,1751970081485447198),(157,132506654679130),(159,101854804536431869893427204),(161,9445818436616130519200),(163,109959216595026),(164,1071986469458534490),(165,100617461899354),(166,596758434229925232388351787184),(167,15100919966),(168,1425498),(169,77379517452468584166269083),(170,1008894837687255191),(171,77380144848956313455468713),(173,129208119910569),(174,2804179850669911670788),(176,15100993689),(177,1044962121640165571),(179,1071986469458436186),(180,1843374),(183,65289152424652422851592345),(184,14352008287193919873028),(190,1008894837821505688),(191,140204645810202),(192,71637488735172819424575637),(193,22971398560786952654913540),(194,8892398124745547546808),(196,38388006967732546490843140),(197,310772565826306066),(201,279803768724029696221240303620),(204,72844569826326987182211224),(205,8892371088304913178782),(207,68725583839236),(208,1058458074095050908),(210,5503410211),(212,77380144781388024588001342),(213,62128917282895),(214,9371954900226870132795),(216,906210194052764332745143205923),(219,1135035760232996921),(220,138551887888453),(221,873802793664045225),(225,22971214012270425875300356),(227,1044962118888358051),(228,1044962119492493475),(231,2089050),(232,1144040757645918246),(233,918837140468916378),(234,572018732441542747),(236,77380107748276743714439328),(237,9371765736944067092537),(239,8486376073401455673506),(241,1135030259721920532),(244,9445818437715709305001),(248,1008908583327228000),(249,138554169589859),(250,69825901060143),(251,1085494518890438831),(255,138551887618068),(256,9298194941127789527099),(258,12433546894731563515908),(259,6715186865960832000041),(260,1080987064260730976),(262,100067035119783),(263,9298240000213807489097),(265,1040432681274597535),(266,745549),(268,918833841128571028),(270,8634121188614757245090),(271,123706736361562),(274,72846082662024456281907353),(275,138553498230857),(276,71335294317884045786644570),(277,242661033483439002996114161668),(281,9371954896378042433595),(282,1085491219281666229),(283,3984839030880432619548),(284,9445579739237602009241),(285,2089201),(286,128108541313192),(288,1058472921126215863),(290,131957033337000),(294,15436021862),(295,8389410861),(296,132507192058014),(297,1013420429224910969),(298,14499703851815465615364),(299,8892344056810604667033),(300,127558852419759),(303,123709890592858),(306,123159866572952),(307,13422755912),(308,103366643630170),(311,1040444776372437175),(312,7181017129),(313,1157564759124345056),(314,1144052859521712237),(316,72846340749790159054356616),(319,8389238857),(322,16107110512),(328,12214796342),(331,15704457322),(332,15033368672),(336,11275272232),(337,8523287544602980450359),(339,13422755909),(340,255045269837870709043473121284),(341,1135039062928777340),(342,837769597523804217),(344,113261980065942),(346,71032915189935411398230174),(347,12282355881),(358,128657893859388),(363,68725583814675),(365,132506654941295),(367,129206375243866),(371,129206240960602),(373,1135033558256656420),(374,1695834),(376,129206509461594),(381,1843290),(385,15101190234),(387,15100797018),(390,1302618),(393,102816619602077),(394,1008916276083138632),(406,15704498268),(407,9408852891973916729521),(446,1080990367828926536),(447,8855256894083771007033),(451,4899495972),(462,13691846853),(466,1468216364308684866),(467,1468229558850871362),(471,9371765728147974070329),(476,1080987069898670280),(478,5369307206),(479,127006143865001),(484,1135030263614251062),(485,103366643867818),(489,70126220865768382243831944),(526,6107537481),(535,1040445327000658083),(539,1044962120968954014),(544,72846082639502610794053768),(547,12396644407632502292552),(548,71335294173754012357468323),(549,12396716473473078771788),(557,132507192090782),(560,104465887043750),(565,8389492819),(598,436899197137412125),(632,8389410893),(643,1135039062929571942),(669,17114259609),(680,8389451853),(683,11476992165),(706,1153024871250722991),(708,876621),(713,8389533773),(722,8389353492),(725,138554573168874),(726,130857655681133),(727,138554371817629),(728,138554573168797),(755,1053965466496483421),(757,1008906380478488630),(758,8389402701),(759,1144046262183723032),(787,6577430605),(792,905332938790838430),(794,68726725288027),(800,1144024264971354194),(803,15905824865),(817,77380144844449415293264047),(818,8389091357),(822,130857454854339),(827,1058449279075852442),(833,130857387499686),(847,9371999958216127406176),(848,1144052859925168254),(852,127558852534455),(856,1564799),(857,69826572542014),(874,3187015),(876,3252551),(884,9372081028500267262014),(889,8389353532),(898,6577119251),(901,140203504967863),(907,12483264570),(908,8892344065607100465333),(909,1148547113099509926),(913,8389091373),(917,1135035763991068765),(929,140200014946470),(930,69825498677279),(931,59380540481577),(939,12483231802),(943,1085498367181136041),(947,846776247090700436),(951,7248633924),(953,8855274893637262729274),(955,8389484612),(959,68725584248858),(975,9999974468),(977,571989592027619366),(981,113262516822174),(984,873787398487719957),(986,139651399532613),(987,819747501359702073),(991,140200014946457),(995,100617461899391),(1026,1080966173539655738),(1042,900822188444835898),(1066,131956429242426),(1080,13825990839),(1081,123158724870213),(1082,69826370822199),(1088,132507057873052),(1094,69826572541994),(1100,745477),(1101,12550856857),(1103,5),(1104,6912770084),(1105,843781),(1106,68725987041340),(1109,132506722296015),(1110,104465887043734),(1111,140200283381914),(1112,127005875314838),(1120,1958015),(1123,8892393620598916128926),(1127,6912786470),(1129,1884165),(1130,8523669583),(1132,8389533788),(1142,7248560201),(1148,8389492833),(1151,132506654728361),(1159,68726054035529),(1165,8523751531),(1166,6174687305),(1178,8523309111),(1179,8523702375),(1182,16040058942),(1185,15906439365),(1189,9372026922632643141705),(1192,62128984006692),(1193,15705358435),(1202,1040435979809628329),(1204,7382818854),(1205,8892402627797768020144),(1207,12684599404),(1208,68727060832347),(1209,1058450378654703779),(1211,113261980008599),(1213,7181393970),(1214,1144046262183968822),(1215,9445818464106941358256),(1216,1080990364607701016),(1219,8523276319),(1220,499930348655099951),(1221,9445588750835372761196),(1223,1058450378654703789),(1238,569483248557709473859642834972),(1243,1053952272356966436),(1248,884741),(1254,6510231629),(1259,68726389317673),(1260,6510305300),(1262,104465954168985),(1264,9445818464107209818285),(1266,53332421525577),(1267,6510305353),(1272,8855473106448706035808),(1277,360328106927792153),(1279,7248355364),(1280,69825498677327),(1282,5503524884),(1283,101167351931007),(1286,127007083389081),(1293,855785096552505507),(1296,328801260268757017),(1302,68725986779165),(1306,69826572148783),(1311,40136872370201),(1317,8892344074404938490016),(1332,8301863583471933489288),(1333,132506923622601),(1337,571987942693027887),(1342,8523751503),(1343,8523309087),(1345,104466155479210),(1346,7181320242),(1357,8389353540),(1362,8389492827),(1367,8389533787),(1369,7248601156),(1370,1080966173539803194),(1375,8389484641),(1376,11208081511),(1381,15905824859),(1383,7248633929),(1397,13691756725),(1403,56826302738952798155849876),(1407,1040440927007817886),(1411,127006949236919),(1416,132506654793897),(1418,103366643867802),(1419,127007083389097),(1421,8781690619464139595927),(1426,1148547113166889161),(1438,1135039063197188164),(1447,1144046262184001594),(1461,131957099831356),(1466,9298212981914779746415),(1470,9297996782744386895935),(1474,8892393620048757522607),(1476,8781713157804248031390),(1480,1080966177365155952),(1488,1135030263882686522),(1490,1135039062526001245)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2468324 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x43e33c866302d1 0x4462c0814d0051 0x216208ec2e70afd 0x39a092c0051236) (w 0x1164037802f0b02 0x15440748654805f 0x39e391806f91aa 0x39c011c3010045)) (q (w 0x53604f8268827b 0x5664c481b303a1 0x1f820b6c59904a9 0x142d54175800a) (w 0x61e002882c82f3 0x211a0c7c00510cd 0x14428419d800a 0x6ce002885e8347))) (q (q (w 0x202a0dac0050f95 0x1413941bf800a 0x7360028858838b 0x16ba0e8c0050e71) (w 0x145be41dd800a 0x7960028ba083c3 0x2dd20f3c0051679 0x145d241eb800a)) (q (w 0x7be002850683db 0xbaa0fcc0050e55 0x140f941fb800a 0x7f6002827483e7) (w 0x6e2101c0050791 0x140ff41b9800a 0x82e00286e883ff 0xfa065c0050195)))) (q (q (q (w 0x140db403f800a 0xae002802a836f 0x1a8201ec0050079 0x142d84211800a) (w 0x83e002820e8447 0x5fa113c005044d 0x14100417f800a 0x8fe00282aa8403)) (q (w 0x24a002c00503c5 0x41204dc1370136 0x70413c41058956 0x1be516806e826f) (w 0x204a082c1051025 0xc1c10f41c18ee6 0x87e185898e83c7 0x207a121c0e71091))) (q (q (w 0x12ac0714105820a 0x69c19181ac81c7 0x26b2123c9690ca6 0x24d40df424994e6) (w 0x95638b818f0497 0x18fc04087450125 0x79404588f911aa 0x5420f2c8151026)) (q (w 0x21c212ec2b7027a 0x16cc0b381bb0292 0x75450080e90ca6 0x28b455f85810052) (w 0x20fc47c84bb0bda 0x234c163872304ba 0x52602785f103ca 0x23540fa816d0141))))) (q (q (q (q (w 0x5b647c8a2d14fe 0x7940a480bd03de 0x28c239414991a6 0x118c4ec819f034a) (w 0x32c28b824f02a2 0x5244298849103e 0x6b20a4c2b711a6 0x15e4178818d10e2)) (q (w 0xb140b381df0aee 0xe2c115418d809e 0x2204559846b023e 0x1a7c4f8818d0b02) (w 0x91c037813d0b66 0x6b639185510a2e 0xa4074893d0319 0x17b455f81d50b02))) (q (q (w 0x23e425d8a2d1402 0x6b40f7883f0be2 0x52446981e50e46 0xa3c05180b481d3) (w 0x69430f847508e6 0x28b403d82a90d4a 0x32c4eb851709e2 0x214c424881f0fc6)) (q (w 0x1ee0a488d301d2 0x1d1c08f89cd00d1 0x42c0888101ea 0xfc06c8175031a) (w 0x74412385b303d6 0x1b6405081190a2e 0x7d446a8a7f012e 0x1c5c0d1818f033a)))) (q (q (q (w 0x11ac0b8400180f6 0x2acc180838b00ce 0x1ee28b824f0c7a 0x4cc04bc13d05f5) (w 0x184a051c8d30002 0x2d62c0802908b6 0x1ee28b84f100f5 0x19e416280950169)) (q (w 0x29205ac04f046a 0x1f340d2861f051e 0xbec06e84630962 0x207c03d858d10c2) (w 0x145c469824f0146 0x1ee02782c50002 0x16940d280b10149 0xbec051c4630962))) (q (q (w 0x1ca416280dd0f8a 0x4d417d40e9809e 0x1c8c074884d01eb 0x1ec40a88530e52) (w 0x7ac560407b8002 0x68c141805b0332 0x112a02dc04f058a 0x940ca83ff040a)) (q (w 0x160402d817513f6 0x6e40fd88ed0322 0x23540e884fb030e 0x6d42f881a30a2e) (w 0x4bc117806880b7 0x11041c1852f1566 0x85401780a1008a 0xbec318846314fe)))))) (q (q (q (q (q (w 0x37402d848509ca 0x145c46a81f503a2 0xbe02782c50346 0xfc4b480730ca5) (w 0x13c0d1818f005e 0x603d87170002 0x93c0f2806f03e1 0xbe00085171146)) (q (w 0x17b450082870491 0x1c8c25d8a2d130e 0xbc40a883f1006 0x6c4078402f8002) (w 0x19c0ac861f0de2 0x17b4143824f00a6 0x145c55f85f1145a 0x212439e881f101a))) (q (q (w 0x401788530422 0x1bcc09685a4805f 0x234c01782fb00a7 0x25a02dc517049e) (w 0xbc2a8805b11a6 0x1be051819e80b7 0xc6000805b0061 0xa1c30f846305f5)) (q (w 0x214c40f880d0a2e 0xbe01780010062 0x6017800104a9 0xbe38a8135100d) (w 0x18438c830310e1 0x3e2018c04f058a 0x13c0bd82d3090e 0x186127815c80b7)))) (q (q (q (w 0x67a039c23b0001 0x25c4411407b9132 0x67c0e740979052 0x37606d88d30002) (w 0x802074c731033d 0x40e784630a76 0x1dfa06ec0dd0e2e 0xa3408d82e106ea)) (q (w 0x100c03582d7017e 0x8c423185a508e6 0x8242558a2d114a 0x70446981ef154a) (w 0x1ae0398001039e 0x69c36b83a5119d 0x6941c58743018e 0x68c0e88201044e))) (q (q (w 0x2c402781cf08c6 0x12a400284730356 0x6cc0ce81cf08c6 0x3740358717036a) (w 0x2035c0730002 0x142000c06b09c6 0x45358029154a 0x1ce0fb816880d7)) (q (w 0xf4a05fc19702b9 0xa04032800b082a 0x231c4b581dd04f6 0x206ec54d04a2) (w 0x3c60278015141a 0x13c1628107016d 0x2a9407182088237 0x4120811f8422))))) (q (q (q (q (w 0x3c400d811b00d6 0x28040c4413d8002 0x17ac40088070e8a 0x84442a83b10546) (w 0xbec000806b0036 0x3c6078813d0037 0x38c40981351085 0xa8c01741358422)) (q (w 0xec40488001100a 0x4f4078806b0002 0x179c020888c8123 0xcb45b5885503da) (w 0x24417d82110083 0x246048812100d6 0x1e414d82f10155 0x1b602782c500da))) (q (q (w 0x1ac402581551159 0xb1417d8211038a 0xbf4036804f162e 0x2c5c31d84a70c7a) (w 0x24411180010b02 0x3c00d404b80d6 0x1ac0bc804f0096 0x3e0488acb0122)) (q (w 0x73c2aa8b250241 0x2a9410685ac8037 0x73c2ed871b0097 0x73c1d8801b0242) (w 0x3e000800f0012 0x1ac40c288ab04dd 0x18ec57580310196 0x46c2c0859f1102)))) (q (q (q (w 0x6e02781cf058a 0x1eea018c9350405 0x1ae3fe87d1147e 0xa6c05c80bb0341) (w 0x1b60278aeb05a6 0x1f8c3da8a210f99 0x1b40358935105e 0x8342a4839f0266)) (q (w 0x15e40b382df0aae 0x4ec2e581cf0aee 0xc4065406b8002 0x18ec0e782fb0266) (w 0x400d806b0b02 0x112405c401b801e 0x2bac032821904fa 0x42c005406b809e))) (q (q (w 0x5dc05d8277028a 0x8a4575806b0472 0x13c0e781c50772 0x232036c10705f6) (w 0x1e61088031126a 0x46c0e7808d85f6 0x246000801b0266 0x2360e7815b0119)) (q (w 0x1ac415981c901a9 0x9141088079058a 0x250c0268133011a 0x3c00081cf0122) (w 0x6e17d804f0036 0x9e2d984a7004d 0x203c2c98391046d 0x18ec31e81311032))))))) (q (q (q (q (q (q (w 0x740374079956a 0x12c431f823108c6 0x2e2200ecaa5020a 0x15e410d8213085e) (w 0x8d44f08b850aee 0xa74162801d0cf2 0x411d85cb0036 0x2474407401d809e)) (q (w 0x24d448e87fc80df 0x1bc32084b108c6 0x3c00e84630962 0x6c565801b0476) (w 0x2abc5c88860803b 0x279c104406f8036 0x138c046c097154a 0x7400d815b00de))) (q (q (w 0x19b2048c001001e 0x22b413780d50bba 0x13c16281c90d52 0x244122806f012f) (w 0x1be000801d001e 0x1bc2ed804b0a85 0x6c0488245012e 0x6e007801d0002)) (q (w 0x18200ec58d1381 0x2b3c0fc404b8c4e 0xc17d8029062a 0x12c4000800f0036) (w 0xe00d80010006 0x3e31f812d08f5 0xb1445586a904dd 0x226409a401b809e)))) (q (q (q (w 0x246119815080df 0x63c125854d0035 0x6e00187170002 0x28841cf82ed0335) (w 0x6d4023801702ea 0x61c04880d101ae 0xbec0dc818f0496 0x5d409f80888157)) (q (w 0x6d402380b1002e 0x6e40c385f103a2 0x7fc4f3841d02c2 0x61c0dc8463025e) (w 0x61c05582270496 0x63c38b80010036 0x72c0ec40178006 0xad40e282af02fa))) (q (q (w 0xbec0488a0d061a 0x13c1628b170762 0x63c092811b0446 0x5c38b80010366) (w 0x69c341401b8006 0x6fc43a87a30b66 0x1c5c000801b0113 0x254200dc003031e)) (q (w 0x2c40c980ed032e 0x140da84a9095a 0x7441208a0d033a 0xb8c30f400588c6) (w 0x7340f9802b0d66 0x14050402b8366 0x5d451a8a7d14fe 0x4231802b162e))))) (q (q (q (q (w 0x5c0d9818f0e2e 0x4044801b0006 0x16001818f0e2e 0x404b815b0489) (w 0x5c0d98005024a 0x1c5c1258003031e 0x8ec002c003031e 0x2c944bd81cc802f)) (q (w 0x3fa00dc1cf0aaa 0x88c20580650442 0x43410683db0af2 0x7cc28d85db0d06) (w 0x73c0e8861f034a 0xec438b81bf050e 0x73c001800108c6 0x240df82870036))) (q (q (w 0x5c38b8001000a 0x138c11340018006 0x140008187039e 0x5b43e140018006) (w 0xe38487c50f9a 0x12ec3a2808b0125 0x1f343e182c30d92 0x12ec19640058f8a)) (q (w 0x5e2c086348013 0x6e22785cf0c21 0xae02789770561 0x5e19680170035) (w 0x5c39287230145 0x3406c84b1000a 0xa0c0eb829d0ab6 0x1615b802b0836)))) (q (q (q (w 0x422006c243107d 0x364011800d01c6 0x4cc000800511a6 0x360a5804e800b) (w 0x98c0ef811d0011 0xac230825b1436 0xb043e1400990e2 0xbb400440178fae)) (q (w 0xaec0068017009e 0x1f8a004c0050002 0x5c00180e30582 0x36c0cf400391a6) (w 0x1400488d30006 0x382001c1330002 0x36c09980058062 0x13c40e140098006))) (q (q (w 0x145c127870508f6 0x214c065880d0f6a 0x54516800911a6 0x13c099800301b6) (w 0x240f888488013 0x235409340098006 0x28b43e28709001b 0x1c54006401b94fe)) (q (w 0x29fc00d82bf1006 0xafc3e1400d945a 0xebc006801b9002 0xc09980010012) (w 0x1f5c15e88008007 0x38c160870c8013 0xafc3fd400d8192 0xc0c01540318f7a)))))) (q (q (q (q (q (w 0xa0c05a8aa5056e 0xbec00140658006 0x115c1128a4a8113 0x95c0b2834b15d6) (w 0x13c243817b018a 0x25e460875e8117 0xafc01180e71005 0x20942398021033e)) (q (w 0xebc23184b1012e 0xaec03280890116 0x1f32011c0030002 0x77a032c7e30582) (w 0x21c450d8719072a 0x11422084e102d2 0x1214272863102c2 0x173c0154089809e))) (q (q (w 0x6dc05a860d04f6 0x22411e8aa50b02 0x415d823505f6 0x13c01180030cf2) (w 0xc8c0d48a4a812f 0x9ec1b8836f15d6 0x28e07c80cf029e 0x54243817b006a)) (q (w 0x8c04b87b703b6 0xc33c80010576 0x1f1c0c74003809e 0x63a011c003009e) (w 0x63c01181e10caa 0x46406c40238006 0xafc0df818f033a 0x8c0da82c102ea)))) (q (q (q (w 0x25e00181a30002 0x19e404a82b7029d 0xa0c15d8097012b 0xb040ba82bf037e) (w 0xc0008023036a 0x5d416081b48007 0x1ac4176826e8047 0xaec5038017001a)) (q (w 0x8c0018b110002 0x415d8b11140e 0x67c048400d8006 0x1f8c03282c101a2) (w 0x340c7873d103e 0x3600180011622 0x34048c4e1016d 0x3600180010576))) (q (q (w 0x44a04bc54f1155 0x13c05c80ad154a 0x2ac460866c8157 0x2ac47f800a8157) (w 0x29c2a78111012e 0x1fa04bc04f0506 0x195203fc04f037a 0x1fc04b80ab83c2)) (q (w 0x15204bc0010576 0x153c04b80cf006e 0x216c3da876e806f 0x22c01b808303fa) (w 0x3400082bb014e 0x194201bc04f0006 0xafc0da405585b6 0x1541d74083837e))))) (q (q (q (q (w 0x400680370006 0x7fc0af87b080ab 0x120c0a883b515fe 0x58c069408b84ca) (w 0x994455800b0116 0x153c02a8047026e 0xdc00182bb00fe 0x4dc0b440558002)) (q (w 0xdc02a8073008e 0xc00082bb0a9e 0x5d415e81be8007 0x76c00282ac806f) (w 0x2401b87b701b6 0x11e000800d0006 0x19e40bd84870145 0x76c00a8035008e))) (q (q (w 0x415d80030f6e 0x1ff2001c04f001a 0x1bc06c400d857e 0x27741918653007e) (w 0xc10880010576 0x2d3c49a897c807f 0xfe01f80030422 0x68a023c0e3047d)) (q (w 0x11c06c40558416 0xc10880bd11a6 0x25f415f85ee808f 0xc000803f008e) (w 0x16cc5838b1a807f 0x259445883230ca6 0x13c01f80030422 0x20c03780cc808f)))) (q (q (q (w 0xfc0018001002a 0x2ca045c04f008e 0x1ac0a081390ece 0xe7401c804d00da) (w 0x15da026c04f15d6 0xb7c03180e5004e 0x16044b78038804f 0x1bc020804d004e)) (q (w 0x22c01f80470422 0x844055804f0006 0xdfa013c003008e 0x20c00d84bb11b2) (w 0x11c0018001004e 0x6c15b81688037 0x163411b863c804f 0xfe42685930722))) (q (q (w 0x199401f89351295 0xc60188000807f 0x6c398819f05f5 0x3d2023c00301b6) (w 0x75c03c8047003a 0x13c00180a70036 0xc042618236808f 0x21842c6863d11b2)) (q (w 0xc023881f0f6a 0x95402780a703ae 0x3401d4047804e 0x131426182370722) (w 0x20c2c688d90c7a 0x16e4223400d86fe 0x1a42fb85fb0dca 0xbfc4e08a350306)))))))) (q (q (q (q (q (q (q (w 0xeec31e84c50986 0xdfc006858d11b2 0x11c1d780830062 0x75c00d84fb004e) (w 0x17a006c0030002 0x281a00dc9810582 0xc10880010576 0xdc0028008804f)) (q (w 0x8440068001004e 0x1606d800310aa 0x104004c6470235 0x1edc00b801b00de) (w 0x410880050046 0xfa002c003001a 0xdc4be837d057a 0x2d3c0b0825303b6))) (q (q (w 0x1400680030002 0x5840024027809e 0x71c14a83668063 0x13c005843704b2) (w 0x16cc43a802e8017 0xbec00583b70a82 0x16c07d816f019e 0x140bd84870256)) (q (w 0x76c15682bb004e 0x91401a8001006e 0xc0068031002a 0xb043ee400b809e) (w 0x24400d40278f92 0x1400580650f6e 0x3400180010576 0xc03b80708007)))) (q (q (q (w 0x2e11d8002800b 0x138c001808d039d 0x13c053800b0006 0x12c446c80e8801b) (w 0xc017c1cf0037 0x118c4f2819c8063 0x340c384e30077 0x13c0538003039e)) (q (w 0x236411d837e801b 0xc0e780830962 0x16000800d000a 0x2e06d800b0061) (w 0x400587bf006d 0x2e02780050006 0x12ac11d88d9004d 0xc01181cf002e))) (q (q (w 0x3600080050016 0x1c2c19781b71315 0x8c15d800d0cd2 0x400587b7067a) (w 0x60278003000a 0xc240a640039136 0x2e0008005809e 0x13142618873046d)) (q (w 0xb34014832d11f2 0x5e03d800a801b 0x54a006c1d7001a 0xc2445783370cce) (w 0x1e7a011c04f0506 0x644033829b097a 0x162401e858b0136 0x140e680f70ede))))) (q (q (q (q (w 0x6740dc8227130e 0x7440c781bf030e 0x95c0018023001a 0xb4c18480db014e) (w 0x182001c04f0002 0x254c31e86270262 0x416c8029065a 0x304075400d91a6)) (q (w 0x87c4b9888115ee 0xcc41898a0d001a 0x3bc1698309002a 0x8e02780010006) (w 0x1464127890f02b9 0x270418a81310bce 0x9e014832d059a 0x5e00082d9002e))) (q (q (w 0x50c1b58335029d 0x5c018c17b0cf2 0xb4c18480db0046 0x5200bc04f0002) (w 0x13c00080ef1136 0x119c25e81028047 0x2bc502847b08ca 0xf42c481910536)) (q (w 0x674113800b039a 0x13c0c380010612 0x5d401181b90062 0xb4c1848003002e) (w 0x3a001c04f0002 0x416c85970722 0x3e31f863b0462 0x13c18480390031)))) (q (q (q (w 0x20404c8092802f 0x280400082d9109a 0x18fc4be858d0976 0x12ec47c87451136) (w 0x40018211017a 0x5c44c811e8047 0x416c80270046 0xbec0278003014e)) (q (w 0x8e00180db0036 0x8a018c6690139 0x8e00180db005e 0x83c003801700a9) (w 0xb4c18480db033a 0x29c0c381b303a2 0x1e027818f0002 0x16e42f983a70779))) (q (q (w 0x14d402b86510daa 0x6440fd89ff070e 0x7fc09780af0536 0x79c00382fb08c6) (w 0x7441698309031e 0x61c0dc80030366 0x13c00080a70046 0xcdc018803a800f)) (q (w 0x8c0c38007039e 0x13c0008309014e 0xda407983ca800f 0x13c16983090662) (w 0x20a418a88d8802f 0x234c25d800e8047 0x65c3eb402f817a 0x18ec4ff813102ba)))))) (q (q (q (q (q (w 0x160431e89c111f2 0xb6413f802f0032 0x8c00d804f0002 0x71400b8015004e) (w 0x1c00080db05b2 0x20a2011c04f0006 0xe84081402780ea 0x145c45088cf0e0a)) (q (w 0x27fa017c391035e 0x642c0863d017e 0x1f74403802f109a 0x13c13f800105b2) (w 0xbe05f82368033 0x642c6863d13fe 0x9fc1c8800105b2 0x2dac01789b68033))) (q (q (w 0x3c26280190052 0x9fc1c8800105b2 0x6600e8730801f 0x5400c800f004d) (w 0x1c000802300ba 0x36c00d804f0006 0x5cc008400f8006 0x3cc14d83670176)) (q (w 0x22bc19b8a830aae 0x13c1698309039e 0x7142c281508023 0x1c00882d30612) (w 0xbec02780010006 0x10c00b81be8033 0x6cc16c819d038a 0x1c008800f031e)))) (q (q (q (w 0x5e00c80010006 0x61c50280af14d1 0x5ec02e8015006a 0x3c00c8463002e) (w 0xb4c00180070022 0x74a001c04f0002 0x1e03e81e305be 0x416c89c10095)) (q (w 0x179c28c863b0262 0x27c003400f8c76 0x13a003c25f009e 0xc24027401185a2) (w 0x5e14d804e802b 0x13a00cc2c5009d 0x22bc027401b8432 0x8e541804e803b))) (q (q (w 0x13a013c461009d 0x7a4027402f82ae 0x8420180528063 0xb6431f84730462) (w 0x8623184b10002 0xd619982170045 0x18ea01bc00102a2 0x73c010c4b10042)) (q (w 0x401080048073 0xde01080368077 0x1eac011400d801a 0x150410e85430766) (w 0x12408a811704a2 0x84261815d0442 0xb642a7801100fe 0x4c44e08001002a))))) (q (q (q (q (w 0x34014863d065a 0xa4007863c8047 0x3744db400f8076 0xc1c261815d045a) (w 0x270400082d9001e 0xa431e832d0262 0xec0118045001a 0x5a006c0210006)) (q (w 0xf2c00c80a90aae 0x3e0018001162a 0x8440fc891b03d9 0x3401b832d05f6) (w 0x3601b832d0962 0x16400d85d512fd 0xa0c0ee81810b0a 0xc2a7802f0022))) (q (q (w 0x3200bc001002a 0x754005400d8072 0x159c006818f033a 0x19dc003400b8be2) (w 0xcc40184007813e 0x6e0008015001e 0x23c00f8025030d 0x31c25384b30716)) (q (w 0x2644c380a1005a 0x1c142b381d111aa 0xa2400181b5042a 0x1c23185170c3e) (w 0x19e400d81bf002a 0x63c005800d0002 0x8fc0c74007801a 0x24dc0c7400b801a)))) (q (q (q (w 0x2c00381cd001a 0x542003c00d0346 0x540c7819d010e 0x2e0068001006a) (w 0x400a83bf001d 0xd40b4800a801f 0x5ac27f400b8002 0x5d41388067097a)) (q (w 0x261c07b809b0276 0x6d40e8800f037e 0x674003818f0006 0x3400581cd0b12) (w 0x416c819d010a 0x2c0e6818f03a2 0x19e400b400f801a 0x1a406f8186802f))) (q (q (w 0x29425980730316 0x6d40e882890516 0x118c27d85f10006 0x6c0df4003801a) (w 0x2a142c482710006 0xbec231801702ea 0x734003800f0cf2 0x6ca001c00d0016)) (q (w 0x2c0e680031236 0x5fa001c00d031e 0x400e84e301fa 0xe00980018006) (w 0x286c12d811d03bd 0xac43885d1004e 0x12ec196801905da 0x400180d90532))))))) (q (q (q (q (w 0x19943918066800f 0x23540498003113e 0x145c278809914fe 0x1d5c00382910006) (w 0x1e000824d0186 0x12ec002832d0005 0x40018299000e 0x1384094400785f6)) (q (w 0x2e00a86790062 0xc06180e30531 0x360008007113e 0x3e14180110129) (w 0x423185170065 0x4e00081468023 0x34126800f0021 0x4a007c001000e))) (q (q (w 0x118c25880190112 0x93428b80330006 0x3c0038463001a 0x54087400f8002) (w 0x81c00c80888023 0x9341508011052e 0x12c400940118002 0x30c008800308c6)) (q (w 0x1c006800f0016 0x144003c23b0002 0x1ddc00482968017 0x1c14c800b054e) (w 0x6404880010006 0x29ac1964009800e 0x400382990976 0x24d43ab400b8006)))) (q (q (w 0x30c3bb8297000a 0xa9c0e780090522 0xbec00080030016 0x279c5358266800b) (w 0x48c00280070532 0x2a6c00240098002 0x2433c8101054e 0x1c09185cb0b02)) (q (w 0x12003c0010006 0x160018007154a 0x1600280010509 0x163417d88f90531) (w 0x2a9400280030002 0x280030b1a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h32 h42 h44 h50 h52 h58 h59 h61 h64 h96 h107 h111 h114 h122 h123 h125 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2468324 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z4069,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1003,(R u6 Z1923 6),Z2896⟩,⟨(R u71 Z310 71),(R u96 Z1204 96),(R u111 (R u107 Z2214 107) 111),Z3319⟩,⟨Z596,Z1491,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3899⟩,⟨(R u1 Z800 1),(R (R Z1687 u105 105) u113 113),Z2753,Z3979⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4104,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1057,(R u7 Z1968 7),(R u122 (R u121 Z2973 121) 122)⟩,⟨(R u1 Z376 1),Z1339,Z2311,Z3388⟩,⟨(R u6 Z638 6),(R u96 Z1523 96),(R u57 Z2502 57),Z3921⟩,⟨(R Z894 u114 114),Z1749,Z2783,Z4003⟩⟩,⟨⟨⟨Z162,Z4142,Z162,Z162⟩,(R u70 Z1102 70),Z2022,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z480,Z1395,Z2345,Z3546⟩,⟨(R u70 Z677 70),(R u96 Z1570 96),(R (R Z2641 u113 113) u123 123),Z3939⟩,⟨Z931,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2821,Z4023⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4164,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1153 71),Z2062,(R u96 Z3294 96)⟩,⟨(R (R Z551 u44 44) u140 140),Z1434,(R u111 (R u107 Z2413 107) 111),Z3670⟩,⟨(R u71 Z729 71),(R u96 Z1628 96),(R Z2695 u114 114),Z3961⟩,⟨(R (R Z977 u52 52) u148 148),Z1869,Z2847,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4074,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1032,(R u70 Z1938 70),Z2902⟩,⟨(R u71 (R Z314 u69 69) 71),(R u57 Z1231 57),(R u107 Z2257 107),Z3327⟩,⟨Z609,(R u96 Z1508 96),(R u111 Z2465 111),Z3903⟩,⟨(R u65 Z821 65),(R u42 Z1698 42),(R u50 Z2759 50),(R Z3983 u26 26)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4109,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1071 6),(R u71 Z1991 71),Z3052⟩,⟨(R u65 Z399 65),(R (R Z1347 u59 59) u155 155),(R u42 Z2330 42),Z3425⟩,⟨(R u6 Z647 6),Z1550,(R u50 Z2560 50),Z3927⟩,⟨Z902,(R u107 Z1774 107),Z2794,Z4007⟩⟩,⟨⟨⟨Z190,Z4146,Z190,Z190⟩,(R u7 Z1118 7),Z2034,(R u122 Z3202 122)⟩,⟨Z501,Z1404,Z2358,Z3581⟩,⟨(R u7 Z694 7),Z1579,(R (R Z2646 u113 113) u123 123),Z3943⟩,⟨Z939,Z1837,Z2830,Z4028⟩⟩,⟨⟨(R u7 Z286 7),Z1163,(R u57 Z2081 57),(R u96 Z3300 96)⟩,⟨Z555,(R (R Z1451 u61 61) u157 157),(R u111 Z2418 111),Z3756⟩,⟨Z746,(R u96 Z1635 96),Z2703,Z3967⟩,⟨Z984,Z1886,Z2854,(R Z4051 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4081,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1039,(R u70 Z1947 70),Z2908⟩,⟨(R u7 (R u6 Z318 6) 7),(R Z1237 u26 26),Z2276,Z3373⟩,⟨Z618,Z1512,Z2472,(R Z3907 u26 26)⟩,⟨Z845,(R u50 (R u42 Z1707 42) 50),(R u50 Z2766 50),Z3987⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4132,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1077 6),(R u111 (R u71 Z1999 71) 111),Z3096⟩,⟨(R u42 Z425 42),(R (R Z1370 u89 89) u123 123),(R u42 Z2335 42),Z3469⟩,⟨(R u6 Z653 6),(R u96 Z1561 96),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3931⟩,⟨Z913,(R u107 Z1780 107),(R Z2805 u114 114),Z4012⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4156,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u7 Z1130 7),Z2045,(R (R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u107 Z510 107),(R u96 Z1412 96),Z2369,Z3610⟩,⟨(R (R Z709 u47 47) u143 143),(R u96 Z1618 96),Z2681,(R Z3947 u26 26)⟩,⟨Z948,Z1847,Z2836,Z4033⟩⟩,⟨⟨(R u7 Z296 7),(R Z1189 u32 32),(R u42 Z2135 42),(R u96 Z3306 96)⟩,⟨Z564,Z1468,(R u111 Z2422 111),Z3825⟩,⟨Z769,(R u96 Z1639 96),Z2729,Z3971⟩,⟨Z990,(R Z1900 u69 69),Z2859,(R Z4058 u26 26)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4086,Z35,Z35⟩,Z1048,Z1952,(R u57 Z2926 57)⟩,⟨(R u71 (R u70 Z344 70) 71),(R u122 Z1315 122),(R (R Z2301 u61 61) u173 173),Z3382⟩,⟨(R Z627 u69 69),(R u96 Z1518 96),(R u57 (R u50 Z2493 50) 57),Z3911⟩,⟨(R Z866 u26 26),(R (R Z1743 u106 106) u114 114),(R u50 Z2771 50),Z3997⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4137,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1095 70),(R u111 (R u71 Z2004 71) 111),Z3178⟩,⟨Z450,(R (R Z1374 u89 89) u123 123),(R u42 Z2340 42),Z3500⟩,⟨(R u70 Z668 70),(R u96 Z1565 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3935⟩,⟨Z925,Z1795,Z2814,(R Z4016 u26 26)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4160,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1146 71),Z2054,(R u111 Z3245 111)⟩,⟨Z521,Z1428,(R Z2381 u106 106),Z3645⟩,⟨(R u111 (R u71 Z721 71) 111),(R u96 Z1623 96),Z2691,Z3951⟩,⟨(R Z972 u148 148),Z1851,Z2841,Z4042⟩⟩,⟨⟨(R u71 Z302 71),Z1196,(R (R (R u42 Z2142 42) u58 58) u170 170),(R u96 Z3310 96)⟩,⟨Z578,(R (R Z1479 u89 89) u125 125),(R u111 Z2432 111),Z3895⟩,⟨(R u96 Z781 96),(R u1 Z1658 1),(R (R Z2748 u113 113) u125 125),Z3975⟩,⟨Z999,(R u6 Z1914 6),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4062 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4071,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1004,(R u6 Z1924 6),Z2897⟩,⟨(R u71 Z311 71),(R u96 Z1207 96),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3320⟩,⟨Z599,(R (R Z1502 u26 26) u32 32),(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3900⟩,⟨(R u1 Z804 1),Z1693,(R u50 Z2754 50),Z3980⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4105,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1063 6),(R u7 Z1974 7),(R u122 (R u121 Z2976 121) 122)⟩,⟨(R u1 Z379 1),(R (R Z1344 u59 59) u155 155),(R u111 Z2317 111),Z3415⟩,⟨(R u6 Z641 6),Z1534,(R u57 Z2503 57),Z3922⟩,⟨(R Z896 u114 114),Z1752,Z2787,Z4004⟩⟩,⟨⟨⟨Z187,Z4143,Z187,Z187⟩,(R u70 Z1103 70),Z2025,(R u122 Z3195 122)⟩,⟨Z486,(R (R Z1396 u26 26) u32 32),(R u42 Z2346 42),Z3548⟩,⟨(R u70 Z679 70),Z1573,(R (R Z2642 u113 113) u123 123),Z3940⟩,⟨Z933,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2823,Z4024⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4165,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1155 71),(R u57 (R u42 Z2070 42) 57),Z3295⟩,⟨(R (R Z552 u44 44) u140 140),Z1439,(R u111 (R u107 Z2414 107) 111),Z3689⟩,⟨(R u111 (R u71 Z730 71) 111),(R u96 Z1631 96),(R Z2697 u114 114),Z3962⟩,⟨Z978,(R Z1875 u5 5),Z2849,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4075,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1034,(R u70 Z1941 70),Z2903⟩,⟨Z315,(R u57 Z1232 57),(R u107 Z2258 107),Z3353⟩,⟨Z610,(R u96 Z1509 96),(R u111 Z2468 111),Z3904⟩,⟨(R u65 Z824 65),(R u50 (R u42 Z1701 42) 50),(R u50 Z2760 50),(R Z3984 u26 26)⟩⟩,⟨⟨⟨Z88,Z4110,Z88,Z88⟩,(R u6 Z1073 6),(R u111 (R u71 Z1993 71) 111),(R u122 Z3089 122)⟩,⟨(R u65 Z405 65),(R (R Z1348 u59 59) u155 155),Z2332,Z3427⟩,⟨(R u6 Z648 6),Z1552,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3928⟩,⟨Z903,Z1775,(R Z2800 u114 114),Z4008⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4153,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1120 7),Z2035,(R u122 Z3203 122)⟩,⟨(R u107 Z504 107),(R u96 Z1406 96),Z2359,Z3598⟩,⟨(R u7 Z697 7),Z1586,Z2678,Z3944⟩,⟨Z942,Z1839,Z2833,Z4030⟩⟩,⟨⟨(R u7 Z287 7),Z1176,(R u42 Z2122 42),(R u96 Z3303 96)⟩,⟨Z556,(R (R Z1453 u61 61) u157 157),(R u111 (R u107 Z2419 107) 111),Z3811⟩,⟨Z752,(R u96 Z1636 96),(R (R Z2721 u61 61) u181 181),Z3968⟩,⟨Z986,Z1890,Z2855,(R Z4054 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4082,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1041,(R u70 Z1949 70),Z2909⟩,⟨(R u7 (R u6 Z319 6) 7),(R u122 Z1310 122),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3375⟩,⟨Z619,Z1513,Z2476,(R Z3908 u26 26)⟩,⟨Z846,(R u50 (R u42 Z1710 42) 50),Z2767,Z3988⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4134,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1086 70),(R u71 Z2000 71),Z3098⟩,⟨(R u42 Z434 42),(R (R Z1371 u89 89) u123 123),(R u42 Z2336 42),Z3472⟩,⟨(R u70 Z661 70),(R u96 Z1562 96),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3932⟩,⟨Z916,Z1784,Z2806,Z4013⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4157,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1139 71),Z2048,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u107 Z513 107),(R u96 Z1413 96),Z2371,Z3613⟩,⟨(R u71 Z714 71),(R u96 Z1620 96),Z2682,(R Z3948 u26 26)⟩,⟨Z949,Z1848,Z2837,Z4034⟩⟩,⟨⟨(R u7 Z297 7),(R u96 Z1191 96),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3307⟩,⟨Z574,(R (R Z1476 u89 89) u125 125),(R u111 Z2424 111),Z3854⟩,⟨(R u96 Z771 96),(R u1 Z1644 1),Z2730,Z3972⟩,⟨Z995,(R Z1901 u69 69),Z2862,(R Z4059 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4087,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1051 u69 69),Z1958,(R u57 Z2927 57)⟩,⟨(R u71 (R u70 Z345 70) 71),(R Z1316 u89 89),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3384⟩,⟨(R Z628 u69 69),(R u96 Z1519 96),(R u57 (R u50 Z2496 50) 57),Z3912⟩,⟨Z873,(R (R Z1744 u106 106) u114 114),Z2777,Z3998⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4138,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1097 70),Z2011,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z459,Z1375,(R u42 Z2341 42),Z3501⟩,⟨(R u70 Z673 70),(R u96 Z1566 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3936⟩,⟨Z926,Z1799,Z2815,Z4017⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4161,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1148 71),Z2059,(R u111 Z3257 111)⟩,⟨Z527,Z1429,(R u111 (R u107 Z2409 107) 111),Z3647⟩,⟨(R u71 Z723 71),(R u96 Z1624 96),Z2692,Z3952⟩,⟨(R (R Z973 u52 52) u148 148),Z1852,Z2843,Z4043⟩⟩,⟨⟨(R u71 Z303 71),(R u96 Z1198 96),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3311⟩,⟨Z579,(R (R Z1480 u89 89) u125 125),Z2435,Z3896⟩,⟨(R u96 Z784 96),(R u65 Z1670 65),(R Z2750 u125 125),Z3976⟩,⟨Z1000,(R u6 Z1915 6),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4072,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1013,(R u6 Z1925 6),Z2898⟩,⟨(R u71 Z312 71),Z1212,(R u107 Z2254 107),Z3321⟩,⟨(R Z601 u5 5),(R (R Z1503 u26 26) u32 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3901⟩,⟨(R u1 Z809 1),(R u42 Z1695 42),Z2755,Z3981⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4107,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1067 6),(R u7 Z1977 7),(R u122 (R u121 Z2979 121) 122)⟩,⟨(R u1 Z385 1),(R (R Z1345 u59 59) u155 155),(R (R Z2327 u105 105) u125 125),Z3417⟩,⟨(R u6 Z642 6),Z1547,(R u57 Z2506 57),Z3923⟩,⟨(R Z897 u114 114),(R Z1768 u43 43),Z2788,Z4005⟩⟩,⟨⟨⟨Z188,Z4144,Z188,Z188⟩,Z1105,Z2028,Z3198⟩,⟨(R Z496 u43 43),(R u96 Z1402 96),(R u42 Z2348 42),Z3550⟩,⟨Z682,Z1575,(R (R Z2644 u113 113) u123 123),Z3941⟩,⟨Z935,Z1828,Z2824,Z4026⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4166,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1156 71),(R u57 (R u42 Z2072 42) 57),(R u96 Z3297 96)⟩,⟨(R (R Z553 u44 44) u140 140),Z1440,(R u111 (R u107 Z2415 107) 111),Z3690⟩,⟨(R u111 (R u71 Z732 71) 111),(R u96 Z1633 96),(R Z2699 u114 114),Z3963⟩,⟨Z979,Z1881,Z2850,(R Z4048 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4076,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1035,(R u70 Z1944 70),Z2906⟩,⟨(R u7 (R u6 Z316 6) 7),(R u57 Z1234 57),Z2267,Z3357⟩,⟨Z612,(R u96 Z1510 96),(R u111 Z2470 111),Z3905⟩,⟨(R u65 Z830 65),(R u42 Z1704 42),(R u50 Z2764 50),Z3985⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4111,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1074 6),(R u71 Z1994 71),(R u122 Z3091 122)⟩,⟨(R (R Z417 u89 89) u105 105),Z1356,Z2333,Z3443⟩,⟨(R u6 Z650 6),Z1553,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3929⟩,⟨Z905,(R u107 Z1777 107),(R Z2801 u114 114),Z4009⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4154,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1127 7),Z2038,(R Z3208 u125 125)⟩,⟨Z506,(R u96 Z1407 96),Z2363,Z3602⟩,⟨(R u7 Z700 7),(R u96 Z1614 96),Z2679,Z3945⟩,⟨Z945,Z1841,Z2834,Z4031⟩⟩,⟨⟨(R u7 Z292 7),(R Z1184 u32 32),(R u42 Z2124 42),Z3304⟩,⟨Z558,(R (R Z1454 u61 61) u157 157),(R u111 (R u107 Z2420 107) 111),Z3823⟩,⟨(R Z760 u32 32),(R u96 Z1637 96),(R (R Z2722 u61 61) u181 181),Z3969⟩,⟨Z987,Z1892,Z2856,(R Z4055 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4084,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1043,(R u70 Z1950 70),Z2910⟩,⟨(R u71 (R u70 Z342 70) 71),Z1312,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3376⟩,⟨Z622,Z1516,Z2487,Z3909⟩,⟨(R u50 Z849 50),Z1720,Z2768,Z3991⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4135,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1089 70),(R u111 (R u71 Z2002 71) 111),(R Z3103 u123 123)⟩,⟨(R Z442 u26 26),(R (R Z1372 u89 89) u123 123),Z2337,Z3489⟩,⟨(R u70 Z664 70),(R u96 Z1563 96),Z2594,Z3933⟩,⟨Z921,(R u107 Z1786 107),Z2808,Z4014⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4158,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1142 71),Z2049,(R (R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u107 Z516 107),(R u96 Z1418 96),(R Z2377 u106 106),Z3642⟩,⟨(R u71 Z717 71),(R u96 Z1621 96),Z2683,Z3949⟩,⟨Z950,Z1849,Z2838,Z4039⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1193,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u96 Z3308 96)⟩,⟨Z576,(R (R Z1477 u89 89) u125 125),(R u111 (R u107 Z2425 107) 111),Z3866⟩,⟨(R u96 Z775 96),(R u1 Z1647 1),Z2736,Z3973⟩,⟨Z996,(R Z1902 u69 69),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4060 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4088,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1053 u69 69),(R u7 Z1962 7),(R u57 Z2928 57)⟩,⟨(R u1 Z370 1),Z1322,(R u111 Z2304 111),Z3385⟩,⟨(R Z630 u69 69),(R u96 Z1520 96),(R u57 (R u50 Z2497 50) 57),Z3915⟩,⟨Z876,(R (R Z1745 u106 106) u114 114),Z2781,Z3999⟩⟩,⟨⟨⟨Z141,Z4139,Z141,Z141⟩,(R u70 Z1099 70),Z2016,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z469 u106 106),Z1384,(R u42 Z2342 42),Z3505⟩,⟨(R u70 Z674 70),(R u96 Z1567 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3937⟩,⟨Z928,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2817,Z4018⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4162,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1150 71),Z2060,(R (R Z3259 u123 123) u125 125)⟩,⟨Z538,Z1430,(R u111 Z2410 111),Z3663⟩,⟨(R u71 Z726 71),(R u96 Z1625 96),Z2693,Z3955⟩,⟨(R (R Z975 u52 52) u148 148),Z1860,Z2844,Z4044⟩⟩,⟨⟨(R u71 Z308 71),(R u96 Z1200 96),(R u111 (R u107 Z2203 107) 111),Z3317⟩,⟨Z580,Z1481,(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3897⟩,⟨Z787,(R u65 Z1673 65),(R (R Z2751 u113 113) u125 125),Z3977⟩,⟨Z1001,(R u6 Z1920 6),Z2886,Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4073,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1019,(R u70 Z1935 70),Z2899⟩,⟨(R u71 Z313 71),(R u57 Z1229 57),(R u107 Z2256 107),Z3323⟩,⟨(R Z602 u5 5),(R (R Z1507 u26 26) u32 32),(R u111 Z2464 111),Z3902⟩,⟨(R Z814 u145 145),(R u50 Z1696 50),(R u50 Z2758 50),Z3982⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4108,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1069 6),(R u71 Z1988 71),(R u122 (R (R Z2998 u106 106) u114 114) 122)⟩,⟨(R u65 Z396 65),(R (R Z1346 u59 59) u155 155),Z2329,Z3424⟩,⟨(R u6 Z644 6),Z1549,(R u50 Z2547 50),Z3924⟩,⟨Z898,(R Z1772 u43 43),Z2793,Z4006⟩⟩,⟨⟨⟨Z189,Z4145,Z189,Z189⟩,Z1110,Z2033,(R u122 Z3201 122)⟩,⟨(R Z500 u43 43),Z1403,Z2357,Z3559⟩,⟨Z686,Z1578,(R Z2645 u123 123),Z3942⟩,⟨Z937,Z1835,Z2829,Z4027⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4167,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1158,(R u57 (R u42 Z2074 42) 57),(R u96 Z3299 96)⟩,⟨Z554,(R (R Z1450 u61 61) u157 157),(R u111 Z2416 111),Z3696⟩,⟨Z739,(R u96 Z1634 96),Z2700,Z3964⟩,⟨Z981,Z1884,Z2853,(R Z4049 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4078,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1037,(R u70 Z1946 70),Z2907⟩,⟨(R u7 (R u6 Z317 6) 7),(R u57 Z1235 57),(R Z2275 u106 106),Z3372⟩,⟨Z616,(R u96 Z1511 96),(R u111 Z2471 111),Z3906⟩,⟨(R (R Z840 u89 89) u113 113),(R u50 Z1705 50),(R u50 Z2765 50),Z3986⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4112,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1076 6),(R u71 Z1997 71),(R u122 Z3093 122)⟩,⟨Z421,Z1365,(R u42 Z2334 42),Z3445⟩,⟨(R u6 Z651 6),(R Z1555 u32 32),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3930⟩,⟨Z907,Z1778,(R Z2804 u114 114),Z4011⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4155,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1129 7),Z2043,Z3211⟩,⟨(R u107 Z507 107),(R u96 Z1408 96),Z2365,Z3603⟩,⟨(R u7 Z703 7),(R u96 Z1616 96),Z2680,Z3946⟩,⟨Z947,Z1846,Z2835,(R Z4032 u26 26)⟩⟩,⟨⟨(R u7 Z294 7),(R Z1187 u32 32),(R u42 Z2126 42),(R u96 Z3305 96)⟩,⟨Z559,Z1462,(R u111 (R u107 Z2421 107) 111),Z3824⟩,⟨(R Z763 u32 32),(R u96 Z1638 96),(R (R Z2726 u61 61) u181 181),Z3970⟩,⟨Z989,Z1895,Z2857,(R Z4057 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4085,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1045,(R u70 Z1951 70),Z2911⟩,⟨(R u71 (R u70 Z343 70) 71),(R u122 Z1313 122),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3380⟩,⟨Z625,Z1517,(R u57 (R u50 Z2490 50) 57),Z3910⟩,⟨(R u50 Z858 50),(R Z1742 u114 114),(R u50 Z2770 50),Z3992⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4136,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1093 70),(R u71 Z2003 71),Z3158⟩,⟨Z448,(R Z1373 u123 123),Z2339,Z3491⟩,⟨(R u70 Z667 70),(R u96 Z1564 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3934⟩,⟨Z924,(R u107 Z1789 107),Z2811,Z4015⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4159,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1144 71),Z2051,(R (R (R (R Z3237 u47 47) u59 59) u61 61) u191 191)⟩,⟨(R u107 Z519 107),Z1425,(R Z2380 u106 106),Z3644⟩,⟨(R u71 Z720 71),(R u96 Z1622 96),Z2690,Z3950⟩,⟨Z951,Z1850,Z2839,Z4040⟩⟩,⟨⟨(R u71 Z301 71),(R u96 Z1194 96),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u96 Z3309 96)⟩,⟨Z577,(R Z1478 u125 125),(R u111 (R u107 Z2427 107) 111),Z3868⟩,⟨(R u96 Z777 96),(R u1 Z1653 1),(R (R Z2747 u113 113) u125 125),Z3974⟩,⟨Z998,Z1905,(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4061 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4089,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1055 u69 69),(R u7 Z1965 7),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u1 Z373 1),Z1327,(R u111 Z2306 111),Z3386⟩,⟨Z633,(R u96 Z1522 96),(R u57 Z2499 57),Z3916⟩,⟨Z882,Z1746,Z2782,Z4000⟩⟩,⟨⟨⟨Z161,Z4141,Z161,Z161⟩,(R u70 Z1100 70),Z2019,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z474,Z1385,Z2343,Z3545⟩,⟨(R u70 Z676 70),(R u96 Z1569 96),Z2630,Z3938⟩,⟨Z929,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2820,Z4020⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4163,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1152 71),Z2061,Z3292⟩,⟨(R (R Z550 u44 44) u140 140),Z1431,(R u111 Z2412 111),Z3665⟩,⟨(R u111 (R u71 Z727 71) 111),(R u96 Z1627 96),(R Z2694 u114 114),Z3956⟩,⟨(R (R Z976 u52 52) u148 148),Z1866,Z2845,Z4045⟩⟩,⟨⟨(R u71 Z309 71),Z1202,(R u107 Z2205 107),Z3318⟩,⟨Z590,Z1490,(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3898⟩,⟨Z792,(R u65 Z1679 65),(R (R Z2752 u113 113) u125 125),Z3978⟩,⟨Z1002,(R u6 Z1921 6),Z2890,Z4068⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
