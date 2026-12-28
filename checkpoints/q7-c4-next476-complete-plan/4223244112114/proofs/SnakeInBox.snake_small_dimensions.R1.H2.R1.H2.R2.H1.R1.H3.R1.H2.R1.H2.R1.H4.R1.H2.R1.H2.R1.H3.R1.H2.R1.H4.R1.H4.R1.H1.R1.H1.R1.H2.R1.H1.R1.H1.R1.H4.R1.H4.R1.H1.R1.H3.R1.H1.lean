import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s2449439 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 128653061865496) (lf 286725) (lf 286725)) (lf 88858040197222780681601030) (lf 869299194036617376) (lf 1135037413930401964)) (node (node (lf 1433759) (lf 136353669906516) (lf 1433759) (lf 1433759)) (lf 3288719399) (lf 7315529805) (lf 17114718399)) (node (lf 819742003801809030) (lf 34638307680279) (lf 5570617367) (lf 3195211)) (node (lf 6375858207) (lf 68723570860085) (lf 140202699612367) (lf 10201653272))) (node (node (node (lf 873787397950718084) (lf 100067638165556) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104447402149) (lf 46734412161093) (lf 140203773485231)) (node (node (lf 3422724115) (lf 139654620758136) (lf 3422724115) (lf 3422724115)) (lf 12819226791) (lf 6375989323) (lf 3244301)) (node (lf 119309428007061) (lf 66524279136281) (lf 51133398278171) (lf 3162479)) (node (lf 10625756950164884652048) (lf 106115557138589) (lf 123709958062240) (lf 14630838362))) (node (node (node (lf 1237127) (lf 123157516910646) (lf 1237127) (lf 1237127)) (lf 102816082665643) (lf 647239) (lf 130857454665904)) (node (lf 29139004497941) (lf 7084346957107568115856) (lf 12396576851988690042896) (lf 3277079)) (node (lf 120407060603027) (lf 101716973658265) (lf 51133398294557) (lf 10201636888)) (node (lf 2886000675) (lf 69823216705567) (lf 16644907176) (lf 12080783412))) (node (node (node (lf 1417373) (lf 14631305306) (lf 1417373) (lf 1417373)) (lf 7315267629) (lf 129206509478091) (lf 8389492796)) (node (lf 7822122132367603810436) (lf 33538661720085) (lf 51132995624981) (lf 3309867)) (node (lf 10805813403) (lf 279256166205636650) (lf 8523620447) (lf 14630821978)) (node (lf 88253503491431971867082756) (lf 140200551866543) (lf 1941613) (lf 15704662122)))) (node (node (node (node (lf 548883) (lf 98967321215016) (lf 548883) (lf 548883)) (lf 783718705347707014) (lf 5033730115) (lf 7449960495)) (node (node (lf 1187857) (lf 128657491050586) (lf 1187857) (lf 1187857)) (lf 4228243499) (lf 14027432139) (lf 3187075)) (node (lf 31337759301653) (lf 279253966913945622) (lf 6308806678) (lf 3178833)) (node (lf 14966595743) (lf 68723570810909) (lf 1144036915530023070) (lf 12080701492))) (node (node (node (lf 303109) (lf 116560312827956) (lf 303109) (lf 303109)) (lf 128105521160329) (lf 97926090784102505085681668) (lf 16040960177)) (node (lf 5570224147) (lf 1450033) (lf 7449862223) (lf 3162383)) (node (lf 7969822186296669536392) (lf 66524279021593) (lf 423388398255423514) (lf 3309935)) (node (lf 123708011454623) (lf 139100905971885) (lf 7315431461) (lf 15704580202))) (node (node (node (lf 40134926082057) (lf 139650191573046) (lf 40134926082057) (lf 40134926082057)) (lf 129205167038635) (lf 44535120437257) (lf 2089209)) (node (lf 83417800140907063963435012) (lf 3557187603) (lf 1008921229322190992) (lf 3277083)) (node (lf 120409073901723) (lf 136902151184553) (lf 68725987057749) (lf 12080685108)) (node (lf 11208532131) (lf 106115691405495) (lf 60480388161578) (lf 12483436602))) (node (node (node (lf 253959) (lf 16913006716) (lf 253959) (lf 253959)) (lf 11879686315) (lf 120410416439491) (lf 16980476092)) (node (lf 1677910035) (lf 270245118056103956) (lf 50583239802900) (lf 3211577)) (node (lf 12684894365) (lf 279255615845777434) (lf 6376087631) (lf 15704563818)) (node (lf 99517413531813) (lf 9371810785588751548574) (lf 68726792478797) (lf 16912621692)))) (node (node (node (node (lf 1335429) (lf 11274879016) (lf 1335429) (lf 1335429)) (lf 1384489) (lf 369335856072785987) (lf 8523735087)) (node (node (lf 663569) (lf 128657893703776) (lf 663569) (lf 663569)) (lf 7449600047) (lf 15906513101) (lf 3260675)) (node (lf 252215324504653832) (lf 12819308727) (lf 136903762026649) (lf 3277149)) (node (lf 12819095703) (lf 106115557187757) (lf 53332622934096) (lf 12483354682))) (node (node (node (lf 1351813) (lf 136351522422836) (lf 1351813) (lf 1351813)) (lf 8560118005452542083208) (lf 116561924366468) (lf 15906709713)) (node (lf 10403094675) (lf 11879702701) (lf 14966972619) (lf 3293455)) (node (lf 50031738724379) (lf 101717107974313) (lf 122060489179290) (lf 3219847)) (node (lf 123708011454617) (lf 9298023808194401697948) (lf 7248314404) (lf 16912539772))) (node (node (node (lf 756683911430455428) (lf 119859250413626) (lf 756683911430455428) (lf 756683911430455428)) (lf 129205167022243) (lf 43985364615176) (lf 2039929)) (node (lf 99516339626131) (lf 3959840803) (lf 5704933395) (lf 3178789)) (node (lf 1286173) (lf 9150418326558640242840) (lf 68725718556749) (lf 12483338298)) (node (lf 1351717) (lf 106115691372719) (lf 131407546245291) (lf 1187912))) (node (node (node (lf 647215) (lf 15033172040) (lf 647215) (lf 647215)) (lf 11879686309) (lf 981897982156300482) (lf 2089087)) (node (lf 3691175955) (lf 103366442524836) (lf 14497259716) (lf 3277117)) (node (lf 2214846487) (lf 104466222637226) (lf 69825364451359) (lf 16912523388)) (node (lf 1368103) (lf 106115691389105) (lf 13429788191944845393964) (lf 98966247473176)))) (node (node (node (node (lf 1597575) (lf 128654135607336) (lf 1597575) (lf 1597575)) (lf 252224121671548936) (lf 1613893) (lf 16040943791)) (node (node (lf 1712273) (lf 136355146301546) (lf 1712273) (lf 1712273)) (lf 16040468655) (lf 5436465223) (lf 3178761)) (node (lf 119307817394327) (lf 31339772813337) (lf 136354476007576) (lf 3195245)) (node (lf 1318945) (lf 103916399665309) (lf 123710025179345) (lf 1105992))) (node (node (node (lf 188423) (lf 12886392886) (lf 188423) (lf 188423)) (lf 58827831894059) (lf 5302198343) (lf 130857723298000)) (node (lf 29138736029715) (lf 106114751766697) (lf 8781650092566125297862) (lf 3227925)) (node (lf 10404368998033204142098) (lf 136902151184567) (lf 53332555817037) (lf 1187845)) (node (lf 1335331) (lf 1564735) (lf 7382548518) (lf 10201735192))) (node (node (node (lf 1286289) (lf 138550948364346) (lf 1286289) (lf 1286289)) (lf 1417261) (lf 12175256455500821782594) (lf 136904768684216)) (node (lf 117108525703317) (lf 33538661834789) (lf 6107586627) (lf 3309863)) (node (lf 6241394717) (lf 34638710399019) (lf 1826911) (lf 1089608)) (node (lf 29140078370853) (lf 140200686117023) (lf 130857723322538) (lf 14630920282))) (node (node (node (lf 1695889) (lf 17046683720) (lf 1695889) (lf 1695889)) (lf 15906218149) (lf 6241755211) (lf 8523595838)) (node (lf 100615582834835) (lf 846777897163456660) (lf 14295793812) (lf 3350935)) (node (lf 4228112411) (lf 104466155389082) (lf 140202833862875) (lf 1187847)) (node (lf 3691323431) (lf 7121298999747529801888) (lf 139104127639757) (lf 10201137176))))) (node (node (node (node (node (lf 155655) (lf 136349643374616) (lf 155655) (lf 155655)) (lf 96218610196643) (lf 869298094524989600) (lf 1957999)) (node (node (lf 1695903) (lf 138552693194836) (lf 1695903) (lf 1695903)) (lf 4228259887) (lf 6241755205) (lf 17114587327)) (node (lf 819742003734659206) (lf 30239992635415) (lf 6308905030) (lf 3244363)) (node (lf 10805829787) (lf 68723570860077) (lf 140202699612319) (lf 11274616839))) (node (node (node (lf 1089541) (lf 102266661453876) (lf 1089541) (lf 1089541)) (lf 128105521160359) (lf 5167980613) (lf 1144045712696787118)) (node (node (lf 5570207763) (lf 139654889193596) (lf 5570207763) (lf 5570207763)) (lf 16040452263) (lf 7449731147) (lf 3260685)) (node (lf 6789122479188201341064) (lf 31339638497305) (lf 423388948615282762) (lf 3211631)) (node (lf 123705863954589) (lf 139101174472885) (lf 123709957996704) (lf 15033171975))) (node (node (node (lf 1368199) (lf 128655075131446) (lf 1368199) (lf 1368199)) (lf 129204361732267) (lf 13356253318) (lf 129757943038128)) (node (lf 46731190542357) (lf 3691421747) (lf 12396644407632502292496) (lf 3162395)) (node (lf 120409073885339) (lf 136901614280873) (lf 68725718605901) (lf 11274616837)) (node (lf 3422871587) (lf 69823216672815) (lf 1925227) (lf 12214255633))) (node (node (node (lf 1679517) (lf 15033958496) (lf 1679517) (lf 1679517)) (lf 4094009381) (lf 120410282221763) (lf 8389361724)) (node (lf 7822230220957683957892) (lf 270246767524986916) (lf 46734814781461) (lf 3211569)) (node (lf 10537361557) (lf 279256166205636634) (lf 6510338079) (lf 15033171973)) (node (lf 95119098552483) (lf 140200551866527) (lf 8389501035) (lf 16643981329)))) (node (node (node (node (lf 548899) (lf 100066832859176) (lf 548899) (lf 548899)) (lf 819747502366670982) (lf 5570601027) (lf 69826438324303)) (node (node (lf 139273) (lf 136354072559706) (lf 139273) (lf 139273)) (lf 7449468971) (lf 13758980293) (lf 3195139)) (node (lf 31337759301641) (lf 252231819058266134) (lf 51682550005782) (lf 3211601)) (node (lf 10671579287) (lf 11658617006051033448476) (lf 1843297) (lf 12214255623))) (node (node (node (lf 565253) (lf 119858847760436) (lf 565253) (lf 565253)) (lf 6789194545579406164104) (lf 117111747289283) (lf 16040927441)) (node (lf 3422773267) (lf 1369121227842879504) (lf 14027448523) (lf 3211535)) (node (lf 7969822190145161576584) (lf 11511025036863824265240) (lf 122610245001371) (lf 3342703)) (node (lf 106113677893785) (lf 139100905971869) (lf 884804) (lf 16643981319))) (node (node (node (lf 79790579942186610048679940) (lf 12886425658) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 102816082649251) (lf 43985364631620) (lf 2039991)) (node (lf 83418980732527781374738436) (lf 3959873587) (lf 696403) (lf 3211553)) (node (lf 120409073868947) (lf 136902151184537) (lf 53332555767837) (lf 12214255621)) (node (lf 11476967587) (lf 106115691405487) (lf 59380809154602) (lf 1572881))) (node (node (node (lf 647175) (lf 17047224446) (lf 647175) (lf 647175)) (lf 11611234469) (lf 129206509461699) (lf 2072764)) (node (lf 30238650343447) (lf 270246767524872212) (lf 46734747664404) (lf 3277113)) (node (lf 12684861589) (lf 105016045559963) (lf 8523604059) (lf 16643981317)) (node (lf 774711505958748292) (lf 9371810785588483047582) (lf 68726792478765) (lf 17046683665)))) (node (node (node (node (lf 1597573) (lf 116559507521576) (lf 1597573) (lf 1597573)) (lf 31338833174565) (lf 13356277955) (lf 13503584176538449985582)) (node (node (lf 1187977) (lf 136354475212896) (lf 1187977) (lf 1187977)) (lf 11879702699) (lf 15906480325) (lf 3293443)) (node (lf 252219172996694024) (lf 855785096552431766) (lf 136904298930329) (lf 3342685)) (node (lf 14966579351) (lf 106115557187741) (lf 53332622934048) (lf 1572871))) (node (node (node (lf 1613957) (lf 138550545711156) (lf 1613957) (lf 1613957)) (lf 8560118009301034123400) (lf 1630279) (lf 15906709681)) (node (lf 10403111059) (lf 106114751783081) (lf 16040714443) (lf 3326223)) (node (lf 50031738740763) (lf 101717107974297) (lf 14698496154) (lf 1105925)) (node (lf 7084274890716363292816) (lf 9298023808194401632412) (lf 7449665575) (lf 17046683655))) (node (node (node (lf 368657) (lf 123157785346106) (lf 368657) (lf 368657)) (lf 837765199746654370) (lf 1663051) (lf 16712016089)) (node (lf 117108525670547) (lf 3959840787) (lf 745555) (lf 3227941)) (node (lf 4093878299) (lf 9150449853405433495704) (lf 68725718556701) (lf 1572869)) (node (lf 29139809902627) (lf 106115691372703) (lf 130307900137643) (lf 14227767313))) (node (node (node (lf 9961593105864873607174) (lf 15704342600) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12685025453) (lf 1053955576194228418) (lf 69826438225983)) (node (lf 3691241495) (lf 103366442524820) (lf 118761551593620) (lf 3162431)) (node (lf 4228128799) (lf 104466222637210) (lf 8523604047) (lf 17046683653)) (node (lf 30239321546787) (lf 106115691323553) (lf 16980484331) (lf 100065759117336)))) (node (node (node (node (lf 1335443) (lf 136350717116456) (lf 1335443) (lf 1335443)) (lf 252227970163589128) (lf 46734143692867) (lf 17114718415)) (node (node (lf 1204243) (lf 138554169589866) (lf 1204243) (lf 1204243)) (lf 11745452199) (lf 6376005711) (lf 3211529)) (node (lf 101715631349909) (lf 66524279136309) (lf 1794139) (lf 3244397)) (node (lf 53328528793625) (lf 139100906021045) (lf 123710025113761) (lf 14227767303))) (node (node (node (lf 319495) (lf 12214403126) (lf 319495) (lf 319495)) (lf 10994520702001000833058) (lf 5302198343) (lf 130857723297968)) (node (lf 46730922074131) (lf 11879686313) (lf 1712209) (lf 3277077)) (node (lf 102815008792731) (lf 106115288703145) (lf 68725987057755) (lf 1089553)) (node (lf 2617548835) (lf 34638576148511) (lf 573478) (lf 11274616849))) (node (node (node (lf 1417361) (lf 139650460008506) (lf 1417361) (lf 1417361)) (lf 3020251173) (lf 12175328513094859710530) (lf 2072701)) (node (lf 117110136316053) (lf 33538661834773) (lf 6107586579) (lf 3162411)) (node (lf 4093878293) (lf 34638710399003) (lf 6510338139) (lf 14227767301)) (node (lf 3020234789) (lf 105015911309487) (lf 1071986469458493610) (lf 15033171985))) (node (node (node (lf 1302663) (lf 119860995244116) (lf 1302663) (lf 1302663)) (lf 15906349229) (lf 7315497035) (lf 69826371108926)) (node (lf 100615985504407) (lf 1499191) (lf 118761551593620) (lf 3227973)) (node (lf 6375596059) (lf 1548349) (lf 123710025195679) (lf 1105937)) (node (lf 3154436131) (lf 869299194305118384) (lf 139104127639725) (lf 116558433779736))))) (node (node (node (node (node (lf 286727) (lf 138548666662936) (lf 286727) (lf 286727)) (lf 100616656707747) (lf 1597507) (lf 8523735147)) (node (node (lf 1695919) (lf 139652204838996) (lf 1695919) (lf 1695919)) (lf 7449485359) (lf 7315497029) (lf 140203706269886)) (node (lf 1253401) (lf 34638307581975) (lf 6308904982) (lf 3293515)) (node (lf 10805829783) (lf 68723570860061) (lf 1008928926708908190) (lf 11275395112))) (node (node (node (lf 73733) (lf 12886376500) (lf 73733) (lf 73733)) (lf 128105521160357) (lf 5704851525) (lf 16040960233)) (node (lf 1812127763) (lf 16040583343) (lf 6375989319) (lf 3293453)) (node (lf 7969714099905612644488) (lf 66524279119913) (lf 423388948615282714) (lf 3244399)) (node (lf 106113677910169) (lf 139101174472877) (lf 1013431976446263456) (lf 15033491552))) (node (node (node (lf 1630343) (lf 136351656640566) (lf 1630343) (lf 1630343)) (lf 102815948431523) (lf 13826056326) (lf 679987)) (node (lf 46732801155093) (lf 3959857203) (lf 15101206735) (lf 3195163)) (node (lf 102815008776339) (lf 136901614280857) (lf 68725718605853) (lf 11275378728)) (node (lf 3422904355) (lf 69823216672799) (lf 61030211084331) (lf 12215001142))) (node (node (node (lf 1679533) (lf 15705047146) (lf 1679533) (lf 1679533)) (lf 7315234853) (lf 129206375243971) (lf 68726725247036)) (node (lf 1237015) (lf 270246767524986900) (lf 51132995510293) (lf 3309873)) (node (lf 12684861595) (lf 279256166205571098) (lf 69825498701903) (lf 15033475168)) (node (lf 99517145063587) (lf 7084410014100092207262) (lf 7315742797) (lf 16644186232)))) (node (node (node (node (lf 9518817198302440767492) (lf 102265856147496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 819750800968704134) (lf 5033746499) (lf 69826438324271)) (node (node (lf 270353) (lf 138553095848026) (lf 270353) (lf 270353)) (lf 4228243495) (lf 15906480331) (lf 3219847)) (node (lf 18143619751945) (lf 279253966913847318) (lf 136904298930389) (lf 3342673)) (node (lf 12819095707) (lf 11658900734477227884572) (lf 53332690051153) (lf 12214919222))) (node (node (node (lf 1122437) (lf 123157382692916) (lf 1122437) (lf 1122437)) (lf 8560118009301034123428) (lf 112163408068740) (lf 16040927409)) (node (lf 5570256915) (lf 97318524526761) (lf 14966989007) (lf 3244303)) (node (lf 7969822190145161560200) (lf 11511308765289750265880) (lf 14899962058) (lf 3252619)) (node (lf 123705863938201) (lf 7084401006900703232156) (lf 884772) (lf 16644104312))) (node (node (node (lf 79791760605864921497911300) (lf 12482838586) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129204361715875) (lf 40136872591368) (lf 2089143)) (node (lf 99516071190675) (lf 3691405347) (lf 6107603027) (lf 3277089)) (node (lf 837756402579759250) (lf 136901614182553) (lf 68725987057741) (lf 12214902838)) (node (lf 11476983971) (lf 106115691405471) (lf 60480320782378) (lf 1573009))) (node (node (node (lf 385055) (lf 14227767368) (lf 385055) (lf 385055)) (lf 12684992683) (lf 129207314800843) (lf 16980476092)) (node (lf 2080579607) (lf 103916265447573) (lf 50583239688212) (lf 3309881)) (node (lf 846764701413228692) (lf 103916399583387) (lf 6376087583) (lf 16644087928)) (node (lf 810742502000967812) (lf 9371806279240076607646) (lf 8389501005) (lf 17046839422)))) (node (node (node (node (lf 1204359) (lf 119858042454056) (lf 1204359) (lf 1204359)) (lf 22542605918217) (lf 13624713411) (lf 17114718443)) (node (node (lf 1319057) (lf 138553498501216) (lf 1319057) (lf 1319057)) (lf 11879702695) (lf 1062963875027697860) (lf 3326211)) (node (lf 252219172996677640) (lf 1515577) (lf 123159866671256) (lf 3318163)) (node (lf 14966841503) (lf 139101174472891) (lf 53332622835744) (lf 1572999))) (node (node (node (lf 1105927) (lf 139650057355316) (lf 1105927) (lf 1105927)) (lf 8560118009301034107016) (lf 4899528771) (lf 15906513073)) (node (lf 84672462880915) (lf 11879702697) (lf 16040714439) (lf 3178773)) (node (lf 50031738707987) (lf 106115288719529) (lf 122060489179290) (lf 1089543)) (node (lf 8264866511433774596240) (lf 9298010295745849426076) (lf 901190) (lf 17046757502))) (node (node (node (lf 630813) (lf 128655343566906) (lf 630813) (lf 630813)) (lf 1053937981860438178) (lf 58829979623499) (lf 16712016057)) (node (lf 117110136283283) (lf 1482805) (lf 680003) (lf 3309861)) (node (lf 6241361947) (lf 1531963) (lf 105180088500219139439820828) (lf 1572997)) (node (lf 2751766563) (lf 140200686117047) (lf 131407411765419) (lf 14228267092))) (node (node (node (lf 1302673) (lf 16643981384) (lf 1302673) (lf 1302673)) (lf 15906250925) (lf 1679437) (lf 8523726942)) (node (lf 84022336846697872777953286) (lf 101167217803412) (lf 14497259668) (lf 3277119)) (node (lf 6375612447) (lf 855787295844155546) (lf 8523603999) (lf 17046741118)) (node (lf 2751782947) (lf 106115557171361) (lf 15906726093) (lf 102264782405656)))) (node (node (node (node (lf 1597587) (lf 138549740404776) (lf 1597587) (lf 1597587)) (lf 252227970163572744) (lf 4899512387) (lf 17114718383)) (node (node (lf 1543675923) (lf 139653681234026) (lf 1543675923) (lf 1543675923)) (lf 12819226795) (lf 7449747535) (lf 3178765)) (node (lf 119307817394325) (lf 31339772715033) (lf 52233044189211) (lf 3309933)) (node (lf 53328528777241) (lf 139100906021021) (lf 123709622460577) (lf 14228185172))) (node (node (node (lf 581639) (lf 116560447045686) (lf 581639) (lf 581639)) (lf 10994736874783114616866) (lf 598087) (lf 1071986469257216176)) (node (lf 46731190509587) (lf 12953460909) (lf 53331750412361) (lf 3211543)) (node (lf 120407194837147) (lf 106115288703129) (lf 53332555816989) (lf 1187973)) (node (lf 2885984291) (lf 69823216705591) (lf 7382548518) (lf 11275477032))) (node (node (node (lf 1679505) (lf 1572936) (lf 1679505) (lf 1679505)) (lf 7315234859) (lf 12175328519692063703115) (lf 68726792364093)) (node (lf 117110136348821) (lf 29140480991253) (lf 1744981) (lf 3195179)) (node (lf 6241361941) (lf 33539064487963) (lf 69825498701915) (lf 14228168788)) (node (lf 3557105701) (lf 105015911309471) (lf 129758144315562) (lf 15033573472))) (node (node (node (lf 1433735) (lf 123159530176596) (lf 1433735) (lf 1433735)) (lf 8707709976289488486564) (lf 5436448837) (lf 69826371108926)) (node (lf 711652314142883974) (lf 34638441930791) (lf 6376022087) (lf 3342661)) (node (lf 4228112407) (lf 33539064504365) (lf 140202833862863) (lf 1187975)) (node (lf 3691307043) (lf 869299194305118368) (lf 16980484301) (lf 119856968712216))))) (node (node (node (node (node (lf 286739) (lf 139648178307096) (lf 286739) (lf 286739)) (lf 100617059377319) (lf 4765294659) (lf 7449960527)) (node (node (lf 927837191354318982) (lf 123159932829786) (lf 927837191354318982) (lf 927837191354318982)) (lf 3154468903) (lf 7315628109) (lf 3162371)) (node (lf 18143619768341) (lf 279253966913945638) (lf 5503500310) (lf 3342667)) (node (lf 12819112095) (lf 68723570810925) (lf 1144037465621381278) (lf 12080021511))) (node (node (node (lf 172037) (lf 12080185396) (lf 172037) (lf 172037)) (lf 128105521225897) (lf 5704884293) (lf 16040960209)) (node (lf 3422740499) (lf 8781505959783715651750) (lf 7449731143) (lf 3326221)) (node (lf 7969822190145161576596) (lf 66524279119897) (lf 423388948615217178) (lf 3285391)) (node (lf 123705863954585) (lf 139101174472861) (lf 123709555343520) (lf 15704342535))) (node (node (node (lf 1122313) (lf 138550679928886) (lf 1122313) (lf 1122313)) (lf 129204227498147) (lf 44535120453641) (lf 671794)) (node (lf 46732801187861) (lf 3557187619) (lf 15101206733) (lf 3244315)) (node (lf 120407194820755) (lf 106115288604825) (lf 53332555767885) (lf 12080021509)) (node (lf 225203073663139875) (lf 11732412989545260630046) (lf 60480388161610) (lf 12482723857))) (node (node (node (lf 918828892453732484) (lf 16644571256) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315365933) (lf 129207314784459) (lf 2072812)) (node (lf 30238247673875) (lf 252230719546621972) (lf 50583239802948) (lf 3178809)) (node (lf 10805813397) (lf 270248416591036442) (lf 69825498701855) (lf 15704342533)) (node (lf 99517413499043) (lf 9371810785588751548590) (lf 7315742765) (lf 16912449553)))) (node (node (node (node (lf 1204357) (lf 12886278184) (lf 1204357) (lf 1204357)) (lf 819750800901554310) (lf 5570617411) (lf 8523735119)) (node (node (lf 401425) (lf 139652607492186) (lf 401425) (lf 401425)) (lf 7449468967) (lf 14027432133) (lf 3227907)) (node (lf 252219172996694036) (lf 279253416822489110) (lf 123709622493337) (lf 3195229)) (node (lf 14966579355) (lf 106115557187765) (lf 53332690051105) (lf 12482723847))) (node (node (node (lf 1220741) (lf 128654940913716) (lf 1220741) (lf 1220741)) (lf 8560081976655523119240) (lf 116561454579844) (lf 16040730801)) (node (lf 10134659219) (lf 106114751783085) (lf 16040730831) (lf 3260687)) (node (lf 1269787) (lf 106115288719541) (lf 14899962010) (lf 3187075)) (node (lf 123708011454621) (lf 9298023808194401697964) (lf 557092) (lf 16912449543))) (node (node (node (lf 684626317392527492) (lf 116560715481146) (lf 684626317392527492) (lf 684626317392527492)) (lf 129205167055019) (lf 43985364631560) (lf 17047683254)) (node (lf 117108257235091) (lf 3691405331) (lf 5704933443) (lf 3293473)) (node (lf 981871590655615122) (lf 9150449853405433594024) (lf 68725987057693) (lf 12482723845)) (node (lf 93469629776035) (lf 140200686117051) (lf 131407546245323) (lf 589841))) (node (node (node (lf 647199) (lf 14630469704) (lf 647199) (lf 647199)) (lf 15906218155) (lf 129207314768067) (lf 16980476092)) (node (lf 3691192343) (lf 103915996881045) (lf 119311307415701) (lf 3178813)) (node (lf 1302559) (lf 105015911211163) (lf 69825364451407) (lf 16912449541)) (node (lf 810742502202318980) (lf 106115691421857) (lf 8389500973) (lf 92369177608216)))) (node (node (node (node (lf 1335431) (lf 123156577386536) (lf 1335431) (lf 1335431)) (lf 252227970163589156) (lf 111063963566275) (lf 16040943823)) (node (node (lf 1450129) (lf 139653010145376) (lf 1450129) (lf 1450129)) (lf 12819243183) (lf 1695823) (lf 3350935)) (node (lf 119307280507029) (lf 31339772813353) (lf 136354006204568) (lf 3178861)) (node (lf 8191210140627843104918) (lf 103916399665325) (lf 53332488618016) (lf 589831))) (node (node (node (lf 73735) (lf 102266795671606) (lf 73735) (lf 73735)) (lf 1400875) (lf 4899528771) (lf 15638077617)) (node (lf 1220629) (lf 12953460911) (lf 16040845519) (lf 3195157)) (node (lf 10404224882845128286226) (lf 106115288719513) (lf 53332555817045) (lf 139269)) (node (lf 8265006124671624741008) (lf 9298023808193998979228) (lf 901158) (lf 10200743953))) (node (node (node (lf 9887797121271134814212) (lf 136351925076026) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1053944578930204834) (lf 58829979607107) (lf 16711884985)) (node (lf 99516339658901) (lf 31339638579237) (lf 679955) (lf 3227943)) (node (lf 4093911069) (lf 34638710399027) (lf 105181121531399715726917660) (lf 589829)) (node (lf 3557072931) (lf 140200686117039) (lf 130857723322570) (lf 14630469649))) (node (node (node (lf 1433745) (lf 16912449608) (lf 1433745) (lf 1433745)) (lf 12684992677) (lf 5167996997) (lf 8523726910)) (node (lf 87421443301523) (lf 103366241058964) (lf 118761551593620) (lf 3309887)) (node (lf 2080595991) (lf 103366643761306) (lf 123710025195727) (lf 139271)) (node (lf 3154452519) (lf 106115557105825) (lf 15906726061) (lf 12886147096)))) (node (node (node (node (lf 1597603) (lf 139649252048936) (lf 1597603) (lf 1597603)) (lf 97318121824421) (lf 5704818755) (lf 140203773485263)) (node (node (lf 1812111379) (lf 138555109113976) (lf 1812111379) (lf 1812111379)) (lf 16040452267) (lf 5302214727) (lf 3195149)) (node (lf 119307280490633) (lf 66524279136297) (lf 51133398278219) (lf 3342701)) (node (lf 10625473221738958618640) (lf 106115557138605) (lf 123709958062288) (lf 14630469639))) (node (node (node (lf 1122439) (lf 119858981978166) (lf 1122439) (lf 1122439)) (lf 10994736881380318609451) (lf 581699) (lf 130857723101360)) (node (lf 46732801122323) (lf 12953460905) (lf 53331750395977) (lf 3227927)) (node (lf 102814874558611) (lf 136902151184565) (lf 68725718605909) (lf 10200743941)) (node (lf 3422855203) (lf 69823216705583) (lf 16712016041) (lf 12080021521))) (node (node (node (lf 1286277) (lf 14228652116) (lf 1286277) (lf 1286277)) (lf 4094042157) (lf 120410416455883) (lf 8389492828)) (node (lf 6641530511650192507012) (lf 33538930286629) (lf 51132995625029) (lf 3244331)) (node (lf 6241624093) (lf 34638576115739) (lf 6510338127) (lf 14630469637)) (node (lf 3557138469) (lf 140200551866551) (lf 130857655943338) (lf 15704342545))) (node (node (node (lf 1695879) (lf 128657088397396) (lf 1695879) (lf 1695879)) (lf 1433647) (lf 6241787981) (lf 17114718431)) (node (lf 819738705199775878) (lf 34638441930775) (lf 6376022039) (lf 3162443)) (node (lf 6375596055) (lf 33539064504349) (lf 140202833862815) (lf 10200743943)) (node (lf 3691372583) (lf 869299194305052832) (lf 16980484269) (lf 123155503644696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x58c0a6807500cd 0x2092452c02f0162 0x13da453c8390636 0x10542eb48a981b6) (w 0x22b635580729157 0x1cc34587310d55 0x7f40ff88af801a 0x22ce21288709163)) (q (w 0xdca45ac3bd0ced 0x160429648b7871e 0x19a45dc46d1173 0x16b22fcc5fb0bf2) (w 0x1cbc34e45fb83a2 0x3445ec0570d0e 0x2306343800c917f 0x1a3602b868d0d3d))) (q (q (w 0x1cc436548c38d56 0x9ec2468066918b 0x22f2463c5d90bbe 0x21f245ec00d03be) (w 0x7e418348b39166 0x232e07783089193 0x14ba466c41f0b55 0x65429748cf8296)) (q (w 0x2dc27448d186e6 0x3cc07888b091a7 0x235e246866691ab 0x2366246826f00cd) (w 0x171a46dc2a5010d 0x74417b48dd8bc6 0x237e27585af016e 0x16ba25ac4b511b5)))) (q (q (q (w 0xc5c17348db884a 0xe0417148e18586 0xe8c20148e3858a 0x239e26684ea91cb) (w 0x134c2b484410a05 0x140c25485b491d3 0x9c17348eb8882 0x1cb436b48ed8052)) (q (w 0xac01485ae8daf 0x23c621d85b491df 0x19a479c53b0cc5 0xafc11943a5874a) (w 0x100a47bc34911eb 0x157433c48f9857e 0x23f61e788b691f7 0x239a47fc5590cf1))) (q (q (w 0x13c2473c02b004e 0x132c27549018856 0x186c262863e9207 0xac0138902920b) (w 0x242615f8400920f 0x242e28184a70ce9 0x1b12486c5610cf1 0x4e435586c58e62)) (q (w 0x12a433b490f80e6 0x6541f549118cf2 0x1b0e39786c29227 0x19d248ac5ff00cd) (w 0x127433a49178ab2 0x246e2b285951233 0x1d6a48ec2a1010d 0x10f42dd491f920e))))) (q (q (q (q (w 0x24562fe89149243 0x19aa491c60f0ce9 0x52c1bc49258746 0x24a616182e6924f) (w 0xd8a495c64509d5 0xee4486492d8702 0x1cc34b86b2925f 0xcec15f83f88d2f)) (q (w 0x24c61c782f08d67 0x242247cc33b11f1 0x126c48c49338676 0xa401389289233) (w 0x24d621e85b49253 0x1bd2387c8c50e1d 0x1cc1e386af0e4e 0x23162f187668deb))) (q (q (w 0x19d249bc3bd1219 0xa8c11949398c06 0x24a618d89289277 0x190249ec2bf07f5) (w 0x45249fc4b30956 0x250e19189418092 0x17f403383a70cd5 0x16824a2c6670bfe)) (q (w 0xe9c1d24947835e 0x25262fe8666874b 0xebe1d88061075d 0xb9a1d8c72f0dfd) (w 0x1bfe06281dd0646 0xb924a5c4250b55 0xf54200494d818a 0x178c32f494f8f8a)))) (q (q (q (w 0x254e21e850292a3 0x197a460c6891181 0x255e3ee89558a92 0xffa4acc94b0fa1) (w 0x2541ff495b879e 0x1a7402b495d812e 0x25861b887c892bf 0x16e24b1c1f10b6d)) (q (w 0x8bc21e860303e2 0x25c04985bf0c82 0x3ac45845b98132 0x1de439c808901ce) (w 0xb0c46a830892cb 0x1f143bc87390112 0x1f041cd866a92cf 0x1d41dc83e512ce))) (q (q (w 0x2354284496780ee 0x1ce404486850ab2 0x1fb430386030ef2 0xc224b4c5b30c0a) (w 0x1f043dc82c312ca 0xee44b3833b068e 0x181c32687c512d2 0x180449086050fda)) (q (w 0x16c49a86030c7e 0x107404c809700ba 0x24824b3c7e10fa2 0x259c4b4c22b03e2) (w 0x7443e880970126 0x1f3447287c092cf 0x180432687c50636 0x180c302863f0fda)))))) (q (q (q (q (q (w 0x25c04a805d00b6 0x16dc18a87e10132 0x259c18a822b03e2 0x16ac3e885b90fca) (w 0x16e60e880970126 0x1f42472c0c51205 0x3041724967887a 0x25b64b385b492d7)) (q (w 0x25418d894f0f99 0x180c4b6496f812e 0x25c2dc85e10c7e 0x24843e845b98132) (w 0x25c049822b03e2 0x172423d845892db 0x3bc18545cd8b9a 0x25ce077850692e3))) (q (q (w 0x1a2a461c8c300e5 0xb2c323468b8e62 0x25de1cd87c912eb 0x22405d80c3117d) (w 0x19824bcc7790e72 0x25f63f4897b8bc6 0x139c2f284cf12f1 0x16aa4bfc5ab09da)) (q (w 0x1f324c0c5e5084e 0x134445f49838746 0x7e42dd4985899e 0x262620c84f8930f) (w 0xccc17b89770f89 0x178c4ac49778242 0x1784333498b8faa 0x262c4c187e8931b)))) (q (q (q (w 0x1ef40ee87c1131f 0x25e24c8c7e10b72 0x26044bf84e9083e 0x150429987d892f3) (w 0x1a1c344869d00ae 0x26c058800d08e6 0x237c070841f003a 0x1ee44bc899105ee)) (q (w 0x1cf44c587e912ee 0x22403c805d00b2 0x132c0e887790e72 0x7743e087d51302) (w 0x16e43de81db03aa 0x263c17846878fc2 0x1f040e887e10d0e 0x1a1e2dc87bd03ba))) (q (q (w 0x1f044c1897d0fc1 0xdec2dc87bd03ba 0x1a762f186648d13 0x1f040e8868905e1) (w 0x1a262dc87bd03ba 0x1f1418683b912b9 0x44410a87cd065e 0x13544604215862a)) (q (w 0x257621a844c91bf 0x1f324bbc4230b55 0x85407787c5065e 0x1a240ee87c1016e) (w 0x74417b85b90f7a 0x16e43de81dd0f82 0x25e606d82f6842b 0x1f040e882150f72))))) (q (q (q (q (w 0x16e43de868703ba 0x178c4c485aa842b 0xbb43e683a30fd2 0x1f043438689042a) (w 0x1f842dc87bd03ba 0x16e630185b6842b 0x1f22343c6050b6d 0xef41ff8689872a)) (q (w 0x1524274497d8772 0x158433a497f8996 0x262e30285b49307 0x1fa24c7c4cb09d1) (w 0x26462f085e30cde 0xb2c4c9c4cb0c8d 0x265e2f185ac932b 0x19d24ccc37b0cdd))) (q (q (w 0x26762b0899b8c0a 0x1f124cfc98d0b59 0xee433c49a18672 0x269630185b49347) (w 0x139a4d3c4cb09cd 0x17cc31f49a9884a 0x26ae04c80970c2a 0x14124d6c0ef0a09)) (q (w 0x77417349af8996 0x26ce0ee85ae9363 0x263a4dac37b0cc5 0xc844a749b7816e) (w 0x253e04b8095062a 0x1ee44d6864d0f89 0x26ee26589529373 0x16da4dec2c30c8d)))) (q (q (q (w 0x7e42db49bf83fa 0x270e2f085aa9383 0x18fa4e2c5e10bad 0x7742d649c79272) (w 0x272e20c84f69393 0xd3e1a780db06a5 0x26921a9c0b71395 0xb0c17144338866)) (q (w 0x27361c086629397 0x4b24e7c5e10cbd 0xdec1fc49d181b6 0x275645b87c893a7) (w 0x275e3f086150c7d 0xc224ecc0e50a09 0x10642d549db81ca 0x277e0e885ae93bb))) (q (q (w 0x2786269855b0a09 0x254a4f1c3bd0cf1 0x191a4f2c4d30ab6 0x180c49a49e786ba) (w 0x27ae21e850693d3 0x26a2356c6ad00e5 0x134c4a949ed899a 0x27c6301867693df)) (q (w 0xb0c4f9c4d30c8d 0x25c04a897c93eb 0x25f44d0840092fb 0x25f604b80950772) (w 0x112a4d0c3b90ced 0x109427649f7884a 0x27ee30185d893f3 0x27f6161831b0611))))))) (q (q (q (q (q (q (w 0x276a4ffc1570b25 0x7744704a018772 0x281616282e29407 0x3d435787270d81) (w 0x1cbc39046c180e6 0xbc01984f88e43 0xbc0b58914940f 0x282e20a84729413)) (q (w 0x191a354c72f0d51 0x5942994a0d858a 0x28463d68086941f 0x284e16282c3106d) (w 0x2856017803309ed 0x132248ec0431239 0x5ac0704a178922 0x12d250cc2f505e2))) (q (q (w 0x15d433c44b587ba 0x198a50ec3c51437 0x14224ffc54f13fe 0x10f42844a1f81de) (w 0xfa404083e69443 0x59446b806687cf 0xfa6297852d04f6 0xef41b14a238cd6)) (q (w 0xe3c1fc4a258596 0xdc40b288c6944f 0x134c43d4a2986f2 0x28b61bd86609457) (w 0x167a517c93510d9 0x131c518c1b10a2e 0x28842ac856110fa 0x5a41c8806710da)))) (q (q (q (w 0x1d7415f840107f6 0x192c32688850faa 0x21b2519c0e5066a 0x28cc18981f11242) (w 0x5240cb4a33866a 0x5840da4a358352 0x7c41154a378306 0x28ee1c783fc9473)) (q (w 0x19d251ec25106e1 0x7c41854a3f8aba 0x290e29d865e9483 0x28e2522c1cd06e1) (w 0xe543364a3983a2 0x29261278370948f 0x292e1418281060d 0x1a8437dc72d0df5))) (q (q (w 0x1422526c0570852 0x1564077830b0b66 0x322d9c6030d0a 0x153432f468b8d16) (w 0x3bc18c830a949f 0x6242004a518586 0x295620c844a94a7 0x295e31d84910c81)) (q (w 0x190a52cc59d0c85 0x21ec2ce852d091a 0x260c2ac856b10fa 0x196452b86030cea) (w 0xe4403382bf0692 0xafc1fd84010726 0xd242df8649110a 0x21ea52dc7d50eba))))) (q (q (q (q (w 0x134c2814a5d8a76 0x1c543524a5f8ad6 0x191418546a580ae 0x5741724a61935a) (w 0x29961c4866314c7 0xb92533c3c31185 0x19e2534c0c10712 0x29b61e28a6b8ace)) (q (w 0x29be148828f060d 0xe241c3854d00ad 0x198a538c6610cbe 0x29d62a78a738712) (w 0x29de2f685ef00ad 0x1aac398869f14e2 0x1d6c3cd891b00e6 0xc6c5378a6d0fa6))) (q (q (w 0x16b253cca750586 0x1a7c53b4a7b84c6 0x29de03986ab0e62 0x29d43e9875b0f36) (w 0xb9253ec2c314de 0x1644227865d021a 0x29f42b2849d094e 0x4361618a6d14f2)) (q (w 0x19d41e1856514ed 0x1d6c3cd810d0cee 0x43653a8a6d0fa6 0x29de30185590d09) (w 0xfea53ec38f1279 0x165253fc2bf145a 0x1a1431f85590976 0xafc200819913d2)))) (q (q (q (w 0xe544418a7f0bc2 0x8aa53fc86d127a 0x13c0e880ef1482 0xdec0d882e30ff6) (w 0x1f543ae83fb0802 0x21f415f82c30f3a 0x29f4414831b14fe 0x28cc41e8a5b1102)) (q (w 0xb0c2d989349483 0xd1c19d87fb1052 0x20f44368a41062a 0x9522d9c8851466) (w 0x1aa40394a4184de 0x19dc48d8a668d53 0x11d41328a6d14ea 0xc6c53c82e30cc2))) (q (q (w 0x20a444180670586 0xe541c983910332 0xfec200837b071e 0x1e6c3ea875d057e) (w 0x28cc41e87d30eb6 0x246e52d88810b66 0x258a533c15d0cc5 0x18fc11589638c06)) (q (w 0x198417185e103a2 0x13c161831b098e 0x6c4414888300ce 0xe3c1ca83930722) (w 0xafc1fd840106f6 0x1f543ae891b10fa 0x20f452d88810f3a 0x17dc033491b9466)))))) (q (q (q (q (q (w 0x9240334a7d8bea 0x29f431f8371098e 0x21f40d7860510fe 0x1d741ff819914f2) (w 0x2204519883d0faa 0xcec41485b314b6 0x29e630182bf1236 0x43431f84c710f9)) (q (w 0xe4433080670bc2 0x1d7453c837b0726 0x20f418a85b30faa 0x1fec19d88291466) (w 0x2204436891b068e 0x43630182bf14b6 0x220c52dc3950cd5 0x2e4087410d821a))) (q (q (w 0x103c182843b1162 0x1e6c32385b70b6a 0x66416187d30eb6 0x43433b83c507fe) (w 0x1fec19d8829057e 0x16cc48d8315068e 0x103e519883d10da 0x19c519c4c70b45)) (q (w 0x103c1c983f50722 0x19d42ac898310fa 0x246c2d987d50eba 0x63c1b9410d821a) (w 0x103e12082a687eb 0x29c42f585e900ad 0x1cc35587310d3e 0xff22d9ca750c16)))) (q (q (q (w 0xc64465469f82c2 0x246e23684b88d57 0x29c631d84af0c85 0x29e625b84ad0c81) (w 0x19a253fc1ab0805 0x6bc2014a818be6 0x29f443f4a838726 0x1d7430186050c7e)) (q (w 0xee454186770faa 0x131415f83cf110a 0x4341e583cd010e 0x22c2541c79d0faa) (w 0xc2420e817f01ce 0x17842d58679060e 0x1e6c301863f10da 0xb0c15f87d30eb6))) (q (q (w 0x28c42d14a858cee 0x2a1e236852c9463 0x2214541892f10f9 0x2a12541c10d079e) (w 0xee4497887d098a 0xf2c1e68087092e 0x1fec18a879d0faa 0x20a41e4883d068e)) (q (w 0xf3c4428a830676 0x1941db410d821a 0x7940f482549507 0x282e2458a0a950b) (w 0x7aa51bc095146d 0xc40f641eb8062 0x10c6019843083db 0x822216c0330859))))) (q (q (q (q (w 0x10c10742098086 0x82e021820a841f 0x40a0f7c03103dd 0x10c10641038082) (w 0x3fe02080fe841b 0x3f2080c0410201 0x2540da40fd8082 0x13e01f804e836b)) (q (w 0x6ca0dbc095036d 0x25c16041b3812a 0x38e01780e28583 0x37a070c02f01c1) (w 0x26426440df805e 0x14601f80508993 0x1112217c033085d 0x1142214445808a))) (q (q (w 0x285e04c8a168887 0x322544c33f1261 0x9402640c9804e 0x130604884c0809b) (w 0x12a261c0910985 0xac2144025804a 0x80601d82008097 0x78207ac03901e9)) (q (w 0x9c06541e18052 0x68604681a08197 0xaaa0cfc08d033d 0xc544b7408f811e) (w 0x11602284b48557 0x2352214c03b1161 0x1a3c00644b58072 0x1a46348800c8d1f)))) (q (q (q (w 0x32349c6930019 0x1a8c02b400d8d2a 0x1a8635080568d2b 0x1ca02bc6a700ad) (w 0x1ac403946a38d5e 0x1a9e39786da80e7 0x1ada357c72f0de5 0x1cc436e46b18e62)) (q (w 0x1b6e39887008d6f 0x1ae236ec7310e31 0x1cb435f46b98e5a 0x1b4e39686d28d7f) (w 0x1a42347c72d0d1d 0x1c9c34a46918e4e 0x1a8e39386a28d2b 0x1c12367c7150d9d))) (q (q (w 0x1c5434946f38e2a 0x1ce38a80728d27 0x15a006c6f90019 0x10401040578df2) (w 0x1fe03f80208083 0x8237cc7330041 0xfc0104035806a 0x10e0218020807f)) (q (w 0x8203dc07b0041 0x1dec010407d80fa 0x1c163be80208e03 0x8238ac7a10041) (w 0x1e1401047198f22 0x1cb63c080208e4f 0x82397c7890041 0x1ea401047318f32)))))))) (q (q (q (q (q (q (q (w 0x1dee3da80208e67 0x823bec7ad0041 0x1ec401047818f4a 0x1e263c680208f0b) (w 0x823c6c7950041 0x5404340218f3a 0x5e00b8086802b 0x13200cc019010d)) (q (w 0xdc012404d806e 0xde045804c804b 0x13a012c08b0049 0xb4028404d805a) (w 0x14601186f8809f 0xfa01ac7350069 0x1cec380403f805a 0x1be639e8704810f))) (q (q (w 0x1c62380c7610e29 0x1d1439347058ea2 0x1c663a0872c8e2b 0x1cc2393c7490e5d) (w 0x1da4399472d8eb2 0x1cc63ba877a8e5f 0x1e02399c76d0ef9 0x1dc43c2473d8eca)) (q (w 0x1dee3a687888ee3 0x823bec7550f19 0x76c2d640218eba 0x175c13785de8f03) (w 0x1e2623784168f0b 0x11bc233842d09e1 0xbcc13b81ea8f1b 0x1e5606a879185ea)))) (q (q (q (w 0xc2a3ccc1dd11c5 0x191c2dd879d8a02 0x18c0a647a183f2 0x1e5600d87948f4b) (w 0x20fa3d4c2690bb1 0x13a3d6c7fd01de 0x1ec2c347b18126 0xbc17a47b580fe)) (q (w 0x2042c348b18062 0x207c4c3884891ab 0x2a2e2f185aa92df 0x2a3603c80750b0d) (w 0x2272547c18f0299 0x2a4e2d58a918bc6 0x20e254ac9e31071 0x2a544254a97877a))) (q (q (w 0x224429d8888952b 0x4060c981009533 0x12c42ef878504a5 0x29f42eb4a9b810a) (w 0x94453e85d8953b 0xa7c15181ce953f 0x2a8e0c481b49543 0x2a9644b853b111d)) (q (w 0x2a9e19480490439 0x1fba554c5e31085 0x1fca555c321063e 0x2aae555880b0652) (w 0x2ab606e83a105e5 0x222a557c2511451 0xc1a558c8930a76 0x156c4474ab38596))))) (q (q (q (q (w 0x15ac4434ab5912e 0x202a55acab50ac2 0x208255bc8090636 0x2ade55b831f064a) (w 0x2ae640783251049 0x22b255dc2c513e5 0x3144d84abd8d8a 0x2afe4f9887a9363)) (q (w 0x2b0643e855b10f5 0x20aa561c2c51325 0x2b0c4168ac58ab6 0x2b2616587a0958f) (w 0x151c565c42709cd 0x2b3e325883e959b 0x2b460cf86950d99 0x20f2569c64b1081))) (q (q (w 0xe9c2fc4ad58c96 0x2afa56bc6670cd6 0x208255fc2c51586 0x179c3c04ad98c96) (w 0x1c0c350845b15b7 0x127c32382d10d1e 0x107c09881350a06 0x139c2928523084e)) (q (w 0x1efc4158537099a 0x202441687470f0e 0x1b1a24fcabf1052 0x191c09b82c70d1e) (w 0x4da56ec50502ee 0x2fc56e4abd957a 0x263c292841f018e 0x19e44474add89ce)))) (q (q (q (w 0x2b86506882c95bf 0x6400a80170e01 0x2b1c5604ae38fb2 0x156c56e449f893e) (w 0x208c4288537099a 0x214c427874f0f1e 0x2342ca449f893e 0xc8c5024ac18122)) (q (w 0xd6e1ad819f158f 0x281404e83230195 0x14e44af837d05d2 0xd6a29cc2c50a7a) (w 0x14e429285930262 0x1a8c35486bb0d9a 0xf41df8675094e 0x1a821adc17d1582))) (q (q (w 0x4d445f45398d72 0x24341de8ad88a7b 0x134c5708abb106a 0x2b764f18ace95b3) (w 0x1a4606586910d75 0x2ad456c8add111d 0x14141ad867895b3 0xefc461435b8a06)) (q (w 0x179c1bf8add8782 0x19e433a860b0bca 0x22242d682e30bcb 0x774192886115ae) (w 0x1d8440a87d91116 0x223c3af879f0fae 0x1d8655a82c51576 0x1ab4294840d0d1d)))))) (q (q (q (q (q (w 0x129c0be83bf06be 0xb4c28185050cf2 0x134c51f864705a2 0x1d1c3c387bf1056) (w 0x2ad43b08835105a 0x134c0ee835a86bf 0x20cc3b7881d1146 0x2b641af888d112a)) (q (w 0xd5424f84dd156a 0xd7e1de830886b7 0x1a1a24fc34b0cb1 0x764171476183f2) (w 0x6641ff41d986fa 0x12fe25f85908f3f 0x1f660fb81f5115d 0xb9a55dc4d90c8d))) (q (q (w 0x28121a9c5af06a6 0x77419285ad0bca 0x2b661e086788bcb 0x2b862f880570e3d) (w 0x27242d784851582 0x12143464ae583ba 0x248c573c5af115a 0x1a3a574c1dd1392)) (q (w 0x2aec3238aeb89b6 0x2bbe2a384be95db 0x2bc626784d11181 0xb9c271c4e30b5d) (w 0x76616281d895e7 0x151c3464af5864a 0x180c48b4af78a96 0x19c20a8a0e95f3)))) (q (q (q (w 0x281c27c8493085a 0x2c45474a0f84f6 0x5ac03388d70a66 0x9ec5038a23141e) (w 0x2432507c66b0cce 0xd5402c83ad12fa 0xeb6335866704f6 0x283a4bec4b11415)) (q (w 0x217a1d6c355075a 0x288e3ae87d5128a 0xfa633583e90ccd 0x288a487c28b121d) (w 0x283c44243ad875a 0xeb61aa83ad0fda 0x24dc57dc64b108d 0xd6c1d688a315fb))) (q (q (w 0x1ef44a2880e86b7 0x77450243ad940e 0x2c060ee85b095ff 0x19ac581c37b15fd) (w 0x25144334b05875a 0x2c1419287e5160f 0x2b9a1d6ca07075a 0x2b9e0ee89c90c22)) (q (w 0x2b921d6c3ad1445 0x1ebc57f85e506fe 0xc9457a876f0fce 0x12422845e5913e) (w 0x15842f2881c9447 0x6400a80428bcb 0xeb42f288a295cb 0x31c172435b86b6))))) (q (q (q (q (w 0x17621d6c2c506fe 0x10942d845e5848e 0x2c263258838960b 0x13a2585c9190b21) (w 0x2832586c4d1017e 0x2bce16281dd15e6 0x2c3e142828f042d 0xd6a588c42509d5)) (q (w 0xef457d435b9586 0x2c4e0e6825295f7 0x2c5626784d10d15 0x22424cfc1dd133d) (w 0x267c40b4b178c0a 0x26ba1adc35b112a 0x1d244a2499f8ac2 0x2c6641988250f82))) (q (q (w 0x1a2a58dc4250899 0x109c20f895f017a 0x2bdc58a84e909ce 0x2c6205ec6a9115a) (w 0x1594585435b86b6 0x2c2e2a489cc95ef 0x273417284e10c8d 0x224c19282c50702)) (q (w 0x2c2c40b4b1d9616 0x15cc4914b1d963a 0x242e2b9890a963f 0xef458e8b0b15a5) (w 0xc9457f4b1d86b6 0x154c2f7895e9643 0x1aa44e686610aa2 0x1d8c3ed83811222)))) (q (q (q (w 0xa2c1b04b238f46 0x2c9633b82c50702 0x2c8a569c31715a5 0x2c745858a1b164a) (w 0x5cc2c94a1b86b6 0x286c5858896963b 0x67c2ca4a1b86b6 0x2c8e36588ad1232)) (q (w 0x4e2592c5ef0d19 0x192c3c54b278d92 0x2ca623384c88f17 0x24642a68ad10b29) (w 0x2c92568c56515ee 0x2c8c4e686610a9a 0xefc1e0838113fe 0x15843f187ab0ed6))) (q (q (w 0x2cb625e85949657 0x2cbe36588ad033e 0x1e6419283231655 0xef456a4b2b86b6) (w 0x1a3456888ac9663 0x27426b850495a3 0x22ac233842c9667 0x180c2d988430bae)) (q (w 0x13c433a87c30e96 0xf041c086610bc2 0xc8c3f98511077e 0x1e2c3258561077a) (w 0x1e645958b31077a 0x2b423c5ca1b06b6 0x1984502854d04ca 0x1eec1c089cd14ea))))))) (q (q (q (q (q (q (w 0x8f2595c7830e86 0x16cc09c836703ae 0x257c33a86c90d4e 0x99405c85610d2a) (w 0x198450282e50a9a 0xe0459589cd14ea 0x1eec1df83c1058a 0x3d2595c7830e86)) (q (w 0x3d628485030152 0x1d0c3dd8b251645 0x153453a85610f06 0xf041c089cd0cc2) (w 0x146c5958327077e 0x12fe2a684be8f07 0x202c3c1864b1035 0x1e0e1ad83bd0f16))) (q (q (w 0x1d2a29cc5390195 0x5c399478b9252 0x2c8e00b87149253 0x1c423c1c7831219) (w 0x224a388c5550d2a 0x1e641928b258c96 0xd8a595c3bd1082 0x121c0ec871102aa)) (q (w 0xe040ecc9cd0cc2 0x2cc63ed8763058a 0xc94592cb251081 0x205c5958b31062e) (w 0x286c28d835b0f06 0x5f40b981128f07 0x12f421c844e9437 0xd6c3cc881e8873)))) (q (q (q (w 0x29409c4b2b8f06 0x1e641ad40a582ee 0x212432588a082ef 0x2cac18b83251663) (w 0x27323c1c783103e 0x147433c4b2b8a76 0x2cac40a451d86c6 0xd6c0bb8b35902e)) (q (w 0x2ac44e641778f06 0x29762a48a5c966f 0xc941ad8783166d 0x2cac5674b3782ee) (w 0xc5c3c1835b166e 0xc9418b8b2502ee 0x1e0c1ad8b3502ee 0x6400b872682ef))) (q (q (w 0x13223c1c7c1002a 0x17bc3304b258912 0x1a3459ac3831657 0x12044614b37915a) (w 0x197c2c88af70706 0x19e41df83c10cc6 0x2cdc49188349673 0xf041df8b390a9a)) (q (w 0x20b42b0867913fe 0x20d43df87870e8e 0xd7a0bbc17706b6 0x17bc3c0435b8596) (w 0x2464253844e86bf 0xf041df88ac966f 0x198412e83609677 0x2342cb425d8706))))) (q (q (q (q (w 0x8dc2ec4b3d8122 0xb141bf896a967f 0x2d060e982e692d7 0x243a531c37f14c5) (w 0xd8c1b080bf02f6 0x298a487c2c505ca 0x7e45594a63858a 0x58c05880de9687)) (q (w 0x2d1e22985d6968b 0x2cda5a4c4d50c8d 0x1a8c3664b378092 0x63c2994b4b833e) (w 0x149423c8528969b 0x2d3e11b836088f3 0x16d25a8cae70ced 0x13fc3234b538ce6))) (q (q (w 0x2cea5aac3bd0612 0x2d342964b578d16 0x2d663258a96969b 0x191a5adca8f0a65) (w 0xc5c5844b5d962a 0x2d86265850296bf 0x140a5b1c3230f31 0xc8c4a64b6589aa)) (q (w 0x2da605b84f896cf 0x2d92348cb330d21 0x13342734b65886a 0x2db621e844a96d7) (w 0x13e25b7c3811641 0x10b25b8c52f168a 0x2dd620a8b738916 0x2b725bbc1f50b6d)))) (q (q (q (w 0xa3c10d4b79966a 0x12fc4af4285850a 0x1bec3504b7b93fe 0x2dfe1c2866296fb) (w 0x2b0c42f4b818a9e 0x2e1619288669707 0x217a5c3cabb0271 0xa040474b899326)) (q (w 0x2b7210ec21d0432 0xe42834b8b88fa 0x2642d34b8d807a 0x13ec3ae4b8f812a) (w 0x112a27dc02f0066 0x2642d144218842 0x77446d4b91812a 0x6c419b83fc9727))) (q (q (w 0x2e5e3028676972b 0x218258dc0491635 0x132c4094b998ad6 0x2e760d885a09737) (w 0x17161b085c50ced 0x8f25cfcb671005 0x2ba25d0c1bd04b6 0xdf41df83c106fe)) (q (w 0x2ba633587ae86fb 0x2ba41be832511d9 0x18fa1bec2c506f6 0x2e5440248ed857a) (w 0x2bfa574c84710d2 0x1f2a1bec32506fa 0x1cec04487e7128a 0xb141a9437d86fa)))))) (q (q (q (q (q (w 0x220a1a9c32503ba 0x251c48a8aff1332 0x220c3ea875d10be 0xc941be855906a6) (w 0x2c1c44f435382ee 0xd4e1a9876d0fca 0xb9c1bec4e30c8d 0x2bca4ccc1dd128f)) (q (w 0xcdc0964af3864a 0x131c2d34b078362 0x2c0e1928b029747 0xed40b5804f0259) (w 0x6c419b840104e6 0x2e5437f8802809f 0x6c45cf46ff908a 0xdec1d284c70b4e))) (q (q (w 0x1f9444f88670dfe 0x5dc1a98af30eda 0xd4e1de83b9058a 0x113c22689191715) (w 0x1ebc43b8049087a 0x1bfe4b5876f0fce 0x227c574832515ea 0x2ba61de83b90cd6)) (q (w 0x24404584510f9d 0x1f943b6894495e7 0x2012581cb0310ce 0x2bd4192850f0dfe) (w 0x15cc21a8b568dff 0x132c07289af0a0e 0xcdc3d888770246 0x253405f88050362)))) (q (q (q (w 0x74c05b86ff1106 0x227c19282e305ca 0x1f9c3b7884710d2 0x2ba41bd8b030f5e) (w 0xef4162817706a6 0x74e2868ad4817f 0xef4325874d1289 0x25121a9cb59171e)) (q (w 0x106427846ff971e 0x13ec37f8b5895ab 0x1fe20e9c3bd03a6 0x144c1bd8b671726) (w 0xb1433581d306a6 0x2fe0bb80bf15f6 0xc941fe81b11005 0x2d8c05f41d3862a))) (q (q (w 0xd4c0e98afe86a7 0x5dc05f83810772 0x74c5c28afe83a7 0x200a0e9c0bf0702) (w 0x15bc49146ff9642 0x2ba60d8812c8adf 0x21141a9804f0dfd 0xef41dc8b8f1642)) (q (w 0x196c0e983af0702 0x13e0bb8355017e 0x220426589eb10e9 0x5c00c804086a7) (w 0x48c072835295f7 0x100413983b502d6 0x143c0d883370f62 0x2dbc4228b630dfe))))) (q (q (q (q (w 0xd540e983af009e 0x196c1de83b902ee 0xb92027c0bf0702 0x141a05fc0b90592) (w 0xc2a0e9c4d5086a 0x22b21a9c309051a 0x24c221ac4a50302 0x3ac21446ff867a)) (q (w 0xf4346843495ff 0x2d5e16386469607 0x22f2595c3871655 0x5439e48bd83ae) (w 0x6ca5acc7dd002e 0x1e342994b638312 0x8ea3c6c4f5168a 0x22125b3c2870382))) (q (q (w 0x13de05b80c509ee 0x2e2e1b9826d06f1 0x21ac1a481dd103d 0x2124161831505ce) (w 0x195c40384f70c96 0x13dc1a5886a89ef 0x2e564d9881e89ef 0x21aa5cfc55f143d)) (q (w 0x13dc20c8b950692 0x2e560a1853289ef 0xea61d483ab00cd 0x2e9621f8441115d) (w 0xbda5d3c43d12e5 0x18025d4c1d106f6 0xbca5d5c06300c2 0x77c2d64bad81b6)))) (q (q (q (w 0x2ec62588532975f 0x198a5d9c4cb1359 0x107c45f4bb58a92 0x1b440f04bb7884e) (w 0xafc11a46d195e2 0x10025dcc02d0062 0x2bc43234bbb8362 0x3144af82e703ae)) (q (w 0xd1c39387191656 0x44011800f0676 0xc5439d87350026 0x132c27c8020977b) (w 0x281e5038020977f 0x4c008800f0a92 0x2f0e12785d89783 0x19d41e18b030b69))) (q (q (w 0x1cec01186030cee 0xf0c5378676978b 0xf441894bc7915a 0xe043304bc9840e) (w 0x2f361e288ac9797 0x263a5e7c3471545 0x269a5e8c15f02b6 0x253223fc47d08fe)) (q (w 0xf045354bd3864e 0x2f561c7837094d7 0x1d225ebc33f05e9 0x2f6618a831b1162) (w 0xbc01883a305ed 0x2f6e1ca83708747 0x2f5e017803117ad 0x160c5eec1490a5d))))))))) (q (q (q (q (q (q (q (q (w 0x2f862c1852c97bf 0x2f8e34a86f10715 0x3bc5f2c2cb0615 0x1c5438c875103f2) (w 0xbdc19d833d071e 0x3c0188bd905ea 0x2f9e01780130022 0x440078b0b140d)) (q (w 0x3cc2824be98026 0x2c762b18b1c97d7 0x4c5f389bd0e4d 0xbc5df8011001e) (w 0x1d3432487330066 0xce00780110026 0x128c22cc40908b1 0x257c14386a88947))) (q (q (w 0x29b448883070a9a 0x198c5c0825d06c2 0xbd417b831506f6 0x1cd401780230062) (w 0x1d341de82cb0e76 0xa1e01987750ea2 0x1d941438be90e4d 0x1d440098011001e)) (q (w 0x1db42898ae8850f 0xc5418c831b0e82 0x2ba25dfc02f005a 0x1c42574c02f005a) (w 0x14745318487121e 0x97433b89e31222 0x1cd40118661139a 0xe041de82cb0e76)))) (q (q (q (w 0x285650a802097cf 0x162c3ba8bbf17cd 0x7cc2e2823c977f 0xdec38a866106c2) (w 0xc417a82f70676 0xbc0098011001e 0x2f9e16583bd04ba 0x2fa62f685510cbd)) (q (w 0x5fc03986e117cd 0x2444184830714de 0x1cec39a867713c6 0x1dd45ec83bd0596) (w 0x1d340198bbf0e92 0x2f645eb876c97b3 0x1d341438bbf0e92 0x13ea143c7510066))) (q (q (w 0x4400780210a1a 0xb2c32384cb0026 0xb2c4654bbf8ea2 0x15844dd4bd7877a) (w 0x1d9449b875097b3 0x1d340198775177e 0x29bc5ae88ac977f 0xc2418381bb02fe)) (q (w 0xb9c4f186771222 0xb2c39d87350046 0x1dd40628321077a 0x4400787330e4e) (w 0x4c3b883a30026 0x3c503800f0022 0x13ea5aec0130022 0x4c00880210a1e))))) (q (q (q (q (w 0x24343b244fb801e 0x13ee3ba83bd09f6 0xc6c27d82cb1331 0x1d0439983a30e4e) (w 0x44009877116ba 0x276c09144fb801e 0x6c427d8745068e 0xc6c3a089370eca)) (q (w 0x1ccc1d1872716ba 0xef41438771177e 0x4400787510596 0x1dd4017802d0026) (w 0x1bc2143c74d0066 0x1dc21c6c38d0d2a 0x4c008800f14b6 0xa2411f43a3850e))) (q (q (w 0x23040fe81c7060e 0x28c17085af083a 0x1a9c16187350046 0xc241a98bcc89f7) (w 0x10dc46080a90de3 0x1cec39a80230876 0xb9c0eb85a90896 0x18fc25d864709f6)) (q (w 0x178c4af868d178a 0x2cac1c485e10bda 0x1cec01186630cbe 0xafc396831b0586) (w 0x1d340098011001e 0xa1c1aa80330eea 0x2f043b244fb8746 0x26661a38ae88ecb)))) (q (q (q (w 0x276e1e280eb0611 0x257c0eb8af109d5 0x154406282e7084a 0x2ba639d87350046) (w 0x1c645348b2b142a 0x4c008800f1332 0x26663ac831b0586 0xc2421e8b531441)) (q (w 0x3c287871901de 0xc6c16180130022 0x3943784a158eb2 0x6c422881231232) (w 0x2ba434d8741004a 0x154c2128bbd0d1a 0x2cac50a875d0aa2 0x1cd4017802d0046))) (q (q (w 0x1d6410882c30e76 0xe8c3a689990636 0x1d9427d80330eea 0x2722019c3a309f6) (w 0xb0c1d1c2e30cba 0x191a27dc31b03ba 0xb9c1be80cb0146 0x197c2f686a10d72)) (q (w 0xb0c17183890e76 0x13ec18d8b2b0046 0x120c32f437d83ba 0x1bc62f68b0109f7) (w 0xf14184817f0cf1 0x2a9c525808e82ff 0x26f42d7840b0096 0x1b8c37d837d018a)))))) (q (q (q (q (q (w 0xe24378868d0d42 0x8c59582e705c6 0x77418d82c30e76 0x1dc42f0866886fb) (w 0x272400780110026 0x3c1be8771072a 0x1aa21bec0130022 0xdf438a460b8c16)) (q (w 0x4c008800f0066 0xbda019c2870e9a 0xc40198749071e 0x280a017c287005e) (w 0x16fc5dc4033818a 0xcc3a2834906fb 0xbc3b68a890e4e 0x3c0098031050e))) (q (q (w 0x1d12019c74d0022 0xd2c3ac8b9306fa 0x2a2439380330e82 0xc4143802f0eda) (w 0x281c008800f0026 0xbe008800f0026 0xce269855b1359 0xde2143c1850205)) (q (w 0x17621bec24f07c2 0x93c1bc46698536 0xb0c0fc830a8df7 0x133429f84e88e83) (w 0x1d3629f86628e93 0x1d522dcc5b90d09 0x126c260402f805e 0x1264261449b8b2e)))) (q (q (q (w 0xb3c26886468ebb 0x70c0dd82e28ecb 0x5cc0ba86788edb 0x2666265850682e7) (w 0x175a50ac37b1769 0x269a525c46d0c2e 0x192c0174ae98a92 0x1d6415f89689603)) (q (w 0x1d14016c02d0062 0xc544588727064a 0x440078b010e66 0x19e2018c7550026) (w 0x193401747458ad6 0x2d4e34c80249603 0x16ba5aec56b0a09 0x134c5ae4bbd883a))) (q (q (w 0x2efe297870096bb 0x4c008800f16ba 0x2f1629f84e69783 0x14ba334c2a30cd1) (w 0x19a41044bcd829a 0x19a434387688cd3 0x18ea334c01103e2 0x16dc10b86030552)) (q (w 0x135c3ec476983ba 0x2ef428385730aea 0x1da43ac843d1442 0x1784334831301ca) (w 0x2ee438a81dd1392 0xc439d87350046 0x1c9c32687750eaa 0x3c008802f1162))))) (q (q (q (q (w 0x8442e046698026 0xb438a802f0c96 0x4c00780110eaa 0x13fc5e0402d8cd2) (w 0xb1433c86470ab2 0xf241e98751029a 0x1dd4393802d0772 0x3c3aa864d1162)) (q (w 0xbc02f80130022 0x25ac57a8b50805b 0x1cec39a8023009e 0x3c39987150e4e) (w 0x17e33880130022 0x19a61c480c105d5 0x12140118ae70be2 0x1b7430281dd0b5e))) (q (q (w 0x1cec39a8611115a 0xbac0628a068e67 0x4c008800f04ce 0x19dc0fb86f48ea3) (w 0x17c3a887330b6e 0xbc17d873b0e6a 0x1c9c38a89c903ba 0x17e0098011001e)) (q (w 0xcdc38c85730aea 0xce41978031066a 0x44007802d005e 0x3045be47338026) (w 0x26bc087843f0096 0x3b40b98a210a12 0x1cec011805f0ea2 0x2c7c39985af090a)))) (q (q (q (w 0x1c540ee80311392 0x1c9c19b8719066a 0xb40178339065e 0x3e0098011001e) (w 0x3e0078b010ee9 0x198a008c5710cf1 0x1244ae40138a8a 0xb621e8b1a8047)) (q (w 0xbe076856d135d 0xc6269855b0a05 0x168a007c00f0ea9 0x62c07e405f8c4e) (w 0x1cd62df86588e67 0xf5439dc3350625 0x75c16382e68ea3 0x1d66326877a8eab))) (q (q (w 0x75445f47698586 0x43a0edc1db0eeb 0x5d6076850502ea 0x22c60fb8b0f0b6d) (w 0x1dd62d687810ee9 0x257628384a50a09 0x10fc503c45d0821 0x22f258dc8eb1603)) (q (w 0x2b5a45ec427083e 0xc6c4e54ad7801e 0x2d460b383fe9397 0x94a5bec56b0ce9) (w 0x5940a64bb984d6 0x2f9e24584709783 0x29325f6c4930859 0x29d4205854d0a92))))))) (q (q (q (q (q (q (w 0x264a526c6470cbe 0x3c2fc4bef8586 0x231e00788c68bf3 0x2362033c00f00cd) (w 0x3c4a248d9801e 0xe9600783a4928b 0x286248ac00f1229 0x3c53e4a19801e)) (q (w 0x28a60078a2894fb 0x1fa021c00f0085 0x3c020407f801e 0x1ee007807a8083) (w 0x1ed254ec00f1539 0x3c03e47b5801e 0x2abe0078aae80fb 0x2b9254fc00f153d))) (q (q (w 0x3c1f44ae5801e 0x2bee0078afa87d3 0x1c62007c00f0751 0x1ee400b8019002a) (w 0x2ec65d8852e8753 0x2fc606a80dd029d 0x2fce01580290b61 0x5c00a80190ef5)) (q (w 0x55c4614bf58f8a 0x12fc2c88593097a 0xf1c357895e897f 0x25da5fbc381070e) (w 0xeac33549778bda 0xe7448a43ab8bf2 0x2af21cec66b0cce 0x14a4291817902aa)))) (q (q (q (w 0x2af616886468bf3 0x2baa5fcc161029d 0x15742934aeb89b2 0x9ec0334bfb8a76) (w 0xe5c1cc806697fb 0x2ff25ffc2f10733 0x2ff617a82f102d6 0x2dca600c2510bb9)) (q (w 0x19143ce4c039156 0x301615f863a8f3b 0x289a603c32f05e5 0x13d2513c097012a) (w 0x302e3e08c0981b6 0x1f5426589670a05 0x3a40df8ba4981b 0x191c281829101da))) (q (q (w 0x134c3a28b5d147e 0x303e3bc80890e72 0x14bc452839b1689 0x229602d805d0cde) (w 0x2884608c4c10b29 0x22b40be81731827 0x184402b868d0e1a 0x27fc2f68b1f121a)) (q (w 0x2b8c45287e91306 0x16bc2f08265181e 0x1d439c80790b56 0x4143bc808900ee) (w 0x161c60684f515aa 0x19c403a80790fba 0x303e0be86ac914b 0xa3c307890d0d1e))))) (q (q (q (q (w 0x16ec2da84d709aa 0x22439c85030a12 0x1f740eb89670ef2 0x303456a85af1816) (w 0x15845c788a50f72 0x40a452cb8f0fba 0x2be096812b015e 0x2d02081c3010c8d)) (q (w 0xf3c1da4967858e 0x2544ad4b418802 0x178c4eb495b812e 0x275e04c80970bc2) (w 0x197a605c14b0a65 0x15e45714c0d8a7e 0x1e42a4853f0fba 0x130260ac07700ea))) (q (q (w 0x33c28c4c178e16 0xb1c11f81c69833 0x1a844af868f0d4e 0x71e3bc80890e72) (w 0x8fe1c48a6705d5 0x1de40e381f50d1d 0x71e39c80890d42 0xdda533c5ed0cbd)) (q (w 0x3144954c1b8296 0x14b2495c327129a 0x15644dc4c1d88a6 0x16b42f98214983f) (w 0x308633385e1171e 0xbc2611c46f0a59 0x38417b4c258bf6 0x2dae29f8b6a984f)))) (q (q (q (w 0x1412614c6110ced 0x27c2615c0ed0aea 0xb43de49f18772 0x145c3dc85bf0fa2) (w 0x156433a86030c82 0x26404b80950b46 0x26e2616cb8f09ba 0x26e661687ed0996)) (q (w 0x2e42616c2cd0c8d 0x168a4dcc9b90ab2 0x1fa404c8095182a 0x132c4d44b919842) (w 0x2e465c887d1182b 0x198a4e2c4531389 0x22943f64c2f8aa6 0x27c41ff48a59722))) (q (q (w 0x198c2f0837b0c7e 0x26404b80950cbe 0x28c42ac89529723 0x144c3e884dd0132) (w 0x22963e689b9114a 0x14124dcc3c9144d 0x2292618c67902fa 0x143c60f48a58996)) (q (w 0x26404a85a30b12 0x1dc03c8ae309a6 0x22943ea8b8f00ea 0x2e3e2f08a2c914b) (w 0x180c1dc863f07fe 0x1fb43e686750cf2 0x168c2ac88a50af2 0x1fa404c8097012a)))))) (q (q (q (q (q (w 0x6c0a648a59842 0x1de404486f4983f 0x2da65b482e49843 0x134c619c56b12a5) (w 0xb9406d87c0986b 0x17cc3334c37816e 0x1be40a582529873 0x53237cc07700b6)) (q (w 0x16437c801b04a2 0x7240f546f980ea 0xdec0e882f09877 0x178c4bd8c3d8b5a) (w 0x1be623786f8987f 0x2cb2620c1d111b5 0x12042cb4b2d8aca 0x1be42974c43890e))) (q (q (w 0x1e42ac855d15c6 0x22943ee807700ea 0x18fc2f08958988b 0x26604c80970c06) (w 0x25c04a89a10801 0x1ee416189b092b3 0xd2c3c187c50f7a 0xc5419f83390692)) (q (w 0x1dc03a807912b2 0x100a04cc0990f9a 0xb2c19f87c9071e 0x134c4de86470f82) (w 0x10b420a852d15c6 0x17432587c509e2 0x161c04b809500ee 0x2294338807900ea)))) (q (q (q (w 0x1763e680990faa 0x1f12355c2c30d55 0x14443dc864b143e 0x1f742b0843d00ba) (w 0x1f4404c87d5114a 0x26649287cc80bb 0x1f723e0c33d1759 0x1f324acc8a5121a)) (q (w 0x1fa43ee85491722 0x2b8a4d8c8a50132 0x1e42298bfb0df2 0x22943ee807700ea) (w 0x180c4e046f9825e 0x2645c887e897f7 0xee44ea4b918f9a 0x1be4622867913c6))) (q (q (w 0x258237cc5d70bb2 0x174c4ac83b9077a 0x1fa42f0866106f6 0x2a3429649598132) (w 0x2b8c33886f912b2 0x2643f48b910a76 0x1f3403a807700f2 0x289a37cc8a50fba)) (q (w 0x1ef41dc87c90676 0x180c5fd8677116a 0x2b5237cc7cd0df2 0x8562d685ab042a) (w 0x1f842f189b10faa 0x1be637c80990fd2 0x1f2458f8b791219 0x1be43e2832f1372))))) (q (q (q (q (w 0x1ce45c8854d0a9e 0x22943ee87790112 0x2663e680990fd2 0x2cba37cc0b709e9) (w 0x7cc18383c3078a 0x32c35a86b11182 0x272c173815b1666 0x1ef43e281dd0586)) (q (w 0x22439c8347066e 0x2643c187cd0ef2 0x41403c807700ea 0x1f943e88b6509ba) (w 0x22943ee856100ba 0xfe4500812283e7 0x272c173837b016e 0xb0c04b80950126))) (q (q (w 0x48c1bd8c368d63 0xc2c1dc80e507f2 0x1ef411581f1060e 0xb0c35881d103ba) (w 0x1f3404b80950126 0x2643c1805d0fca 0x7cc03c807700ea 0x6e40ad86908d63)) (q (w 0x7440f682e305ce 0x1e0c3bc805b0e72 0x1a4603c807700ea 0x1f2417183c913a5) (w 0x25b43de817703ba 0x19c404b80950d22 0x1d404c87830f9a 0x1f742b0807900ee)))) (q (q (q (w 0xa446074691914a 0x19d448585050d1e 0x191416482c7121a 0x15843bc80890e72) (w 0x1f1235ac8a50fba 0x4140f986b10d22 0x1f445b286b509ba 0x1d404c87830ac2)) (q (w 0x22943ee807900ee 0x1ce45958b7a83e7 0x1e0c45287dd0112 0x1e403b80750132) (w 0x2cec34483f88d23 0x25c04a80890772 0x1a443f4890d0ef2 0x1a2c34c80250872))) (q (q (w 0x1f343bc87391182 0x15843e88b65020a 0xc9418a88a50fba 0x1d404c878303e6) (w 0x1743f2807900ee 0x1a2626b89528873 0x10e40dc81ed12d1 0xc5419287bd0d12)) (q (w 0x16c3e8856103e6 0x22943ee80970126 0x2643c1805d0fca 0x24e03c807700ea) (w 0x5f414882c51841 0x19d448589930602 0x158426589af121a 0x2643c188a50fba)))))))) (q (q (q (q (q (q (q (w 0x1f5403c807700ea 0xf241fc40938126 0x7ce04b8095066a 0x2f1a21cca5b0f99) (w 0x1f14344c2c313b6 0xdec2a681f30d1a 0x22439c86610cbe 0x1f7453a83270ef2)) (q (w 0x22434441f3914a 0x16da344c3270ef2 0x1a463088677051a 0x16bc2dd81d70401) (w 0x130450d8449088e 0x66c2b385950cf2 0x1b643448691115a 0x15c352868d0e1a))) (q (q (w 0x22439c81f30bda 0x29d410887cd0ef2 0xc9c21c87e91656 0x22943ee80930f72) (w 0x1dc03a80990f06 0x7ce02e87e500f2 0x1a9437b8a1f078d 0x2bdc33a854d094e)) (q (w 0x1bc03885651222 0x1fa453a8b2b03e6 0x22439c87c90872 0x24c3dc88a50fba) (w 0x1dc03a80990f06 0x1594491407180f2 0x10e645287dd03e7 0x16bc0528ba106d1)))) (q (q (q (w 0x22b420586c50d6e 0x1574537860512ca 0x278c45a83091566 0x29ac3bc8089077a) (w 0x24c3dc832712d6 0x191c45287dd0872 0x1d404c8783058a 0x1f94038807900ee)) (q (w 0x15843ee407180ba 0xee42004439914a 0x25c04a84390cf2 0x1f3403887c5066a) (w 0x2e44c881c680e3 0xb9c1bd82670182 0x5dc322840b05c6 0xc9c45888a50ce2))) (q (q (w 0x16bc24280930f72 0x27240ee805d0fca 0x2643c180710f7a 0x17603c807700ea) (w 0x13040cd85670b29 0x2ef42da860f15ce 0xb24460870d080e 0x2d5c323895f00ae)) (q (w 0x22439c8a751656 0x1ee445287dd0ef2 0x7742d784850126 0x1e0c03887bd1392) (w 0x1e403b80750132 0x291c3f4405d80ba 0x1f344e485e100ba 0x1c40bb87c90f7a))))) (q (q (q (q (w 0x2643c188a50ce2 0x17603c807700ea 0xc2a038c1bb0b59 0x72450c40898586) (w 0xdec4ad40938036 0x22944ab40998f92 0x1f5402e87ed13ae 0x26344a540b98fd2)) (q (w 0x2e63e887d50172 0x26ac33385e10429 0x2e605c805d0fda 0x1f241bd895b0f99) (w 0x2e7a0cdcbcb0cc2 0xe3c4ad41c78882 0x1ef45a187c4842b 0xffc47c832f0772))) (q (q (w 0x254330837b0806 0x8543e489d7012e 0x1fa402e87ed0f9a 0x19243f2894f0172) (w 0x85602e87ed0f9a 0x275c10a819b0f05 0x1fb403b807500f2 0x66e05c87e900ba)) (q (w 0x85602e89d70fd9 0x1fb43cc80990cc1 0x100a04cc21500ba 0x25402d80591682) (w 0x2643de4059812e 0x66c3dc8059068e 0x1d43c182ab0fd2 0x1743f6807900ee)))) (q (q (q (w 0x25e43ea40598f9a 0x198432f837b0a92 0x66c3dc85ad03a2 0x16410a88a50fba) (w 0x1663f280b90fd2 0x16e27680b705f1 0x1d646d842503a2 0x19ba03bc9dd09e1)) (q (w 0x72c0f540798736 0x1fb43248058812b 0xd0417a405980ba 0xb9204bc0db00bb) (w 0x2b9204cc0c50632 0x16448e40b9802e 0x2ce05987328337 0x5c00a80190ef9))) (q (q (w 0x72c5dc421580b2 0xe6e14d8b128557 0x2f22205c64909ed 0xf421a4439866a) (w 0x112625b8a9a886b 0x1f62046c08d1695 0x19c40bb44f78076 0x1ac601e8ba48d13)) (q (w 0x76a35ac0291179 0x84402741db8052 0x1b161c48bf6809f 0x1b6602c816300cd) (w 0x1a22399c5e7175d 0xb54027468985aa 0x2e602c80b8809f 0x543b847398546)))))) (q (q (q (q (q (w 0x1de602c80170032 0x221a3dcc16b076d 0x1ef652e887d0a7e 0x1f1602c801515f5) (w 0x1f2641182cb1041 0x142a3e6c43d1315 0x142e2ba867902fa 0x1f464af86a70475)) (q (w 0x25420e2c1c50479 0x114c46e47d58a92 0x6bc53e863e8fb3 0x1e0a3eec0590b36) (w 0xb2c18747e18352 0x12ac59247e5877a 0x178425d86388fd3 0x131c1d2866c8fdb))) (q (q (w 0x1e0a452c0590c72 0x2d245ec3d907ae 0x7f40f0491d81a6 0x634297494f83f2) (w 0x2566190882092af 0xdda4adc605105d 0xee447f49618286 0x255e0ca895692cb)) (q (w 0x14ba4b4c1670365 0x119c033896d827a 0x11ac12a499180b2 0xd2439a49ab803e) (w 0x26c602c8ad68e6b 0xeae02c83ab0ccd 0x175a4dcc29d04a5 0x6438249d38d02)))) (q (q (q (w 0x275602c8017002a 0x17742eb829f04a5 0x280621684f893af 0x2c8a1fac19507e9) (w 0x14b2513c0590032 0xcf41794a5b88c6 0x1641cc4a8d81ae 0x16042c18a108733)) (q (w 0x644944a1180b2 0x9dc0f6492980b2 0x16b413382e29537 0x99c5f14ad583be) (w 0x231e02c88c695af 0x132033c05900cd 0x16446c404d80b2 0x251602c894491b3))) (q (q (w 0x24521d2c0590749 0x164504491580b2 0x29f602c8a7c9413 0x112514c0591451) (w 0x16400c404580b2 0x5602c80148033 0x2a7200bc059002d 0x1645574a9d80b2)) (q (w 0x2a7e02c8a9e955f 0xfa2507c059141d 0x16400743e980b2 0xe7602c839c801f) (w 0x2ff2572c05917fd 0x186400a405980b2 0x9141b84ae78c2e 0x10f42b5886e95f7))))) (q (q (q (q (w 0x2c8e5f882f69627 0xd3e178834f05ed 0xe4e1c9839100cd 0x230a597c24d002d) (w 0x14744e64b338a8a 0x3a5a0c381058a 0x3e33586670bfa 0x167a5a1c1e505e1)) (q (w 0x19a5a5c5a716c6 0x14b40a18b6388ce 0xe7c0334b798a5e 0x35c1794b918742) (w 0x108623f8420973f 0x49a305c60d0c15 0x2642093c3470362 0x7ac17c49918af6))) (q (q (w 0x2ebe3d8812a974b 0x2ee619480490431 0x2f1e19480490221 0x2864070806103d5) (w 0x11343ae84509433 0xde34c80368ebb 0x1a825e4c46f13ad 0x643984bf78da6)) (q (w 0xa5c31f4bfd802a 0x303e1d2866c97ff 0x13c2610c3c906e5 0xc4a08bc4f9022e) (w 0x1b0c09b4c37866e 0x14f6098853c826f 0x2e7a622c1e905f1 0x300a5cfc0671722)))) (q (q (q (w 0x14ca623ca9d14fa 0x1002624cbb11416 0x5c5fe4c4b87a2 0x7dc30485b697fb) (w 0x313e19d82f8989b 0x314603180650769 0x29f44b0c39912c1 0x2a72629c5d90bea)) (q (w 0x230a62ac06708ce 0x232262bc5ed04ce 0x15242734c598586 0xbdc1a080e098b7) (w 0x15844494c5d85e2 0x225c574888498bf 0x192c10681ce98c3 0x228c2b0889498c7))) (q (q (w 0x20744d9883298cb 0x31a61a182f098cf 0x228c4428c5b112d 0x31ae302889898b7) (w 0x2192549ca931145 0xfc431f4c6d9516 0x20bc0ee881887e3 0x2a4a637c5af1516)) (q (w 0x31ce2ac8c718cf2 0x122c60088b90a5a 0x7c1dc8419085a 0x31d65d8836b0cde) (w 0xbc263bc4cb109d 0x31ee5c88c79865e 0x31f60e7864d0419 0x21e2496c2c51259))))))) (q (q (q (q (q (q (w 0x5345d84c7f9242 0x7c00d842d00c6 0x53263ac08318ea 0x79c0334c8182c6) (w 0x14c2641cc7b01ba 0x1762642c195031a 0x5a643c2a5053a 0x73a644c3e107c6)) (q (w 0x32361508c8b8496 0x10b4031814d1891 0x321c040801f0036 0x323e63a8957002e) (w 0x3234648c41913bd 0x323c63a8957002e 0x18fc247842c98eb 0x323e0f3827c991b))) (q (q (w 0x324e03180650765 0x10c264ac48f0c7d 0x743d24c97891e 0x32023d2c42f0862) (w 0x5dc4274c998162 0x327645388669937 0x14b264fca8b0e5d 0x123c2644ca196ea)) (q (w 0x32961a082f29947 0x226a653c6831941 0x166431f4ca98c0a 0x10646398ca09957) (w 0x21e2639cca70772 0xc6c41a4ca7926a 0x1aac4024cad9092 0x31ca657c8471066)))) (q (q (q (w 0x105403f4c738cce 0x2141f24cb19416 0x20c416283629967 0x2e4417b4cb590ae) (w 0x32e663b8646996f 0x226c42387611039 0x542588c0a9977 0x233c658852c997b)) (q (w 0x32fe6438c729963 0x275a601cc030bad 0x2dd4299814d00c2 0x31d663a8c7312ae) (w 0x31d400a84b71805 0x32fc63989571942 0x300e543801492af 0x2dd4299836f0bb9))) (q (q (w 0x220a4abc95718e6 0x5464f4c73934e 0x31d63bc8019002e 0xbca1f6c08507d9) (w 0xa945ff4c9f9722 0x32fe1c0882497ff 0x1fd2660c33305e9 0xcc417a4cc381de)) (q (w 0xfb604183ec998b 0x216a663c4cb1105 0xdbc29a4cc982ee 0x92430a85d89997) (w 0x160430f891a999b 0x206462c88428c3f 0xf842c080189237 0xa7414b827c999f))))) (q (q (q (q (w 0x334e2bb84b899a3 0x219266ac33f05e5 0x32fc4bd4cd792a2 0x336e490887699b3) (w 0x2192490c9211099 0x336c4908cd999b2 0x187415a863e9243 0x22e45f0814d002a)) (q (w 0x1704031848f0a66 0x167a5f0cb75085a 0x540a64cdd8af2 0x16042c18c7499bf) (w 0x187415b863e98eb 0x338e0ee883299c3 0x2152672caa90b55 0x2d544f14ce79516))) (q (q (w 0xa1c0944b558596 0x339a094c12d0f2a 0x211a143cce5077a 0xa1c3cac859077a) (w 0x2b72143ca9318e2 0x21544488b1f13fe 0x9946548a8b0f4e 0x19d42d785ab0052)) (q (w 0x2192673caf30cf2 0x33ae33a8ce98c0a 0x10b4549847519cd 0x32845f085590832) (w 0x180c33a8ca699cf 0x81c12b82a7194f 0x2a3c66f801b056a 0x15ec2ac85c10a66)))) (q (q (q (w 0xa1a676c5771416 0x24d443b4cef8ab2 0x1946768cee99e3 0x255c20c842d00c6) (w 0x2f865f08ca119ce 0xcc466282210625 0x25146744ce78b82 0x3262676c5590cea)) (q (w 0x312427a8cef831e 0x33d61de883c99e7 0x1f225f0c66717c1 0x23045bd47c99426) (w 0x254c43b4a1383fa 0x33e62f2807a99ef 0x14cc547801b13ad 0x14b4677853299f7))) (q (q (w 0x51c67c806699fb 0x33ec6504cf9827a 0x10b403180650916 0x2cbc2ec4be197c2) (w 0x33ee1de88c8965f 0xd9a134c2690c7d 0x12cc5054cff8702 0x33ce6798ca09a03)) (q (w 0x340e179822505ed 0x1762682c1e905e1 0x34263108d078486 0x1fca685c1e3039d) (w 0x1772686c31b064e 0x201a687c5d7053e 0x2ece44288491766 0x139a688c2cb1089)))))) (q (q (q (q (q (w 0x782689c4eb02ba 0xd1c51b4bf797ee 0x1f6a68ac3fb07fe 0x1f41294d179582) (w 0x2d4268cc0610282 0x254c4364b5182d6 0x34764a9883a9a37 0x1a7a68fc43d130d)) (q (w 0x1854342469f82ca 0xd8c144823c9a43 0x5e409c423d86ce 0x14cc2c08a0a8513) (w 0x15dc2964d238a5e 0x9cc1da4d2588da 0x349e19882f0876b 0x1cea694c56110a5))) (q (q (w 0x33ea695c0410086 0x9f267dc2cb063e 0x13d2157c243055e 0x278c4104d2d81b2) (w 0x34c631585a29a5f 0x15ec2978cf90306 0x34d62cd83fe9a67 0x14c269bc4cb1109)) (q (w 0x317c450418b8316 0x62e0c9818a98bf 0x213a62dcd3718b5 0x34e642c88530a92) (w 0xbc269dc0b705ed 0xc4a69ecb910676 0x21fa69fc0b90f8a 0x2ba644d889115d2)))) (q (q (q (w 0x30226a0c6750c0a 0x18dc2004d438a1e 0x21240fc8c7e9a8b 0x13dc2dd4d47903e) (w 0x352e58e84be9a93 0xbdc178834501c1 0x282c0418c989a9b 0x13d26a7ccfd1892)) (q (w 0x2dd43298d5199fa 0x235604288d49aa7 0x2f865f08d53085d 0x31520c5c18b01f9) (w 0x1bfc6134d538c2a 0x322c00b46ff871e 0x322e2bc852c984f 0x204c43f87611079))) (q (q (w 0x355e34888c29aab 0x35663978a8b0ee1 0x309c55082950c7d 0x152443f4aa1802e) (w 0x226c3e68876984f 0x8aa6aec8a31ab7 0x80c15a837105da 0x357e0f280170496)) (q (w 0x3bc3bd83311a7d 0x1cb403e87191442 0x2d342ac85771abe 0x2dd42e0804d1942) (w 0x255c27a80d51812 0x356238cc42f17c2 0x19c1b882450492 0x178c4324d598732))))) (q (q (q (q (w 0xdec1c786611ac3 0x89c31f4d639aba 0x22e425b8d6305e2 0x123c0f28d5f1802) (w 0x14b402685c1169a 0x37406a8d590916 0x255c03c8c0909ea 0x89e5f0842f0832)) (q (w 0x2a2c3978d530f69 0x122c29682270ee2 0x255c20c8d5900ca 0x35406e8be100f2) (w 0x1e638c842f09ea 0x62c6738c8b0c9d 0x13bc6a18b751816 0x255c2178be100f2))) (q (q (w 0x89e33a87308317 0x17428c47198c06 0x1f023dac9df0b82 0x62c3da49df871e) (w 0x10bc20c807909de 0xdc41c78b4a80f3 0x2d2a0c5c0170496 0x62c2df81eb1512)) (q (w 0x2d34032848f0aee 0x2f845ba842d1942 0x13d406e89571a86 0x62e21780790a1a) (w 0x19546468a3b0581 0x161c04284b70b7e 0x2a8c2168065169a 0x32845ba864901ba)))) (q (q (q (w 0x62c604895709ea 0x194c03c8be1085e 0x9441bc407980f2 0x20744e488328317) (w 0x1ed6671881c89df 0x212451dcba7100d 0x9140e74c0990f2 0x25c618b89709917)) (q (w 0x1c6660587190bad 0xc5418d83130ef5 0x19a020c0410086 0x14b4297848b0286) (w 0x15dc6a08c5a991b 0x199c63a4c5b8ab2 0x25f4605807d0832 0x1cc2671cbe11962))) (q (q (w 0x302c3978ce31336 0x2f84658855912fa 0x80c15a82a699c7 0x22e400b861d0496) (w 0x348c0a485c116ea 0x80e6718be112ae 0x1064673cc6f18cd 0x2a44604d2380f2)) (q (w 0x28845b2895316f6 0x1e9c3b388731122 0x198457985e30bde 0xafc4e38a929a83) (w 0x50c2ac8419076e 0x2f84650897d0a66 0x123c032820300f2 0x2242691cd23085a)))))))))) (q (w 0xa43d388731a96 0x2a2c14885ef0cba 0x2bcc33a85ab0b5e 0x2a4c6388d5d1a82) (w 0xdc412580170aee 0x6e44ab84191a46 0x2d342ac820319c6 0x31c65f08ca112fa)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(6,15089733908562725355524),(7,2072757),(8,69825095778335),(9,68725584134173),(10,113261375897747),(11,113261375938718),(12,113262785314974),(16,954869784503271508),(17,328800160690020377),(18,145138219417609),(22,46734143463449),(23,50033483571225),(24,6510305350),(25,53332421304345),(26,106663500726279),(27,213310087954441),(31,106663500726409),(32,58639912743720936706351157),(33,106663836401810),(34,1076469725167837367),(37,11953868503918762827842),(38,1245321),(39,76775939702581303783628841),(40,106663500726277),(43,15089778950057228369924),(44,1067465274222354596),(45,56826302738948395008434244),(46,815244452293714068),(47,1076490618170753184),(51,13691617436),(56,7248076835),(57,14942214005766452543494),(58,6936804533558204604489),(59,14497259628),(60,8707912661913830965429),(61,106663500832914),(62,106664373272722),(63,113812473921682),(67,106663500726289),(68,252231819259592726),(70,23575750731575332442406918),(71,167129056133164),(73,7822248249101296885912),(74,94569476980901),(75,959366237774971033),(76,3136216738748392947737),(82,1270064574820999191),(87,65288783480752204265234568),(89,10403119255),(92,113261375971486),(94,16118613646840965749856204609550336004),(95,270246767524782099),(100,10182836931263069331474),(101,10182981046451145187346),(111,810733705035423890),(112,954848893111279762),(113,954862087519248530),(122,10256813081834014621720),(126,86871620378770),(127,100065759912082),(128,122607761555607),(129,45084205047831),(134,954869236425367636),(139,117111142949015),(147,68010047216050380687458452),(148,4381527892462799515929387417632904),(155,14351828114618972332050),(185,8523096095),(186,369325957850538004),(187,1144037462735388731),(191,571987942693027871),(197,1058450378587398298),(205,113262516822174),(207,1297054836638056472),(208,1297089471455674396),(217,864779649745649816),(218,1008894837821505688),(219,1008911880453079192),(226,10994736877532027912235),(227,53331615997977),(233,4899495958),(236,11419052099932818761528635998393322150007824056324),(237,188186834760201105790816354310),(240,10773132750418941878306),(245,94569275629730),(246,98967590576290),(247,98967590600869),(249,8523620431),(256,10846928735012546469922),(257,631424382144277220418901287106),(260,95668787273890),(261,100066833784994),(262,100067236446375),(263,100067236438178),(266,113262583988382),(270,11215872622586547699720),(275,9371819776842402742366),(286,737844302162181460226912567322),(287,562980743303954461),(302,562984042241605677),(308,1071986467646316715),(322,499930348118155272),(323,76776087758486681808519236),(324,10404369016175146000402),(341,102266259726501),(343,71335294196275858717909156),(352,864788446912544936),(423,614082641869839596455638401188),(425,252231819058339862),(429,571989592027619350),(431,8388976681),(446,1148547110146531482),(454,307032101584110996091390001156),(457,112163139592379),(460,112162871140533),(461,102266125508775),(462,2072763),(465,37782363209585591232831524),(466,139101912703165),(468,927837191354384408),(469,16980467893),(470,382838407678042141),(471,1135012671898730676),(472,3187019),(474,9298010295745849467036),(499,1144019871287689398),(500,16980361435),(502,1144028117624897718),(504,8781713142959968870585),(506,122608164495519),(517,136901613830197),(519,71938096872088344611627174),(528,46734412161094),(532,193138595433860469253046665220),(534,13691822274),(535,14228693186),(536,14228750533),(537,1958087),(538,14462675234789779685392),(540,869295345141883030),(545,1630402),(546,1687751),(548,1058468521871622306),(556,12175256455500821782597),(572,423388398255448090),(575,5704917069),(589,101553347943871697564270624),(591,1121523865061171353),(593,12175351037690066329669),(602,23576488700422420093337604),(607,1393928620086824383383787193400215114419847172),(608,1513254010252525640),(609,1513262256791076940),(612,123159329751244),(625,46734814511125),(631,1135006073419169900),(635,193138594917351635189179219972),(637,68726725124165),(645,69824491864095),(654,38386826277023841251713074),(668,1703910586891928834940339568640004),(670,15121510078609214046209153087049875460),(695,8523571279),(729,172884213834883293242057598706275743481860),(732,140202632265766),(738,38387416644891793995292722),(742,99740438883837766401540138),(754,1071986469458256035),(764,127961291594075644193300841144209903845382),(765,1351788),(773,117572721930475793989894150),(783,9408897943914786971846),(820,4611938249145994944537),(835,8523702310),(836,1008898684031033397),(837,14499438098204019703812),(838,14499483139698522718212),(839,14647012050793696116740),(840,1040431),(841,14942159955973048942596),(842,14794631044877875544068),(843,15089787958356128956422),(846,68726658138172),(847,869299194036461723),(848,14610163604140780027908),(849,14794640053176776130566),(850,14942204997467551956996),(851,3186987),(852,14351918195407746891782),(853,34088551882777),(854,14610172612439680614406),(855,3187007),(856,21460130551753330342887428),(857,7121298999747328417952),(858,210470662604424519479910858758),(859,3219755),(860,3252501),(863,3252503),(864,1582161660512826952449269436645382),(865,3186971),(866,20770729053268071102268319071845089284),(871,3318049),(872,1724210330074572507794143667339268),(873,3252517),(875,3252519),(876,112161730027669),(877,3219787),(878,3219821),(888,68724644552745),(889,3318091),(890,193137688850243785514731831302),(892,14497259541),(893,1058450378587496602),(895,64080189725060445274079378),(896,981891382267494490),(898,873800593164091450),(903,2859297),(904,1947341606001797778061369811271684),(906,873790697559441448),(908,5152316418058539473269892918296670),(912,3187055),(915,873797294629208116),(918,106663500726344),(919,1053948976305422442),(920,1144020968852832382),(921,7181082669),(922,136903694753961),(924,131405465313438),(925,7121298996997744017558),(926,1008912980031717472),(928,252231819259617302),(930,8523571262),(932,68725584338964),(934,68725584339004),(936,9408708772936610529430),(938,30789882634260),(940,1148524568480202806),(942,12396644404883387613192),(944,69826169462825),(946,5704704019),(948,9408713264989821378611),(950,270246767524896803),(952,1135013769598091388),(954,2190688424029140566354199616471044),(956,1135020367473262716),(957,873798394140835894),(958,106665514123410),(960,7248125993),(961,927840490963058740),(962,130857655943341),(964,1058466322244468931),(965,100063678734341),(966,8670956121723434860696),(968,828761848514101396),(970,9297996782744386895935),(972,562982392772861993),(974,373837805493084198),(975,869299194305052705),(976,30790016974889),(978,954871435381424283),(980,1071986469458288813),(982,981884784526180375),(984,1376393),(986,1135006073419169829),(988,9298023808193998979221),(990,1008926177526521949),(992,959372836119945369),(994,113261375897751),(996,102266796671027),(998,8523702345),(1000,1541606744826354489052078899593220),(1002,68726658179157),(1004,111608819728491),(1006,71939757250217604042588321),(1008,68009678281174955219755060),(1010,571989591960371222),(1012,15034097867),(1014,130857453854801),(1106,9335124487766290473153),(1107,864791196093849657),(1108,972894630655205529),(1109,1071986469458452675),(1110,14462598659850004201478),(1111,1582191371073917402547305542893572),(1112,30789480030244),(1113,123159530176581),(1114,69826370822199),(1115,869299194237984922),(1116,140202431078602),(1117,140203504918735),(1118,9408767325230800994356),(1119,1541626551262151142884897198227460),(1120,14351864145614343290884),(1121,1582216129875072045039775274549252),(1122,128651249950725),(1123,1071985916615409820),(1124,279253966913945641),(1125,279253966913945625),(1126,7248453699),(1127,122060489056403),(1128,986391685037809818),(1129,81919790981202),(1130,139653010940079),(1131,16980222155),(1132,130305752391836),(1133,5704851492),(1134,68726859587658),(1135,14351940706808008589316),(1136,247727119315271700),(1137,562982392772861988),(1138,46733808017433),(1139,6107602949),(1140,745551),(1141,671823),(1142,1071986467646480557),(1143,5),(1144,7382622281),(1145,68725987041340),(1146,8560158546095726968968),(1147,9187523489935121498248),(1148,869298094323605664),(1149,69825498669118),(1150,1148524020402397338),(1151,14966317118),(1152,118761551667395),(1153,5704810516),(1154,1148547662452744368),(1155,696325),(1156,869299194036560032),(1157,8523497551),(1158,8523620414),(1159,10140227016895845920811819837317568344313110331398),(1160,8523472958),(1161,9371950397727291392174),(1162,16980484252),(1163,14966317166),(1164,8523489359),(1165,70728875818961652672823349),(1166,959353042628690067),(1167,1736709),(1168,9298212961028018700326),(1169,8523595855),(1170,16980123829),(1171,986392784549527699),(1172,9150512897751291936888),(1173,4464494909193460293657),(1174,562984042241630234),(1175,12818833505),(1176,869297544769216676),(1177,869299193835233440),(1178,901193),(1179,69825498406967),(1180,16040058974),(1181,72241877839983394625495176),(1182,869299194305118377),(1183,127557242020016),(1184,2693476858882863341588),(1185,2693463348083981230100),(1186,2072769),(1187,382836758209249316),(1188,2072781),(1189,7248453705),(1190,3136216739298148761625),(1191,10773146265616138952741),(1192,8389484636),(1193,6308905033),(1194,68726725288021),(1195,129757070532799),(1196,6715425557287482589209),(1197,1053941277374930996),(1198,5503574038),(1199,14315015698961427202052),(1200,8080592741425252483229),(1201,1958055),(1202,14966841471),(1203,252230718942634004),(1204,864779649745617045),(1205,265743167897444377),(1206,122060488827037),(1207,1144014372185555014),(1208,2029380566378843783193),(1209,45084674809881),(1210,5503410231),(1211,8389238857),(1212,959370086870974617),(1213,8389484604),(1214,128657827389637),(1215,68725986992148),(1216,7181344845),(1217,8523726945),(1218,1724210337328127398455371941068804),(1219,4698071081),(1220,14295400517),(1221,8523702342),(1222,2072685),(1223,6174711828),(1224,8670983144969795371167),(1225,696370),(1226,5704736823),(1227,8389484580),(1228,5704826902),(1229,8523702366),(1230,8523702369),(1231,69825498619926),(1232,12818833518),(1233,12818833502),(1234,1957958),(1235,6174711876),(1236,50583239802953),(1237,7637866384454172639403),(1238,51682549882905),(1239,6308929558),(1240,16980467905),(1241,4563836969),(1242,12684599388),(1243,9999974485),(1244,860289794953273506),(1245,6308929609),(1246,5503377461),(1247,7382425635),(1248,7382425641),(1249,1941572),(1250,130857655181387),(1251,1062963873080926302),(1252,7248191529),(1253,544968543952085028),(1254,68725651234869),(1255,15905824860),(1256,65289853400927223680278664),(1257,1148547663123792063),(1258,927843789497942074),(1259,8707921659766498492578),(1260,10134208594),(1261,4685725226541284319257),(1262,1613932),(1263,959372836052836505),(1264,6510305302),(1265,69825297080375),(1266,6510305353),(1267,45084070862875),(1268,1957961),(1269,5503524886),(1270,50583642480713),(1271,6308978761),(1272,16040583295),(1273,745522),(1274,6107357237),(1275,46734613487686),(1276,50583239729172),(1277,129758144053359),(1278,544969643463712790),(1279,68725987065885),(1280,117111680155796),(1281,30240126869524),(1282,270248416993779748),(1283,6693457639697236299200673411006531),(1284,139104127262869),(1285,128656686538949),(1286,5503410229),(1287,139102919499962),(1288,9408956492909703970936),(1289,1393928620086439000268343799127913434250788868),(1290,103912238227541),(1291,130307161989326),(1292,524942193923181557990164701330),(1293,283757564930498568),(1294,8523276319),(1295,51681744576537),(1296,6308831254),(1297,360328106927792153),(1298,571990141984759834),(1299,7600842277073078861864),(1300,1071985916682657962),(1301,119860995194963),(1302,12684599404),(1303,14227980372),(1304,9150598492536115429569),(1305,123709957972128),(1306,557140121141952939102823506070),(1307,123156108107928),(1308,6789194545577391874085),(1309,9371630605862548611127),(1310,1058450378654703779),(1311,69826371133531),(1312,1067481766225600674),(1313,68726725288027),(1314,855787295844130979),(1315,139104060186811),(1316,1058450378654703791),(1317,129758144454863),(1318,20771378174558635726534008718506459140),(1319,68726725288013),(1320,30240126844953),(1321,8228117156068496638111),(1322,108307264643142),(1323,130857454641328),(1324,8707908161614080508065),(1325,122060489203907),(1326,981901275388715101),(1327,8523571270),(1328,3468240117675648557078),(1329,418867204697006109),(1330,562980743304069149),(1331,8389361741),(1332,4611938249146934468633),(1333,69825498406943),(1334,69825498374175),(1335,499930348655099951),(1336,129757943029936),(1337,68725651185693),(1338,68725986730013),(1339,140200484135007),(1340,127558315794608),(1341,7248257069),(1342,15906726044),(1343,7121289990348714778777),(1344,16980467900),(1345,9298082356639026282652),(1346,8633891473697612832933),(1347,129207516225743),(1348,1121502422638174372),(1349,8389484612),(1350,869298094323507353),(1351,1004404981955256466),(1352,1144042956669296749),(1353,1144052859521712196),(1354,864793395251372126),(1355,864791192536604731),(1356,8634085152667758051421),(1357,103915929772194),(1358,130857655943324),(1359,1071985916481134748),(1360,71334298130642123063845022),(1361,1008928922883293336),(1362,9371954915616207380573),(1363,4464440855001540362265),(1364,1053942376752324662),(1365,819747501359702073),(1366,959372835851509917),(1367,1071985916682657955),(1368,9150593986731625611357),(1369,279255616248537126),(1370,139653010899039),(1371,819754099503210553),(1372,864790095776915513),(1373,6107455538),(1374,5503410211),(1375,119860994990133),(1376,6510329873),(1377,5704736821),(1378,981883681323606068),(1379,2213875030362970947609),(1380,32439351566377),(1381,50583239802957),(1382,53332018872397),(1383,136903828127798),(1384,1416267477408586064645015188729272055726391300),(1385,9187487407804271468585),(1386,30789882757165),(1387,269893900405549592242462785540),(1388,69825297080351),(1389,7181017129),(1390,21103076649220553042591711637287256068),(1391,1144034158428504126),(1392,307042076882410848209233641476),(1393,981897980142665818),(1394,918837140670292132),(1395,131407411396755),(1396,9298212978621948969028),(1397,14647124667723489001476),(1398,14647124649581547143172),(1399,436900846606327881),(1400,14351949740946371952644),(1401,557073),(1402,544967994061987881),(1403,69825498677327),(1404,16040845439),(1405,855787295844180131),(1406,9298280479284139925563),(1407,1582191373794184941605709058015236),(1408,817072465783354040429769687107),(1409,1927017100693637863179502787624964),(1410,59379332751396),(1411,68010047216058077268836488),(1412,16711680054),(1413,563003285439995957),(1414,50583239565331),(1415,499930348118155300),(1416,46734747705364),(1417,119855291031623),(1418,14499523693536048365572),(1419,1053965466630742112),(1420,12080611380),(1421,99740291233319584879116355),(1422,53332488478751),(1423,1040463),(1424,544968544220520489),(1425,65894316328748937045590171),(1426,123159329751243),(1427,14757800599428658323474),(1428,8670978641370570932427),(1429,8389042221),(1430,572010484292198432),(1431,8781713157804248031390),(1432,139646433427510),(1433,170156637581812646928428209682656945815556),(1434,8389091373),(1435,4685972937716472815641),(1436,21104029974474776713742284939205853188),(1437,118479416146543790858043398),(1438,6510313489),(1439,130857723322411),(1440,4686035994707587719221),(1441,846777897163497635),(1442,98966449619093),(1443,130857723322443),(1444,548914),(1445,8302007725050905723032),(1446,14698496159),(1447,770149625167831090),(1448,869299193499590805),(1449,213307940339721),(1450,69822948245559),(1451,5503361059),(1452,8265069193209423577184),(1453,8228234256256012091538),(1454,8523571222),(1455,1121501864157159465),(1456,6308929606),(1457,1058466322579816604),(1458,6308831299),(1459,1342104577746755623),(1460,7859195713916340969522),(1461,68725584339012),(1462,5369307204),(1463,563016477834649641),(1464,8191340774156578226328),(1465,13624713410),(1466,1663173),(1467,7382310947),(1468,1058467972921122988),(1469,960679252996409779283183140868),(1470,8523726939),(1471,68725651234845),(1472,68725986779165),(1473,116561117929525),(1474,1116998264529788969),(1475,85231742371733709818912786),(1476,14228652082),(1477,104466155413658),(1478,671751),(1479,15906349181),(1480,112163139592373),(1481,46734143561769),(1482,120410080764061),(1483,8523702334),(1484,119859653369951),(1485,116559507513384),(1486,1013431976446140569),(1487,7527140877968797434009),(1488,1342130966160039973),(1489,123709555318944),(1490,56826302738952798155849876),(1491,45084876136473),(1492,99515734925349),(1493,138554371817629),(1494,959370087072440473),(1495,7969822194543677874326),(1496,14698537114),(1497,9371900852631214473310),(1498,68725986992188),(1499,1724175665335251888982071854546948),(1500,4464440851153048338457),(1501,8301904132363334844569),(1502,4899495972),(1503,8191228156125528604762),(1504,851282594758877330),(1505,1071986469458370735),(1506,562999986905301060),(1507,4464440851152175808532),(1508,71335294313373298058428578),(1509,68726724976693),(1510,8191340759310620917906),(1511,67708074015572552494358684),(1512,5704753181),(1513,4464494904794943995929),(1514,869299194237984938),(1515,571989592027619353),(1516,69825498619977),(1517,1139516821349032106),(1518,122060489056415),(1519,140202430914719),(1520,8707912661913830965434),(1521,188185324230183448801647394820),(1522,265743168031735830),(1523,981897982089142466),(1524,8389304397),(1525,51682549882911),(1526,15906414786),(1527,5704704053),(1528,8043739782374401204373),(1529,884741),(1530,927841590474686518),(1531,1541591888941272553707278082113540),(1532,981873240057274514),(1533,16039469097),(1534,1144027566728003710),(1535,129756332286127),(1536,1062978718233223331),(1537,8670969634168966987923),(1538,1071986469257093289),(1539,869298094457921684),(1540,1144014371111813202),(1541,120410080764051),(1542,68726725238869),(1543,139104060276929),(1544,101553347939360401355505696),(1545,101553347939360401355178006),(1546,6174711881),(1547,1765455589385273416),(1548,9150593986187775615123),(1549,986391685037899923),(1550,14899961931),(1551,837759151493054619),(1552,869298094726373530),(1553,129207516225731),(1554,103366442524780),(1555,8634031058343663771741),(1556,8523333679),(1557,69824491544601),(1558,5503377443),(1559,68725181480989),(1560,69825297268767),(1561,69825095942217),(1562,8523571273),(1563,7121298996997542584470),(1564,2072811),(1565,94569275646117),(1566,101167217344573),(1567,101167217483883),(1568,11073658953),(1569,59929893904416),(1570,6936804533563641110676),(1571,130857655902364),(1572,128657558904986),(1573,7121271975400449630368),(1574,7181033513),(1575,7121289988698977632404),(1576,1135019818724311220),(1577,8781708645407252717738),(1578,1071985918628692124),(1579,20771398409923192490702219710784651268),(1580,279253966913970217),(1581,628949710917689550910487388228),(1582,64080005230591513344573586),(1583,1144050659827318879),(1584,9371954912317672497220),(1585,9187262268512283164835),(1586,1144052858850607199),(1587,1135006073419169860),(1588,1121499673456353444),(1589,1117021358972141679),(1590,128655746375748),(1591,1053941280126509124),(1592,623996741908564938769506541762),(1593,1135023662652162116),(1594,77078319213410682550992964),(1595,116560715472954),(1596,869298094457921700),(1597,918840439138066596),(1598,9408623197396797784227),(1599,17046683686),(1600,837756402512601234),(1601,64382827035356422594650261),(1602,120410080796831),(1603,129758144225455),(1604,1148531167496462499),(1605,842268249215500451),(1606,999919527021469868),(1607,71333560148283137287602339),(1608,1613989),(1609,1135019818925662394),(1610,1071986467445186736),(1611,14228791493),(1612,102265185853589),(1613,76775054641739362137866324),(1614,1116998272919437369),(1615,918840439205175444),(1616,14899962053),(1617,123159329751237),(1618,846776247090618516),(1619,17047609438),(1620,1135035757481656431),(1621,8781713152307831185584),(1622,9371765743541136859193),(1623,9297978767248043507774),(1624,8634076146023091626146),(1625,7637816842660053696670),(1626,74960263815616336570581018),(1627,918840439003709588),(1628,116560715268146),(1629,9298212955529252167804),(1630,8228234248008869593235),(1631,864790092890742843),(1632,824258248618221716),(1633,837753097467387927),(1634,824258248953856148),(1635,138552693194835),(1636,9371954898027645567102),(1637,8191340768108928786603),(1638,1148547663123669165),(1639,77077249234685017944711326),(1640,8707723493685574607012),(1641,71939388288306286689861830),(1642,1121502422705283220),(1643,128655746375772),(1644,1053947878001582139),(1645,16912449574),(1646,1148541614736212176),(1647,7600896323567142273179),(1648,1148547661311778991),(1650,1053942376751988790),(1651,1135035761038786628),(1652,128655746392175),(1653,128655746392158),(1654,139103926214783),(1655,122608030015637),(1656,16912449646),(1657,8634062633576015896762),(1658,7822239212209657339963),(1659,138546787369042),(1660,589330793994154389098380648603),(1661,572023677089407017),(1662,120410080755861),(1663,4611951759945816686618),(1664,131407344656581),(1665,1049442079418425492),(1666,846777897163530409),(1667,1071986469458272429),(1668,1148547663123570861),(1669,779216205366214819),(1670,819738703185780789),(1671,129758144315567),(1672,1116992771199557683),(1673,46734747664413),(1674,67706967197418980776419483),(1675,15033155601),(1676,66195846798365096429199515),(1677,116554541465682),(1678,100061867032630),(1679,4899397673),(1680,140203504943294),(1682,129207717552335),(1683,846777347407683748),(1684,1008908579635978298),(1685,58640023550306512717234322),(1686,118761551274137),(1687,6715425560588500557876),(1688,1076488419147497632),(1689,584378731531798017891425075359),(1690,68010305542538203281981616),(1691,139652204838995),(1692,9298167936026860560442),(1693,103366241058837),(1694,918840439003750564),(1695,7600914343464887763102),(1697,123709353795737),(1698,8597124096786395758752),(1699,139650191917182),(1700,193139804765517460703086247940),(1702,75263454537274165730443410),(1703,1053962722549907605),(1704,986407079945781434),(1705,1148547112293990556),(1706,8634031089683906158676),(1707,2576059161281104684444008994357252),(1709,138554169614460),(1710,139654890078332),(1712,128655746375789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2449439,get4 s2449439 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2449439 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2514671cceb10d5 0x80c650855918e2 0x2dce5b9852c8407 0x160c0a5837d1979) (w 0x14cc1b685dc98e3 0x350629583729a47 0x175a38cc5590e32 0x255c38c86151a82)) (q (w 0x28f45b9820317c2 0x1c661018be112ae 0x14ae600852b0315 0x176c3018615044d) (w 0x122c605853306da 0x14ac2ac8719085a 0x255c5f0820316e6 0x1e44d987268407))) (q (q (w 0x302c2df87150832 0x28f41018be116ea 0x348a113c95717c2 0x89e1138be116ea) (w 0x1c5432587610ef5 0x16fc605872f0e62 0x77447088428a57 0x206238cc6750c0a)) (q (w 0x1c6654987191336 0x20d4413895b1269 0x13d405b871911c3 0x16fc217864b0ca6) (w 0x10be32485590832 0x10bc6588afb1919 0x2f8403c89570cde 0x14aa217c2270406)))) (q (q (q (w 0x318a295c64912fa 0x123c0f78aa1010a 0x2d342df842d00ca 0x14ac4be853306da) (w 0x2f8403c8203085e 0x6203ccca1044e 0x80e5a68a4b1a1e 0x90414f8c9500cd)) (q (w 0x10be6758a92844f 0x10bc4e3848f0725 0xad411383711526 0x50c4ab84190b82) (w 0x1e420a82030a66 0x2d342ac85770032 0x18fa295c079082a 0x271a256c4ad096e))) (q (q (w 0xaec0334719856a 0x106462d84ad0856 0x6465187189367 0x10642e08a931366) (w 0x2d3410181430ab2 0x14ac03c84150a66 0x1c660eb85ae8a57 0x12b2113c293044d)) (q (w 0x21fa160c0190582 0x10ba4d9c8731376 0xab431f49c78ab2 0x187421585c100ce) (w 0x2a8654589b2855b 0x2bee44184cb19ed 0x156420c82ad1542 0x2d342c080191946))))) (q (q (q (q (w 0x50c101852b0af2 0xe7403c84150a66 0x20a40ee8812855b 0xfe419a82868a57) (w 0xa1e2ac85c1057e 0xa1c2ac8419085d 0x745e08a8f02c2 0x10545a682030a66)) (q (w 0x10644ab8079055a 0x88c17c8920850f 0xad415381f10442 0x264a217c61d0b82) (w 0x257c490c8c105a6 0x255c670842e9543 0x18412b8bc119fa 0xab400e8533151e))) (q (q (w 0x2d3400c801f0406 0x16046518079082a 0x19ba12bc2870af2 0x95c2998b4d1782) (w 0x1e420a801d055a 0x9f431b85a284af 0xab62f18854850f 0x10be15f833507f1)) (q (w 0x1e420a82570a59 0x18dc315840e84af 0x192c2d380670416 0x16fc00f850d0856) (w 0x325c32985a6881f 0x15ec2bb8019081e 0x103e20a85330286 0x18fa337c39306e1)))) (q (q (q (w 0x19c1588a8f994e 0xadc5474b738856 0x2f061db8370951f 0x2dc54989031aa9) (w 0x2f0432583450f22 0x10c40328a8f0366 0x1064207859b16e6 0x343c2df8559003e)) (q (w 0x50c11389570c92 0x6412b84150a66 0x89e03c857b0aee 0x3542207c7df0e21) (w 0x1e9429949038a1a 0x89c20a857b1206 0x89e333807904ae 0xe4c15e865507f5))) (q (q (w 0x1564675465580ce 0x106432a89c68f4b 0x95c324820312ae 0x105429981430856) (w 0x2a24673465580f2 0x10c403281eb0832 0x80c32a85bf003e 0x240e12b8079082a)) (q (w 0x16fc2c380850581 0x2d3432482271206 0x10c40328079082a 0x89e33382570caa) (w 0xb06218806316b5 0x1054101822719e5 0xb0412b865300f2 0x1e420a8227003a)))))) (q (q (q (q (q (w 0x95e15b83fe844f 0x20f2160cc271121 0x6232ac8410a92 0x1682481c5770af6) (w 0x265444149578a1a 0x14b24e3c859108e 0x1e603c8415044e 0x89e1ff8bcf07f5)) (q (w 0x2a3e15e839304f9 0x21fa5adc4c519a5 0x7e441e4b73934e 0xe646a64bc19026) (w 0x2a5e54b886a979f 0x14d25f0c61d0d09 0x3162613c0190292 0x23b40334c59863e))) (q (q (w 0x318e234801898b7 0x1462646c46900fd 0x325627884f901b6 0x30da12bc3cb04ad) (w 0x18645e14c378792 0x328e00a89289787 0x19a5cfc33d173d 0x14bc296814308c6)) (q (w 0x246e48d882e994f 0x1e0a669c43d10ed 0x2fd44948a2718b2 0x22e664688b89253) (w 0xee41f083e31251 0x187415b82a69253 0x209c68f880898b3 0x32f44674c8d8586)))) (q (q (q (w 0x21b42a48870997b 0xf8400a892899cf 0x21da1efc3e307be 0x6ac1a8492999ce) (w 0xdda1a8c3fb07fe 0x3082679c5330ba6 0xc7c41b4d418726 0x11f42614d4b901a)) (q (w 0x1fc2226c44d089e 0xd826aac3250652 0x27ea6acc381058a 0x27ee1b08677046e) (w 0x113634b870d0899 0x13e26afc1410a5d 0xcbc69f4d6381ba 0x34fe03d877d00fa))) (q (q (w 0x3596414831b1079 0x359e413831b1075 0xe045e585e113f5 0x35a607486b093f7) (w 0x13e26b5c57b0a5d 0x131c0334d6d81aa 0x1f663ec852c9adf 0x30426b8c3c906e1)) (q (w 0x1bf40254c118e1a 0xf1c58a89bc9ae7 0xeb406386f70eaa 0xa345818073115a) (w 0x1ccc4c08b970302 0xeb64c584a50d0e 0x35d60c181610365 0x98c241815f1605))))) (q (q (q (q (w 0x25ec4c58691172e 0x35de4cb8a8b12a2 0x198a6bcc4a108b1 0x1a345e8c55317a2) (w 0x12946bdc575115a 0x2ce456b86629afb 0x35fe4aa854913fe 0x1e26c0c26b0129)) (q (w 0x16526c1c4191386 0x1c3445684c102e6 0x299a6c2c0570d1a 0xe246174a678a9a) (w 0x361e2338494985f 0x16dc2da803b1af9 0x2fa434888ef0ce6 0xf401d85ba9afb))) (q (q (w 0x17b427d85aa8077 0x361e2fa8d8689f7 0x16aa6c4c24900cd 0x109c6398d8b890e) (w 0x18442db44279106 0x361a6c6c1f718e7 0x26126c7c5f500f2 0x16a427684e702b6)) (q (w 0xa3410b498583aa 0xa0e58786770506 0xdcc1b881431b11 0x316a6c4c399161f) (w 0x154c5bf4c5b94fa 0x214c6c8cadd16ff 0x29261c98a489b27 0x2b726cac7090981)))) (q (q (q (w 0x2b7433c4d979702 0x11fc2604d999246 0x16440b986a90e12 0x54513447f8b26) (w 0x289e12485d88983 0x35b427c8cf91901 0x230a640c52f1846 0xe4c5874d9b94ea)) (q (w 0x22b45c0868c9b3b 0x36865ee8ca29b3f 0x9f2679c39919e5 0xe5c15d824903d2) (w 0x361e2638d869b47 0x7440f188db0e59 0x11426d2c27d1836 0x432228c0250902))) (q (q (w 0x5a6d2c3931b4a 0x258c0e74da79786 0x1df44b1c1e30bca 0x233c12480651b4a) (w 0x19a6d2c2bb1846 0x18c62a496192c2 0x292c5e18c269b53 0x36945bc4dab88de)) (q (w 0xde26d2c5c10ab2 0x152439e4dad8772 0x19cc49a4daf8042 0x6c406f8a009b63) (w 0xe4454782250806 0xaec12480791b0e 0x5246d3877d1b46 0x34944678b790286))))))) (q (q (q (q (q (q (w 0x37e2ac8dab0a5e 0x13ec112ca751aad 0x21c3b885650ace 0x1cf4393803500a2) (w 0x368c12c8dab119e 0x9244b1855916f2 0x369406f855916f2 0x119c60040df8b82)) (q (w 0x36960b485a29803 0x369e43b894b1105 0x37c6d5c5f716f1 0xcec10a40df8ab2) (w 0xfc021822b1b67 0xbda021c07b00fe 0x6a447c4db58162 0x21dc60a88829b6f))) (q (q (w 0x36e60d88402982b 0x132c4144dbb868e 0x17c406284509b7b 0x16ac38d869909da) (w 0x1344267868f15e2 0x109446d84e703ae 0x1ebc43b88831066 0x2b9c68344518ede)) (q (w 0x34940a380150e37 0x91c4b14dbf8a5e 0x15646118dbf0efa 0xbe460180e092c7) (w 0x2e446db8dbb055e 0xaec03080650676 0xabe2ac896303d2 0x258e0f1824704f9)))) (q (q (q (w 0x2f326dfc3af0efa 0x6a400b4bcd80f6 0x292c31586190b46 0x1846df8bcd0bca) (w 0x36fe2ac8c230576 0x34940a3871b19bd 0x1842ac8dbf0a5e 0xabe06f85c1055e)) (q (w 0x22d432a82051a15 0x180c1bd86631a72 0xaec12385e512c6 0x2b9c6838c028e37) (w 0x1c6c5e6852f028e 0x31942e08c2300c2 0x51e06f8559055e 0x308c6998c991401))) (q (q (w 0x2a72157c0650a5e 0x10ce23784170866 0x208c3c787c70449 0x214c4e6882c844b) (w 0x8963a782248e37 0x1efc3a387871aad 0x159c11289cd070a 0x197c2f6871b0aca)) (q (w 0x88c0e7471b8cc6 0x91c4b183af0802 0x2f340c6818303c6 0x308c15d8061029a) (w 0x2c427c42478a5e 0x14bc64a8247075f 0x51c15780790b82 0x2cba0a3c55901be))))) (q (q (q (q (w 0x9946bd42af8c32 0x1a442b985af0b56 0x21c028842509f6 0x1e1e01080350e5a) (w 0x168428b80d700b9 0x292c0f28b2f0346 0x168c0d6851680bb 0x1e1c02e862b0b3e)) (q (w 0x308c03c8d8700ce 0x361c0338d5f0ab2 0x2b5a02ec0790ab2 0x68e21284ed02b6) (w 0x2134427874f0f8e 0x1446ab49638bda 0x3172573c035010e 0x7c5e44b2f83ca))) (q (q (w 0x252c4b186629793 0x258e426884f1a72 0x1b545e6cd130d49 0x236c2f781e10da2) (w 0x13ec21281b91296 0x21f43ed87a30e7a 0x5a36ac8710ec6 0x25b4157ca4b055e)) (q (w 0x17b45738b2f12db 0x198c32f837b04ce 0x2f2416a86d51702 0x2e443594ae78422) (w 0x217c0c6818308ce 0x36bc157852f0a5a 0x15942b38ae70a92 0x2f242ac82110daa)))) (q (q (q (w 0x2d8a573c2d512c6 0x2cbe297852d0282 0x15642e0805d15ce 0x1e1a02ec14701be) (w 0x19c6af855912da 0x2f2403c85591b0e 0x197c133871a8f0f 0x35f44fd471b8cc6)) (q (w 0x1f6c36a82c51656 0x2cac4af46d590fa 0x1d6c41486910d52 0x15242a6879b0fa6) (w 0x5bc36a85651702 0x34e45978daf055e 0x84402e87870e36 0x51c5e485590b82))) (q (q (w 0x1b6427c405d81be 0x1b56297852d08ce 0x19c243815115c1 0x1dbc2e18d87182a) (w 0x21dc46d82650fce 0x54c593471b9106 0x18441b483610d46 0x6ec0de85b70ce6)) (q (w 0x54e32284d10da2 0x54c5668d1315c1 0x1c6c44a85650ace 0x1ebc3b785c30a36) (w 0x99421288590fce 0x220c43b88db1b4e 0x121c38b85f082a7 0x75c228864715e2)))))) (q (q (q (q (q (w 0x54c16a8369858a 0x216446d8da704ca 0x1dbc3d788771106 0x170410886d500ba) (w 0x1e406f85c30ab2 0x584297405d828e 0x1f4c6ab41478b46 0x159c2a4854d0f36)) (q (w 0x252c43e46a38aca 0x197c1c189290d46 0x2fcc0a989630cc2 0x197c5e58d3882a7) (w 0x10c40a381531b4e 0x13e20a9c1510ab2 0x14b40b1843196ea 0x170410881530a5e))) (q (q (w 0x18c42f080df0ab2 0x1742fa8a7d0bee 0x21fc2f681a280bb 0x198c3ef876710e6) (w 0x37e16a89510cbe 0xe5c0f488cf18b9 0x13b20a9c0610ab2 0x20bc46d842505c2)) (q (w 0x2544331887310fe 0x1b466be8b968347 0x1c6e41788290f7e 0x1a6c38580250eb9) (w 0x10942a9892b0d1a 0x1f7c3b3887310fe 0x1a6e2f185ed0cba 0x137c3aec7d30e21)))) (q (q (q (w 0x57c16c84830c8e 0x19842d68bf30b56 0x54c0d1871b0d36 0x357412c82110a36) (w 0xe5c0f48c5c82a7 0x1a8a3c3c8cf00c2 0x68c2a4854f0eb6 0x1efe58a8d128d47)) (q (w 0xa340dd8b03086a 0x260446d842512c7 0x220c343898b172e 0x1ebc3f3889b10ee) (w 0x54c3c386a30ede 0x16a0a9c2590ab2 0x21cc43f833b084a 0x16e4a889b519ae))) (q (q (w 0x2e840f082d106c1 0x1a4446d86a70da6 0x21544af86a11afa 0x19743ef876710e6) (w 0x1a9e2a98be90bc6 0x252c3e78d7710e5 0x35da353c6a717e6 0x1e1e43f87d30eb6)) (q (w 0xb54108805b0d4e 0x25b612c81e900b7 0x213c3c787c70759 0x2f2c33082df10aa) (w 0x68c34d85ad17e6 0x8442c5896d0e36 0x1f6c36843ad84b2 0x25b4351889110fa))))) (q (q (q (q (w 0x2cea1d6c259075a 0x6ec2528b030f7e 0x262c5cb86a3851a 0x236c21289810d0e) (w 0x226c43b888310b2 0xeb43b787af0fce 0x1cba0a9c25902a6 0x1b4c0f081b9194e)) (q (w 0x236c4a582650d42 0x233c3ef876710e6 0x35da0f0cbe90ab2 0x178c5f9894b0f9e) (w 0x37c2a981e1075b 0x35da06fc2d506aa 0x78644887630fb6 0x1a6a06fc0df0f0d))) (q (q (w 0x21cc417894b1656 0x68e0d183ad0a92 0x258a06fc78701be 0x236c21289810bce) (w 0x369c343898b172e 0x1f9c44d88771106 0x84406f876f0f5e 0x16a06fc05d0b82)) (q (w 0x236c4a581d104ca 0x1a9a02dc78710e6 0x265c4bd895104c6 0xb543c3821100b6) (w 0x16e10887870346 0x10944c085e70d45 0x1a1c4c58b9711b6 0x21dc44188591b4e)))) (q (q (q (w 0x1dbc3d787e71136 0x17040a980df00b6 0x30742e5405b80ba 0x34f411b88650bc6) (w 0x15641cb81e904fa 0x1db410040df80ca 0x1b5c4af86ab0712 0x1ab435486730b76)) (q (w 0x15cc2ba8935087a 0xe446dd8801064e 0xaec12c821110ca 0x20bc3b387a70fbe) (w 0x15942b38d9a82a7 0x1a440a981a383c2 0x1d9c439882f09f6 0x54e12c87df0f4e))) (q (q (w 0xe462ac86050fb1 0xe4415d80df02a5 0x8ac19d886481bf 0xad44f4863e875b) (w 0x19c244845f002e 0x329c0a181490e5e 0x37c29788cf0a5a 0x37e2ac839110e6)) (q (w 0x10f42dd81f10759 0xeb64398d43009a 0x7842b285671b3d 0x215427d8691075a) (w 0x7863ef87a70ece 0xeb612c81e90722 0xd8c40083b91775 0x298c0aa8315064e)))))))) (q (q (q (q (q (q (q (w 0x13742c5871110ca 0xe0427d87670fbe 0x1a440d189cd058a 0x1d9c42a882f09f6) (w 0x2e5a0d1c7df0f4e 0x9f411b85c90ce6 0x265c4bd81d106f6 0xaec1d681a30bc6)) (q (w 0x9f606f851b04b2 0x7840f28a5b0e5d 0x21920f0cd6d0ab2 0x2cd40f08565857e) (w 0x358c033839110aa 0x2cd42b281a283c3 0xd643e341a390aa 0x18146bb8b970b92))) (q (q (w 0x68c2f18bf312f6 0x146c06f827d03c2 0xe4443240df9b06 0x1941d68ae50676) (w 0x20bc1c088548347 0x68c1c8815303c3 0x178433085ad03a2 0x1804246852c82a7)) (q (w 0x156406f863302a6 0x54e1cb8d0481bf 0x16c02e80df0b81 0x179c12d85ac80b7) (w 0x70410083bd16ce 0x1adc36d86d70b9a 0x10d421b81810d5a 0x262c5cb828d094a)))) (q (q (q (w 0x226c43b8ca90d0e 0x146c02d87af0fce 0x16e02e85c10422 0x29f206fc5f71b45) (w 0x22620a3c631028e 0x16c44f805d0722 0x24a423f887080b7 0xee46d48d8880bb)) (q (w 0x37c33a86790c06 0xfea0d1c05b0b82 0x35fa13ec33b073e 0x1e5c3ab887117d2) (w 0x363a1c8c86d0f9e 0x2e441fd4397898e 0xee41d6c2bf0676 0xe441cb867910ba))) (q (q (w 0xe4616a805b0b82 0x364213ec2bb04f9 0x1e4c3e5875309f6 0xee413e884b10be) (w 0x9f612c89230cf2 0xec2f78add1095 0xa427d894b15e6 0xeb442f842511b6)) (q (w 0x54449186790772 0x17041cb827d00ce 0x9f61c881a300b6 0x252c2f78d7f1b25) (w 0x365a23fc67909f6 0x21f44278565966a 0xec33c8d1708fe 0x248c13e84fb11de))))) (q (q (q (q (w 0x68c16a805b0722 0xe461cb83ac84fb 0x1b7444a8aef0be1 0xee44348b3b0722) (w 0x248c46d82650cf2 0x21dc4418da710b2 0x68c13e87af0fce 0x68e2e1805b0b82)) (q (w 0x9f61dc8d9d10b9 0x191c23fc2dd09d5 0x30bc0eb895f15e2 0x131412787e08d47) (w 0xe4c31f837107fe 0x17843518825057e 0x236c4a58af304ca 0xee447784fb084a))) (q (q (w 0x1b46086885e8d4f 0x9f401d86030d4e 0x9f61cb86750cf2 0x20b202ec05d10d9) (w 0x252c13286a31afe 0x1b4427d842511b6 0xec4918d1700ba 0x17613e88ef0d22)) (q (w 0x1c5c38e8af11799 0x75c22884870be2 0x20cc21288db03be 0x1f9c43b88831b4e) (w 0x84402e876f0f5e 0x30bc6cc405d8b86 0x21b441384fb166a 0x1d5c3cb87cf109a)))) (q (q (q (w 0x1a8c6c8882284fb 0x2bcc01d86790bde 0x236c01484fb1296 0x8f2228c923084a) (w 0x5740aa82e903ae 0x19e459d8add0d6e 0xe0427d89cd166a 0x213c41486a3858a)) (q (w 0x11443cd87d30eb6 0x9f62e1827d1246 0x20cc46d826506d1 0x21dc4418da710b2) (w 0x170c13e876f0f5e 0x170410881a300ba 0x10dc208405d80b6 0x191c164868f0347))) (q (q (w 0x1a841d88af108ba 0x2cac61781d712be 0x9f621288db17d2 0x131411582070171) (w 0x19c62d804d04ee 0xfec0d781a90362 0xcd415f83970802 0x358c679807886d3)) (q (w 0x36244b0806706de 0xe5c03c8c948823 0x10de06f84110bea 0xffc2ce81af18b5) (w 0x2174228c2bf0726 0x19e430183b909e2 0x11761cb8d830cea 0x248c33a86111b09)))))) (q (q (q (q (q (w 0x1d5c3e788710f2e 0x21c427d8b2b14ea 0x16c21b882708ba 0x10de2e0887700ba) (w 0x2e046cb854d1671 0xee442e839110e2 0x1d5c59a89230cf2 0x117642687cf0f2e)) (q (w 0x1d5c2e189230d45 0x209c42687cf0f2e 0x170443b843708ba 0x37c208443780b6) (w 0x2dd45ca8a7c8823 0x1cec412445d80f2 0x287c07281f11042 0x1fc421e8a210b76))) (q (q (w 0x10f450f46a78772 0x54451380668dbb 0x198433185e10e22 0x137428d8b0f06f6) (w 0x1c5e1dc83970b16 0x244045843d089d 0x1a9c59587168117 0x180c27d88ef0116)) (q (w 0x13c428786750cf2 0x1144434409188ba 0x19e430183b909e2 0x11741cb80910cea) (w 0x16c2e083970822 0x3252048c43700ba 0x10ca208c05d08ba 0x1c9c227c46f172a)))) (q (q (q (w 0x176c1b68d1488a3 0x1a9e2fa84670a66 0x119c072891d00cd 0x52c6058a211716) (w 0x2882228c3b908a2 0x2dec354871782fa 0x47427c471b90c6 0x14641a3839307f2)) (q (w 0x1a9e15f86a709e2 0x248c2288b2b0e35 0x2abc14888ef0076 0x180c33c83b91a2e) (w 0xee422e86a70cea 0x170433a86790c06 0x104421b805d00b6 0x24741db44518122))) (q (q (w 0x235465e86a70326 0x52c4678b8b06e6 0x180c1dc8aaf0ee2 0x360c22786750cf2) (w 0x17402d85c108a2 0x32aa048c0910822 0x29f40338c810576 0x104627884f901ba)) (q (w 0x248c41286a31095 0x11466978822889f 0x10f451083050b75 0xda422886a3106e) (w 0x248c6c18411089e 0x170c477803b0116 0x19e41dc86750c06 0xda43ca4305872e))))) (q (q (q (q (w 0x1742e0830510d2 0xee433a8603086e 0xc16048805b0cf2 0xda642986a31059) (w 0x16ec07281f10e75 0x113e3ca843d1442 0x2cac510817d0449 0x13ec1b485651046)) (q (w 0x248c01d88ef0cf2 0x8942278868844b 0x19e41dc8d83192a 0x16c2e083051a2e) (w 0x24421b805d0b86 0x246654867480bb 0x16b4112c2630cc1 0x266c43943058bde))) (q (q (w 0x210c39d886486d3 0x2d9425a81f10772 0x22c4c585bb0cf2 0x10f451080e511de) (w 0x191a1b4c3691246 0x1741b4443789ae 0x21c202dc5c100b6 0x30e402d405d8ac2)) (q (w 0x33b41f4805a86d3 0x8aa02dc36900b6 0x3821b4c33b03d2 0xf2c1ff444f8036) (w 0x645ac44518726 0x1a8e25d8b6c88bb 0x2e72353c4cb1079 0x312427c471b8a1e)))) (q (q (q (w 0x199c48a8a0902ca 0x19a38ec66b1872 0x36dc0cd81af06d2 0xafc1cb839111f2) (w 0x189631284b88723 0x1c9e15b86190fb9 0x189622f86250929 0x24523abc29d06e5)) (q (w 0xaba3b6c6311b4a 0xddc0c6814314fa 0x308c3988251147a 0x252c43c4787919e) (w 0x1efe02d886a8f2f 0x35b436c8c8f0e61 0x320431685d509f2 0x119c2978c2300f2))) (q (q (w 0xb44460462d8a5a 0x107c26f864705a6 0x1d603a88788fc3 0x2a442e0833b1849) (w 0x228c3df838f0f0e 0x2a443cb491d80b6 0x30024b1c8a30f2f 0xe4c398896d8bea)) (q (w 0x1e1e46787871846 0xe244bb871112a1 0x1fac28d858b0cc2 0x27ee43c87330ee6) (w 0x172c513c6090fa1 0x16b40eb87d914ea 0x1fac44b8a930846 0x1ccc54883550ee6))))))) (q (q (q (q (q (q (w 0x27ec43c88a3113a 0x22744b1852d08a6 0x247441a87871522 0x108e02d88a30f7e) (w 0x107c49082d11325 0x1ecc40f89850b5e 0x1fac1c1895f0cbe 0x22145c08be90ee6)) (q (w 0xcec03a4787912e 0x2c6a03ac37b0f0e 0xec43f088c11516 0xb4c5f4855312be) (w 0x28c23c3c64705a2 0x1efc43c84250d46 0x20d2351c05b110a 0x15244e6866300ea))) (q (q (w 0x1efc44286a3112e 0x16c211885b1146 0x16b451c8c7e80eb 0x257c0eb88de8d47) (w 0x2b5405f896b11c6 0x1fac193864712ee 0xb141c087b30ee6 0x18b653e862c8fc3)) (q (w 0x2274316839f0da9 0xcec27c80dd187e 0x1d421188a30f7e 0x18b602d85c11b06) (w 0x1b5412383af0a5d 0x20d45e585e11522 0x1d42e08d830c5a 0x16c451842310b6)))) (q (q (q (w 0x100c0d5891480eb 0x251403a42478cda 0xcc435140758f7e 0x32ac07785e11092) (w 0x350c2788807009a 0xebe30384b48663 0x1cec1278849113a 0x180c0f880e5054e)) (q (w 0x16d463f8b650a12 0x21e421e87730fd6 0xad42ac87bf0796 0x1d42bb857b17fa) (w 0x49a211c5c100b6 0xb9440380b70a1e 0x20d465683810fc2 0x191407283310872))) (q (q (w 0x360c4a985090c06 0x21e421e85590b6a 0x15dc2bd8bfd056a 0x2214211885b0f7e) (w 0x1d42ac88a11376 0x16c2e088791146 0x18fc59285da824f 0x108e21987308663)) (q (w 0x20d2219c0a30195 0xdec05b82e1189e 0x236c33184ed03a2 0x2272284c549084a) (w 0x35b455681e50846 0x108e19d8931187e 0x212419a83c90625 0x2cac5bd88c103fa))))) (q (q (q (q (w 0x2d9426b81f101ca 0x20d463f89531442 0x1ecc3b987eb0846 0x225c28488850ab2) (w 0x3562211c8a310f2 0x2e84051823d0512 0xe0447182e503ae 0x70467f462d858a)) (q (w 0x2d9426b80a51182 0x2dec3618c7f1442 0x20d41628b2b0c8e 0x108c42d89ff192a) (w 0x360c3df8509110a 0x170443c8127112e 0x1dcc3f5851b1146 0x1d42ac805b0f66))) (q (q (w 0x16c4a287be80b7 0x1d62ac89ba80b7 0x2960b3816905e5 0x49e33b82fd0b6d) (w 0x5a602b87130aad 0x16ba17ecd0500cd 0xb6452642dd85ba 0x178461244238cc2)) (q (w 0x155e25a89fc8a13 0x1a8e33c8911121d 0x9ce13b82730455 0x1fd2361c64509d1) (w 0x312236ac823064e 0x2b0c42b4713968a 0x16b435a85aa8e63 0x1efe67e84f88d6b)))) (q (q (q (w 0x14bc67c836f07c9 0x321c2ec846f0fc3 0x243e326868513a6 0xe4248ec6150af2) (w 0xaac2e082f10452 0x176448e83cf1722 0x1a140a38a4b190e 0x16c30a8579072e)) (q (w 0x354c1248c52828f 0x1df2114c05b0c2a 0x94465e839188de 0x25841be83e30bae) (w 0x18c03081431b12 0x8a602d86150452 0x152469c87db0f0d 0x1f823c3c4cb171a))) (q (q (w 0x14ba3edc6830c9a 0x1f866da80150b06 0x10a48ec64d1079 0x3424136846f0fc2) (w 0xaec52585d90bae 0x354c30a85e503d2 0x1f8602d85c10087 0x2d407289af10bd)) (q (w 0x346403e852f0ab2 0x14ba4b1c06104a6 0x25ae157858319f2 0x25ac3be80d112c5) (w 0x18c0308bc90bb2 0x16c30a82290fc2 0xf642c186848453 0x18c45d84c88fc3)))))) (q (q (q (q (q (w 0x170415f863f0086 0x51c02d86150452 0x1a0c15380168087 0x2de20a3c52f0b06) (w 0x258e6c482298d06 0x33f24b5c0d71949 0xe4668180d10722 0x58c11185d3028d)) (q (w 0x79417b805919fa 0xe4400f84430c3e 0x258c6d3866106f6 0x18c431985e10b82) (w 0x10c2fa85f714fa 0x16602d83ab0c2a 0x58c5a886830a5d 0xf5c62c4147996e))) (q (q (w 0x2542ef846d002e 0x1f840a38c3b03d6 0x59c17940958c2a 0xe8404a833b11f2) (w 0x29f42fb85f500b2 0x10e02d80430c66 0x19c06f84111929 0x1946a940598c2a)) (q (w 0x1e402d8059012b 0x10c03c85c11ac6 0x15e44b5851880b3 0x1704299852d02ca) (w 0x3746b184f516ea 0x16c021805914fa 0x16666682288087 0x16042c18bc30429)))) (q (q (q (w 0x16c30a80590d0a 0x15e459485d680b3 0xf3c31f86850b02 0x16c30a8059057e) (w 0x11bc10140598b82 0x80e23787da828f 0x18542bc8397121d 0x119c101422980b6)) (q (w 0x1a144e985d9190e 0x18c6a942038c2a 0x18fc19884c90486 0x51c3be8015056a) (w 0x80c2c08583055e 0x16c30a85c10452 0x1de41c08b4e8407 0xf5c45e85d913aa))) (q (q (w 0x193434287c90772 0x18543f08579120a 0x274c5258b288453 0x252121c6150d0a) (w 0x1604264409580c6 0x30e411442438486 0xafc31f80950486 0x18542e080590406)) (q (w 0x13e202cc04300b6 0x328404ac52f1932 0x8a6297813d0407 0x90e4258cbf0cc1) (w 0x17cc2f0804310d2 0x2abc03e433180b2 0x31c4237821507c2 0x2de445d85330b06))))) (q (q (q (q (w 0x50c02d86150bee 0xcc602c8a7d0662 0x275445e8bcb0ef1 0x1f8434283d71176) (w 0x27545e587828723 0x10461a384008757 0x13d428c85c10356 0xeac3bc461f96a2)) (q (w 0x14cc2e982a68757 0xffc1a881610446 0x3c435a422387f6 0x220c4198847135e) (w 0x88c1bd86610f5e 0xf5c30f864d1a2e 0xe442ac85810756 0x16c3f081510bc2))) (q (q (w 0xd460d785a28447 0xf3c6ce43918af2 0x17d419883910446 0x18cc31885f314fa) (w 0x16c30a804300b2 0x16632688468087 0x21a4111cd610485 0x217c3ea88628663)) (q (w 0x18ce66b82c10723 0x16ec1478d131185 0x24d421285e70ac6 0x21dc6d38cf7087a) (w 0x26043f387af0ede 0x1f6e44184cb11d6 0x132c32382cb00b1 0xcc245dc8591106)))) (q (q (q (w 0x360c64a48bd992a 0x21a40218223121f 0x88c31988688447 0x34c434242238086) (w 0x13e464c818d0306 0x15e4297852d16ea 0x31da319c05b0446 0x19343e4864719b2)) (q (w 0x265c5d4897a92c7 0x25ae0c68c9910ca 0x145c0b081a719bd 0x187430d8cdd0b46) (w 0x258c4b586850c56 0x10c11185790c66 0x88c2bc852f00b6 0x11ca111c86900b6))) (q (q (w 0xf94342463398c6 0x258e04180850c36 0x5400c89350e59 0x25ae301861d002e) (w 0x26164268c7712a5 0x274e4368ac3104d 0x3c32687c91711 0x88e02d82230e3a)) (q (w 0x27ee432895110d1 0x1f4251cc9511829 0xb0444d47d18f96 0x16ec1818646949b) (w 0x1b4c4a785ba8607 0x98c3e986a1087a 0x25dc015842502be 0x2a2c4bd89970caa))))))))) (q (q (q (q (q (q (q (q (w 0x1f6e3ed88948cab 0x195651c89290caa 0x172c0de828b0fa1 0xd543ec852d08a6) (w 0x265c131815f0bc6 0xac241895112f6 0x21a43e8ca8b12a2 0x16ec26b8a1294b7)) (q (w 0x10f45958b6512a6 0x1d9c44888731086 0x345c44d882f0f4e 0x2a4e21485ba9427) (w 0x172a573c1dd0f75 0x8dc1d885c90946 0x57c131837112be 0x265c015848306f6))) (q (q (w 0x2544545897b0bc6 0x128e3e88222846f 0x10c3e8c86510d2 0x19345094aef8e3a) (w 0x8541f082369427 0x345c2c185810a36 0x156450988690ab2 0x1c74111804315de)) (q (w 0x15e43e84aef80b6 0x16c38e804315de 0x219425187da8fa3 0x2dca251c7d10086) (w 0x10f421289f70b1a 0x224443f88731366 0x88c1ce84a28b1b 0x108434d81688947)))) (q (q (q (w 0x77c5b98d131296 0x236c21284cb087a 0x1f7c3b3887f10e6 0x98c3ae4421905e) (w 0x265c477842502be 0x1a6e4bb8a8b12f6 0x132c2f38d1302d1 0x5a66d38427084a)) (q (w 0x1a6c3b787e71106 0x10841ce885d1472 0x170410884a30b16 0x1f4411180430a36) (w 0xe741c888688843 0x1f44210857910ca 0xe4602d82230086 0x1ac2210c04310c9))) (q (q (w 0x243c1c8442781e6 0xb3416784268947 0xdbc0f48286884f 0x1224342839900ce) (w 0x6cc2d186310c56 0x14b40a481430b82 0x128c2bc852f1a86 0xa1e1c8822300b6)) (q (w 0x1084111839d14b5 0x322465e8dae86df 0x254411b83e1199e 0x21a42c185810a36) (w 0x10841b785591a2e 0x16c111839d050e 0x98c0af8be286df 0x22c3e744a38906))))) (q (q (q (q (w 0x2a2c5f984a28117 0x128e4bd85e3132e 0x1dbc441816910ed 0x146c51c808b0946) (w 0xe7414382d506aa 0xdbc2c582230722 0xc9c07a41698842 0x184c31681fd00de)) (q (w 0x1b2437088c10ab2 0x135c04a86bd0e46 0x1a54352895f09aa 0xb1459586470d1a) (w 0xa3c21e86710a36 0x1e9c3ef885514ea 0x284a037c89b0ece 0x1bc1e786850ab2))) (q (q (w 0x180c3f08c95105e 0x10f449a89770b76 0x22446c1889b10e6 0x16c0b4871d0086) (w 0x1a141e7809480df 0x2dd449a86030fc2 0x1bc2bc852d10e6 0x1be02d81690086)) (q (w 0x88e30187e10129 0x187c11342878fb2 0x16042c183ab07ae 0x178c4bd837b050e) (w 0x1c746c182bf00de 0x155a113c05b02d2 0x193434288470772 0x10e4423436f8ede)))) (q (q (q (w 0x28843bc80e5096a 0x13541b785590b02 0x181c2dd86470fc2 0x24d421e82c50c06) (w 0x1dbc42c88771066 0x1c74045806f044e 0x12d2113c05b02d2 0x15644238a2116ca)) (q (w 0x181c2dd86850c9a 0x21dc49a843d0c06 0x89c1e782370ede 0x146c6c1808b192a) (w 0x1bc02d81690e3a 0x2a8c08d84f8844f 0xadc30f83fb07fe 0x170208dc05b07ae))) (q (q (w 0x180c3424227844e 0x2fec423436f8fb2 0x24d21c8c64d0d0a 0x1c7414388770446) (w 0x186c4b5422380b6 0x524210c6850757 0x2dd41118439879e 0x89c2bc852f0a5a)) (q (w 0x1be037805b02d2 0x12d421485631441 0xb2c32384d509ae 0x89e18f8ac88447) (w 0x191c2f782d11541 0x132c32f841f1702 0x2934574885517d2 0x1d9c43f889b1122)))))) (q (q (q (q (q (w 0xfea251c7df0f4e 0xafc19d865507aa 0x204c113891c8aaf 0xe043c388290aae) (w 0x2fcc69c837b04c6 0x178c4cb895112f6 0x10c28d84a31176 0x2514037805b02d2)) (q (w 0x29dc49a44a382d2 0x43451c89291376 0xe4440e4557879e 0xb3405e439186de) (w 0x211c18f80f30f42 0x2b6c62688eb0c9a 0x225440e84cb135e 0x8dc3b787af1106))) (q (q (w 0x155c1c885591a2e 0x1bc021851b0b1a 0x5a402d84a3079e 0x18ca05ec169128a) (w 0x1f84342852d07ae 0x28c431584c7098a 0x2f403780430af2 0x21ca021c05b02d2)) (q (w 0x24d443a406f926a 0x219a05ec6850c06 0x63404a41698086 0x128e53e8a4a8723) (w 0x155e26b85630851 0x128c44c8ca1050d 0xf5c6518a110452 0x227c0b4805b07b2)))) (q (q (q (w 0x34246a942298086 0x16c15b861f14fa 0x25ec1bd811a850f 0x10c02d8a111b06) (w 0x2f450882871132 0x16c0b4889f0452 0x8a405e85790086 0x220208dc04300b6)) (q (w 0x211416582299326 0x215c02d811b0c9a 0x25d442b411b8086 0x1c74143c8810996) (w 0x46c02d864d108a 0xf3c05e411b8086 0x10c08d805b02d2 0x29f40a1837c817b))) (q (q (w 0x146c11b41699786 0xf8444f87e306fb 0x2f450881691132 0xe74021805b0236) (w 0x63464c40438236 0x275205ec52f09f2 0x19a08dc7830702 0x60c64c458d88be)) (q (w 0x60c0b08cde8bcf 0x18b629785a30c3f 0x1ea319cce104a5 0xf5c3424655919e) (w 0xcec64f469b8c3a 0x1c8e07989fc8d7b 0xeca3aec7c90c8d 0x14b21d9c8c704da))))) (q (q (q (q (w 0x265401047878966 0x6400b801517ea 0x1ebe1ec87a193aa 0x14b23e7c46d0f09) (w 0x7a469347d19322 0x1f6e2418d8a83d3 0x9dc487c16500cd 0x24a60418cb2923b)) (q (w 0xa1e32682871089 0x20c24c8c31d0615 0x131c5c849b3862e 0x2f605e868493ef) (w 0x2212508c6490085 0x21e2509c87f0c0a 0x20d251cc8730c0a 0x261c4214a5b92b6))) (q (q (w 0x28e4302843d1032 0x21cc3b0883a94ef 0x29dc49a8aa19022 0x33d44274a779a8e) (w 0x2b263258a769547 0x14344ab85e709e9 0x16fc56445e78a5e 0x31ba4abca110086)) (q (w 0x284c4c14a11884a 0x25ba564c87d110a 0x25be43c864b087a 0x16d43e1860f1185) (w 0x363421e803b130e 0x2b6c49b880a95b7 0x25dc5c08b3514d6 0x347c4204adb91de)))) (q (q (q (w 0x2b6e56d8ae9902e 0x278c41d4aef8b7e 0x214a02ecaef00ba 0x2bbe427884d17b2) (w 0x10c577864b00b9 0x2c0e265885e80bb 0x20f2587cc4105e1 0x10f45878813130e)) (q (w 0x2bc0c883fc9637 0x2c960d885130256 0x20ec07781f90fc9 0x2c9458d87f91022) (w 0x1ec419f8b910c96 0x6c428985a08fcb 0x1fec1c08ac6964f 0x2b1e40988290a56))) (q (q (w 0x2022594ca0d0fe1 0x132c594802d11ca 0x2c9c2df8ac7084a 0x2bc0c88d4491cb) (w 0x6c4289812b0b4a 0x2ca62df87b10696 0x2f0441489710ff5 0x264c4b8c813107a)) (q (w 0x23944e94b2f8b7e 0x10c1cb85bf0fca 0xcfc5c88b0e91cb 0x2d3c13e8822969f) (w 0x213c3c7884d163e 0x146c472874f0f8e 0x9f602183970b86 0x2c6c1d981ad0b41))))))) (q (q (q (q (q (q (w 0x1fda1d9c3450a26 0x25cc3f7402d805a 0x180c1d9802d1016 0x10f442f8b03126a) (w 0x174325827d10ba 0xece02185bf12ae 0x167a3c7cd1f1099 0x2cbc5b685130976)) (q (w 0x217c212864b0f92 0x9f41d9884b13a6 0x176021895700ba 0x179c2df864b15b5) (w 0x20da13ec04300ba 0x10f4406864b130e 0x9f602185bf04fa 0x213432589371075))) (q (q (w 0x1742f3827d10e2 0x1444094405d8086 0x271a094c0db068a 0x9f602e80430c96) (w 0x9f42f38afd1129 0x25bc021805d10b2 0x17602186490b7e 0x21e213ec4670a59)) (q (w 0x13c21d9c885084a 0xa8410745e78a1a 0x23965e588348f8f 0x255e18b83230fe5) (w 0x2bba4e9c00f00b9 0x26a256dccc902ee 0x2b6a57ec8791a6e 0x1db433349d393a6)))) (q (q (q (w 0x274e02e89d30cd6 0x209a56dc93510e1 0x16fc4e94b0397b2 0x283c02186490086) (w 0x319467b405d80ba 0x283e574887093a7 0x2102574c7c91325 0x225c40b88910ec2)) (q (w 0x21245ec883a9637 0x2d664ca8846965f 0x20e25b1c9a910f1 0x192c425886b126e) (w 0x191446982f296cf 0x32640c683fc91a7 0x3825b9c2f3023a 0x188a058c0b102c6))) (q (q (w 0x117c31c86430532 0x2e44233848d0912 0x14bc296851516e6 0x38602e833f0cb2) (w 0xa6644189cd109d 0x132432185cf0c81 0x2b2415f846708da 0x20a25bdc5491936)) (q (w 0x273457742998532 0x271c14c8afd1606 0xa645bd89c68533 0x174070864b0a5a) (w 0x27362f086388533 0x2db42d586030fd9 0x20b23f6c425126a 0xa6443e88531586))))) (q (q (q (q (w 0xa665b380e181c2 0xbcc17a8c931239 0x384431491d8162 0x1fda070c6490532) (w 0x1fda14cccbf129a 0xa6441c8b038632 0xa644ca88208533 0xa6632c85130f92)) (q (w 0x144c14c891d0a5d 0x38402e885f0cb2 0x247669b8c088533 0x2f0214cc64b0531) (w 0x3bc18781f111ea 0x1fec41e8aa30596 0x1674200430f809a 0x83c15182a10c82))) (q (q (w 0xafc11982350392 0x1f2413e87e48b3b 0x247453b830f1326 0x144c026859d0c92) (w 0xc3e02e80e10cb2 0x7b4201827914b1 0x8cc11a81c91536 0x192c18747e5857e)) (q (w 0x192c41b42998532 0x1fd463b884d174e 0x17432c85130532 0x1f244b840e181c2) (w 0xce419f83490696 0xb4405429990be 0x1f2416583431076 0xd143ae402d9326)))) (q (q (q (w 0x38414c84cb005a 0x2ba2016c64b1096 0xa640168339067e 0x144c24f402d81c2) (w 0x1743f6887681c3 0x6da016c02d1106 0x17720b6c16d030e 0xbe20dbcd0f0556)) (q (w 0xd3432c429983a2 0x144c1a286588557 0xaae28982aa861f 0x221443e89371079) (w 0x237e26b88de8673 0xb247ac7ed10b9 0x284c517402d87d2 0x28be04f823c923b))) (q (q (w 0x7fe30481ff0b6d 0x2fe220ac41517cd 0x11dc22c4a598306 0x26ae04289aa88b3) (w 0x35e2574c2d51939 0x15e41f4447788ee 0x259e192896696cf 0xda25b6c2c519fd)) (q (w 0x1fc69f43698572 0x2a3e0328a8e96f7 0x13a594cb2901c1 0xcf45b9404f8ce2) (w 0x1dd65f9877496e7 0x2ce225fcac1097d 0xe845464ac19582 0x2ce62c58688951b)))))) (q (q (q (q (q (w 0x108a2d9c60d0b65 0x31c27444238052 0x18363988880818f 0x2c3435a4731805a) (w 0x32e432587c8961b 0x5c0104b8985aa 0x6400b872c972b 0x645ca472d802a)) (q (w 0x192c19c4b95802a 0x216a19cc6491586 0xce43248aef95de 0x190450b863a8673) (w 0x161c0ca8a52942f 0x294e1a482bf14f2 0x1cd2205c40b0cb1 0x16fc3f2c3490fca))) (q (q (w 0x2ba563c04d158e 0x16fc20087b107a2 0x3840d8834b0a26 0x2e5444182b7158e) (w 0xadc1e88b50958f 0x4ac07c87c501c6 0x16fc3d880af025a 0x3840d8834b0a26)) (q (w 0x2e0c4c98ac6825b 0xce42bb857b05aa 0x19f2563c2c50e62 0x2214509864b1546) (w 0x2b1c5c189b11326 0xce42bc8559058a 0xce63068b890e62 0x132c306c9751071)))) (q (q (q (w 0x234a509c64b0e63 0x217a469c647136a 0x2a5442d49b59426 0x192c01685590c92) (w 0x16fc52949b5936a 0xb4411864902ee 0x156455186789427 0x19243258885005a)) (q (w 0x2b1e4ba88409547 0xdec4e384cb176a 0x6540c4864b07fa 0x2a8c492833f005a) (w 0x2a342518a768313 0xcfc52986590a2a 0x62401686490b0e 0x283c4ba8b2e8313))) (q (q (w 0x132c32481890b7e 0x1924577864b1546 0x62619c89b51426 0xa541074287850e) (w 0x219a19cc2350462 0x2b342b245158312 0x1eac3f1876b0cf2 0x26d62658b1f1126)) (q (w 0x22044da8945113d 0x228442b851518be 0x21220c4c189050e 0x278c41e428792ea) (w 0x2be28980ae8a2b 0x192c44285590a29 0x278c4dd883a8a2b 0x15e42ac84cb050e))))) (q (q (q (q (w 0x192c2bc8515005a 0x2fbc5844287805a 0xee43018aae8a2b 0x217a4dac6790cea) (w 0x243228ac8250a2a 0x11bc6134a0f963a 0xf841f182149427 0x160c509865494ef)) (q (w 0xf8c0a4818b0102 0x19560a1837887c7 0x306a546c43f0b69 0x2a8e6c081eb04ee) (w 0x119c05a81010a69 0xbb60a5839905da 0xfac25180631b11 0x19440c48b4d0032))) (q (q (w 0x314a577c46f0a2a 0x1df2584c619049e 0x1454584864b15de 0x2d23bec6510312) (w 0x233a07bc0cd01ee 0x4060a580b50202 0x40417783f516f1 0x348a080c14b01ee)) (q (w 0x31a457285f508ce 0x37c3be8cbd0202 0x1454584864b0686 0x302a080c6510312) (w 0x2342572cae508ce 0x2a8c07b8ae505da 0x4043be814b197a 0x19440c4864b1612)))) (q (q (q (w 0x25b41cc40f78a2a 0x185c00b814906ee 0x4061288b0918a6 0x1454080864901ed) (w 0x1a3a07bc6510312 0x319404842ed859e 0x152446940919146 0x2252048c4cb0122)) (q (w 0x24604888910bc6 0x218c048895510d1 0x145400780f70686 0x24607b86491592) (w 0x25523beccbb1145 0x1df458d896d9ac2 0x145400780f70c96 0x2212048c6490122))) (q (q (w 0x21f443f8649133a 0x274a048c0f70122 0x2fbc41340f78996 0x2bf228ac9bb165e) (w 0x3dc2a485150ac2 0x3de3258091128a 0x9440f185f7151d 0x233c611873d16f2)) (q (w 0x21020f1c5bf14a6 0x132c07b882d137a 0x347c43640f78c96 0x3dc0868813107a) (w 0x192c04886510312 0x2c3c43b40f78c92 0xbcc05b894512fe 0x360228ac33f071e)))))))) (q (q (q (q (q (q (w 0x14540c4473d950a 0x145607b80910ca2 0x7ac4388065169d 0x3dc544810103c6) (w 0x40632881890122 0x404448860515b5 0xdc2080c515112e 0x21f44428d81125e)) (q (w 0xe3c5448101021a 0x3dc04886510312 0x9ec1db40918c92 0x40613b81ee81ef) (w 0x78e407876110c9 0xce20f7c8db10ed 0x178c526433983da 0x20ba28ac6630cc2))) (q (q (w 0x1094633477d8bc6 0x20ea4bfc88310ee 0x274e51c88111382 0x8ca3abc75706ed) (w 0x230a529c2b5040e 0x2a163b387a70fbe 0x284e04080831425 0x524467818b00f5)) (q (w 0x5246b5418b9426 0x26616180989427 0x2c92547c04d0469 0x6c40574aa38696) (w 0x329c03e40af8696 0x906467824b0482 0x2b262d18d750a5d 0x2b9639689bb1729)))) (q (q (q (w 0x23d62df88f510bd 0x2bbe041818b0c45 0x1cb45ca8b930f05 0x15ec5724afd8982) (w 0x2d6a587c5590aee 0x7c00b8b1b8886 0x167a46cca4111b2 0x2f3a520cac90a26)) (q (w 0x284c10a4ac984f2 0x2445878a41098a 0x2abc3c4807c9427 0x3dc522820a961f) (w 0x19c158863b054e 0xe74120852f0286 0x24452084c70c96 0x20e46d581e2948b))) (q (q (w 0x291414b863b163b 0x284c47a864b10d6 0x7c239852c948b 0x21412082a70416) (w 0x131c64b8b0f0c96 0x2444678a410c6e 0x284c042844511ea 0x2c745ff420b948a)) (q (w 0x78a153c3db10d6 0xa9c31888390bb2 0x82c1ed829d10d6 0x78e50988f5148a) (w 0x93c2ec865514f9 0x15645098ce30417 0x93c51442a783c6 0xee447f886a8cab))))) (q (q (q (q (w 0x274a0f1c1e3054e 0x180c30c864b126a 0x78e50988f503c6 0x50c0a58d811a99) (w 0x2212153c37306e2 0x2bec3cbcceb0f2e 0x29042ac820b148b 0x2441538399098e)) (q (w 0x306c0308ac8854f 0x295c31d839912c2 0xdac24685309593 0x144c6ba436b8732) (w 0xdac3ab859f0b46 0xdac2ac879686d7 0xa9c5848bff1aba 0xe7450981e311ea))) (q (q (w 0x236c48e436b8122 0x258466881d113a6 0xdac26386310732 0xa5c14e8ac91612) (w 0x192c509839d054e 0xa9e04888f503c6 0x131c52085591489 0xa7c15283710732)) (q (w 0x284c0f182a70c32 0x1cd20f1c091073a 0x13214fc3490b3a 0xa9e2df87e50556) (w 0xdae2bb857b15f9 0x2bf42628dab0c71 0x2c6a0c5c36b0316 0x1804298cca708be)))) (q (q (q (w 0x13143208639057a 0x62c07f8a3515fa 0x384325836b119e 0x62e04882a7073a) (w 0x2ba1cbc3971b39 0x19a2cecb290af6 0x168c22181af0c4a 0x13144768079194e)) (q (w 0x19bc03285308887 0x2bf42218bab11b2 0xdac46780ff146a 0x62c32583970b3a) (w 0xe740f182a70f62 0x1e1c57e40ff8122 0x78c153836b15de 0x25c207fc09101fe))) (q (q (w 0x62e41e88290586 0xe5e6a38a111541 0x192c0c5897f0416 0x214040812d073a) (w 0x78c07f8091054e 0x82c30c83968417 0xa9c4bf864b0316 0x3fc0428081025a)) (q (w 0x3fe048839d03c6 0x1904096c3f30b45 0x110c105c4c50aee 0x62c1cb86171b56) (w 0x25fc2ce8afd06d6 0xf241e582a70f62 0x2441ce80ff079a 0x6c405840ff83c6)))))) (q (q (q (q (q (w 0x62e1c788b707fa 0x38455185bf0f61 0x36042df829e86d7 0xdac02680b106ee) (w 0xcfc179818b0792 0x78c07f8a89071e 0xa1c4c240ff8122 0x24407f802d0ab2)) (q (w 0x2462df82aa805b 0xb207fc39307f9 0x2c14439418b8c92 0xa1e0318a8283c7) (w 0x17620f1c99703c5 0x1e4214fc2490bee 0x2dd42ef436b9432 0x3bc0fc8990872f))) (q (q (w 0x160c00c43f38596 0x178c44f44438b02 0x132431e45319132 0x180660c84f08b3b) (w 0xed61fe83b50801 0x211a312cb9116e5 0x7c45b28313096a 0xf842da85bb0c0e)) (q (w 0x226c3bc843d1442 0x18c63b787e710ee 0x5c1258c8906e1 0x21cc68f88188497) (w 0xf7e1ef82370cdf 0x194143824b0672 0x9e431e424b9a2e 0xf7c3cbc2bb046a)))) (q (q (q (w 0x92c2648d1712d6 0x92e41c824b00ce 0x24d45b283af0b75 0x226c423843d1442) (w 0x33921d7c76f10ee 0x22c1d782370cde 0x47c125863087bf 0x1464090811701b2)) (q (w 0x146c64a84f909e2 0x15e42c185810ab2 0x193432480430e3a 0xf7c15a8c74822f) (w 0x156428d81170832 0x285c341864d0e3a 0x15e432480430cfe 0x8dc39741178b02))) (q (q (w 0x92e00b8779010e 0x45c15b8443002a 0x146c341867f142e 0x1c742bc85830b02) (w 0x285a08bc6490086 0x1df215ac61d056e 0xeba1efc8a705ca 0x1f9c2d781d11982)) (q (w 0xcc427a851918da 0x156445e84191a9e 0x45c38e86490af2 0xebe3268bf48663) (w 0x16d42dd86070446 0x10f43978051010e 0x1cb400b89d508ba 0xcc415a8443002a))))) (q (q (q (w 0x45c2bc85830b02 0xbe208bc6490086 0xac42ce422381b6 0xdc407b83b7050e) (w 0x2141f081430482 0x14bc64a80950c3a 0x14b40428a0b0102 0x1924021871d022e)) (q (w 0x31f207bc1170d36 0x9143cb83710202 0x117c25588b900ce 0x2d14090811f0496) (w 0x10c28d84f909e2 0x5246318143119e 0x1c7408b852d0a5e 0x57c51341018c92))) (w 0x25ec2f188dd0b96 0x22c3ed88ef1236 0x47e453886913f6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(6,15089733908562725355524),(7,2072757),(8,69825095778335),(9,68725584134173),(10,113261375897747),(11,113261375938718),(12,113262785314974),(16,954869784503271508),(17,328800160690020377),(18,145138219417609),(22,139654688628948),(23,50033483571225),(24,6510305350),(25,53332421304345),(26,106663500726279),(27,213310087954441),(29,7),(31,106663500726409),(32,58639912743720936706351157),(33,16644907227),(34,1076469725167837367),(37,11953868503918762827842),(38,1245321),(39,9150157052351189786665),(40,106663500726277),(43,15089778950057228369924),(44,140204644991030),(45,139654621634779),(46,128108004597946),(47,1076490618170753184),(51,13691617436),(55,15704375402),(56,7248076835),(57,14942214005766452543494),(58,14965973065),(59,14497259628),(60,129758010237125),(61,106663500832914),(62,106664373272722),(63,113812473921682),(67,106663500726289),(68,252231819259592726),(69,17),(70,23575750731575332442406918),(71,167129056133164),(72,136904298537113),(73,7822248249101296885912),(74,8191340774156578275486),(75,959366237774971033),(76,382838957366747161),(82,101167217778845),(87,75263934175138629668774024),(88,116558635663509),(89,10403119255),(92,113261375971486),(94,77077802650531223729373370),(95,270246767524782099),(99,414377900465627165),(100,10182836931263069331474),(101,10182981046451145187346),(111,1058448728917385385),(112,1121523865665151129),(113,954862087519248530),(122,10256813081834014621720),(123,9408893443064676917423),(126,86871620378770),(127,7527140881267735068832),(128,42373970158551997479747404485736431790),(129,45084205047831),(134,954869236425367636),(139,1148546562806997205),(141,62266542709692423493099581),(143,2810212431215460257330341266300857219174203426),(147,69826370805815),(148,75263491403740715653734536),(150,8302034746648737341617),(155,14351828114618972332050),(163,129758144454851),(169,842274297536159913),(180,1148547112294113455),(182,554655173086694864564186710164),(185,8523096095),(186,369325957850538004),(187,1144037462735388731),(191,571987942693027871),(196,1008926727282835576),(197,16711901396),(205,113262516822174),(207,1297054836638056472),(208,1297089471455674396),(209,369335856274112579),(217,864779649745649816),(218,1008894837821505688),(219,1062978718233215141),(226,10994736877532027912235),(227,53331615997977),(233,4899495958),(236,11419052099932818761528635998393322150007824056324),(237,188186834760201105790816354310),(240,8633913994991197044797),(241,1053911039529885732),(244,846777347407716521),(245,94569275629730),(246,98967590576290),(247,138546787295268),(249,8523620431),(255,7181099055),(256,10846928735012546469922),(257,999919528095203486),(260,95668787273890),(261,71939646569750963701686463),(262,100067236446375),(263,100067236438178),(266,113262583988382),(270,11215872622586547699720),(273,7859159753297432445081),(274,68726724861989),(275,66524413354025),(276,136353669906482),(283,7010604989866606018576),(286,737844302162181460226912567322),(287,562980743303954461),(289,864793395117138028),(291,9334921799391558107289),(299,869298094726308000),(302,562984042241605677),(308,1071986467646316715),(313,6973698017312745242760),(318,129207516225741),(321,571987942156083236),(322,499930348118155272),(324,10404369016175146000402),(332,846777897163325477),(335,130857655820461),(339,1121520015226863785),(341,1121523865664954521),(342,1053944575775580218),(343,1062978719373877406),(346,9408884435864549597359),(352,8634085149369223168093),(366,37386952531989),(374,119988322814695694584037380),(382,7527118359970660556956),(385,45084674809879),(386,1024045),(391,1121523865665052825),(412,574459795531544305827776315528),(423,614082641869839596455638401188),(424,1013431975909269661),(425,252231819058339862),(429,571989592027619350),(431,8388976681),(436,7121258459103539544200),(437,64079857656638373778096274),(439,9408839397118422524011),(446,8080529691026710683664),(454,307032101584110996091390001156),(456,67103463621890689568555163),(457,112163139592379),(459,130857655902378),(460,112162871140533),(461,102266125508775),(462,2072763),(465,37782363209585591232831524),(466,139101912703165),(468,927837191354384408),(469,17114718366),(470,918840439607828649),(471,1148531166355374134),(472,3187019),(473,139652204838981),(474,623980117481228583114309370012),(495,38883813550017270977149846671300378644),(497,9408897943914652590239),(499,1144019871287689398),(500,16980361435),(502,1144028117624897718),(504,8781713142959968870585),(505,32439284342809),(506,122608164495519),(517,1121523865060622389),(519,38882069049839374748392625251593453572),(520,7121298993149453271193),(522,119860593516741),(528,140202632265886),(529,2535568624824052212711670583435280),(531,21460462669716647208681476),(532,193138595433860469253046665220),(534,13691822274),(535,7121298999747462635680),(536,14295851156),(537,10182981076687983411221),(538,14462675234789779685392),(539,409619),(540,9408839397118624358555),(546,1687751),(548,1058468521871622306),(550,1947304462662167839341198769717254),(551,954852741670437013),(552,7527140879617729355936),(556,1486237360290619461),(558,1008919577906888800),(571,1486240109874995269),(572,423388398255448090),(575,3136315825087020687397),(589,101553347943871697564270624),(591,1121523865061171353),(593,129207314800796),(598,129757339050160),(602,23576488700422420093337604),(607,170157302256692429612278710131862196502532),(608,927837192025522216),(609,1513262256791076940),(625,46734814511125),(631,1135006073419169900),(635,193138594917351635189179219972),(637,1024077),(644,130304745865397),(645,69824491864095),(650,9298212978621949124668),(654,38386826277023841251713074),(661,954862088324022309),(664,1135043461243666541),(668,1703910586891928834940339568640004),(670,15121510078609214046209153087049875460),(683,1967628965249764999721982867144708),(690,21104029974469940420186047504741089284),(695,8523571279),(710,986402131472122012),(729,21104030009141027007087100420042047492),(732,140202632265766),(738,38387416644891793995292722),(742,99740438883837766401540138),(754,1071986469458256035),(755,136904298897604),(764,127961291594075644193300841144209903845382),(765,1351788),(768,9150593983987611508883),(773,117572721930475793989894150),(774,105565330751547),(783,927843789497966747),(786,65591752854972701036732569),(790,68010268694094299547517102),(793,631420754333616034977242505378),(810,1071985916682657967),(820,4611938249145994944537),(823,128654135607351),(835,8523702310),(836,1008898684031033397),(837,14499438098204019703812),(838,14499483139698522718212),(839,14647012050793696116740),(840,1040431),(841,14942159955973048942596),(842,14794631044877875544068),(843,15089787958356128956422),(845,140202632290479),(846,68726658138172),(847,869299194036461723),(848,14610163604140780027908),(849,1416248420433146577084610746442140546137980934),(850,14942204997467551956996),(851,116560447037494),(852,14351918195407746891782),(853,34088551882777),(854,14610172612439680614406),(855,3187007),(856,21460130551753330342887428),(857,7121298999747328417952),(858,32644133314793692962357254),(859,3219755),(860,3252501),(862,918840439003750548),(863,3252503),(864,1582161660512826952449269436645382),(865,50583239548948),(866,20770729053268071102268319071845089284),(871,3318049),(872,116560783286356),(873,3252517),(874,6862999526923884249145),(875,3252519),(876,112161730027669),(877,3219787),(878,51681945903129),(888,68724644552745),(889,3318091),(890,193137688850243785514731831302),(892,14497259541),(893,1058450378587496602),(895,64080189725060445274079378),(896,981891382267494490),(898,873800593164091450),(903,2859297),(904,1947341606001797778061369811271684),(905,8634062623128440471701),(906,873790697559441448),(907,51681945968671),(908,4563836963),(909,1013431976244813977),(910,16980336853),(912,3187055),(913,544969643463712799),(915,8670983147168147562657),(918,113261375897672),(919,1053948976305422442),(920,105565330776123),(921,7181082669),(922,136903694753961),(924,131405465313438),(925,7121298996997744017558),(926,1053941830285353125),(928,252231819259617302),(930,8523571262),(932,68725584338964),(934,68725584339004),(936,9408708772936610529430),(938,30789882634260),(939,103366643802266),(940,1148524568480202806),(942,102266796671058),(944,69826169462825),(946,5704704019),(948,9408713264989821378611),(950,9335119982516925874365),(952,1135013769598091388),(954,267418020511369698041284132870),(956,1135020367473262716),(957,873798394140835894),(958,1053941277240696884),(960,7248125993),(961,927840490963058740),(962,130857655943341),(963,131406539481295),(964,1058466322244468931),(965,100063678734341),(966,8670956121723434860696),(967,102258474147881),(968,828761848514101396),(970,9297996782744386895935),(972,562982392772861993),(974,373837805493084198),(975,869299194305052705),(976,7822347331042884829342),(978,128657827299455),(980,1071986469458288813),(982,981884784526180375),(983,631413500704911373657074745518),(984,1376393),(986,1135006073419169829),(988,9298023808193998979221),(990,1008926177526521949),(991,986405429940093114),(992,959372836119945369),(994,113261375897751),(995,105015575634082),(996,102266796671027),(998,8523702345),(999,1071985918628978861),(1000,8670983146620136554655),(1002,68726658179157),(1004,999919522189000811),(1005,761933),(1006,71939757250217604042588321),(1008,1148548761561604255),(1012,15034097867),(1014,15569952841),(1106,9335124487766290473153),(1108,972894630655205529),(1109,1071986469458452675),(1110,14462598659850004201478),(1111,1582191371073917402547305542893572),(1112,30789480030244),(1113,123159530176581),(1114,69826370822199),(1115,869299194237984922),(1116,1148538315395580050),(1117,1148556457673179260),(1119,1541626551262151142884897198227460),(1120,14351864145614343290884),(1121,1582216129875072045039775274549252),(1122,128651249950725),(1123,1071985916615409820),(1124,279253966913945641),(1125,279253966913945625),(1126,7248453699),(1127,122060489056403),(1128,986391685037809818),(1129,6789217039383320502354),(1130,139653010940079),(1131,16980222155),(1133,5704851492),(1134,68726859587658),(1135,1751945887061426180),(1136,139653681676340),(1137,562982392772861988),(1138,9371756706655000952891),(1139,6107602949),(1140,745551),(1141,671823),(1143,5),(1144,7382622281),(1145,68725987041340),(1147,9187523489935121498248),(1148,869298094323605664),(1149,69825498669118),(1150,1148524020402397338),(1151,14966317118),(1152,118761551667395),(1153,1013432526403297454),(1154,1148547662452744368),(1155,696325),(1156,869299194036560032),(1157,8523497551),(1158,8523620414),(1159,112162871017627),(1160,8523472958),(1161,9371950397727291392174),(1162,16980484252),(1163,14966317166),(1164,8523489359),(1167,1736709),(1168,117571172201285231145172996),(1169,8523595855),(1170,16980123829),(1171,986392784549527699),(1172,932350688801276086),(1173,4464494909193460293657),(1174,562984042241630234),(1175,12818833505),(1176,869297544769216676),(1177,869299193835233440),(1178,901193),(1179,69825498406967),(1180,16040058974),(1181,72241877839983394625495176),(1182,869299194305118377),(1183,127557242020016),(1184,2693476858882863341588),(1185,2693463348083981230100),(1186,2072769),(1187,382836758209249316),(1188,2072781),(1189,7248453705),(1190,3136216739298148761625),(1191,10773146265616138952741),(1192,8389484636),(1193,6308905033),(1194,68726725288021),(1195,819738698890780713),(1196,6715425557287482589209),(1197,1053941277374930996),(1198,5503574038),(1199,14315015698961427202052),(1201,9408839390521487474870),(1202,14966841471),(1203,544964694721716244),(1204,864779649745617045),(1206,1053947874310365269),(1207,139654688211070),(1209,45084674809881),(1210,5503410231),(1211,8389238857),(1212,959370086870974617),(1213,8389484604),(1214,128657827389637),(1216,7181344845),(1217,8523726945),(1218,116560715563066),(1219,4698071081),(1220,14295400517),(1221,8523702342),(1222,2072685),(1223,6174711828),(1225,696370),(1226,5704736823),(1227,8389484580),(1228,5704826902),(1229,8523702366),(1230,8523702369),(1231,69825498619926),(1232,12818833518),(1233,12818833502),(1234,1957958),(1235,6174711876),(1236,50583239802953),(1237,932356736383549611),(1238,51682549882905),(1239,6308929558),(1240,16980467905),(1241,9150395774467387613225),(1242,1058448727709048926),(1243,9999974485),(1244,860289794953273506),(1245,6308929609),(1246,5503377461),(1247,7382425635),(1248,7382425641),(1249,1941572),(1250,130857655181387),(1251,1135023666813649020),(1252,7248191529),(1253,544968543952085028),(1254,130857454665837),(1255,15905824860),(1256,65289853400927223680278664),(1259,8707921659766498492578),(1260,10134208594),(1261,4685725226541284319257),(1262,1613932),(1263,959372836052836505),(1264,6510305302),(1265,69825297080375),(1266,6510305353),(1267,45084070862875),(1268,1957961),(1269,5503524886),(1270,50583642480713),(1271,6308978761),(1272,16040583295),(1273,745522),(1274,6107357237),(1275,1013424828077023413),(1276,50583239729172),(1278,544969643463712790),(1279,68725987065885),(1280,117111680155796),(1281,30240126869524),(1282,270248416993779748),(1283,6693457639697236299200673411006531),(1284,139104127262869),(1285,128656686538949),(1286,5503410229),(1287,69825498677279),(1290,103912238227541),(1291,1071984269697073328),(1293,283757564930498568),(1294,8523276319),(1295,51681744576537),(1296,6308831254),(1297,360328106927792153),(1298,571990141984759834),(1300,1071985916682657962),(1301,119860995194963),(1302,12684599404),(1303,6044420523312590522178867751460883),(1304,9150598492536115429569),(1305,123709957972128),(1307,123156108107928),(1308,139653681111112),(1309,9371630605862548611127),(1310,1058450378654703779),(1311,69826371133531),(1313,68726725288027),(1315,139104060186811),(1316,8670888555083097137327),(1317,129758144454863),(1318,9298212978621948969053),(1319,68726725288013),(1320,30240126844953),(1321,8560118013149727498376),(1322,108307264643142),(1323,130857454641328),(1324,119857573224594),(1325,1144042960293060660),(1326,981901275388715101),(1327,8523571270),(1328,3468240117675648557078),(1329,418867204697006109),(1330,562980743304069149),(1331,8389402701),(1332,4611938249146934468633),(1333,69825498406943),(1334,69825498374175),(1335,499930348655099951),(1336,129757943029936),(1337,68725651185693),(1338,68725986730013),(1339,1148531167563604155),(1340,127558315794608),(1341,7248257069),(1342,15906726044),(1343,7121289990348714778777),(1344,16980467900),(1346,579387977797812130688010534940),(1347,129207516225743),(1348,1121502422638174372),(1349,8389484612),(1350,901187),(1351,8560118009301034107032),(1352,1144042956669296749),(1353,193139804765580511097869434884),(1354,864793395251372126),(1355,1144019870682701883),(1356,8634085152667758051421),(1357,103915929772194),(1358,130857655943324),(1359,1071985916481134748),(1362,9371954915616207380573),(1363,4464440855001540362265),(1364,1053942376752324662),(1365,819747501359702073),(1366,959372835851509917),(1367,1071985916682657955),(1368,9150593986731625611357),(1369,279255616248537126),(1370,139653010899039),(1371,819754099503210553),(1372,864790095776915513),(1373,6107455538),(1374,5503410211),(1375,119860994990133),(1376,2576175533993503016814243766910980),(1377,5704736821),(1378,981883681323606068),(1379,1008906378532241467),(1381,50583239802957),(1382,53332018872397),(1383,136903828127798),(1384,1416267477408586064645015188729272055726391300),(1385,9187487407804271468585),(1386,30789882757165),(1387,269893900405549592242462785540),(1388,69825297080351),(1389,15033286752),(1390,21103076649220553042591711637287256068),(1391,1144034158428504126),(1392,307042076882410848209233641476),(1393,981897980142665818),(1394,954876382378442846),(1395,92362533806097),(1396,1116998272918429749),(1397,14647124667723489001476),(1398,14647124649581547143172),(1400,14351949740946371952644),(1401,557073),(1402,544967994061987881),(1403,69825498677327),(1404,16040845439),(1407,1582191373794184941605709058015236),(1408,817072465783354040429769687107),(1409,864774695164502069),(1410,59379332751396),(1411,68010047216058077268836488),(1413,563003285439995957),(1414,32644391713339657538371590),(1416,46734747705364),(1417,119855291031623),(1418,14499523693536048365572),(1419,1053965466630742112),(1420,12080611380),(1423,1040463),(1424,544968544220520489),(1425,65894316328748937045590171),(1427,1121520017173127321),(1429,8389042221),(1430,572010484292198432),(1432,139646433427510),(1433,170156637581812646928428209682656945815556),(1434,8389091373),(1435,4685972937716472815641),(1436,756674562896650293),(1437,118479416146543790858043398),(1438,6510313489),(1439,130857723322411),(1440,4686035994707587719221),(1441,846777897163497635),(1442,98966449619093),(1443,130857723322443),(1444,548914),(1445,8302007725050905723032),(1446,14698496159),(1448,869299193499590805),(1449,213307940339721),(1450,69822948245559),(1451,5503361059),(1452,1135007169977688123),(1454,8523571222),(1455,1121501864157159465),(1456,6308929606),(1457,1143983580759367762),(1458,6308831299),(1459,140204712927451),(1460,7859195713916340969522),(1461,68725584339012),(1462,562982392571445274),(1463,563016477834649641),(1464,8191340774156578226328),(1466,1663173),(1467,7382310947),(1468,1058467972921122988),(1469,7158192485145968394386),(1470,8523726939),(1471,68725181472797),(1472,68725986779165),(1474,1116998264529788969),(1475,85231742371733709818912786),(1477,104466155413658),(1478,671751),(1479,15906349181),(1480,112163139592373),(1483,8523702334),(1484,119859653369951),(1485,116559507513384),(1487,918840439003775129),(1488,1342130966160039973),(1489,123709555318944),(1490,56826302738952798155849876),(1491,45084876136473),(1494,959370087072440473),(1495,7969822194543677874326),(1496,14698537114),(1497,9371900852631214473310),(1498,68725986992188),(1499,1724175665335251888982071854546948),(1500,4464440851153048338457),(1501,8301904132363334844569),(1502,4899495972),(1503,8191228156125528604762),(1504,954863187835650087),(1506,562999986905301060),(1507,4464440851152175808532),(1509,68726724976693),(1512,8389304349),(1513,4464494904794943995929),(1514,869299194237984938),(1515,571989592027619353),(1517,1139516821349032106),(1518,122060489056415),(1519,140202430914719),(1520,140202632265903),(1521,188185324230183448801647394820),(1522,265743168031735830),(1524,8389304397),(1525,51682549882911),(1526,15906414786),(1528,8043739782374401204373),(1529,884741),(1530,927841590474686518),(1531,1541591888941272553707278082113540),(1533,16039469097),(1534,1144027566728003710),(1535,129756332286127),(1538,1071986469257093289),(1539,869298094457921684),(1542,68726725238869),(1543,139104060276929),(1544,123314012692423726500216864),(1545,101553347939360401355178006),(1547,1765455589385273416),(1551,837759151493054619),(1552,869298094726373530),(1553,129207516225731),(1556,8523333679),(1557,69824491544601),(1558,5503377443),(1559,68725181423645),(1560,69825297268767),(1561,69825095942217),(1562,8523571273),(1563,7121285486198660472982),(1564,2072811),(1566,101167217344573),(1567,101167217483883),(1569,59929893904416),(1570,6936804533563641110676),(1571,130857655902364),(1572,128657558904986),(1573,7121271975400449630368),(1574,7181033513),(1576,1135019818724311220),(1578,1071985918628692124),(1579,20771398409923192490702219710784651268),(1583,1144050659827318879),(1584,9371954912317672497220),(1585,986399931912011934),(1586,1144052858850607199),(1589,1117021358972141679),(1593,8523210790),(1595,116560715472954),(1596,869298094457921700),(1597,918840439138066596),(1601,64382827035356422594650261),(1602,120410080796831),(1603,129758144225455),(1605,842268249215500451),(1606,98967321239603),(1608,1613989),(1610,1117015867185987765),(1614,1116998272919437369),(1616,14899962053),(1617,1117005968963780728),(1618,846776247090618516),(1620,1135035757481656431),(1621,8781713152307831185584),(1622,9371765743541136859193),(1623,9297978767248043507774),(1624,8634076146023091626146),(1626,74960263815616336570581018),(1627,918840439003709588),(1629,9298212955529252167804),(1632,824258248618221716),(1633,837753097467387927),(1634,824258248953856148),(1635,138552693194835),(1637,8191340768108928786603),(1641,16912449607),(1642,1121502422705283220),(1643,128655746375772),(1645,16912449574),(1646,1148541614736212176),(1648,1148547661311778991),(1651,1008922873152905288),(1652,128655746392175),(1653,128655746392158),(1655,122608030015637),(1656,16912449646),(1660,589330793994154389098380648603),(1661,572023677089407017),(1664,131407344656581),(1670,819738703185780789),(1672,1116992771199557683),(1673,46734747664413),(1674,67706967197418980776419483),(1675,15033155601),(1677,116554541465682),(1678,100061867032630),(1679,4899397673),(1680,140203504943294),(1684,1008908579635978298),(1685,58640023550306512717234322),(1686,118761551274137),(1690,68010305542538203281981616),(1691,139652204838995),(1693,103366241058837),(1696,918840439406518426),(1697,123709353795737),(1699,139650191917182),(1700,193139804765517460703086247940),(1701,6863008542919232012345),(1703,1053962722549907605),(1704,986407079945781434),(1705,1148547112293990556),(1706,810731503931039785),(1707,2576059161281104684444008994357252),(1708,562984042241630250),(1709,138554169614460),(1712,128655746375789),(1713,117111143178397),(1714,7822239241349198676025),(1715,819754096348692537),(1716,175801389479963286017694367748),(1719,123709085286556),(1720,869298094726373546),(1721,15052921508301967499330),(1722,105563922063512),(1728,11476992165),(1734,8523210793),(1738,1747441190875791432),(1744,74961592156877316515283064),(1750,102815746965567),(1751,67707668191693884584075357),(1752,69825364303935),(1753,7600891823816879448222),(1756,8301904131263823216793),(1757,8301904131263286288537),(1758,116560312819764)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2449439 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96408f82bb0c81 0x12ac45c80670372 0x4041dc821508be 0x10c22983ab0c9a) (w 0x5240a188cf06aa 0x45c29680f70a5e 0x406324871d192a 0x2dd408083cf0841)) (q (w 0x45c297852d0292 0x90c32e83de8203 0x21a432687c919ae 0x325408084f9016e) (w 0x14b45ba86490e3a 0x4841da411f822e 0x13e4278813d168a 0x1a1430d861f012a))) (q (q (w 0xe440dcc71d0a5e 0x45c2978649192a 0x40408f8b750483 0x3de07b81170a5a) (w 0x219a080c11707d1 0x368208fc0f70c92 0x9161e786850c36 0x2f2a125c6490d36)) (q (w 0x340450584ab139a 0x10c44f852d0482 0x47c12588570d36 0x192407b81170202) (w 0x40607b86491062 0x122c27a86250a31 0x14b42978c951a9e 0x45c08f824b0202)))) (q (q (q (w 0x35d207bc64901ee 0x14bc66e85a30a1e 0x47e1f08be08203 0x131c262847318c6) (w 0x14bc0a4852d0202 0x1ba120c11701ee 0x2f43018cf111ba 0x90408084c51416)) (q (w 0x3dc296845307d2 0x82c505406f822e 0x2f629680bd0d0a 0x19c1ff839f0371) (w 0x131c317813d07b2 0x340430f862d012a 0x1a6c21c80bd0c36 0x14b429786490086))) (q (q (w 0x1be07b806f022e 0x2a4079849d1525 0x2d944a9844b0b6a 0x852054c43d1442) (w 0x180427c40bd82d2 0x406149863c81ef 0xabc10a80f700f9 0x1e2443482430bc2)) (q (w 0x160c64a80bd088a 0x16042bc86490e3a 0x193441c40bd80de 0x22c3a980a901ef) (w 0x2f420c855910ba 0x176c2478100817b 0xd9a080cb75085a 0x261c26041178512))))) (q (q (q (q (w 0x2fd439682bf087a 0x10c32682b5142e 0x15e42c185810c2a 0x2f603780bd0c92) (w 0x33e20dcc29f16f1 0x14bc233813d14fa 0x29da09ecc230a5a 0x6e41014241879e)) (q (w 0x1a1209ec615027a 0x4f2101c3d70c42 0x1642037c06f017a 0x53205ec48308fa) (w 0x4f6031846300f6 0x90e68689590fe1 0x8da125c6f905c9 0xf8443288691a2e))) (q (q (w 0x21f44dd887084b3 0x21fc11b8882850f 0x962144c51b0fa6 0x9661ce85590a36) (w 0xa4e4258a0d1049 0x964007885f0996 0x41c04642af80de 0x27fc4c782b182e2)) (q (w 0x218c45d85490b26 0x26bc220803d04fe 0x1564157885f16c2 0x1e7a12cc06f04b2) (w 0xabe330859506f6 0x23215ac87d1106 0x16544d680f30a96 0x225442384410b22)))) (q (q (q (w 0x109c32342bb8996 0x345c15d82af1082 0x241c4d78b8d16c2 0x178425d82b50996) (w 0x10c326863b0c82 0x15644a2861d056e 0x1bc12c83d704fe 0x178425d82ae84b3)) (q (w 0x962157c63b0c82 0x217a12cc06f0316 0xb344c942b580de 0x141407880f30d62) (w 0x31dc3a788370a06 0x5a468b827f0e62 0x1934037855904b2 0x183442542bb856a))) (q (q (w 0x1934198c85f0996 0xeae34787248723 0x156415b8043055d 0x220c43e83d70c42) (w 0x1bc12c82bb1362 0x21044ca8852855f 0xabc12c8169076f 0x10865ac885887bf)) (q (w 0x16442c984990561 0x263c5b089af171a 0xac62a484cb13fe 0x15641ef827f0842) (w 0x9640b482bb1362 0x966324864d055e 0x2b92157c0390d81 0x160412c855900de)))))) (q (q (q (q (q (w 0xaee1f482598b06 0xa221efc56317d5 0xaec1f0816900de 0x218c3ea88688513) (w 0x1a6c43282590d36 0xaec144816904b2 0xf8656388528513 0xa24037869b0721)) (q (w 0x308c03e428984b2 0x1086212887487d3 0xe601e80391331 0x1aa446080f112b9) (w 0x9561358254807b 0x1de2213c7870d09 0x50c2c6443997ba 0x218c4b688688887))) (q (q (w 0xd4a15ac2bb056a 0x257c347803d01e2 0x2fec342403d8d42 0xf3c41e810d1026) (w 0x1a1430d843881e3 0x10e61e7828904b2 0x1a1430d8bdd08b9 0x11f61e7828904b2)) (q (w 0x1f6433182db105d 0x1524265898f0c8e 0x50c39e86fe8917 0x122c1c788b706e2) (w 0xf3c342860300de 0x233c144843908fa 0x96415d82b501e2 0x24fc30f40f180de)))) (q (q (q (w 0x20a4296852f11f2 0x19845e582bf06f6 0x9642f182271026 0x20f4037884f0512) (w 0x174037888310fe 0x1f541db443984b2 0x210c1658854876f 0x83a1dbc647076e)) (q (w 0xedc4e3447d8392 0xad403784390996 0x3c632680f10576 0xad414482590489) (w 0x1bc078818901e2 0x28a41248b7881e3 0x62612c80f10c2a 0x332c2ef42458482))) (q (q (w 0x624340824508da 0x3c20c4c0f104b2 0xcc43d782591a42 0x193403781890512) (w 0x4e40de83668313 0x9645438188848b 0x4f423940f181e2 0x4f6297852d002a)) (q (w 0x1042078c64901e1 0x15e408f4189834a 0x2d9c078411f81e2 0x193403789c684b3) (w 0xdba144c11f04b2 0xa2408f833107ae 0x47e03780f10af2 0x15e408f869b10c9))))) (q (q (q (q (w 0x14ba08fc64d01e2 0x18e413a852d0886 0x1de4262861b0c82 0x3c42bc804317be) (w 0x1bc45d811f04b2 0x5c397425984b2 0x1632144c019002a 0x168c296852f02c2)) (q (w 0x186c31c864104ea 0x3c42bc8043098a 0x5c043837c82c3 0xf3c12c8019002a) (w 0x58408f8bdf042a 0x21941e7842682c3 0x3c42bc81610512 0x1f620b0cbdf023e))) (q (q (w 0x9d630180f10af2 0x15e400c80170279 0x9d43f0413d81e2 0x1bc326813d0662) (w 0x4f60b0811f04b2 0x784417894d1001 0x21fc15f89330312 0x193442182cb00de)) (q (w 0x3c40d483d910aa 0x270440c41898512 0x1f8430188430312 0x626144864d10ca) (w 0xc7c20082bf1031 0xf640d48189062a 0xa24326884310ca 0x58408f80f1027a)))) (q (q (q (w 0x1bc1c8413d84b2 0x82c342418982c2 0x4f402e81890c36 0x4f60b080f10af2) (w 0x2114165806f0451 0x328c5ef88570c9a 0x24a208fc13d023e 0x1a140b0805d0416)) (q (w 0x15e408f861b0c9a 0xf8c10a411f81e2 0x4e411e413d82d2 0x5a64e0881c82c3) (w 0x6262fb87a90c75 0x17841f485fb039d 0x14bc14e8c870282 0x1f446a9819b07ca))) (q (q (w 0x17430a86850312 0x19340788579027a 0xf3c3d0405d823e 0x80c30a8d210fc2) (w 0x3c42bc806f00ba 0x15e4543811f0c9a 0x176324811f01e2 0x21aa037c4211101)) (q (w 0xf1439140f180ba 0x21445e5882a823f 0x73e19f8aac827b 0x80e050815b117d) (w 0x82e25784b70b49 0x191c3508aeb0e21 0x25ec3ed82d90712 0x265c0eb873312a2))))))) (q (q (q (q (q (q (w 0x9661518a568453 0x9d65c88c4500cd 0x161a15ac36900cd 0xc4a15dc58500ba) (w 0x11942eb433187a6 0xdf64c18bfc86df 0x8cc11882b903d9 0x8c60c982ba83db)) (q (w 0x223444a85371105 0x1ee41b943918f7a 0x14fc42f43b79716 0x132c51543e390d2) (w 0xfa6212887687cb 0x2222208c74909d6 0x228a210c88d0bc6 0x330c18644279522))) (q (q (w 0x2aa442344399566 0x11ce54b884a8887 0x122e69b805d07c9 0x228a24cc4cb10f9) (w 0x143427a449d954a 0x13260c9812a895f 0x156c424805d107d 0x28432345798ac2)) (q (w 0x32416d86468143 0x121434a86bb0142 0x197c273826702b6 0x20fa050c4cd0e9a) (w 0x160e02e85818c9a 0x2bfa0a9c33b02a5 0x27f418384db09b2 0x228a2c2c2c30c8e)))) (q (q (q (w 0x8d22c6c8850a92 0x2bdc62b447d88fa 0xf0c4ff89550cc6 0x846d7867914da) (w 0x640438051006a 0x16762c58015002e 0xb843c18db305f1 0xdec05b84e303a2)) (q (w 0x109433184e709da 0x5c00c80211b5e 0x2de2170c58b002a 0x1c043c1870502a6) (w 0x15642ae8a751702 0x22b425f82150d1a 0xa2413385ed0d22 0x254432f866315ee))) (q (q (w 0x1c540438051006a 0x29b400b8019002a 0x22b4182868c82a7 0x29b40a9854d0a9e) (w 0x183c0438051006a 0x5c00c80150d22 0x290c4e2852282a7 0x180619f8658897f)) (q (w 0x492070c0e1168a 0x2fd230dc0d9035a 0x23da30fc64b1a3e 0x187c26046218b7e) (w 0x5c00a803f0c42 0x187e39680b90032 0x189626684251789 0x1e0a316cc3515c5))))) (q (q (q (q (w 0x852318c6470ed2 0x36c4355461f8c3e 0x1e0c5fa83a9143e 0x8cc19d8335068e) (w 0xfc05c805b057e 0x19c400c8017002a 0x18b4396843d0c3e 0x1da4323462d8e5a)) (q (w 0x2ff402e8ae309a6 0x6400b80150c5a 0x36ec17781228cbb 0xea2177c33b0362) (w 0xcec11582ef12e6 0x1cb421e865d0f06 0x5c00a803f057e 0x2e43a88bf50032))) (q (q (w 0x17457184d30f8a 0x1172177c62d17fa 0x17457182ef13ca 0x23f4382462d8e5a) (w 0x543b482cb0f06 0x164a32ec019002e 0x29d4340caf7011a 0x48a37cc55d0a76)) (q (w 0xdcc52c814f02c6 0xd1c37c8771072a 0x278c38280330752 0x34ac5fa82c302fe) (w 0x23ec33a83b90522 0xd43e2851b0aba 0x6400b8015007e 0xbbc22e862d17fa)))) (q (q (q (w 0x2e402181ec8067 0xcc380861f007e 0x541d483470f06 0x34aa0bfc0170032) (w 0x6400b8015125e 0xbbc22e862d17fa 0xe1c27d895e83db 0x29d435481d105c6)) (q (w 0x16c3bc860f045e 0xd405c82bf128a 0x276c043803f00a2 0x5400b80330e02) (w 0x2fd41618a6f0032 0x187c3168bfd03da 0xdf2019c2ef08ba 0xcc177845d0c5a))) (q (q (w 0x1dea019c78302fe 0x1e0c019831b03da 0x328c00c8017002a 0x277c17040338c3e) (w 0x24943bc82ef08ba 0x22d201fc0330e5a 0x1cb401f870502a6 0x1de40f68bf50422)) (q (w 0x6400b8033124a 0x11743168bfd002a 0x24dc5fa403f85de 0x11743168bfd03da) (w 0x6d4359415385de 0x19e42ce83b9155a 0x1de40f68bf50676 0x11743168bfd124a)))))) (q (q (q (q (q (w 0x1c141c7803f05de 0x5c00a803302a6 0x18b45fe85610032 0x2b8a019c2ef08ba) (w 0xcc10a403f8e8a 0x54e0eb8aec8067 0x5431889250429 0x19920bfc019002e)) (q (w 0x139c20f85a90406 0x7b629f874917d2 0x17432e838f1645 0xb2c38287690f06) (w 0x85400c8015002e 0x7540f68021075e 0x21c028803503a2 0x191c01984c106be))) (q (q (w 0x174571817f0ef2 0x75600c8017002a 0x129c20383ab0c25 0xb3c16688b10b76) (w 0x1d6418f81f91382 0xd40ea89970b5e 0x19c401984c100a2 0x328c0bf87790c8e)) (q (w 0x6400b80150c3e 0x5fe02e8ae309a6 0x28842dd817d09ed 0x13f46a441d5887a) (w 0x21c0288575163e 0x2ff400c8017002a 0x7b601984c102fe 0x21c02881d50e59)))) (q (q (q (w 0x130400c8017002a 0x7b449186790066 0x135c26a817f17fa 0x1cb420c802283ab) (w 0x15ac38081b9012a 0x184414486c10ab2 0x141c28585030c06 0x23ac21f8a8d1316)) (q (w 0xcc2608087006a 0x5400b817f17fa 0x260ea80090032 0x2ce40278b4103b1) (w 0x1443c1811b064a 0x13040bf8bfd010e 0x1c1430f8ca30066 0x8e00c8015002e))) (q (q (w 0x19e43a28559177d 0x2dec55683b9029a 0x6400b8015065e 0x1e0c1628022812b) (w 0x5fc5fe8705012a 0x5400b877b09ba 0x31cc35640238032 0xb1c164868f09ee)) (q (w 0x1e0c6158647012b 0xf2461b8b7b0752 0x1dec0048b1f0046 0x14401a87c50172) (w 0x6400b8015010e 0xcc260817f17fa 0x12942de400983aa 0x191a011c9230c1e))))) (q (q (q (q (w 0x10fc2dd414d83aa 0x2401984c103f2 0xf14075830c83ab 0xea40ea868f0d5a) (w 0x1e0c382861113be 0xb2c16782cd1382 0x7e4011814d0586 0x14401a8009063e)) (q (w 0x6400b8015010e 0xcc260817f17fa 0x19da004c61f1946 0x46c0278b410d46) (w 0x5404380350e0a 0x13041928019002e 0x328c3c18c2f0066 0x36345fe40238c3e))) (q (q (w 0x3ae01984c102fe 0xf1c37b857300e5 0x5c00a8087006a 0xd60c083550032) (w 0x2ff433980eb1382 0x3ae01984c102fe 0x844d783011325 0x5c00c80150012)) (q (w 0x35a45b0411b81d6 0x259c4d784cb02ea 0x1e0c1d48d55018a 0x46c3bd8b7b186e) (w 0xee407586750c22 0x21c02887c50172 0xcc260817f17fa 0x24010861f1946)))) (q (q (q (w 0x14600b8019002a 0x156414f8b79007d 0x2e5c30182890cf2 0x5fc5fe80510cee) (w 0x6245cf836a807f 0x1d14380805b04fa 0x2e5c30185590512 0xcbc1dc86770cf2)) (q (w 0x8c67d877b16f6 0x24010803f0e0a 0x328c00c8017002a 0x2ff401984c10c3e) (w 0x2e5c5fe400982fe 0x26c4144804f02fe 0x24943c1817f17fa 0x6400b80090ee2))) (q (q (w 0x187c01984c1002a 0x19d401a8b968043 0xa243b08605189a 0xcc260817f17fa) (w 0x5400b80210e0a 0xe5454040238032 0x243b880210e0a 0x8c00b8019002a)) (q (w 0x56024844c8013 0x85200bc0bd09cd 0x99c1c640198012 0x8617382e302b6) (w 0x13d2011c5e90cbd 0x124c36c403381ba 0x13c201ac4f109ea 0x26441c403f8926)))))))) (q (q (q (q (q (q (q (w 0x1462668c32809f 0x19e202dc3471211 0x13aa043c6750522 0x2663458b15080e) (w 0x2e6435805d10c1 0x1d54171815b0a71 0x19a05ec1d7000e 0xe941fe40eb81ba)) (q (w 0x53628b85a08237 0x192c026847d0465 0xffa0bac5bf0a22 0x18e20bfc393079a) (w 0x2daa0eac5f5098e 0x175a0ecc8850766 0xecc63041ed8912 0x1fc03e80188407))) (q (q (w 0x2ab45c882fc80fb 0x3bc5ae407f8676 0x1ee03d807c842b 0x212203ec4d312e9) (w 0x222a13ec8070642 0x62144c8a116ba 0x26e414e8291879a 0xb861e68370853b)) (q (w 0x7aa171c6611119 0x118400c42e784f2 0xf641eb800885df 0x21044f188528013) (w 0x18441df867685fb 0xdae12883768603 0x198c34885ef1665 0x6d21bec4fb0cc2)))) (q (q (q (w 0xe4c1b941b5814a 0x34e069807a871b 0xfaa1d4c3e51379 0xeae1bb8371031a) (w 0x223a1d7c9e5111d 0xf6c37d43bf8a6e 0x11f60ca801888bb 0x17642ef848d08e1)) (q (w 0x176425985dc88e3 0x223451f88948913 0x17c1bd86611146 0x65430185e1190a) (w 0x27c4435448d830e 0xddc1f344a587a6 0xdda260c4030967 0x640c685cf091a))) (q (q (w 0x18642e886150c2e 0x239442d44fd8be6 0x23e4464881e8a73 0xf9c42d82cb0a72) (w 0x2124260831509fa 0x17442f083b913e2 0x12940c3818d0c52 0x186430b8019091a)) (q (w 0x130630a85f30b9e 0xddc1f388f902d1 0xd1c6574169908e 0xee441989c9103a) (w 0x5a425981870806 0x61c24684a50982 0x173c30a8019031a 0x18642e886170c52))))) (q (q (q (q (w 0x5a62f985e10c06 0x63630b86190031 0xf9e19383191661 0x62205c50d0815) (w 0x1ea246c57d0afe 0x17441a40d181a2 0x16ea252cac50ac2 0x312a259c6470386)) (q (w 0x252408d44c1856e 0x203208dc1b107a6 0x25941fe8395141a 0x143c2be8b9b103e) (w 0x6426285a70b46 0x46e0d884c10236 0x21c23d81790d89 0x148c331865f0e8a))) (q (q (w 0x205440f853f0a4a 0x15dc2be8b9b1026 0x169c2d1850f0ab2 0x6c43a187bb098a) (w 0x6c45d7447b903a 0x38c00d820889fb 0x143c3d8812302d6 0x3ec1fe831309fa)) (q (w 0x46c23d801907a6 0x1fbc0d884c11012 0xc6c55c8ab7062a 0x102071c809064e) (w 0x2062020ca3d028e 0xdb42ed811b8bc6 0x14cc5a68587096e 0x11ee2f0805d0a5a)))) (q (q (q (w 0x198423d84670235 0xdec1c98395103a 0x17455c8177101a 0x8dc40c447b81c6) (w 0x1eec48a8a7d103a 0x266c40f42378792 0x8dc020881900ba 0x146c23d8c210286)) (q (w 0x5dc40683c90ac2 0x207c55b8ab91012 0x106071881700ba 0x249c189829b0411) (w 0xf24020801b01f2 0xc5402e8177101a 0xc9c3f78ab9156e 0x207a020c0e31012))) (q (q (w 0xc4c32680e516ba 0x8de40a820901f3 0x8da14dc29b01f1 0x2adc1e48041062a) (w 0x73407c42379572 0x10440a829b046e 0xc5455b8ab90792 0xdec097837481f3)) (q (w 0x207429d86630a4a 0x156c26980f917b6 0x205c55c8ab70792 0x106020881501c6) (w 0x104406864d02ed 0x1002020c0e3156e 0x11da071c2b707ae 0x1b8437980730ae2)))))) (q (q (q (q (q (w 0x18ea039c4a10476 0x26b207cc2a3052a 0x1fc441588210ad6 0x25d441e41cd906a) (w 0x8ee1f28646846f 0xbd214acb631109 0x33a433e41b7836e 0x351c14dc649156a)) (q (w 0x2d605a807a86eb 0x1345f6801f0671 0x13d427c86570a22 0x73402787f68673) (w 0xe9c1bd885f07ca 0x282419c802d122a 0x3c32585ff0cd6 0xa52027c6670c92))) (q (q (w 0xa6c68d8287077e 0x11cc02782ab156a 0xb41f28915074e 0x17fc3358a090672) (w 0xe74324800f0c96 0x14aa016c6670be6 0x13e42e85ad0fda 0x1c7427a850d06e9)) (q (w 0x19243258473009e 0x3c1ce85f30bc2 0x24543358a09074e 0x62a016c02d0cce) (w 0x134c41f404f8e3a 0x205468f883e839b 0x13c14ac4d310de 0xb6325802d0b7e)))) (q (q (q (w 0x191a027c90d110d 0x3c1ce87c9005a 0x20542b5881e805b 0xb6325802c8537) (w 0xde2155cb031049 0xa8410643398276 0x12bc38985e6841b 0xdd62bc88408543)) (q (w 0x2102155c2ab1071 0x285a1dfc7ff0632 0x1cd415f8175010a 0x225a23bc5bf0692) (w 0xd0c150447b962e 0x143432c818b069a 0xff2150c5bf0316 0x3945ae434d879e))) (q (q (w 0x4ce09988c28943 0x4a227ec0db1981 0x132459341298f62 0x2be1a581b1015e) (w 0xd2e0ab815f0b25 0x16aa158c0870561 0x116a264c65f09be 0x242a23cc52908f2)) (q (w 0x268c1bc44df8996 0x50403d45298ba6 0x14e62c688968283 0x14144a980ef0ff1) (w 0x3cc4d745799a3a 0x1d3440240f38ada 0x3f22c3c7fb0ffa 0x6c0a740fd8036))))) (q (q (q (q (w 0x7600e814e8037 0x1ea04dc09b00f5 0x33403d414b8296 0x33e067807a819b) (w 0x1ea0a2c14500f5 0x35403d413f827e 0x35630c810080f7 0x168a080c31b0b09)) (q (w 0x60465a414f8352 0x19144a3458582f6 0x28605087488b3b 0x355a2e8c173033d) (w 0x1f6c56545e989f6 0x6c419b84008be7 0x75c2ce8b568bff 0x216c028884c8b3b))) (q (q (w 0x213c0c5864910a2 0x11dc4c3880c8c0b 0x192c41b8605152a 0x180c2b0843d0b16) (w 0x212a30fc85b126a 0x187c42646298e6a 0x192c3c788368c3f 0x214c2868629101a)) (q (w 0x2ba302c6050c3e 0x187e28687350f62 0x127a302c6490c09 0x5f433c449f8a22) (w 0x18b60d8805a8c53 0x23c2318c2d90cc1 0x15bc1be46578c1e 0x1976246868486fb)))) (q (q (q (w 0xfec0d782bd00cd 0x110a33ecb9107fa 0x1b0629886a38c96 0x20744028329063a) (w 0x1bce2f188008d8b 0x2aa437bc64b0a61 0x46c379831d0652 0x84c46d46c58d8a)) (q (w 0x16ba109c87719b6 0x13f406d81d11312 0x207410988830df3 0xf4c00c46fb8d8a) (w 0x84c44143d187a2 0x110c18f85310252 0x84e40e86c50df6 0xc5e18b83250d81))) (q (q (w 0x84e40e82131066 0x21fa360c5e310e5 0xc5c3be46fb8bc6 0x26a218bc2130236) (w 0x108429f818b07ca 0x192c09486fb0316 0xc5c10986c50d82 0x1c062ba8c308dff)) (q (w 0x178c2f787df0bd1 0x137e26f87010e0b 0x247c26588d30aa6 0x109c37c86fb0072) (w 0x178c44846f98c9a 0x1b1418a86f88e27 0x1bfc298831f0886 0x84e18b82130236))))))) (q (q (q (q (q (q (w 0xc5e2f185ef1509 0x1b02050c53f0141 0x29c431146f99a3e 0xa8423b46238c76) (w 0x56408a46ff8316 0x198c0ac89428e2b 0x1082060c3890182 0x131c0bf471d8ad6)) (q (w 0x18ea317c1a90c5e 0x1082391c61d0b82 0x1c96360865b0c4a 0xe40a884cb09bd) (w 0x23142d184c700ce 0x1c9402e865b084e 0x17fc45a84428073 0x114430182a5055a))) (q (q (w 0x19415e86230c76 0x17421380430072 0x19442f0865b0e4a 0x24e431d40398362) (w 0x15dc2138019056e 0x196c02e80430af6 0x1c942ac86510bc2 0x268c02d40398072)) (q (w 0x196c21381b10ab2 0x640c9861a89bf 0x18ec15e82b700ce 0x131c26285c10f62) (w 0x19d430185a70a1e 0x194432d842709be 0x156401c86fb0a1e 0x1c8a26fc5e10362)))) (q (q (q (w 0x123415b83d700b6 0x6c432885e109be 0xe601c86fb0e36 0x4041bd88f90ef9) (w 0xf442b8844306fa 0x13143d387df0842 0x301431f85e30086 0x19e433b89110c06)) (q (w 0x1bcc32888c50bc2 0xafc32d84270072 0x57420741018772 0x272c17285c504ca) (w 0xab41de8b410cc6 0x23142f684c70726 0x2f4c32d84270b16 0xe4379837b0586))) (q (q (w 0x1df422185a3081f 0x10044998315066a 0xafc32d810107fe 0x10c5be84208203) (w 0x178431f86430c06 0xafc32d84270ca2 0x17162a28a7289bf 0x186e32d8c35084d)) (q (w 0x74419a89cb0885 0x178407c822f0466 0x186c21040f9857e 0x196c32880f90086) (w 0xcd408f844281f3 0xdec1c483fb0e0a 0x1df401d8b1f01f2 0xeb4360804d0032))))) (q (q (q (q (w 0x231426f84c7098a 0xafc32d84270072 0xdf207cc1010352 0x15c41e5836903c2) (w 0x108403380190336 0x18fc02184c7098a 0x2e5c30187df180a 0x13401d86770cf2)) (q (w 0xe432888c50bc2 0xee415f865b084e 0x4040d481af01f2 0x1df4197867c81f3) (w 0x60422183170182 0xa9433a86771382 0x188c263860304fe 0x17b42f086430c76))) (q (q (w 0x1bcc32d8427163e 0x16a451140c18072 0x27a431c41018976 0x3041548aa70202) (w 0x1bcc32885e10b82 0x1b04060c11b0072 0x193422140f981f2 0x84c024821b03f2)) (q (w 0x3e415482bf0236 0x196c01c86f30d82 0x244f486848073 0x3e43608039120a) (w 0x27bc21040398bc2 0x3e62ac865b00ba 0xc5419a840f0885 0xeb41ff84010efa)))) (q (q (q (w 0x178431f84c70b36 0xee433a86030182 0x196c07c84270cf2 0xafc01c85590d82) (w 0xe436080f90182 0x257c1ae81368073 0x191c2928171014e 0x14141a58593167a)) (q (w 0x14ec331826709a6 0x17421080a78ab6 0x23142f6865b0183 0x164207cc0390e26) (w 0x16d402e84a91532 0x195c21d84bd084e 0x452080c7130cb6 0x19dc22386f50642))) (q (q (w 0x250208fc03b0b6a 0x18f415f811b0426 0x56c25d811f0c06 0x6745c086630b2e) (w 0x108438280430a9e 0x23142f0855d0ace 0x4043ef803b0ca2 0x3e421386910bc6)) (q (w 0x196c01c87130d82 0x19e438b8704823f 0x3e4213811f13fe 0xec46285e30202) (w 0x196c01c87130d82 0x47e38b86788203 0xec46287050d82 0xe438989ff084e)))))) (q (q (q (q (q (w 0x1b0421386570cb6 0x1b0207cc0f90cb6 0x27e437d4137926a 0x1df4156815b13be) (w 0x153c53a8b810cc6 0x109c3488567062e 0xe438986c10bda 0x12a408086f30cb6)) (q (w 0x1c4c06080f9026e 0x23142f6865b0072 0xe432485308073 0x158421340c18cb6) (w 0x46a07cc65b0182 0x40622187350df2 0x3e4389864b0a1a 0x3e632d80390a62))) (q (q (w 0x109c07c818b0e39 0x196c01c85310182 0x14fc4d486c08183 0x14c40c58421099a) (w 0x3e637d865b0072 0x4de266853f11a5 0x67632d80390ded 0x3040ce8a1f0885)) (q (w 0x22a20cec65b087a 0x108424f851100f2 0x254c0ce84d30de6 0x14c407c80c10bc2) (w 0x4a20cec65b0072 0x786325849f0b7e 0x4020cec19d0d81 0x196c01c85310c96)))) (q (q (q (w 0x46c0f886208203 0x6743be8d1f14a2 0x404288804d0de6 0x196c01c853101f2) (w 0xe429886a30d82 0x179a01ccd610cb6 0xccc5d640f980f2 0x16ec14785b48203)) (q (w 0x6762a786628237 0x141210dc5ed014d 0x8ce269856d01da 0x20ec32487cd1091) (w 0x143432c427f9086 0xa9653685b2851f 0x255c3f8831d1041 0xc5e4ba883a855b))) (q (q (w 0x19c2cf848f09e1 0xd7621e885c8697 0xda60658007145d 0x2e62ad85610171) (w 0x621bec14911a1 0x1d5c29785330962 0x34405a437d86fa 0x10ee06c84f2881f)) (q (w 0x110e430853b10d1 0x111e07680e9115d 0x1622247cab512a5 0x19ea042c0850102) (w 0xf6c00c447388e6 0x5fa1edc37107ba 0x131c5a5417f8352 0xebe0c583ae897b))))) (q (q (q (q (w 0x137e0ab815b0229 0x127624e86631145 0x14b22b8c48b0c8d 0xc2a2cbcb4d0576) (w 0xb6c36140e781ce 0x212418f881e85b7 0x114622880188b37 0x2bca2d9c1f10111)) (q (w 0x2b0c3e984f90832 0x33c102822c8c37 0x8f2067c1470086 0x1f5c2908aeb0dbe) (w 0xe432382bf019e 0x2f2c331897b0bc2 0x2b0c3e987770e6e 0xc545b787bb0ca2))) (q (q (w 0x14c17481d703a2 0x1edc3e5831b0f86 0x186c05b82e5064e 0x1eda029c381058a) (w 0x1f0c30f80cf8632 0x1444067461b8c96 0x1a2432587350f86 0x33e32487eb0c36)) (q (w 0xd2415f8511151d 0x2b9c30dc7350b7e 0x1f8c06788e303a2 0x1f2c56187d300a6) (w 0x33e2e1803880a7 0x202a311c18b157d 0x192c31ec8390c36 0x4bc297855913c6)))) (q (q (q (w 0x75c35286e1047a 0xb140e8802903ba 0x170c2438a7500a6 0xe0433186231656) (w 0x94c1cb46439796 0x14cc5a684b7183e 0x328403180650b2e 0x1e42168b7501aa)) (q (w 0x190c17480b709f2 0x188c1628355028e 0x2f2c01c83810bc2 0xda418c8ace80f3) (w 0xe041628a0505d2 0x186c40a40d589ba 0x1aec06a81d103ba 0x218435286950dc2))) (q (q (w 0x14c59580790ebe 0x121c53a88f30c46 0xe42e183810cc6 0x186c40b40799796) (w 0xefa06ac1d103ba 0x205c2df864b093e 0x218c06a8a0515a6 0x1e6311838100f2)) (q (w 0xab440583190fdd 0x187c12580d585aa 0xe04162864b0e6a 0xab603c86230a1a) (w 0x24432582ab0495 0x1e62125c50d05aa 0xb14125880f16be 0x1e431182ad0702))))))))) (q (q (q (q (q (q (q (q (w 0x74430d886a80f3 0x201c4b783e711c6 0x3542125c0790a22 0x62c12584f116ea) (w 0x102a125c05d06aa 0x196c4b7849d0b7e 0x188c12580790702 0x54c4e540798c92)) (q (w 0x1d8c3d1864d1082 0x2ac42a287630d42 0x198c59588f3090e 0x14c1c082c51796) (w 0x2da20a9c05d00f2 0x12c441f84150636 0x92e02e86850c9a 0xab61dc8b3f1ab1))) (q (q (w 0x178416285d70496 0x18541c0866314ba 0x222c4438bcb0072 0x54e02e807902a6) (w 0x148457581bd16d9 0x8e409881328497 0x1eac0298d59125a 0x12e2098c0790ed6)) (q (w 0xf5402d41338826 0xc9c02088431002 0xb5444c83250636 0xc9c0d888008473) (w 0x15c211cc8990472 0x10542cc83bf89e2 0x348432e857d19c2 0xb1430a85d7055a)))) (q (q (q (w 0xab60a9805d0ce2 0x1a84125c24b0c8d 0x238c2a1854503be 0x1e9c3b382390cca) (w 0xb1415680391112 0x17403c80530702 0x134c430415382a6 0x92a11cca0d00ba)) (q (w 0x33c5e5424b858a 0x8e40678152855b 0x3562067cbcb0bc2 0x148432341539742) (w 0xe0412586628473 0x1aec59586948497 0x198c5e5848700a6 0x2ec415d43d58702))) (q (q (w 0x222c2c5816f0a5e 0x4bc29087110272 0x1c4215dc6950d92 0x146c14443e783e6) (w 0xaec1b18add07ce 0x4243d588a11656 0x28c1ea80cb064e 0x1e40298a0d09c2)) (q (w 0x121c0138a05019e 0xba4331815d1796 0x17fa013c2c50702 0x18b468640cb857e) (w 0x10418d88411072 0x17a084c2d5064a 0x1314538864114f2 0x640268a5280bf))))) (q (q (q (q (w 0xafc1e884010352 0x17e0d8805e8513 0xe2174c7b10245 0x2f2c2f086390c2e) (w 0x2b7428e43d5898a 0x2f4c534879b10f6 0x196c1628587064e 0x198c243802900a6)) (q (w 0x9c5e582650702 0x102e01d8adc87cf 0xc9c53487110a3a 0x121c0148053058a) (w 0x2f2c13283810cc6 0x92c3504413804e 0x1dfc3fe849d8a8a 0x10c1f384dd0826))) (q (q (w 0x2f2c331848704ca 0xa403c80530702 0x206a1f3c497004e 0x6340ee863f057e) (w 0x151456e81311132 0x121c13280431116 0xe045e586630bc2 0x20c013802900a6)) (q (w 0xf9c03c87ab092e 0x4c626283d50b16 0x1a8411e85450d39 0x25dc575853d0dbe) (w 0x77c0eb8abb0c8e 0x1eac021888b10ea 0x1e40298381058a 0x92a1eac0270052)))) (q (q (q (w 0x104c38886a100d6 0xb141938bd314d2 0x198c243802900a6 0x9c5e582650702) (w 0xa4029849c80d7 0x9941c08663090e 0x1ff21f3c0271796 0x1ac3bf83e70086)) (q (w 0x1ae2c583d500f2 0x148400282ad0479 0xb94270871107ce 0x99435286e10b16) (w 0x198c5e584870c8e 0x14c01380290702 0xa2402043d5858a 0x104e16a83151a1a))) (q (q (w 0x2dbc2098a6307a9 0x1ac09883810cc6 0x1b245c3868e8827 0x17b401486950d42) (w 0x134117873902de 0x1eac0e885e1180a 0x280224bc81b057e 0x1eac014868f080a)) (q (w 0x1b1c4ed8138893b 0x2dc23a8543093a 0x6f412d84970cca 0x211451283bd1ab2) (w 0x2fc17280c51102 0x1ac209880314d2 0x14c03c80270262 0x1c4224ec381058a)))))) (q (q (q (q (q (w 0x125c332849d0472 0xef46ac81bd04b6 0xa40298845144a 0x1ac098858b004e) (w 0xb9406280bf14d2 0x1e44018381058a 0xcd414440c58826 0x211418c80c48473)) (q (w 0x1ac098881b0472 0x77403c84131006 0x16144f1406b804e 0xd5451280ad0272) (w 0x1a54364807905aa 0x198c243826500a6 0x9c0148bcb0702 0x8f404d82ba818b))) (q (q (w 0x14c40eb897b028e 0x211419a822d040a 0x206c15f8647018a 0x29d435286e103ba) (w 0x224c28d80431616 0x74402982c51562 0x9c13285e10052 0x2f2c1c08663090e)) (q (w 0x31603c865b00d6 0x75c11e8a6b0271 0x1a9438886c90dc2 0xb141938a690d2a) (w 0x9c132802900a6 0x2f2c1c08663090e 0x1a845a4868e8263 0x1dfc3ff8a7503ae)))) (q (q (q (w 0x8b4102809b0262 0x74402982c5066a 0x121c01382650052 0x1a24021851b057e) (w 0xe40a385c3018a 0x2f2c2f083810cc6 0x26e26e807900d6 0x191c1b480a30261)) (q (w 0x1a5435286bb0dc2 0x26c68682e514c6 0xa402982c509ba 0x198c243802704ca) (w 0x170c28d80c50702 0x4c204dcbcb0072 0xe043fd8327017e 0x152449587fe8147))) (q (q (w 0x170c04d85a90146 0x198c5e580270072 0x146c062838100d6 0x2fc4bd81308137) (w 0xe4426e87fd064e 0x28e1c0865b0cc6 0x28c47987a307cd 0xe0403580c50136)) (q (w 0x135c26a869280d7 0x25ec11e86470dc2 0x2bc204dc2650052 0x1484388813900d2) (w 0x356449681bd015a 0x191c020805b0772 0x162c0d88b6f07aa 0x257c03582c505aa))))) (q (q (q (q (w 0x99402986950d92 0x2f2c1c08663090e 0x58202dc0270052 0x143d188f312f6) (w 0x54a001c00300d2 0x2b409c806d02f2 0x1b24162897b047a 0xa435286e10d2a)) (q (w 0xe04331848700a6 0x160138bcb04ca 0xd841b383c10271 0xf9c0028007037a) (w 0x1b8402d86470006 0xb1434a86a50d92 0x9c132802900a6 0x2f2c1c08663090e))) (q (q (w 0x17fc3d1809a8007 0xee40de82bf0212 0x2dbc1b18b6d0082 0xc2a7815514c6) (w 0xb1416a8bcb0cc6 0xe03580270702 0xc540d883b90769 0x554531889306c6)) (q (w 0xb541aa81510a9e 0x1e41c0865b058a 0x191c270843280b7 0xef40ee832d05ca) (w 0x1bac35d8105058a 0x1ac001805b0d2a 0x198c243826500a6 0x9c0148bcb0702)))) (q (q (q (w 0x92c002864680d3 0x1a8403c87ab058a 0x9c132802900a6 0x2f2c1c08663090e) (w 0x16c0348d59037a 0x1ac01383810cc6 0x148400240038006 0x9c6ac892d037a)) (q (w 0x91202dc3810cc6 0x1e4c1f38005000e 0x1b24323805b0782 0xa402982c50d2a) (w 0x198c243802704ca 0x1a60018bcb0702 0x2db40de87930135 0x9c162806902aa))) (q (q (w 0xe0400186631796 0xee406588068007 0xd8c193886b195a 0x2e040aa8a63112e) (w 0xe0416282d50cc6 0x33c00180791142 0x1342d9822e80d3 0x1ae40380ef03a2)) (q (w 0x21e455d8977117d 0x1ecc0148043111e 0xcd4035884880db 0x744035c04d046a) (w 0x1b41dc862d057e 0x96c3168807017e 0xd8c5b683b9037a 0xc03c802700a6))))))) (q (q (q (q (q (q (w 0xe041628069019e 0xafc082806a8137 0x27c0ef806d03a2 0x75c1c082e50136) (w 0x33c013800300d2 0x1ae162805300f2 0xf440f883071091 0x18b402f822d0772)) (q (w 0x1b40358807068e 0x1a402981df03ae 0xb9404d809f057e 0x9c0e88079058a) (w 0x1ae06780030702 0x96c447813500d9 0x35644968043037a 0x32c1e883b900be))) (q (q (w 0x1ac1938cad100e 0x9c02982c505aa 0xafc03480791142 0x45a021c0cf0006) (w 0x16c0028007037a 0x121c34a86c90c8e 0x23cc5e5866304ca 0x14c1c082c5112e)) (q (w 0x33c00180270052 0x10c435400580d2 0x160678003000a 0x22840028b6f103d) (w 0xe03c80cf0006 0x74c36e81c70aad 0x3bc18c808912e6 0xebc44b4005887a)))) (q (q (q (w 0xa8c0ba400790f2 0xd2415f862108ee 0x1444026896f10d6 0x1cd44354007800e) (w 0x1e4b78007004f 0x1c286802712dd 0x24451d8878804f 0x192c424800712de)) (q (w 0x24c2003c0270916 0xcf46dc40278676 0x14e0c6863e8087 0x2fda02dc49b0b25) (w 0x13241c28383157a 0x16d202fc6610b5a 0x197a034c8a31952 0xe4330406b8072))) (q (q (w 0x634060866080db 0x24cc1fd81a906f6 0xafc33b86750772 0x38c24685a28137) (w 0x23fc2d1409f898e 0x178402980388147 0x2fe09f8066815b 0x2b2a060c4c50031)) (q (w 0xf6c1d540c58aa2 0x19a071c0810106 0x9240a2813b08ca 0x1294416411784a2) (w 0x4d60a080b48263 0x40e4d781030cf1 0x214209cc2cd05d9 0x1a0209fc35b16ba))))) (q (q (q (q (w 0x54e01d808713fe 0x2e920b0c38f0699 0xaf400e801b019a 0x58434f83fb034a) (w 0xcf41c788fd079e 0x12c4238401b80ba 0x344442b401d8bbe 0x3ae0758a0082c3)) (q (w 0x6f64cb81ef1105 0x4ac31581930b49 0x69c2898345061e 0x4941db847283a7) (w 0x15640ca8193031e 0x1ec405781a7000e 0x203a092c64f0a26 0x16820c7c8251406))) (q (q (w 0x180c0d381d3024a 0x144c3d8802d0c92 0x82c2c485a0824b 0x15ac4dd883c8327) (w 0x1924003818b107e 0x74e325883b0c96 0x19c21e89a50311 0x350c30084bd1076)) (q (w 0x74c286803304fe 0x30d441f41ef8c96 0x7bc102c0f91076 0x1c019827f14fa) (w 0x192c0e9850d0c92 0x192c092818c83df 0x19241028006824b 0x1682102c64b03a6)))) (q (q (q (w 0x275c1b98193032a 0x59c00f81471156 0x10b45ba816b02c6 0x18c03084f109ea) (w 0x19a0a3c50d0c92 0x51c4f481d50312 0x20ec10281d304fe 0xfd412941478c96)) (q (w 0x16241cb801f010a 0x13143138bed0f1a 0x5ac0b385a10b4e 0x17dc27884f501b2) (w 0x1434324827f14fa 0x51c0f7864b03a6 0x51e2298522810b 0x20fc29d81cd06ea))) (q (q (w 0x59e32580851082 0x14ec0b389cf0bad 0x185c0428841107e 0x2fb20b3c64b04fe) (w 0x13e40c4c449003e 0x14cc29686d90286 0x128c3e7846d0bea 0x9fc30b81671496)) (q (w 0x5da0b3c64b03a6 0x74c41c8477039e 0x64e3258649010a 0x64c30281430a51) (w 0xdd453e85970b9e 0x9fc3248007010a 0x4d20c9c1670c96 0x6e4128823101a6)))))) (q (q (q (q (q (w 0x50446a852e81a7 0x18f2030c06104a6 0x10c406e81770422 0x34c30280610396) (w 0x17640b38649010a 0x9fc0c985d708de 0x2082030c64b03a6 0x1e6302807b00f2)) (q (w 0xbdc0bb84771529 0x9b4124860500f2 0x18403385e504d6 0x17642eb846708de) (w 0x1924003808506ea 0x64c32581d304fe 0x1e6301898280c3 0x1c042884100c2))) (q (q (w 0x2a72030c64b0c92 0x1c0bb81cf1272 0x18640ba40d38c92 0x11dc39a8349057e) (w 0xdd441c80d3026b 0x192c04281d304fe 0x5a419c818c81a7 0x5062ee85df14fa)) (q (w 0xdec1b9829d1071 0x20fc29d813b0cc6 0x924042884100c2 0x504127801904a2) (w 0x192c13f80d30c0a 0x1e454e40d382ce 0x9fc324800701a6 0x51c32580851082)))) (q (q (q (w 0x18441f81cd0a76 0x192c042884106ea 0x184016884680c3 0x1c49b80618c96) (w 0xa9440c40798c92 0xe42d68bf303ba 0x2a2452d808b0076 0x19841bd83711b02)) (q (w 0x18433c86750772 0xe432480070ac2 0x1924003856119d6 0x24ea03cc0790c0a) (w 0xafc24f8175009a 0x16fc39a86ff0692 0x15840c5807919d6 0x1c6ad8649000e))) (q (q (w 0x24d203cc02d0c92 0x1e4042c87108f6 0x5ac21840798c92 0x31540a1853306fa) (w 0x9a2069c18b053e 0x17dc3c285d90fd2 0x36447f8b708283 0xef45ba84311ac6)) (q (w 0x192400380d30c0a 0x50462a818b00c2 0x6243df414180f2 0x5042cb852d0bae) (w 0x34e03c818b01a6 0x192400388b50c09 0x506069860300c2 0x5040a489a106f1))))) (q (q (q (q (w 0x180c32480070baa 0x165c03c80d3031a 0x1e603c80d30c2e 0x2a7205cc0b910c5) (w 0x2dd40198b4d031a 0x62c2f3850d0f1a 0x34b40928c4681a7 0x62c28685e701a6)) (q (w 0xa3c1a1878c81a7 0x143406980910b7e 0x14b2069c0790316 0x3e40708b750f4a) (w 0x14342578649000e 0x1e42f380d31892 0xf2c67540e18316 0x52c65889030ab2))) (q (q (w 0x1c150820d1916 0x9e413783710bce 0x353c070803504f6 0x179c28680d31892) (w 0x19243258079095e 0x22c21440358316 0x34e04584b480f3 0x257a070c08b09ed)) (q (w 0x22c34640f98116 0x50604586a0824b 0x1a9202bc08b00ad 0x22c34a41478116) (w 0xec045869682cf 0x22c01d86a882d3 0xec04586ac82d7 0xec04588ac82eb)))) (q (q (q (w 0x62601d88c082ef 0x1a2a0c5c03b0d1d 0xec00641938076 0x65601d8ac0801b) (w 0x2b42046c03b0119 0x1c420dcc03b0116 0x22c20541cf8116 0xec0458b3a83a7)) (q (w 0x7be01d8af083ab 0x10d2102c08b0d61 0xec3ba420b8116 0x22c0ed420d8116) (w 0xec57541db8076 0xec04585f8845b 0x8c60458ad6845f 0x8e601d808b0c15))) (q (q (w 0x916045803b0899 0x2f8a125c08b0845 0xec35a42538116 0xec2b2425b8116) (w 0xec49042658116 0x9b60458ae084d3 0xaba137c03b11bd 0x22c054427f8116)) (q (w 0xec045803c8153 0xa260458bf6807b 0x5601d808b0029 0x8a2010c08b0041) (w 0x2eda114c08b0076 0x25214ec03b0116 0x2f204ac08b0076 0x22c58640bd8116)))))))) (q (q (q (q (q (q (w 0xec04c42a18076 0xec04580728133 0x22c01d85e880e7 0xec04586f48547) (w 0xec04582a4855f 0xec0458446854b 0x28604580a08577 0x17a002c08b0009)) (q (w 0xec09c405f8116 0x3bc18e830c8077 0x2c4c4b987fc8117 0xe4c1fd41398ad6) (w 0xfe01f8066858b 0x3543d687411029 0x2184415861f0e6a 0x143401a80610c96))) (q (q (w 0xee41b9860481ab 0xb94184835b06f6 0x1841618649000e 0xbb64de806085cb) (w 0xbb2172c0ef05c9 0x81428342ed89a6 0xb3416783c50786 0xc740fc830b061a)) (q (w 0x1d1c3f8880901de 0x354269873505da 0x1434324800700c2 0xaac17287f681ab) (w 0x2dc5a280d5104a 0x192c030850d09ea 0x24430f818e81ab 0x143427a80b701aa)))) (q (q (q (w 0x1fc2048c64b00c2 0x63e41380d5974e 0x203c0308d1f10b9 0x16fc1a1828e8557) (w 0x204414a8952851f 0x192401a864b0536 0x1ff214dc091051e 0x192c14a8ba71866)) (q (w 0x1843248035000e 0xfdc256858885cb 0x2e8c1a5803f0352 0xd43248b91073e) (w 0xb92019c50d0066 0xfe048828f1a86 0x2acc5f883770c09 0xfec20183b9030e))) (q (q (w 0x1fe418e82170552 0xbc40e88d81007e 0xa6c0fc803319aa 0xd403082ab067e) (w 0xce048828f1a86 0x217a01fc16b01f1 0x1c5cc885d1376 0x24601980350c92)) (q (w 0xeb2057c513015d 0x7243e3820f04b2 0xcfc15f8621046a 0x192c3298513009a) (w 0x85e04887350122 0x2be048864b015d 0xf940308139000d 0x85c3d880af006a))))) (q (q (q (q (w 0x2bc2bc86490066 0xf9432582170f62 0xea209cc0350066 0x85e03080350066) (w 0x1c10b8051104d 0x2052028c1390c92 0x24401a8051054e 0x188c30240518272)) (q (w 0x1444148813021a 0x14609c80910066 0x1ec40578217031d 0x18409c80510422) (w 0xce01a803307ca 0x209a028c95310dd 0xd40198ab512a6 0x123a048c4d30c92))) (q (q (w 0x134c32480350066 0xcc55a84be815f 0x28e429d8649006a 0xb430180af10ee) (w 0x1c33a84d30c92 0x192401a8033156a 0x1ffc09a8128815f 0x11ec43886dd050e)) (q (w 0xcc55a80610c96 0x2bc33a8649006a 0xd40198ab5000e 0x62c0ba40af8c92) (w 0x4d66c085d88253 0x142048c0af0121 0x192455a805187ca 0x2be01a80910066)))) (q (q (q (w 0x78421e8a1f0ff9 0x24441580af10de 0xd40198ab500c2 0x11dc14a40918c92) (w 0x192c4de89350c06 0x21bc019809100c2 0xcc55a8051006a 0x54a028c649006a)) (q (w 0x2be29d84d307be 0x14604882ed00a1 0x69454e82ef00cd 0x19541b983fd0d3e) (w 0x218a048ca290492 0x184077886113c2 0x4e60198051006a 0x4e609c80510fed))) (q (q (w 0x2ad403080af000d 0x4e408280330c92 0x218c01a805110c2 0x144434803300a2) (w 0xc0c283402d805a 0x20cc47e88588067 0x211201ac2c30596 0x14655b881b1366)) (q (w 0x317c2ad805d1115 0x33417940619126 0x2be13b81e70666 0x2264417831b1085) (w 0x4e60af81ce819b 0xe643ab418f84c6 0x7860f28026834b 0x13d210bc6db02ed)))))) (q (q (q (w 0x794662423580f6 0x85e10b845a84b3 0xca13bc15d0e29 0x1b5c10040338c8a) (w 0x9bc07c428782ea 0x131c0bf8018851f 0x19720bfc63f098a 0x131451842958caa)) (q (w 0x3ec28280190ab2 0x13ac05b82e901ca 0x1304437842507ca 0xb443081b110f6) (w 0x19f412b82908537 0x1314263813f1722 0x15641748a3101ca 0xf942758103016e))) (q (q (w 0x205418f81b1067a 0xb4445886f084a 0xa6c41f813f90f6 0xa6e430833d111e) (w 0x1b92153c6bf02e9 0x35ca047c08f028e 0xb1c16485af001a 0xaae0be82ae801b)) (q (w 0x812111c33d0445 0x72410441ff83fe 0xd601a86468393 0x82648c816b1b29) (w 0xb96441839113d9 0x7cc2928179055d 0xba62ae8679010e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8389091381),(2,3578997143312577798148),(3,17047691390),(4,140201558548671),(6,207996898847144977467435155460),(7,2072757),(8,69825095778335),(9,68725584134173),(10,237708064289815410076568240153),(11,3579091739247865643085),(12,13825851550),(13,9408708775136439107737),(14,8781708647608356454570),(16,2515288684753101992690611342573572),(17,68726658138189),(18,145138219417609),(19,869297544567791780),(22,249),(23,50033483571225),(24,6510305350),(25,4698071091),(26,77078319028725158301548599),(27,213310087954441),(28,15704498285),(29,1787965339641208836),(30,111625245354805472466764560261599346262020),(31,23576857594774246886965252),(32,810740300024061992),(33,8301904131263621890201),(34,1076469725167837367),(37,11953868503918762827842),(38,1245321),(39,1008926171821981758),(40,1116992775226982457),(41,1062978718635786398),(43,1842014031989407748),(44,140204644991030),(45,12396648917279309365280),(46,2089179),(47,309517653954763462253885063172),(48,136354475212895),(51,13691617436),(52,1144052859521695814),(53,15704498268),(54,15704498236),(55,136353669906501),(56,7248076835),(57,2576101250941131395784070798860322),(58,14965973065),(59,14497259628),(60,23576488700422420563116036),(61,959373385405841557),(62,6107390007),(63,959378883769442473),(66,139653682036832),(67,8523595823),(68,252231819259592726),(69,279253416218509337),(70,2877899259225504448536),(71,2804125800877313458180),(72,589330490213042370063728312473),(73,7822248249101296885912),(74,314460346467178011643493990404),(75,959366237774971033),(76,118780098043404113621958660),(77,4848053026627887665916530268282990),(79,9408852900220925051040),(80,562999986904825860),(81,1013424276106108990),(82,101167217778845),(83,4612176964119192764420),(84,423378501711093764),(86,936845490120532077),(87,7158160958848528326809),(88,116558635663509),(89,10403119255),(90,873787398487720084),(92,15033958495),(94,1703910590519628748094148406607876),(95,7527145383217088184475),(96,123709085302942),(98,68725181661261),(99,414377900465627165),(100,10182836931263069331474),(101,8301904132363267678361),(102,9150639002940380889145),(103,140196121632821),(104,873797844385112213),(105,2877989343313283702788),(106,6641512458763675033652),(111,1058448728917385385),(112,23576488637372025779929092),(113,9371810783939551117471),(115,2066283061725316194323),(117,959378883836551340),(120,14698414206),(121,50033483767839),(122,10256813081834014621720),(123,17114333238),(124,1747438439814627332),(126,89620802109591),(127,7527140881267735068832),(128,959370087005331609),(129,572008835427483703),(132,7010582469668707442741),(134,954869236425367636),(139,8670884048183659585691),(141,573487),(143,69825297195039),(146,1769956437951479812),(147,69826370805815),(148,23576488659887275137712132),(150,8302034746648737341617),(152,123157382684724),(153,71939277558301698440077507),(154,1071986469458215077),(155,828761845627838549),(156,237712598388891330330898038788),(158,8043618184632491409498),(159,37388959471689268995847680027492302903),(160,1783467236833591300),(162,873801142920011931),(163,1823999633479925764),(165,986394983572717723),(166,9150598492536115036312),(167,1013431975909269663),(169,38388006895683750760529944),(176,1116994974384062515),(179,1805985234970443780),(180,224855362748446),(181,213860246470686),(182,554655173086694864564186710164),(185,8523096095),(186,217708537167902),(187,215509513912350),(191,71939794143689258384621742),(196,1751936541212688388),(197,1787965338231652356),(198,16040943774),(199,237712598388891330330897981444),(201,1769950939722170372),(202,314474552489441286232207491076),(205,113262516822174),(206,68725986787357),(207,1297054836638056472),(208,1297089471455674396),(209,369335856274112579),(210,918837140468916378),(217,864779649745649816),(218,8264970106869923430552),(219,71335294236807156456661140),(220,21104029974469334850386011432547450884),(222,138552693055524),(226,10994736877532027912235),(227,53331615997977),(228,95668787273893),(230,119858981920822),(231,237712598388891330329757057028),(233,314460346836157933512206548996),(234,1765480878152605755),(236,1144030862041391195),(237,2804202359321729925138),(240,869297544567791779),(241,1053911039529885732),(244,846777347407716521),(245,94569275629730),(246,1071986469458550989),(247,1751946989861617668),(249,8523620431),(255,32341385360066470396182532),(256,10846928735012546469922),(257,1144037464882528381),(258,2619644842743326457860),(260,4685837828078317191198),(261,1765463285496799278),(262,3984839029779578716178),(263,100067236438178),(265,1135035760232996921),(266,69825095720985),(267,32039412254177979615526942),(269,563009883315331076),(270,11215872622586547699720),(273,7859182273494592553113),(274,68726724861989),(275,66524413354025),(276,4612167956369712259076),(278,1787979085415464964),(279,1906771832616264286537480967405586),(280,32946032764349315459284996),(281,6107160601),(282,972894630520987810),(283,954863182198489147),(284,1751970081485447198),(285,14631469106),(286,737844302162181460226912567322),(287,562980743303954461),(288,140201558532283),(289,819754098429468729),(290,29017097691627857675272200),(291,9334921799391558107289),(293,309517654397467311122030100517),(297,22971841336692315527544836),(298,1053937981793280162),(299,869298094726308000),(300,824258248953847956),(301,486435492557193234),(302,562984042241605677),(306,314474552489369219842345230340),(308,14351949731602201067524),(310,37480722275684917994291204),(311,213860581916676),(313,6973698017312745242760),(314,61662338072320388378099860),(315,418865553617395720),(318,9371765728147974070329),(319,23576045938027306682605586),(321,571987942156083236),(322,499930348118155272),(323,23576045938032805247467550),(324,188182603630526434778720468996),(327,3062501813999003467780),(328,927847638929727662),(329,105565599989842),(330,9408911463510902816955),(332,846777897163325477),(333,628941550078061781315277234266),(334,25692219515670119061798916),(335,130857655820461),(336,486439342995578908),(337,38388006810087865889030148),(338,314474553006008669839741591556),(339,153387106943006),(341,2877975834164675854359),(342,68726657867829),(343,2877975834164675854366),(344,572025878663118933),(346,61662338058802992224895112),(349,23576488659887274802208772),(352,8634085149369223168093),(354,7527140881267735068848),(365,414377899056341043),(366,37386952531989),(368,869298094726267039),(369,1135026960113287228),(370,76170591758967935207170121),(371,130303403532450),(372,38386973855495974950486070),(382,8264979114616651776094),(384,8523309103),(385,45084674809879),(386,1024045),(395,100061061644347),(408,7121271975399778410646),(423,614082641869839596455638401188),(424,1013431975909269661),(425,252231819058339862),(430,1572935),(431,8388976681),(437,1058449279075770522),(439,1071986469458518211),(442,123157516902454),(454,918840439607877786),(456,1135030266031145053),(457,112163139592379),(460,112162871140533),(461,102266125508775),(462,2072763),(465,37782363209585591232831524),(466,139101912703165),(470,918840439607828649),(472,3187019),(473,139652204838981),(479,118760410169394),(488,113262651236535),(495,53331817324575),(496,1008908583326974034),(497,1135023667215573083),(498,14631469139),(500,138546787295301),(502,1144028117624897718),(504,8781713142959968870585),(505,32439284342809),(519,7158151941202839290006),(520,1134957139581354004),(522,119860593516741),(528,1135035763588440154),(531,1144052859521712237),(535,7121298999747462635680),(539,409619),(540,6862873376651932524582),(541,972894630655008921),(545,1135026965750489181),(546,1687751),(551,954852741670437013),(552,62267206851033020226601118),(556,1486237360290619461),(558,1058448729051619482),(572,817072465930968527615249891354),(574,122609372487854),(575,3136315825087020687397),(580,129758144356522),(581,14228111443),(582,140202833862830),(588,123159530176595),(592,10134478939),(601,5503500323),(608,869295895434616992),(609,1513262256791076940),(612,68726725189715),(623,274750365541539848),(625,46734814511125),(631,1135006073419169900),(637,1024077),(638,959367338091905177),(644,130304745865397),(645,69824491864095),(650,9298212978621949124668),(661,954862088324022309),(664,1135043461243666541),(668,9372081019710080008285),(695,8523571279),(696,14228111410),(704,140202363011126),(705,17113497654),(710,9372081013107238641757),(717,9371765736944067092537),(718,46733002711075),(732,140202632265766),(738,68725584076829),(742,99740438883837766401540138),(744,1297106513885888536),(754,1071986469458256035),(761,5704925261),(765,1351788),(767,8301904132363267735705),(770,16711630906),(774,105565330751547),(786,68725584339017),(788,69825296850967),(790,1013416031782510745),(791,8818557092061242679455),(792,563009330606399525),(793,631420754333616034977242505378),(814,1148548761964232878),(820,4611938249145994944537),(823,128654135607351),(830,8301953673608906080437),(835,8523702310),(840,1040431),(845,140202632290479),(851,116560447037494),(853,34088551882777),(855,3187007),(857,7121298999747328417952),(859,3219755),(860,3252501),(862,918840439003750548),(866,9298212947831596884025),(871,3318049),(872,116560783286356),(873,3252517),(874,6862999526923884249145),(875,3252519),(876,112161730027669),(877,3219787),(888,68724644552745),(896,8523497503),(903,2859297),(907,51681945968671),(908,4563836963),(909,1013431976244813977),(912,3187055),(915,8670983147168147562657),(925,7121298996997744017558),(930,8523571262),(932,68725584338964),(934,68725584339004),(939,103366643802266),(942,102266796671058),(944,69826169462825),(946,5704704019),(950,9335119982516925874365),(960,7248125993),(965,100063678734341),(968,828761848514101396),(970,9297996782744386895935),(974,373837805493084198),(982,981884784526180375),(984,1376393),(986,1135006073419169829),(992,959372836119945369),(996,102266796671027),(1005,761933),(1006,71939757250217604042588321),(1012,15034097867),(1106,9335124487766290473153),(1112,30789480030244),(1113,123159530176581),(1114,69826370822199),(1115,869299194237984922),(1123,1071985916615409820),(1125,279253966913945625),(1126,7248453699),(1131,16980222155),(1133,5704851492),(1134,68726859587658),(1136,139653681676340),(1139,6107602949),(1140,745551),(1141,671823),(1143,5),(1144,7382622281),(1145,68725987041340),(1148,869298094323605664),(1149,69825498669118),(1150,1148524020402397338),(1152,118761551667395),(1154,1148547662452744368),(1157,8523497551),(1158,8523620414),(1159,112162871017627),(1160,8523472958),(1161,9371950397727291392174),(1162,16980484252),(1163,14966317166),(1167,1736709),(1170,16980123829),(1175,12818833505),(1176,869297544769216676),(1178,901193),(1179,69825498406967),(1182,869299194305118377),(1186,2072769),(1189,7248453705),(1191,10773146265616138952741),(1192,8389484636),(1193,6308905033),(1194,68726725288021),(1197,1053941277374930996),(1201,9408839390521487474870),(1202,14966841471),(1204,864779649745617045),(1210,5503410231),(1211,8389238857),(1212,959370086870974617),(1213,8389484604),(1214,128657827389637),(1216,7181344845),(1217,8523726945),(1218,116560715563066),(1221,8523702342),(1222,2072685),(1223,6174711828),(1225,696370),(1226,5704736823),(1227,8389484580),(1229,8523702366),(1230,8523702369),(1231,69825498619926),(1233,12818833502),(1235,6174711876),(1236,50583239802953),(1237,932356736383549611),(1238,51682549882905),(1239,6308929558),(1240,16980467905),(1242,1058448727709048926),(1243,9999974485),(1245,6308929609),(1246,5503377461),(1247,7382425635),(1248,7382425641),(1249,1941572),(1252,7248191529),(1256,65289853400927223680278664),(1259,8707921659766498492578),(1260,10134208594),(1262,1613932),(1263,959372836052836505),(1266,6510305353),(1267,45084070862875),(1268,1957961),(1269,5503524886),(1272,16040583295),(1273,745522),(1274,6107357237),(1275,1013424828077023413),(1278,544969643463712790),(1279,68725987065885),(1280,117111680155796),(1283,6693457639697236299200673411006531),(1284,139104127262869),(1287,69825498677279),(1290,103912238227541),(1293,283757564930498568),(1294,8523276319),(1295,51681744576537),(1296,6308831254),(1297,360328106927792153),(1298,571990141984759834),(1302,12684599404),(1304,9150598492536115429569),(1305,123709957972128),(1307,123156108107928),(1310,1058450378654703779),(1313,68726725288027),(1315,139104060186811),(1316,8670888555083097137327),(1318,9298212978621948969053),(1319,68726725288013),(1322,108307264643142),(1325,1144042960293060660),(1327,8523571270),(1328,3468240117675648557078),(1330,562980743304069149),(1331,8389402701),(1333,69825498406943),(1334,69825498374175),(1335,499930348655099951),(1338,68725986730013),(1341,7248257069),(1342,15906726044),(1343,7121289990348714778777),(1349,8389484612),(1350,901187),(1357,103915929772194),(1358,130857655943324),(1359,1071985916481134748),(1363,4464440855001540362265),(1365,819747501359702073),(1366,959372835851509917),(1367,1071985916682657955),(1368,9150593986731625611357),(1369,279255616248537126),(1370,139653010899039),(1373,6107455538),(1374,5503410211),(1382,53332018872397),(1386,30789882757165),(1388,69825297080351),(1389,15033286752),(1391,1144034158428504126),(1393,981897980142665818),(1396,1116998272918429749),(1402,544967994061987881),(1403,69825498677327),(1404,16040845439),(1408,817072465783354040429769687107),(1410,59379332751396),(1411,68010047216058077268836488),(1413,563003285439995957),(1416,46734747705364),(1420,12080611380),(1423,1040463),(1424,544968544220520489),(1429,8389042221),(1430,572010484292198432),(1434,8389091373),(1435,4685972937716472815641),(1441,846777897163497635),(1443,130857723322443),(1444,548914),(1448,869299193499590805),(1449,213307940339721),(1450,69822948245559),(1451,5503361059),(1456,6308929606),(1458,6308831299),(1460,7859195713916340969522),(1463,563016477834649641),(1466,1663173),(1467,7382310947),(1470,8523726939),(1471,68725181472797),(1472,68725986779165),(1474,1116998264529788969),(1479,15906349181),(1480,112163139592373),(1483,8523702334),(1487,918840439003775129),(1489,123709555318944),(1490,56826302738952798155849876),(1494,959370087072440473),(1497,9371900852631214473310),(1498,68725986992188),(1500,4464440851153048338457),(1501,8301904132363334844569),(1502,4899495972),(1504,954863187835650087),(1507,4464440851152175808532),(1509,68726724976693),(1512,8389304349),(1514,869299194237984938),(1515,571989592027619353),(1522,265743168031735830),(1524,8389304397),(1529,884741),(1535,129756332286127),(1539,869298094457921684),(1542,68726725238869),(1543,139104060276929),(1544,123314012692423726500216864),(1545,101553347939360401355178006),(1547,1765455589385273416),(1551,837759151493054619),(1552,869298094726373530),(1556,8523333679),(1557,69824491544601),(1558,5503377443),(1559,68725181423645),(1562,8523571273),(1564,2072811),(1566,101167217344573),(1567,101167217483883),(1569,59929893904416),(1576,1135019818724311220),(1584,9371954912317672497220),(1586,1144052858850607199),(1589,1117021358972141679),(1595,116560715472954),(1596,869298094457921700),(1597,918840439138066596),(1601,64382827035356422594650261),(1606,98967321239603),(1608,1613989),(1610,1117015867185987765),(1614,1116998272919437369),(1618,846776247090618516),(1620,1135035757481656431),(1621,8781713152307831185584),(1622,9371765743541136859193),(1627,918840439003709588),(1629,9298212955529252167804),(1635,138552693194835),(1641,16912449607),(1645,16912449574),(1648,1148547661311778991),(1651,1008922873152905288),(1653,128655746392158),(1655,122608030015637),(1661,572023677089407017),(1673,46734747664413),(1674,67706967197418980776419483),(1678,100061867032630),(1679,4899397673),(1680,140203504943294),(1684,1008908579635978298),(1690,68010305542538203281981616),(1693,103366241058837),(1696,918840439406518426),(1697,123709353795737),(1701,6863008542919232012345),(1706,810731503931039785),(1714,7822239241349198676025),(1715,819754096348692537),(1719,123709085286556),(1720,869298094726373546),(1728,11476992165),(1734,8523210793),(1750,102815746965567),(1756,8301904131263823216793),(1757,8301904131263286288537),(1758,116560312819764)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2449439 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ae0d380fb0255 0x1c0a176c24f1b59 0x2ef404a42ef8316 0xc3626b8078812b) (w 0x36ea011c54d0045 0xf4433e430f857e 0xc7619784c7098a 0x2f5a196c34714fd)) (q (w 0xce63fe88510642 0xccc1c783c907f9 0x66c15a433f8362 0x2e4447c8187035e) (w 0xad626284c7075a 0x1d7c43d85510249 0x14fc3ad81248687 0x8c21a1c3430a86))) (q (q (w 0x197c33181950902 0x16aa0cac9ff0b22 0x73468e4345883a 0x46c00a434780ba) (w 0x8cc1a38569087a 0x20fc08285190b16 0xd2641d802d00ba 0x1fcc28783751a39)) (q (w 0xd2602e81cd0692 0x211c10dc21b1485 0x16ec08d82868697 0x23a421e84b3069b) (w 0x7343f9883f0466 0x7361a4883b00ba 0x7342878375068d 0x29e0538a42839b)))) (q (q (q (w 0x29a1a3c10b0489 0xd2629d852308aa 0xaba0a9ca0f02a5 0xfa1adca0f15ee) (w 0x3221b1c90b17d2 0x160a064c4eb1a26 0x56c129436985f6 0x1c4166830686eb)) (q (w 0xde615f8db8860f 0xf241bec00310a1 0x20fc19387fd0196 0x218419288150636) (w 0x1982065c02d1116 0xaaa16fc5ad05be 0x24340f98a21010e 0xc326888f156a))) (q (q (w 0xaae443886f107e 0x20aa0efc1df0495 0x20ac18d80cb0556 0xa8a065c02d1116) (w 0xaae535824b963e 0x1d7c1c0cb81166a 0x60c0da4397910e 0xe3c1e4842f116e)) (q (w 0x1934447839710a2 0x59a0c1c3150196 0x1bac5c086610bde 0x2eb4195885106f6) (w 0xb543af810513be 0xc544bb82fb0422 0x60c065886f110e 0xdec652418390c2))))) (q (q (q (q (w 0x18fa1cbc0db0cc2 0x223c30a85d70fd2 0x277c4288887126e 0xafc1cb80390bc2) (w 0x20fc19088610ffa 0xb4065888b0306 0x2dc14c84e28307 0x21ba14cc4e709da)) (q (w 0x198c1bd8299084a 0x196c1c880cb062a 0x6e20c1c18310f6 0x27fc59a8a6b010e) (w 0x11d4326888f156a 0x277c3e088511722 0x21843fe88870ebe 0x9a41f28abc872f))) (q (q (w 0x1d7c4288b8101f2 0x197c20f85ed0bde 0xe444438a150532 0xe5c43d83150cb6) (w 0x2054194831f107e 0x32c0c1802d1116 0x223c55a82b08533 0xe5c43d82990036)) (q (w 0xc7c3fe8861107e 0x221c0c188150652 0x60e065802d1116 0x1ff4430833f107d) (w 0x222c40a8329063e 0xe3c47c4299805a 0x32c0c182990362 0xf2449e433f90c2)))) (q (q (q (w 0xc84430883f071e 0xb4445833f0ffa 0x32c0c18299062a 0xcfe1c186608533) (w 0x269c6898b350685 0xf9443786e9084a 0x32c16a82110656 0xbec14c885109ba)) (q (w 0xd0c326829a8687 0x13740c180cb0ffa 0x26e301809a8537 0x21bc2f0897700bd) (w 0xc543af809b0c7e 0xa6442880cb05aa 0x223c40a82bf0306 0xca418e864d00bf))) (q (q (w 0x32c016888b0536 0x17a14cc8610306 0x23e45c884c7013e 0x21843fe88150362) (w 0xa6441f8321063e 0x32c18a802d1116 0x27c5c8405f8306 0xc846a187fc813f)) (q (w 0xb4445864d107e 0x2e8c5c887c08533 0x8d214dc1b10a1e 0x17d444442359202) (w 0x1fc04d8c3f0c7e 0x20fc40a831d057e 0xa6c3fe83210652 0xb44458299111e)))))) (q (q (q (q (q (w 0x17c43d8861062a 0x4e202fc0cb0306 0x32e32f866114f6 0x6c428787b113a1) (w 0x98413b81ce8307 0x12455386610cc6 0x1d7c17a81d110de 0xcbc02f802d1116)) (q (w 0x1ff423a858b09ba 0x155438781a084ef 0x444076866302b2 0x17c4378049022a) (w 0x11d4076c58b09ba 0xdec3fe8277016e 0xcbc40a81831722 0x6840b386cc8307))) (q (q (w 0x137c08a825f02e2 0x21bc0248aa70222 0x222c3af847501da 0x1ff42c5805f005a) (w 0x11ac2ee40ed83a2 0x444072831307a2 0x1245dc81f101cb 0x17c4cb886f1112)) (q (w 0x446016888b065e 0x265c0f880e51111 0xcbc02f80491772 0x442072c02d1116) (w 0x320c03d82e71b02 0x1ff405b81d101da 0x60c5d68c0705e2 0xc4a076c32f102a)))) (q (q (q (w 0x6d40c280810392 0x44619783d107f2 0x19e433a8b3704c9 0x4542c7864d111e) (w 0x214405b84750cc6 0x24c417a8c7b06f6 0x17c197875f05e2 0x137c0ce41158092)) (q (w 0x16b4130808e82cf 0x11d414081d10ebe 0x74410c8167154e 0x20544378049022a) (w 0x222c02f80ed110e 0x39403d408f805a 0x360413c81e7016e 0x23c5c88067180e))) (q (q (w 0x2054437811503a2 0x3b4443832f155a 0x28c2047c0ed072e 0x2854443831d00ea) (w 0xb4047887b10de 0x28c44b283fc80eb 0x6c4326888f063a 0x23c197865b0722)) (q (w 0x21ec4d48075005a 0x23c1f2886f011e 0x221c1c8819480eb 0x222a072c65b0ebe) (w 0x2232076c02d0672 0x252c0c74115924a 0x5c62f6812482cf 0x7445e3838f1a75))))) (q (q (q (q (w 0x41455380ef01da 0x4fa0c1c02d1116 0x21bc0c187fd0536 0x4fe15482bf102a) (w 0x198426385e10c7d 0x2a9a0c1c37b1722 0x1f6c129418584be 0xb543af85ad04c6)) (q (w 0x1d84444418f82be 0x197c0c78660833b 0x3b41aa863f0bc2 0x63e08a81830086) (w 0x57c12982630309 0x61632f86610906 0x95c0cc87ad0225 0x288c0c285e102fe))) (q (q (w 0x13415a88150092 0xd540c784bb10de 0x60c02187fd01da 0x222c16a875f027e) (w 0xbec08a805f005a 0x44e0c6819c81db 0xfea04dc33b0135 0x168a09fc2bf0676)) (q (w 0x156408981a90c5e 0xe3c09f88150cea 0x19dc1dc88b510a2 0xd8a076c0ed0c06) (w 0x1d7c1f28c2b17a2 0x20541af8d8d10f6 0x20fc04780750ffa 0x222203ac11501da)))) (q (q (q (w 0xee40d78b9714fa 0x18fc0c1813f11f2 0xc7403a82bf0136 0x1d608a80ed107e) (w 0x185431f81830a11 0x1d4447833b057e 0x59c4cb409b822a 0x222401c806b12f6)) (q (w 0x4fa076c9770ebe 0x26c0c184c50012 0x4542c580ed0c2a 0x1d4447886f057e) (w 0xf5c15b8d348137 0x131c00c8b910d36 0x2acc4284113898a 0x29820b3c3b9079e))) (q (q (w 0x10c0c2c7fd0f5a 0x123430e82b70306 0x7e40b385b90ab2 0x193441f809b102a) (w 0x45402f8075111e 0x26e0c2883e80eb 0x4b42ac848d15bd 0x214208ac2970772)) (q (w 0x22941e6888d16de 0x18dc31a88150032 0x1d441582bf098a 0x45414b802d1116) (w 0x20ac067888c822b 0x1db4335412d80ea 0x4b426289050c82 0xf5c24688510032))))))) (q (q (q (q (q (q (w 0x4b608a83cf07b2 0xe920b3c3cb0521 0x28a0c1c66b098e 0x223c33583b907de) (w 0x1eb20c1c183025a 0x20fc2d189fd0362 0x4f433c83c90ab2 0x1d4415863f0bc2)) (q (w 0x60c44681150772 0xb4445812d111e 0x13140b3837c822b 0x20ac0c1888d022a) (w 0x12440f6411580ea 0x11844d580be825b 0x93c12481170032 0xafc5908814817f))) (q (q (w 0x214426385fd0c7e 0x20ac1bd8395074a 0x45e016888b00ea 0xffc15f89c91029) (w 0x19b42f08915035e 0x45c08a80751056 0x16bc27281ce822f 0x77459582eb047e)) (q (w 0x2dbc428839308ea 0x18fc15f88150cc6 0x1d4415858b0ebe 0x223402f802d1116) (w 0xb8a09ec37b022e 0xdec09e85e1022e 0x131c1c9837c827b 0x223403a882b027a)))) (q (q (q (w 0x2fc2eb413d822e 0x1bc458281388307 0xffc15f881503ba 0x29f4330865f035e) (w 0x2cac2c5875f0bc2 0x45c446886f027a 0x61603a882b022a 0x28f42eb80bf06e5)) (q (w 0x214409e818506e2 0x45c44681150006 0x21bc07680751056 0x1d608b888d0b16) (w 0x1d2076ca33181d 0x223a03ac86f13d2 0x34a08acaf90cfe 0x2d9449a85bb0c0e))) (q (q (w 0x912069ca21087a 0x10f408bc16b16a6 0x1d603a8860827b 0x6164f5843d0605) (w 0x20520c7c2dd09d5 0xcec3fe883f07e6 0xbc4430833d065e 0x19845e5837b1056)) (q (w 0x6662f08851111a 0x32520cec9b110c1 0xc258882b082a 0x223442881990bae) (w 0x72c0ce802d00ea 0x45400f8aaf003a 0x7e59a82a2803b 0x2514430411583e6))))) (q (q (q (q (w 0x7600e8d208333 0x223c03a8ab51369 0x29ac5c082a28343 0x7cc0d08851166a) (w 0x664446801d111e 0x7603a88870ebe 0x13a00fcb81003d 0xee4447804f80ea)) (q (w 0xf3c4304199803a 0x25a0d0c199003a 0xc2440a87ad03ca 0x193441f82cb044e) (w 0x68442880cf1056 0x222c0cc801d0772 0x674446805f005a 0x25e2f5833e803b))) (q (q (w 0xf2067c5eb0449 0xf61ef8b81012e 0xbcc43d8391136d 0x196c03a833d13be) (w 0x9bc01e4199871e 0x2e0404b80f90596 0xb2c5a4830b0376 0x94c63c87ad107e)) (q (w 0x153c1bd81d10446 0x265c06780230722 0x223402f806b12f6 0xb54443875f001e) (w 0x64a011c0750b86 0x6d4359403d813a 0xabc1c7819902de 0x23c2a6826510a2)))) (q (q (q (w 0x3940ca80870772 0x223c55a804f163e 0x1d4443875f06d2 0xbec007888d05aa) (w 0x109402d404f865e 0x1d7c00f405b89da 0x3c4468075110e 0x2b8c09d8a9c803f)) (q (w 0x2f5445b824f017e 0x8c4448167147a 0xcec0f5408f871e 0x25e1c782f705e6) (w 0x7e53681f3003d 0x231c53e812d0c65 0x18541d08b91073e 0x7e409f8814813b))) (q (q (w 0x1eb4465830b0772 0x7404e87c10ffa 0x223402f80231112 0x20fc42882cb001e) (w 0x2144165823b009e 0x223a04ec04f107e 0x221c428809d003e 0x7e027883f00ea)) (q (w 0x1540ad815700b5 0x99c37787090716 0x16e1e18c2880ab 0xe444aa80550cc5) (w 0x223403a888710f6 0x22dc1f882f280ab 0x12ac23580bf00f6 0x2761c785d70bb2)))))) (q (q (q (q (q (w 0x27453e80dd012d 0x7400f808f053e 0x39a047c0231112 0x20540c9803b03f2) (w 0x28dc0a286b3080a 0x6344df8167116e 0x1ff404786030c2e 0x5d402a801d13be)) (q (w 0x7cc02d816b02ee 0x221c3af888f14da 0x8c44482d500ea 0x223402f804f107e) (w 0x7c1c78355001e 0x15644d687fc803b 0x4fc69083e50036 0x7430a83cf011e))) (q (q (w 0x13c41f80231112 0x198a00ec01f071e 0x137411d401f85b6 0x744158549003e) (w 0x160200fc075110e 0x7441586470586 0xdec09080908047 0x10645b484f109f2)) (q (w 0x17c3af886f0152 0x20ac2c182c3079e 0x185400f887b003a 0x9bc01b8a1a803f) (w 0x140fc81fd00f2 0x1ff404d86ab038e 0xbec03a88870ebe 0x16aa01bc4d709aa)))) (q (q (q (w 0x221c210899703be 0x34c44480750cb6 0x1d7c01b801f1112 0x160c02f801d1056) (w 0x1e4044401f8046 0x13542af856309fe 0x160c011801f09ae 0x7441588870ebe)) (q (w 0x304a00fc07500be 0x5cc385867902fa 0x8e15181250ace 0x29d40f98a671656) (w 0x221c3af801f111e 0xdf403a801d1056 0x223200ec01d1056 0x62a00ec01d128a))) (q (q (w 0x2af4134401f8592 0xa7435c80c8806f 0x310c527404f8282 0x7600e886080ab) (w 0x8040e0800b0b99 0x81416484368017 0x1d60928c1680bf 0x215a003c0071141)) (q (w 0x290c43140898c0a 0xee01d8140811f 0x952048c11d0369 0xa944c1409b8396) (w 0x2a602e801c813b 0x139c27480c30539 0x30e6328502817f 0x32630981690e55))))) (q (q (q (q (w 0x20ba067c1830bb1 0x34e2e488191392 0x148a047c039011d 0x134c030889f1562) (w 0x396016805d003a 0x32ac08987c9077d 0xadc2bf867119c2 0x1f2427c857081cf)) (q (w 0x39c53e83a116a2 0x193402e8671082a 0xadc1ff857d052a 0x185432e8d210e4e) (w 0x105c4ec80b481cf 0x19c427c848b088a 0xb44fa88308243 0x5944ee8120825b))) (q (q (w 0x2a7412685e116a2 0xffc07385df0bae 0x1564393857d056e 0x39e30a8d210cba) (w 0x2414090c35114f9 0x242628683057e 0x48431c413b81ce 0x131430a86830b82)) (q (w 0xb409d80e70012 0x33c23580b481cf 0x47454f8a7d153a 0x19344b181ad0232) (w 0x2d630a857d01ce 0x13e45008b750265 0x6cc28b896900c6 0x13142cf85a3016a)))) (q (q (q (w 0x39c30a80830afa 0x254c18b40b5805a 0x7403e884a8233 0x39c306411d80ba) (w 0x17400e84d30c9a 0x4ce269860c8243 0x2d412081211095 0x4cc42540b581ce)) (q (w 0x193407380b5052a 0x2d630a805d003a 0x3da073c11b0c25 0x279c47940f7823a) (w 0xd4423411d8a4a 0x74292812f023a 0x17400e853b00ba 0x25d442340358c9a))) (q (q (w 0x4742ad8034823b 0x134c326805d003a 0x8c201ac05d003a 0xb0c47981218bda) (w 0x156c3238a4313fe 0x1d3c42c883709a6 0x193402e801d006a 0x1f4429403581ee)) (q (w 0x193401a80f79082 0xd605a805d003a 0x25c067816314f9 0xa7c1e78aaf11fa) (w 0x26f441640cf8c2a 0x193442084d3019e 0x2d402e801d10c6 0xb0c1a54133806a)))))))) (q (q (q (q (q (q (q (w 0x74269878b0c8e 0x484331413b80ba 0x14ec090ca4313fe 0x156409d88330e8e) (w 0x19341e780cf1a42 0xd41aa805d003a 0x2e409040cf8266 0xd5443484430ea6)) (q (w 0x2d401a805d003a 0x184a01ac133019e 0x26fc2dd84a714de 0x191c390822d03fa) (w 0xe1c2f680f90282 0xb0c331865f0712 0x74338883915d2 0x1934016875300ba))) (q (q (w 0x33c4348443006a 0xd602e85c30266 0x185405a8b4701c9 0x197a067cc39006a) (w 0x33c2f0802d1562 0x2d402e8035113e 0x2a3201ac02d1872 0x1d6a05ac43f01ce)) (q (w 0x1702067c02b134e 0xb432740e5805a 0x486016880281cf 0x2202099c02d1061) (w 0xb428c413b805a 0x55e0168874828b 0x21120adc02d113d 0xb444c4163805a)))) (q (q (q (w 0x5be016886682cb 0x206a0c1c02d1125 0xb45c2418b805a 0x676016834e8333) (w 0x32520d0c02d1461 0xb429841ad805a 0x1be016806e8367 0x5820a6c02d0299)) (q (w 0xb40304161805a 0x146016805080c3 0x3320dac02d1939 0xb463540cd805a) (w 0x32dc35e81ea805b 0xa9a068c06701a2 0x16d407a860f0c22 0x14d400e40f5887a))) (q (q (w 0x71e296801c8377 0x46c435862904fd 0x254c00e84d700ba 0xbec21e8a2113ca) (w 0x218c42e8327036a 0x3c202ec0b9104a 0x24d402e801d0c1e 0x176431885d13ca)) (q (w 0x1a020c0410315 0x352c04440b9995a 0x7266b2813a81e3 0x2220e5cd6702ad) (w 0xcec13a41df8daa 0xa6014828883d7 0xaea0f6c02b0539 0xb84071421991de))))) (q (q (q (q (w 0x88e28d82e481c7 0x2f2112c65b0a29 0x119c00e40018002 0x89e237801c817b) (w 0x72118c45f0039 0x15dc00e423b88da 0x9262bd801c8483 0x72126c4630039)) (q (w 0x50c00e41498292 0x956234801c8287 0x720a5c14b0039 0x14cc00e42578a5e) (w 0x97e2668410803b 0x2130c5610561 0x15d408f4001858e 0x2c7c08d8117023f))) (q (q (w 0x6642c5864d10d6 0x6d4412832706ba 0x201208dc85d00ba 0xb5419381df0006) (w 0x77e26983488333 0xacc18a8bbb0485 0x27ca132c05107ae 0x9a605483cf0f92)) (q (w 0x134c134862d01a9 0x35641388210152 0x35464689f30151 0x18b402840d59042) (w 0x193406a42698486 0x1d1c09881de81ab 0x251441941df905a 0x2a401a882f03be)))) (q (q (q (w 0x181c47840d581aa 0x9d6269818483bf 0x96206ac0d51049 0x2ec0f64277889e) (w 0xa064ce816484f3 0xa260e38cef0039 0x58a11cc2390ced 0x26c07142918ec2)) (q (w 0x15740ca40818102 0x2c7c0fd800a8137 0x6ca005c687137e 0x95a071c5e10cce) (w 0xc64090412f825e 0x131412085a28367 0x524124825683f7 0xa5e0b38372852b))) (q (q (w 0xa6616a83250081 0x5241b6818d0bb5 0x17841c980bd003a 0x198c33088370a76) (w 0x6d44bd80cd0006 0xa76423837b1042 0xa7614e89450369 0x123400484c50b45)) (q (w 0x90c0da81b104ca 0x2ffc23e80ec8013 0xe5448a84c707da 0x1d72076c3a5074e) (w 0x1c6c26286a702ce 0x6c44d185590b46 0x210408480090172 0x208412181b5053a)))))) (q (q (q (q (q (w 0x159c151400982c6 0x1c5c1e341098e96 0x1abc0848679010e 0x1b2c2e88b2d01f2) (w 0x299c3a58b2b024a 0x211c001832714ea 0x36e44208821048e 0x240da8051057e)) (q (w 0x58c0e58243062a 0x157429d81528213 0x91c156884682a7 0x3341fd83cf106e) (w 0xafc0848849006a 0x208402881b5062a 0x2600481630486 0x8ec084c241038d))) (q (q (w 0x91e11881c68397 0x36ea132c3a70659 0x116214ec2b904f6 0x4b400442a585de) (w 0x90c0d98132825b 0x99448a41b38012 0x2e3c0ad4243857e 0x6d402881b30486)) (q (w 0x9944d183fc84cb 0x6d418a80b900c2 0x29f404e80cc84cb 0x56c47782650356) (w 0x2409981830486 0x2e40da80510366 0x6ae52180a8813b 0x56c2f08183013a)))) (q (q (q (w 0x1440d981b50486 0x2e8c21d8066813b 0x2740d8850f053a 0x6cc0da841900de) (w 0xc044406f80a2 0x1be03789c2813b 0x9961e183c50371 0x94a06cc0d909f1)) (q (w 0x3344cb8263126e 0x16ac20c80d914fa 0x299c4aa854f0392 0x1d1c2f0865f0cc2) (w 0x6d40d982431066 0x2418d80d5106a 0x36e2066c06f00a2 0x20cc066882d145a))) (q (q (w 0xafc121806f0636 0x1440da83150bc2 0xfa037c1b30012 0x19dc488817b0516) (w 0x19e4512836104ba 0x7ec0b387c91046 0x1d3433184870aa6 0xee407688330cc2)) (q (w 0x6cc0da82690362 0xc6c3a380d5106a 0x20b201fc1c90012 0x2418d803f176a) (w 0x4bc51240cd8392 0xef433c85590aba 0x33441983951046 0x20d40da803f105a))))) (q (q (q (q (w 0xfe004831b01aa 0x20b43338bb51065 0xc5415f803f1b72 0xc6c03781b3036a) (w 0xfe0e480510012 0x153c1e185ef0371 0x198c33b8a6d090e 0x1d1c0d981050cc2)) (q (w 0xc6c06a8835105a 0x291c41940cd8012 0x6d445a8823019a 0xc6c06a883500de) (w 0xee413440cd8012 0xc6c06a88350cee 0x33606681b50012 0x29b42f7854f0545))) (q (q (w 0x168206cc6610cc6 0x9a41dc86790ab2 0x36441681b10a1e 0x6d430789451066) (w 0x1d1c06a88350366 0x33401f80090636 0xa7c05e8066807f 0xe1441180cd8bae)) (q (w 0x1d1c2f780f902a2 0x153c13181b881b3 0x49a097c65f0b5a 0x5ac09780d90c06) (w 0x13ec34881f314da 0x4144a2883302a6 0x36e4416874700de 0xc540d981b5057e)))) (q (q (q (w 0x35441a803f06f6 0xfe02880090636 0x20d401f8a5b024d 0xfe004831b01aa) (w 0x1be0ad809d0265 0x175a06cc23b02cd 0xfc0964127844e 0x31440fd8166825b)) (q (w 0x4bc1c9809c825f 0x18b4076815b0266 0xde40d8812d0152 0x6d418a80510366) (w 0x9944864051807e 0x2453389ff1656 0x4cc47781b3020a 0x56c03081830172))) (q (q (w 0x2a401f81b51362 0x19d2004c051025a 0x2a405c8009005a 0xfc0288061025a) (w 0x49c54f814a8013 0x2f42ee403f8286 0x2e65a1807a80a3 0x71a076c04d0455)) (q (w 0x235c48741278476 0x19ac13d81c704ae 0x1c04157412f8cce 0xaf436c8d4082a7) (w 0x17fc2878b071746 0x2e8a0bdc3c90362 0x24d20d9c1b10a1e 0x2f400e41b5805a))))))) (q (q (q (q (q (q (w 0x8ae1dc87448393 0x8b2084c2550211 0x30d4438422d860e 0x744be82568487) (w 0x9a65ba85dc84cb 0x297a0cbc3dd032d 0x2824333427b86ba 0x16aa145c4f90cd6)) (q (w 0xa2e1458419131a 0x20e214ecc35104d 0x5240c6429f8586 0x2f400e803f807e) (w 0xa9e5ba82888293 0x4b6054864d0259 0x68a00fc2c7003d 0x620d1c41b08ae))) (q (q (w 0x117400c42a98492 0x40e2658102855b 0x26bc5888abd0079 0x236a01ec4cb16ca) (w 0x4a2158c64708fe 0x70c1004129883e 0x2ac36d84788387 0x49a055c20502ee)) (q (w 0x265442441278ab2 0x264a100c88510b6 0x1564097416182c2 0x30d4436412f99d6) (w 0xae652d8b7c8567 0x31e2668541018d 0x217c266800f0525 0x4be145812f073a)))) (q (q (q (w 0x63e16481ed031d 0x382097c12f10d5 0x68c4dd85bb0ada 0x68e0ef84cd087a) (w 0x1652097cc39025d 0x9fc04c8209020e 0xabc16982d1007a 0x2d843238acd02ee)) (q (w 0x21c2658701133e 0x1d9461681fe807b 0x191a04cc6470066 0x5a083c1ef031e) (w 0x12a406440178a8e 0x15bc20482168193 0x5c2738523010e 0x14dc2ae84cd141e))) (q (q (w 0x77e326812e802f 0x354245829f0c8d 0x4bc1458671001e 0x3cc04c400f83be) (w 0x1066aa804081e7 0x16aa097c2a709e9 0x8cc15741df9166 0x9c4244811083df)) (q (w 0xf4c200420984d6 0x251400742178352 0x2f2c368884e801f 0x220c01c89c91026) (w 0x1c041b1426b801e 0x1c0418282a284e3 0x1d1c6de8b1f17a2 0x18fa145c00f1066))))) (q (q (q (q (w 0x3b40c682070182 0x30615f8335042e 0x3e2103c28b1069 0x2cac6178be9020e) (w 0x21dc1f482b0820f 0x2d5a145c00f198e 0xa2c47781070996 0x29f401f4107840e)) (q (w 0xb0c02c41438286 0x133406a80598c8e 0x81e00781070152 0x33e29f80cf0141) (w 0x2a429f80c70541 0xd4103803901aa 0xc9433440c7820e 0x141c1a6827f03ba))) (q (q (w 0xb0c16482050546 0x2cac3238b570e02 0x1c62083c691163e 0x3e437e81890096) (w 0x12e26a84d700ae 0x8bc0c4840d0a15 0x17143a280f90546 0x2cac27d80030ad6)) (q (w 0x9aa0c4cb570d22 0x92103c885006a 0x3845328699064e 0x47c151816b048a) (w 0x135426b85bb0c8a 0x2c7c595843d020e 0x220c43680258d22 0x3c2c5875b1052)))) (q (q (q (w 0x8be086829881c3 0x31c41480e1040d 0x2cac617818e81c3 0x8120c7c59d0c8e) (w 0x262c3438b97051a 0x132c0c7815a840f 0x38409d8133001e 0x3c617815a831f)) (q (w 0x7b42f7825a84ff 0x4ec0ad85af04fe 0x3c16b82c9058e 0x4ec099818f1326) (w 0x3c43440e181c2 0x228c6328102831f 0xe8c5074103801e 0x2ef402481b9003e))) (q (q (w 0x204c295821d0506 0x504001884f021a 0x1d6c53381250dc6 0x220c4148b2b14ea) (w 0xd4442885f001e 0x38443e886d04d6 0x17210ec0c71052 0xc427821d045e)) (q (w 0x38406388291106 0x21c0a940c7801e 0x132c58f8b0b0cf2 0x3c0ad818300c2) (w 0x2417d813b0266 0x31c0708007043a 0x31e10e80090c9a 0x73a070c2b70031)))))) (q (q (q (q (q (w 0x57c2d687db04c6 0x7ec095801882a7 0xcdc0d8850f0982 0x23ec043835a8257) (w 0x8763f485d6839f 0x31c26e858b0451 0xb641378646845f 0x87610e863884b7)) (q (w 0x162135c37f1641 0x17a02cc4d3001e 0x19d433b8b770302 0x1a443b78ca900d2) (w 0x9b213fc00f1146 0x3c3b7826b15ea 0x21dc285809484d7 0x2c7c40e876f19a6))) (q (q (w 0x1dbc010800f0c8a 0x16bc24285c304d6 0x3c419881d0f6a 0x207441984ef04fe) (w 0x32010c00f1146 0x1ca006c935151a 0x198446e867706b2 0x7dc0fa85ab0f02)) (q (w 0x256c2db867501a6 0xe441a882f1012 0x1d0c114881880e7 0x137403980391392) (w 0x1ce010858b018e 0x297c3838a070325 0x1c04102816902ee 0x1fc204ac64505a6)))) (q (q (q (w 0x30d408f80150256 0x162c3d88827087a 0x33ec4108b1f0d22 0x20d406388251012) (w 0x4ae0f7874481a7 0x47c0bd80150fe1 0x209c68f843d1042 0x2c7c404858b0f62)) (q (w 0x20d434888251046 0x622069c0c701a6 0x5ee26986470592 0x3820c4c0251099) (w 0x63412b863b0482 0x3940c48295007e 0x23bc001858b02f6 0xfe58f89c90bc2))) (q (q (w 0x162c01f80251021 0x1314070403f91de 0x3860c686390c76 0x96012804b020d) (w 0x137440781dd047e 0xfc27d8b2b0b16 0x1cc06988ef018e 0x23a4309403f8042)) (q (w 0x191c07c800d0e42 0x1bc459584d30b8a 0x382006c1dd1162 0x1374006829501ca) (w 0xc42d88ef0b86 0x21ac40f89c90bc2 0x1cc01080c7007e 0x2c02f400d81a6))))) (q (q (q (q (w 0x2c7c0ba86d716fa 0x19dc0c0820b0db6 0x32a444d80690cea 0x2e00788a30ede) (w 0x8650f86730d55 0x121401fcad50be1 0x70c0eb80710b5e 0x1c7c36b8021050e)) (q (w 0x47c0b48175022e 0x336c66988770b6a 0x2c7c34882110b16 0x1a44005800f0b86) (w 0x2e00782111146 0x5d438f801f007d 0x86007876f02d2 0x3c419800b0019))) (q (q (w 0x2c7c0bd82b88017 0x20d4114889c807f 0x19841318139007e 0x197c47785ad0fb6) (w 0xe42c580c709ba 0x6cc1c9403f8016 0x2f4228405f861e 0x95c00e87dd0482)) (q (w 0xa540a1818d00d3 0xa8c0e9801080e3 0x4659a8b1f09f6 0x44009c3850025) (w 0x5fc2638a4880e7 0x5ec14e40d38c7e 0x9cc1fd4117963e 0x6120bac33507a2)))) (q (q (q (w 0x19c0ba8821061a 0x18fc20e84c7098a 0x11c2618a7d0896 0x92c122870902a2) (w 0x47c30181f102d6 0x209c21e89350b76 0x1a4427d82bf0b16 0x622023c305163e)) (q (w 0x45c023800300e2 0xafc005858b11de 0x21e2023c03f001a 0x8cc161834d087a) (w 0x134c3238b5711d6 0x216c02f88070422 0x3400580c70006 0x1a202fc047106a))) (q (q (w 0x24d414a81430c06 0x17c43c800310b6 0xafc01f8047106a 0x2092006c00b001a) (w 0x6201fcb1f02f6 0x1564120867905da 0x219414a814304ae 0x209400182291096)) (q (w 0x21ac2c584dd007e 0x2c063800d11de 0x13ec59580248017 0x29943228106801b) (w 0x164054400d801a 0x27ca012c00b01aa 0x35405485ad0c62 0x2c01a80250072))))))))) (q (q (q (q (q (q (q (q (w 0x30c38082048017 0xb2400788a30ede 0x82012c64716ae 0x75c2d685af090a) (w 0x1dbc53581d50326 0x860078691163e 0x16ea01fc1c91a81 0x211c50e80790f3a)) (q (w 0x8442c8143007e 0x9426984d509ae 0x1dbc4ce890d1136 0x228c3488b1f112a) (w 0x3c0058833001e 0x9611d81ba8043 0x15c0b9811f1821 0x4c44ff824b007f))) (q (q (w 0x2c7c27d882d060a 0x2c4778835008f 0x1374006405f8042 0x1654510807480d3) (w 0x1d62fa814880e3 0x149a061c143071a 0x41e26c853b08b6 0x1c633c817d00e1)) (q (w 0x2c7c0348a750045 0xc1447780c709f6 0x23ac05a801e8047 0x14424401f8c8e) (w 0x50c03a80011a82 0x7c269804b04de 0x3e40a084dd0b86 0x96a000c1470e52)))) (q (q (q (w 0x109c2d6866103ae 0x29d453380f90002 0xc011889710b6 0x84477830500be) (w 0x6007800b018e 0x1c2002ca7510c5 0x92c0b9800d0ace 0x137418284fb000a)) (q (w 0x20940078869163e 0x2c06388ef10d6 0x8a444840018002 0x23bc02c80391486) (w 0x405480d5006a 0x606384dd0016 0x1603a81431a81 0x50c06180d90039))) (q (q (w 0x362f781708017 0xba200fc00f00dd 0x5dc5368179020e 0x14ec02b800d0e0e) (w 0x157433c85ed0bde 0x860078858801b 0x21da011c00f1039 0x3c451404b801e)) (q (w 0x166007889480af 0x201202fc00f1105 0x3c0ad4069801e 0x1c6007884680df) (w 0x1dba05ac00f1135 0x3c3ca40d5801e 0x41e0078cba81b3 0x319208bc00f1951))))) (q (q (q (q (w 0x3c5264131801e 0x5260078426828f 0x331a0adc00f0b19 0x3c1f44171801e) (w 0x5d6007825e82e7 0x14e20bcc00f07c5 0x3c362417b801e 0x5fe007821282fb)) (q (w 0x88a0c0c00f0379 0x3c08e4189801e 0x3e0078198823b 0x15740f980870019) (w 0xf242f183550186 0x28740b5400d94ea 0x340b1805b03e6 0x38c4778a7501f2))) (q (q (w 0x3603785ed0bde 0x341408a430015 0x60c099806f003e 0x5ba006c001000e) (w 0x1ba006c00d0002 0x3401a80e30356 0x592006c0010306 0x2c04e401f8452)) (q (w 0x2e000806f0266 0x4269895302ad 0x4003800b0ad6 0x23bc06384dd003e) (w 0x342c5813300de 0x3f454d400b8002 0x3b418983fb042e 0xafc19a83d10bfe)))) (q (q (q (w 0x6cc19b80fe803f 0xab202dc3c90362 0x21e14a81430396 0x2e000800b02dd) (w 0x4cc477822f00dd 0x2c01a8165001a 0x266c05a40018002 0x14ec0e7400b8262)) (q (w 0x984010400d8aba 0x8ec14b40c3909e 0x100207ec1430376 0x24d207fc1fb07a2) (w 0x65a0c9c04b022e 0x6412481a701f6 0x30d4426419788ba 0x69e61a804a8333))) (q (q (w 0x1240fb82850b79 0x19bc4214015802a 0x5621e80148093 0x20f441d81a31015) (w 0x6ae29d887c8347 0x3d20d9cb810555 0x34a442680f5823e 0x140068242837b)) (q (w 0x70e00182fb037a 0x72609880f50095 0x7240e1803905bd 0x5220e1c32705f6) (w 0x279416f885b000a 0x15c44b88790006 0x402e80090386 0x2c643a3804680bb)))))) (q (q (q (q (q (w 0x12023c05d106a 0x22414082fb001a 0x240b7806f0006 0x1c0c181330002) (w 0x143c2d34005808e 0x6c41e884c5018e 0x3600080090c5a 0x20042f0818d01a5)) (q (w 0x3c11482df0792 0xa6415f82170b16 0xc9c39f8069062a 0x3400480c709ba) (w 0x3600082990236 0x12007c3c90589 0x3d4413400d801a 0x41441a800905f6))) (q (q (w 0x1c6a023c00d0002 0x1406380470ab2 0x2882023c0010236 0x209c21e811f068e) (w 0x7a02ec58b0002 0x72c07080c10442 0xa8c0a888e114fa 0x2c7c02e856b0aea)) (q (w 0x2c643a383050d22 0x85c00687f1106a 0x46c0048041057e 0x418a8005008e) (w 0x31c02d809c801b 0x4cc03780010012 0x340b78005001a 0x3c2fa80d2803f)))) (q (q (q (w 0x63400180890792 0xafc10b813300de 0x6d400083150012 0xc8c0c5800702ae) (w 0x400f812102de 0xe002800d0266 0x6001812d0001 0x62001c57515b1)) (q (w 0x20f2002c2950396 0x14fc43e400984c2 0x9c2006ca430cbe 0xb54000400f97a2) (w 0x21ac1c08862803f 0x225a020c7531096 0xe0444840478022 0x16e0008c3f113a))) (q (q (w 0x210202ec53b0135 0x2cd40d9881719f6 0x3e426480368137 0x16ac1c28139083e) (w 0x276182865f0cc2 0xc7419782170159 0x2ec05f40c18002 0x133429f8749157a)) (q (w 0x1d341ba87488177 0x53c05640bf803e 0x31e00082bf056a 0x24344ff803f055d) (w 0xfe3a788531a52 0x34e05e8289036d 0x72c1e880e18cfa 0x29f414d87f50256))))) (q (q (q (q (w 0x419782fb155a 0x31dc007884e8237 0x1a4458f803f0236 0x13ec61f830510aa) (w 0xcbc17d874f10b6 0x49c33c403f8002 0x295208dc3b907a2 0x130c43881ad087a)) (q (w 0x13ec00181690e1a 0x47e0008b1f0d22 0x2f400c8249038d 0xcbc060867d056e) (w 0x46c00080390396 0x6cc04e8039023e 0x23bc03984fb060a 0x21f424c800e8237))) (q (q (w 0x2ddc04a823c801f 0x12542eb84190c06 0x19c33180bd02aa 0x5dc0a883850d6e) (w 0x1a4440980030546 0x2742f185e1163e 0x1cc27d83050366 0x2dfc001824a823f)) (q (w 0xafc15e811f024f 0x27401c80c1063a 0x6cc00784fb00e6 0x46c00083050d22) (w 0x2007c8ef007e 0x40410440d381a6 0x2e4403f8c7b00ce 0x29f453380a701a6)))) (q (q (q (w 0x30fc44e8aad112e 0x382053c001065e 0xf441978aad14fa 0x2274070c0010396) (w 0x46e000832f187e 0xafc40f801510f1 0x414d88070b16 0x5410b8052802b)) (q (w 0x29f4403823311d2 0xcbc556831d0536 0x2274053811b0002 0x3c477832f187e) (w 0x2ec58040158002 0x13c1d880371516 0xb4c07c81ed11d6 0x2af43238be916fe))) (q (q (w 0x3c00a848b110a 0x7c01f88ef060a 0x181c064400f81ce 0x1e410285b5143e) (w 0x2f941a983bb03fa 0x191c26b84d51196 0x31ea00ac2cb01de 0xcbc069807f026a)) (q (w 0x10fc05540378002 0x134c52f8647157a 0x19d453e8603006e 0x164098800b133a) (w 0xc041978aad01aa 0x401080570006 0x2c07081928017 0x69c0078057163e))))))) (q (q (q (q (q (q (w 0x25201bc00f00ae 0x17cc18082070252 0x2af458f82d30e02 0xdc02f81710c8e) (w 0x3c02b802101aa 0xdc5aa8070806f 0x3e007802100ae 0x19cc28140379096)) (q (w 0x71410283650b6a 0x16ea01fc647157a 0x140411e83670382 0x43c074803f0c8a) (w 0x5644318d430fee 0xe14331815d02aa 0xc0bb824b0d6e 0x1cc0d9809d0bc6))) (q (q (w 0xc1447784fb006e 0x40078b1f0d22 0x92c5bf885e806f 0xc1401b884b0006) (w 0x3c435800f11de 0x17dc2f2807a806f 0x89c05e80eb1402 0x63a01fc001038e)) (q (w 0x172007c00f006e 0x2c412b4037803e 0x19f40fd83d0809f 0x41978063035e) (w 0x90460f81ba80a7 0xc14129405d8106 0x2eb2041c01f00f3 0x210204ac0010676)))) (q (q (q (w 0x27647783e1045a 0x73421c894f0b59 0x274089848d0b3e 0xe0c0a086d3012a) (w 0x61c1dc83d70106 0x19841bd88f907f6 0x14ec2a1854511de 0xd401c80a90cbe)) (q (w 0xafc19d800f0c9a 0x206204ac001003e 0x136c28f85cb041a 0xd5c1ac86471576) (w 0x7344a78438814f 0x16ac2d6841909e2 0x1b4c053809d0536 0x198404183830282))) (q (q (w 0x14ec2a1854511de 0x2a432680950cbe 0x7c00780350072 0x3405440958002) (w 0x25400780350072 0x6c404f8378813b 0x83a04fc0010676 0x2612049c0010126)) (q (w 0x1a6c2ac84d30232 0x16b40e880ed0126 0xafc19d864d0152 0x24e0078001013e) (w 0x27e41b81851099 0x27c16582d30345 0x2a426980490c8e 0x23bc007864d006a))))) (q (q (q (q (w 0xe404a809d0126 0x218a024c00f006a 0x23c05440938a76 0x350c000408f801e) (w 0x5600a87f6812b 0x2760008c3f10a9 0x27e41b82751099 0x193404f80151071)) (q (w 0x254054867111de 0x3c01a8049011e 0x2a40bc865e802b 0x12401c8015001e) (w 0x28200ac00f006a 0x1f4038404991ce 0x84054864d00fb 0x2102007c015001e))) (q (q (w 0x532004c8490012 0x7b200ac1a90492 0x6aa047cabd05a6 0x1894427409f8a7e) (w 0x35c6b740a7909a 0x64412481230342 0xaf40fd83fd0032 0xcf402181b1056e)) (q (w 0x1fc00040ab8002 0xee433c8bb28177 0x3e40e982388193 0x15c098867881af) (w 0x3ae081807081d3 0x17c09180b702e9 0x3e6000829b0362 0xe0c535875b01ad)))) (q (q (q (w 0x56c2a482c10a9a 0xe45c0806b0cc2 0x205c19487fe81af 0x34e53e80d2821f) (w 0x29ac5c0873f0229 0xc843a581148227 0x44e5c08a6b0226 0x44c42083210ffd)) (q (w 0x2dd44eb411384fa 0x19840d685e10072 0x13f41bd839f03ca 0x49208ac0010202) (w 0x2e040cf8055166a 0x23bc08a80c314d6 0xcac37486ed0d9e 0x84417d800f020a))) (q (q (w 0x4bc0d64119803e 0xbca08dc001028a 0x47e0008b910512 0x34206bc1f301ad) (w 0xfe40f480a5089e 0x89c11d83d105e6 0x2960008b91023e 0x17d405e827713ad)) (q (w 0x35c052806300ca 0xc5408c811b0186 0x29600082bf001e 0x21e437489770249) (w 0x1dcc10881050656 0x9e44c740d1803e 0x5ec4428c61157a 0x34408d88070916)))))) (q (q (q (q (q (w 0x29442d8b81060a 0x46a052c2fb001e 0x92c5bf887d022a 0x214c3b18b350006) (w 0x5fa052c0a5112e 0x360433085e100a2 0x40427e837b1722 0x2e7a068c001001e)) (q (w 0x47c11382f1015e 0xcc2057c0011722 0x1440c6839b01f6 0x1942fa80bd153a) (w 0x30c06b80af00c6 0x294068800f062a 0x2dfc59a824a80c7 0x126443e88530e02))) (q (q (w 0x29447780d100c6 0x1ec12a828880c7 0xbcc15e81e70222 0x2ab45c88c7b00ce) (w 0x16c04e40658002 0xc54556806501a6 0x3c052806311de 0xe04061405b8002)) (q (w 0x23bc031810f00b6 0x191a02dc0a5001e 0x122c4428c61011e 0xca440380d106be) (w 0x216c40f8b81001e 0x16e052805b112e 0x86c4298013008d 0x2882009c05b11de)))) (q (q (q (w 0x6f4426867905fe 0x972023c00f1a52 0xcac0dc82cb077a 0x5ac04686e700aa) (w 0x11c5c0830114d6 0x7cc007810511de 0xc8441b4047803e 0x15600781130fea)) (q (w 0x1a4450e84a90279 0x210417e887115b6 0xa3a023c105008e 0x191c182897703fa) (w 0x10f45c082cb0b76 0x23bc42d88971092 0x84402a804710f2 0x23bc04d40478026))) (q (q (w 0x11c007859b01e2 0x4442740138026 0x23bc32f8c0d0a8a 0x402781ea8023) (w 0x54a023c053048e 0x27c41fd404f91de 0xca440340558c82 0x6c407f405b903e)) (q (w 0x23bc0654063857e 0x162c26e807f08ea 0x19600082bf0182 0x156330837b00a9) (w 0x4fc1e88241008d 0x1940008063145a 0x3c18a82bf0182 0xecc2d540478026))))) (q (q (q (q (w 0xafc060829b0022 0x4600080470026 0x19841bd822b027d 0x18e00082bf0182) (w 0xd1416882190a0d 0x181c304843d0c8e 0x180c31f8a7d113a 0x24d440384d3057e)) (q (w 0xc7418a8aad10f2 0x303444240658002 0x44031885b00ca 0x4c00780c1008e) (w 0x19e41004011857e 0x2e4426381a10ab2 0xa6c31683790772 0x44009800f062a))) (q (q (w 0x92405640478002 0xafc02682b5018e 0x17ec076404d8002 0x4fc0d483ed0336) (w 0xc54330837b11f2 0x1340078011057e 0x1360008013008e 0x18e0cc88ef00e5)) (q (w 0x44026804704fa 0x9041544011801e 0x6c426085a3008f 0x2e92026c001063a) (w 0x8c40dd805d0162 0x53400a83f70032 0xadc15e804700ce 0x176000804d00a6)))) (q (q (q (w 0x5f403581530cc1 0xc54026858b01c2 0x19600788ef09ba 0xc7407280c100a9) (w 0x16c032805d0002 0x4c0078315009a 0x27dc0d040558022 0xa6c15b80470156)) (q (w 0x131c05140658002 0x36e42008b910772 0x166c0d887b100ca 0x3c18a80551556) (w 0x15600080110026 0x33c436856b01e9 0x284159407f83b2 0xa6c03f408d923e))) (q (q (w 0x4c17d8055020a 0x18c02a407f8002 0x1fc008800f00b6 0x41414d808c80b7) (w 0x15402d8aab0b36 0x400780130022 0x4c401e890c8023 0x4140e480568027)) (q (w 0x156008803d85f6 0x15c02a8c350099 0x4400783150096 0xa6c0b8811c80ab) (w 0x8402a80d901d2 0x156000801100ae 0xc8403881f30015 0x15c007805500d2)))))))) (q (q (q (q (q (q (w 0x17a005c01100b2 0x1640f9800b0026 0x1a4190805701aa 0x2e008800f00aa) (w 0x171c16982d10549 0x10fc009c6470b56 0x4a02dc5030882 0x4e02d8573119a)) (q (w 0x16e0c68a7d0c7d 0x85c18e80530326 0x2c61a8001057e 0xc8401180710096) (w 0x15c02a80690652 0x2e00783150022 0x46005818f0082 0x42c01f85591441))) (q (q (w 0x24d412288650c06 0xc61f8b1f087a 0xc5442587f70602 0x2174000858b001e) (w 0x212a001c0011a86 0x21ac00188ef00e6 0x49a001c00b0022 0x247c425885f166a)) (q (w 0x63c005800310d6 0xdc43e40038016 0x128407c400b8142 0x1c419080688023) (w 0xfe2078000806f 0xa020c04704ad 0x290c07b40558c9a 0xe404a80550152)))) (q (q (q (w 0x82031c003006a 0x2a4031802180fa 0x1982031c0550006 0xdc01c8001187a) (w 0x3c18a803500c6 0x8da01bc0550006 0xc5405384d3026e 0x15400180a9001e)) (q (w 0x2a40108001006e 0x282001c0550006 0x212007c4e70056 0x30840a1803912aa) (w 0x414326803d019e 0xe3c19e8379021a 0x86000800313be 0xee433c855901f9))) (q (q (w 0xe3c0a188b70406 0x77a01bc0010006 0xda01ec03912aa 0xc086803d0092) (w 0x23f41e78d14807b 0x12600082bf071e 0x84024803d01d5 0xe3c0828379021a)) (q (w 0x400189df067a 0x1f6c0af80788043 0xd5401c806b0cc2 0xf600f88ef0006) (w 0x57c182897704a5 0x1ac1128bf319ce 0x2212024c01f0072 0x1d6a005c0a10016))))) (q (q (q (q (w 0x12401b800b11ce 0x762005c00306aa 0xff41dc80650e8a 0x1ec400581b10086) (w 0x277c19e838f020a 0x400180210036 0x40c61080708017 0x4001838f0286)) (q (w 0x13442a581da806f 0x2dc58884ed099e 0x6044c081d105f2 0x1640c48037016a) (w 0x12c02f8003071e 0x44032404b8002 0x1ec40b9804b0086 0x2c02b802300be))) (q (q (w 0xcf41c780210036 0x2e000800313be 0xdec1cc80750449 0x92008c0010006) (w 0xf7433c80190ab2 0xc0a183730772 0xe642fa80508033 0x33200dc25106d6)) (q (w 0x8611385d3007e 0x13e4132842b0295 0x40412c839900ea 0x62012c00101b6) (w 0xc0a1845d0022 0x1ac61f8146807f 0x80c01f80010087 0x41a08003004a)))) (q (q (q (w 0xe6403a806c804b 0xd040018bad06f6 0x180c010404b8002 0xfac33b81bb0322) (w 0x1d5c1b983b91226 0xc0a1801106ee 0x40a1801a8023 0x8600180110037)) (q (w 0x8400183550091 0x94025886b0043 0x72c0cb40258016 0x6fc32340498286) (w 0x16b418284c90052 0x1ac0af804f17d2 0x12400f80390cc2 0xc012858b0422))) (q (q (w 0x1405e81a48093 0x160008143003a 0x98c41d803b0c8d 0x13240f18425083e) (w 0x1544330815f0b56 0x19845f9806b009e 0xc00280390b16 0x960128049003b)) (q (w 0x63a01dc00b031d 0x217a012c00b004a 0x3a024c105019e 0x27c007c85f099a) (w 0xdec04986628097 0x41a0800b175a 0x2c082800e80a3 0x3e0128051013e)))))) (q (q (q (q (w 0x350c024c00b0091 0xec00780250002 0x9601f8042801f 0x1e441bd801b00d9) (w 0x36c00183330202 0x10e00780e70002 0x92028c00b10d5 0x402180510666)) (q (w 0x2c02180510042 0xe413484f8804b 0x36041bd86610bc2 0x406d84fd0202) (w 0x2c13d80248087 0x1784301821c80a3 0x14ec52189c100d6 0x14440f88971092))) (q (q (w 0x3c012804301ca 0x2c08280250096 0xc1aa8078804b 0x7c01c866111de) (w 0x19840af804f0aa2 0x162c00180870072 0x50c22e80188087 0x10c331806b06f6)) (q (w 0x94005886b0006 0x177401c85b08017 0x13cc20c8b750926 0x4040e88d810732) (w 0xc06d850f09fa 0x3c00580490002 0x350c012400b804a 0x12400e400f8002)))) (q (w 0xec007800b004a 0x290c4cb88908017 0x19841bd897903a2 0x2c01a80390152) (w 0x2a401c800d0002 0x6c00b006a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,180),(1,1523833),(2,129207717290074),(3,17046683768),(4,9371954912321430593590),(5,17046904953),(6,123155570991225),(8,345765935407834356612341012681811429367898),(9,2576138399117350065699241492701188),(10,8301989702403844407386),(11,572015433302630485),(13,129205166956634),(15,53),(16,5152286700545276947070366920941658),(17,11275305000),(19,869297544567791780),(20,22971509232241996432949276),(22,128651384258671),(23,50033483571225),(24,6510305350),(25,4698071091),(26,2089195),(27,628944572613886147040572555349),(28,15704498285),(30,15704498297),(31,581899526132270864248408580186),(32,123706736328794),(34,1076469725167837367),(35,123710024826970),(38,8301904129064732663898),(41,1013416031312650330),(43,17046683772),(44,15033401440),(45,1058460273453809820),(46,4564067105735816660588915030556762),(47,14228095060),(48,15033368671),(51,13691617436),(52,10201563160),(53,15704498268),(55,1015928),(56,12214829110),(58,129206375112794),(59,14497259628),(61,959373385405841557),(64,9371999935123900637343),(65,4612028325538065252356),(68,12483231802),(69,279253416218509337),(72,67707852614109071773253781),(74,15101239449),(75,7121285485099551572116),(76,3947986082825838510084),(84,2089050),(88,116558635663509),(89,10403119255),(90,15704490090),(92,64382458077957500022628501),(93,117111680147625),(95,37782289553226330508984324),(96,8301904128514506858605),(98,68725181661261),(100,9371900857581030277214),(103,954831846586884120),(106,1015813),(111,1058448728917385385),(112,71032693896565469297959002),(113,15704457325),(115,2080950),(118,6789194545579406164120),(121,3948013106074682318852),(126,8670969619876255588442),(131,1053942379638153340),(132,123708951257178),(134,954869236425367636),(139,128651384291439),(141,1008923427002843226),(144,10201530392),(149,38386752431498551831674905),(157,14228062292),(159,869299194305093801),(161,129205166891098),(162,15034163352),(165,873801142919979098),(169,32644539323341388957327364),(171,983112),(176,102266796179541),(177,12214796342),(178,15704457322),(179,113262651236539),(182,554655173086694864564186710164),(183,1572984),(192,14227955748),(193,15033368672),(197,11275272232),(199,1572988),(202,38388006895683750760710148),(206,64382384290980105672786084),(214,123159598104757),(218,128651384258633),(227,14899822682),(237,2804202359321729925138),(240,869297544567791779),(255,32341385360066470396182532),(266,69825095720985),(281,6107160601),(282,972894631259185314),(294,112713566543962),(328,819724959223734313),(386,1024045),(398,1013424828076974261),(439,1071986469458518211),(460,112162871140533),(495,53331817324575),(581,14228111443),(612,68726725189715),(638,959367338091905177),(695,8523571279),(840,1040431),(857,7121298999747328417952),(925,7121298996997744017558),(939,103366643802266),(1005,761933),(1115,869299194237984922),(1143,5),(1163,14966317166),(1175,12818833505),(1178,901193),(1179,69825498406967),(1192,8389484636),(1202,14966841471),(1227,8389484580),(1269,5503524886),(1307,123156108107928),(1349,8389484612),(1423,1040463),(1470,8523726939),(1504,954863187835650087),(1514,869299194237984938),(1552,869298094726373530),(1558,5503377443),(1562,8523571273),(1567,101167217483883),(1596,869298094457921700),(1608,1613989),(1720,869298094726373546),(1728,11476992165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2449439 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xb3c01883df03fd 0x1642698647185a 0x3406a80b500e2 0x2c01a864d0152) (w 0x33c61f887e801b 0x2a408283410002 0x2c01a800d012a 0x101c0ed400f8002)) (q (w 0x265c54582cf0b76 0x204c41e887f1782 0x14fc2a185450c8e 0x2a400780390cbe) (w 0x25424580350c9a 0x3e0058671001a 0x35405a80f300e1 0x254245800f00be))) (q (q (w 0x19340548671001a 0x2005c00b006a 0xe3c000400d8676 0x661798000801f) (w 0x200ec2f90001 0x22dc000402585e2 0xee06e80008063 0x2021c32f0001)) (q (w 0xe6400040498d66 0x13e0ce80008097 0x2028c1ad0001 0x7c014405581be) (w 0x18e27e80008053 0x2032c07b0001 0x9c000406d98f2 0x1ce5ea8000804f)))) (q (q (q (w 0x203cc1e10001 0x7c0ca407b863a 0x1f604b8000803f 0x203fc13f0001) (w 0x2440004085846a 0x605c8000810f 0x5b2046c1bf0051 0x2ec03383730076)) (q (w 0x15403a81430096 0xee001800b000a 0x28dc02440678072 0x39c0228c210182) (w 0x10ac232836f082e 0x1e405d807d0002 0x2c007800d057e 0xe400180550bc2))) (q (q (w 0x15bc348812a808b 0xc1aa886b0fee 0x21ac3fb82150016 0x19c02280558016) (w 0xfea022c039006a 0x3084059873b043e 0x9c007800b0792 0x1da033c003001a)) (q (w 0x54a03bc00b028a 0x191c03b858b09a6 0xc142d68029037e 0x23bc330815f0fb6) (w 0x11410884dd0cbe 0xac24280be8053 0xd5433184e704ce 0xae266853f0006))))) (q (q (q (q (w 0x1161e5824f00e5 0x154447780830cc1 0xc1aa865f0aa6 0x156406440738072) (w 0x50c07e8c210062 0x1de001800b001e 0xae29f802b0cbd 0xc014810d00ee)) (q (w 0xa4001810d00e6 0x1401f886a80e7 0x1de01480730006 0x6c03b801110d5) (w 0xa40018055000a 0x234323401180e6 0x132406283050b5a 0x197c330885f02be))) (q (q (w 0xe403980290422 0xac05440118022 0x4442f8003021a 0x44054802b0052) (w 0x35c46c0806c8023 0xa6073801b801e 0x92036c0110006 0xdcc6c0804f0622)) (q (w 0x1d40a1804b06ee 0x440368055004b 0xfc010404b8006 0x7e404540218096) (w 0x19e4004881f100e 0xc42ac80470772 0x3c02280fd1842 0x50c005804b0022)))) (q (q (q (w 0x8443540098006 0x2600180050012 0x2c7c34882150255 0xd5401587fb110a) (w 0x12c004800b0006 0xd540414009807a 0xd401c86610006 0x2a432f85450a86)) (q (w 0x2401a803911de 0xc01d80248013 0x2c46c0801c8023 0xc6108d710086) (w 0x1d5c020401d8016 0x4401d80288043 0x39a008c0350006 0x1a2012c03500ce))) (q (q (w 0x4401a8057042a 0xc00d80710016 0x240c78009004a 0x9610a80708023) (w 0x1941268917038d 0x3403c80bb0032 0x440548057022e 0xae001800f0012)) (q (w 0x6c2db81f900e1 0x45c001802b0046 0x2400880a900ae 0x52c08481668047) (w 0x3c010807900fe 0x24011818e8043 0x15c08b8b7c8047 0x8cc0ff402b8012)))))) (q (q (q (q (q (w 0x191c1668033059e 0x2c03480d509a6 0xac32680710012 0x2400880b50046) (w 0x16400b80368023 0x2402b801100be 0xf2403f40178b86 0x76001800f003a)) (q (w 0x1a400b8005004a 0x2402b80110016 0x7440c040038006 0x7c400682bf01da) (w 0x4400585b7020e 0xc05a8057022e 0x63c008801d0012 0xbc04c40038012))) (q (q (w 0x2d405484cd01aa 0xc01a864d00e2 0x24034801100be 0x9340e340038016) (w 0x2e001806e8013 0x46c0318c9100a1 0x1c030801e8023 0x2c0c1813b0a92)) (q (w 0x46008800311de 0x2240c18937000d 0x46001801102c6 0x21c00489650091) (w 0x1d404280010102 0x1e401380bb0032 0x440078007001a 0x600880290006)))) (q (q (q (w 0xc2004c06b0015 0x15240048143125e 0x60c00880010276 0x6001800b000e) (w 0xc0ab80e10369 0xc000800701ce 0x62c00d82908013 0x24002802102ca)) (q (w 0x260018001000e 0x5402d82bf00b9 0x10c026807b00a6 0xb42658012801b) (w 0x1c006816501c6 0x224004813b0002 0x4ea006c8ef0006 0xc006800902c2))) (q (q (w 0xb449a81568013 0x40048003000a 0x592000c003000e 0x26005800592a2) (w 0x1c0018c3502ad 0xc0b780030002 0x55a003c64d0003 0xd4002400d93d6)) (q (w 0x405481830a76 0x1604a800b0006 0x1c0b180ef0019 0x2a426980050242) (w 0x22002c0030002 0xc054813b0a7e 0x401a80050016 0x0))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h43 h44 h50 h51 h52 h58 h59 h61 h64 h100 h110 h114 h120 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2449439 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4027,(R u1 Z6 1),(R u1 Z6 1)⟩,Z919,(R Z1638 u128 128),(R Z2804 u114 114)⟩,⟨⟨(R u71 Z311 71),Z4120,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1116 7),(R u6 Z1921 6),(R u123 Z3255 123)⟩,⟨(R Z525 u107 107),Z1334,(R u43 Z2185 43),Z3663⟩,⟨(R u7 Z706 7),Z1488,Z2422,Z3944⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4048,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z981,Z1704,Z2847⟩,⟨⟨(R u1 Z376 1),Z4166,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1153 71),(R u7 Z1973 7),Z3375⟩,⟨Z569,Z1385,Z2283,Z3818⟩,⟨(R Z763 u32 32),Z1519,(R (R Z2484 u110 110) u128 128),Z3962⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4069,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1032,(R u51 (R u43 Z1763 43) 51),(R (R u120 Z2910 120) u128 128)⟩,⟨Z433,Z1210,(R Z2034 u56 56),Z3427⟩,⟨Z613,Z1415,Z2336,Z3904⟩,⟨(R u1 Z804 1),Z1550,(R (R (R Z2697 u100 100) u114 114) u115 115),Z3984⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4093 u32 32),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1073 6),Z1881,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z469,Z1286,Z2124,Z3524⟩,⟨(R u70 Z661 70),(R (R Z1450 u61 61) u157 157),(R u43 Z2388 43),Z3922⟩,⟨Z866,Z1575,Z2753,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4032,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z947 u115 115),(R u1 Z1647 1),(R u51 Z2819 51)⟩,⟨⟨Z315,Z4135,Z315,Z315⟩,(R u7 Z1124 7),(R u70 Z1935 70),Z3318⟩,⟨Z530,(R (R Z1345 u59 59) u155 155),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3689⟩,⟨(R u71 Z721 71),Z1500,(R Z2434 u107 107),Z3948⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4052,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z997,Z1715,(R u120 Z2889 120)⟩,⟨(R u1 Z383 1),Z1163,(R u7 Z1978 7),Z3382⟩,⟨Z577,Z1395,(R (R Z2302 u61 61) u173 173),Z3824⟩,⟨Z775,Z1525,(R u50 Z2560 50),Z3970⟩⟩,⟨⟨⟨Z161,Z4076,Z161,Z161⟩,Z1039,Z1812,(R u123 (R u121 Z3026 121) 123)⟩,⟨Z442,(R u57 Z1226 57),(R Z2059 u100 100),Z3446⟩,⟨Z622,Z1419,Z2341,Z3908⟩,⟨(R u65 Z821 65),Z1561,(R (R (R Z2722 u49 49) u61 61) u181 181),Z3988⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z4100 u32 32),(R u7 Z292 7),(R u7 Z292 7)⟩,(R u70 Z1086 70),Z1889,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R u43 Z478 43),(R (R Z1294 u58 58) u154 154),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3582⟩,⟨(R u70 Z673 70),(R (R Z1454 u61 61) u157 157),(R u43 Z2393 43),Z3930⟩,⟨Z882,Z1583,Z2761,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4036 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,Z951,(R (R Z1661 u49 49) u161 161),(R u51 Z2824 51)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4142,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1130 7),(R u70 Z1947 70),Z3323⟩,⟨(R (R Z551 u44 44) u140 140),(R u123 Z1355 123),Z2265,Z3746⟩,⟨(R u71 Z729 71),Z1509,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3952⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4060,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1001,(R (R Z1745 u100 100) u114 114),(R u120 Z2897 120)⟩,⟨(R u65 Z399 65),(R u120 Z1193 120),(R u71 Z1999 71),Z3388⟩,⟨Z590,Z1403,(R (R Z2326 u110 110) u125 125),Z3868⟩,⟨Z784,Z1530,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3976⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4081,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1048,(R (R (R Z1825 u44 44) u52 52) u164 164),Z3052⟩,⟨Z453,(R u57 Z1234 57),(R u57 Z2074 57),Z3488⟩,⟨Z633,Z1425,Z2346,Z3912⟩,⟨Z845,Z1565,Z2730,(R Z3992 u100 100)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z4105 u100 100),(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1095 70),(R Z1900 u69 69),Z3211⟩,⟨(R u43 Z490 43),(R (R Z1317 u89 89) u122 122),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3602⟩,⟨(R u7 Z691 7),(R (R Z1476 u89 89) u125 125),Z2398,Z3936⟩,⟨Z898,Z1618,(R Z2777 u56 56),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4043,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z975 u52 52) u148 148),Z1693,(R u120 Z2836 120)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4159,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1146 71),(R u7 Z1965 7),Z3351⟩,⟨Z560,Z1378,(R (R Z2274 u100 100) u107 107),Z3811⟩,⟨Z739,Z1513,Z2466,(R Z3956 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4064 u32 32),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1019,(R u43 Z1751 43),(R (R u120 Z2906 120) u128 128)⟩,⟨Z424,Z1200,Z2005,Z3415⟩,⟨(R Z602 u5 5),Z1408,Z2331,Z3900⟩,⟨Z792,Z1534,(R (R (R u51 (R Z2617 u49 49) 51) u52 52) u179 179),Z3980⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4088,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1057,(R Z1874 u5 5),(R (R Z3104 u122 122) u128 128)⟩,⟨Z460,Z1274,(R u57 Z2081 57),Z3505⟩,⟨(R u6 Z648 6),Z1430,Z2382,(R Z3916 u100 100)⟩,⟨Z856,Z1570,(R (R Z2748 u113 113) u125 125),Z3998⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4112 u100 100),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1102 70),(R u6 Z1914 6),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z503,(R Z1321 u122 122),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3613⟩,⟨(R u7 Z700 7),(R (R Z1480 u89 89) u125 125),Z2411,Z3940⟩,⟨(R u51 Z907 51),Z1634,Z2787,(R Z4020 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4029,(R u1 Z9 1),(R u1 Z9 1)⟩,Z925,(R Z1639 u128 128),Z2806⟩,⟨⟨(R u71 Z312 71),Z4121,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1118 7),(R u6 Z1923 6),(R u123 Z3256 123)⟩,⟨(R Z526 u107 107),Z1336,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3665⟩,⟨(R u71 Z714 71),Z1490,Z2424,Z3945⟩⟩,⟨⟨⟨Z35,Z4049,Z35,Z35⟩,Z986,(R u50 Z1705 50),(R Z2858 u115 115)⟩,⟨⟨(R u1 Z377 1),Z4167,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1155 71),(R u7 Z1974 7),Z3376⟩,⟨Z574,Z1389,(R (R Z2297 u61 61) u173 173),Z3820⟩,⟨Z769,Z1520,(R (R Z2485 u110 110) u128 128),Z3963⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4072,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1034,(R (R (R Z1796 u100 100) u107 107) u115 115),(R (R u120 Z2911 120) u128 128)⟩,⟨Z434,(R u57 Z1220 57),(R Z2035 u56 56),Z3441⟩,⟨Z616,Z1416,Z2337,Z3905⟩,⟨(R u1 Z806 1),Z1552,Z2700,Z3985⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4094 u32 32),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1074 6),Z1883,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z472,(R (R Z1291 u58 58) u154 154),Z2126,Z3546⟩,⟨(R u70 Z664 70),(R (R Z1451 u61 61) u157 157),(R u43 Z2389 43),Z3923⟩,⟨Z872,Z1576,(R u50 Z2758 50),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4033,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z948 u115 115),(R u1 Z1649 1),Z2820⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4137,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1126 7),(R u70 Z1938 70),Z3319⟩,⟨Z535,(R (R Z1346 u59 59) u155 155),(R (R (R u43 Z2196 43) u59 59) u171 171),Z3690⟩,⟨(R u71 Z723 71),(R Z1502 u32 32),Z2435,Z3949⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4054,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z998,Z1724,(R u120 Z2891 120)⟩,⟨(R u1 Z385 1),(R (R Z1187 u32 32) u56 56),(R u71 Z1988 71),Z3384⟩,⟨Z578,(R Z1396 u32 32),Z2317,Z3825⟩,⟨Z777,Z1526,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3973⟩⟩,⟨⟨⟨Z162,(R Z4077 u32 32),Z162,Z162⟩,Z1041,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u123 (R u121 Z3029 121) 123)⟩,⟨Z443,(R u57 Z1229 57),(R u57 (R u43 Z2067 43) 57),Z3470⟩,⟨Z625,Z1420,Z2342,Z3909⟩,⟨(R u65 Z824 65),Z1562,(R (R (R Z2725 u49 49) u61 61) u181 181),(R Z3989 u32 32)⟩⟩,⟨⟨⟨(R u7 Z294 7),(R Z4101 u32 32),(R u7 Z294 7),(R u7 Z294 7)⟩,(R u70 Z1089 70),Z1890,(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128)⟩,⟨Z480,(R (R Z1295 u58 58) u154 154),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3585⟩,⟨(R u70 Z676 70),Z1457,(R u43 Z2394 43),Z3933⟩,⟨(R Z894 u114 114),Z1585,Z2762,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4037,(R u65 Z23 65),(R u65 Z23 65)⟩,Z953,(R u65 Z1670 65),(R Z2830 u56 56)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4144,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1139 71),(R u70 Z1950 70),Z3325⟩,⟨(R (R Z552 u44 44) u140 140),(R Z1369 u89 89),Z2268,Z3749⟩,⟨(R u71 Z730 71),Z1510,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3953 u32 32)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4061,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1002,Z1746,(R u120 Z2898 120)⟩,⟨(R u65 Z405 65),Z1194,(R u71 Z2000 71),Z3390⟩,⟨Z596,Z1404,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3896⟩,⟨Z786,Z1531,(R u51 Z2613 51),Z3977⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4082,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1051 u69 69),Z1852,(R u123 Z3086 123)⟩,⟨Z454,(R u57 Z1235 57),(R u57 (R u43 Z2076 43) 57),Z3491⟩,⟨(R u6 Z641 6),Z1426,Z2348,(R Z3913 u32 32)⟩,⟨Z847,Z1566,Z2736,Z3993⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4108 u100 100),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1097 70),(R Z1901 u69 69),Z3231⟩,⟨(R u43 Z493 43),(R (R Z1318 u89 89) u122 122),(R (R Z2165 u105 105) u110 110),Z3606⟩,⟨(R u7 Z694 7),(R (R Z1477 u89 89) u125 125),(R u43 Z2399 43),Z3937⟩,⟨Z900,Z1621,(R u120 Z2781 120),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4045,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z976 u52 52) u148 148),Z1695,(R u120 Z2840 120)⟩,⟨⟨Z368,Z4160,Z368,Z368⟩,(R u71 Z1148 71),(R u7 Z1967 7),Z3352⟩,⟨Z565,Z1379,Z2276,Z3813⟩,⟨Z746,Z1514,Z2470,Z3957⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4065 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1025 u5 5),(R u51 Z1752 51),(R (R u120 Z2907 120) u128 128)⟩,⟨Z425,(R u120 Z1202 120),Z2011,Z3417⟩,⟨Z609,Z1412,Z2332,Z3901⟩,⟨(R u1 Z795 1),Z1546,(R (R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59) u179 179),Z3981⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4089,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1063 6),(R Z1875 u5 5),Z3158⟩,⟨Z463,Z1275,(R u57 Z2083 57),Z3517⟩,⟨(R u6 Z650 6),Z1431,(R u43 Z2383 43),Z3917⟩,⟨(R u50 Z858 50),Z1571,(R Z2750 u125 125),Z3999⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4114,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1103 70),(R u6 Z1915 6),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z506,Z1322,(R (R Z2169 u110 110) u122 122),Z3635⟩,⟨(R u7 Z701 7),Z1481,Z2412,Z3941⟩,⟨(R u51 Z911 51),(R Z1635 u128 128),Z2788,Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4030,(R u1 Z10 1),(R u1 Z10 1)⟩,Z926,Z1640,(R u51 Z2817 51)⟩,⟨⟨(R u71 Z313 71),Z4122,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1120 7),(R u6 Z1924 6),(R (R Z3261 u125 125) u128 128)⟩,⟨Z527,Z1339,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3668⟩,⟨(R u71 Z717 71),Z1491,(R Z2430 u107 107),Z3946⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4050 u32 32),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z992,(R u50 Z1707 50),(R u120 Z2886 120)⟩,⟨(R u1 Z379 1),(R u71 Z1156 71),(R u7 Z1976 7),Z3378⟩,⟨Z575,Z1390,(R (R Z2299 u61 61) u173 173),Z3821⟩,⟨Z771,Z1522,(R Z2486 u128 128),Z3964⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4074,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1035,(R (R (R Z1797 u100 100) u107 107) u115 115),(R u57 Z2928 57)⟩,⟨Z437,(R u57 Z1223 57),(R u120 Z2045 120),Z3443⟩,⟨Z618,Z1417,Z2339,Z3906⟩,⟨(R u1 Z809 1),Z1553,Z2704,Z3986⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4097 u32 32),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1076 6),Z1884,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z474,(R (R Z1292 u58 58) u154 154),Z2135,Z3550⟩,⟨(R u70 Z667 70),(R (R Z1452 u61 61) u157 157),Z2390,Z3924⟩,⟨Z873,Z1581,(R u50 Z2759 50),Z4010⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4034,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z949 u115 115),(R u1 Z1653 1),Z2821⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4138,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1127 7),(R u70 Z1941 70),Z3320⟩,⟨Z538,(R (R Z1347 u59 59) u155 155),Z2261,Z3696⟩,⟨(R u71 Z726 71),(R Z1505 u32 32),Z2437,Z3950⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4055,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z999,(R (R Z1742 u100 100) u114 114),(R u120 Z2892 120)⟩,⟨(R u1 Z386 1),Z1190,(R u71 Z1993 71),Z3385⟩,⟨Z579,(R Z1400 u32 32),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3854⟩,⟨Z778,Z1528,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3974⟩⟩,⟨⟨⟨Z164,(R Z4078 u100 100),Z164,Z164⟩,Z1043,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u123 (R u121 Z3038 121) 123)⟩,⟨Z450,(R u57 Z1231 57),(R u57 Z2070 57),Z3472⟩,⟨(R Z627 u69 69),Z1421,Z2343,Z3910⟩,⟨(R u65 Z830 65),Z1563,(R (R (R Z2726 u49 49) u61 61) u181 181),(R Z3990 u32 32)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z4102 u100 100),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1091 70),Z1892,(R (R (R Z3208 u110 110) u125 125) u128 128)⟩,⟨(R u43 Z481 43),Z1307,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3586⟩,⟨(R Z682 u110 110),Z1462,(R u43 Z2395 43),Z3934⟩,⟨(R Z896 u114 114),Z1586,(R u50 Z2770 50),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4039,(R u65 Z25 65),(R u65 Z25 65)⟩,Z954,(R u65 Z1673 65),(R u120 Z2834 120)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4145,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1142 71),(R Z1952 u110 110),Z3327⟩,⟨(R (R Z553 u44 44) u140 140),Z1375,(R (R Z2271 u100 100) u107 107),Z3756⟩,⟨(R u71 Z732 71),Z1511,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3954 u32 32)⟩⟩,⟨⟨⟨Z88,Z4062,Z88,Z88⟩,Z1003,(R u43 Z1748 43),(R u120 Z2901 120)⟩,⟨(R (R Z417 u89 89) u105 105),(R u120 Z1196 120),(R u71 Z2003 71),Z3412⟩,⟨Z599,Z1406,(R (R Z2328 u105 105) u125 125),Z3897⟩,⟨Z787,Z1532,(R (R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59) u179 179),Z3978⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4085,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1053 u69 69),Z1860,(R u123 Z3087 123)⟩,⟨Z457,Z1269,(R u57 (R u43 Z2078 43) 57),Z3495⟩,⟨(R u6 Z642 6),Z1428,Z2351,(R Z3914 u32 32)⟩,⟨(R u50 Z849 50),Z1567,Z2742,Z3994⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4110 u100 100),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1099 70),Z1905,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z495,(R (R Z1319 u89 89) u122 122),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3610⟩,⟨(R u7 Z695 7),(R Z1478 u125 125),(R u43 Z2401 43),Z3938⟩,⟨(R u51 Z902 51),Z1625,(R u120 Z2782 120),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4046,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z977 u52 52) u148 148),(R u50 Z1696 50),(R u120 Z2841 120)⟩,⟨⟨(R u1 Z370 1),Z4161,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1150 71),(R u7 Z1968 7),Z3372⟩,⟨Z566,Z1383,Z2280,Z3816⟩,⟨Z752,Z1517,Z2479,Z3958⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4066,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1027 u5 5),(R u51 (R u43 Z1754 43) 51),(R u120 Z2908 120)⟩,⟨Z428,(R u120 Z1204 120),Z2016,Z3424⟩,⟨Z610,Z1413,Z2333,Z3902⟩,⟨(R u1 Z798 1),Z1547,(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179),Z3982⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z4090 u32 32) u100 100),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1067 6),(R Z1876 u5 5),Z3178⟩,⟨Z466,Z1277,Z2117,Z3519⟩,⟨(R u6 Z651 6),Z1434,Z2385,Z3918⟩,⟨(R u50 Z860 50),Z1572,(R (R Z2751 u113 113) u125 125),Z4000⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4115,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1105,(R u6 Z1918 6),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨(R Z522 u107 107),Z1327,(R u43 Z2181 43),Z3641⟩,⟨(R u7 Z703 7),Z1486,Z2416,Z3942⟩,⟨(R u51 Z913 51),(R Z1636 u128 128),(R u120 Z2793 120),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4031,(R u1 Z15 1),(R u1 Z15 1)⟩,Z929,(R u1 Z1644 1),(R u51 Z2818 51)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4132,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1122 7),(R u6 Z1925 6),Z3317⟩,⟨Z528,(R (R Z1344 u59 59) u155 155),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3670⟩,⟨(R u71 Z720 71),Z1499,(R Z2433 u107 107),Z3947⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4051 u100 100),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z995,(R u50 Z1710 50),(R u120 Z2888 120)⟩,⟨(R u1 Z382 1),Z1158,(R u7 Z1977 7),Z3380⟩,⟨Z576,Z1391,(R (R Z2300 u61 61) u173 173),Z3823⟩,⟨Z772,Z1523,(R (R Z2487 u110 110) u128 128),Z3969⟩⟩,⟨⟨⟨Z141,Z4075,Z141,Z141⟩,Z1037,Z1806,(R (R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z440,(R u57 Z1225 57),(R u120 Z2051 120),Z3445⟩,⟨Z619,Z1418,Z2340,Z3907⟩,⟨(R (R Z814 u49 49) u145 145),(R Z1555 u32 32),(R (R (R Z2721 u49 49) u61 61) u181 181),Z3987⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4099 u32 32),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1077 6),Z1886,(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128)⟩,⟨Z477,(R (R Z1293 u58 58) u154 154),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3581⟩,⟨(R u70 Z670 70),(R (R Z1453 u61 61) u157 157),Z2392,Z3929⟩,⟨Z876,Z1582,(R u50 Z2760 50),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4035 u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z950 u115 115),(R u1 Z1655 1),(R u51 Z2823 51)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4139,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1129 7),(R u70 Z1944 70),Z3321⟩,⟨(R (R Z550 u44 44) u140 140),(R (R Z1348 u59 59) u155 155),Z2262,Z3743⟩,⟨(R u71 Z727 71),Z1508,Z2439,Z3951⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4058,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1000,(R (R Z1743 u100 100) u114 114),(R u120 Z2895 120)⟩,⟨(R u65 Z396 65),Z1191,(R u71 Z1994 71),Z3386⟩,⟨Z580,Z1402,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3866⟩,⟨Z781,Z1529,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3975⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4079,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1045,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u123 (R (R Z3050 u107 107) u115 115) 123)⟩,⟨Z451,(R u57 Z1232 57),(R u57 Z2072 57),Z3473⟩,⟨(R Z628 u69 69),Z1423,Z2345,Z3911⟩,⟨(R (R Z840 u89 89) u113 113),Z1564,Z2729,(R Z3991 u100 100)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z4104 u100 100),(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1093 70),Z1895,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R u43 Z484 43),Z1312,Z2158,Z3598⟩,⟨Z686,Z1468,Z2396,Z3935⟩,⟨(R Z897 u114 114),Z1616,(R u50 Z2771 50),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4040,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z973 u52 52) u148 148),(R (R Z1687 u105 105) u113 113),(R u120 Z2835 120)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4146,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1144 71),Z1958,Z3328⟩,⟨Z557,Z1377,(R (R Z2273 u100 100) u107 107),Z3810⟩,⟨Z735,Z1512,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3955 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4063,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1004,(R u51 Z1749 51),(R u120 Z2904 120)⟩,⟨Z421,(R u120 Z1198 120),(R u71 Z2004 71),Z3413⟩,⟨(R Z601 u5 5),Z1407,Z2330,Z3899⟩,⟨Z790,Z1533,(R (R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59) u179 179),Z3979⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4087,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1055 u69 69),Z1869,(R u123 Z3088 123)⟩,⟨Z459,Z1271,(R u57 (R u43 Z2080 43) 57),Z3501⟩,⟨(R u6 Z647 6),Z1429,Z2353,(R Z3915 u100 100)⟩,⟨(R u50 Z854 50),Z1569,(R (R Z2747 u113 113) u125 125),Z3997⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4111 u100 100),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1100 70),(R u6 Z1912 6),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z501,(R (R Z1320 u89 89) u122 122),(R (R Z2167 u105 105) u122 122),Z3611⟩,⟨(R u7 Z697 7),(R (R Z1479 u89 89) u125 125),Z2410,Z3939⟩,⟨(R u51 Z905 51),Z1627,(R u120 Z2783 120),(R Z4019 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4047,(R u65 Z33 65),(R u65 Z33 65)⟩,Z978,(R u50 Z1701 50),Z2846⟩,⟨⟨(R u1 Z373 1),Z4165,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1152 71),(R u7 Z1971 7),Z3373⟩,⟨Z568,Z1384,Z2281,Z3817⟩,⟨(R Z760 u32 32),Z1518,(R (R Z2482 u110 110) u128 128),Z3961⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4068,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1028 u5 5),(R u51 (R u43 Z1760 43) 51),(R (R u120 Z2909 120) u128 128)⟩,⟨Z431,(R u120 Z1207 120),Z2022,Z3425⟩,⟨Z612,Z1414,Z2335,Z3903⟩,⟨(R u1 Z800 1),Z1549,(R u120 Z2691 120),Z3983⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4091 u32 32),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1071 6),Z1880,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z468,Z1280,Z2122,Z3521⟩,⟨(R u6 Z653 6),Z1440,(R u43 Z2387 43),Z3921⟩,⟨(R u50 Z863 50),Z1573,(R (R Z2752 u113 113) u125 125),Z4005⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4118,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1110,(R u6 Z1920 6),(R u123 Z3254 123)⟩,⟨(R Z524 u107 107),Z1328,(R u43 Z2183 43),Z3661⟩,⟨(R u7 Z704 7),Z1487,Z2418,Z3943⟩,⟨(R u51 Z916 51),(R Z1637 u128 128),(R u120 Z2794 120),Z4024⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
