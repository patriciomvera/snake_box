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
private def s2449439 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 116558433779736) (lf 155655) (lf 155655)) (lf 819750800968704134) (lf 869299194305118384) (lf 130857723322538)) (node (node (lf 1695879) (lf 136354475212896) (lf 1695879) (lf 1695879)) (lf 11879702699) (lf 6241755211) (lf 8389492796)) (node (lf 1253401) (lf 105015642742935) (lf 119311307415701) (lf 3309873)) (node (lf 14966595743) (lf 68723570860061) (lf 6510338079) (lf 16912449541))) (node (node (node (lf 1089541) (lf 138549740404776) (lf 1089541) (lf 1089541)) (lf 8560118009301034123400) (lf 1613893) (lf 139104127639757)) (node (lf 1812111379) (lf 11879702697) (lf 5436465223) (lf 17114718431)) (node (lf 7969822190145161576584) (lf 101717107974313) (lf 15101272277) (lf 3244363)) (node (lf 106113677893785) (lf 139101174472885) (lf 140202699612319) (lf 12483354682))) (node (node (node (lf 1368199) (lf 123157516910646) (lf 1368199) (lf 1368199)) (lf 129205167055019) (lf 15638077637) (lf 16040943791)) (node (lf 29139004497941) (lf 92484965266054652776169490) (lf 14966972615) (lf 3178765)) (node (lf 120409073868947) (lf 136901614182553) (lf 423388948615282762) (lf 3309935)) (node (lf 11476967587) (lf 69823216672815) (lf 1013431976446263456) (lf 17046757502))) (node (node (node (lf 1286277) (lf 15705047146) (lf 1286277) (lf 1286277)) (lf 12685025453) (lf 12175256455500821782594) (lf 1071986469257216176)) (node (lf 7822122132367603810436) (lf 846777897163456660) (lf 5704933395) (lf 3227927)) (node (lf 12684894365) (lf 279256166205571098) (lf 51133398294557) (lf 12214255621)) (node (lf 774711505958748292) (lf 140200551866543) (lf 2040041) (lf 14630920282)))) (node (node (node (node (lf 548899) (lf 136349643374616) (lf 548899) (lf 548899)) (lf 252227970163589156) (lf 869298094524989600) (lf 1941613)) (node (node (lf 927837191354318982) (lf 138554169589866) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452199) (lf 7315529805) (lf 2072812)) (node (lf 252215324504653832) (lf 31339772813353) (lf 118761551593620) (lf 3277113)) (node (lf 12819095703) (lf 11658900734477227884572) (lf 8523604059) (lf 139271))) (node (node (node (lf 565253) (lf 12886376500) (lf 565253) (lf 565253)) (lf 58827831894059) (lf 13758931139) (lf 1135037413930401964)) (node (lf 3422740499) (lf 12953460909) (lf 6375989323) (lf 140203706269886)) (node (lf 50031738740763) (lf 106115288719513) (lf 14564368537) (lf 3211601)) (node (lf 7084274890716363292816) (lf 139100905971869) (lf 1144037465621381278) (lf 14228185172))) (node (node (node (lf 9740061023700435124228) (lf 139650191573046) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1417261) (lf 15637979273) (lf 1144045712696787118)) (node (lf 83417800140907063963435012) (lf 33538661834789) (lf 1712209) (lf 3293453)) (node (lf 4093878299) (lf 9150418326558640242840) (lf 423388398255423514) (lf 1105925)) (node (lf 29139809902627) (lf 106115691405495) (lf 123709555343520) (lf 11275477032))) (node (node (node (lf 918828892453732484) (lf 119860995244116) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906349229) (lf 129206509478091) (lf 679987)) (node (lf 30238650343447) (lf 103366241058964) (lf 6107586627) (lf 3244315)) (node (lf 2214846487) (lf 103916399583387) (lf 68725987057749) (lf 1572869)) (node (lf 2751782947) (lf 9371810785588751548574) (lf 1925227) (lf 15704662122)))) (node (node (node (node (lf 1597573) (lf 100066832859176) (lf 1597573) (lf 1597573)) (lf 97318121824421) (lf 5570601027) (lf 68726792478797)) (node (node (lf 401425) (lf 139654889193596) (lf 401425) (lf 401425)) (lf 16040452263) (lf 14027432139) (lf 16980476092)) (node (lf 119307280507029) (lf 66524279136297) (lf 6376022039) (lf 3309887)) (node (lf 1318945) (lf 139101174472891) (lf 8523604047) (lf 10200743943))) (node (node (node (lf 1613957) (lf 128654940913716) (lf 1613957) (lf 1613957)) (lf 10994736881380318609451) (lf 954875284410613892) (lf 7449960495)) (node (lf 10403094675) (lf 3959857203) (lf 7449862223) (lf 3219847)) (node (lf 102815008792731) (lf 106115288703129) (lf 136904298930329) (lf 3178861)) (node (lf 1335331) (lf 9298010295745849426076) (lf 53332622934048) (lf 15033491552))) (node (node (node (lf 368657) (lf 123157785346106) (lf 368657) (lf 368657)) (lf 4094009381) (lf 1044949476048404616) (lf 16040927409)) (node (lf 99516339626131) (lf 33538930286613) (lf 15101206735) (lf 3244303)) (node (lf 6241394717) (lf 34638710399019) (lf 122060489179290) (lf 1089553)) (node (lf 3020234789) (lf 106115691372719) (lf 557092) (lf 12215001142))) (node (node (node (lf 647199) (lf 138552693194836) (lf 647199) (lf 647199)) (lf 4228259887) (lf 120410416439491) (lf 2089143)) (node (lf 3691241495) (lf 34638307680295) (lf 51132995624981) (lf 3277089)) (node (lf 4228112411) (lf 855787295844155546) (lf 68725718556749) (lf 14630469637)) (node (lf 3691307043) (lf 106115691421873) (lf 60480388161578) (lf 16912621692)))) (node (node (node (node (lf 1335443) (lf 119858042454056) (lf 1335443) (lf 1335443)) (lf 6789194545579406164104) (lf 369335856072785987) (lf 13429788191944845393964)) (node (lf 1450129) (lf 1369121227842879504) (lf 15906513101) (lf 8523726910)) (node (lf 119309428007061) (lf 66524279119897) (lf 6308904982) (lf 3227973)) (node (lf 10625756950164884652048) (lf 139100906021037) (lf 123710025195679) (lf 12080021511))) (node (node (node (lf 319495) (lf 102266795671606) (lf 319495) (lf 319495)) (lf 129204227498147) (lf 13893165251) (lf 8523735087)) (node (lf 29138736029715) (lf 3691405347) (lf 16040730831) (lf 3350935)) (node (lf 120409073885339) (lf 136901614280857) (lf 52233044189211) (lf 3162479)) (node (lf 2886000675) (lf 34638576148511) (lf 123710025179345) (lf 16644104312))) (node (node (node (lf 9887797121271134814212) (lf 139650460008506) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11611234469) (lf 1663051) (lf 15906513073)) (node (lf 117108525703317) (lf 270245118056103956) (lf 1843409) (lf 3178773)) (node (lf 10805813403) (lf 34638576115755) (lf 53332555817037) (lf 11274616837)) (node (lf 95119098552483) (lf 140200686117023) (lf 901158) (lf 1573009))) (node (node (node (lf 1433745) (lf 136354072559706) (lf 1433745) (lf 1433745)) (lf 7449468971) (lf 981897982156300482) (lf 136904768684216)) (node (lf 100615985504407) (lf 279253966913945622) (lf 50583239802900) (lf 3195179)) (node (lf 6375858207) (lf 33539064504365) (lf 6510338139) (lf 15704342533)) (node (lf 100616656707747) (lf 106115691323553) (lf 131407546245291) (lf 98966247473176))))) (node (node (node (node (node (lf 286727) (lf 119856968712216) (lf 286727) (lf 286727)) (lf 819750800901554310) (lf 869299194305118368) (lf 1071986469458493610)) (node (node (lf 1433759) (lf 138553498501216) (lf 1433759) (lf 1433759)) (lf 11879702695) (lf 7315497035) (lf 8389361724)) (node (lf 18143619768341) (lf 12282290327) (lf 14497259716) (lf 3162419)) (node (lf 10671579287) (lf 68723570810925) (lf 69825498701903) (lf 16912523388))) (node (node (node (lf 73733) (lf 139649252048936) (lf 73733) (lf 73733)) (lf 8560118009301034107016) (lf 5704818755) (lf 139104127639725)) (node (lf 3422724115) (lf 12953460911) (lf 6376005711) (lf 17114718399)) (node (lf 7969822190145161560200) (lf 101717107974297) (lf 136904298930389) (lf 3293515)) (node (lf 123705863938201) (lf 139101174472877) (lf 1144037465621479630) (lf 1572871))) (node (node (node (lf 1630343) (lf 128655075131446) (lf 1630343) (lf 1630343)) (lf 129205167022243) (lf 14027366537) (lf 17114718415)) (node (lf 46731190542357) (lf 1482805) (lf 16040714439) (lf 3195149)) (node (lf 837756402579759250) (lf 7084382990303170461848) (lf 423388948615282714) (lf 3252619)) (node (lf 11476983971) (lf 69823216672799) (lf 123709958062240) (lf 10200743953))) (node (node (node (lf 1417373) (lf 16644571256) (lf 1417373) (lf 1417373)) (lf 15906250925) (lf 12175328513094859710530) (lf 130857723101360)) (node (lf 1237015) (lf 103366442524836) (lf 745555) (lf 3277079)) (node (lf 12684861589) (lf 270248416591036442) (lf 68725718605901) (lf 12214902838)) (node (lf 810742502000967812) (lf 140200551866527) (lf 16712016041) (lf 15033171985)))) (node (node (node (node (lf 9518817198302440767492) (lf 138548666662936) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 252224121671548936) (lf 1597507) (lf 8389501035)) (node (node (lf 1187857) (lf 139653681234026) (lf 1187857) (lf 1187857)) (lf 12819226795) (lf 6241755205) (lf 16980476092)) (node (lf 252219172996694024) (lf 31339772813337) (lf 14295793812) (lf 3178813)) (node (lf 14966579351) (lf 106115557187765) (lf 6376087583) (lf 1187847))) (node (node (node (lf 1122437) (lf 116560312827956) (lf 1122437) (lf 1122437)) (lf 58827831861283) (lf 14295802051) (lf 1957999)) (node (lf 3422773267) (lf 12953460905) (lf 7449731147) (lf 3162371)) (node (lf 50031738707987) (lf 136902151184567) (lf 136903762026649) (lf 3342673)) (node (lf 8264866511433774596240) (lf 7084401006900703232156) (lf 1144036915530023070) (lf 14630469639))) (node (node (node (lf 11342651529) (lf 12886425658) (lf 11342651529) (lf 11342651529)) (lf 3020251173) (lf 15638143185) (lf 16040960233)) (node (lf 83418980732527781374738436) (lf 33538661834773) (lf 1513254010252525584) (lf 3326221)) (node (lf 6241361947) (lf 9150449853405433495704) (lf 122610245001371) (lf 1089543)) (node (lf 2751766563) (lf 106115691405487) (lf 7315431461) (lf 12080021521))) (node (node (node (lf 647185) (lf 123159530176596) (lf 647185) (lf 647185)) (lf 8707709976289488486564) (lf 120410282221763) (lf 671794)) (node (lf 2080579607) (lf 846777897163456660) (lf 6107586579) (lf 3277083)) (node (lf 4228128799) (lf 105015911211163) (lf 53332555767837) (lf 1572997)) (node (lf 3154452519) (lf 9371810785588751483038) (lf 61030211084363) (lf 16643981329)))) (node (node (node (node (lf 1204359) (lf 102265856147496) (lf 1204359) (lf 1204359)) (lf 101716168335497) (lf 5033746499) (lf 68726792478765)) (node (lf 663569) (lf 16040583343) (lf 13758980293) (lf 2089087)) (node (lf 101715631349909) (lf 66524279136281) (lf 5570617367) (lf 3350935)) (node (lf 53328528793625) (lf 103916399665325) (lf 8523603999) (lf 10201653272))) (node (node (node (lf 1105927) (lf 136351522422836) (lf 1105927) (lf 1105927)) (lf 102816082665643) (lf 1630279) (lf 69826438324303)) (node (lf 10403111059) (lf 3557187619) (lf 14027448523) (lf 3227907)) (node (lf 120407194837147) (lf 136902151184565) (lf 16711884953) (lf 3195245)) (node (lf 2617548835) (lf 9298023808193998979228) (lf 436900847076114464) (lf 15704342535))) (node (node (node (lf 368669) (lf 128655343566906) (lf 368669) (lf 368669)) (lf 7315234853) (lf 1044953874094915720) (lf 16040730801)) (node (lf 117108525670547) (lf 270246767524986916) (lf 15101206733) (lf 3260687)) (node (lf 4093878293) (lf 34638710399003) (lf 14698496154) (lf 1187973)) (node (lf 3557105701) (lf 106115691372703) (lf 7248314404) (lf 12482723857))) (node (node (node (lf 647215) (lf 139652204838996) (lf 647215) (lf 647215)) (lf 7449485359) (lf 129206509461699) (lf 17047683254)) (node (lf 84022336846697872777953286) (lf 34638307680279) (lf 46734814781461) (lf 3227941)) (node (lf 6375596059) (lf 103366643761306) (lf 68725718556701) (lf 14630821978)) (node (lf 3691372583) (lf 106115691421857) (lf 59380809154602) (lf 17046683665)))) (node (node (node (node (lf 1597587) (lf 123156577386536) (lf 1597587) (lf 1597587)) (lf 8560118009301034123428) (lf 13356277955) (lf 16980484331)) (node (lf 1712273) (lf 106114751783085) (lf 15906480325) (lf 8523595838)) (node (lf 101715631349897) (lf 66524279021593) (lf 5503500310) (lf 3342661)) (node (lf 106113677910169) (lf 139100906021021) (lf 140202833862863) (lf 12080701492))) (node (node (node (lf 581639) (lf 12886392886) (lf 581639) (lf 581639)) (lf 129205167038635) (lf 113263053914246) (lf 13503584176538449985582)) (node (lf 46730922074131) (lf 3691405331) (lf 13893198023) (lf 3178761)) (node (lf 102815008776339) (lf 106115288604825) (lf 51133398278219) (lf 3211631)) (node (lf 3422904355) (lf 69823216705591) (lf 123710025179297) (lf 16912449543))) (node (node (node (lf 1286289) (lf 14228652116) (lf 1286289) (lf 1286289)) (lf 12684992683) (lf 58829979623499) (lf 15638077617)) (node (lf 117110136316053) (lf 270246767524872212) (lf 696403) (lf 3195157)) (node (lf 10537361557) (lf 34638576115739) (lf 68725987057755) (lf 11275378728)) (node (lf 99517145063587) (lf 105015911309487) (lf 7382548518) (lf 14227767313))) (node (node (node (lf 1695889) (lf 138553095848026) (lf 1695889) (lf 1695889)) (lf 4228243495) (lf 1053955576194228418) (lf 2072701)) (node (lf 711652314142883974) (lf 252231819058266134) (lf 46734747664404) (lf 3244331)) (node (lf 10805829787) (lf 33539064504349) (lf 69825498701915) (lf 15704563818)) (node (lf 100617059377319) (lf 106115557105825) (lf 130307900137643) (lf 100065759117336))))) (node (node (node (node (node (lf 286739) (lf 123155503644696) (lf 286739) (lf 286739)) (lf 1384489) (lf 869299194305052832) (lf 129758144315562)) (node (node (lf 1695903) (lf 139653010145376) (lf 1695903) (lf 1695903)) (lf 12819243183) (lf 5436448837) (lf 68726725247036)) (node (lf 31337759301653) (lf 855785096552431766) (lf 118761551593620) (lf 3195187)) (node (lf 12819095707) (lf 68723570810909) (lf 69825498701855) (lf 17046683653))) (node (node (node (lf 172037) (lf 100067638165556) (lf 172037) (lf 172037)) (lf 1400875) (lf 5704884293) (lf 16980484301)) (node (lf 5570207763) (lf 106114751766697) (lf 7449747535) (lf 17114587327)) (node (lf 1269787) (lf 136901614297269) (lf 123709622493337) (lf 3342667)) (node (lf 123708011454621) (lf 139101174472861) (lf 1008928926708908190) (lf 1572999))) (node (node (node (lf 1122313) (lf 136351656640566) (lf 1122313) (lf 1122313)) (lf 837765199746654370) (lf 15638143173) (lf 17114718383)) (node (lf 46732801155093) (lf 31339638579237) (lf 16040845519) (lf 3244301)) (node (lf 981871590655615122) (lf 9150449853405433594024) (lf 423388948615217178) (lf 3187075)) (node (lf 93469629776035) (lf 11732412989545260630046) (lf 123709957996704) (lf 10201735192))) (node (node (node (lf 1679517) (lf 16913006716) (lf 1679517) (lf 1679517)) (lf 12684992677) (lf 12175328519692063703115) (lf 130857454665904)) (node (lf 30238247673875) (lf 103366442524820) (lf 680003) (lf 3162395)) (node (lf 846764701413228692) (lf 279255615845777434) (lf 68725718605853) (lf 12482723845)) (node (lf 1368103) (lf 7084410014100092207262) (lf 1908905) (lf 15033573472)))) (node (node (node (node (lf 1204357) (lf 139648178307096) (lf 1204357) (lf 1204357)) (lf 252227970163589128) (lf 4765294659) (lf 7315742797)) (node (node (lf 139273) (lf 138555109113976) (lf 139273) (lf 139273)) (lf 16040452267) (lf 7315497029) (lf 2072764)) (node (lf 252219172996677640) (lf 66524279136309) (lf 118761551593620) (lf 3277117)) (node (lf 14966841503) (lf 106115557187757) (lf 69825364451407) (lf 1105937))) (node (node (node (lf 1220741) (lf 119858847760436) (lf 1220741) (lf 1220741)) (lf 10994520702001000833058) (lf 117111747289283) (lf 8523735147)) (node (lf 5570256915) (lf 7084346957107568115856) (lf 6375989319) (lf 3187075)) (node (lf 10404224882845128286226) (lf 101717107875993) (lf 16711950553) (lf 3277149)) (node (lf 8265006124671624773776) (lf 9298023808194401697964) (lf 1843297) (lf 14630838362))) (node (node (node (lf 6198790635083801870468) (lf 116560715481146) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315234859) (lf 1044953874766020804) (lf 16040960209)) (node (lf 99516071190675) (lf 29140480991253) (lf 14027448525) (lf 3162383)) (node (lf 2214830101) (lf 1531963) (lf 14899962058) (lf 139269)) (node (lf 3557072931) (lf 106115691405471) (lf 884804) (lf 12080783412))) (node (node (node (lf 253959) (lf 128657088397396) (lf 253959) (lf 253959)) (lf 1433647) (lf 129206375243971) (lf 2089209)) (node (lf 3691192343) (lf 1499191) (lf 1744981) (lf 3211553)) (node (lf 6375612447) (lf 104466222637226) (lf 68725987057741) (lf 14227767301)) (node (lf 3691323431) (lf 9371810785588483047582) (lf 61030211084331) (lf 16644186232)))) (node (node (node (node (lf 1335431) (lf 12886278184) (lf 1335431) (lf 1335431)) (lf 128105521160359) (lf 5570617411) (lf 8389501005)) (node (lf 1187977) (lf 8781505959783715651750) (lf 15906480331) (lf 69826438225983)) (node (lf 119307817394325) (lf 31339638497305) (lf 6375923735) (lf 3178821)) (node (lf 53328528777241) (lf 103916399665309) (lf 123710025195727) (lf 11274616839))) (node (node (node (lf 73735) (lf 138550545711156) (lf 73735) (lf 73735)) (lf 129204361732267) (lf 581699) (lf 69826438324271)) (node (lf 84672462880915) (lf 3557187603) (lf 14027448519) (lf 3293443)) (node (lf 102814874558611) (lf 101716973658265) (lf 1117015867454554264) (lf 3309933)) (node (lf 2885984291) (lf 1564735) (lf 53332622835744) (lf 15704580202))) (node (node (node (lf 630813) (lf 136351925076026) (lf 630813) (lf 630813)) (lf 7315365933) (lf 1044953874766020744) (lf 15906709713)) (node (lf 117110136283283) (lf 270246767524986900) (lf 1712333) (lf 3293455)) (node (lf 6241361941) (lf 33539064487979) (lf 122060489179290) (lf 10200743941)) (node (lf 3557138469) (lf 140200686117047) (lf 7449665575) (lf 12483436602))) (node (node (node (lf 9961593105864873607174) (lf 123159932829786) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3154468903) (lf 129207314800843) (lf 2039929)) (node (lf 87421443301523) (lf 30239992635415) (lf 51132995510293) (lf 3227943)) (node (lf 4228112407) (lf 104466155389082) (lf 105180088500219139439820828) (lf 15033171973)) (node (lf 88858040197222780681601030) (lf 106115691389105) (lf 60480320782378) (lf 17046839422)))) (node (node (node (node (lf 1597603) (lf 128654135607336) (lf 1597603) (lf 1597603)) (lf 8560081976655523119240) (lf 13624713411) (lf 15906726093)) (node (lf 1204243) (lf 11879702701) (lf 1062963875027697860) (lf 69826371108926)) (node (lf 6789122479188201341064) (lf 11511308765289750265880) (lf 6308806678) (lf 3162443)) (node (lf 123705863954585) (lf 106115557138605) (lf 140202833862815) (lf 12214919222))) (node (node (node (lf 1122439) (lf 116560447045686) (lf 1122439) (lf 1122439)) (lf 102816082649251) (lf 15638143175) (lf 17114718443)) (node (lf 46731190509587) (lf 3959840803) (lf 14966972619) (lf 3211529)) (node (lf 120407194820755) (lf 136902151184553) (lf 51133398278171) (lf 3244399)) (node (lf 225203073663139875) (lf 69823216705583) (lf 123710025113761) (lf 16912539772))) (node (node (node (lf 1417361) (lf 14631305306) (lf 1417361) (lf 1417361)) (lf 15906218155) (lf 58829979639883) (lf 130857723298000)) (node (lf 117110136348821) (lf 103916265447573) (lf 6107603027) (lf 3227925)) (node (lf 12684861595) (lf 279256166205636650) (lf 53332555816989) (lf 12080021509)) (node (lf 99517413499043) (lf 105015911309471) (lf 573478) (lf 14228267092))) (node (node (node (lf 1302663) (lf 139652607492186) (lf 1302663) (lf 1302663)) (lf 7449468967) (lf 1679437) (lf 68726792364093)) (node (lf 819742003801809030) (lf 279253966913847318) (lf 414377900465750036) (lf 3309867)) (node (lf 10805829783) (lf 68723570860085) (lf 6510338127) (lf 16643981317)) (node (lf 100617059360931) (lf 106115288670369) (lf 131407411765419) (lf 102264782405656))))) (node (node (node (node (node (lf 548883) (lf 128653061865496) (lf 548883) (lf 548883)) (lf 22542605918217) (lf 869299194036617376) (lf 130857655943338)) (node (node (lf 1695919) (lf 136355146301546) (lf 1695919) (lf 1695919)) (lf 16040468655) (lf 6241787981) (lf 68726725247036)) (node (lf 252219172996694036) (lf 1515577) (lf 14497259668) (lf 3309875)) (node (lf 14966579355) (lf 11658617006051033448476) (lf 6376087631) (lf 17046741118))) (node (node (node (lf 303109) (lf 102266661453876) (lf 303109) (lf 303109)) (lf 58827831877675) (lf 11953868503918561476612) (lf 16980484269)) (node (lf 1812127763) (lf 11879686313) (lf 5302214727) (lf 140203773386943)) (node (lf 50031738724379) (lf 106115288719529) (lf 16711885013) (lf 3178833)) (node (lf 123708011454617) (lf 139100905971885) (lf 1144037465621479582) (lf 14227767303))) (node (node (node (lf 9739988966106397196292) (lf 138550679928886) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1053937981860438178) (lf 14564237449) (lf 140203773485231)) (node (lf 46732801187861) (lf 31339638579221) (lf 8781650092566125297862) (lf 3260685)) (node (lf 1286173) (lf 9150449853405433594008) (lf 414381199000682522) (lf 3219847)) (node (lf 1351717) (lf 11732696719070832476190) (lf 1013431976446263456) (lf 11274616849))) (node (node (node (lf 1679533) (lf 17047224446) (lf 1679533) (lf 1679533)) (lf 15906218149) (lf 120410416455883) (lf 129757943038128)) (node (lf 1677910035) (lf 101167217803412) (lf 679955) (lf 3195163)) (node (lf 1302559) (lf 105016045559963) (lf 53332555767885) (lf 12483338298)) (node (lf 30239321546787) (lf 9371810785588751548590) (lf 16712016041) (lf 15704342545)))) (node (node (node (node (lf 1335429) (lf 98967321215016) (lf 1335429) (lf 1335429)) (lf 252227970163572744) (lf 5033730115) (lf 7315742765)) (node (node (lf 270353) (lf 139654620758136) (lf 270353) (lf 270353)) (lf 12819226791) (lf 7315628109) (lf 16980476092)) (node (lf 88520954929301) (lf 31339772715033) (lf 6376022087) (lf 3277119)) (node (lf 8191210140627843104918) (lf 106115557187741) (lf 69825364451359) (lf 1187975))) (node (node (node (lf 1351813) (lf 123157382692916) (lf 1351813) (lf 1351813)) (lf 10994736874783114616866) (lf 14295867589) (lf 7449960527)) (node (lf 10134659219) (lf 3691421747) (lf 7449731143) (lf 3195139)) (node (lf 10404368998033204142098) (lf 106115288703145) (lf 15101272217) (lf 3318163)) (node (lf 8265006124671624741008) (lf 9298023808194401697948) (lf 53332622934096) (lf 15033171975))) (node (node (node (lf 237585) (lf 119859250413626) (lf 237585) (lf 237585)) (lf 7315267629) (lf 972891882010476680) (lf 16040960177)) (node (lf 117108257235091) (lf 33538930286629) (lf 1712335) (lf 3211535)) (node (lf 4093911069) (lf 34638710399027) (lf 14899962010) (lf 1187845)) (node (lf 29140078370853) (lf 140200686117051) (lf 884772) (lf 12214255633))) (node (node (node (lf 385055) (lf 136353669906516) (lf 385055) (lf 385055)) (lf 3288719399) (lf 129207314784459) (lf 2039991)) (node (lf 3691175955) (lf 34638441930791) (lf 51132995625029) (lf 3244321)) (node (lf 2080595991) (lf 104466222637210) (lf 68725987057693) (lf 14228168788)) (node (lf 3154436131) (lf 9371806279240076607646) (lf 60480388161610) (lf 16912449553)))) (node (node (node (node (lf 1597575) (lf 116559507521576) (lf 1597575) (lf 1597575)) (lf 101716705222793) (lf 5570650179) (lf 8389500973)) (node (lf 1319057) (lf 1450033) (lf 14027432133) (lf 8523726942)) (node (lf 101715094446217) (lf 66524279119913) (lf 6308905030) (lf 3195205)) (node (lf 10625473221738958618640) (lf 139100906021045) (lf 140202833862875) (lf 11275395112))) (node (node (node (lf 188423) (lf 139650057355316) (lf 188423) (lf 188423)) (lf 102815948431523) (lf 647239) (lf 8523735119)) (node (lf 1220629) (lf 3959873587) (lf 14966989007) (lf 3326211)) (node (lf 120407060603027) (lf 136901614280873) (lf 1794139) (lf 3342701)) (node (lf 3422855203) (lf 34638576148527) (lf 53332488618016) (lf 16643981319))) (node (node (node (lf 630829) (lf 138550948364346) (lf 630829) (lf 630829)) (lf 11879686315) (lf 1044953874766004360) (lf 15906709681)) (node (lf 99516339658901) (lf 252230719546621972) (lf 15101206733) (lf 3326223)) (node (lf 6241624093) (lf 33539064487963) (lf 53332555817045) (lf 10201636888)) (node (lf 88253503491431971867082756) (lf 140200686117039) (lf 901190) (lf 1572881))) (node (node (node (lf 1302673) (lf 128657491050586) (lf 1302673) (lf 1302673)) (lf 4228243499) (lf 129207314768067) (lf 16711884985)) (node (lf 100615582834835) (lf 279253966913945638) (lf 50583239802948) (lf 3162411)) (node (lf 6375596055) (lf 1548349) (lf 1826911) (lf 15033475168)) (node (lf 96218610196643) (lf 106115691389089) (lf 131407546245323) (lf 92369177608216)))) (node (node (node (node (lf 873787397950718084) (lf 136350717116456) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118005452542083208) (lf 111063963566275) (lf 15906726061)) (node (lf 1543675923) (lf 106114751783081) (lf 1695823) (lf 69826371108926)) (node (lf 7969822186296669536392) (lf 106115288719541) (lf 51682550005782) (lf 3195211)) (node (lf 123708011454623) (lf 106115557138589) (lf 140202699612367) (lf 12482723847))) (node (node (node (lf 1237127) (lf 119858981978166) (lf 1237127) (lf 1237127)) (lf 129204361715875) (lf 14564335813) (lf 16040943823)) (node (lf 46732801122323) (lf 3959840787) (lf 16040714443) (lf 3227913)) (node (lf 120409073901723) (lf 136902151184537) (lf 52232909905947) (lf 3285391)) (node (lf 11208532131) (lf 69823216705567) (lf 123709958062288) (lf 17046683655))) (node (node (node (lf 1679505) (lf 15033958496) (lf 1679505) (lf 1679505)) (lf 11879686309) (lf 58829979607107) (lf 130857723297968)) (node (lf 6641530511650192507012) (lf 103915996881045) (lf 5704933443) (lf 3277077)) (node (lf 10805813397) (lf 279256166205636634) (lf 68725718605909) (lf 12080685108)) (node (lf 99517413531813) (lf 140200551866551) (lf 7382548518) (lf 14630469649))) (node (node (node (lf 1433735) (lf 128657893703776) (lf 1433735) (lf 1433735)) (lf 7449600047) (lf 5167996997) (lf 8389492828)) (node (lf 819742003734659206) (lf 12819308727) (lf 50583239688212) (lf 3211569)) (node (lf 12819112095) (lf 68723570860077) (lf 8523620447) (lf 16644087928)) (node (lf 783718705347707014) (lf 7121298999747529801888) (lf 130857723322570) (lf 12886147096))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x56c0a1807700d1 0x20a2449c02d0162 0x142244ac83b061a 0xcb4090489781b6) (w 0x226e20e85fe9133 0x1b3a44ec6cf00e9 0x2c03a86af0e8e 0x22860f881f3113f)) (q (w 0xdba451c3bb0d31 0x167c2a648a58716 0x1a2454c475114f 0x1c9a310c6230c42) (w 0x173a311c6cd0e8a 0x1d1436048ab838e 0x2c456c0590d56 0x22c623b8604915f))) (q (q (w 0x1b0a459c6ab0015 0x1b3c358c0590d62 0x9a424a8068916b 0x22b245bc6010c0e) (w 0xbda456c00b03aa 0x3b417c48b983da 0x22f621185cc9177 0x153a45fc1410a9d)) (q (w 0x13e2460c36f031a 0x125434448c3816e 0x231e1498088918b 0xba2464c60b0bdd) (w 0x13ec2e880b7038e 0x233612186069197 0x1a2463c4c3118d 0xc2416b48cf873a)))) (q (q (q (w 0xdf416948d1855e 0x10dc28b48d38562 0x175a2c3c4e30b0e 0x235621b85170962) (w 0x235e013802505ad 0x174237ac7430de9 0x1a0a46cc029004e 0xe8c03448db8ab6)) (q (w 0x237615582208747 0xaac20448df867a 0x238e2bd869a91c3 0x1a6a472c3cf1149) (w 0x10b428148e78aee 0x23ae26d84fa91d3 0x23b632184d10cc5 0x23be014802511d5))) (q (q (w 0x1a5a478c2ab080d 0x1a6a479c517095e 0x1d1c37348f58afe 0x1d409786cf0dcf) (w 0x1a6c258869891ef 0x23e60c683ec8963 0x140a372c7450dc9 0x189c03448fb885e)) (q (w 0x23fe2bb869691fb 0x222252c4a50d2d 0xf7c1b74901851e 0x2416477876c9207) (w 0x1a5a47ec62511f9 0xe8434649078c6e 0x242e0a083749213 0x13ea486c2af05ad))))) (q (q (q (q (w 0xdf41af490f8cd2 0x244e1da88f49223 0x1ae603a86b90dad 0x1b5e19782ab07fd) (w 0x238248ac38b05c5 0xcbc47848e1865e 0x129625184a4922f 0x243601380251219)) (q (w 0x1c3e369873f0e1d 0x1de248cc075078a 0xeec47a491b8c16 0x247e3158696923b) (w 0x248633382870cb9 0x1002486c30d1219 0xe8417249238556 0x249e29785c6924b))) (q (q (w 0x24a632184cf0cc9 0x24ae25f84b30cc9 0x189403483a50d19 0x170a313c6890c4e) (w 0xe941d1492d834a 0xebc03183ac8747 0x10742498430875b 0x1c763a2871c875f)) (q (w 0x3140e9831505ad 0x117c22d88ae925f 0x150c2a081270256 0xb52113c2270456) (w 0xf542034931818a 0x182c33f49338fa2 0x22ce35688b2926b 0x15a433f4937856a)))) (q (q (q (w 0x13e249dc7e51273 0x24fe26d893d818a 0x10124a0c3cf0809 0x17124a1c099012e) (w 0x1b0402c49458aee 0x25261b687d4928f 0x17624a5c6090b9d 0x10cc2ed494d83ca)) (q (w 0x874228862b03ca 0x26404a85e50cca 0x3a445045db8136 0x1e2c3a7808b01ca) (w 0x25461cb868c929f 0x71c2e684210bb5 0x23ae06288ea8bb7 0x1f624a9c0c105a9))) (q (q (w 0x26404b830d1266 0x255e2f2866692ab 0x26c04c85db0c12 0x17c424184608bb7) (w 0x3b417d49598bea 0x22d645a807492b7 0x42a357c7470d5d 0xadc335495d81da)) (q (w 0x25861cb87d512bf 0x22c05d80c3115d 0x19aa4b1c78b0e9e 0xb9c19287d10576) (w 0x1aac005809d01c2 0x15ac02c86c10d5a 0x108c26d896309f2 0x1f743f287c5084a)))))) (q (q (q (q (q (w 0x1d4c293852d0a66 0x1e2c3a7808b00b6 0x1f340e581d1038e 0xc962ed87c903a6) (w 0x1fc44b2c60b0d01 0x13ec05b82e692cf 0x1a243f8496989b6 0x1fa42e686090c16)) (q (w 0x25b626f896292d7 0x25b2192c32512d5 0x173427f84f70c1a 0x183421285cc92d7) (w 0x25be1d087d892db 0x25c626f84e1115d 0x142a4b9c1ed0bb9 0x25843e849758842))) (q (q (w 0x46608c832305d2 0x2c3ea82bf0cd5 0x25a41718423072e 0x1b0435686ab0232) (w 0x15a42b587f100b2 0x136c3c5874f0116 0xddc34287f092c3 0x2dc17382e90232)) (q (w 0x258427b84f90b96 0x136c0e385ad0a6a 0xddc4b246858fba 0x2c04e80e105d2) (w 0x16436086ad0d56 0x1f144b184f90ae6 0x182c2e684230a5e 0x1d3c045805b0ea6)))) (q (q (q (w 0x1f744b684db0f16 0x182434449618fca 0x25844b787f092d3 0x1f744b6868512ef) (w 0x72c0e987cd064a 0x71c2ed87c903a2 0x108c4b149798fd2 0x258e4b6896b09f2)) (q (w 0x1642b085530fc1 0x11ec35586ad0d82 0x6c04e80b10016 0xba446580e10846) (w 0x4643e2896312f2 0x16c3a989610fe2 0x1d3c045807b00be 0x1a1426d81c70f16))) (q (q (w 0x1f3419287dd12da 0x1f240e881cb03a6 0xb8a08cc7e90bb6 0x25b4342811912ee) (w 0x7440e387e90fba 0x1f240e987cd0396 0x1fa208cc3250bb6 0x74c3e6896f12ce)) (q (w 0xb8c1bb85db0f92 0x1f240e987cd038e 0xed44a143258bb6 0x1f6418f87d105fa) (w 0x81e1838109040e 0x1f62342c4e51165 0x81c07687d1063e 0xc940e987cd016e))))) (q (q (q (q (w 0x71c17485db0f92 0x176c3e481d30f9a 0x1aae06d82e8840f 0x1f340e382070f8a) (w 0x176c3e4811903a6 0x182c4ba85cc840f 0xb743ec83a10fe2 0x1f3408c8325040e)) (q (w 0x1fa42ed87c903a6 0x81e31585d88233 0x1762192c31f0811 0xe443ea45db8c5a) (w 0x1ab61da83bb080a 0x175a360c57f0d2d 0x136c27c48cb8c5a 0x182c34887f09287))) (q (q (w 0x136c33549618c12 0x16d24b3c2b712c7 0x182c2e7496b8326 0x25be1bb869092db) (w 0x15fc4bbc62d0d2d 0x25ee4b485ce92f3 0x1a6a4bec32b0fa1 0x18ac2eb497f876a)) (q (w 0x260e26d84f69303 0x26431e861b0cc5 0x3b428c49858136 0x262626d8518930f) (w 0x17424c5c1d305ad 0xddc341498d83a6 0x264605b8942931f 0x25c18383131265)))) (q (q (q (w 0x19c43e849338132 0x19aa4c9c7c5130e 0x7c42ec4995855e 0x26660f685d8932f) (w 0x17324cdc0c505ad 0x18242ff499d8c12 0x268648f8662933f 0x14224d1c1d30b9d)) (q (w 0x36c1a549a58842 0x3541744345868a 0x26a605b89a4934f 0xb4a4c0c4331301) (w 0xdf434149ab855e 0x26be304867e935b 0x198a4d8c8a50fa9 0xb924d9c7e90c7a))) (q (q (w 0x1a842ff49b5931e 0x26e62718986936f 0xbe24ddc0e30a39 0x10842e649bd81c6) (w 0x27060e385d0937f 0x270e27185790a31 0x19aa4e2c3bb0d35 0x1b4403a49c786ae)) (q (w 0x272631586988da3 0xabc4e5c4e30cd5 0x26404b86ac939b 0x1ab44be84068d5b) (w 0x1ab604c8097076a 0x115422b842b0875 0x26c04a878f00f6 0x273e1da869892fb))))))) (q (q (q (q (q (q (w 0x2746157830d05f1 0x23424e9c14f0b61 0x10cc22748d183a6 0x17724eac09b012a) (w 0x17844be49d783ca 0x276e15882d293b3 0x3cc369873f0dc5 0x1d1439c46e380ea)) (q (w 0xb4018850a8e73 0xb40b188fc93bb 0x278620e847a93bf 0x19aa4f1c7450d99) (w 0x1ee404449e58562 0xac4157883893cf 0xb4018850893d3 0xa84322866493d7))) (q (q (w 0x2406020890093db 0xb9c171816301c1 0x231e1ee88c693df 0xf0c4f8c5930d35) (w 0x15bc4e9868293e7 0x27d6076851c93a7 0xf9e1f4808307cd 0x9a40ae88c500d1)) (q (w 0x1a341f4c54f0a9a 0xadc1dd835e93ef 0x27ee1c583fe93f3 0xdd41b6815d116d) (w 0x27fe26a866093fb 0x21a2500c4d90cc9 0x11cc20f4a0389c6 0x281e1bb8680940b)))) (q (q (q (w 0x12c0f1801901f5 0xe342f282210436 0x101c200817d0716 0xc9c3d4876f0556) (w 0x13243324a098606 0x15fc20381910b6a 0xaac2f28a0110d6 0x19c443985d90c56)) (q (w 0xc9c504830503ca 0x5ec0ac81aa9413 0x8660f282189417 0xdb2506c1c30405) (w 0x15ec34b4a0f8486 0x132c31180749423 0x1d438783c68c47 0x3b4189810a878f))) (q (q (w 0x116022804b1002 0x472387c55b0cfd 0x7040f14a138096 0x71c2f28222942b) (w 0x86250bc30d05a6 0xe443474219838e 0x179c29986789433 0x20ac1578a169437)) (q (w 0x20f420083770716 0x286c437804b1412 0x283410d4a178556 0x6ac1ba8083142a) (w 0xe2c1c7838d1416 0x14b41558401080e 0x1f743b785e70cf2 0x179e50b8a090f52))))) (q (q (q (q (w 0xabc169821905f5 0xe2c0c8882b008a 0x20f4200840706ee 0x1d1c38b40459412) (w 0xc4c15580448433 0x200407685e710de 0x116504883d142e 0x1c622f3c24106d9)) (q (w 0x109c36287178e86 0x15b4208871980b2 0x19fc2e683850706 0x175428e4a0d8d02) (w 0x1aa42bb80ed05f6 0x1abc0054a158c56 0x12405c86bd0d5f 0xf1a50bc10b020e))) (q (q (w 0x10dc21a8a1702d6 0xbe413d89970bae 0x1a4c50a80ed05f6 0xd343ed876d0f4e) (w 0x283433543c7855e 0x21ac304861b10e2 0xaac2f28a010cbe 0x1f6c3b6862d10da)) (q (w 0x3040cc4a0d8c56 0x1aec02481090216 0x1b3439f87450de2 0x15fc2c880750da6) (w 0x42450686968213 0x1db43ed83c10786 0x21cc07682f90f4e 0xabc1028307078e)))) (q (q (q (w 0xcbc4158a09107a 0x116022833b1002 0x1992084c181080d 0x21a21e3c65f0932) (w 0x138c28b46cd8ab6 0x1cbc3644a098b12 0x19a417d46c980b2 0x55416a4a15930e)) (q (w 0x28761c28683142f 0x287e060838505a9 0xf0c510c5850d35 0x9fc13e82f69447) (w 0xe0c2b68058944b 0x289e340867f070a 0x15bc514c3850d05 0x28b612885ce9457))) (q (q (w 0x1a0a4f1c9e300e9 0x8ec1b64a2f82aa 0x187430f80689463 0x28d61c8868c9467) (w 0xdba51bc4d70b89 0x184402c4a39830e 0x1d1c3618a270c26 0x28ac31980750d9e)) (q (w 0x1b3e0ac84028d87 0x22ea513c04b0245 0x12c22a4a3b8616 0x197c25c8666947b) (w 0x131425b86648973 0x290630d868a947f 0xe3c521c1a50811 0x198c519886c948b)))))) (q (q (q (q (q (w 0x1f743b7862b0c5a 0x21cc1da8a450d32 0x22426882ab079e 0x1f7402283cb079a) (w 0xabc5064a458f52 0x11d42a64a0d8d32 0x2914489886a948f 0x291602283cf10e6)) (q (w 0xf2441e83b51419 0x21cc522832f1056 0xeca022c045079e 0x77c1234a0d80ce) (w 0xc41d74a4583b6 0x278624989e0875f 0x782505c0971415 0xbc0f141e1805e))) (q (q (w 0x10c6018843083c7 0x80a0ffc04103fd 0x25c0d642038082 0x3fe01f80fe835b) (w 0x3f2100c0410401 0xfc07d40fd807e 0x6ae04b81aa81f7 0x6ba026c03d0099)) (q (w 0x25c0d441af812e 0xab604c82ac8353 0x37a070c02d01c1 0x10c21d40df805a) (w 0x292619989148877 0x122064c0250191 0x24c26540498046 0x8e01180468997)))) (q (q (q (w 0x7d2023c029084d 0xdc07941f58072 0x75e01381d681e7 0x662065c0250195) (w 0x23c0cb4199811e 0xa660488298832f 0x231a213c30712a9 0xd0450d48c78086)) (q (w 0x276629389d892ab 0x2a450c0391141 0x1ad400546b38d66 0x2e35b800a8d6b) (w 0x16235bc6c700b1 0x1b2c02c46c58d8a 0x1b1e369807480b3 0xb0203ac6d500e9))) (q (q (w 0x1c0c16046cb8e0e 0xb0638282c08da7 0x1b4a36ac7450ded 0x1d1c36d46d38e8a) (w 0x1bde3a386f88db7 0x1cca37cc7470e3d 0x1d1c16047038e8e 0x1afe3a186be8583)) (q (w 0x1b8236ec7430db9 0x1d0c37946e18e86 0x1ace3a186b28de7 0x1b1a35bc73f0d6d) (w 0x1cbc39146c78e7e 0x1ad639786b48e0b 0x2a03ac72f00e9 0x1c4c02c400b8e26))))) (q (q (q (q (w 0xfe01f801e80b3 0x7a040c081003d 0xcc00f47078e92 0xf601e801e8067) (w 0x7a020c041003d 0x1f400f40438086 0x1fe03f801e80fb 0x7a389c78d003d)) (q (w 0x1eb400f471f8f1e 0x1cbe3d0801e8e47 0x7a399c797003d 0x1e6c00f473f8f26) (w 0x1d163da801e8e87 0x7a3a3c7c1003d 0x1ec400f47498f72 0x1e3e3de801e8f1b))) (q (q (w 0x7a3c9c79d003d 0x1ea400f47978f4a 0x4e0098088803f 0x22200ac0150111) (w 0xd40244017802e 0x8e01a80228093 0x8a01ac08d0091 0xac0264023811a)) (q (w 0x13601087068093 0xf2019c74b0065 0x1d44389403d8056 0x1c1e3a9871e8113) (w 0x1cba389c7730e45 0x1d6c399471f8ece 0x1cbe3ab873e8e47 0x1d12399c75f0e85)))) (q (q (q (w 0x1e1c3a3473f8ef6 0x1d163bf87488e87 0x1e3a3a3c7770f19 0x1d8c3c947498f06) (w 0x1e0e3b587968ea7 0x173a00fc76f003d 0x974303478d83a2 0x9940f0478f8bfe)) (q (w 0x3543c9c2e705ca 0x1e6e0e988d28f2f 0x17743cec51305f5 0x50a3d0c1ed0cd6) (w 0x643cb47a580ca 0x1ea612b86008f2f 0x1eb640180ed107d 0x113a3d8c42b089d))) (q (q (w 0x62c07d47b5885e 0x20403e85a88f73 0x169c04285a28f7b 0xbc01682e68b47) (w 0x1f0604185a88b4f 0x286e41189731091 0x16a2525c60b0b99 0x50a526c07b00ee)) (q (w 0x182c4454a4f830e 0x20ea529c5cd14a3 0xeec41d4a55938a 0x295652a884a94af) (w 0x3f252cc4c10875 0x1e3c1224a5b8316 0x297604384bd0c0e 0x180252fca330bfd)))))))) (q (q (q (q (q (q (q (w 0x712530c2431466 0x6aa531c28d0522 0x182c4214a658302 0xc4c18887f694cf) (w 0x204418d87fa94d3 0xe7c1724a6994d2 0x11143304a6b81ba 0x90c4fe4a6d887e)) (q (w 0x12dc260845494df 0x22042ad887894e3 0x29d615b82f694e7 0x29de442857910f9) (w 0x29dc2bf858910e9 0x203c186881094ef 0xc4418b882494f3 0xc5c4144a7994f2))) (q (q (w 0xac44e54a7b902a 0x29fe373889c94fb 0x21a24c5c0c51315 0x15e44344a819396) (w 0xac44b14a8390d6 0x2a1e2bc882c950b 0x1e82544ca85105e 0x109427b4a8b856e)) (q (w 0x20fa547c567151b 0x1adc3784a918cde 0x19bc4204a93832e 0x2a5e337883c952b) (w 0x1a2434683a50c41 0xac45428a809533 0x2a6e33788249503 0x118c54ec60f0f19)))) (q (q (q (w 0xaf435987210d8a 0x4ac28b84a70cd6 0x15042128423024e 0x155c26e84f70a86) (w 0x1d743cc87cb105a 0x2a04415880f105e 0xacc35986e88257 0x14640b7866b025a)) (q (w 0x1ba653f812c894f 0x108c06380bf094d 0x129e27b89430a86 0x21f2113c2270be1) (w 0x27944174a7f8d36 0x4c00a8712953f 0x2a0a550c7e1002e 0x129a095c12b1512))) (q (q (w 0x213c2ab84dd0af2 0x21343b2879f104e 0x16d2095c12b10a2 0x276a253c093011e) (w 0xd4e1a98197062a 0x276c04f83150195 0x15644a3837905b2 0xd4a2acc2b10aba)) (q (w 0x15642a185b1024e 0x1b1c4f186df0de2 0xec1de8697095e 0x2a6a1a9c175094e) (w 0x29f441b88f50776 0x2a422acc4e3153e 0x29dc2ac887d138a 0x14641a9869a8ab3))))) (q (q (q (q (w 0xef445a43538a2e 0x183c1bd855d877e 0x1a6c34b86330c1a 0x21dc2e782d31513) (w 0x74c18b885d1532 0x1dcc40c87e110f2 0x21f43b887ab0fbe 0x1dce53b82b114fa)) (q (w 0x1b442a484130d65 0x12bc0ba83bd06b6 0xafc28b85190d36 0x138c508866b057a) (w 0x1d743cc87cb105a 0x29dc3b98837105e 0x138c0e9835286b7 0x20d43c088211122))) (q (q (w 0x15641ad887b1106 0xd3409584ed14ee 0xd4e1dd82f88257 0x176a1adc33f0cf1) (w 0x73c169455983da 0x644202477386f2 0x1f8626485ae8f57 0x2a7e0f581e9113d)) (q (w 0xb5a551c4e90cd5 0x74c4d4c5d11352 0x173c54489da954b 0x1a6a544c1d3062e) (w 0x16439b4aa7877e 0x12342538aa98c32 0x2aae0e989a30ba2 0x174444e848d0d61)))) (q (q (q (w 0x74c4d18907155b 0x2ac627586b2955f 0x22ca559caa30cd6 0x24f255ac4df09c2) (w 0x174255bc55709ba 0x2ae616b84f389e6 0xc5c3b9c2b10ee5 0x15ac2b386b09577)) (q (w 0x2afe31588fe957b 0x293a560c5270a0d 0x1a446285530162 0x27744fb8ac102c6) (w 0x27de346868904d2 0x16c1d586ad11e9 0x1a343448269069a 0x1ab625e89e08757))) (q (q (w 0xeae1a683ab13ed 0x1dbc3ee862710b5 0x1a341f486889587 0x23de13c88f687d3) (w 0x21ca1d5c3ab1585 0xd341d587f513ee 0x27de33788468757 0x4ac1d58891123a)) (q (w 0x1f2431388148257 0x74c4ed43ab93ba 0x2b1e0e985d2958b 0x1a34564c3771589) (w 0x189c4314acb8756 0x2b2c18b87ed159b 0x2ab21d5c9dd0756 0x2ab60e989a30c72)))))) (q (q (q (q (q (w 0x2b0a565c60d0be1 0xdec55543ab8756 0x1fbc3dd8ac51512 0x223418b8abb0f02) (w 0x102544c57f1042 0x2242555c0170026 0x4ae09583ab1512 0x20ea1d5c2390c01)) (q (w 0x12942d74a898cde 0x138405f84f89587 0x74c55c89e4959f 0x9f41044ab98562) (w 0x2441074ad184e6 0x19bc4244ad3811a 0x4ae542812a95ab 0x9124fbc3bb13ed))) (q (q (w 0x13843574ad78386 0x74c4bd4ad989be 0x4ae09588831036 0x22724bdc57f1311) (w 0x1d7c3134adb8df2 0x2b7641a88290f9a 0x108c4a380bd0d5d 0x2b6427c84f7084a)) (q (w 0x2f64f1889d157a 0x2b0a095c12b15b9 0x15a44d64abd8b06 0xb54278866a9587) (w 0xc5c158837d135a 0x206a56fcac31102 0x241a56fcadf1586 0x16444794ae18b22)))) (q (q (q (w 0x2b7c5618a9491e7 0x2b1256fc12b0776 0x185c4a34ae3862e 0x26b434085710ae6) (w 0x1f8c1be84b113c6 0xd72572c7af0eea 0x1a64158837d04f2 0x2a561848a9495cf)) (q (w 0x2b0c4f88ae715c9 0x16c24f8c12b15be 0x2b0c4424adf82d6 0x16d24f8c12b13e2) (w 0x1bb444e84a5032e 0x2b9e30b86b095cb 0x16d2574c1c9115d 0x2af4252856d1526))) (q (q (w 0x15b45734a938b06 0x274c57289ad0d02 0x1df41de83bf06fa 0xc542bf87eb0f6e) (w 0x2bae095879b062e 0x227254bc3bb152d 0x1462549c6b11526 0x19e204fc09f09ce)) (q (w 0x1fec2958aed8bc2 0xeec18a83070cde 0x4ac3cd8aeb152e 0x94c5494a9793e2) (w 0x28ac34089db0ada 0x1d643e3837d135a 0x7341174aeb8f2a 0x1b54361812f06c6))))) (q (q (q (q (w 0x1adc4a386970dd6 0x15b412980b90afe 0x28ac34089db05aa 0xac41be8aeb135a) (w 0x1d643e383bd077e 0x2b9c57246c38f2a 0x15fc3ca87590f8e 0x26b4340856d1456)) (q (w 0xc641de83bf06fa 0x207a361c5370d86 0x2a5c40886c30cde 0x1d82361c12b0776) (w 0x543a2490d921a 0x2b9600a8722952f 0x1cb2361c6c311e9 0x22022bac5750d6e))) (q (q (w 0x1e6c18b872d8cde 0xd7a573c3bb1082 0x123c3b985750296 0xdf43b9c9ad0d02) (w 0x2bae3f187750562 0xc5c396c72d1081 0x206c5738aeb0612 0x27c429b812b0d86)) (q (w 0x5d40b5810a8d87 0x4ac3cd882293e3 0x29c0974ae78d86 0x1e6c09540a782de) (w 0x2124337888e82df 0x208c5738309062e 0x156c4d646c38d86 0xd7c29c869a95cf)))) (q (q (q (w 0x206c57388188a73 0x1b0c095816f15d7 0x2bbe53989ac82df 0x2bba366c5690d99) (w 0x5bc18b812b0d86 0x2bbc5738a9095df 0x5bc18486c30256 0x5bc18b83090e5a)) (q (w 0x5be361812b15d6 0x4c00b80150e65 0x185c34046c38f9a 0x1ac4573c37f0e5b) (w 0x122445a4aeb913a 0x19fc2d78abd06fe 0x1a6c1de83bf0d06 0x2bc6069816495df))) (q (q (w 0x15b45758907106d 0x274c1df83bd15de 0x1d74417857f0d36 0x4ac41b87cb0f32) (w 0xadc1a9412b82de 0xd4e30b878c82df 0x1e661df83bd1139 0xdfc340824d06b9)) (q (w 0x24c04785b6849b 0x2bce112860095d7 0x254e158837b12a5 0x285a0e4c1c905ad) (w 0x5cc47b4a1786f6 0xb541af835d017e 0xac450b40bf8562 0x285e0f68a7491ef))))))) (q (q (q (q (q (q (w 0x2bd62c185851559 0x2bde0ad80b101bd 0x19aa57cc4590bfd 0x121c2d84afb89ca) (w 0x1b1c37844878b6a 0x61c2a946c7832e 0x150c24085488de3 0x2bf655686988903)) (q (w 0xeec17c85110cd5 0x2c0612d860095ff 0x295a378c6f10a99 0x2b643354b038cde) (w 0x2c1e1848a88960b 0x6b2584c4db0a2d 0x2c2e08f812102be 0x145a586c3150f35))) (q (q (w 0xc544984b0f89ca 0x2c4e05b850a9623 0x142a58ac37d15c5 0x176258bc54f15ee) (w 0x2b9c2ae4b1983d2 0x2c7638b86c49637 0x15bc58fc3810d05 0x2c8e542885a9643)) (q (w 0x216a592c31710c5 0x1643954b2792c6 0x82c13782989653 0xdc28d420b841e) (w 0x26c2e4420f8076 0x14343b7426f812e 0x1712595c02d0062 0x100a596c0970136)))) (q (q (q (w 0x2b4a597c1a70652 0x18b434c4b3183a6 0x6660a881989667 0x157259ac4db102d) (w 0x1a6259bc5730ae2 0x20222f6c35d0bda 0x92c1174b119622 0xdec557424b836a)) (q (w 0xde61bc83bd077e 0x235a557c68d0f75 0xddc5578379062e 0xaa433143798562) (w 0xc5c1bc8ac4955f 0x1fbc31387d686f3 0xde61bc87510116 0xc5c0e982b11351))) (q (q (w 0x2b144b788709353 0x1dbc42d892d11fa 0x15dc4d488710fba 0xde6095831706f2) (w 0x1dfc3f68acd1119 0x13742a1437986f2 0x24b615484048edf 0xb5c4b7c4f30cd5)) (q (w 0x2ae2566c1d31353 0x135c2e44ab9862e 0x2b2618b8ac89673 0x69c59dc4d90b91) (w 0x2cbc4978808967b 0x69c588492f908a 0xddc1d184d70b92 0x1fb44468863125e))))) (q (q (q (q (w 0x4ac1bc8ab90efe 0xde61dd83b50562 0x22342908ab910e1 0x1dfc313492f8d1a) (w 0x2ae656488630fda 0x21c4498852f1015 0x2ae444683170a42 0x4ac1bc892f06ee)) (q (w 0x1d8c31343798562 0x2c0c13783bb0cde 0x2ae62108502925f 0xde44fb852d125d) (w 0x69c40443798256 0x24be18383170806 0x2b124fbcb0d06f1 0xdf41da89f7125e))) (q (q (w 0x2b12497c12b06f2 0xde41be892f164a 0x2b165718808925f 0x48a2c6c58d120d) (w 0x2cf45624ac9834e 0x24bc1d6837d13ee 0x4ac1a683790cf6 0x14bc2908800925f)) (q (w 0x5400b803e93ef 0x2c342978ac49607 0xde41be812b125e 0x233e53588ce86f3) (w 0x24be05c82b505a9 0x2b1617c827b05f5 0x2c3625681791139 0x2c32588c3311229)))) (q (q (q (w 0x19aa592c03b0d62 0xe0c3964b2f8566 0x22b60e688ac8e5b 0x1f9400a80130e8d) (w 0x2d0623f8046967f 0x8b25a1c1810351 0x21ca5a2c2750372 0x2d1e05b80c50a12)) (q (w 0x2d261b7825b06e9 0x219c19e81d31045 0x2124157830705ae 0x19dc4068b470cde) (w 0x19dc19f88668cef 0x2d1e4c688228cef 0x10ea5a5c57d13e9 0x136422a4b4d8836))) (q (q (w 0x2d1c19e8866969f 0x154a33bc6770842 0xea40344b518272 0x10dc44f43a7874e) (w 0x178422b4b53886a 0x194031862896ab 0x2d6606d82e496af 0x154a5adc1d50b9d)) (q (w 0x136c4c34b5d897a 0x2d862b4868296bf 0x2d8e2128423115d 0x2d962ee80eb153d) (w 0xac01782ab0445 0x132c0ca85b696cf 0x2da6277866a832b 0x2dae26d850b003d)))))) (q (q (q (q (q (w 0x18024eec9dd003d 0x289434c4b6d8482 0x1a025b7c89d0782 0x54c4a14b7186fa) (w 0xc644984b7382ae 0x28861df8a2096eb 0xb9a5bbc38b06d9 0x169c3af4b798666)) (q (w 0xba25bdc307061a 0x2df6016802f0742 0x2de25bfc39106d9 0x153a5bcc02d005e) (w 0x2e0e2d08b81827e 0xe1a5c2c5a10a99 0xbea5c3c6b70e1a 0x7b40768b89856e))) (q (q (w 0x1c8c39787671717 0xba419783310716 0x340178b7b05ce 0x2e360168011001e) (w 0x3c0068ac313b9 0x3c428c4b8f8022 0x2b7e2c08ade9723 0x445c689950e65)) (q (w 0xb45b5800f001a 0x1d8c33687450062 0xc6006800f0022 0x12ac5b5c40f08c1) (w 0x251c13a89e2971b 0x288c25882f70ada 0x1a0c590824d06ba 0xb9c174830706ee)))) (q (q (q (w 0x1d2c0168021005e 0x1d8c1dd82b70ea2 0x9d601887870ece 0x1ddc13a8b8f0e65) (w 0x1d9c008800f001a 0x1dfc2988ac884eb 0xc1c185830d0eae 0x2b225c7c02d0056)) (q (w 0x15d2564c02d0056 0x14e447b848f017e 0x93434c89c50962 0x1d2c0108681135a) (w 0xdf41dd82b70ea2 0x27ae4f5801e9727 0x16b43c38b8f1725 0x79c2f6822e971f))) (q (q (w 0xddc391868106ba 0xbc17382e9065e 0xb4008800f001a 0x79e15b83bb049a) (w 0x17b630a85710cfd 0x5dc03a86fd03cd 0x12c417c82f7144a 0x1d443a58699138a)) (q (w 0x1e1c5bd83bb056e 0x1d8c0188b8f0ebe 0x79c5bc877e83cf 0x1d8c13a8b8f0ebe) (w 0x2caa0f3c7670062 0x3c006801f0a46 0xadc33584db0022 0xadc45d42758ece))))) (q (q (q (q (w 0x24743b34b798776 0xc43c382750eee 0x2c1444e42758ec6 0xbdc0d98177144a) (w 0x271434c84b105f2 0x1d443a5802105ae 0x31418983bb056e 0x343a287330f0e)) (q (w 0x1d245be8011001e 0x2774006800f0022 0x2c16008800f001a 0x3c00f85251655) (w 0x1dda595c00d0022 0x1e1c1dd8b2b11ea 0x2cac15b8acc9657 0x1d145be8733061a))) (q (q (w 0x443a48b050eae 0x472566c00d001e 0x2b343ad833b137a 0x1d5c48e8777034e) (w 0x2df43998b05061a 0x79c3a482750e8a 0x343b382b70776 0xb40158011001e)) (q (w 0xc63b180310f0e 0x79e1c486b70e19 0x1cba13ac12506dd 0x87419d81e512b6) (w 0xbc15585e516ce 0xac008800f001a 0xbe2015c30d055e 0x1d8a1c4c3c301d2)))) (q (q (q (w 0x19f44d1402b8056 0xc340e982af05a6 0x32c052866a8cfb 0x1b1436e82d712de) (w 0xe143a8867f0c2a 0x1cb401082af05a6 0x19f60e9867d061a 0x2b1c386c48b0cfd)) (q (w 0x5dc34d496f8c2a 0x11a0bbc3c305f2 0x26542e889bd8822 0x1b1438b867d018a) (w 0xb5c169838512de 0xabc3a880210e5a 0x1a2a33ec1d3061a 0x3c00887490c12))) (q (q (w 0x1d241c889a3001a 0x44007800d0cfa 0x18ce31989e28cfb 0x34015867d0e45) (w 0xc43b18011001e 0x1d7c1c582e88057 0xc4016802f0056 0x19f606288d08057)) (q (w 0x1d6c19e85e316cd 0x1dfc52487330cfa 0x4401780310056 0xc63b1800f001a) (w 0x1d8e19f853315d9 0xac3bf80310eae 0x3c006801113ba 0x138c2bc89868057))))))))) (q (q (q (q (q (q (q (q (w 0x73e0e78ae88063 0x2b1e12083e106e9 0x1802566c29307d9 0x9041ba4ae98512) (w 0xabc0f682fa960b 0x2dee1f0836c9657 0x13e25c7c5d50a2d 0x1a0a5c9c4dd0abe)) (q (w 0x81c3544b958abe 0x25160c88944840f 0x132a015c02b0ed5 0x19aa251c5b70946) (w 0x24625cbc2bb09c2 0x276c3b34b9982f2 0x19aa5cdc3770722 0x5b434d4b9d856a))) (q (q (w 0x14bc564416b82d6 0x1d7e173875e9593 0x1d7a5cfc4db0a35 0x1e0c564872f0632) (w 0x44007800d005e 0x2d823afc307005a 0x2d843a44ac986ee 0x44007800d16fa)) (q (w 0x2a143b34b7d86ee 0x1ccc56487490722 0x44007800d16fa 0xf5447a878696fb) (w 0x1d6c491802b076a 0xb41708733062e 0x3c0068011005e 0x1d7c3bb8b7d060e)))) (q (q (q (w 0x18fc2ff402d8ed6 0x15a44c1402f88ea 0xb4337877e85c3 0x19bc015402d8056) (w 0x3c01689ea8ebf 0x1d5c294800d0022 0xc1c2d387330632 0xb400f875f0e8a)) (q (w 0xb6008800f001a 0xaa3abc5890d35 0x6dc369475f8ce2 0x1b4e278866b0146) (w 0x1dfe27185890a31 0x1dfc4f5c54f0e25 0x2df6008800f001a 0x153a574c29115d1))) (q (q (w 0x9c434c4ba18286 0x1b24380829904e6 0x25bc3968a2b0412 0x9ce3a8802103a6) (w 0x198a14ccae903fd 0x17945b3470189b2 0xa642ed877a95d3 0x2a7a3bdc00f03ca)) (q (w 0x1474272859309ce 0x1d443a580210a36 0x2d9e01586710f0e 0x175434c8b990d2d) (w 0x1d443a581eb16ce 0x1e6c338878705da 0x169c399802b005a 0x2d9e007800d0022))))) (q (q (q (q (w 0x18ac14b87010eed 0x74c2ec820904e6 0xb44d18b670c12 0x3c57085a70e66) (w 0x19c43c38011001a 0x1dec18242738056 0x268c139860901c6 0x1e1c3b58ae90e46)) (q (w 0xac2d387330ce2 0x9ce008800d001e 0x268c3048b9b0d15 0x2ba43ad470183a6) (w 0xb413987490e02 0x3c2d387330ed6 0x2df2139c011001a 0x1a6c33585770a22))) (q (q (w 0xf4c3b381430562 0x1ccc13983b50792 0x1dac33885a70f0e 0x184008800f001a) (w 0x2aec57e40618056 0x1d2c010837912a6 0x1d1439187330ea2 0x1a4c008800f001a)) (q (w 0xe1406082da84e7 0x8455686190b4f 0x18b40e985d1091a 0x1d2c31c889d0e06) (w 0x3144ee47018ea2 0x3c006825505b6 0x7ac48c475b8022 0x1d6c38085d90d32)))) (q (q (q (w 0xbb43a8874b04e6 0x1c8c4d181d30056 0x44007800d0e66 0x1cbc2c8859304e7) (w 0xc7c01683270652 0x34030802b0656 0x2c72380c011001e 0x41c21a80470182)) (q (w 0x3ac0b5851d1312 0x1d4401082730eb6 0x2b8438085d1091a 0x1c8c0e9802d1346) (w 0x1ccc194872f064e 0x184015832b063e 0x36008800f001a 0x36006875f0f0d))) (q (q (w 0x1a0a007c58f0d35 0x162c4c440118aca 0x15e428b402181d6 0x343b5402b89c6) (w 0xb632685c4801b 0x19e2030c18301f5 0x14b457642738bc6 0x1d2e07681068e03)) (q (w 0xf543a8c3270609 0x73415982d68eb7 0x1d9e33887528ebf 0x72c457476b855e) (w 0x41a3bdc1d10eef 0x41a3c3c519128a 0x5b6075851902da 0x25160f58ad10bb1)))))) (q (q (q (q (q (w 0x2274104824f0d61 0x1e343bb424f953e 0x12b428c47778b9e 0x251412749dd8a36) (w 0x1062127c77b0eee 0x119621a841988ca 0x108c4564ae991aa 0x3454c48ad884a)) (q (w 0x26ae18689aa9533 0x1a5a57ec15f0809 0x9641224b1d8b12 0x2df60ae814296cf) (w 0x37a5ccc49308f1 0x15a438c4b9b8a52 0x19fc51584110ada 0xabc4b14ba38cd6))) (q (q (w 0x18860068620974b 0x1a245bc00d116d 0x343134069801a 0xe8e00683a28c4f) (w 0x27ba47ec00d11f9 0x3451949ef801a 0x27f600689fc9467 0x102021c00d0085)) (q (w 0x340404041801a 0xfe006803e8103 0x297a03ec00d00f9 0x343de4a5f801a) (w 0x1fe006807e8f7b 0x2982537c00d14dd 0x345554a61801a 0xfa600683e89557)))) (q (q (q (w 0xe9a581c00d1605 0x3446743a7801a 0x233e2068b0e801b 0x1cba587c16301bd) (w 0x1f1400a80170026 0x2d765ae854e974f 0x2ea606a80dd0289 0x2eae5cb82b90d65)) (q (w 0x174e01480270ba5 0x5400980170ea5 0x14842df4bad8fa2 0xea43464baf89b2) (w 0xe6c47e43a98c42 0x1ba25d8c68d0d12 0x15242a081710296 0x5c413f86228dd3))) (q (q (w 0x1dbc34d8abd0b5e 0x15ec50884f7084a 0x2ece15e866a8c47 0x2ac25dac1590289) (w 0x1242284ab189d2 0xcdc19c8048976f 0x13942738b648673 0x175c28b851d0c6e)) (q (w 0x156c2bd85448a3b 0x2ee6134806896cb 0x2eee1c9839500d1 0x58c5dc4bbd85c6) (w 0x18125dcc2e705c6 0x19a43ce4bbf8486 0x2f06155865e8f3b 0x27ea5e1c31f05c9))))) (q (q (q (q (w 0x115a4fdc099012e 0x141a5e2c455169a 0x2f263e68bc781b6 0x13dc2ab854d1541) (w 0x145c4ea8421075e 0x1dc03d87dd09b6 0x6dc5a949d580f2 0x145c13f80eb01ce)) (q (w 0x1d5c3bf8a110cd6 0x1e2c045874f09c6 0x224c1cb8af69797 0x17402f86910a9e) (w 0x224e26585b480bf 0x1ac4395889d02d6 0x2b8431c8bcd80b2 0x1fc436089d30c2a))) (q (q (w 0x94c5e58aa100be 0x1ec2e685d10c12 0x22c03c80770e9e 0x141c55c81010f16) (w 0x1ec3f285a913aa 0x25f202fc69300ee 0x2f240e987c90bca 0x1f144ea8ab90ba2)) (q (w 0x1ec03b85a900be 0x15fc13787e50d26 0x3fa02fc26f0fca 0x48e0918121015e) (w 0x7224bec2f30cd5 0xf3c1d841c98566 0x25c4a049d5880e 0x182c4d94bc98132)))) (q (q (q (w 0x26ce04d80990c12 0x154a5e5c2030439 0xddc16d4bcf8282 0x2f4e2af867e97a3) (w 0x534594cb290995 0x2f5e11881bc97ab 0x251c35986d50566 0x1e2c045874f0d8a)) (q (w 0xe1451782da97b3 0x2f640f486b2945f 0x1d3c04586c50f16 0x2f6e2b1867e97b3) (w 0x3225eec6150cfd 0x5041b94bdf8dba 0x24c4062890e97c3 0x15dc4c9490f8632))) (q (q (w 0x173c30d811897c7 0x2f96344860904de 0xba25f3c4770a99 0x18e434c4be981c2) (w 0x3ac2c9851897d7 0x27261da89c897db 0x2cdc03a80e70d95 0x2fb44c385190396)) (q (w 0x173c1a989a30cfe 0x17943e4866b11e6 0x9fc33186650c12 0x15dc34d86970c56) (w 0x25c045874f0b8a 0x1fc43c5809b0132 0x1b2e26d87c517ca 0x1b2c3fa84db1325))))))) (q (q (q (q (q (q (w 0x264e15c866a8d97 0x1b2e36585771659 0x1b2e365852f04dd 0x1a0a4cfc459133d) (w 0x27242024b2d8ae6 0x1a0c30483770cc6 0x26c04c80970cfe 0x2fbe1e489fa966f)) (q (w 0x2fc634d81750a31 0x17142d5852517c5 0x2a84271809b012e 0x9bc03b807900f6) (w 0x281a137c6cb0fba 0xed433184050c12 0x1f6434b869b0c56 0x15dc13785970fea))) (q (q (w 0x26c04c80970b8a 0x50a137cbe50fe2 0x22c48c46cb8032 0x2c4c16a4be38f16) (w 0x2f9630d86889627 0x17438381410489 0x90c0a1470780f2 0x1dc02d87070032)) (q (w 0x8840df81e28e0f 0x6fc0f04bf38446 0xddc0e382e297eb 0x182c4b28bf78b9e) (w 0x1c1e23b870697f3 0x15dc2bd8aa10a9e 0x1f9403c807700f6 0x106c2184bfb84de)))) (q (q (q (w 0x18ac2f0866497fb 0x101a5ffc09b0132 0x273e04c8097139e 0x1f243e282af1315) (w 0xcf419f86c30fa2 0x273c18383330656 0x1f6403c807700f6 0x27643ee433f97fe)) (q (w 0xabc51d433f867e 0x273e48487d89317 0x1f924ecc33116b1 0x1f6251dc26f11ea) (w 0x1fc43f28569166e 0x2a825ffc26f139e 0x1ec22c8b650e0e 0x9bc3f2807900ee))) (q (q (w 0x18ac4cc4707824a 0x273c59b87f096cb 0xed44d84b378fb2 0x1c1c5fd869b138a) (w 0x2522383c5ff0c02 0x17ec51d83b50776 0x1fc4304868106ee 0x29342a64949939e)) (q (w 0x2a8434987071292 0x273c3f88b370ab6 0x1f6403b807900f6 0x27ea383c26f0fca) (w 0x1f241da87d5065e 0x18ac5b286991146 0x2ae2383c7d90e0e 0x25262e785cd0232))))) (q (q (q (q (w 0x1fa43058bff0fba 0x1c1e38389cf0fe2 0x1f545708b1b11e9 0x1c1c3e8831f17de) (w 0x1d3c59b856d0ade 0x9bc3f2878b0116 0x1c1e3ec89cf0fe2 0x17a3f4c0b70a0d)) (q (w 0xac45f1405f8a52 0x258c179817504fe 0x262447a869711e6 0x9bc3f2857f09b6) (w 0x1e403b87070d86 0x17e02f87dd00f6 0x25c19383c907fd 0x28d43ec49b18132))) (q (q (w 0xabc1c48b6e93f7 0x15b44d886b10fa2 0x1d3c340867f06ee 0x28ac18c878b0116) (w 0x17624d8c26f0fca 0x28ee31c869904f6 0x29360c985851125 0x1ac43958a3b113a)) (q (w 0x1d3c4d8861500b2 0x28ac3ec878b0116 0x1f144fd87f10e5a 0x1b0c13787e500be) (w 0x1ec03c80770e0e 0xf124d8c33f0fda 0x12bc364871113ea 0x12c455e86970ada)))) (q (q (q (w 0x26c403880730b06 0x27ec3f88a2b0e5a 0x1f94045874f0faa 0x1b0c02f87c504de) (w 0x1ec03c80770e0e 0x26c62c1890680e7 0xd924fdc26f0fca 0x1bdc2e880a70496)) (q (w 0x253c44e84110dce 0x29d42bd8a250c5a 0xeec4e288a305f2 0x254c510878b0116) (w 0x27ec02f87c50632 0xac4335826f0fca 0x1e403b87070d86 0xcfc3f6807300f6))) (q (q (w 0x9bc2bf87e480e7 0x1a6c1da8406814f 0xc9c04c8097014e 0x1ce3ec80730fa2) (w 0x30405c896117b1 0xb4c16b837704aa 0x1a4c09586690822 0x1f1418c894504de)) (q (w 0x1fb42e8848d00be 0x1f244d181d3067e 0x1dc38386c300e6 0x2ab2053c07b00f2) (w 0x10342eb8637149a 0x16415a88b30e56 0x1cb4597866b128e 0x1e2c045874f1456)))))) (q (q (q (q (q (w 0x17c3e2826f0fca 0x268c0e985d1091a 0x1c1c36180730f92 0x29c03d807900ee) (w 0x17c50c87f080bf 0x1f243ec89a30c12 0x1a4c039812b0faa 0x1dc38386c304de)) (q (w 0x173a02fc07b00f2 0xabc17d40738366 0x1f541bb8bc88117 0x26cc137893a814f) (w 0x1fc43ee805f0fea 0x268c4e787cc8183 0x108422b85e50f92 0x25a42e785cd0232))) (q (q (w 0x3044c2809b012a 0x252204ac05f0fea 0x1fd44c286890c12 0x1f6204ac09500be) (w 0x1a043ea83771792 0x10dc5a5409b96e2 0x4661c58bc88183 0xed43e48a170fa1)) (q (w 0x102420288e1063e 0x26404b868106ee 0x1f6408c87d51366 0x2543f8805f0fea) (w 0x1f6433687ed1266 0x1b0a08cc05f0fea 0x1ec4d981190136 0x17c3fa807900ee)))) (q (q (q (w 0x1fd204dc0950fe2 0x289a08cc05f1366 0xcfe19a852901b6 0x1a021b2c5290a0d) (w 0x17c3fa879b014e 0x275420440a78232 0x26404b805d00b6 0xcec05387c880b7)) (q (w 0x1fc404d87c500b6 0x1e403b86c3084e 0x1f6402f87f500f6 0x15a435587dc80b7) (w 0x71c340867f06ee 0x1f9404d87c50b9e 0x1fc402d811904de 0x140a02dc7ed012a))) (q (q (w 0xe5c348405d937e 0x1e60e081e080ef 0x17c3fa866d00b5 0x36c19a82e680b7) (w 0x15ec2ad85ae80bf 0x25600a8aaa80f7 0x18204bc05b1201 0x5c3c140618166)) (q (w 0x26602d80150026 0x26e22984b508ad 0x2b5a053c1c116cd 0x19b433b41198512) (w 0xe5e2078b4084df 0x2972213c03b1619 0x23c36344b5898a 0x1b1e01c8a9e8cef))))) (q (q (q (q (w 0x2d4a373c6930255 0x9c45647078076 0x1dee013877a8e9f 0x1a21bcc20506f1) (w 0x2d6a3c5c05b02b6 0xb0c37347c58c1e 0xde616183788dcf 0xa4404ac05b0129)) (q (w 0x1f3602582208f93 0x10c23e8c04b0445 0x10ec2298455092e 0x5c00987488fab) (w 0x15323ecc05b002a 0x157c43a47dd875e 0x2c0a3f2c6cd10d6 0x50a3f6c05b0026))) (q (q (w 0x74c40940b38166 0x209c15b88248fe3 0x136429685be8feb 0x1a6c0ba851e915b) (w 0x1b54116451f8b26 0x6ec11746d5928e 0x2406132836c8377 0x24d2499c4c1012d)) (q (w 0x1164464493b8ad2 0x69451986629293 0xab24a7c05b0b7a 0xd04513495384ae) (w 0x16c10b804892c3 0x26ce3f08664930b 0x197426b83a30d1d 0xf5c36149cf80b6)))) (q (q (q (w 0x69c2e349d587b2 0x7b40f881d693f7 0x29760c2854e949b 0x1f3254fc3131049) (w 0x18b441847cd8bca 0x2ab609c83729557 0x297255cc3b511cd 0x57c0d44a5d831a)) (q (w 0x2ce0c180b295af 0x188e2ab84dd0c45 0x11bc03481330a9d 0x11cc1234b0380b6) (w 0xcf41394b0d803a 0x2a6602d8a9884e7 0xea602d83a90d11 0x17fa58dc28b0489))) (q (q (w 0x5c38f4b378d46 0x2d0602d80150026 0x18142ff828d0489 0x2d4e29085069697) (w 0x2b9251cc18d1471 0x1802572c05b002e 0x1bb2310c05b0c42 0x40c0cb80c90db6)) (q (w 0x13e42d8809f029a 0x16c5dd409f89b6 0x65e0f68840829b 0x16c2cf85a113cd) (w 0x16c00b8a968db7 0x279e13281e28ddb 0x7542e7825505a5 0x54c24686c4952f)))))))) (q (q (q (q (q (q (q (w 0x2d6e16982d70ba2 0x2d9e26f84e11141 0x22da5b7c255170d 0x16c03448b780b6) (w 0x12602d804880d3 0xe8a313c05b0c4d 0x16c47e43a380b6 0x277e02d89de91fb)) (q (w 0x27f2519c05b1465 0x16c46349fd80b6 0x5e02d8016918f 0x52009c05b0025) (w 0x16c52f401580b6 0x29be02d8a6e94bf 0xfa2530c05b14c1 0x16c1d343e980b6))) (q (q (w 0x3602d800c874f 0x2eda5d8c05b1761 0x16c5de4bb780b6 0x2ee602d8bb89777) (w 0x2b9202dc05b0671 0x17fc302828d0c7e 0x2ea65d482e88673 0x2ef6171834505d1)) (q (w 0xe6e1cd839900d1 0x2f261c7838d00d1 0x1a0211fc23f0029 0x14e44d64bd98c12) (w 0xe9a5f1c37d0562 0xe9e34686890c4a 0x16fa5f7c1db05c5 0x20ea5a1c5c91686)))) (q (q (q (w 0x1a25fdc7ff0626 0x153c2a6813908de 0xe7c1ce806897ff 0x300e2af85469803) (w 0x18ca602c0d705c9 0x9741b646338c6a 0x2c0e2cc8b028c6b 0x141a603c1e105d5)) (q (w 0x18c0f04c098a4a 0xd24f7c9ef01c2 0x11dc5a546bb8d76 0x303637986c49817) (w 0x199432e82630559 0x4c00b8742981f 0x304e0af81aa9823 0x1a3a60ac2850cc5))) (q (q (w 0xf241b74c178746 0x306e19483049833 0xbaa60ec6e50259 0x13644934c1f83be) (w 0x1a46008c04924f 0x2d744f08552980b 0x308e1e884069843 0x1762608c0151821)) (q (w 0x2272612c1eb0c62 0xec21dbc3b70772 0x2ab2613c06500ce 0x18745198aad829a) (w 0x11bc52f4c298c02 0x95445a4c2b80d2 0x15a442f4c2d8c2a 0x30c615788b8985f))))) (q (q (q (q (w 0x2202619c56909ed 0xb844394c358afe 0x15fc4414c37910a 0x263441a4c399122) (w 0xcdc1714c3b9042 0x30fe4d18836987b 0x198a620c82314a2 0xf243394c43855a)) (q (w 0x13140438c43188b 0x2242623c54d0b3e 0x2d1c41b4c419882 0x125c2f28c46968f) (w 0x7421883af00ce 0x7745dd44978bc2 0x141c1a2812315ee 0xf7c03483cf035a))) (q (q (w 0x111422485e50b7e 0x167c45384670966 0x48e5ae8139010a 0x22420d6c62d110d) (w 0x292c430434594a6 0xf7c599888887bf 0x1a441da8c45068a 0x182c4d144498842)) (q (w 0x153423a844894a7 0x125c5ae83670246 0xfd61fa86628893 0x10840918ab90689) (w 0x1a4422484bd177e 0x48e24b8b5d06ce 0x292c41881d31039 0x1a6c1a244498ba2)))) (q (q (q (w 0x1534622c577092f 0x48e2f08122988f 0x154a624c3af0aa5 0x10c40328c4b8286) (w 0x2141d78019003a 0x136c4264c4d8246 0x314618f82e2989f 0x176c4364c539802)) (q (w 0x65e0cb881a98ab 0x315e0e286710401 0x141a488c2b11221 0x4ac42b4c59888a) (w 0x31760ad814298b7 0x314c06e81dd00d1 0x204c529885298bf 0x141a630c6e710ae))) (q (q (w 0x21400c8b5d18ba 0x48e0918c4d088a 0x1542625c0191895 0x312c626c18d030a) (w 0x7421883af00ca 0xa4c14586009897 0x8f44e081c498c7 0x15340c68015012e)) (q (w 0x312c0918421075e 0xf841f180149897 0x319e11e81c498cb 0x1a942a64c69851e) (w 0x141c62e8c2098d7 0x20c6258019088a 0x48c52e801518c6 0x31a421089c09897)))))) (q (q (q (q (q (w 0x312c0918a5d002a 0x312e0ee826a8247 0xa1414984410cc5 0x31be0588c5c98db) (w 0x10c2638c12b1099 0x1e9600b80130f4a 0x31d64538c738aa6 0xed42108c47075e)) (q (w 0x31d263bc3af189a 0x1a3a63ac3af189a 0x1534262866307e2 0x31d41f58c490f4a) (w 0x31342208c6d18ee 0x225443143eb875e 0x1e96525873e87e3 0x229c00b80130fb2))) (q (q (w 0x31261d78c4d0842 0xebc1da8421188d 0x311e0918c6d1892 0x311c2a983670d21) (w 0x31621f5c3eb075e 0x30840c28c4798de 0x18b444443eb87d6 0x204c52988269893)) (q (w 0x31b6095885310ae 0x141a63ac5b90cc5 0x20da63bcc2118de 0x202a63cc849061a) (w 0x31ee42388351316 0x2023f8c7f1104d 0x311263ec9e1083a 0x1a441da842118d6)))) (q (q (q (w 0x50463e854d06ce 0xd9e1f581231842 0xd7a1f5c9870ff9 0x311642a88330562) (w 0x19aa635cc0105d1 0x15644104c7f989e 0xb8a640c889108e 0x2f3a006c31f001a)) (q (w 0x1532641c013097a 0x1d0a642c8bf18fa 0xa4c2ff4c878d36 0x31ce1d78c729913) (w 0x322463984b50a99 0xd9a25ac3af189a 0x311c2a74c8998c6 0x1a455780989917))) (q (q (w 0x1c8c0e986c301ba 0x5c00985d10bca 0x29743528c8a991b 0x323e0918367096a) (w 0x323c1da842b190d 0x15dc0918367096a 0x4c6238b5c991f 0x12d452e8c8b191e)) (q (w 0x12d6644812306ce 0x1fa623ca470025 0x321a44dc2931136 0x131400b8c878aee) (w 0x153444d85ff0d4e 0xed41d78c4d179e 0x226e25a83670246 0x2ffc11d86a30c01))))) (q (q (q (q (w 0x1d0a647c367096a 0x8ec64786011392 0x48c5f388bf17fe 0x141a647c4b506ce) (w 0x11042378445191a 0x1084353859f0bfe 0x323c64483670246 0x321a1b3c89b14ba)) (q (w 0x320c09183b50856 0x297425a8c8f1912 0x21c2091c3671136 0x4c3d243679306) (w 0x12d63ec8017002a 0xb92353c08707dd 0xa4c60a47a59802 0x29761be88289137))) (q (q (w 0x1ff260ac32305cd 0xc841734c8781da 0x1a9e04286a69913 0x22e2646c4db10e1) (w 0x2b0c00f4c8f8622 0xdac2aa4c918fb2 0x8ec31e86009927 0x325e4c18872992b)) (q (w 0x32661f0859f002d 0x278264dc93510c1 0x1f742a68c8b010a 0x219421083de993b) (w 0x32862cb85be993f 0x12d2651c0130285 0x198a652c59f0b42 0x32a63228ca78546)))) (q (q (q (w 0x108464f8c9d194a 0x20d264fc6890882 0x299c2e64cab83a6 0x32be5258852995b) (w 0x2bfe15b8aff1389 0x32c622284410b7d 0x32be65683bb195d 0x32ce42b83bb108d)) (q (w 0x125e1a28497195e 0x1a5c657c62d10c1 0xc1418f8c6c996b 0x21c26281ff1886) (w 0x2cc0c380190b52 0x154c0328067149e 0xd12059c431075e 0xc7c6574cb78842))) (q (q (w 0x308265cc6971556 0x6fc17380dd149e 0x1e5c3de87b9060a 0x318465c47b998da) (w 0x1ee45e38c6c98c3 0x15dc0598cb718c2 0x111422085e5092e 0x15dc64f81230842)) (q (w 0x271442240b3993a 0x32d415189a08f73 0x154c03285771946 0x16541a289e10862) (w 0x166463b84210b32 0x327405984450882 0x295443340b3993e 0x61e0c38c6e9343))))))) (q (q (q (q (q (q (w 0x2ca630c3bb1079 0x27a43fa40b38d12 0x27a663782e88feb 0x2c4636c3ab00f9) (w 0x31de2a78c8b0f16 0x1804331828112a5 0x179422080b30c7a 0x1fc63f885d092a7)) (q (w 0xa8c30080150489 0x1aa455786630b42 0x48c454844112a6 0x2b8a4a9c0b30c7a) (w 0x2d0437686c314ba 0x2d2a64ec01315ca 0x15342a98a4f0032 0x10c41d7806500ce))) (q (q (w 0x15340c38552993f 0x1a41d58782996f 0x1fa65cc0dd01aa 0x32ee034824501a6) (w 0x8d465ecc9d0fb1 0x180465c823f1976 0x32fc3208098997f 0x141c65b8475085e)) (q (w 0x32fe0598445193e 0x32e43f8c12b0fe1 0x31de2108c770b32 0x25360ee894d0389) (w 0x4ac42886c110b1 0x1e2c058807d129a 0x32c6217854f1962 0x253606e894d00d1)))) (q (q (q (w 0x32e6095869710b1 0x32e406a894d0f79 0x17f465885770b32 0x32dc65f8c770c56) (w 0x111464f842f0a0e 0x17fa4a6c9530166 0x31b40344c77875e 0x4f6099813d193f)) (q (w 0x62c05a8c6d1885 0x11bc041813d0a9e 0x17944a64c6d8de2 0x32c63d48662929b) (w 0x22e211fc23f0c01 0x95c3314cb98776 0x32dc23a823f1976 0x31dc21786010a0e))) (q (q (w 0x31de0598441088a 0x304463988ff1915 0x31dc31586410c7e 0xd8a639c9530166) (w 0x35464f4c7786fa 0x141c2cc87f101ba 0x254c210813d0a9e 0x111423785e5075e)) (q (w 0x327e0598c730de2 0x30040348c4b00f9 0x2cea65dc0dd01aa 0x32ec2834cbf833e) (w 0x19442fe8cbf0fe2 0xebc2f28445193e 0x108463986f108de 0x2f944a689530166))))) (q (q (q (q (w 0x12fc4f040b38166 0x254e0ef82e2929b 0x8d632382350c01 0x21c441a88eb1015) (w 0xc3418c87fa91d7 0x17fc146860498e7 0x32ee1a58792993f 0x2032057c0af007d)) (q (w 0x3306439884916be 0x13da661c2b71089 0x75a662c4fb02aa 0xcec5054c0d981a) (w 0x1532663c401080a 0x129c3f149b7936e 0x4dc03f82449993 0x3446354ccb80c6))) (q (q (w 0x2bf60b18afc999b 0x2cfc3ec8c33003d 0x5743674c33802a 0x235e46b875c8d9f) (w 0x4f2667c63d0d51 0x153c24989e10c7a 0x2e162d08085170a 0xd8c1af8277045d)) (q (w 0x9de0b8812e845f 0x153c2a9859f13c1 0x11d42ca854c99a3 0x335613083b099a7) (w 0x214266bc32105c5 0x1043a84cd98afe 0xc4465c4cdb807e 0x16f42024cb9856e)))) (q (q (q (w 0x337626d88728b7b 0x213261acc35111d 0x337e42b88510ad2 0x338604a87ed0609) (w 0x222443f82e110d9 0x338e2928bc685c3 0x212a672c6c70bb9 0x33a63418ce794ba)) (q (w 0x30844f0808518dd 0x17840594ceb996e 0x33b665b85068167 0x30aa3e0c0870f81) (w 0x2c445f44cef8c7a 0x319c00a4b118716 0x4fc2cc855097d3 0x1b4c5748baa8aa3))) (q (q (w 0x1644a3866b0e4a 0x15cc27d81d10d8a 0x1d244c184db0ba2 0x7c019804d0112) (w 0x14dc2f48bbf0672 0x156441e4339869a 0x22d2369c81710da 0x185c4f98bab9476)) (q (w 0x1734656820f0fce 0x23cc64080271496 0x136c36985d1198a 0x2fa40f281fd18aa) (w 0x292c3a44c55802a 0x165462a8c678e7e 0x15445e783450a9a 0x179422083391942)))))) (q (q (q (q (q (w 0x2f3c218847d0aa2 0x2cc16183af00ee 0xce621089c10842 0x1dec27f81530d05) (w 0x30cc2e884df09c2 0x20403e87470ad2 0x1fc01980890e92 0x198a26fc01f0e46)) (q (w 0x19145f484e18506 0x2e142e881c7002a 0x179426f8441114e 0x2f3c218847d0672) (w 0x2cc1d7842100ee 0x20c3248c428aa3 0x298c27048a7810a 0x1f72270c01517d2))) (q (q (w 0x13840438c43098a 0x27045888bbf114e 0x11f426f806700ca 0x1dc2108bcf0862) (w 0xebc19c85e50aa2 0x21b219cc0b30882 0x111419c43af8ad2 0x8dc11d8c668673)) (q (w 0x137e0a6806906da 0x137a2a8c60b10c1 0x141c06e80d5085e 0xce4210812300ee) (w 0x1a5c3a140778166 0xe2c4ec43398c56 0x1de222807689bf 0x20d23eec24306e9)))) (q (q (q (w 0x270641088a79346 0x1c8a5f4ccab1041 0x2122619c733131a 0x8dc0e24c43932a) (w 0x210c0e989aa98ab 0x319e4438831103a 0x17442e6860b17d1 0x2f3c19c85fe9943)) (q (w 0xc3418287528673 0x32ae01f8041060e 0x153c249813900d1 0x21c62b4cad8a9a) (w 0x153465689e1046e 0x167c22084e098af 0x13860598b8518ae 0x1fc21086891949))) (q (q (w 0x2cc64286ad179e 0x2e144bb8742970b 0x15dc3568bcf0e7e 0x13825c2c0b3190a) (w 0x48c65682371202 0x292c63344e18166 0xa7414a81fd1876 0xdb41bb8ca90766)) (q (w 0x10846528645047a 0x13843448cd10272 0x2e1403b81230882 0x30ea0fec5e50166) (w 0xdb41cc84e18892 0x108465685e5046e 0x2cc5c280770246 0x1dc21084e08733))))) (q (q (q (q (w 0x18b440e4b858bca 0x315e0fb82949877 0x2e143138cb510cd 0x7f60fe83990aee) (w 0x30cc5378a630029 0x10841b688bf04ca 0x4fc2a684750246 0x2cc5ff823b0a9e)) (q (w 0xe662f2807703fa 0x16840a08ac71905 0x154c1b4860494c7 0x319e2a5836e970b) (w 0x17fa19cc5770672 0x48c19c863d18ce 0x283c1cc81fd0166 0xce60fe80b30246))) (q (q (w 0x58c6198c6d1905 0x9042fe8069071e 0x2e142a583750476 0x30ce2108b850926) (w 0x319e5df854b0fb9 0x319c03b84411865 0x48c05981fd0732 0x1de2f085e50672)) (q (w 0x1bc40178c9f002d 0x7f665a83448167 0x198a19cc5e509c1 0xce21ccc4b7098a) (w 0x1dc20e80b30842 0x95c1cc80168673 0x1a40a6836d0466 0x4e409183390852)))) (q (q (q (w 0x1dc20e85530de2 0x13860e685d08673 0x30ce41d83111029 0x205a19ccbb10671) (w 0x5a633c82b03a6 0x31b62ca84050546 0x17943f8831f092d 0x125e2bb8c6d0806)) (q (w 0x125c2bb842103f9 0x6c5be8a4f02b2 0x107437880b30aa6 0x108409180770672) (w 0x22cc15f89628247 0x159c24bc94703fb 0x220c1b381d10396 0x1eec3f788711042))) (q (q (w 0x174401383df10ae 0x1084654842b0bca 0x154c52781470816 0x5c05983390036) (w 0x110403b841d0de2 0x48e09185970b3e 0x74641e895b1001 0x1a421b3c3111079)) (q (w 0x48c2a986f116fa 0x1dc20e801b0672 0xce65be89e88247 0x1106155832707fd) (w 0x1dc20e81230a99 0x48e151840480ef 0xa061b682810801 0x21fa3f8c38b0666)))))))))) (q (q (q (w 0x15a441e43af875e 0x166400b495b9082 0x259c43849e98b2a 0x21b2636c857108e) (w 0x7b441e4ca59306 0x24b40344cd1902e 0x295e52b8866925b 0x1552678c6450d51)) (q (w 0x30c2679c017027e 0x1d4c3a287230622 0x2abc03447338e66 0x33d62bf87469863) (w 0x6f267bc471002d 0x48a0dec2b303d2 0xf2460d41238796 0x2db63208b6c9837))) (q (q (w 0x3012376c0130dd9 0x112c2e14c058662 0x2e6c2814cf98b8a 0x11ac0344b9b8a16) (w 0x33ee2a7854d0272 0x33f632282a30529 0xd2267fcc83117d 0x340620084050342)) (w 0xdca31ac38d0c69 0x340e5e485530bf6 0x1fe2682cbc91831 0x683c3170636))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,15089733908562725355524),(6,7859231815839407055012),(7,69825095778335),(8,68725584134173),(9,113261375897747),(10,113261375938718),(11,113262785314974),(15,954869784503271508),(16,50033483571225),(17,17716936713),(21,6510305350),(22,1076490618170753184),(23,129758144454863),(24,53332421304345),(25,106663500726279),(26,17717067785),(30,106663500726409),(31,106663500767378),(32,106663836401810),(33,109414427410578),(34,954869236425367636),(35,1459212463857246274),(36,11275534473),(38,106663500726277),(44,15089778950057228369924),(45,136901614280841),(46,14497259628),(47,959366237774971033),(48,10403119255),(52,13691617436),(57,7248076835),(58,14942214005766452543494),(59,129758010237125),(60,94569476980901),(61,572025878663094352),(62,106663500832914),(63,106664373272722),(64,113812473921682),(68,106663500726289),(69,252231819259592726),(74,113261375971486),(75,113262516822174),(76,113262583988382),(77,1044953874698895496),(79,29319919527918513334501399),(83,102266259726501),(87,106663500767381),(89,1062978719374196931),(94,16118613646840965749856204609550336004),(95,10140227016895845920811819837317568344313110331398),(96,53331615997977),(100,10182836931263069331474),(101,10182981046451145187346),(111,810733705035423890),(112,954848893111279762),(121,10256632915856673923090),(125,86871620378770),(126,100066162573463),(127,100066162565266),(132,8228117156068496638111),(140,102266125508775),(145,869298094726308000),(149,1144037462735388731),(158,589330793994154389098380648603),(166,112162871140533),(181,8523096095),(182,369325957850538004),(183,571989592027619350),(187,571987942693027871),(195,122608030015637),(202,101553347930353202100412441),(203,1008906383364194343),(204,1297089475482230814),(212,864779649745649816),(213,1008894837821505688),(214,1117021358972141679),(215,1008911880453079192),(221,10994736877532027912235),(222,238713872746577955),(228,252230718942634004),(231,12629004730224578821920678820347691012),(232,64079783739011503143403558),(235,10773132750418941878306),(240,94569275629730),(241,98967590576290),(243,307032101584110996091390001156),(250,10846928735012546469922),(254,117571172201285231145172996),(255,95668787273890),(256,100067236446375),(257,100067236438178),(259,140202632265766),(261,11215872622586547699720),(263,671751),(268,3219781),(275,149742188193606608414934943404820988477444),(279,737844302162181460226912567322),(282,1148547663123570861),(287,8781713157804248031390),(293,1342130966160039973),(294,562984042241605677),(295,106180727484070452819372256062149490688004),(311,136901613830197),(313,136903694753961),(314,104466222637083),(315,10404369016175146000402),(320,7121298999747731194031),(332,1062978715951358114),(342,864788446912544936),(352,118779101842672837326028818),(368,9298212978621948969028),(402,7121289989799294664864),(412,6863004037123065208978),(415,959366237774938265),(418,1144052859521712196),(425,8388976681),(429,1121523865061171353),(434,14295441556),(435,7822239208911122407465),(444,76775939702581303783628841),(452,4685725226541284319257),(459,178126521458757),(460,129757339050160),(461,139101912670395),(465,139101912703165),(467,2072757),(468,16980467893),(469,1071986469458256035),(470,1135012671898730676),(471,8634085149369223168093),(475,118477608298068373619736582),(483,130857454641328),(495,128655746375748),(499,1144019871287689398),(500,16980361435),(501,6862873394245863424055),(504,1116998272919437369),(506,8781713142959968870585),(524,6693457639697236299200673411006531),(531,14462675234789779685392),(536,116561924366530),(541,13826056386),(544,7121298999747462635680),(548,1053941280126509124),(562,817072465783354040429769687107),(576,423388398255448090),(579,53332622811168),(587,14124589081770527141531298341595430916),(593,12396648918929650581536),(594,8523489359),(595,6510329873),(600,8523472958),(602,9298212968723794608196),(604,129757943029936),(613,184723389923404),(623,959372836052836505),(624,4563836963),(633,46734814511125),(654,314465182317976365259011702788),(655,69824491864095),(668,38386826277023841251713074),(680,128655746375789),(684,69826169462825),(686,21103076649220553042591711637287256068),(698,1947341606001797778061369811271684),(707,745551),(710,8523571279),(721,139653010940122),(723,4611938249145994944537),(734,68010305542538203281981616),(745,884741),(749,8523702310),(755,1058450378654703791),(758,8389304397),(784,1139541563380416668),(785,4685909893919564496902),(787,2072769),(793,117572721930475793989894150),(794,1067459227311104173),(827,23575750731575332442406918),(830,382836208453361689),(834,14351940706808008589316),(851,1144028117624897718),(853,959370086870974617),(854,128657827389637),(855,14499438098204019703812),(856,14499483139698522718212),(857,14647012050793696116740),(858,14942159955973048942596),(859,14794631044877875544068),(860,15089787958356128956422),(861,26038566921),(863,3252489),(864,8523726945),(865,927840490963058740),(866,14610163604140780027908),(867,193138594917351635189179219972),(868,14942204997467551956996),(869,837759151493054619),(870,981901275388715101),(871,869299194036461723),(872,14610172612439680614406),(873,8634031089683906158676),(874,1541606744826354489052078899593220),(875,7121298999747328417952),(877,9408956492909703970936),(878,3252501),(880,3252503),(881,1582161660512826952449269436645382),(882,3186971),(883,1008898684031033397),(884,127961291594075644193300841144209903845382),(886,1117005968963780728),(888,14698496159),(889,3252517),(890,3252519),(891,3219755),(892,3219787),(896,16711950520),(897,3219821),(898,3318091),(899,21460130551753330342887428),(902,68726725124165),(903,68726725288027),(905,981891382267494490),(907,3252549),(908,207996898736464508075831853060),(910,3187019),(911,873800593164091450),(913,873790697559441448),(918,8389042221),(919,873787398353469464),(921,614076899103225508997991907390),(924,3187055),(927,1053948976305422442),(929,1144020968852832382),(930,1116999371088609400),(931,1008912980031717472),(932,1135013769598091388),(933,252231817850200084),(935,210470662604424519479910858758),(936,7121298996997744017558),(937,873798394140835894),(939,8523571262),(941,9408708772936610529430),(943,30789882634260),(945,16711688345),(947,1148524568480202806),(949,9408713264989821378611),(951,423388948615307290),(953,11419052099932818761528635998393322150007824056324),(955,2190688424029140566354199616471044),(957,188186834760201105790816354310),(959,8523571222),(961,106665514123410),(963,68009751568183511698554900),(965,112161730027669),(966,7248125993),(967,130857655943341),(969,828761848514101396),(971,959367887847751827),(972,118479416146543790858043398),(973,562982392772861993),(974,373837805493084198),(976,30790016974889),(978,918840439205175444),(980,1071986469458288813),(981,869299194305052705),(982,981884784526180375),(984,7969952820925654655112),(986,7969952820926124441736),(988,9150404785519161229371),(990,9371954918369550155922),(992,139653010940079),(994,7181082669),(996,131405465313438),(998,828759099802173593),(1000,8560118009301034107033),(1002,8560262144282802536584),(1004,1135020367473262716),(1006,1058450378587398298),(1008,114905475432540),(1010,1008926177526521949),(1012,14497259541),(1014,113261375897751),(1016,9187347847901594689711),(1018,102266796671027),(1097,12396648918378955243552),(1098,864791196093849657),(1099,972894630655205529),(1100,65288746528717261354745992),(1101,129756332286127),(1102,14462598659850004201478),(1103,1582191371073917402547305542893572),(1104,193138595433860469253046665220),(1105,69826370822199),(1106,869299194237984922),(1107,1135006070466248745),(1108,140203504918735),(1109,1351788),(1110,16711950558),(1111,1541626551262151142884897198227460),(1112,1062978719374139562),(1113,14351864145614343290884),(1114,1582216129875072045039775274549252),(1115,1071985916615409820),(1116,279253966913945641),(1117,279253966913945625),(1118,7248453699),(1119,122060489056403),(1120,986391685037809818),(1121,81919790981202),(1122,16980222155),(1123,1076469725167837367),(1124,68726859587658),(1125,8523702342),(1126,1071985917487964323),(1127,6308798531),(1128,30240126869524),(1129,562982392772861988),(1130,671823),(1131,98959805005829),(1132,5),(1133,68725987041340),(1134,8560158546095726968968),(1135,9187523489935121498248),(1136,869298094323605664),(1137,69825498669118),(1138,1148524020402397338),(1139,14966317118),(1140,118761551667395),(1141,9298113875236864622660),(1142,1148547662452744368),(1143,696325),(1144,869299194036560032),(1145,8523497551),(1146,8523620414),(1147,418867204697006109),(1148,9371950397727291392174),(1149,14497259725),(1150,16980484252),(1151,14966317166),(1152,855786745148817573),(1153,1148521271623344282),(1154,1736709),(1155,8523595855),(1156,16980123829),(1157,986392784549527699),(1158,100063678734341),(1159,4464494909193460293657),(1160,562984042241630234),(1161,12818833505),(1162,869297544769216676),(1163,869299193835233440),(1164,193137688850243785514731831302),(1165,128651249950725),(1166,69825498406967),(1167,16040058974),(1168,129757943038127),(1169,869299194305118377),(1170,1139516820946329748),(1171,123709957603481),(1172,140203303493808),(1173,127557242020016),(1174,7527140881267801981084),(1175,270246767524782099),(1176,3136216739298148761625),(1177,1004412131129745566),(1178,8389484636),(1179,117570471166459236979884036),(1180,68726725288021),(1181,68726658179157),(1182,414377900465627161),(1183,50583239565337),(1184,9408708775686597640352),(1185,6174711828),(1186,30789480030244),(1187,14315015698961427202052),(1188,111608819728491),(1189,1941540),(1190,131407344656581),(1191,71939757250217604042588321),(1192,16980074677),(1193,846777897163530409),(1194,16711491737),(1195,129756332163241),(1196,99740438883837766401540138),(1197,8265096208206829166646),(1198,252231817850200072),(1199,5503410231),(1200,9187451419146339950740),(1201,696370),(1202,8389484604),(1203,5704736823),(1204,2072685),(1205,436900846270406681),(1206,8389484580),(1207,68724644552745),(1208,1724210337328127398455371941068804),(1209,4698071081),(1210,14295400517),(1211,8523702366),(1212,8523702369),(1213,69825498619926),(1214,45084205047831),(1215,12818833502),(1216,1958087),(1217,6174711876),(1218,101716705083529),(1219,51682549882905),(1220,6308929558),(1221,34088551882777),(1222,4563836969),(1223,12684599388),(1224,9999974485),(1225,5503377443),(1226,5503377461),(1227,7382425635),(1228,7382425641),(1229,3136198723250170396697),(1230,1941572),(1231,130857655181387),(1232,1144019870952112222),(1233,7248191529),(1234,118761551200325),(1235,959370086870974611),(1236,382836758209249316),(1237,544968543952085028),(1238,68725651234869),(1239,15905824860),(1240,8523620431),(1241,8781695110962830098524),(1242,828761847171620956),(1243,1148547663123931338),(1244,51683153862681),(1245,10134208582),(1246,1459212464327065669),(1247,1613932),(1248,1135006073419169900),(1249,6510305302),(1250,69825297080375),(1251,45084070862875),(1252,16040583295),(1253,745522),(1254,6107357237),(1255,9335124487766290473153),(1256,544969643463712790),(1257,68725987065885),(1258,9408767325230800994356),(1259,1368134),(1260,959372836119945369),(1261,270248416993779748),(1262,5503574038),(1263,139104127262869),(1264,128656686538949),(1265,14351918195407746891782),(1266,5503410229),(1267,103915929772194),(1268,1013432526403297454),(1269,8191228156125528604762),(1270,1148545462288375977),(1271,524942193923181557990164701330),(1272,283757564930498568),(1273,8523276319),(1274,51681744576537),(1275,123709621436440),(1276,571990141984759834),(1277,8302034751047790502041),(1278,1071985916682657962),(1279,1071986469257191600),(1280,130857454805168),(1281,119860995194963),(1282,1058459725174702275),(1283,12684599404),(1284,8523571270),(1285,123156108107928),(1286,9298082356639026282652),(1287,1058450378654703779),(1288,69826371133531),(1289,6789163015433339715732),(1290,3468240117675648557078),(1291,279255616248537129),(1292,139104060186811),(1293,1144014372185555014),(1294,562980743304069149),(1295,4611938249146934468633),(1296,69825498406943),(1297,69825498374175),(1298,499930348655099951),(1299,7969822195093433688212),(1300,68725651185693),(1301,68725986730013),(1302,7248257069),(1303,562980743303954461),(1304,1058450378654703789),(1305,15906726044),(1306,16980123835),(1307,123709957972128),(1308,122608164495519),(1309,1040431),(1310,8560262142083242205337),(1311,127558315794608),(1312,16980467900),(1313,8301904131263823216797),(1314,8633891473697612832933),(1315,129207516225743),(1316,1121502422638174372),(1317,8389484612),(1318,10773146265616138952741),(1319,1004404981955256466),(1320,1144042956669296749),(1321,68726657818665),(1322,864793395251372126),(1323,1144019870682701883),(1324,14966907074),(1325,122607761555607),(1326,864790092890742843),(1327,130857655943324),(1328,1071985916481134748),(1329,9408897946114548261011),(1330,1008928922883293336),(1331,1053942376752324662),(1332,819747501359702073),(1333,959372835851509917),(1334,1071986468250493104),(1335,1071985916682657955),(1336,1044957723593662600),(1337,9150593986731625611357),(1338,279255616248537126),(1339,139653010899039),(1340,819754099503210553),(1341,864790095776915513),(1342,6107390005),(1343,1144034158428504126),(1344,119860994990133),(1345,1008926177526276180),(1346,5704736821),(1347,981883681323606068),(1348,16711680054),(1349,32439351566377),(1350,50583239802957),(1351,53332018872397),(1352,136903828127798),(1353,1416267477408586064645015188729272055726391300),(1354,9187487407804271468585),(1355,30789882757165),(1356,16980467905),(1357,136901277696052),(1358,7181017129),(1359,6715425557287482589209),(1360,981897980142665818),(1361,6107455538),(1362,7969952737353038970921),(1363,69825297080351),(1364,307042076882410848209233641476),(1365,1053941277374930996),(1366,8080592741425252483229),(1367,1071986467646480557),(1368,14647124667723489001476),(1369,14647124649581547143172),(1370,14351949740946371952644),(1371,436899197338689561),(1372,14966841471),(1373,544967994061987881),(1374,69825498677327),(1375,16040845439),(1376,16711852180),(1377,563003285439995957),(1378,252231819058339862),(1379,1148547110146531482),(1380,103912238227541),(1381,60480320806954),(1382,9372022455321329320094),(1383,50583239565331),(1384,499930348118155300),(1385,30789077336081),(1386,139654687866934),(1387,864779649745617045),(1388,14499523693536048365572),(1389,12212095882857438904326),(1390,12080611380),(1391,53332488478751),(1392,1040463),(1393,544968544220520489),(1394,7600842277073078861864),(1395,8389091373),(1396,99740291233319584879116355),(1397,6510313489),(1398,16711876792),(1399,21104029974474776713742284939205853188),(1400,7859159740101682217107),(1401,130857723322411),(1402,172881887401907211328697702308715813715972),(1403,98966449619093),(1404,130857723322443),(1405,548914),(1406,869299193499590805),(1407,69822948245559),(1408,1071986469458387117),(1409,8670983144969795371167),(1410,1058450378587496602),(1411,1121501864157159465),(1412,6308929606),(1413,554662426678488026637833257096),(1414,7637866384454172639403),(1415,851279295821291666),(1416,64080189725060445274079378),(1417,7859195713916340969522),(1418,563016477834649641),(1419,8191340774156578226328),(1420,7382310947),(1421,860289794953273506),(1422,8523726939),(1423,68725651234845),(1424,68725986779165),(1425,116561117929525),(1426,1927017100693637863179502787624964),(1427,14228652082),(1428,24483625881569502293000196),(1429,252231819259617302),(1430,68725181480989),(1431,5503361059),(1432,30789882683409),(1433,8523702334),(1434,116559507513384),(1435,1148547663123792063),(1436,123709555318944),(1437,15101264032),(1438,123709555220633),(1439,8265069193209423577184),(1440,927843789497942074),(1441,8302007725050905723032),(1442,1342104577746755623),(1443,1144013272673927236),(1444,104466155413658),(1445,8707921659766498492578),(1446,13826056389),(1447,1044958823105216648),(1448,120410080764061),(1449,15101239444),(1450,1121515068431302792),(1451,138554371817629),(1452,959370087072440473),(1453,8032104090901542755463834217086980),(1454,14698537114),(1455,51682751209497),(1456,68725986992188),(1457,1724175665335251888982071854546948),(1458,16039469097),(1459,210474894767211445208911839236),(1460,51132995510322),(1461,12175256455500821782597),(1462,129758144192687),(1463,269893900405549592242462785540),(1464,68726724976693),(1465,5704753181),(1466,4464494904794943995929),(1467,869299194237984938),(1468,571989592027619353),(1469,1148521271623278762),(1470,851282594758877330),(1471,1139516821349032106),(1472,122060489056415),(1473,140202430914719),(1474,8707921669113421209787),(1475,188185324230183448801647394820),(1476,265743168031735830),(1477,265743168031760409),(1478,12175351037690066329669),(1479,61029204246567),(1480,51682549882911),(1481,68725584338964),(1482,68725584339004),(1483,5704704019),(1484,981897982089142466),(1485,959374484850311314),(1486,5503361043),(1487,5704826902),(1488,8191340759310620917906),(1489,2535568624823941460187985020583940),(1490,5704704053),(1491,927837191354384408),(1492,65894316328748937045590171),(1493,2576059161281104684444008994357252),(1494,927841590474686518),(1495,15101313237),(1496,2072763),(1497,5503410211),(1498,981873240057274514),(1499,8560226107788530876568),(1500,1067465274222354596),(1501,918837140670292132),(1502,614082641869839596455638401188),(1503,1062978718233223331),(1504,1071986469257093289),(1505,869298094457921684),(1506,1044953874766086280),(1507,118761551470745),(1508,112163139592379),(1509,574459190847246546381307134088),(1510,172879561192025275905026669716383473909764),(1511,120410080764051),(1512,851211119455666196),(1513,68726725238869),(1514,200569863221817365533372317700),(1515,6044420522707795552963828151255075),(1516,15905824828),(1517,68726725238861),(1518,8389361741),(1519,14646948997100780822546),(1520,986391685037899923),(1521,4686035994707587719221),(1522,2072811),(1523,129207516225731),(1524,1135006073419169829),(1525,8523333679),(1526,69824491544601),(1527,846777897163497635),(1528,69825297268767),(1529,70124486750212318741995656),(1530,94569275646117),(1531,101167217344573),(1532,101167217483883),(1533,864791194214801465),(1534,116561924382917),(1535,1058467972921122988),(1536,112163139592373),(1537,4612095892728226332698),(1538,918840439003775129),(1539,56826302738952798155849876),(1540,123709353566356),(1541,71335294313373298058428578),(1542,1541591888941272553707278082113540),(1543,8781695128561392140456),(1544,1144027566728003710),(1545,1008894837821472917),(1546,824258248618221716),(1547,139104060276929),(1548,869298094726373530),(1549,7121285486198660472982),(1550,14351828114618972332050),(1551,6936804533563641110676),(1552,128657558904986),(1553,7121271975400449630368),(1554,7181033513),(1555,1135019818724311220),(1556,8781708645407252717738),(1557,1071985918628692124),(1558,20771398409923192490702219710784651268),(1559,1008911878036627541),(1560,8781713142960707084444),(1561,864791195288543289),(1562,1144050659827318879),(1563,9371954912317672497220),(1564,1144052858850607199),(1565,1053934680305164328),(1566,1121499673456353444),(1567,1144013269855207465),(1568,9372081025205491007614),(1569,1144014369366622261),(1570,74960263815616336570581018),(1571,8670969634168966987923),(1572,1135035757481656431),(1573,71333560148283137287602339),(1574,120410080796831),(1575,116560715472954),(1576,869298094457921700),(1577,918840439138066596),(1578,842268249215500451),(1579,71938096822548198619160739),(1580,128107400437908),(1581,76776087713450685401202812),(1582,837756402512601234),(1583,64382827035356422594650261),(1584,7822239212209657339963),(1585,129758144225455),(1586,1148531167496462499),(1587,954862088324022309),(1588,860290344910356643),(1589,918840439003709588),(1590,1135023666813649020),(1591,102265185853589),(1592,76775054641739362137866324),(1593,819738703185780789),(1594,8781713152307831185584),(1595,4611951759945816686618),(1596,9371765743541136859193),(1597,9297978767248043507774),(1598,1053953926456688786),(1599,116560715268146),(1600,9298212955529252167804),(1601,8228234248008869593235),(1602,8634076146023091626146),(1603,837753097467387927),(1604,824258248953856148),(1605,70428120333326306072019102),(1606,138552693194835),(1607,544969643463688233),(1608,343039854576851023123451000023377389248565),(1609,8191340768108928786603),(1610,1148547663123669165),(1611,1144030862041120836),(1612,77077249234685017944711326),(1613,128655746375772),(1614,5030547671037102182853398811099261),(1615,129758144315567),(1616,1135006073419030596),(1617,7600896323567142273179),(1618,1053958868151533636),(1619,1071986467646480559),(1620,1148547661311778991),(1621,58639912743720936706351157),(1622,999919527021469868),(1623,128655746392175),(1624,1071986469458542765),(1625,9297996782744386895935),(1626,128655746392158),(1627,120410080755861),(1628,572023677089407017),(1629,614076294640320205283031974036),(1630,5111781300646470593097262670610590),(1631,123709555220639),(1632,9371900852631214473310),(1633,1116992771199557683),(1634,46734747664413),(1635,67706967197418980776419483),(1636,15033155601),(1637,66195846798365096429199515),(1638,7527140876318389018771),(1639,140203504943294),(1640,954863187835650087),(1641,129207717552335),(1642,9298010295745849467036),(1643,846777347407683748),(1644,1008908579635978298),(1645,58640023550306512717234322),(1646,139652204838995),(1647,9298167936026860560442),(1648,7600914343464887763102),(1649,123709353795737),(1650,193139804765517460703086247940),(1651,864793395117137981),(1652,864793395117138012),(1653,1053962722549907605),(1654,986407079945781434),(1655,1148547112293990556),(1656,140202632265903),(1657,67103463590368790980288686),(1658,8265015132419829784671),(1659,986399931912011934),(1660,128108205949088),(1661,999919526887252140),(1662,9408708776785303912614),(1663,986391134409572499),(1664,5030515483991691649145730011299997),(1665,71637525768281903624315034),(1666,918840439406518426),(1667,810731503931039785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2449439,get4 s2449439 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2449439 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34261be82b106b9 0x3382685c0dd0a15 0x1f43c1807f063e 0x20ac186883c99c3) (w 0xfe07b803e9a1b 0x1c1a44bc529112d 0x3542854d0f81ce 0x344e235807e9a23)) (q (w 0x15dc4a4c9490a99 0x218468ac62d0d2e 0x2d1423085f49a2f 0x183437b86f9081a) (w 0x219268cc4270ba2 0xf241b64d179a2e 0x1acc11881bc9a37 0x2b3c36486c50dfa))) (q (q (w 0x22ba0dec5691456 0x258c15982b5145e 0x185c30a84490846 0x21b418b89a303a6) (w 0x1ecc3bc8831103a 0x2462118cd150fce 0x2ccc256817906f2 0x1640358b6a9a2b)) (q (w 0xe5c38a871b0e3a 0x2324245825102ae 0x25b446c893512ca 0x13b429b862d0892) (w 0x1c56395889280d7 0x109c2068219008d 0x86634b85d70d32 0x34762bf8baf10fd)))) (q (q (q (w 0x320c06f4d1f8aee 0x14140d281a70546 0x32fc59d8663175e 0x11a06fc4d90a42) (w 0x1644678d218e36 0x37c43f8a2b1a47 0x214c10c862b1a3e 0x1dc224879b128a)) (q (w 0xc5c30486170c2a 0x20c440e89a303a6 0x13b403587e70ef2 0x232a035cd170462) (w 0x17640f581ed1a2a 0x208462488350d2e 0x1ac3dd87ef1112 0x268c0e98d1880d7))) (q (q (w 0x9ec2568b3106f2 0x2d1206fc8150f8a 0x11842f785f50c1e 0x20a2118c2c1000e) (w 0x232c53d853701be 0x176c599862d0d2e 0x6a206fc06b0c4e 0x2f42160c17b02b2)) (q (w 0x11862858691016e 0x109c3638ad91739 0x1a5c34c84ad02f2 0x251458c85d70bb2) (w 0x74c18b85d10846 0x2a5c15a824e8c1f 0x278c398861900a6 0x24dc16b4053862e))))) (q (q (q (q (w 0x1cd436480c70392 0x93e18b86190e62 0x93c55d8a1910a5 0x1234436842310c2) (w 0x182403b85d108c2 0x20744d181d3062e 0x1f9c3d987791062 0x1ae035867b01be)) (q (w 0x8c206fc1a7124d 0x2192118c6f90dee 0x17d2127c34f12ca 0xafc1ac86c70826) (w 0x17d618f8bf888c3 0x2b2a348c7cf0fde 0x93c1188057045a 0x109c37b850f0cd6))) (q (q (w 0x25243f74057895a 0x15e2bb853700ae 0xf1428784610cd5 0x7ac01c80750e22) (w 0x8c60bc84ad03da 0x1a5c16180570d22 0x17640f481ed03d6 0x2ccc46588d90c5a)) (q (w 0x2ccc316823080af 0x232c02b86270fae 0x18b42ec869711b2 0x122c0ab8b2480af) (w 0x232c51d8b3304a2 0x25b4525893512ca 0x8c63e387591042 0x1a5c11886271029)))) (q (q (q (w 0x15e035862d00ae 0x3292118c4a916d5 0x175c59284250ae2 0x21b43bc87e70d2a) (w 0x15cc5b98682849f 0x21b41a9824f084b 0x227421286b0849f 0x1a4625884618b26)) (q (w 0x1de43d987e7049e 0x21b42f68a3b06a6 0x1cc62568460849f 0x15dc40e8d1d049d) (w 0x15c03583a71112 0x1c4415e83c480d7 0x145c17980750e0e 0x258c26d81750152))) (q (q (w 0x1a5c31c824f9312 0x1de439ac9070d36 0x249e43687e70f66 0x218249bc25900f1) (w 0x267403b4acb8c4e 0x14842814b258842 0x2dce2b68bdc968b 0x2d1443f89d3179a)) (q (w 0x1ecc3f38353164a 0x1a5c31c89070ef2 0x1ac4938acb1112 0x2cb202bc057103a) (w 0x11bc24e406b870a 0x27ea565c069124f 0x2abc5ff4b2d8a5e 0x213410c862b10b6)))))) (q (q (q (q (q (w 0x1e6c4b785d10c12 0x319c3ed83171346 0x28ec26c85771056 0x1f2c18b8b308433) (w 0x175c01c8730973b 0x28ec46c86950bb2 0x236423047318bda 0x1cc425885ed1476)) (q (w 0xe42ee446186a6 0x118410c40398076 0x164c02942198072 0x174431b848d0846) (w 0xc5c30789a3128a 0x86441a887117d2 0xe446c85e9173a 0x185438685cc80a7))) (q (q (w 0x19ac15f83c48433 0x1d4383850f0e22 0x2c642eb84ad08c3 0x236434a81791332) (w 0x2b2a307c7db0072 0x51c519885b155e 0x13642c9889d0d62 0x18ac25887db0072)) (q (w 0xd4c46c860f0d32 0x249a307c2191476 0x8ec034470d8c3a 0x1a40d28cf8924f) (w 0x2b2c30f8aae9597 0x1cc43484bd189b2 0x28ec1a9803911b2 0x314c3eb46918432)))) (q (q (q (w 0x8340e381ed0f9e 0x2f76048808d15a6 0xc6c3eb8b2d0f85 0x183a596c4d917ba) (w 0x123c2e6460f8d22 0x329631c85d897bb 0x67c1924d1583d6 0x19044cc87d9108e)) (q (w 0x2f4431586510c7e 0x2cb430788651802 0x15c59280530e1a 0x16da029c4d90aee) (w 0x23c3ed87e30ad2 0x53c2db460f8126 0x15bc26586831a2f 0x22744f186b10e4e))) (q (q (w 0x21ac68cc5830b0a 0x345401c88d90d22 0x30e430783530432 0x1a4626585b68c1f) (w 0x2a4c3418727029e 0x160c2c2856913c6 0x14e029860e9a3b 0x18ac12487310d31)) (q (w 0x1c3440a8bd11596 0x13643e38577164a 0x1c9c0ca460f902e 0x22744f18d1d0d62) (w 0x86449c8a3b0c2e 0x206c2c185850ad2 0x1f1c40b88210c1e 0x15c02987590f2a))))) (q (q (q (q (w 0x187403b870c80a7 0x13dc0a98970832b 0x183e0e585cb09fe 0x1a64138827b0411) (w 0x92430c427195a2 0x1cc62bf881a8e1b 0x14e02b8be500a5 0x249e1b68139124d)) (q (w 0x2b460a6897186de 0x241c127c24f0d35 0x347668a803911b2 0x83426d8b8f0d2d) (w 0x2e3e04680910fb6 0x249e60089271149 0x20f268fca331861 0x227409c83c31a0a))) (q (q (w 0x51c2ae86b1109a 0x216c10c83531a3e 0x1a6c68e862b10e2 0x34545c78697120e) (w 0x65402988d90072 0x3ca5c7c05709b2 0x3ce36880a90dc2 0x262426d81750cd6)) (q (w 0x216a370c9070d36 0x1a5c370862b17a2 0x13640ca80391a2a 0x1a6c0ba80f28dc3) (w 0x23cc13689890cd6 0x3ce3d1809909b6 0x101c29782a3174d 0xed468f81a51676)))) (q (q (q (w 0x136434b869b0c56 0x2cf2079c0f31a3b 0x27de42d880113ee 0x6543708b2d0f95) (w 0x34743eb46e189b2 0x1b842cc859501e6 0xc4418b831b13ee 0x13640ca8b8f060e)) (q (w 0x2c7a079c05300ae 0x2f242f346e18ae6 0x236401c824e8bcf 0x14c34b86370c72) (w 0x27de39384ca849f 0x2f3258fcb210ab9 0x274c1a98d15120e 0x21c43b6886b0432))) (q (q (w 0x3cc029824f0f4e 0x3ce02980f31992 0x1f1c3ca87590e69 0x14e02980f3102e) (w 0x3ce23784d50939 0x4c572424f8c36 0x15c5f280528e6b 0x2ffc1d58cf480a7)) (q (w 0x2cb62bb8be7117e 0x31725c7c3b512e1 0x2f9c688850b027a 0x33d62bb8c5d8a9e) (w 0x1f5c1a982191a31 0x15dc5d7886510be 0x345401c88d900a6 0x18ac5c786989a33))))))) (q (q (q (q (q (q (w 0x1f8a68ecbc9165a 0x3496049808f0b6e 0x33d634c862b19e9 0x21441a98a2b15e9) (w 0x4ac62d8b9d104e 0xe446c869919ea 0x12b40bc846095eb 0x11842bf87e288c3)) (q (w 0x1a5458c85d71332 0x345468c8d1d15ea 0x15dc5d788d90072 0x118603b805700a6) (w 0x1cc2178c2f10cd5 0x14c2bb8baf08c2 0x1e2c592850a88c3 0x15dc230861f0a9e))) (q (q (w 0x1272230c05700a6 0x187423784d5085e 0x15c02984610e63 0x2bd603b8b4488c3) (w 0x217c3eb8b1f1095 0x2194568821906a6 0xe4483869b076a 0x1cb45e64cf591b2)) (q (w 0x20a44328a2b12de 0x23645ce803910be 0x33d434b86370c72 0x22c43a34cf5902a) (w 0x1a43cb825903ba 0x21040a3831f001a 0x1f8c42889c50aba 0x2f3268cc3b5124e)))) (q (q (q (w 0xd4c10c890713a6 0xd4c68c8cc91a3b 0x346634d89070432 0x1a42e784870e19) (w 0x100c53581c70322 0x1e6418f800d0e06 0x1fbc44188571966 0x1a6c1da89271a32)) (q (w 0x236401c8d15120e 0x3667a8c010bd2 0x2144381cbc912e1 0x32ce39887028e1b) (w 0x345401c88d91a39 0xed43868cb318b6 0x1cc467a8b9d0d36 0x118457a800d0256))) (q (q (w 0x3602b80530e62 0x2f341248d0b00d1 0x274c10c8a3b120e 0x1c363e387950eb2) (w 0x1e5634d83b51965 0x206c386812b1026 0x2bd467a800d1042 0x14c398846100ee)) (q (w 0x57c283400d80ae 0x3162386c5210b92 0x340a57acd0b01ba 0x268c4094b9d8272) (w 0x2e7467a4bcd904e 0x2bd40958609179a 0x3432a8a330e1a 0x15c029873108c2))))) (q (q (q (q (w 0x312a006c05717ca 0x5043a240538472 0x26644224057977e 0x1904376819f064a) (w 0x2f44154862b0c7e 0x13640ca8c011596 0x1bb43208ca688c3 0x136423085990b2a)) (q (w 0xf2c1e686ec88c3 0xbc00b470d805e 0x11bc02b813f0482 0x1c3456888a506da) (w 0x2c8435840578716 0x1614386cd15113a 0x1fac3db877d0b06 0xd4c02b88550bda))) (q (q (w 0x21bc43184611102 0x1d16006881f111a 0x1edc3be8b1f0d35 0xd4c44085ed0fd6) (w 0x15c42a8745120e 0x207c437886308c2 0x211202bc00d111a 0x19044cc86ed07ba)) (q (w 0x2d14596862b0c7e 0xed434d873115a2 0x30d2230c73115a2 0x7fc1824745968a) (w 0x6ac0be8c5f0106 0xc7c535840305ca 0x1a6c4e283b5108a 0x25aa565c8631802)))) (q (q (q (w 0x1ac4395889d0996 0x1d14565496b80b2 0x225c5a2846110aa 0x1dc40f80570e62) (w 0x67c67c4057801a 0x2f4431f86410dda 0x15dc26c819510c6 0x344314461986a)) (q (w 0x2f245c7869a8e8b 0x2152565c4d9032a 0x2b2e34d8acb06f2 0x11843a28833103e) (w 0x16ca596c057001a 0x1cac44e84cb02d6 0x1a5c02c86b10c72 0x17b41a98a2b120e))) (q (q (w 0x118459688810ad2 0x1fac3db877d10de 0x15c419888d103e 0x2ebc61a4461801a) (w 0x2e0437644cb8aee 0x118426587948b67 0x4aa395c745001a 0x1d1439588551596)) (q (w 0x15c41984610996 0x211202bc00d103e 0x118644385590bea 0x1184265c9a31065) (w 0x221c305881f10c6 0x3402b8461911a 0x17d6313874480af 0x2e74431405780ae)))))) (q (q (q (q (q (w 0x3402b8a330c3a 0x218a395c00d08c2 0x1c323a2c57717a2 0x160c2c285ed06a6) (w 0x1df443787451102 0x215444687eb0f6e 0x2bd45d7812a8b07 0x215440f85770b06)) (q (w 0xe7c19287b88b07 0x207c0d284cb10aa 0x2bd443744cb90c6 0x132c440812b1272) (w 0x1824519861d0b06 0x223402b864b0cae 0x1184006872b10aa 0x9aa006c5f5001a))) (q (q (w 0xe4c153823b03be 0xe4e556806880af 0xdd2230c1390aa9 0x15a43a344cb876a) (w 0x11bc5df4583803e 0x192e0b085c48beb 0x1022386c0b105d1 0x136c415472b834e)) (q (w 0x76411c826a8e8b 0x1e5603e8ba08e8f 0x11dc20f898114bd 0x21444d6882e8f73) (w 0x101c10a81c49303 0x76411c8747075a 0x50c3ca818502f6 0x153c5f382a700c6)))) (q (q (q (w 0x8e6058850a83b3 0x302a11fc641047d 0x8fc00a4747803a 0x1e2c285423f805e) (w 0x1e562a7854d08de 0x26b62e281590a9d 0x2ab6418837d10a5 0x28ca02bc61f00ad)) (q (w 0x2dc2565c655135a 0x135c0ca4b2d8c12 0x2c7e5738b1e832b 0x1c0a5c7c04510b5) (w 0x2d443dc4b9d8792 0x312434b4b5188ee 0x2efe12886809743 0x19aa605c6170b9e))) (q (q (w 0x17940064c5b89ce 0xe6e1cd868e801b 0x1012653c01901c1 0x2cfa659cbc90796) (w 0x14bc0d44cf5802e 0x136467c85bf02f6 0x346626d883c9a07 0x69c0248b25089d)) (q (w 0x142a2ddc4050b76 0x23f44ef815d1842 0x34763468be50d12 0x253e1518641129d) (w 0x23f2693c28b06dd 0x8fa325c6550c96 0xdcc0c281391466 0x2f9c3a18243141e))))) (q (q (q (q (w 0x6d436a4d29917e 0x34b600688669a57 0x34443c58c4b0e85 0x317432885fd0a16) (w 0x11bc2a78be700ee 0xaf445945fd8a9a 0x108c277866b057e 0x9442b98b869897)) (q (w 0x17b42e7893512ca 0x21cc6948a511116 0x3444887850fe6 0x34b41c582c3069a) (w 0x122c2b78b8698bb 0x173c1288345126a 0x222c5d788850d02 0xe2c62e8d2914a2))) (q (q (w 0x34b43c287f30586 0x31761a6800d1122 0x74c21189450379 0x1cb42f28823168e) (w 0x20dc3df87850fe6 0x31020dec9350bda 0x18742fa4b478bca 0x2f9c5e487430beb)) (q (w 0x31745a388bf1a52 0x258a5a3c00d1a5a 0x174421181fd057a 0x19fc3df88230c1e) (w 0x1e143f9837f128e 0x22144398b210bda 0x2ba2620c5e50c1f 0x1c7462588b31496)))) (q (q (q (w 0xafc2f68573128e 0x125a574c66b057a 0x325c4a184230186 0x17b41a982bd15d2) (w 0x69c4068cdd0cd6 0x1e143f9882319f2 0x14dc2f288730f7e 0x2d1c42c88911a5a)) (q (w 0x31043414c4b801a 0x21cc62588850ad2 0x345a388591122 0x2122625cbaf1883) (w 0x208c3cb831f1516 0x2f1e2948bc698bb 0x19aa2feca330bf9 0x11c2f9841106aa))) (q (q (w 0x15b43628717072e 0x222c1a286810cfe 0x2c843c287f314a2 0x17f21a2c8851122) (w 0x3741a287311802 0x4ac59283530a16 0x21644488d2d1046 0x312c62084ed168e)) (q (w 0xe743ca4397801a 0x3745fc888b0bfa 0x2244696832f0a16 0xe5c5928c41168e) (w 0x8e42a745fd801a 0x1824528879503b2 0x2c942fe883716e2 0x2d1c42c8c41072e)))))))) (q (q (q (q (q (q (q (w 0x34b4313800d1122 0xc7c2198a1a83b3 0xf2c1c582810b76 0x8e62ca85991822) (w 0x182452886410cc5 0x8e461f42818546 0x304415182811046 0x7642ca859909b2)) (q (w 0x8e6696800d1122 0x7b417e8169013d 0xdbc42483b50622 0xe2c16185771832) (w 0x1ee411f8742813f 0x27c09c81411466 0x6f204fc38b1472 0x222c04f8837062e))) (q (q (w 0x15a459289350b62 0x15dc006888f10e6 0x1d0a04fc34d03b2 0x2e1a0decb51119a) (w 0x274c340867f0ada 0x12f426281bd14a2 0x2c941a98d110b52 0x1fcc161838b1472)) (q (w 0x22141a685770f0a 0x233c5178718837b 0x268c30a86170ba2 0x6f441b81d3062e) (w 0x8e4442809f09da 0x223c3c287f31a5a 0x208c44881d90aee 0xe043bb409f801a)))) (q (q (q (w 0xafc57484230d0e 0x19ac1a985ed0b9a 0x1fcc29b887319ba 0x2d120dec7bf0f0a) (w 0x304414081bd164a 0x6f62ca859909b2 0x21cc2b4860f0d05 0x14a11cc88510b2)) (q (w 0x300403487bd0552 0x3743988a330f72 0xd4c62e850b068a 0x2f1c406831b164a) (w 0x6f4095823909da 0x208c04f88591a5a 0x3444881d9111e 0x14e05280ca801b))) (q (q (w 0x34b2006c5e50019 0xb92006c00d0c4e 0x1a5a04fc15f02c2 0xbbc2ec41bd9872) (w 0x254c03441d98d32 0xa0616685d08473 0x2e8a0ebc6f303ad 0x289a166c6810592)) (q (w 0x14bc19a80d70346 0x119c235843a85df 0x1a6c25880be868b 0xe5e33484f8817f) (w 0x1ff22ddc5290a05 0x30822fec8270632 0x2a1442a460f95ee 0x173c3a785cc8e33))))) (q (q (q (q (w 0x1d3e65b850a8e87 0xf921b2c0d906c9 0xdae2a7813d06d6 0x2cdc631860108ee) (w 0x18f42cb86710d52 0x165c0ca8acb17a2 0xd2a0cac00d0c7a 0x30a23cac2eb0ce2)) (q (w 0x3431e8cef0476 0x33fc23b87828f73 0x2b1c1f185ff0486 0x18c09c8ad10726) (w 0x3431e87b900ca 0x337c3f18ae88f73 0x1ef626d820f0ad2 0xdae352867106d5))) (q (q (w 0x1c3400985a10a9d 0x96423b87830e1b 0x18042ff823504b6 0x3cc03483ab005e) (w 0x1efe006863d00ee 0x1e82466c6711079 0x262442d48cf8cd2 0x153c2bb80b501c6)) (q (w 0x914665807f12a7 0x153a50dc0d700c6 0x2b2e11f85a1027a 0x1ee43a380651436) (w 0x18c006863d0c02 0x19c465d4a1b8f7e 0x2b2c006878301a2 0x18c3a380651436)))) (q (q (q (w 0x3431e87b90f7e 0x11bc4db47b98bca 0x2cfa3dfc3cf124e 0x5c00985830b6e) (w 0x6440cd83d70fb2 0x16de19884090802 0x96438680e118d5 0x300431e8601046a)) (q (w 0x133c1d585b700d2 0x347c03484c90cb6 0x340ca83a90c7a 0x1ee403b80f31802) (w 0x914666807e8b6f 0x1d1c31e81e10c02 0x3cc2db87bf00c6 0x16de00687b900ee))) (q (q (w 0xf64386c5a10d51 0x8fc2f285b68f7f 0x3431e87b90f7e 0xba406b834a8b6f) (w 0xe4c48180791772 0x187c51983950272 0x4dc4a943938c3a 0xba21cac0d70f06)) (q (w 0xe5423b855302ba 0x22a421d439581ae 0x240e21887b9889e 0x32dc2a9815d0f29) (w 0x12429a890308ee 0xba21cac1e1072a 0x1ee23cac0d71156 0xddc3ca80490a6a)))))) (q (q (q (q (q (w 0x7421888650d02 0x19543048393072a 0x16dc30e861f1466 0x65600683a9032a) (w 0x6521c9c6a517fd 0xf3c56841958bca 0x2bf4352854e872b 0x33f21d4cc6b02b6)) (q (w 0x181c23a801507ae 0xea45fa81e100f2 0xb9203cc63d0f7e 0x1e419788e102be) (w 0x187c30e8195073e 0x342db86571466 0x180412c8bbc80f3 0x1e431e8b010ce2))) (q (q (w 0x2bd40344195801a 0x2b9450b8b408753 0xed41eb8bad01aa 0x10141928509060e) (w 0x6ac267844b0812 0x30041ca82a9155e 0xea403181950f7e 0x18f43988b45112e)) (q (w 0x179403b8079001a 0x65457a8a32832b 0x3254006407980f2 0x18f426c8cb0832b) (w 0xdac3868c9c872b 0x180411a886508ee 0x18f403389b7005e 0x14d600681950863)))) (q (q (q (w 0x18f4310825b0d15 0x14d6006853500c6 0x1f6459f85830fc1 0x16842cb8a630cc6) (w 0x11dc12182ad0aee 0xbc3008b6d0a9e 0x33bc09c863d136e 0x16de03c8535001a)) (q (w 0x1dc2db824f0735 0xe6e6748864849f 0x256c4b187a1102d 0x19c43fa88650736) (w 0x13644d6439b94f6 0x3cc034839b0b2e 0x14d41278077001a 0x25c2079c68900f2))) (q (q (w 0x17fc677846f071e 0x3431e83cf032a 0x2cfc0098c90832b 0x8d423b8b410d86) (w 0x2abc1ca84cf136e 0x93e31e87bf047e 0xbea1cac5af1301 0xe544ad898919a2)) (q (w 0x21c21cac7f514f2 0x2d407183951312 0x15dc2cb84c915fa 0x1aa465482a300fe) (w 0x180458d82451996 0x18f43df823f0ce2 0x189c1278cef0e8e 0x1e400680f3032a))))) (q (q (q (q (w 0x93e64a839281e7 0x167c2d08b6d0131 0x3431e824f0d52 0x2ce23b80b2849f) (w 0x318c237847706d5 0x18f43548b370c02 0x3ce2f280f286d7 0x6ba1c9cc6f0a15)) (q (w 0x34c28281650a52 0xdac0064395826e 0x10c41ca8cee86d7 0x8fc1d680b300fe) (w 0x167c03b85e5197a 0x3cc1b585a10b2e 0x3474127800d00f2 0xe4c2a7424f81e6))) (q (q (w 0x1b0c58a8ae486d7 0x140a1c9c0131682 0x1f621cacca90896 0x22a42f283950726) (w 0x3cc313807700f2 0x3431e824f0f7e 0xdaa079c24f032a 0x6562a781331916)) (q (w 0x212c127ca5d0d01 0x21921cdc8650727 0xe6a127cbcd049e 0x3cc30d860900f2) (w 0xf84537807e8737 0x168453184770132 0x187c5ff88a90aa6 0xe6c09c800d0c7a)))) (q (q (q (w 0x1f621cdc0f31466 0x22a45a089d516e2 0x10c63df86a907ae 0x112e5a08b710d85) (w 0x142a29ac33b080d 0x1f622dbcafd18b2 0x17ec14a444b8896 0x34040ac82150aa6)) (q (w 0x1d0a10ac401080a 0x20d4423898901de 0xddc34087bb10e2 0x16dc3388cc9042a) (w 0x15dc2cf844b07ae 0x1efc0a386090862 0x6942e24215801a 0x1c0a218c597052b))) (q (q (w 0xe6c2188215079e 0x195430d8a330c3a 0x18f403c80f30cae 0x19c44234079801a) (w 0x8562a8839281e7 0x24ec42f439390ca 0xe6e64d83af10b6 0x136c33582b701e5)) (q (w 0x25aa218c85710e2 0x1e8c3ff82290c5e 0x122c128838110be 0x259446485d30be6) (w 0x21843058a4b12da 0x2182310ccc91096 0x614354862b1192 0x153c592850b18de))))))) (q (q (q (q (q (q (w 0x3403c854d08b2 0x142c22c8cb68c5f 0x8545e38b250c42 0x18bc2bb80791936) (w 0x188627386ae842b 0x219210ac21510c9 0x1e410a839b8736 0x153c0ac8d02842b)) (q (w 0x854317c59719f2 0xf943544215801a 0x195604280870c86 0xe9c33887f5164d) (w 0x85600682151a3a 0x734345c7d70da9 0x122c1c285f30c62 0x182c464896d11b2))) (q (q (w 0x1b563e28a4b12ca 0x19aa386c3af1111 0x1e8217ac5dd05ea 0x20d44238821055e) (w 0x1e5653d89350e8f 0x94431887cb1a55 0xa424581570be6 0x182c4b689490daa)) (q (w 0x153422c844912ca 0xd343ca8a7b0e8e 0x219236ac67110c2 0x9e434547b997f2) (w 0x153422c85f3036a 0x55c305834d1292 0x24d44b2896d04a2 0x292c49a80290916)))) (q (q (q (w 0x3324691468b90ca 0x25944b682510892 0x249e0e987c69207 0x236424581571205) (w 0x29ec3a3844912ca 0x17ca3a3c8610f2a 0x89438e85f1171a 0x55c128836d128e)) (q (w 0x25b4014848b06ee 0x24d452589650c16 0x85403c86d4844b 0x1b562f2800d1a3a) (w 0x13b403c86710e8d 0x1b542bb85e51a3a 0x3436a8597001a 0x1b5403c839a8dab))) (q (q (w 0x3431782151762 0x1b5603c88608737 0x2c9444b834b0f71 0x1e5607887068e8f) (w 0xe6c2f286710e8d 0xe6e36a800d1a3a 0x1d1e15c82bb0f29 0x1a2a3cac597175d)) (q (w 0x1a2e36a82151762 0x32646328cff0b05 0x14dc49a822507c2 0x332443285a10b3e) (w 0xe6c36a868b0aee 0x18bc00682151762 0x19c44214215801a 0x225c403831b1516))))) (q (q (q (q (w 0x22244298b151062 0x175a1cdc81d1a3a 0x104420688d50c76 0x16439d871b008e) (w 0x28bc4a286150d62 0x112418b81d31346 0xd4c3bc87e71062 0x152c24e4411903a)) (q (w 0x196c15486a90752 0x282c20286570ca2 0x10441c584df114a 0x2c942f2839b079e) (w 0x347444484ed0d26 0x1e5403c800d042a 0x1efc1b5439b801a 0x142a1d4c9490c56))) (q (q (w 0x10042028a650226 0x341eb82a30b6e 0x1cbc5348b8a8227 0x19c457288970ea6) (w 0x4c2258017002a 0x167c2d081131682 0x182c4b283a906ee 0x347459285e50736)) (q (w 0x26f2208c00d042a 0x2d6c306866b0e2e 0x2fa418b89a30562 0x1fbc3c08ca1106a) (w 0x2a2c07944499042 0x112444b880b0636 0x104442b8821153a 0x17941cd84ed164a)))) (q (q (q (w 0x1aa2208c00d1a3a 0x2e1a224c9490c56 0x54572808903a6 0x16840898c83002e) (w 0xddc12884490b3e 0x25942e9848b02ae 0x182c4b68a4b126a 0x112e00683cf069a)) (q (w 0x19c43548b65108d 0x18241c588a68a97 0x16843ec83950226 0x112c410854b0b3e) (w 0x17941cd8d1d164a 0x8540068411079e 0x2a2a1cac00d0f2a 0xaf424b439b8622))) (q (q (w 0x108c590866b0c2e 0x214c2f684db0cfe 0x222443f870d05c2 0x1f9c3d9877910da) (w 0x205c1cd88cc85c3 0x337c12887bd0bca 0x25b449a89650ba6 0x14dc17084310c16)) (q (w 0x189c1ca800d00f2 0x2d9442142e1842a 0x16ba208c6710d52 0x10442bb85b117aa) (w 0x179446a881d06a6 0x1c342f684db09f2 0x1de4436888910fe 0x152c410444b8fce)))))) (q (q (q (q (q (w 0xae405e44978892 0x211c18880f10f42 0x2a7461288d50ce2 0x220c41084db1312) (w 0x8943c087bb10e2 0x179424b85771992 0xe5403c85370896 0x85400682e1079e)) (q (w 0x210a05ec2150c4e 0xb86436885312ce 0xb8c3fa896318cd 0x71c1bb8cf907ee) (w 0x165c338896d12ca 0x112e1cd882087ef 0x125c1fb8857108e 0xb842f285970ce2))) (q (q (w 0x2f4338839500f2 0x2072170c00d042a 0x125a1cac4110bca 0xb841e783950bca) (w 0x1e405e85970c4e 0x207a03cc00d042a 0x176442281ed0bca 0x2f6354862b0ce2)) (q (w 0xba10ac07910c5 0x322c1d442e19466 0x1b6c0ca82e1110e 0x341ec83d70dda) (w 0x65603c888d042a 0x16dc519823519dd 0x44a11ac00d0546 0x1b6c592896506ee)))) (q (q (q (w 0x8d44438079001a 0x22340ca80bd0db6 0x165c03c800d042a 0x1e40068195017a) (w 0x6564b1886e8227 0x44c3388845056e 0x44e03c8855001a 0x21bc26d895f10a9)) (q (w 0x19c44228d1d046b 0x44e03c8113001a 0x3410a83cf0179 0x2b1a05ec0790226) (w 0x8565b68a330272 0x1fac1cac5370449 0x85444383e1111a 0x3408980bd0db6))) (q (q (w 0x1e60898bb100f2 0x153c285818518dd 0x1b0c1be8b40817b 0x74666881d08227) (w 0x328a1d4c46700d1 0x9121fbc17b02b2 0x22fc03e42459952 0x19141eb86a88823)) (q (w 0x152e19787a4892f 0x4822dbc7f50cd5 0x1532306c17f0312 0x259c00f462f897e) (w 0x5c00a8013175a 0x195e1ec86519682 0x1702345c4750f1d 0x2c0c2a645c18346))))) (q (q (q (q (w 0x1cbe0ef8cd68dab 0x1a239dc48b17b9 0x8d4422478f82ba 0xc3c17d42358ce2) (w 0x1ee618488328f4b 0x1eee436862d10e5 0x21323decaab106d 0x294c41548a798c2)) (q (w 0x1b02466c86d102e 0x240e43588730f76 0x15324a9c5e100f1 0x27c201497188de) (w 0x26b629185029303 0x20da4dbc28f0405 0xc543fd49bd96e2 0x10ec22849d58612))) (q (q (w 0x286e3fa8962942f 0x313c413893d0ff9 0x19e42998c710256 0x21fc2ac884094bb) (w 0x211a531c8851036 0x247441d4a6592ce 0x2a765af880a9517 0x19bc4258a8b10cd)) (q (w 0x19a446182e49517 0x31bc0c284029187 0x382563c2e5022a 0x1922070c0b102b6) (w 0x119c32e8667050e 0x3004237849509aa 0x2b9607082e51597 0x15345728acb158d)))) (q (q (q (w 0x254c19986790a9e 0xaac4898406958f 0x2b2e2b4887318e2 0xec404b82650435) (w 0x1024203815d030a 0x14cc1558a0b1256 0x21c20aec67914ba 0x14cc5058acb12c6)) (q (w 0x153c2a687f502ba 0x254c33c8ac70cde 0x2144542882e82bb 0x576563815d10d6) (w 0xcf41958a1b18e1 0x2a2c0aecac702ba 0x286c0ae885e9437 0xc2c3ff415d8cda))) (q (q (w 0x297633788389437 0x16fa545c52d02b9 0x5745458ac789b2 0x2a2e298835a82bb) (w 0x5960b2817f035d 0x29e64f80a70c09 0x19e2565c1c705d5 0x20f2298c5310682)) (q (w 0x2b96439886b123a 0x1a124b0c53312c1 0xfa40ae468589ce 0x2ba6050822e82bb) (w 0x2bd654b8aa90e85 0x2c0631881f30bb1 0x2a5c46a894713c6 0xcec3e84b03951e))))))))) (q (q (q (q (q (q (q (q (w 0x107620e8b988fa3 0x2daa592c17b1769 0x21c5864b2788fe 0x249618f8924961b) (w 0x8c259bc2c307e1 0x165c1f4423188fe 0x72618b81c888ff 0x338259fc2b118ed)) (q (w 0xf2c3f84b478102 0xde634983788fe3 0x25aa2e9c5d30eed 0x129c5774777894e) (w 0x2bbe26e8c0292d7 0xb325a8c5ad0dcd 0x31c27c42cd804e 0x31c2b584f896b7))) (q (q (w 0x1c6638c886e818f 0x136451e4b6b82ba 0x2b3c3a14a3d8a5e 0x19b433789a09717) (w 0x1fd24d0cb6b0aee 0x2e361618c7f0cde 0x4c00b8015003d 0x2b963378ae49733)) (q (w 0x2e8e40689871091 0x2b963368a8515c9 0x1ff25dacb5f14b9 0x2b944268bb50ec6) (w 0x26865b589a10aee 0x28fc2d4818d0211 0x2482084c33d0556 0x19e2490c5e109b2)))) (q (q (q (w 0x1904466426f84de 0x17842968a0104e6 0x23365cc88710546 0x9cc572c0491789) (w 0x23325dac52d09b2 0x16641618b2312c6 0xac45b589a10b2a 0x2ee62968b3a919b)) (q (w 0xd0e33c866f0685 0x1eec33788a70d3d 0x2c8c54c896310e6 0x165c2bb82b1119a) (w 0x23365c68b6b1342 0x30bc33f47198e32 0x2c8e4af883a9343 0x2a744234b6b89b6))) (q (q (w 0x2e363378b6a953b 0x2f36335898f1185 0x21625c6cb8d10b5 0x5742bb866d14aa) (w 0x4225c6cb8d0cde 0x209c336812b0bc6 0x229c34d4bd182ba 0x19bc439815d0aee)) (q (w 0x257c42048a78cda 0x2f7626d8b6117ab 0x19bc201837718da 0xccc0ae818d0302) (w 0x1a25fac8a71212 0x2f7424d83771302 0x19741548763176e 0x13041998109147e))))) (q (q (q (q (w 0xfbc2d484c5096e 0x2fd40ae866d0f82 0x242463685e1114e 0x1d8c1f543ef8cde) (w 0xfbc52e8c4f0aee 0x1c645c68bd102ba 0x80a11ac23507d7 0xa0e111821f0506)) (q (w 0x2c7a1f7c3eb10c5 0x1fac3be869b151e 0x136c57088810f6e 0x12dc313888c896f) (w 0x21541f78c3510de 0x8d61f58235111e 0x136433c805b1789 0xfae2f0805b8a5a))) (q (q (w 0x20ac26d895f1535 0x11d423082e087df 0x12de5d28a8888c3 0x1a5c1da862b14dd) (w 0x12dc42d47198d36 0x2b7c47a44b79052 0x229e23b8cf28f83 0x26061f083e30131)) (q (w 0x20c2d088a70821 0xf8e1f1813f0fba 0x91a208c4350bad 0x9945f04a899692) (w 0x155254dc93703c2 0xb7423780b514b6 0x2b4256fc141029a 0x5c1f682e100ca)))) (q (q (q (w 0x12dc33a82350de2 0x90461442e188ee 0xb843c14b8d8c82 0x8d425b8b8d0cde) (w 0x3d405a42e18cea 0x296c45f40f5819a 0x2ffa3c1c141016a 0x3d43c182df1472)) (q (w 0x11bc5c247838282 0x1e0c61e8bbb0c3a 0xcdc02b82e119fe 0x8d425b8b8d0cde) (w 0x11bc5e747838cea 0x2b7c4604a399776 0x33fc54d80f51472 0x2e343c182e10282))) (q (q (w 0x12dc33a82350cde 0xdcc2fa814c81eb 0x30a431f8015027e 0x3d2170c243171a) (w 0x8d425b82e10cda 0xaec35940f58cea 0x1e0e61c8ba08beb 0x15a45e64a399122)) (q (w 0x220a51cc4db1472 0x28e651c887f0c16 0x217c51c893910c9 0x12dc1d380f5066e) (w 0x240e07a866d1206 0x24e251ccc811121 0x28e45318a5b8aa2 0x12dc1d380f50cde)))))) (q (q (q (q (q (w 0x21ca25bc66d1206 0x21ac436866d12f2 0x210a07ac0f5096e 0x176a25bc80716be) (w 0x114436887319a2 0x1a761da869c9207 0x28e661c87631539 0x30ac03289130e05)) (q (w 0x1b0431589b30552 0x17842b484db1746 0x1d8c40647038ec6 0x1c0c2bf8837127a) (w 0x19d411a8a390ad2 0x136c33780f50c4e 0x20bc4ca88408e07 0x19bc26d87031367))) (q (q (w 0xabc3b181d08e07 0x20ac40b883d0612 0x19d411a8703008a 0x6aa0e8c66f01ea) (w 0x2db420480950f9a 0x18c30f838d027e 0x4242308bff0a9e 0x42615585e3067a)) (q (w 0x1d8c360862d096d 0x310c41b433d8afe 0x136c4d984db067a 0x19d411a866f1206) (w 0x74633681d101ea 0x3841b98109126d 0xe2c1728a490ec6 0x291449b41098666)))) (q (q (q (w 0xdcc3b180e0867b 0x1fc45248109067a 0x19d411a838b05ca 0x19b40e880f50666) (w 0x42613483b281eb 0x1a0c340860b0e19 0x1186305883083a3 0x199c32e82870559)) (q (w 0x12de6938372850f 0xa84381c1fb0441 0x1ecc3f388b48fe3 0x21445349038ef2) (w 0x1f7403e48a78106 0x229e453813f117e 0x209a14dc29b1965 0x33ec03f43ef87de))) (q (q (w 0x8ce45f823d0466 0xdb24d9c2850cc9 0x99c0f141098212 0x95c130836c9473) (w 0x2d5c0844257855a 0x98612089fc8213 0x1994156c3f90b89 0x229a1fcc4d10b2a)) (q (w 0x19fc44848a78b32 0x2643208664948b 0x2ee2524c5e1042e 0x29241a1c3430236) (w 0x229c4568595178a 0x14b42f0867909b2 0x26cc1f648a781ea 0x22b42cc89b3959a))))) (q (q (q (q (w 0x178433784d9114e 0xa3408448a781ea 0x85c04c86650cce 0x16645e283430bc2) (w 0x2ec426c88ad0b2a 0x3d429685e10cf2 0x5fc2e34109914e 0x2b1a10bc9b30b32)) (q (w 0x42402d828d8b2a 0x178426c866f042e 0x2b9202dc0f50a5a 0x42629682731516) (w 0x17845da85951159 0x16e07a805b0ec6 0x5741f7859507d5 0x3d433a805b119a))) (q (q (w 0x3d62f1853080b7 0x15320aec66d00b5 0x85e043808519ee 0x18021a1c0651419) (w 0xdd21f5c23b0c3e 0x27bc3c943ef9512 0x3b40f687a48a63 0x5c01e45c7856e)) (q (w 0x1a144a347938026 0x167c2d080168f4b 0x221c305888c914f 0x1e964e987a4919b) (w 0x26ce2018cd5080d 0x5411e8c6506d9 0x27be3388bac847b 0x88a506c0db05d5)))) (q (q (q (w 0x16ca524c2a703be 0x16ce1e786a90c86 0x262531c3e119e1 0x19c441d4a89842a) (w 0x9de13b83629537 0x4f254ec3eb17fd 0x153c23781331466 0x260209ecbe70a9a)) (q (w 0x191c3544981879e 0x14a42824ac787ae 0x16ba566c0cf0a0b 0x8f2242c48b090a) (w 0xd4445d423d829a 0x2b7e1198b7a8917 0x50a572c5bb162d 0x2c5e032846b00fa))) (q (q (w 0x261c21a8621076d 0x1ffc4fa84371316 0xe4414875f1076 0x1fd444a88d71096) (w 0x22821dbc8631992 0x10543ce84370326 0x261c4fa874b09ce 0x142c29480b7174e)) (q (w 0x2a7c3fc41938a06 0x1fa416a441598e6 0x1d2e0258bc48c43 0x1d7e1348267134d) (w 0xe4c15183d715f9 0x14a4587815b096e 0x34742818b9b0a16 0x1f2c59887c68727))))))) (q (q (q (q (q (q (w 0xcb402587f08fd3 0x64415589408fe3 0xddc08985b50132 0x179422884c90d02) (w 0x1b0c30589a30e46 0x1cfc00a87930086 0x229c67a87d9002a 0x167c2bb8d1d0726)) (q (w 0xf7c43243938b42 0xe4c1efc4211a3a 0x18a431a8cec8e47 0x1e4332865f087e) (w 0x19b439182a307ae 0xe4c356842f1a3a 0xe4c21084b50c8a 0xe4e2d0859f1a3a))) (q (q (w 0x21844328cc90449 0xd54245463587c2 0x25942f9883b0ffe 0x2184432884b0c16) (w 0xd56338886317f6 0x1c8e65b848b88b2 0x15dc68e85370c6a 0xe4c28588970cda)) (q (w 0x101c16e84048f27 0x142c3c982a307ae 0x342c2d088970356 0xc4c0c942dd8726) (w 0x1b6c2bb8671175a 0x168444b8ba70cda 0x5402680890b3e 0x167c16e88a719ea)))) (q (q (q (w 0xd2a16ec3930b42 0xb9421f81db1952 0x2df4676833916ae 0x30845e38671149e) (w 0x33ac3568d1d0cda 0x10bc215807f047a 0xb741c9859f0b42 0x347416e8421096a)) (q (w 0xd0a11ec5a10b3e 0x11ec26a84951952 0x5045e783e106de 0x142a16ec01b1a3a) (w 0x8f45668d1d0e46 0x168400982dd0cda 0x1d3a1a1c59f047a 0xa8c03c83c708f6))) (q (q (w 0x6c33682dd0686 0x168411e80130c8a 0xd0e11e8d110b3e 0x33b421f84450cc9) (w 0xa7416e86ad0c8a 0x10bc610813700d2 0x168411e80130686 0x1d7c53642dd8b3e)) (q (w 0x33b409b8069053a 0xb742178c21179e 0x4c32283430d5a 0x8f62cf85a1047a) (w 0x4fc04c42dd95ca 0xe4e1ef82dc8687 0x24a432e82a90c51 0x15344a689e1099e))))) (q (q (q (q (w 0xb74217839307bf 0x8f433680791a3a 0x315c689814c85bb 0x8ce1198adf0542) (w 0x12426a834508a1 0x26456f8233029a 0x4fc6888bc70a9a 0xf8404c42338a9e)) (q (w 0x8ce2a7813f0466 0x8b44b681d70df5 0x21844a485f30c62 0x9ac102860910ca) (w 0x8dc0248249054e 0x1a40a681b103ba 0x119c25d808108a2 0x347411984cf042e))) (q (q (w 0x1164161866d00f2 0x342c6888bc70a9a 0xd5411e82dd069a 0x11645e3866d1a3a) (w 0x75e16e823d0a9a 0x191432183430915 0x15343368d1d03ae 0xb745e3823d0a9e)) (q (w 0x11541098c5483af 0xba41718bbd0a02 0x32b4338814d03ba 0x133c2178079190a) (w 0x15340eb89e10976 0x84e33682dd047a 0x77c15380191795 0xce20efc0690286)))) (q (q (q (w 0x77c09b8c7d03b6 0x77e4f08087010a 0xd2c172879716f9 0x10bc336867103be) (w 0x111c67589e1010a 0x75c1098ceb0a0e 0x1e42a6854f178e 0x75e16e823d0cda)) (q (w 0x1243218653142d 0x1b5c354840519ee 0x125c1e7838b027e 0xaac02441df912e) (w 0x12541a2866708a2 0x3004496421389aa 0x282c0ef80bd0426 0x19b403c854d0a9e))) (q (q (w 0x75c16e88971a16 0x10bc1ef40bd847a 0x1e411e81d7017a 0x2a2405ecd1d0cda) (w 0x2bc20ebc5a10b3e 0x2dc1db41df826e 0x19b42dd86710a16 0x197a109c1d70aee)) (q (w 0x85e5198069053a 0xa840fb84430441 0x8fc304824f13da 0x6bc1a381df00fe) (w 0xeb4109842b0b42 0x85c3388d1d03ae 0x18f4398866d00f2 0x18f410b8365017a)))))) (q (q (q (q (q (w 0x19b403c80bd0e62 0x7343d2866a835f 0x17342e886150c2e 0x1dac02680330112) (w 0x4c67a87d9002a 0x16842cf85770d86 0x84c21584211a3a 0xa7453641af835e)) (q (w 0x21920ebca3300d2 0x18241a582e5140e 0x141c21f865d13da 0x19c410b80dd1a16) (w 0x1cc431e8d1d178e 0x2f40d7866d00f2 0x6be2d0859f0132 0x2bf4285843f0a0d))) (q (q (w 0xa8c1eb82170cca 0x64a0efc7310c7a 0x2f0439a4193861a 0x17342e8860903a6) (w 0x19b403c81930842 0x2d020c9c671175a 0x22841da83b915a2 0x139c21b879d1176)) (q (w 0x261c4fa866909ca 0x1b0c5e38ba70626 0x19c45d687310326 0x19b403c81df0c7a) (w 0x33d400a804d0112 0x77c36d88a70026 0x15dc2cf85a1035e 0x64e3368079017a)))) (q (q (q (w 0x2f410a808306d6 0x1fc4ce823e835f 0x1cc428381d7026e 0x854210808318de) (w 0x153c05e8be70c7a 0x2620d7c1af0326 0x6bc0c9863d027a 0x2f020ebc0bd1152)) (q (w 0xf3c3998b41165a 0x75c33886a9076a 0x1e46238be70d86 0x4f468e87d9002a) (w 0x19b40d781930c7a 0x2d020efc0bd1152 0xed41e78c8f056e 0x23843548bad0e6a))) (q (q (w 0x282c0eb86711802 0x4f437681df178e 0x1cc431e88a90a9e 0x6bc0c9866d017a) (w 0x89443840bd8f2a 0x4f629b87db10da 0x2ec42bb85370c69 0x212c4f288288327)) (q (w 0xe9c42d84db035f 0x19da0ebc0bd0326 0x250c0efc1690206 0x10c42b485b113a6) (w 0x10dc01d826d10be 0x75c42d8b091312 0x64e05e81930aee 0x1a042da83770f55))))) (q (q (q (q (w 0x7de435887103af 0x261c078856b0ced 0x211c21b85af0b6a 0x19aa109c4db1106) (w 0x84c0eb88410e8e 0x26241078b091992 0xec2109c4db11de 0x2f24600826902c2)) (q (w 0x7da10bc401080e 0x199430484c90426 0xa8c03c86710cbe 0x9b42bb86270c8a) (w 0x64e05e819307ae 0x199430484c903ad 0x5740c941d78cbe 0x2f442d4193817a))) (q (q (w 0x1c1c15c896283ef 0x145c28c80ef01e2 0x2dac62787651072 0x64c10a8cc904da) (w 0x7dc33880bd0aee 0x136c591884a8427 0x8f6338823390b6 0x75a11fc6b30e79)) (q (w 0x191c2bb82a300f2 0x2a64438886b07ae 0x75e05e81930426 0x926420896710a1) (w 0x93e0eb8193042a 0x77a135ca6510ad 0x83c2d785b10942 0x274c4a18b091312)))) (q (q (q (w 0x9ac0efc56909b6 0x2a642bb824f04da 0x75c0c982150426 0x1b8a0c9c66d0ce2) (w 0x2c0c57a41d7806e 0x262407780f1151e 0x1b0c18682af018e 0x136c2bb8bad074e)) (q (w 0x4c044804d0066 0x16845cc8015114e 0x19c433d80bd0b3e 0x167c2d086db19ea) (w 0x1f8422840c78326 0x1e426d84f70842 0x540098043007a 0x1f642c180bd1732))) (q (q (w 0x33d405e8577018e 0x64c00a88a70026 0x31e33685a10b3e 0x16045c8419387d2) (w 0x85405e813c841f 0x219209ec19307c2 0x31c24b885f1276 0x854063849710c2)) (q (w 0x214209ec193027a 0x125c11e421397aa 0x4f6063813d017a 0x2e7a127cbe700fd) (w 0x277201bc03b006e 0xee4f188b301de 0x1aa2123c259048d 0x2e043ec426b8c5e)))))))) (q (q (q (q (q (q (w 0xa7609c83a884db 0x7dc42f8a5b10c9 0x3bc56241f78326 0x1b144a386b30076) (w 0x205c5b286a88077 0xa861e7883d008a 0x31c354864304d9 0x33d2136c3cf027a)) (q (w 0x31c35486431702 0x20c216ec3cf027a 0x19ac4a486830596 0xce62b484db1286) (w 0xdb409c833d1621 0x2f419c838b114a 0xb741e786a90c56 0xa8445f813d04da))) (q (q (w 0x2f4063819303ee 0x238449583f684db 0xddc415854d0a9e 0x205c3408b710556) (w 0x4f4063860b0736 0x21b441e80bd109a 0xa864a980bd10e2 0x214a124c93b0491)) (q (w 0x19ac1248843056e 0x1f440df82028493 0x136c1248c6c85bb 0x64c0fb80bd0542) (w 0x16ca0c9c67104da 0x64c0fb813d018e 0x64e05e8193046a 0x18f44fe823b17fd)))) (q (q (q (w 0x26040fbc0c70326 0x11d46498606846b 0x31c0fb86a3046a 0x333c0c941f78326) (w 0x4f41198657018e 0x4f633880bd03ee 0x7de09781b506c5 0x64c0638a470279)) (q (w 0x4c58b847a818f 0x31a09ec54f0a9a 0x66c29a40c78cda 0x31c2cb8a628327) (w 0x92623f80c6846b 0x92433880bd18d9 0xf5c224426d846a 0x165c13682350466))) (q (q (w 0x218211ac0bd018e 0x31c2cb8235092e 0xa742a742358ce2 0x199432e82630a9a) (w 0x2e0c3ec84d10c86 0x924063859700f2 0x92405e8431046a 0x205418d87fe8493)) (q (w 0x4c00a873e84db 0x5641d4429d802e 0x98c2e2854d0a9e 0x1344321865d0cca) (w 0x98e063859700f2 0x4c00a80890729 0x2641e78249002e 0x98e13182351706))))) (q (q (q (q (w 0xa7443083cf04d5 0x8d4063859704c6 0x165c4a442639706 0x4f2135c62b018e) (w 0x31c2cb8017002a 0x8cc13587be827b 0x92405e8671027a 0x201a09ec263046a)) (q (w 0x64c55688311262 0x2f443682ab122e 0x214c3388843056e 0xa74063819f07b2) (w 0x64c4cc881c8327 0x21843df862b1086 0x20720c9c29d0ce2 0xc1c18884070556))) (q (q (w 0x21841ec819f0326 0x4f414e86711086 0x9241318235018e 0x98c05e823c827b) (w 0x190c1fc86a88327 0x4f40c9c9530326 0x65209ec0c70b2e 0x19c442282b7017a)) (q (w 0x8d43768b8310aa 0x31c2cb8193027a 0x8541f18098827b 0x656097822e8327) (w 0x197a10ac9991041 0x71211ac61f0f52 0x4dc304824f1156 0xf942a7828b18c6)))) (q (q (q (w 0x8d436a8cef012e 0x64c4a9863d0d52 0x4f433880c70b2e 0x1efc1e786508327) (w 0x64c563863d199e 0x19c40638597017a 0x31c2cb8a47027a 0x20b205ec66d027a)) (q (w 0x261a063c84f16e2 0x21f209ec5ad14ee 0xccc535419389ba 0x28c0a988ae838b) (w 0x1b145588574847b 0x1cec16483850cd6 0x7343e2893512ca 0x2e416b424992da))) (q (q (w 0x125a05cc319056a 0x80c05e80870b4a 0x289c181852f0ce6 0xcec0258961023a) (w 0x98e24d8666849f 0x98c22884c3078d 0x1aa2131c095099a 0xa4433980bd0b4a)) (q (w 0x2554131808703f6 0x12c0d3819b07e6 0xb9c10882e50a96 0x20c10142638676) (w 0xc0c17381db049e 0x98c025833b023a 0x93e025833b11ba 0x98e0ed81f9043d)))))) (q (q (q (q (w 0x307c034426b81fe 0x25c1ff42919802 0x21c041829f0442 0xffc18082028543) (w 0x93a101c2a10442 0x44608882a18bca 0x300403482a50405 0x1c0a101c0af0852)) (q (w 0x10e43f680ff053e 0x9ac057820308a6 0x12c06680d7021e 0x2be12781110676) (w 0x62414182df0dad 0x66c51380f90096 0x3fe088833b015e 0xcfc07f801d0fa9))) (q (q (w 0x12c05780850336 0x289a057c5e50222 0x2f42d440ff8342 0x10a4020410f8b4a) (w 0xaac26a87cd08a2 0x2924034833b0096 0x882020c33b0096 0x44619d804b05ba)) (q (w 0xcec06b81a11425 0x6fc02040af815e 0x179415582210fa2 0x334057833b0096) (w 0x275c3e640418542 0xcec02084330556 0x2be1e983048083 0x304206bc46d0bfd)))) (q (q (q (w 0xa940f141a18d82 0x43a0f1c221043e 0x10bc286418b8316 0x220c2ab88708407) (w 0x2dba127c7e510f6 0x19fc34184830292 0x21942af885a84d7 0xa7e26d8a028507)) (q (w 0xa8643d860b10ed 0xbf2152ca511121 0x211a16eca75190e 0x295c425430194ce) (w 0x337405e829e8607 0xcf626d886a8673 0x4f219fc95b108d 0x9aa09ec87d09c6))) (q (q (w 0xd0e2a0854312d6 0x20fa1a2c5230a0d 0x15fc2bc8849017a 0x1dbc2548462868f) (w 0x1e00380a115de 0x19aa050c0a30cd5 0x1b7c05080c90596 0x9540a9848d0d6e)) (q (w 0x13745ca867f09ee 0x1f7c05e87f28143 0xd56338883e8697 0x14b41394365817a) (w 0xe4e261845486d7 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,6693504686254801415542853827993619),(5,15089733908562725355524),(6,139654621634779),(7,69825095778335),(8,68725584134173),(9,113261375897747),(10,113261375938718),(11,113262785314974),(15,954869784503271508),(16,50033483571225),(17,17716936713),(21,6510305350),(22,1076490618170753184),(23,129758144454863),(24,53332421304345),(25,106663500726279),(26,17717067785),(27,696327),(28,7),(29,7491043409482272198227847394615474950787613900804),(30,106663500726409),(31,873798943896707223),(32,106115020169369),(33,109414427410578),(34,954869236425367636),(35,1459212463857246274),(36,11275534473),(38,106663500726277),(41,10182981076687983411221),(43,1058448728917385385),(44,15089778950057228369924),(45,139654688628948),(46,14497259628),(47,959366237774971033),(48,10403119255),(52,13691617436),(53,68725181423645),(57,7248076835),(58,14942214005766452543494),(59,129758010237125),(60,16644907227),(61,572025878663094352),(62,106663500832914),(63,106664373272722),(64,113812473921682),(68,106663500726289),(69,252231819259592726),(74,113261375971486),(75,113262516822174),(76,113262583988382),(77,1044953874698895496),(79,101167217778845),(80,309512818472886445774813134852),(83,1062978718233215141),(87,7121271975399778410646),(89,129758144454851),(92,544964694386090003),(94,2089179),(95,1416248420433146577084610746442140546137980934),(96,53331615997977),(99,8043618184632491409498),(100,10182836931263069331474),(101,10182981046451145187346),(107,1071986469458518211),(111,123709957873817),(112,116558635663509),(121,140204644991030),(122,136904298537113),(125,86871620378770),(126,100066162573463),(127,65289115531157678027120788),(132,9187523507529925116097),(135,123160269275294),(136,70124818800612844902883481),(137,62266542709692423493099581),(140,102266125508775),(145,869298094726308000),(149,1144037462735388731),(158,9371927843438961549337),(166,112162871140533),(174,16711901396),(178,554655173086694864564186710164),(181,8523096095),(182,369325957850538004),(183,571989592027619350),(187,571987942693027871),(195,122608030015637),(197,123160269275287),(201,1144034160575946835),(202,3323194890705046176260710890452920916756365330),(203,1008906383364194343),(204,1297089475482230814),(208,9371873826635806261345),(212,864779649745649816),(213,1008894837821505688),(214,1117021358972141679),(215,105565599989842),(221,10994736877532027912235),(222,9372081019704375738478),(226,1121513418157105309),(228,544964694721716244),(231,12629004730224578821920678820347691012),(232,9298212978621949124668),(235,193134968324319696343904960528),(236,69826370805815),(239,563003286044188718),(240,94569275629730),(241,574462515688425413388788842632),(243,307032101584110996091390001156),(250,10846928735012546469922),(251,46857112416853251385123362696354562066),(254,117571172201285231145172996),(255,95668787273890),(256,100067236446375),(257,118761551667348),(259,140202632265766),(261,11215872622586547699720),(263,53331817324575),(265,1008908583326974034),(266,1134999473396498487),(267,76171071311253015941808304),(268,1024077),(274,7010604989866606018576),(275,149742188193606608414934943404820988477444),(279,737844302162181460226912567322),(280,1486240109874995269),(281,116561118970038),(282,130857656189101),(284,7527118359970660556956),(286,12629004750034642023317240070635831300),(287,13540207406371123019780),(290,631420754333616034977242505378),(291,1053937981793280162),(292,309517352129172953714269405188),(293,1342130966160039973),(294,562984042241605677),(295,1135030266031145053),(299,7084405511049885106344),(304,1071985916682657967),(305,70124486763725866201800840),(309,309512817882469053619733921796),(310,864783497633407033),(311,1121523865060622389),(312,571987942156083236),(313,136903694753961),(314,104466222637083),(315,5719862356479637961961729977188370),(320,37386952531989),(321,1135023667215573083),(323,8707908152266553917608),(326,123709756735695),(328,61662338072320388378099860),(330,1013431975909269661),(332,1062978715951358114),(333,7527140879617662230688),(334,1053955574180593770),(335,14631469139),(336,1135035763588440154),(338,1144052859521712237),(342,8302034746648737341617),(352,105563922063512),(358,309517654397453791526450929680),(366,6862873376651932524582),(368,1058466321506148515),(375,1013409433303359641),(376,45084205047847),(378,45084674809879),(384,1135035761172521014),(385,1144019870952112191),(402,7121289989799294664864),(412,14228111443),(414,123159530176595),(415,9298167936026592124982),(417,1416267477408951261922571330001832545645281284),(418,136904298897556),(419,100062068465718),(421,8456454161),(425,8388976681),(426,140202363011126),(429,1121523865061171353),(434,17113497654),(435,7822239208911122407465),(437,136904298733737),(444,9150157052351189786665),(452,4685725226541284319257),(457,8818588621107931766920),(459,50583239548948),(460,129757339050160),(461,66524413354025),(465,139101912703165),(467,2072757),(469,1071986469458256035),(471,8634085149369223168093),(499,1144019871287689398),(501,130857655820461),(503,8633932013241286017178),(504,1116998272919437369),(506,8781713142959968870585),(520,901187),(522,819754098429468729),(524,6693457639697236299200673411006531),(526,119860593516741),(530,8389304349),(531,14462675234789779685392),(541,13826056386),(544,7121298999747462635680),(549,9297915686064853835831),(560,1053941277240696884),(562,817072465783354040429769687107),(576,423388398255448090),(578,53332622811205),(579,53332622811168),(587,140202632290479),(593,12396648918929650581536),(594,8523489359),(595,6510329873),(600,8523472958),(603,103366643802266),(604,129757943029936),(613,102815746965567),(623,959372836052836505),(624,4563836963),(633,46734814511125),(642,117111142949012),(654,314465182317976365259011702788),(655,69824491864095),(664,64079857656638373778096274),(668,38386826277023841251713074),(677,918840439003750548),(680,128655746375789),(684,69826169462825),(686,21103076649220553042591711637287256068),(698,1947341606001797778061369811271684),(705,67707668191693884584075357),(707,745551),(710,8523571279),(721,139653010940122),(723,4611938249145994944537),(731,102266796671058),(734,68010305542538203281981616),(736,8302034751047790207129),(739,32439284342809),(745,267418020511369698041284132870),(749,8523702310),(755,8670888555083097137327),(758,8389304397),(762,119988322814695694584037380),(766,6862999526923884249145),(774,7969853728537095381128),(775,8634062623128440471701),(784,7969952739552263577650),(785,4685909893919564496902),(787,2072769),(793,117572721930475793989894150),(805,9335119982516925874365),(810,9408839390521487474870),(827,23575750731575332442406918),(830,382836208453361689),(834,1751945887061426180),(837,1071985918628978861),(840,12396648917279443615776),(846,105011884179550),(851,1144028117624897718),(853,959370086870974617),(855,14499438098204019703812),(856,14499483139698522718212),(857,14647012050793696116740),(858,14942159955973048942596),(859,14794631044877875544068),(860,15089787958356128956422),(861,26038566921),(863,3252489),(864,8523726945),(865,927840490963058740),(866,14610163604140780027908),(867,193138594917351635189179219972),(868,14942204997467551956996),(869,837759151493054619),(870,981901275388715101),(871,869299194036461723),(872,14610172612439680614406),(873,8634031089683906158676),(875,7121298999747328417952),(878,3252501),(880,68725181472797),(882,3186971),(883,1008898684031033397),(884,127961291594075644193300841144209903845382),(886,1117005968963780728),(888,14698496159),(889,3252517),(890,3252519),(891,3219755),(892,3219787),(896,16711950520),(898,3318091),(899,21460130551753330342887428),(902,9298212978621948969053),(903,68726725288027),(905,981891382267494490),(906,15052980064993130676256),(907,3252549),(908,1058448727709048926),(910,3187019),(911,873800593164091450),(917,8301904131263823216793),(918,8389042221),(919,846777347407716521),(920,129207314849997),(922,927837192025522216),(924,3187055),(925,761933),(929,32644133314793692962357254),(930,116560312819764),(932,1135013769598091388),(933,8560262142083779076249),(936,7121298996997744017558),(937,873798394140835894),(939,8523571262),(941,9408708772936610529430),(945,16711688345),(947,1148524568480202806),(949,9408713264989821378611),(951,423388948615307290),(953,11419052099932818761528635998393322150007824056324),(955,16118796188536465632369141045826469892),(957,188186834760201105790816354310),(959,8523571222),(961,9372081025208443461756),(963,68009751568183511698554900),(965,112161730027669),(966,7248125993),(967,112162871017627),(972,118479416146543790858043398),(973,562982392772861993),(974,373837805493084198),(976,30790016974889),(982,981884784526180375),(984,7969952820925654655112),(986,7969952820926124441736),(988,9150395774467387613225),(989,1144042962440544340),(990,1144042960293060660),(992,69825498677279),(994,7181082669),(996,131405465313438),(998,828759099802173593),(1000,8560158541697680441497),(1004,1135020367473262716),(1006,1058450378587398298),(1012,98967321247761),(1014,113261375897751),(1016,1044935730609332377),(1018,102266796671027),(1097,12396648918378955243552),(1100,65288746528717261354745992),(1101,129756332286127),(1102,14462598659850004201478),(1103,1582191371073917402547305542893572),(1104,193138595433860469253046665220),(1105,69826370822199),(1106,869299194237984922),(1109,1351788),(1110,16711950558),(1112,1062978719374139562),(1113,14351864145614343290884),(1114,1582216129875072045039775274549252),(1115,1071985916615409820),(1116,279253966913945641),(1117,279253966913945625),(1118,7248453699),(1120,986391685037809818),(1121,6936804533558204604467),(1122,16980222155),(1123,1076469725167837367),(1124,68726859587658),(1125,8523702342),(1126,1135043461243666541),(1127,45633491099689),(1128,30240126869524),(1129,562982392772861988),(1130,671823),(1131,98959805005829),(1132,5),(1133,68725987041340),(1135,9187523489935121498248),(1136,869298094323605664),(1137,69825498669118),(1138,1148524020402397338),(1139,14966317118),(1140,118761551667395),(1141,9298113875236864622660),(1142,1148547662452744368),(1143,696325),(1144,869299194036560032),(1145,8523497551),(1146,8523620414),(1147,418867204697006109),(1148,9371950397727291392174),(1149,14497259725),(1150,16980484252),(1151,14966317166),(1152,855786745148817573),(1153,579387977797812130688010534940),(1154,1736709),(1155,8523595855),(1156,16980123829),(1157,986392784549527699),(1158,100063678734341),(1159,4464494909193460293657),(1160,562984042241630234),(1161,12818833505),(1162,869297544769216676),(1163,869299193835233440),(1164,193137688850243785514731831302),(1165,128651249950725),(1166,69825498406967),(1167,16040058974),(1168,136905037193391),(1169,869299194305118377),(1170,1139516820879220884),(1171,92362533806097),(1175,270246767524782099),(1177,1004412131129745566),(1178,8389484636),(1179,11476992165),(1180,68726725288021),(1182,414377900465627161),(1183,50583239565337),(1185,6174711828),(1186,30789480030244),(1187,14315015698961427202052),(1189,1941540),(1191,8670983147168147562657),(1192,16980074677),(1194,16711491737),(1195,129756332163241),(1196,99740438883837766401540138),(1198,252231817850200072),(1199,5503410231),(1201,696370),(1202,8389484604),(1204,2072685),(1205,2576175533993503016814243766910980),(1206,8389484580),(1207,68724644552745),(1208,129207516225741),(1209,4698071081),(1210,14295400517),(1211,8523702366),(1212,8523702369),(1213,69825498619926),(1214,45084205047831),(1215,12818833502),(1216,140201558532283),(1217,6174711876),(1218,101716705083529),(1219,51682549882905),(1220,6308929558),(1221,34088551882777),(1222,4563836969),(1223,12684599388),(1224,9999974485),(1225,5503377443),(1226,5503377461),(1227,7382425635),(1228,7382425641),(1229,3136198723250170396697),(1231,130857655181387),(1232,1008911878036750421),(1233,7248191529),(1234,118761551200325),(1236,382836758209249316),(1237,544968543952085028),(1238,136904298897604),(1239,15905824860),(1240,8523620431),(1241,623980117481228583114309370012),(1242,828761847171620956),(1243,105015575634082),(1244,51683153862681),(1245,10134208582),(1246,9371756706655000952891),(1247,1613932),(1248,1135006073419169900),(1249,6510305302),(1250,69825297080375),(1251,45084070862875),(1252,16040583295),(1253,745522),(1254,6107357237),(1255,9335124487766290473153),(1256,544969643463712790),(1257,68725987065885),(1258,819738698890780713),(1260,959372836119945369),(1261,270248416993779748),(1263,139104127262869),(1264,128656686538949),(1265,14351918195407746891782),(1266,5503410229),(1267,103915929772194),(1268,1013432526403297454),(1269,8191228156125528604762),(1270,1148545462288375977),(1271,1148531166355374134),(1272,283757564930498568),(1273,8523276319),(1275,213310692245580),(1276,571990141984759834),(1277,8302034751047790502041),(1279,1071986469257191600),(1280,130857454805168),(1282,1058459725174702275),(1283,12684599404),(1284,8523571270),(1285,123156108107928),(1286,7859159753297432445081),(1287,1058450378654703779),(1288,69826371133531),(1289,6789163015433339715732),(1290,3468240117675648557078),(1292,139104060186811),(1293,864774695164502069),(1294,562980743304069149),(1295,4611938249146934468633),(1296,69825498406943),(1297,69825498374175),(1298,499930348655099951),(1300,68725651185693),(1301,68725986730013),(1302,7248257069),(1303,562980743303954461),(1304,1058450378654703789),(1305,15906726044),(1306,16980123835),(1307,123709957972128),(1308,130304208838818),(1309,1040431),(1310,1044958821897019545),(1311,127558315794608),(1312,16980467900),(1313,8301904131263823216797),(1314,1144052852273807452),(1316,8560118012050081652872),(1317,8389484612),(1318,10773146265616138952741),(1321,68726657818665),(1322,864793395251372126),(1324,14966907074),(1326,136901680382006),(1327,130857655943324),(1328,1071985916481134748),(1331,1053942376752324662),(1332,819747501359702073),(1333,959372835851509917),(1335,1071985916682657955),(1336,1044957723593662600),(1337,9150593986731625611357),(1338,279255616248537126),(1339,139653010899039),(1340,819754099503210553),(1341,864790095776915513),(1342,6107390005),(1343,1144034158428504126),(1344,119860994990133),(1345,1008926177526276180),(1346,5704736821),(1347,981883681323606068),(1349,1121523865665151129),(1350,50583239802957),(1351,53332018872397),(1352,136903828127798),(1353,1416267477408586064645015188729272055726391300),(1354,9187487407804271468585),(1355,30789882757165),(1356,16980467905),(1357,17114333238),(1358,1071985918830403771),(1360,981897980142665818),(1361,6107455538),(1362,7969952737353038970921),(1363,69825297080351),(1364,307042076882410848209233641476),(1365,1053941277374930996),(1367,1071986467646480557),(1368,14647124667723489001476),(1369,14647124649581547143172),(1370,14351949740946371952644),(1371,436899197338689561),(1372,14966841471),(1373,544967994061987881),(1374,69825498677327),(1375,16040845439),(1376,16711852180),(1377,563003285439995957),(1380,103912238227541),(1381,846777897163325477),(1383,50583239565331),(1385,30789077336081),(1386,139654687866934),(1387,864779649745617045),(1388,14499523693536048365572),(1389,12212095882857438904326),(1390,12080611380),(1392,1040463),(1393,544968544220520489),(1395,8389091373),(1396,6044420523312590522178867751460883),(1397,6510313489),(1398,16711876792),(1401,130857723322411),(1403,98966449619093),(1404,130857723322443),(1405,548914),(1406,869299193499590805),(1407,69822948245559),(1408,7181099055),(1410,1058450378587496602),(1411,1121501864157159465),(1412,6308929606),(1413,554662426678488026637833257096),(1414,932356736383549611),(1417,7859195713916340969522),(1418,563016477834649641),(1420,7382310947),(1421,860289794953273506),(1422,8523726939),(1423,21104029974469940420186047504741089284),(1424,68725986779165),(1425,105565330751547),(1426,119857573224594),(1427,1486237360290619461),(1428,24483625881569502293000196),(1429,252231819259617302),(1431,5503361059),(1433,8523702334),(1434,116559507513384),(1435,1116998272918429749),(1436,123709555318944),(1437,15101264032),(1438,123709555220633),(1439,562982392571445274),(1441,8302007725050905723032),(1442,15101239492),(1443,7158192485145968394386),(1444,104466155413658),(1445,8707921659766498492578),(1446,13826056389),(1447,1044958823105216648),(1448,756674562896650293),(1449,15101239444),(1450,1121515068431302792),(1452,959370087072440473),(1453,414377900465627165),(1454,14698537114),(1455,51682751209497),(1456,68725986992188),(1457,1724175665335251888982071854546948),(1459,210474894767211445208911839236),(1460,51132995510322),(1463,269893900405549592242462785540),(1464,68726724976693),(1465,8389402701),(1466,4464494904794943995929),(1467,869299194237984938),(1468,571989592027619353),(1471,1139516821349032106),(1475,188185324230183448801647394820),(1476,265743168031735830),(1477,32644391713339657538371590),(1479,116560783286356),(1481,68725584338964),(1482,68725584339004),(1483,5704704019),(1486,8670956115125022974135),(1491,927837191354384408),(1492,65894316328748937045590171),(1493,2576059161281104684444008994357252),(1494,927841590474686518),(1495,15101313237),(1496,2072763),(1497,5503410211),(1500,16711950496),(1502,614082641869839596455638401188),(1503,68726724861989),(1504,1071986469257093289),(1505,869298094457921684),(1506,1044953874766086280),(1507,14295670937),(1508,112163139592379),(1510,6789217039383320502354),(1513,68726725238869),(1515,6044420522707795552963828151255075),(1516,15905824828),(1517,68726725238861),(1519,14646948997100780822546),(1521,4686035994707587719221),(1522,2072811),(1524,1135006073419169829),(1525,8523333679),(1526,69824491544601),(1527,846777897163497635),(1528,69825297268767),(1529,70124486750212318741995656),(1531,101167217344573),(1532,101167217483883),(1533,864791194214801465),(1534,116561924382917),(1535,1058467972921122988),(1536,112163139592373),(1538,918840439003775129),(1539,56826302738952798155849876),(1540,123709353566356),(1541,1024045),(1542,1541591888941272553707278082113540),(1543,8781695128561392140456),(1544,1144027566728003710),(1545,1008894837821472917),(1546,824258248618221716),(1547,139104060276929),(1548,869298094726373530),(1549,7121285486198660472982),(1550,14351828114618972332050),(1552,128657558904986),(1553,7121271975400449630368),(1554,7181033513),(1555,1135019818724311220),(1557,1071985918628692124),(1558,20771398409923192490702219710784651268),(1560,8781713142960707084444),(1561,864791195288543289),(1562,1144050659827318879),(1563,9371954912317672497220),(1564,1144052858850607199),(1565,1053934680305164328),(1569,1144014369366622261),(1570,74960263815616336570581018),(1572,1135035757481656431),(1574,120410080796831),(1575,116560715472954),(1576,869298094457921700),(1577,918840439138066596),(1578,842268249215500451),(1581,409619),(1583,64382827035356422594650261),(1587,954862088324022309),(1588,860290344910356643),(1589,918840439003709588),(1593,819738703185780789),(1594,8781713152307831185584),(1596,9371765743541136859193),(1597,9297978767248043507774),(1600,9298212955529252167804),(1602,8634076146023091626146),(1603,837753097467387927),(1604,824258248953856148),(1606,138552693194835),(1618,8523210790),(1619,954852741670437013),(1620,1148547661311778991),(1621,58639912743720936706351157),(1623,128655746392175),(1626,128655746392158),(1628,572023677089407017),(1631,123709555220639),(1632,9371900852631214473310),(1633,1116992771199557683),(1634,46734747664413),(1635,67706967197418980776419483),(1636,15033155601),(1639,140203504943294),(1640,954863187835650087),(1641,129207717552335),(1644,1008908579635978298),(1645,58640023550306512717234322),(1649,123709353795737),(1650,193139804765517460703086247940),(1651,864793395117137981),(1653,1053962722549907605),(1658,1008919577906888800),(1666,918840439406518426),(1667,810731503931039785),(1668,562984042241630250),(1670,7822239241349198676025),(1671,175801389479963286017694367748),(1674,8523210793),(1675,436899746759024669),(1676,116560447037494),(1677,869298094726373546),(1680,1837514832556367938),(1682,15033139217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2449439 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe565e28a710b7d 0x22421d4c0c309f1 0x30b21d6c8730ad2 0x274c49c8683157a) (w 0x160c34d8a230782 0x2240268033003e 0x16b40098015002e 0x1c3c4cf85408763)) (q (w 0xee61998678876f 0x113a1e3ca8b15ee 0x134c3da43df89b2 0x14b42f08b4e87c3) (w 0x114c210898c87c7 0x10c01e85e10a4e 0x1cd400a80170026 0x33d455b8ba687cb))) (q (q (w 0x10c01e83e30ec6 0x5400b8013003e 0xf961f2815d1542 0x14c21f4c5e311bd) (w 0xccc33c87630a4e 0xf41f483e50d86 0x25400b80150026 0x1dac36143e58bc2)) (q (w 0xf9404c43e98cd6 0xaac2f28a0087cb 0x136451c866687ef 0xf4110821d065e) (w 0x25400a80170026 0x11521fcc5e50556 0x442214c4d90bca 0x1fb404a875b0556)))) (q (q (q (w 0x2a840188cf48223 0x442218cbad017a 0xfe42188ba70bca 0x4463f680950eb6) (w 0xadc36188e50e3d 0x5c00a80130ed6 0x2af433b85b08863 0x15ec2ad8a2b087f)) (q (w 0x5140ad811c8887 0x1d241c8836f164a 0xc45d3833b0886 0xabc0bb89c50e3e) (w 0xed413f8cdb175a 0x14dc2bd88e30d2e 0x4c01e80330fda 0x4446088017002a))) (q (q (w 0x78a08ec3f919ea 0xf9401e809500f2 0xcec361811d0e26 0x5400b8013174e) (w 0x4c4898cda82ef 0x4446088017002a 0x251a0f1c3f919ea 0x71c16983830432)) (q (w 0x18dc10e8a2b13c6 0xaac313800d0fb2 0xf40268033012a 0x47438983890112) (w 0x289400b8013002a 0x30440f18bad055e 0xfe467a83e50222 0x33d408881a0823b))))) (q (q (q (q (w 0x1b0c0bb811d07f2 0xc340f18752823b 0x5400986c3023a 0x4761f286ed002e) (w 0x24745d641778082 0x33d40888c1103c6 0x6ac36b41a187f2 0x1a6c1d883b514d6)) (q (w 0x1f640f18bad065e 0x33d40888c111212 0x1c7c1c5817707f2 0x54009811d0342) (w 0x444608857f002e 0x2a82088c3f919ea 0x44404c411d8eae 0x5de0e68ab28223))) (q (q (w 0x4c1f489090131 0x1a1a0d0c017002a 0x13dc21185cb047a 0x78e2af8b930bda) (w 0x2f4218838b1751 0xadc38f876b0d86 0x26400b8013002a 0x72c0f1801f13de)) (q (w 0x2240268033038e 0x19ac088873506a6 0x2f455081a10fb2 0x78e00b80150026) (w 0x12bc206823f0c75 0xaec15c89450bba 0x1d9c18881ed1332 0xcc0f1896d0ba2)))) (q (q (q (w 0x1a4c0888735009a 0x1bb40d087d90cd6 0x5c00a801307ca 0x68605e8aa109c6) (w 0x30444bb850f1195 0x14845a741e38342 0x2b842878ce4843b 0x4c044804d0b26)) (q (w 0x6846088017002a 0x2e7211ec1110e6a 0xde4389871f0e62 0x4c5a386c309c6) (w 0x6846088017002a 0x44439a81e3053a 0x1a6c33983b507ca 0xf940d08c11047a))) (q (q (w 0x8720f1c4e709ca 0x15fc3898cf5001a 0xf421a85170b12 0x68460883e50086) (w 0x78c00b8013002a 0xde45f18772807b 0x1b0c089831716a2 0x6846088089009a)) (q (w 0xf9437681110e6a 0x5c00980150e3e 0x1d5c2bb89ea8087 0x29ac1da81430d36) (w 0x54009831f168e 0xac40214143802e 0x304438f81430d86 0x543a984ed0342)))))) (q (q (q (q (q (w 0x1b42021c0170026 0xad435986c7194a 0x2fb433581438566 0x306c5a38ba70d86) (w 0xf457080430792 0xcc3f680950ea6 0x540098089009a 0x1cd40d08c11002e)) (q (w 0x177a01ec1e30222 0x10e4838637095a 0x17720f1c1e30cd5 0x44439a81ed086a) (w 0x3a417e421d807a 0x87435986d10786 0x1c7c31c84df174e 0xaec15c89990d86))) (q (q (w 0x10c0f182af056e 0xcc01e831103da 0x540098089009a 0x1cd40d08c11002e) (w 0xf61f286ed0222 0xde45f180bf0d31 0x224019871f0226 0xc5c00b80150026)) (q (w 0x1b0c03581110e6a 0x3042021c3e50dda 0x44439a81a11a2a 0x1c442c88074817f) (w 0x4c0448033078a 0x5e41a68017002a 0x1a5405f89990067 0x44439a81a11822)))) (q (q (q (w 0x26241798962817f 0x5c009803d003e 0x2c22074c0bf002a 0x262426d816d1a1e) (w 0x2e9c68380c50392 0x1d4c5a38c1b0d86 0x2fc34b863901d2 0x1343f68095076a)) (q (w 0x1cd40d08c110112 0x7c1f286ed0222 0x5400b8013007a 0xfac5ff811c809b) (w 0x18ac14e869b0aee 0x304402686991666 0x3014298404d8342 0x1c4c0068971046a))) (q (q (w 0x18ac2bb829d0eae 0xed434c869b1666 0x32e43a98b47063e 0x7c026871f0086) (w 0x5c00a8013007a 0x44439a83e50dda 0x3042006c1a11822 0xa741bc81a11666)) (q (w 0x1b0c0d08c111532 0x5400687491212 0x44439a8013002e 0xcc599401f87ca) (w 0x15643168c250d2e 0x1cd40d08c11053a 0x5400f871f0222 0x2902019c0170026))))) (q (q (q (q (w 0x1d2400f871f0722 0x5400b8013001a 0x121427b400d8066 0x5600680988027) (w 0xb4c0a9825503cd 0x184433f401785ae 0xce1c18680803f 0x1e2a01ec0dd0a0d)) (q (w 0x10e28185070936 0xfb2026c49b0a05 0x10ac2814089810e 0x2fe19d88f08133) (w 0x3a634b827f0d35 0x1abc56c840d09f5 0x219c05e885c8223 0x14bc02584288227))) (q (q (w 0x20944b9880e823b 0x68626c85c482db 0x7265e483cd0809 0x17fa099c1330aa5) (w 0x1fc00a41e38922 0x300411c407f8102 0x1dfa040c32f14d6 0x1f403f41e781da)) (q (w 0x1fe271895e80fb 0x87640683131091 0x8d6447877f10f1 0xa2c11cc3cd0029) (w 0xf341b6423d9636 0x9fe340887a847f 0x32145c26703c1 0x1a62006c3d907ae)))) (q (q (q (w 0xdca14ec639077a 0x27c0d542d38486 0xbce5e4836e85af 0xfb2069c0d300f9) (w 0xde61b9836d030a 0x2c121c4c55710f9 0x63400a43b187b6 0x181c24a8478877b)) (q (w 0x12fc30243c58c02 0x284444143e58c02 0xddc340889110f6 0x18ac3048c4d005a) (w 0x219a1f4c17f031a 0xf9a1fcc3d31392 0x10c6204842986e6 0x6142fb83e906e5))) (q (q (w 0x17e431e863f002a 0x2162221c61b0c82 0x22e44114445937a 0x216415b844511c2) (w 0x10c4183844307ce 0x18241da89c91092 0x5fc0c2864f0bf2 0x18fc00a83e907f2)) (q (w 0x18f430d85f70c82 0xf9c47082148863 0x31ea10ac84706e6 0x20d44d188210676) (w 0x10a40bf8409076a 0xfa41fc8431042a 0x18f400a818502fe 0x17e431f864f0bee))))))) (q (q (q (q (q (q (w 0x186c304862b0c82 0x2260428088830b 0x85631f86410029 0x52137c52304dd) (w 0x1f21f3c59b0b3a 0x2f441b40d181a2 0x1a3a1f4ca870afe 0x14bc2e443f98742)) (q (w 0xa8c6114429834e 0x110e2978b3c8863 0x203c18c8a7b0fee 0x283c0598caa888b) (w 0x1126305881c888f 0x16a426283690c06 0x2f42a685530de2 0x11bc22443698c12))) (q (q (w 0xe44410868106d2 0x4ac40983771792 0xda622280bd14f6 0x28cc41082251039) (w 0x8961e487c711fa 0x207405e89771045 0x306409c8225088e 0xf242bf853706d2)) (q (w 0x29ec407812b1026 0x206c05e882314f2 0xa240ff4225888a 0x6407b890b060a) (w 0x4ac40983c9044a 0x29ec53c8307017a 0x111440783190fee 0x38c3bf882281ef)))) (q (q (q (w 0x7fc112c3050ce2 0xa2411243699032 0x3dc18383688513 0xda653d8a790792) (w 0xa241b481c30449 0x29ec1e480f71032 0xdc20e1c30714f2 0x1a0c2a18377024a)) (q (w 0x70c5bf88210ab6 0x29e41e4857909c6 0x2064222881b14f6 0x19c409540f781ee) (w 0x111453c80f71026 0xa8c1eb840681ef 0x1d42c782308387 0x12a411686fd0e0a))) (q (q (w 0x89614f866a80eb 0x1a7a053c0a705cd 0x8b63368a77195e 0x1f20c9c19310e5) (w 0x2ee411640b5816a 0x19b4181805b10ce 0x2ec430d8ac10cde 0x1a340b089df074a)) (q (w 0x20fa02dc68911fa 0x23d443a422d89c6 0xa2650d88288463 0xdd21b4c38910e5) (w 0xa3c10043718262 0xe264ca8828851f 0x26b2222c57f0b69 0x2102223c3450c1e))))) (q (q (q (q (w 0xa2441d4347868e 0x201418588408513 0x114e2938272889f 0x5741a08337088d) (w 0x178c0ae85230cf2 0x3084217878a8683 0x100a223c5030a0e 0x4a445a447b879e)) (q (w 0xabc1848aa48253 0x120e06d8c1488ff 0x12160a781570b61 0x17320efc0e903bd) (w 0x118a245c67f09de 0x23ca240c5490902 0x25fc1ba449189b6 0x4dc03e43758bf6))) (q (q (w 0x12561d68884826f 0xb4a250c55f127d 0x26220acc16102b2 0x2262078c58b01e2) (w 0xa0c42e41618096 0x20642af88168953 0x200c5ca880a895b 0x6407d44b59002)) (q (w 0x6600c814481f7 0x1f200dc01b0289 0x2c403e409d813a 0x5060a0807c8163) (w 0x1f2066c0cd00f9 0x4ec03e40cf819e 0x4d609a807c8277 0x171203ec0d500f9)))) (q (q (q (w 0x5e462240d5833e 0x19a44d4414582e6 0x2860508b92897f 0x2eba269c2191755) (w 0x15cc1d444d58aee 0x4b403884628753 0x13742a18541000e 0x1b942a0840f0c16)) (q (w 0x1f4c12a89470e3a 0x54c27b867f091a 0x13742ab84f90d06 0x1cec54640078eca) (w 0x4b62f289ec80e3 0x13be0d38329080d 0x12fe0e684bf165d 0x212a003c00710ad))) (q (q (w 0x24f41a145018ec6 0x1e7c02d885713a6 0x15ec26e87650fa6 0x1c021a1c8510aae) (w 0x13742db450d8666 0x1434425450f85da 0x21343fe83430a1e 0x213c33688590a02)) (q (w 0x212a1a1ca5d02ba 0x143e293850184e6 0x2bb4199847f104d 0x149c2bf883914aa) (w 0x2164337850f1026 0x22c413450f8686 0x7b43b183b9190e 0x178433c83071072)))))) (q (q (q (q (q (w 0x14c426a8a548a63 0xd0c291866f10b2 0x1404409850f10a2 0xd0c28788510a46) (w 0x14ac1ad43438cda 0xcae195867886b7 0x1a02280c1a7017d 0x32a41f3450f8592)) (q (w 0x1aa2298c9fb0a57 0xaa4034453587ce 0x30042018401034a 0x233433783008a93) (w 0x202c18d830f0b07 0x182c40345979042 0x299c33788cc8b3f 0x11242cf830f0636))) (q (q (w 0x154443245978b2e 0x71c4ba85d08b43 0x6f22d2c48301b6 0x16a631584c501be) (w 0x176c0f2869d0609 0x312403c82a10b12 0x19bc44486090cba 0x16ce26782a5060e)) (q (w 0x131406f89791105 0x1e43bf82a08b77 0x182407185a90cba 0xa942cb85a10cde) (w 0x16ca2d4c4cf0ce2 0x16a415288890b76 0x16a633885970b42 0x16ce1e883d30029)))) (q (q (q (w 0x16cc18281e50bb5 0x31240d381bc8b77 0x16ec07c87d90862 0x222433882a50b52) (w 0x6f618385970b42 0xc442d4c7631199 0x16842cb81bd0602 0xc5c2c141bd9042)) (q (w 0x182c43643098612 0x112418484608b07 0x1d8c2cb4309837a 0x164c5f845a18b42) (w 0x185c3f384d28b77 0x12442dd85df8c16 0x241426d8bcd0ae6 0xa942d28583006e))) (q (q (w 0x182c43f40378ce2 0x165c18380368b4b 0x168446683110602 0xde18481bd0892) (w 0x6f630586171205 0x1532184c55f0141 0xa822cbc4c10976 0x1ecc56d45a18b12)) (q (w 0x105c25585eb08c6 0x1a0c0a485450a86 0x1ea20bc04f0aca 0x4fc1b7407b8992) (w 0x135c0e445eb879a 0x9d22fbc19f0ca6 0x1434230427586ee 0xa8c48f865e8bf3))))) (q (q (q (q (w 0x16642ca82a5002a 0x182433d80bd00f2 0x6f2301c5770cea 0x15040b884ab082e) (w 0x1a5c34d80e90ede 0x6f626e855f0c2a 0x13642978531054a 0x182433d86030542)) (q (w 0x2cea20bc0df0aee 0x69c20b85830a4a 0x12ae2b28a28882f 0xea2298c4d912ad) (w 0xea65d7858309b6 0x177e01c891b0bbd 0xa8431580790cb9 0x5e42c786990c07))) (q (q (w 0x180a307c6750c12 0x177c3078697037a 0x18245d785830752 0x2b8420b859f0cea) (w 0x177e26c867b054a 0x52298c2ab0a61 0x125c47680d581aa 0x8340468b6e8c07)) (q (w 0x19c418081ed056e 0x13741d4893d0cd6 0x2ebc2c18b950abe 0x112401b8603052e) (w 0x185430484d90a62 0xa8420b859f1236 0xea633d85df017a 0x5403484c10f69)))) (q (q (q (w 0x14842e48cbf034a 0x1e415081bd0b06 0x198c32e8aaf0546 0x19d415286970c56) (w 0x105c02483a90aee 0x182426c867b0a62 0x18241d484d90a56 0x251c1ab8c1c837b)) (q (w 0x19ac2a181690152 0x146424285b115d6 0x156c341825509c6 0x2f415080a98af2) (w 0x169448d86150cf6 0x2ca42da4169837a 0x1c9c348435793a6 0x161426989e30ade))) (q (q (w 0xd5e51d89b106ae 0x134c2b7814f0d05 0x185c3f3835702d6 0x26c448d86150c16) (w 0x169433d8169054a 0x47a0b4c039037a 0x19b446641bd819e 0xa921abc67b02d2)) (q (w 0xea633d83570afe 0x9cc224847f0bf1 0x169433785230602 0x19ec0b488cd0752) (w 0xea40ae85a08753 0x5a44668357054a 0x29c432443578cf6 0x248429688ad0cba)))))))) (q (q (q (q (q (q (q (w 0x182402485e109b2 0xea633d8169119a 0x105e33d81690b51 0x233420b836b0751) (w 0x19721d4c67b02d2 0x182434b862b00f6 0x23340ae82a106ae 0x16942f0867b02d2)) (q (w 0x5a446686930752 0x19b4152407b8cf6 0x19ec0b488cd00f6 0xea62938aec80f7) (w 0x5a446684178666 0x2caa242c07b0cf6 0x112401b852b81da 0x19bc2cf82730602))) (q (q (w 0x233403d87630a4e 0x1214230867b02d2 0x26b20b4c55100f7 0xc8c5ac407780ee) (w 0x177413e85d68603 0x33401f811e84fb 0x14bc51e84570836 0x47e025826309b2)) (q (w 0x1462131c6150151 0x106e271858b01d6 0x19e4224c9850729 0x178426c852d0cce) (w 0x1216291867888c3 0x2bb41998a531049 0x114c40845198a4e 0x210c41d85190aa3)))) (q (q (q (w 0x200c06288688a33 0x1fe418788248b07 0x14574458b93aa 0x15fc089459f8196) (w 0x4fc46041138af2 0x154c25e80148b43 0x16862d084b70a9e 0x21922d2c0d10169)) (q (w 0x227a2d4c85d0ab6 0xe52075c0eb01ce 0x13642f0852d0092 0x21c2618c0e872b) (w 0x45c60445df969a 0x19e426c85df07c6 0x177e2f083950a5a 0x177c284811716a9))) (q (q (w 0x14b42f0867909b2 0x46c2e44117872a 0x178433c839516aa 0xf8a284c4d90a5a) (w 0x19e45dc811b17fa 0x45c1ca852d0bc2 0x126c14341178a12 0x1364284811700ce)) (q (w 0xf6c00a41178bc2 0x21ca08dc36d07ba 0x208c2f0826f0cfa 0xcac41b880d1092) (w 0x14b408b83b91516 0x67c0e4426f8bc2 0x230c1c583428393 0x5741b4866b12be))))) (q (q (q (q (w 0x221419988730672 0x9bc33788490752 0x310a137c8670666 0x20dc0ae81930cde) (w 0x11fc56a419384de 0x149c411826f106e 0x14b41dc41938326 0x4cc23b80b484df)) (q (w 0xce4335413382c6 0x1bc4087854c850f 0x39607282fa8657 0x13ba165c2cb072d) (w 0x1f3c3e182ab07aa 0xc5c18683190f8e 0xee62bf84a686d3 0x141c1dc85210fc5))) (q (q (w 0x2a143ed85370696 0xee453e87de8773 0x33c0fc821a8773 0x8ba067c0b300f2) (w 0x1f7c29e8ab10df6 0x5a433582ab019e 0x2dc434189650c12 0x2a143ed87890e9a)) (q (w 0xc1c58a87c70cea 0x14416c81cd038e 0x1f0c3eb830d0f9e 0xee405b82d50632) (w 0x1f0a028c37d0562 0x19bc3e787630616 0x234c2298926819f 0x1f6c02887eb019e)))) (q (q (q (w 0x5a2028c7d7150a 0x57454040cf8bd2 0x19bc2a8883a8773 0x4942a78577138a) (w 0x73436486fd045e 0x144158802703a6 0x1cb42f4848f1456 0x2dc41be86830772)) (q (w 0xb6405b8ac087b7 0xdf41dc82b107b6 0x2a421edcb7102d2 0x276c16c859f0616) (w 0x126e276837d0562 0x126c0e984531031 0x1b2435b86fd0dbe 0x1cb41ed877110ba))) (q (q (w 0x28ac46d83b900a2 0x17a41be8683091e 0x206a1edcb7102d2 0x113a24dc1d308a6) (w 0x206c2f1866f06b6 0x217c24d89db152a 0xf6e1dc837d07b6 0x162c408830b0fed)) (q (w 0x1d8c310844f8586 0xdf4158866f04e6 0x126e1ed83b90a46 0x3d433782890c41) (w 0x1e6a284c5230586 0xac42848815160e 0xf6c1dc849b06fa 0x64c229886687b7)))))) (q (q (q (q (q (w 0xf6e33683b907b6 0x19c442081771355 0x1dd436287750f5e 0x236c2478a730aca) (w 0xac45b886830e5a 0x2f41ed805106fa 0x10741868b1282ef 0x1aa433884bd107e)) (q (w 0x2bcc684449b817a 0x17fc24d8509876a 0x1a0c36686090562 0x2dc40b4863d06fa) (w 0xf6c0bb887910ea 0x6d459f4177817a 0x4a224dc53d1562 0x34244888229024e))) (q (q (w 0xf6c3be87b700a2 0x201c1ea80be824f 0xc3418c80f71086 0x4a61618887062e) (w 0x4a418c81a7100d 0x140c1434129910e 0x32a420e85b907ab 0x142466785350b36)) (q (w 0x1a4c158863d0bfe 0x19aa284c177017a 0x754362849b8936 0x1a1c46985630aca) (w 0x21dc3d987790252 0xdf4158850902d2 0x5dc05e83db00a2 0x100461382168253)))) (q (q (q (w 0x2f4271885c82ef 0x70c1f3421793ca 0x126e158849a8a13 0x4a22a8c0cf16e1) (w 0x2dc43048217019e 0x4a61258d08819f 0x85e1be849b0d05 0x14436f872d0d6d)) (q (w 0xdf43418b71091e 0x153c5ae810e8497 0x4bc43c85ad02ce 0x1bac092853d0aea) (w 0x26c42ba449b8d6e 0x162c29b82348b17 0x1cb424d835f0aba 0xc6408287b7111e))) (q (q (w 0x13c4052824b0196 0x33c1ed805113ca 0x2dc4247802513b6 0xdf416c868302aa) (w 0xaac27740258562 0x20ec2808c728197 0xc5c07b830d1082 0x28fc01641058586)) (q (w 0xb626884b90cca 0xaac2d981770a61 0xb60d3802c82ef 0x182432e863f02d1) (w 0x14e211ac4d116e2 0x287c3d388690aba 0xac425a831916ea 0x123c01380510cf6))))) (q (q (q (q (w 0x2dc4129837d0d06 0xe42ae424b804a 0x287c2ba853905b3 0x9c02882b10632) (w 0x94c1be8683091e 0x1b1225ac02516e2 0x200c25cc565042e 0x92c27684b50f22)) (q (w 0x1a0c247825300f2 0xf6c028837d16e2 0x92e24f8025004e 0x74c33182ab103d) (w 0x15740938887042a 0x94c03c88790aca 0x2dc43418609091e 0x94013805106fa))) (q (q (w 0xf6c3db849f010a 0x134411a85ad0496 0x9c02884b8824f 0x94c1be8683091e) (w 0x8ba11ac02516e2 0x8d429e80030aa2 0x16b416a84f10aea 0x19ac12986c90dfa)) (q (w 0xdf43418b71091e 0xac40288025004e 0x31cc0bb80f68497 0x92a25ac2c3060e) (w 0x1a0c58a84b511ee 0x49c1be867b069a 0x12e63048530896b 0x31443780b716a5)))) (q (q (q (w 0xf6c25a880905aa 0x5da29cc37d0562 0xc2c29c4177864e 0xd3440f8177108a) (w 0x2024093867b0586 0x940e983db096a 0x4bc0a289c4824f 0xb0c1a689f9015a)) (q (w 0x14435b86eb07b6 0xdf4341848f04a6 0x516012802716e2 0x2cc117809d0935) (w 0x7e446681cd12ca 0x51442283270436 0x74c40f82ab0cd6 0x2b0c51586c90dfa))) (q (q (w 0x29cc440853700f2 0x9c0e380510562 0x123c01282530c12 0x49c5b8837d0d06) (w 0x4ba0a2c3db0cf6 0x1bf40e6822f1442 0x1adc36485750dd6 0x1441588319143e)) (q (w 0x123c0128253004e 0x5de5b8837d0d06 0x7343628afb0d65 0x5dc3c888051456) (w 0xc9c10d81f9013a 0x9c0e380510562 0xaac247802504a6 0x51437380790a6e))))))) (q (q (q (q (q (q (w 0x1a0c0b480b30bd2 0x49c5b8860906fa 0x5da04ec4ed07b6 0x1bf4335859f014a) (w 0x23dc35b86c90dbe 0x13b404e8c7305aa 0x94c01380510562 0xdf4341848f004a)) (q (w 0x5a42f48537028a 0x24bc0bb409d96e2 0x2961be88010632 0x2942b4890f1009) (w 0x5a42f4809d0b96 0x49c3418b71004a 0x27629b814506fa 0xc64497896502ed))) (q (q (w 0x1a0c12784ed1006 0x8d2052c37d0cf6 0x27405288db0f5e 0x2761be8127028a) (w 0x1bf427384e50d69 0x9c4b2822f0cd6 0x1b455a40a584a6 0x2b429e8575025e)) (q (w 0xed46848911036a 0x92c33580f7017e 0xb0c2d681a7162a 0x1bac4a3809d0562) (w 0x123c12980510d6e 0x9c5b8837d0d06 0x25940ca40b3804a 0x1b400187af11b6)))) (q (q (q (w 0x5c409440018002 0x8bc056812f00de 0x1adc37582b112ca 0x14401386c90dfa) (w 0x94c1be8683091e 0x4ba001c02516e2 0x6d41ae8363077e 0x411a8003000a)) (q (w 0x1bac37e80b30cd6 0x14415886b70d92 0x123c0128253004e 0x65b8837d0d06) (w 0x41427787af0149 0x3dc1da81b50556 0x23dc58a835f167e 0x1a0c000856f0296))) (q (q (w 0xdf415882c316e2 0x26ca000c09d004a 0xd7c18381a7076a 0x15bc0a588f71102) (w 0xac4161834d028e 0x1b61ed837d0cf6 0xb5433584f100a5 0xac41dd81d3063a)) (q (w 0x1adc38486df0202 0x14404e800100da 0xdf4341848f04a6 0x14e012802716e2) (w 0xac410b80030cd5 0x14436283db0f6e 0x123c0128253004e 0x6d45b8837d0d06))))) (q (q (q (q (w 0x1a0c03680531a12 0x404e802506fa 0x6d429e800280a7 0x1a0c0128d091222) (w 0x140fb406d86fa 0xefc3d182350006 0x1adc375866b00da 0x94c01380510562)) (q (w 0xdf4341848f004a 0x292037c05316e2 0x52c59f81b50f46 0x2dc401282b100de) (w 0x14e1be80530d06 0x31e41da80cb1019 0x22141af831910ce 0x1a0c590814b11ee))) (q (q (w 0x223c1be82b10586 0x1be067805307b6 0x173204ec5211675 0x3144398521134a) (w 0x179430487d1101a 0x71c05b82ab0a62 0x94029837d05aa 0xb2052c2b1019e)) (q (w 0x203406585b30bca 0xb0c052831918f2 0x14c15583db111e 0x6d413b40a5819e) (w 0x19ac0368003000a 0x94c24786b70dd6 0x221446d8b710d06 0x9c028837d0562)))) (q (q (q (w 0x1bc0678053004a 0xc05288668007 0x208a001c0cf00a6 0x14c4478003162a) (w 0x1682001c3db019e 0x4f4424400595ee 0x2034442866f02ba 0x11bc04040258a66)) (q (w 0x149c01240518a9a 0x941398866804b 0xdac43340258326 0x1a2012c193004a) (w 0x148447d405391f6 0x296197891480df 0x198a056c3310e55 0x128c2d840b3842a))) (q (q (w 0x224462485d6817f 0x49e0b4867e820b 0x234047831b0219 0x1f8c22287f28253) (w 0x24c2f0826f0cda 0x1f3a097c7d7011e 0x19bc3e189d50a56 0x1f5c09787cb0ec6)) (q (w 0x8340f687ce825f 0x51633887ce827b 0x24404686710279 0x4f41888144827b) (w 0x4f63f9812f0fd6 0x175a0a2c2050fd1 0x234047810b0a2a 0x1f5a085c13d0d2e)))))) (q (q (q (q (q (w 0x1f8c08587c301be 0x4f434b85770d82 0xca44dd83048217 0x7941da86950fae) (w 0x42c2ea81ed0f9e 0x244046813d041a 0x15fc06f87e28217 0x42c34d85770fae)) (q (w 0xc7c173410b827a 0x71c09480b7028a 0x8340f687cf15a6 0x244046812f0fd6) (w 0x2463eb810b0f86 0xc6c3e184430fad 0x24609787eb0122 0x24c04884450fc5))) (q (q (w 0x1f1a048c13d011e 0x1f1c2f28091023e 0x14fc34d410b8122 0x1e43ef89e506be) (w 0x1fcc3e9802d0562 0xed41e485b306ee 0xaac280872b06d2 0x1f5c33a80910f8e)) (q (w 0xb6183810b0f96 0xc940d288fd07f1 0xfda03cc2ab0742 0x42e04887c70c56) (w 0x135c1bb8bd90cc5 0x1a641da85490802 0x1e43f782ab0216 0x2443e386710fe6)))) (q (q (q (w 0x8541ab8680823f 0x245c200819f06ee 0xaac34c8697076a 0x1fcc3f7811f0253) (w 0x2443e3867100f2 0x1f2c03cc7d70216 0xc1c01687c30632 0x70c1f385c4805b)) (q (w 0x239c2e2410b89ae 0x135c08587f3023f 0x140405683b51802 0x1f0c3eb81a70556) (w 0x1f3c18683130f96 0xc1c04887c7005a 0x24402087c6805b 0x10241e98c12825f))) (q (q (w 0xaac49283a11246 0x5160168d24827b 0x1f9c2da857700a1 0x15a43ef87db17f2) (w 0x23c04981450ab6 0x1f3c09e87ef0fc6 0xb409787c30626 0x14604887c7060e)) (q (w 0x1fcc2bf802d1991 0x1f3c01687e30ce2 0xb602887cb061a 0x129c338857f0fe5) (w 0xb601687d680a3 0x2443e3832100f1 0x15e42bf834a80f3 0x1e402887e2825f))))) (q (q (q (q (w 0x1824059816880f3 0x67c34084d7027b 0x100420383771792 0x1f1c00087d30556) (w 0x1f2c31387ef0122 0x2443e3832700f2 0x24429887c68003 0x23f41d18a42828b)) (q (w 0xc9c15581450c4a 0xc3f780910f8e 0x1e43e583c90fa6 0x1fcc02887e30002) (w 0x4bc25340018ce2 0x600087d680a3 0x23c280895d0f85 0xb404887c7011a))) (q (q (w 0xb63eb80010f9e 0x1f8a03cc13500d1 0x1f32016c02d00a2 0x19d433940518676) (w 0x1f5c1e78001011b 0x18744ff402d805a 0x1f2c31587e70102 0x1fbc03688a31666)) (q (w 0x1f5c15586270cd6 0xeec2f282b7009e 0x2443e380010f9e 0x15a431387ee809f) (w 0x18ac1fb87e315d6 0x1f3c04887c71146 0x1f4c02787db0002 0x1f3a027c7d7005a)))) (q (q (q (w 0x1f4c271800112be 0x6016804f0696 0x352016c2ab00a1 0x27b41f383f70c86) (w 0x16fa027c5e509b2 0x16d2028c4d1147e 0x1f5a036c7e3025e 0x1fac04887c704e6)) (q (w 0x43f5852d0002 0x6047809300da 0x20fa036c5711519 0x23e3fd883d0942) (w 0xde2048c5e51781 0x24e04180850236 0x4ec098846d00d1 0x20ba06ac2430476))) (q (q (w 0x2e54427411b87d2 0x2d2097c84d10ae 0x25f434d4135826e 0x182c23141379312) (w 0x17d20a2c40f0df2 0x4245a141778572 0x13645dc828d02be 0x4260ae83450a46)) (q (w 0x64e33c84490cc9 0x30020cac2d10d05 0x14a406d89d90406 0x15a4221881a836b) (w 0xddc40b868303ef 0x6d402083a11042 0x2e4c1fc88208407 0x24e2106c819102e))))))))) (q (q (q (q (q (q (q (q (w 0x189c40d8821006e 0x97c10688b1015a 0xb8c49b81e10516 0x80c0da88170662) (w 0xb9406680b70082 0x2062101c2030662 0x440b87590612 0x7de0fb8816841b)) (q (w 0xb8459a895f1025 0x8340fb867f02d2 0x6d402088110202 0x189c41041f78406) (w 0x37a0fbc04103ee 0x1a0a101c1a70a12 0x211c2218377067e 0x2f1c0fb83110742))) (q (q (w 0x2dc68c84f8841b 0xc4441e833f05ca 0xcc410689d90c4e 0x77a0fbc1f70886) (w 0x20fc05e8849068e 0x20f43b081010612 0x211c4ec80011082 0x211c34183770c4e)) (q (w 0x2f1c19f420d8c4e 0x8362218627041a 0x214210bc5bb1231 0x1e427884d000e) (w 0xe407489d3087d 0x92e1c5847a846b 0x112a101c3310405 0x4be127812f0d06)))) (q (q (q (w 0x6c00c80cd180d 0x1b3c200819b0552 0xe2c47283cf0496 0x28200cc0bd0662) (w 0x16c443588750eea 0x1aa42bb80070896 0x66c15180150c86 0x93c20184010322)) (q (w 0x40405e812f06ee 0x13e4541401b8002 0x1b6433b80c90b62 0x286000803913c6) (w 0x15602a814f017d 0x7cc4f187270142 0xbe40cb820f01de 0x127c14f82b714ea))) (q (q (w 0x1a050c0390002 0x28442788510af2 0xed41eb83d9002a 0x93c00c812f0036) (w 0xcc408082c30406 0x2340da80bd0082 0x1e48481f7041a 0x6e30384bd0789)) (q (w 0x2052046ccc310a9 0x16aa050c82911a2 0xccc5e640bf898a 0x20fc41e855f053e) (w 0x19bc41d866f02ba 0x3d43b1811681df 0x23e0ae808f025f 0x2b0c34d80e9042d))))) (q (q (q (q (w 0x2094570808f1082 0x162441e829f01de 0x19b4012815d107e 0x23e00080390cde) (w 0x19bc1bc8c6906d9 0x4bc23040ef8cda 0x141c0af8bb8829f 0x23c29185191466)) (q (w 0x15020a7c14f0cde 0x8b41a3815f88b2 0x53c420883f0ab6 0x26bc2ff41978cde) (w 0x210441f855b032e 0x23c28c863f029e 0x149c02141978cde 0xbc34584750aa6))) (q (q (w 0x23c28c863f032e 0x71409541978cde 0x23c0f9c83b08a6 0x7de337866d029e) (w 0x7dc1a1813906e9 0x53c1a38a330656 0x23c28c866d004a 0x4d20fbc1970cde)) (q (w 0x2a74121818b01a6 0x4d40f98342826b 0x18040cb866d029e 0x14640fb85ff08ee) (w 0x209209ac66f011e 0x7ce1a1807d07b6 0xba4095845314a9 0x96c11d834303e6)))) (q (q (q (w 0x4d403483ab04b2 0x18042ff846f08ee 0x19b4012814f068e 0x7dc337808f0a32) (w 0x7ce31586c0826b 0x940a78841026a 0x297a09ac66f0cda 0x9409581c5123e)) (q (w 0xd1c41d84530cda 0x19bc0a7808f0a32 0x6141b88214838b 0x61630286071466) (w 0xddc1b7823d1075 0x20fc2ad81310d06 0x8ec0a78841026a 0x61412080150486))) (q (q (w 0x23c28c81c50686 0x297a0c2c1970cde 0x19b4012818503e6 0x53c420808f0a32) (w 0x8b42ad815f0cde 0x21041a38135107e 0x211a047c66f029e 0x23e337808f00b6)) (q (w 0x4e42d081631581 0x4d60ae83eb1856 0x2bb20a7c9e10655 0x1e0c012415f8666) (w 0x141a0b1c05b0cda 0x1a041bb8ce7000a 0x44e089885e800b 0x58c0b485270009)))))) (q (q (q (q (q (w 0xe4c332400582ba 0x6ac14d8015099e 0x4ac1a18bc90bd6 0x1415482730092) (w 0x111c03180670cda 0x162f0815d0a4e 0x504330826718a9 0x18e26784390986)) (q (w 0x50411b890118a9 0x2d24031844d0856 0x133c044820104ae 0x149c336866f010e) (w 0x140a031c5e102ba 0x4ac4258063029e 0x19b400289550ec6 0x160ae8527088e))) (q (q (w 0x53411b81dd01dd 0x30842158ceb0162 0x111c03385030a0e 0x57c002815d0a4e) (w 0x160ae8527000a 0x572031c41702b9 0x17841ad408988a6 0x2f2428385a115ee)) (q (w 0x18c044812b0686 0x57429388fb0cda 0xd0c0f9813480c7 0x9442f8113138a) (w 0x23c3368063000a 0x2d3402483e2800b 0x4bc0ae89ad19a6 0x3d42f1810880c7)))) (q (q (q (w 0x45a031c00500c6 0xd1403b83c70682 0x26b40318c210a46 0x32d203bc15d000a) (w 0x32144f485770796 0xd041478c550282 0x9741b689ad004a 0x1dc021826904ce)) (q (w 0x148c0318c2119d6 0x19bc0028345135a 0x2282002c15d0cda 0x44a340438002) (w 0x1de00086b080c7 0x162044c0010d89 0x436440598002 0xe400086b88163))) (q (q (w 0x401c89e281df 0xe400086d08213 0xe4000889c8257 0x53e01c88b2826b) (w 0x1aba0aec0390d65 0xe400541638072 0x61601c896a8017 0x65e01c80011525)) (q (w 0xb620d5c0010ae9 0x43cc41c58002 0xe455a41f38072 0x80601c8ad883ef) (w 0x109a101c0010e0d 0xe42e9420d8002 0x43bd42178002 0xe428e42378072))))) (q (q (q (q (w 0xe4558423d8002 0xe400082268497 0xe400086e8844f 0x401c862284a7) (w 0x96e0008b6684af 0x18ca12ec00116dd 0x1dda137c0390002 0x416642778072)) (q (w 0xa360008b868517 0xa3e00080390e85 0xa6e0008039163d 0x2aa20fec03903f9) (w 0xe434242b18002 0x75e00081d6859b 0xee01c80010075 0x5a16cc0011819))) (q (q (w 0xe412440178002 0x413542498002 0xe40008b6284d7 0x401c814285c3) (w 0x401c81ce8287 0xe40008b8a839f 0x44601c811085cf 0x1d601c800100e9)) (q (w 0xc76000803909a5 0xc8601c80011231 0x3ae01c800101d5 0x5da000c0010611) (w 0xc3c17e40398072 0x134034417781da 0x1eb459588188613 0x20b43b18273089e)))) (q (q (q (w 0x14047866f10ba 0xdbc1a143258a46 0xbe40b78377076a 0xabc336802505aa) (w 0x2654047416f811e 0x5be076816e85ab 0x146a16ac4e305a9 0xaec1e183c10406)) (q (w 0x7b417d82fd0572 0x203c17ec0ed061e 0x9cc16a875d0ff2 0x94047832509c6) (w 0x1ffa192c5230cda 0xc94414828902de 0x148c28380b715ee 0x2820b7c66f011e))) (q (q (w 0x2dc0b780f50ec6 0x28604785230a0e 0x3d62f183370909 0x3d4291815f022d) (w 0x42403140a18142 0x57e34c802481eb 0x178426c812f0325 0x14b4336815f0c56)) (q (w 0x45c19b867882bf 0x1ffa08bc52d0bc2 0x45c414893f025e 0x25441c441178952) (w 0x57c1818117053e 0x14047866d0cde 0x45e050885b0142 0x150c2a089c504d5))))))) (q (q (q (q (q (q (w 0x57e2868116825f 0x12b449f87630fed 0x141b5880f1042 0x5be0af81170142) (w 0x205c02283b90685 0x45c050816f1056 0x8141ca415f82be 0x57e08b876302be)) (q (w 0x19bc51a89090b6d 0x57c00280a1053e 0x162434e40a1822e 0x1d8c01887f8822f) (w 0x57e050808f105e 0x140508a77076d 0x4aa0b7c55b0cda 0x2f4c3dd419382ba))) (q (q (w 0x5bc435407b80f6 0x2bb429384e30142 0x24dc300416f8666 0x2f4c304809104d7) (w 0x19b4171807b02de 0x18ac1998aed0a4e 0x2bb4293824f131e 0x284002805b0666)) (q (w 0x220c018880a80f7 0x28402d8763011e 0xc403d86968063 0x140508a77004a) (w 0x200a018c15f0cda 0x23c03dc76316be 0xc4434866d14ee 0xccc1d480a1000a)))) (q (q (q (w 0xc60028031105a 0x149c139847f1031 0x2460188005011e 0x29dc048807b10d1) (w 0x23c33680050142 0x138c107823480f7 0xb5403d40918ab6 0x270c42f40318062)) (q (w 0x1404780ed10ba 0x1ffa03dc0a10062 0x9203dc07b0062 0x19b453b808f0122) (w 0x217403d81010142 0xc442f80050062 0x16c01888650142 0xc617a851a800b))) (q (q (w 0xadc41a88e510ad 0x1ee4422405b855e 0x21e203dca79103e 0x220461a8579017a) (w 0x246046866a811f 0x77419180cd05c9 0x4cc03440a184ca 0xdbc5a4846f0fba)) (q (w 0x4cc1d9415f827e 0x20c5a4836f07de 0x55c0d54133827e 0x9960a684b682df) (w 0x4d2139c1db0149 0x1f428342898df2 0xbd60ed8c8885ab 0x24ca144c28908c5))))) (q (q (q (q (w 0x19a40184325831a 0x4ac37a81f48063 0x135c0e480148653 0x14d20e4c66309a2) (w 0x110c42e426184c2 0x43c0c081208657 0x115a087ca710316 0x8820c0c42f099a)) (q (w 0x6f20c5c21f04be 0x10ac0c581f9007e 0xcb40c080690136 0x3e40b0403f8096) (w 0x7ec0c580528137 0x12c196803f002a 0x5ec0c181208303 0x3fe19d80fe82f7))) (q (q (w 0xad42e8800b1a41 0x36407f400b8566 0x3fe1988a0c81b3 0x7fa0c1cb010405) (w 0x16c335418b837e 0x129408489f680b7 0x1a7c2c78134837b 0x19ac15f835902c6)) (q (w 0x117422f82290456 0xc820ffc5ef0be2 0x3a44d8854302e2 0x482110c57b0d36) (w 0x132a090c19d01f2 0x574390419d8482 0x7e2b6801e8453 0x135c26885b30a91)))) (q (q (q (w 0xf9c5d7422b863e 0x2de2196c4d91952 0xcce401884f0626 0x1a5c31b81c50d35) (w 0xf24201433795ce 0xcee0d383230716 0x10f40348469098d 0x28cc10a865d155e)) (q (w 0x53c1c18062867f 0x266c05c82db0566 0x97205cc319018a 0x19fc34181850912) (w 0x1c3a0c2c9d30b5e 0xd06423826384c6 0x20ea1a2c8410ec2 0x9f4194434b9532))) (q (q (w 0xd2c1a243298bba 0xd1629080bd107e 0x1fd2054c0a90e1d 0xd2e33583a71762) (w 0x156c2a0845b0151 0xd1c116876106af 0xd1e42080bd107e 0x8b41a3834b108d)) (q (w 0xd142908843017a 0x8d63e08234845b 0xd163e08abd0641 0x141c21780d300d1) (w 0x17b407a40d38a06 0x3314064434791e6 0xff417540c989f6 0xbb41b2434b87f6)))))) (q (q (q (q (q (w 0xd6e0a9828c86b3 0x1ce03982b905ed 0x93c34182d11285 0x1caa168c8690cf6) (w 0xc42742f78556 0x200c06583c906bf 0x2064186883f0632 0x1443c885d062e)) (q (w 0xb3c34040cb85a2 0x66c04d42cf8b9e 0x14a42f281808137 0x66e0ea828a8303) (w 0x14a406c809b0301 0x32c41f885d0137 0xc3418c88191006 0x1443c882d062e))) (q (q (w 0x366570831c8197 0x2c8457381819442 0xa2e43a877103ab 0xf241b78a0b0881) (w 0x21f4145884f0716 0xc4c42e883f0ce2 0x1443c8bc71006 0x2b2c279428b8196)) (q (w 0xb4627b84ff016e 0x1f040de8d170639 0x19c443e8a3b15c2 0x1044018313107e) (w 0x93c06587710d06 0x1414588790cf6 0x19fc30a861710ea 0xa2c33d824f10ba)))) (q (q (q (w 0x288407481968517 0x21f453b89d315ce 0x213c600847d0ce2 0x21d43b884df13b2) (w 0x2eca1b4c85d1006 0x2c8403181fd053e 0x185430b8771109e 0x2b24168867f0846)) (q (w 0xc1c33d824f10ea 0xc4441f836910d2 0x1443c88190636 0x77a168c0cb0516) (w 0xb4400c887d14ee 0x217441f836910d2 0x206418d83111006 0x1443c88750516))) (q (q (w 0xdfc340428b8196 0xa2c195880285a3 0x4a631581288657 0xa2c065830707ee) (w 0x19c41b5c87d1032 0x1443c832b0636 0x42c1b5432b90ba 0x20640d388e11802)) (q (w 0xc4c188885d1006 0x1443c832b107e 0x32e14580cb060e 0x149459c8c0113b1) (w 0x1341cc410b834e 0x20415584010b66 0xa2e47482d4809b 0xa2c0fc80fb0609))))) (q (q (q (q (w 0x16fc0cf804d07e6 0x204115810b1672 0x1a04516816e809b 0x1bc600432b8cfe) (w 0x140c249860480df 0x2fe443b80670612 0xc7c535828b0382 0x148404c43098a42)) (q (w 0xb8c1848c5f00fa 0x1be18f806f1786 0x5f4041818b0609 0xc7c2d983ff05ae) (w 0x5f421c8a0482fb 0x7844b6825f10ee 0x10ac0e3806f0202 0xcda0c5c2df00fa))) (q (q (w 0x213c590830994ee 0x21f443a8771141e 0x21f44b688771226 0x62c62f847d0ce2) (w 0x71c037887505be 0x3004217850a8317 0x21f20c5c18b1786 0x11f43b886710612)) (q (w 0x24544278b2118a6 0x1bc0c58875063e 0x93a037c06f06d2 0x62e037867b0886) (w 0x62c27c80b71785 0x62c4c7806f10d2 0x61205bc06f053e 0x19ec3b88875049e)))) (q (q (q (w 0x1419988788317 0xcce484887a8613 0xbf219bc1a51465 0xaac40c8771119e) (w 0x32c17680071006 0xbf600288790666 0x198a1b4c61500ed 0x300434084d70c12)) (q (w 0x1cec146436b86ee 0xb0c3b885cf04a2 0x156443b437182ae 0x19fc1b8868086eb) (w 0xc241a686630c12 0x1364199836b015a 0x8541ba42fd85fa 0x4a619781288613))) (q (q (w 0xdc6155832f0801 0xc240cf85f70b89 0xdc440c86970aee 0xed4451884f0716) (w 0xbf617e862b0d32 0xa7c5f68425068d 0xd4c68a88690ee2 0x1bc05b88031032)) (q (w 0x2de19982fd107e 0x6945998a3310ed 0xdac1b888e1076a 0x2dc15581290cc6) (w 0xccc17e883f0456 0x2dc027887c816f 0xf5c15185bc8253 0x135c00a8c01092e)))))))) (q (q (q (q (q (q (w 0x29d442742fd89a2 0x2852184c3b5079e 0x2b41bac8030f5a 0xf9c32282a306d6) (w 0x7b418482070aee 0x19c441f81291032 0xccc06580b710fa 0x2de1ba883e815b)) (q (w 0xab42bb83e714fd 0x213a094c285076a 0x273c1e6887b162a 0x196c32c8819002a) (w 0x2b441682ab09a2 0x4a4142800510f2 0x20b4067887a8253 0x192c3464207815a))) (q (q (w 0x81c26888ed0cca 0xf5c1f3884f002a 0x81e09483cf07b2 0xe8a11cc3cb0471) (w 0x47a142c68d09ae 0x21f434683b507e6 0x1eb208fc285040e 0x20fc2e289d1034e)) (q (w 0x31c34d83c90aee 0x2b441686630c12 0x47c43d8129076a 0x1443c820710fa) (w 0x134411c835e818f 0x20b408f887b018e 0x12640f140c7815a 0x11a45868078823f)))) (q (q (q (w 0x90411d80d5002a 0xaac571881880f3 0x213c26b86250cc6 0x20b41bb83910746) (w 0x3560028879015a 0x101415589a31031 0x1a3c30488fd034a 0x35406380ad105a)) (q (w 0x174427a81aa81ab 0x74c39682db145e 0x2c544278bc908fa 0x198c15588190d06) (w 0x2b441685ad0ee2 0x21ec065800510f2 0x9fa094c37701aa 0xddc094860901aa))) (q (q (w 0x135c5e4835e8253 0x21ec056882d0252 0xcdc331412981aa 0x297a091c2a30246) (w 0x54557806908d2 0x13640d2819f1466 0x81e03c85fe83c7 0xdb40f6883f1832)) (q (w 0xa5c104894b141e 0x21dc09181e3080a 0x74c0018a53109e 0x20b426c83f71032) (w 0x21ec06580c7015a 0x305a063c12901aa 0x73c05c40d5946e 0x1e1c2b8857301ce))))) (q (q (q (q (w 0x1dc414f84111286 0x20b418b80c70c56 0x1443c8869015a 0x200c056882d0b06) (w 0x2ebc0cf80be8173 0x31c05c832d013a 0x189c43d85311032 0x26bc05cc4d90852)) (q (w 0x6342628014817f 0x69420285c50526 0x193c31288fd0746 0x247c06341238c9a) (w 0x21f432283e68253 0x4a606385770252 0x17340b782c916d1 0x1a042e782190f8a))) (q (q (w 0x4a414a8a3310ee 0x1934091887b017e 0x16b43b880b90c12 0x2b606380ad105a) (w 0x2e655f86a110f9 0x34a05fc09905a9 0x2b442e40998132 0x31e14084fa815b)) (q (w 0x200c41f85c71031 0x2174198831f065e 0x2dc41bb882d05c6 0x1824427887b0d02) (w 0x48e54c885c81a7 0x19742f287a11031 0x12f423c82b7023e 0x34c33885ff107e)))) (q (q (q (w 0x21ec065884f0b46 0x6c0e08123015a 0x6e05c801d14de 0x26c405ccae70639) (w 0x4a6313885c81a7 0x1c6200dc01b199d 0x63643e80ad14ee 0x2b9c5108b210639)) (q (w 0x21f44d8818d109e 0x1dc4094887b0036 0x2e200dc0ad10ea 0x2b411840b99642) (w 0x6c1da887d0253 0x6c1e7885c831b 0x76c02f41cf831a 0xe6c17c88190f5a))) (q (q (w 0x20b4338883f056e 0xed40e7884f019e 0x1443c818d0036 0x6e091887b0196) (w 0x2efa02fc61305a1 0x17c01d40cf8c26 0x264201dc20f1642 0x137c1728869049e)) (q (w 0xe2c33d80ad0662 0xadc166803a8247 0x6cc590805f00c6 0x20fc15b8afb05f6) (w 0x3fc1468c510f5a 0x93c2b78377038e 0x25944b680cf003e 0xe9c43d80cb024e)))))) (q (q (q (q (w 0x17a416188750ee2 0xb5c36b401f815a 0xc841c5812302ce 0x1bc2b6829b109e) (w 0x62c0c280e9076a 0x21f453b812915c2 0x2b443a877106b2 0xbb41d3887b0586)) (q (w 0x1dc405c403b863e 0xe9c43d80ad10ea 0x2a840988a5e80bf 0x2ddc452824100f2) (w 0x7c43b8239141e 0xcbc0f0406f8716 0x2e61c582e905ca 0x17e51189b100bd))) (q (q (w 0x22dc519811f0489 0x18f41cf8c01073a 0x7b41b88818819f 0x1eb445d82fb076a) (w 0x6c06789d91006 0x21ec065801f10ee 0x20fc42782b7074e 0x213c15b82250076)) (q (w 0x21f2067c03b107e 0x21d442780cf00be 0x17e01d883f015a 0x1c2c3938055070d) (w 0xf045f5405584aa 0x24e402a8682819f 0x2b443a8869049e 0xfd4172405590f6)))) (q (q (w 0x11cc03c807d114a 0xe2c2ff86010966 0x28cc06e80b880f3 0x17c03783eb00f2) (w 0x1be00f88770036 0x58c01c81ed01c9 0x4ec36b840b1032 0x265c11c88a51416)) (q (w 0x1bc315863f042a 0x15400d84df1006 0x33c08481350256 0x1dc443e8a231362) (w 0x21dc16180ad10ea 0x32c01d883f003e 0xe2c1a683a710f6 0x3980be)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,562999986904825860),(1,8389091381),(2,249),(3,869294795788591225),(5,25390246414273132408111108),(6,140201558548671),(7,69825095778335),(8,68725584134173),(9,3579091739247865643085),(10,13825851550),(11,2515288684753101992690611342573572),(12,9408708775136439107737),(13,1058465773495017562),(15,981890833786429530),(16,50033483571225),(17,17716936713),(18,17047691390),(21,6510305350),(22,106114214838425),(23,129758144454863),(24,4698071091),(25,68726724927533),(26,17717067785),(27,1135035760232996921),(28,1144034165073027162),(29,981890833921253466),(30,118761551470749),(31,574469468081920958668419072153),(32,106115020169369),(33,23576488700422420563116036),(34,954869236425367636),(35,1459212463857246274),(36,11275534473),(38,557138307531862584975743688873),(39,140202833617065),(40,1044958823105290416),(41,118761551397020),(43,1058448728917385385),(44,1842014031989407748),(45,77078319028725158301548599),(46,14497259628),(47,981890834122580058),(48,10403119255),(49,1747438439814627332),(52,13691617436),(53,68725181423645),(54,68725181661261),(55,8781632080915455189082),(56,5704925261),(57,486422848375021603),(58,2576101250941131395784070798860322),(59,1769956437951479812),(61,1116992775226982457),(62,959373385405841557),(63,6107390007),(64,959378883769442473),(68,1783467236833591300),(69,252231819259592726),(70,1116994974384062515),(71,136354475212895),(72,1116994974384062546),(73,9371810783939551117471),(74,113261375971486),(75,113262516822174),(76,118761551397026),(77,959372835784302745),(78,15101239456),(79,101167217778845),(80,7158160958848528326809),(82,869297544567791780),(83,71335294236807156456661140),(84,563003285842788356),(86,15101280346),(87,7121271975399778410646),(88,1823999633479925764),(89,1062978718635786398),(90,873787398487720084),(91,65893172468438946745352230),(92,7121285485099551572116),(94,2089179),(95,118761551470754),(96,53331615997977),(99,382851052867067955),(100,83419017869234500008083474),(101,119855156772921),(102,873797844385079445),(103,8523276335),(104,873797844385112213),(105,38388006895664505146277892),(106,9335115474519050428576),(107,1071986469458518211),(108,4686035968866916728836),(111,123709957873817),(112,116558635663509),(116,8523595823),(117,23576488659887274802208772),(119,224855362748446),(120,50033483767839),(121,140204644991030),(122,23576857594774246886965252),(123,810740300024061992),(125,89620802109591),(126,100066162573463),(130,1144052859521695814),(132,213860246470686),(133,1013427027100213401),(135,70125962683414990520787080),(136,118780098043404113621958660),(137,15033958495),(139,105011884179547),(140,102266125508775),(141,123157382684724),(142,123708347064473),(144,68010047175525681025196168),(147,15704498268),(149,217708537167902),(150,140201692618921),(151,2576175533086734860636023616339972),(153,5111709495892877889917420393717910),(154,215509513912350),(155,572008835427483703),(158,936845490120532077),(160,986394983572717723),(161,314460346467178011643493990404),(162,118781573954090989240541253),(166,112162871140533),(167,1751936541212688388),(172,1058448727709327517),(174,1787965338231652356),(175,71032472490598939309105302),(176,7969817691493806317718),(177,1769950939722170372),(178,554655173086694864564186710164),(180,15704498285),(181,8523096095),(182,819754099502792756),(183,237712598388891330330898038788),(187,279253416218509337),(189,7969822189595540005000),(190,37222562536257678115416183782436544664),(192,38388006895664506085801988),(193,32341385360066470396182532),(194,38388006895683750760710148),(195,122608030015637),(201,23576488659887275137712132),(202,563000534781829141),(203,21104029974469334850386011432547450884),(204,1297089475482230814),(205,4612172460518088810533),(206,1058448728514576447),(208,15101313184),(212,864779649745649816),(213,237712598388891330329757057028),(214,1117021358972141679),(215,105565599989842),(218,117110941851801),(221,10994736877532027912235),(222,572001687997628446),(225,1148524020201021600),(226,314460346836157933512206548996),(228,71939794143689258384621742),(232,9298212978621949124668),(234,572025878662832132),(235,23576045938027306682605586),(236,69826370805815),(239,572025878663118933),(240,94569275629730),(243,69825095720985),(249,1765480878152605755),(250,10846928735012546469922),(251,1751946989861617668),(254,14351949731602201067524),(255,314470019423504647241356238852),(256,1769961388371099652),(257,2619644842743326457860),(259,71939794188721955049586843),(261,11215872622586547699720),(262,1765463285496799278),(263,53331817324575),(265,1008908583326974034),(266,16040943774),(267,3984839029779578716178),(268,1024077),(270,9371765728147974070329),(272,38386973855495974950486070),(274,14631469106),(275,2231332483792403465731962671947780),(276,1490727762825199620),(277,1013424828076974261),(278,1148537216286769206),(279,737844302162181460226912567322),(281,116561118970038),(282,4686035998008270356504),(283,2804202359321729925138),(284,113262651236539),(286,4685896371572857577476),(287,869298094726267039),(291,1053937981793280162),(292,4612167956369712259076),(293,1787979085415464964),(294,562984042241605677),(297,1906771832616264286537480967405586),(299,69825498669141),(301,25692736177638115870228484),(302,32946032764349315459284996),(304,9408911463510902816955),(305,68725987041284),(306,918837140468916378),(309,1071986469458215077),(310,864783497633407033),(311,1751970081485447198),(312,571987942156083236),(313,869297544567791779),(314,104466154496027),(315,1967626487858455277388811162820612),(318,573487),(321,1135023667215573083),(323,14228111410),(324,32039412254177979615526942),(325,972894631259185314),(326,22971841336692315527544836),(327,486435492557193234),(328,61662338072320388378099860),(330,1013431975909269661),(332,1062978715951358114),(334,8523309103),(335,14631469139),(336,1135035763588440154),(338,1144052859521712237),(344,37480722275684917994291204),(352,105563922063512),(357,414377899056341043),(358,213860581916676),(359,68726724960309),(361,1058449279075770522),(363,8264970106869923430552),(364,188182603630526434778720468996),(366,6862873376651932524582),(368,25692219515670119061798916),(371,486439342995578908),(375,1013409433303359641),(376,45084205047847),(377,918840439607877786),(378,824258248953847956),(379,8301904131263823159449),(382,9408852902419948282014),(384,959370087005331609),(385,1144019870952112191),(398,38388006810087865889030148),(400,2877975834164675854366),(402,122608902725799),(404,2878007357162104569886),(405,37782916792072130861301764),(412,14228111443),(413,8301904130714000335001),(414,123159530176595),(415,581898921853941131646629822620),(416,9297978721614216740868),(417,16711630906),(418,38386973855480580177051694),(419,2576175530366282628938758151700484),(421,7121258461302227214484),(425,8388976681),(426,140202363011126),(427,37782879903089782562635780),(429,22971841336692315527487492),(431,981886981737496629),(434,17113497654),(435,7822239208911122407465),(436,14499703851815465615364),(440,869299194305093801),(459,50583239548948),(465,139101912703165),(467,2072757),(470,9372081013107238641757),(471,8634085149369223168093),(472,1058448729051619482),(478,122609372487854),(490,118760410169394),(495,1013428676703322248),(496,8302007727800557551752),(498,129758144356522),(499,140202833862830),(501,130857655820461),(504,1116998272919437369),(507,130856984780969),(520,901187),(522,819754098429468729),(524,6693457639697236299200673411006531),(525,6107160601),(526,119860593516741),(530,8389304349),(536,869295895434616992),(541,13826056386),(545,15101075609),(562,817072465783354040429769687107),(576,817072465930968527615249891354),(577,959367338091905177),(579,53332622811168),(581,68726725189715),(584,8523522127),(586,9372081019710080008285),(597,68725584076829),(600,8523472958),(603,103366643802266),(604,123708011520109),(607,46733002711075),(618,15101239391),(623,959372836052836505),(624,4563836963),(631,8301904132363267735705),(640,1013416031782510745),(642,117111142949012),(647,563009330606399525),(655,69824491864095),(664,129757473153193),(666,1148548761964232878),(676,8301953673608906080437),(677,918840439003750548),(684,69826169462825),(707,745551),(710,8523571279),(715,14698537159),(722,7158151941202839290006),(723,4611938249145994944537),(724,1135026965750489181),(729,113262651236535),(733,8523497503),(736,8302034751047790207129),(749,8523702310),(755,8670888555083097137327),(758,8389304397),(766,6862999526923884249145),(774,7969853728537095381128),(787,2072769),(810,9408839390521487474870),(851,1144028117624897718),(853,959370086870974617),(861,26038566921),(863,3252489),(869,837759151493054619),(873,8634031089683906158676),(875,7121298999747328417952),(878,3252501),(880,68725181472797),(889,3252517),(890,3252519),(891,3219755),(892,3219787),(902,9298212978621948969053),(903,68726725288027),(906,15052980064993130676256),(907,3252549),(910,3187019),(917,8301904131263823216793),(918,8389042221),(919,846777347407716521),(924,3187055),(925,761933),(930,116560312819764),(933,8560262142083779076249),(936,7121298996997744017558),(939,8523571262),(959,8523571222),(966,7248125993),(967,112162871017627),(974,373837805493084198),(984,7969952820925654655112),(990,1144042960293060660),(992,69825498677279),(994,7181082669),(996,131405465313438),(1014,113261375897751),(1016,1044935730609332377),(1018,102266796671027),(1097,12396648918378955243552),(1101,129756332286127),(1105,69826370822199),(1106,869299194237984922),(1109,1351788),(1118,7248453699),(1122,16980222155),(1123,1076469725167837367),(1124,68726859587658),(1125,8523702342),(1126,1135043461243666541),(1130,671823),(1131,98959805005829),(1132,5),(1133,68725987041340),(1136,869298094323605664),(1137,69825498669118),(1138,1148524020402397338),(1139,14966317118),(1141,9298113875236864622660),(1143,696325),(1146,8523620414),(1148,9371950397727291392174),(1150,16980484252),(1151,14966317166),(1154,1736709),(1158,100063678734341),(1161,12818833505),(1166,69825498406967),(1169,869299194305118377),(1178,8389484636),(1179,11476992165),(1185,6174711828),(1186,30789480030244),(1191,8670983147168147562657),(1196,99740438883837766401540138),(1199,5503410231),(1201,696370),(1204,2072685),(1206,8389484580),(1207,68724644552745),(1211,8523702366),(1212,8523702369),(1213,69825498619926),(1216,140201558532283),(1217,6174711876),(1219,51682549882905),(1220,6308929558),(1221,34088551882777),(1225,5503377443),(1226,5503377461),(1227,7382425635),(1228,7382425641),(1232,1008911878036750421),(1233,7248191529),(1240,8523620431),(1242,828761847171620956),(1243,105015575634082),(1244,51683153862681),(1245,10134208582),(1247,1613932),(1248,1135006073419169900),(1251,45084070862875),(1253,745522),(1254,6107357237),(1257,68725987065885),(1263,139104127262869),(1266,5503410229),(1267,103915929772194),(1272,283757564930498568),(1273,8523276319),(1276,571990141984759834),(1283,12684599404),(1284,8523571270),(1285,123156108107928),(1287,1058450378654703779),(1289,6789163015433339715732),(1292,139104060186811),(1294,562980743304069149),(1296,69825498406943),(1297,69825498374175),(1298,499930348655099951),(1301,68725986730013),(1303,562980743303954461),(1304,1058450378654703789),(1305,15906726044),(1309,1040431),(1310,1044958821897019545),(1314,1144052852273807452),(1316,8560118012050081652872),(1317,8389484612),(1318,10773146265616138952741),(1324,14966907074),(1327,130857655943324),(1328,1071985916481134748),(1332,819747501359702073),(1333,959372835851509917),(1335,1071985916682657955),(1337,9150593986731625611357),(1341,864790095776915513),(1351,53332018872397),(1355,30789882757165),(1356,16980467905),(1357,17114333238),(1361,6107455538),(1363,69825297080351),(1365,1053941277374930996),(1372,14966841471),(1373,544967994061987881),(1377,563003285439995957),(1383,50583239565331),(1387,864779649745617045),(1390,12080611380),(1392,1040463),(1393,544968544220520489),(1395,8389091373),(1404,130857723322443),(1406,869299193499590805),(1407,69822948245559),(1412,6308929606),(1413,554662426678488026637833257096),(1420,7382310947),(1422,8523726939),(1424,68725986779165),(1425,105565330751547),(1427,1486237360290619461),(1431,5503361059),(1433,8523702334),(1435,1116998272918429749),(1441,8302007725050905723032),(1442,15101239492),(1445,8707921659766498492578),(1452,959370087072440473),(1453,414377900465627165),(1455,51682751209497),(1456,68725986992188),(1464,68726724976693),(1465,8389402701),(1467,869299194237984938),(1476,265743168031735830),(1479,116560783286356),(1481,68725584338964),(1482,68725584339004),(1483,5704704019),(1495,15101313237),(1496,2072763),(1497,5503410211),(1502,614082641869839596455638401188),(1505,869298094457921684),(1506,1044953874766086280),(1507,14295670937),(1508,112163139592379),(1513,68726725238869),(1515,6044420522707795552963828151255075),(1517,68726725238861),(1519,14646948997100780822546),(1522,2072811),(1524,1135006073419169829),(1526,69824491544601),(1527,846777897163497635),(1529,70124486750212318741995656),(1531,101167217344573),(1532,101167217483883),(1533,864791194214801465),(1536,112163139592373),(1538,918840439003775129),(1539,56826302738952798155849876),(1541,1024045),(1548,869298094726373530),(1555,1135019818724311220),(1560,8781713142960707084444),(1561,864791195288543289),(1563,9371954912317672497220),(1564,1144052858850607199),(1565,1053934680305164328),(1572,1135035757481656431),(1575,116560715472954),(1576,869298094457921700),(1577,918840439138066596),(1581,409619),(1583,64382827035356422594650261),(1587,954862088324022309),(1589,918840439003709588),(1594,8781713152307831185584),(1596,9371765743541136859193),(1600,9298212955529252167804),(1606,138552693194835),(1619,954852741670437013),(1620,1148547661311778991),(1626,128655746392158),(1631,123709555220639),(1632,9371900852631214473310),(1635,67706967197418980776419483),(1639,140203504943294),(1640,954863187835650087),(1644,1008908579635978298),(1649,123709353795737),(1666,918840439406518426),(1667,810731503931039785),(1670,7822239241349198676025),(1674,8523210793),(1677,869298094726373546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2449439 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x642bb89871005 0x1bc1b88ccf053e 0x21dc01c863d079e 0xe2c01d883f003e) (w 0xb2c341401f80be 0xe427682248073 0x21d400f882d0ad2 0xabc1aa4039815a)) (q (w 0xee00f882d0cd6 0x21a400d85290131 0x6e31e83eb0072 0x10c16686bb13e1) (w 0x262c06081ed03e2 0x21d43b88803016e 0x139c27282ed015a 0x25b40cd85cc8073))) (q (q (w 0x2b433d88750542 0x20b401c801b10ee 0xec1b280cb003e 0x1444021808a8037) (w 0x139c272857d0b02 0x1dc41b2803b0036 0x32c00f882d10ea 0x9ec190401b815a)) (q (w 0x5ac39488928073 0x1cb418e80770b0a 0x21f451589b116e6 0x20b443a87710036) (w 0x20b41af80ad003e 0x189c43d401b803e 0xad40ae401b8036 0xee5d981fc803f)))) (q (q (q (w 0x22417086dd0191 0x6e00d885c80ab 0x7d40dc800912b1 0x80c15a8c5a80bf) (w 0x96012888e80df 0x217a03cc34310a9 0x45416b408b8e1e 0x2b60e082468133)) (q (w 0xb8205bc0bd0035 0x30627b84f90186 0x14bc061c3e70b7d 0x30e428b40c989b2) (w 0x39610386008197 0x17c440e89a31061 0x22e0b4808a81ff 0x23c4468a730a81))) (q (q (w 0x1405e801b09c6 0xbf43fa83d4822b 0x16743498ca918ea 0x142c143411f8546) (w 0x28cc1cf8afd0fea 0x2f4349841d023e 0x10142cd82610ce2 0x14d4667894f0546)) (q (w 0x110c1a4411f8c7a 0x20ca091c005009e 0x48a094c005139a 0x101408f8a5f073e) (w 0x14d44a782a30386 0x47e31e8671199e 0xcfa048c0050121 0x48e26885bf052a))))) (q (q (q (q (w 0x47c1ec86a5001a 0x11cc21c84c6801b 0xb0456b8159016a 0x21429780fd0352) (w 0x134432a85bf0b8a 0x3431e86710b36 0x145fd8862816b 0x6c04689ca81fb)) (q (w 0x212a08fc005017a 0x4c605e801b00fe 0x1794025852f1789 0x5662f2874a8277) (w 0x138c338800d1645 0x2c8a0aec0bd0036 0x574425416789c6 0x2d600680b51302))) (q (q (w 0x2d413081671095 0x2f400d8671001a 0x9f431d400d8c7a 0x4c60988a9a816b) (w 0x5762a189c711b5 0x4940ae805b108d 0x156c05e801b0a86 0x16e33880bd0036)) (q (w 0x16a0aec95f108d 0x2f400d815d0af2 0x2f400d84e30ce2 0x57630a825c80b7) (w 0x1c3c4e982af11b6 0x20e427185790cd6 0x6c02d876510ae 0x16e0988671017a)))) (q (q (q (w 0x4c6420807f10a1 0x2f400d867100b6 0x56c519405b801a 0x29bc47280b901ca) (w 0x39631e83eb079e 0x138c0728995105d 0x6c42f86711082 0x56e02d800d017a)) (q (w 0x243433582af0681 0x59e05e801b09c6 0x1c3c4e9815d0d05 0x20d43ae855b02bb) (w 0x394667857702ce 0x2f400d8671079e 0x3960ad805b069a 0x16a43b4811302b9))) (q (q (w 0x2f400d834d10ca 0x56c072800d00b6 0x12bc512863a80b7 0x92c0f889970bba) (w 0x18c044866b0e72 0x19fc1c283830c2a 0x20ec59b82af0d06 0x1da405e801b0d26)) (q (w 0x16a402d8671000a 0x17a40ad80e510ca 0x2be408a405b817a 0x2f9402d863d001a) (w 0x14539867e81cb 0x16c44680e50c12 0x145f2800d017a 0x16e0668a12801b)))))) (q (q (q (q (q (w 0x2d621a80b50821 0x2f601489830ed9 0x2022066c0050ce5 0x1441940e5800a) (w 0x56e002886e822b 0x21120aec0051119 0x144434167800a 0x63600288628317)) (q (w 0x207a0cdc0051101 0x145de41a9800a 0x70600288cc8367 0x23a046c0050119) (w 0x1403d408f800a 0x70e00283f080f7 0x782002c0050359 0x1a40688c6b0a96))) (q (q (w 0x17943f880c881a3 0x4fc0af85528193 0x186c017801507ba 0x5426085be805f) (w 0x12c09084d9147a 0x2c2a090c5e50fe2 0x115404284331376 0x56602585e502b2)) (q (w 0x3e4306817b031d 0x133c2da80150322 0x43c08981590992 0x1fc4025812110be) (w 0xbc430410f8bca 0x6c4f2884b12f2 0x14a442d84db04ae 0x29ec1838867021e)))) (q (q (q (w 0x1ffc07c885f0106 0x70c33881c30632 0x43e2aa801a805f 0x26240ac852910b5) (w 0x3e43f684cf0226 0x5663f8812181c6 0x6c210859708a1 0x19c443382570ba2)) (q (w 0x133c10f81c710be 0x214585852910b6 0x70c53d81590096 0x20a418c87ff060e) (w 0x2194001884a82bf 0x57c00a802f07ba 0xc1c3f88159060a 0x29ec0e183190ffe))) (q (q (w 0x9d42a141599052 0x6c2d484e30d06 0x2194001884b0266 0x4cc1ee884a8267) (w 0x217c01788650006 0x5640fc88290226 0x7ec04a8a7b0386 0xbe0ac8a7b0386)) (q (w 0x108427d82c70cd5 0x136c584843308a2 0x214585852910b6 0x1ffc0258113060e) (w 0x20a453d84cf0632 0x5640fd8121005e 0x20a418c87ff060e 0x29ec2f28a7b0386))))) (q (q (q (q (w 0x2562a6801a805f 0x9207bc0f70351 0x34340ad412198f2 0x5662fe80788267) (w 0xf820afc5e50fe1 0xcbc148417b8a42 0x9e01382d8831f 0x3aa0c8c02905c1)) (q (w 0x8fc04940eb91b2 0x51624681448127 0xfa029c52100a5 0xcbc026403f8a52) (w 0x6b633d81d0809b 0x6a0e7c46f0035 0x119c00d41d188ee 0x7d623a801a83c7))) (q (q (w 0x6a0fdc5950035 0x11ac00d41fd8b32 0x4fe09f801a840f 0x6a09cc1390035) (w 0x50400d420988e2 0x87e2a7801a8283 0x16aa00dc5530035 0x15fc0ef42258a6e)) (q (w 0x8c6219811c83bf 0x38c0b081a314bd 0x8c4465851b10c2 0xfa0b0c7ff0a5e) (w 0x58201fc52f0b82 0x179401f885b09b6 0x47425d84c309b2 0x296406488670ffe)))) (q (q (q (w 0x14bc26c8bc50872 0x1ffc2f2804b023a 0x70c53d88290632 0xc405403f805e) (w 0x326161831902b2 0x2da0acc4e306ad 0x110c3fc41619396 0x18ac35485771372)) (q (w 0x5843fa83cf1332 0x209405b804f101e 0x1054280807a82c3 0x58633881608347) (w 0x20bc3ae811b02b1 0x564313883482b3 0x58405b800d1062 0x329c17a41599052))) (q (q (w 0x8c605d819082c3 0x62a11dc4351611 0x61c00d423f92f2 0x9bc34c4187812a) (w 0x20c0568092848b 0x24e2bd81848107 0x265c57081ef00bd 0x1a240e0405f8bb6)) (q (w 0x49410f40ad8c12 0x70618580e4824b 0x7be26881fb0b89 0x91e09f81fd043d) (w 0x3da127c23906dd 0x248a12bc2c3062e 0x179411181bf136e 0x279c016804b0556))))))) (q (q (q (q (q (q (w 0x12c1558223037e 0x105418385e5005a 0x6fe0e1807b02ce 0x1a9c44d83bd01a9) (w 0xe941c888fd09ae 0x156c11a40d58746 0x7ec04a42358af6 0x252130c1f504bb)) (q (w 0x8a4593426f83c6 0x4a609481be8453 0x6fc20a81c10229 0x2fcc13382228383) (w 0x2da111c04b0bca 0xaac11142678e1e 0xc1c03d81c10386 0x9d600180788447))) (q (q (w 0x9f61e083c3032d 0x12c40b9827901e9 0x27e41ae824d0d32 0x8e43fa88270d36) (w 0x1a0c247857303de 0x35441a8681172a 0x70c0d181a7076a 0x1d740ac88370382)) (q (w 0x3d609981bf061a 0xc3407a8b61105d 0x27e20b9c133037e 0x1a6c2bb857b024a) (w 0x20d41c888270776 0x70c07a882f02e6 0x6fc1868159106e 0x1a245b0883481eb)))) (q (q (q (w 0xaac07a872b105e 0x88c0e081c3060e 0x4cc03d81bf061a 0xf0430b819681eb) (w 0x1a64511848f0ade 0x70408086810d06 0x56441b882f0eba 0x20d2092c1bf061a)) (q (w 0x228c41381251432 0x56441b82230386 0x68a092c1bf061a 0x56441b8699076a) (w 0x4940e181bf061a 0x185c2b7831c824b 0x4ce34086831446 0xed434d85770b85))) (q (q (w 0x20bc0d385250346 0x18dc31388350266 0x56441b81c10386 0x3d40df830d0eba) (w 0x73c03440f5824a 0x209c092c5ff07d6 0x185c03181470702 0x9440cb41338eba)) (q (w 0x5ce33f85cf0ade 0x5cc099862b03b1 0x28ec4d88a230212 0x189c41a82350432) (w 0x20bc3ae82230202 0x7040e182ab0e56 0x20dc07a8377060e 0x1ec0df830d02b2))))) (q (q (q (q (w 0x3d43de81d881eb 0x6fc1868159106e 0x57413a811481eb 0x5ce0fa82388267) (w 0x136c2b4819509f1 0x65e0e885fe832b 0x8e2094c0f50251 0x9d20d1cc2703de)) (q (w 0x57408a81a31792 0x4a405b850101aa 0x1ec0e082f7034e 0x1ee07a81c3060e) (w 0x274c396827d11e9 0x70408081bf16e6 0x66c090811511b2 0x70c54c815d011e))) (q (q (w 0x1ec09480b701ea 0x354002869681ab 0x23c09480b70242 0x50203dc0f500f6) (w 0x35609c819714c2 0x1f207ac1cf0c09 0x179410d412197de 0x68e0fa8094832f)) (q (w 0x25410f88c50f1d 0x6fe344868d04d2 0x1a6a0e0c5bb0641 0x14120e1c3030226) (w 0x73c00d41d9885e 0x88e1da87568437 0x9720ecc0db03b1 0x1cc125424d8412)))) (q (q (q (w 0x44e0898cb480e7 0x142c34689df0d11 0x10844b485cc84bb 0xabc41d425d84ba) (w 0x35409f821484d3 0x4fe0e7801b01ab 0x4a605b86710251 0x5200fc2b3003d)) (q (w 0xec400a427983fa 0x4de26d813684fb 0x12020c9c4230325 0x80c09a80ab0df2) (w 0x9fe2bb81a28157 0x258a01cc1790071 0x15dc0df408d811a 0x1ef458e41bf996a))) (q (q (w 0x13742b08b5a8503 0x13741d381ae850b 0x9740df8bb110b6 0xad40c880c6835f) (w 0x2f940d78866818f 0x4d4100866a835f 0x80612d82f0837f 0x4440de81030b69)) (q (w 0xc8415f82bd03ae 0x2c243358a8f026a 0x3a426d85bb12f6 0x2e5c4c981828207) (w 0x19aa088c66b0062 0x4a0dec1f7018e 0x12fc0df40138ace 0x103c14441bf9362)))))) (q (q (q (q (q (w 0x13dc2a080e90b1a 0x15ec26e87c10026 0x19c40d740138aae 0xce4134866a84b7) (w 0x97434983a702b2 0x2f5a0d7c25b035e 0x3c408841f183e2 0x3de68380f681e3)) (q (w 0x20aa12dc41b0641 0x5f212ec8010632 0x96612c825f07ca 0x97e0cf83d3080d) (w 0x3920d7c627035d 0x2b3c0c8426996be 0xa4626e80908513 0x8e400a819f0805))) (q (q (w 0x2dc45c7884c8527 0x21c40b489a3102e 0x16ec1a34295835e 0x16ec605831c852f) (w 0x1d743a28ae1084a 0xa6e41b81af106a 0x1af401a81990219 0x50c00f81630dde)) (q (w 0x23ac5708bed0846 0x19ac4a182b3056a 0x202c6468319018a 0x18a062c1af0f02) (w 0x1cb403585ed037a 0xc720ccc4bf0287 0x1cb426d8ae10b76 0x316062806b11b2)))) (q (q (q (w 0x1e1440683190331 0x16b40d780c51122 0x110c43240c58536 0x50a0dec1af018a) (w 0x14020a1c4bf11b2 0x37c08e802d064a 0x6f2016c03f04ae 0xa6c062802d0286)) (q (w 0x4e451980d4818b 0x19ac15780f281ab 0x2dc26e815901bf 0x2079c1af018a) (w 0xb9a05ec55f017a 0x56405b855f050a 0x31400680f302d2 0x74c18b85a6818b))) (q (q (w 0xc7428d832903ae 0x16ec15782b50406 0x2b84396866b165e 0x11c27040f39476) (w 0x164031871b029e 0x20ac016825c823b 0x21c43b680f2805b 0x139c08e4139835e)) (q (w 0x19a450e811d89ca 0x1db410c872d0272 0x147a09cc1af10e2 0xc74129814f0826) (w 0x1624255875700c6 0x28ec39682190006 0x3414a4143965e 0x20ac016813910e6))))) (q (q (q (q (w 0x1ac063402d818a 0x31625f866b0e5a 0x176c599827b0405 0x3140ae40c79196) (w 0x56c08a81af09b6 0x1ac0ae4139805a 0x185c147406b835e 0x5742e8806b0322)) (q (w 0xb1415a82b302b6 0x45409c8963035e 0x20da016c02d02b6 0x6bc41a815903be) (w 0x1244081406b905e 0x224461c88830d36 0x23bc1578669018a 0x15ac0314139835e))) (q (q (w 0x5ac3e081f7090e 0x6fc3358a970b0a 0x220c25f8a3b0272 0x4e60d787811122) (w 0x662062c6690189 0x31609c80c511ae 0x1f14142828909ed 0x220c4448557165e)) (q (w 0x2f4a09cc1af09ba 0x2dc006813902d2 0x316016806b018a 0x9da09cc1af10c9) (w 0x8c4d8831d0b0a 0x205c63382710416 0x1afc001884d008a 0x1cb403b86ff0112)))) (q (q (q (w 0x20ac5158b730eda 0x21cc42d81af10e2 0x21ac4158295001a 0x702011c0c5005a) (w 0x124434d89e51476 0xbb44488c39191a 0xcf40794077835e 0xb1c1cb40c58eea)) (q (w 0x654062414f8ad2 0x316011802d00d6 0x314442814f050d 0x8c03d806b00ee) (w 0x8c03d8671005a 0x114001884c80d7 0x1ac415887104ae 0x6bc0168023005e))) (q (q (w 0x224461c813680d7 0x3a40e04077835e 0x136c5708ac30d36 0x6bc0ae819b011e) (w 0x1ec176815b022a 0x1ac01680250046 0x8e011807b0ce2 0x173c39d82510355)) (q (w 0x3a41a2402d82ae 0x16b4124406b91c6 0x19aa062c02309da 0x2b8a09bc2c9059a) (w 0x6bc06f414f86f6 0x5e403740df89c6 0x41434b86991632 0x224451d87811892)))))))) (q (q (q (q (q (q (q (w 0x2aec1584195835e 0x53e0d78781029e 0x282421d8a590345 0x124205840d07be) (w 0x13b429084430016 0x17440d784210f02 0x17a40a78781002e 0x20845f485d1091a)) (q (w 0x6bc43281af106a 0x20d401189c1032a 0x5e0d788911042 0x1d2005c4110015) (w 0x1a04464869906a2 0x7ac0f485cd0f1a 0x2aac2ec869701fe 0x5a441b8831101e))) (q (q (w 0x1d64124881c80eb 0x13b403a81691346 0x1d600b85ad0046 0x2824392841902c5) (w 0x16ec10180ef026a 0x239a07fc669057e 0x139c0b18baf03e6 0xe04340414f89ca)) (q (w 0x2fb407f831d0b96 0x53c33584430ff2 0x72c51d82190eba 0x8f20a7cae106a6) (w 0x1241ef843309aa 0x1d7429084430ff2 0x53c2e88421101e 0x17a40118829101e)))) (q (q (q (w 0x53e00b883700ea 0x520cac25b0ead 0x2ebc04e81fb129e 0x106c3fc4199848e) (w 0x68e17684430642 0x27cc15d82b90405 0x19ac0d1882502da 0x1d740cc875709c6)) (q (w 0x28ec4148ae1104e 0x1d4011814f106e 0x19ac15a8142829f 0x10845a2414389c6) (w 0x6620b6c1d30ba2 0x2b840b688130286 0x3ca0b6c8d90006 0x74c51781a3823a))) (q (q (w 0x86439684ed102a 0x53c46c802302da 0x18ea0b6c01700ea 0x18c00587390b0e) (w 0x1cb427184ab0cd6 0x6640e9894512de 0x216446c85e909da 0x5b443388230006)) (q (w 0x53c03a80170046 0x2c7402f806e8017 0x1be4570812b0dea 0x1a5c34c8179041a) (w 0x1e046248889020a 0x85200bc1af1122 0x17e29083f7197e 0x5a037ca970c31))))) (q (q (q (q (w 0x8144488a3b00be 0x7c0374017835e 0x1e04077812b0e6e 0x5c432406f835e) (w 0x6bc41a800b0046 0x2b840a18280802f 0x20dc124888a80eb 0x1a04128816f00ea)) (q (w 0x19fc46c85cf0e76 0x5a42d6802309da 0x7140074075802e 0x2b9c5708219063a) (w 0x461c08010801f 0x135c2f340ef801e 0x1d2082c6630392 0x2e005802300be))) (q (q (w 0x1d657081431051 0x7ec34d819d0029 0x91c06a821f0aee 0xc124884b10c2) (w 0x16b427680751052 0x8c00588d910ce 0x1cb40d1400b802e 0x19a407940178432)) (q (w 0x2da00bc017143a 0x1d6005815901be 0x2dc2e7850f1395 0x3403a816902b2) (w 0x16ec101400b8016 0x6bc44887810196 0x1d63358b2f056a 0x173c2e8848d00dd)))) (q (q (q (w 0x28840f98163039a 0x6bc51d8ae10f02 0x32e10d8d0480df 0x27cc021879d0bb9) (w 0x215c06a80cb108e 0x138c27284e700de 0x25e447a888900ea 0x28ec57088830f02)) (q (w 0x2c41a81af1122 0x7d40874043835e 0x1640b5871480df 0x46c4e980d900eb) (w 0x2b8410c882f1816 0x2c46c88370197 0x13b400b40f38086 0x46e30e813e802f))) (q (q (w 0x151209fc0d505e6 0x50e274855b08c6 0x53e46c80170045 0x19ac46a80b5003d) (w 0x22427685e9023a 0x4da05ac0b10e82 0xa942e78681039a 0x28ac5b98063016a)) (q (w 0x302c079814f110a 0x2c011804311b2 0x5c4324043835e 0x23644338829035e) (w 0x21fa00bc0430046 0x37c0b4870f0492 0x2dc0ac800d11b2 0x8c276800b002e)))))) (q (q (q (q (q (w 0x1bf40e681f08017 0xabc04480b10496 0x46c06a8d04802f 0x4fc0b9801a8087) (w 0x185c1b440b181aa 0x37e0d78132816b 0x288c0b881430441 0x16405a8725026a)) (q (w 0x1a6c30a86170ab6 0x6bc42b40598af6 0x3ce0d78820816b 0x220a08ec1af1121) (w 0x6bc4384133835e 0x50e0d7880a826f 0x211a0a7c1af02b9 0x6bc4444159835e))) (q (q (w 0x58e0d7878082bb 0x31220b5c1af1901 0x6bc61c416d835e 0x5ce0d7870c82e3) (w 0x32320bcc1af0759 0x6bc1414199835e 0x68e0d78a44833b 0xda0d5c1af0929)) (q (w 0x6bc0644037835e 0x26c407480588193 0x182c1a6813f0af6 0x3a651583c900b3) (w 0x33c4d889f30211 0x28ac03180e902ce 0x185430b80ad11b2 0x1c3c05840e9829e)))) (q (q (q (w 0x53c06f80e9047e 0x2c012819b022a 0x37c005818c81bf 0x2b4133814e81bf) (w 0x2c0cd80df001a 0xabc00b866a81bf 0xc0a74017819e 0x426124818a81d3)) (q (w 0x53c08a80b104e9 0x5ec618413f8016 0x29640d282150092 0x136404e8cbf0886) (w 0x102c0d7c521175e 0x6fe29880de837b 0x6f400f84ab0111 0x6fc335814f11b2))) (q (q (w 0x185c30a813f09c6 0x4540a780230c12 0x59a00fc00b01be 0xe3c00b8409064e) (w 0x6fc5198147034a 0x53c01988d90556 0x7c07480790162 0x2c06f81150bd2)) (q (w 0x5c4d181a8802f 0x2f6c0058115003e 0x7c07480790162 0x940058115029e) (w 0x8c27681090016 0x16b408a814f11b2 0x279a00bc00b01be 0xc14200825f01f6))))) (q (q (q (q (w 0xc9c2d984ef032e 0x18fc0e4401f8556 0x1ec40d74033810e 0x12411284c11466) (w 0x32fc2218baf034a 0x21e29084d9013a 0x91c06a826104f9 0x2c00b818c813b)) (q (w 0x7e3e4801e802f 0x45446c80c5029d 0x5c006818b01be 0xe42ed400b8016) (w 0x57200bcb3312ee 0x1aa01cc17112ee 0x2d2035c57b0ab6 0x93a058c84d03be))) (q (q (w 0x31606a810f03ea 0x37e0f785b3080d 0x21aa074c4d90275 0x2c840c040fb8ab6) (w 0x274c02c81688213 0x1a6c16783b50192 0x20340a187550afe 0x1ec011809b100a)) (q (w 0x2c12b8319005e 0x2b743ae80ca805f 0x10a017c02f106e 0x1e411f82ed00d6) (w 0x1ec0c6814f0006 0x940cd81150016 0x14942e44003805e 0x69c2d984d10046)))) (q (q (q (w 0xbe005807b0a02 0x201c30482150209 0x32412482cf0792 0x95c155825f0b5a) (w 0xc643aa8143060e 0xbc03d802309da 0xc0058257007e 0x10e2218002805f)) (q (w 0x20c202cc00b007e 0x8c26a897700be 0xfc07b802f106e 0xbe005800300b2) (w 0xfe01780430319 0x1ec155825f003d 0x1794028800b060e 0x6a415583f70a42))) (q (q (w 0x2c072818d062a 0xbc01f8023022a 0x4a400540038006 0x164c55340038006) (w 0x91c13080148017 0x8e0ef883c803f 0x1c3c33f855f10d5 0xfe2128296805f)) (q (w 0xa021c38d1461 0x75442f40518586 0x1663b4884b10ce 0x21fa007c00f1109) (w 0xc5fc888b03aa 0x1ae2ad809280bf 0x108c031848b0075 0x1a042e6838102de))))))) (q (q (q (q (q (q (w 0x4f203dcc0b0cfe 0xc115831f04be 0x2ecc05d80c08127 0x26e26e855f1726) (w 0x1445ca835b1725 0x274c03a83208177 0x1d944288cd911ea 0x73c0c380a680eb)) (q (w 0x16cc060c549014f 0x42c3fe819504c2 0xc7c1768a6b1466 0xfc42640c98006) (w 0x2b8403a80c9189e 0x2fe460588531476 0xbb43b288590432 0x80a03ac003063e))) (q (q (w 0x79414c85dd0362 0x16cc13f869a8193 0x81406440cb876a 0x38c0738035060a) (w 0x2f1c4028107021a 0x5540a880cb0006 0x4ac1c086bf0d06 0x28ec18f800b063a)) (q (w 0xd600180ef15c2 0x73c00a81fd0129 0xc7c04985490546 0x32c001816904c2) (w 0x1ec0b48609006a 0x3bc10c8c0b0212 0xcf401f403591b2 0x3fc117403f90d6)))) (q (q (q (w 0x17fc210862b1632 0x1a0c0e7814b093a 0x51c1c086f700d2 0x205c005831d026a) (w 0x182c3048ae11476 0x864605810900f6 0x2c06c40c981de 0xaa406480cb8dc2)) (q (w 0x5a4049822b0556 0xfc10c80ef00f6 0xc6058a3b0212 0xd646c8075006a) (w 0x96201fc0a70005 0x20462980690602 0x2dcc054803f1802 0x222c53588851466))) (q (q (w 0x29e001831f17f2 0xc7c5358a330181 0x2a600182610b66 0xc18f8bf91116) (w 0x32615580868183 0x28cc064825f0165 0xc18f8a6b0456 0x2fe444580a70182)) (q (w 0xc01a88d9063e 0x292c04d8464814f 0x235402a871d0076 0x1b8415f80630322) (w 0x21cc5d9866b0bda 0x302c01a80a70672 0xd6028807511b2 0x33201dc5210099))))) (q (q (q (q (w 0x148405f4035806a 0x9ac62940758006 0xc18f803f0102 0x2ecc21a80aa814f) (w 0x29c2718a090cd6 0x25e434b8a330c56 0x58c09981710072 0x2c14e831f14d6)) (q (w 0xe600180b5023a 0x2a40b684d50d2d 0xd408e8ae10072 0x5b40268086814f) (w 0xe40538b1d0a42 0xc01a811d15c2 0x31c0c980fe809b 0xafc2dd8071053a))) (q (q (w 0x6643358bb315c2 0x2d40b1804d026e 0x562026c035023a 0x2d408e804d15fe) (w 0x1364258035806a 0xd842eb86950a2d 0x19ac5d981bb0406 0xd8c0dc85dc80e3)) (q (w 0x1c43348513045e 0x338c3ff810701ce 0x5540a5815110be 0x36437b83810d06) (w 0x1ec305800b026a 0x86402680ef0212 0x2b8451d8c0b11b2 0x216a026c003006a)))) (q (q (q (w 0x212c00580d90dc2 0xd446c8c0b009a 0xd409c803510ce 0x136028806a806b) (w 0x16ca035c0e1043d 0x1940d2854903de 0x43a038c003063e 0x1ee04281fb0d96)) (q (w 0x144042cc0b0519 0xc1978b58810f 0x84c0398840814f 0x29342e7407391b2) (w 0xf9c2df822d05ba 0x1bcc053807305fa 0xf5c043837f0112 0x2384200817f076a))) (q (q (w 0x159446c868106ee 0x2dc33f855b0ac6 0xd4338800d02d2 0xc02882ab065e) (w 0x17cc10b881c814f 0x19ac55184eb0a76 0xb72054c34f06a2 0x1084281822d149a)) (q (w 0x1cc08585cd0b9e 0xdfc04486f30152 0x159446c8681010e 0x29c33f855b0ac6) (w 0x340b480b70ce2 0x1ce0018051006a 0x340b4802f016d 0xd2053c073006a)))))) (q (q (q (q (q (w 0x3c442640a9809e 0x26a055c83910a6 0x1fec41e881106a6 0x138c33580ab056e) (w 0x19c405b88d90886 0x3403980a70152 0x156c42f4073806a 0xd404580b68137)) (q (w 0x2a66718002814f 0x2ae0018bf910a5 0x3403980a9014d 0xf45a140b3806a) (w 0x30600184d90a42 0xd40068073014e 0x67433f40a78166 0x5a40538035016e))) (q (q (w 0x1ce01a800d00e6 0x562053c0011001 0x2dc338807f80fe 0xd60398035016a) (w 0x1364297812d0185 0x2ce5e3800280e7 0x8e42480231081 0x30e017800d02d1)) (q (w 0x31e0cf81fd0341 0x3265d982bf0321 0xa071c55f01f5 0x1a6c66040e78102) (w 0x71412240f7876a 0xdfc510876d00c6 0x5e42b483af0ada 0x5a459081270d02)))) (q (q (q (w 0x206c18d880480c7 0xfe519803e81f7 0x2884590875501a5 0xc4c3b080d281ff) (w 0x34e5908a2101fe 0x34c42083131009 0xc4442040d3843a 0x10400140ff9036)) (q (w 0x41610381868083 0x204217850b0242 0x41403e41078006 0x41c16f819703f2) (w 0x204155842f0a16 0x61c17241058006 0x18a083c0031802 0x329c06840639362))) (q (q (w 0xb941ff872f013e 0x41c0e881f50b66 0x2d2a04fc0031802 0x19c30e81cf02c2) (w 0x2c4031809f00ca 0xd41838041020a 0x250a04fc0030556 0x21cc61b8bb30462)) (q (w 0x41440683390356 0x21645908c0b0082 0x27e01a8307013e 0x364370810510d5) (w 0x21443ba8ae70016 0xd4183809f110a 0x182407a80368017 0xddc60089370d02))))) (q (q (q (q (w 0xc01a83010906 0xb8c0508c04813f 0xc600810703a2 0x46407c80ae8143) (w 0x73c52f80f5042a 0x28403280670c3a 0xd418380b100c6 0x362031c00b013e)) (q (w 0x21442dd86e115ce 0x27c031833d10d6 0x61a031c00b11b2 0x7740be807d0412) (w 0x314c03482e50552 0x1960018a6b1802 0x19401f805f0155 0x18c46c830714d6))) (q (q (w 0x17e00180350016 0x3ec02f81d50161 0x2c01a88d900c6 0x30dc064866a80bf) (w 0x27c1a9833910e6 0x2c8401a831b101a 0x17c44288591046 0x44007400b8016)) (q (w 0x2c46c826310a2 0x1ff418988388017 0x2c003803501a6 0x1ac0c7400b8006) (w 0x3e038826f0006 0x2032008c8d90059 0x37a02fc8230636 0xcaa031c2ab034e)))) (q (q (q (w 0x13b4040847d11b2 0xc15580930b5a 0x16cc0fd800e80cb 0xc0318a0706e2) (w 0xc1c155809300ca 0xdc2007c00b006a 0x24c34083770446 0xa031c0030556)) (q (w 0x2f4c439403b8076 0x24c00780630076 0x65a007c2ab0016 0x67c35380971156) (w 0x1a041bb88e106e2 0xd400782ab060e 0x3e001800b0972 0x1714031c1fb04f1))) (q (q (w 0xc11581a70862 0x141c2178c5e80cb 0xc29080750a06 0xc6c15f805480cf) (w 0x30ec605866b1766 0x1a6403181230156 0x15c41da83d10b66 0xddc00884010916)) (q (w 0x97c33f868102ae 0x16b401a83070126 0x301a02ac05111b2 0x78c087807b01c2) (w 0x68406383fb002a 0xa8c154806300d2 0x1ae001806500e2 0x19402f806700aa))))))))) (q (q (q (q (q (q (q (w 0xd400783070016 0x1ee0038a6880ab 0xc007803500aa 0x206221800a80ab) (w 0x5ec6008c5f1785 0x2ebc03a801d14b2 0x3bc409401d8006 0x7446c80a70636)) (q (w 0x17c02480550016 0x1ec01a800f0102 0x2e0018035001e 0x23d2007c1b50005) (w 0x26c402ac1710206 0x58c099800f026e 0xc00382ed023a 0xe2007c00b0886))) (q (q (w 0x50c18981591362 0x4cc08e8035001e 0x15409b40398016 0x58c09989b10072) (w 0x3c0a18313023a 0x8a201cc00b006a 0x17342f782bf057a 0x10dc21a80558cd6)) (q (w 0x22f402a405f8a2e 0x7fc02ac05f0b22 0x57401d81370332 0xfdc304862b042a) (w 0xc1c01c825f0a62 0xaac08e80b502c6 0xc6c079831302b2 0x2c01a800f0286)))) (q (q (q (w 0x85451986628017 0x4e40058058801f 0xa9c0cb40398016 0xf40fc81db00a6) (w 0xc1c0018521017e 0x32a01ec039006a 0x2414425885b15ce 0x2c01e886700a7)) (q (w 0x4e201ec00b0272 0x9b443380a900a6 0x2c01a8039007a 0xf60e188668073) (w 0x8cc0018ce301f9 0xd40058039007a 0x56418981428017 0x3cc18881588073))) (q (q (w 0x14e2d28002807b 0x43a02cc063043d 0x205a02fc1fb03c6 0x19c4005407586ce) (w 0x2dc387813080f7 0x340b480a900f6 0x1fc05a40818016 0x1ec00580b70102)) (q (w 0xc5fb868080ff 0x3403f803902d2 0x1ec0058035060e 0x2c05b80390186) (w 0x13c01a804100f6 0x156c4da40398016 0x36c05b830701fe 0xe40058671006a))))) (q (q (q (q (w 0x2f4a03fc0a90006 0x1d405b800d006e 0xe403f800b0ce2 0x19c401e4037806a) (w 0xe40058035006e 0x13dc0148000806f 0xdc3388a68807b 0xde0058039006a)) (q (w 0x2c05b808b0271 0x2c0068073006e 0xdc03d8c328073 0x3f201cc039006a) (w 0xd401c800b0ce2 0xf3c663400b806e 0xc155838b11ca 0x1cec0ab8084806b))) (q (q (w 0xd340b481270d02 0xde02888d90016 0x10c50781e105c5 0xe2c00383c9006e) (w 0xc00580410662 0x5d431c83208073 0x2b844c486970d36 0x1c176833b02e2)) (q (w 0x4dc00c811d069a 0x1e001800b09be 0x35403b8c1902b1 0x10e001800b0716) (w 0x1e0208039000d 0xddc0a6811b0359 0x1ba01cc0030016 0xf7434d80150aee)))) (q (q (q (w 0x2c06a836f076a 0x10601c8113002b 0x1b404480a317bd 0x109430b866b1286) (w 0x1040d583390346 0x144003810111b2 0x1c5e3815f10b6 0x2f1c42d40418006)) (q (w 0x16a037c003000e 0x5fc087818903a2 0x12dc1b788f907da 0x2f1c02083350072) (w 0xc00580d5000e 0x53430e80f48083 0x10402dc24305a6 0x106001800b01aa))) (q (q (w 0x104039c1691341 0x492020c00700de 0x14e0e885fb00a6 0x3541d880390029) (w 0x2fe40b9406f8016 0x18ac0294075824e 0xfb434c810f0312 0x12dc1b783b511f2)) (q (w 0x2c06a803906e6 0xc06a805a8073 0x16e005803900a7 0x1a406a805f01d1) (w 0xcd40258a4905de 0x115a02fc0030bca 0x12c29784d9137e 0x10402f81690bca)))))) (q (q (q (q (q (w 0x73c13240418016 0xc06a801b003e 0x7e00381388037 0x10600380410271) (w 0x12e08080bd10b5 0x21ca01ec4dd0079 0x216a000c7850002 0x26c341403d807a)) (q (w 0xcd40038b5906ee 0x40401e405f8006 0x10402f80e3000e 0x12e003804a807b) (w 0xf4020800319c6 0x1bc03a403d803e 0x10600183230166 0x16e42d805b00e5))) (q (q (w 0x10600380b30082 0x17e18081d90299 0x1c080823510bd 0x10600388670082) (w 0x2364005834d0109 0x15c402881690d02 0x5a434081570022 0x462d6800b013a)) (q (w 0xddc06a83b10029 0x2c0088683024e 0x46020800710ce 0x1a0460585730519) (w 0x6c0b486d30e76 0x14446c800b069a 0x5400d8126802b 0x4443380b30016)))) (q (q (q (w 0x46020803d000e 0x2c025805f0005 0x338c02040158022 0x51409a403d8006) (w 0x5242c784fd0a8e 0x33c2c6812f02a6 0x216c41d828d09ba 0x14412a800b069a)) (q (w 0x236400386830c2a 0x4003819d0cfe 0x4040088015007a 0x25b443f4001803e) (w 0xddc35581c70e1e 0x340b480b70d02 0x5a401780030002 0x1e000800d016e))) (q (q (w 0xaec015820f0305 0x4cc271866b1326 0x1c0b1815d02b2 0x40068671016e) (w 0x2f45fc886c800f 0x2dc08083350006 0x400680070152 0x103411b40118006)) (q (w 0x25b452582bb0bba 0x205c41e886d19a2 0x157c2b185650cd6 0x2dc00881690cfe) (w 0x2a419c800d0ce2 0x460008693000e 0x58c0ae80f102b1 0x2a419c8011026e))))) (q (q (q (q (w 0x19c405b8693000e 0xa000c001001a 0xe2c0014007865e 0x5617280028023) (w 0xa00fc2eb0005 0xb8c001402b85d2 0xf64528002805f 0xa020c0dd0005)) (q (w 0x2384001404b863e 0x1ce36b800280bf 0xa03aca6b0005 0x30040014077829a) (w 0x1fe629800280f7 0xa040c1b30005 0x2fe4001405780ae 0x9e0288026810b))) (q (q (w 0xa03ec07d0005 0x64001408b91ca 0x25e62880028033 0xa04dc0a50005) (w 0x9cc001409d96ee 0x2860858002813f 0xa051c33b0005 0x5f400140a58456)) (q (w 0x1460288184814f 0xa054c0b90005 0xa2c00140ab86e2 0x2c61a58002815f) (w 0xa04cc0990005 0x6dc01340038242 0xdbc0208164816b 0x35403b80e700d2)))) (q (q (q (w 0x400d80570236 0x2e60b480418016 0x30640498a0b00e5 0x35c20f80cd118e) (w 0x2a4001842d08da 0x1c155809f01ce 0x15c30480010022 0x65202bc1690016)) (q (w 0x219c3ff858d1476 0x79c000800b069a 0x2a600088670ffe 0x5a400680b900ae) (w 0x2c455809a80af 0x84420040b980ae 0xf2460c80610ea2 0x1c04d80110002))) (q (q (w 0x2402340618016 0x173c04480270e2e 0x55c2768c0b0b9a 0x217c2b6867f0d02) (w 0xb2004c8d90cfe 0x19ac00485ad09c6 0x302c2e78027036e 0x236434081570e76)) (q (w 0x15c10284ed0cfe 0x123405d40098172 0x1a0c27b82550052 0x13742af800b069a) (w 0xf2c120809c804f 0x69451980328053 0xb602f82ab0526 0x15c446c80870d01))))))) (q (q (q (q (q (q (w 0x2c1a6867f0ae6 0x15dc07b403382d2 0x3540628c19007a 0x11e00580010022) (w 0x9e2af80270cfd 0x2c0048045008e 0x2400580450066 0x6c03788668067)) (q (w 0x11e00480330016 0x14c023803910cd 0x2400580a90036 0x2d433540398066) (w 0x122c0368c0b0b9e 0x19fc340885b02ae 0x5a40198009040a 0x9c05b40338072))) (q (q (w 0xcc42d800b008a 0xcc05b80270012 0x346c49b80968013 0xe606680338022) (w 0xba022c0090016 0xdbc49b808105fe 0x46c06a807706e6 0x2402280a9005f)) (q (w 0x1bc02d40458016 0x7b40bb4047808a 0x1a6c0118823101a 0xf42bb8063076a) (w 0x4401480c51832 0x35400080450012 0x11c43340098016 0x26005801b0012)))) (q (q (q (w 0x2b8451d81e70329 0xd34013880110e6 0x11400480010016 0xd340434009806e) (w 0x340b486810016 0x2dc33f85650ac6 0x24006816911b2 0x27449b802a8013)) (q (w 0x38400a402381c2 0x2c020802e804f 0x38449b801e8057 0x2c60c8d1b0096) (w 0x12dc02c401f8002 0xac0208038805f 0x332015c00d0016 0x50a01bc00d00c2))) (q (q (w 0xac006811d03ce 0x2c01981590002 0x2409c8009006e 0xde0f381588057) (w 0x1f410388ff0129 0x1c04f80e7002a 0xac05b811d02da 0x10600580110012)) (q (w 0xcc2ec81ed02b1 0x5b4005804101e6 0x2401580b7023a 0x50412682388067) (w 0x44017809f0156 0x240198138805f 0x4740b68b1c8067 0x106c0c140418012))))) (q (q (q (q (w 0x19ac15c80310576 0x40a1816309c6 0x10433881590012 0x24015815d0066) (w 0x4cc00980428057 0x2408e802b026e 0xf2405540138bd2 0x7e0058011003e)) (q (w 0xa400880070059 0x6c00f80368053 0xac00081430026 0x4e0058009023a) (w 0x2ccc00b85850401 0x4cc57085d912ee 0x4dc0b1800b069a 0x2e004811d0056))) (q (q (w 0x65c0e384b90b9d 0x5ac0f280070556 0x4740b6800b0bb2 0x7c004801302ba) (w 0x2e00481390056 0x13740b180210221 0x19c40ac815d016e 0xac09b800b001a)) (q (w 0x600080090286 0x53a004c2070129 0x12c082400b8002 0x5e042800a8027) (w 0x24dc15483e5014d 0xfc03d807f00d2 0x2cc00b818b1466 0x4c000804b00ea)))) (q (q (q (w 0x9404780508027 0x2c0cd815b0ad2 0x4e009800111b2 0x1e40cd891d0049) (w 0x4e000801302ce 0x2640048ab900e5 0x46c05780030106 0x27c04d80e7002a)) (q (w 0x4c0088025000e 0xe00980390002 0xf2004c1270015 0x15a400480d51226) (w 0x66c009800302b6 0xe000800b004a 0x2600180670199 0x31c00782ab00d5))) (q (q (w 0x3e02580a500e2 0x2b400284db00a9 0xc012800f0316 0x403c800902b6) (w 0x2340ad400f91b2 0x3e000800f0012 0x12c60c8065004d 0x15640d440138022)) (q (w 0x62c0098167005e 0xc004800f0036 0x66a001c001004a 0x2c46c8025009a) (w 0x24d40c540098002 0xa009c00b001f 0xec04840098012 0x400184e30012)))))) (q (q (q (q (w 0x284024801c802b 0x138c00a8091002f 0x5600080090006 0x62a00dc0010521) (w 0xfdc3158215044e 0x162400d809304be 0x2401280070556 0x56c26e855f00f2)) (q (w 0x23640058003002a 0x3ac3bf40078002 0x18dc31c866b057a 0x942c4823b09ba) (w 0x2c64075401b8002 0x145c21b8d150efe 0x1374072823b0036 0x4012858902b6))) (q (q (w 0x5400381a90886 0x4004800300f2 0x2ac0028116800f 0x400880250052) (w 0x1400b80cc800b 0x560018009000e 0x100c49b80e10161 0x28c68d8c190802)) (q (w 0x5e008804b0792 0x5c0b3844304d1 0x54000858902b6 0xc0048007000a) (w 0x40c68001004a 0xd433880908007 0x400180b709c6 0x1e3388002800b)))) (q (q (q (w 0x392004c001023d 0x59c0048019130e 0x23c2718005000e 0x160008003016e) (w 0x34056852100b9 0x1e0008003000a 0x40b38b8900f1 0x22c1e780228013)) (q (w 0x7b418780090022 0x13c07281a901da 0x19c40b380070886 0x160008003000a) (w 0x66c2ad800d001d 0x2c0008003016e 0x1c00280c0800f 0x157c00940058166))) (w 0x2c00080b702b6 0x1800d000a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u36 := (R u100 Z1799 100)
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2449439 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4021,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z949 u115 115),(R Z1635 u128 128),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z310 71),Z4144,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1139 71),(R u6 Z1914 6),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z527,Z1365,Z2158,Z3550⟩,⟨(R u71 Z721 71),Z1491,(R u43 Z2389 43),Z3935⟩⟩,⟨⟨⟨Z35,Z4046,Z35,Z35⟩,Z1002,Z1693,Z2787⟩,⟨(R u1 Z373 1),(R u120 Z1196 120),(R u7 Z1965 7),(R u123 Z3254 123)⟩,⟨Z578,Z1403,(R u100 Z2260 100),Z3665⟩,⟨Z777,Z1520,Z2424,Z3952⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4069,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1045,(R u100 Z1837 100),(R u120 Z2836 120)⟩,⟨Z433,Z1237,(R u71 Z2002 71),Z3372⟩,⟨Z625,Z1421,(R (R Z2297 u61 61) u173 173),Z3824⟩,⟨(R u65 Z824 65),Z1552,(R Z2483 u110 110),Z3978⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4097 u32 32),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1097 70),(R Z1874 u5 5),(R u120 Z2908 120)⟩,⟨Z469,(R Z1316 u89 89),(R u57 Z2074 57),Z3425⟩,⟨(R u70 Z673 70),(R (R Z1452 u61 61) u157 157),Z2336,Z3909⟩,⟨(R Z894 u114 114),Z1575,(R u120 (R u100 Z2690 100) 120),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4029,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z973 u52 52) u148 148),(R Z1639 u128 128),Z2753⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4160,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1148 71),(R u6 Z1921 6),(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128)⟩,⟨(R (R Z551 u44 44) u140 140),Z1377,(R (R Z2167 u105 105) u122 122),Z3585⟩,⟨(R u71 Z729 71),(R Z1505 u32 32),(R u43 Z2394 43),Z3939⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4050 u32 32),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1019,(R u100 Z1720 100),(R Z2804 u114 114)⟩,⟨(R u1 Z382 1),(R u120 Z1204 120),(R u7 Z1973 7),(R (R Z3261 u125 125) u128 128)⟩,⟨Z596,Z1407,(R u100 Z2264 100),Z3690⟩,⟨Z786,Z1526,(R Z2433 u107 107),Z3958⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4076,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1057,(R u100 Z1841 100),(R Z2858 u115 115)⟩,⟨Z442,Z1274,Z2011,Z3378⟩,⟨(R u6 Z641 6),Z1425,(R (R Z2302 u61 61) u173 173),Z3896⟩,⟨Z847,Z1561,(R (R Z2487 u110 110) u128 128),Z3982⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4114,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1103 70),Z1881,(R u57 Z2928 57)⟩,⟨Z480,(R (R Z1320 u89 89) u122 122),(R u57 Z2081 57),Z3445⟩,⟨(R u7 Z691 7),Z1462,Z2341,(R Z3913 u32 32)⟩,⟨(R u51 Z902 51),Z1583,Z2700,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4033,(R u65 Z23 65),(R u65 Z23 65)⟩,Z978,(R u1 Z1649 1),Z2761⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4167,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1155 71),(R u70 Z1935 70),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨Z557,Z1384,(R u43 Z2183 43),Z3611⟩,⟨Z739,Z1511,(R u43 Z2399 43),Z3943⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4058,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1028 u5 5),(R Z1744 u114 114),(R u51 Z2819 51)⟩,⟨(R u65 Z399 65),(R u57 Z1223 57),(R u7 Z1978 7),Z3320⟩,⟨Z609,Z1413,Z2268,Z3810⟩,⟨Z792,Z1532,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3964⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4082,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1074 6),(R u100 Z1848 100),(R u120 Z2892 120)⟩,⟨Z453,Z1281,(R u120 Z2045 120),Z3385⟩,⟨(R u6 Z648 6),Z1430,(R (R Z2326 u110 110) u125 125),Z3901⟩,⟨(R u50 Z858 50),Z1565,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3986⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4121,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1118 7),Z1889,(R u123 (R u121 Z3038 121) 123)⟩,⟨(R u43 Z493 43),Z1333,Z2124,Z3472⟩,⟨(R u7 Z700 7),(R Z1478 u125 125),Z2346,Z3921⟩,⟨(R u51 Z913 51),Z1615,(R (R (R Z2722 u49 49) u61 61) u181 181),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4039,(R u65 Z31 65),(R u65 Z31 65)⟩,Z998,(R (R Z1661 u49 49) u161 161),(R Z2777 u56 56)⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R Z1187 u32 32) u56 56),(R u70 Z1947 70),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z569,Z1391,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3635⟩,⟨(R Z763 u32 32),Z1516,Z2412,Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4063,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1037,(R u100 Z1773 100),(R u51 Z2824 51)⟩,⟨Z424,(R u57 Z1231 57),(R u71 Z1994 71),Z3328⟩,⟨Z616,Z1417,Z2280,Z3818⟩,⟨(R u1 Z804 1),Z1546,Z2466,Z3974⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4089,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1089 70),Z1852,(R u120 Z2901 120)⟩,⟨Z460,(R (R Z1294 u58 58) u154 154),(R u120 (R u100 Z2054 100) 120),Z3412⟩,⟨(R u70 Z661 70),Z1439,Z2331,Z3905⟩,⟨Z872,Z1570,(R (R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59) u179 179),(R Z3990 u32 32)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4137,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1126 7),(R Z1900 u69 69),(R (R Z3104 u122 122) u128 128)⟩,⟨Z506,(R (R Z1345 u59 59) u155 155),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3519⟩,⟨(R u7 Z706 7),Z1486,(R u43 Z2383 43),Z3929⟩,⟨Z926,Z1621,Z2730,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4023,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z950 u115 115),(R Z1636 u128 128),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z311 71),Z4145,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1142 71),(R u6 Z1915 6),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z528,(R u123 Z1368 123),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3553⟩,⟨(R u71 Z723 71),Z1499,Z2390,Z3936⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4047,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1003,(R u50 Z1701 50),Z2788⟩,⟨(R u1 Z376 1),(R u120 Z1198 120),(R u7 Z1967 7),(R u123 Z3255 123)⟩,⟨Z579,Z1404,Z2261,Z3668⟩,⟨Z778,Z1522,(R Z2429 u107 107),(R Z3953 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4072,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1048,(R u100 Z1838 100),(R u120 Z2840 120)⟩,⟨Z434,Z1269,(R u71 Z2003 71),Z3373⟩,⟨(R Z627 u69 69),Z1422,(R (R Z2299 u61 61) u173 173),Z3854⟩,⟨(R u65 Z830 65),Z1553,(R (R Z2484 u110 110) u128 128),Z3979⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4099 u32 32),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1099 70),(R Z1875 u5 5),(R (R u120 Z2909 120) u128 128)⟩,⟨Z474,(R (R Z1317 u89 89) u122 122),(R u57 (R u43 Z2076 43) 57),Z3427⟩,⟨(R u70 Z676 70),(R (R Z1453 u61 61) u157 157),Z2337,Z3910⟩,⟨(R Z896 u114 114),Z1576,(R u120 Z2691 120),Z3999⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4030,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z975 u52 52) u148 148),Z1640,(R u50 Z2758 50)⟩,⟨⟨Z315,Z4161,Z315,Z315⟩,(R u71 Z1150 71),(R u6 Z1923 6),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R (R Z552 u44 44) u140 140),Z1378,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3598⟩,⟨(R u71 Z730 71),Z1508,(R u43 Z2395 43),Z3940⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4052,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1022,(R u100 Z1721 100),Z2806⟩,⟨(R u1 Z385 1),(R u120 Z1207 120),(R u7 Z1974 7),Z3317⟩,⟨Z599,Z1408,Z2265,Z3696⟩,⟨Z787,Z1528,(R Z2434 u107 107),Z3961⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z4077 u32 32),(R u100 Z187 100),(R u100 Z187 100)⟩,(R u6 Z1063 6),(R u100 Z1842 100),(R u120 Z2886 120)⟩,⟨Z443,Z1275,(R (R Z2034 u36 36) u56 56),Z3380⟩,⟨(R u6 Z642 6),Z1426,Z2317,Z3897⟩,⟨(R u50 Z849 50),Z1562,(R u50 Z2560 50),Z3983⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4115,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1105,Z1883,(R (R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u43 Z481 43),(R Z1321 u122 122),(R u57 Z2083 57),Z3446⟩,⟨(R u7 Z694 7),Z1468,Z2342,(R Z3914 u32 32)⟩,⟨(R u51 Z905 51),Z1584,Z2703,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4034,(R u65 Z25 65),(R u65 Z25 65)⟩,Z985,(R u1 Z1653 1),Z2762⟩,⟨(R u7 (R u6 Z319 6) 7),(R u71 Z1156 71),(R u70 Z1938 70),Z3211⟩,⟨Z565,Z1385,(R u43 Z2185 43),Z3613⟩,⟨Z746,Z1512,(R u43 Z2401 43),Z3944⟩⟩,⟨⟨⟨Z88,Z4060,Z88,Z88⟩,Z1032,Z1746,Z2820⟩,⟨(R u65 Z405 65),(R u57 Z1225 57),(R u71 Z1988 71),Z3321⟩,⟨Z610,Z1414,(R u100 Z2269 100),Z3811⟩,⟨(R u1 Z795 1),Z1533,(R (R Z2459 u64 64) u176 176),Z3969⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4085,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1076 6),(R u100 Z1849 100),(R u120 Z2895 120)⟩,⟨Z454,(R (R Z1291 u58 58) u154 154),(R u100 Z2048 100),Z3386⟩,⟨(R u6 Z650 6),Z1431,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3902⟩,⟨(R u50 Z860 50),Z1566,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3987⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4122,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1120 7),Z1890,(R u123 (R (R Z3050 u107 107) u115 115) 123)⟩,⟨Z495,Z1334,Z2126,Z3491⟩,⟨(R u7 Z701 7),(R (R Z1479 u89 89) u125 125),Z2348,Z3922⟩,⟨(R u51 Z916 51),Z1616,(R (R (R Z2725 u49 49) u61 61) u181 181),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4040,(R u65 Z32 65),(R u65 Z32 65)⟩,Z999,(R u65 Z1670 65),(R u120 Z2781 120)⟩,⟨(R u71 (R u70 Z345 70) 71),Z1191,(R u70 Z1950 70),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z570,Z1395,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3641⟩,⟨Z771,Z1517,Z2416,Z3948⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4064 u32 32),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1039,(R (R Z1798 u107 107) u115 115),(R Z2830 u56 56)⟩,⟨Z425,(R u57 Z1232 57),(R u71 Z1997 71),Z3351⟩,⟨Z618,Z1418,Z2281,Z3820⟩,⟨(R u1 Z809 1),Z1547,Z2468,Z3975⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4091 u32 32),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1091 70),Z1860,(R u120 Z2904 120)⟩,⟨Z463,(R (R Z1295 u58 58) u154 154),(R u57 (R u43 Z2067 43) 57),Z3413⟩,⟨(R u70 Z664 70),Z1440,Z2332,Z3906⟩,⟨Z873,Z1571,(R (R (R u51 (R Z2617 u49 49) 51) u52 52) u179 179),Z3993⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4138,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1127 7),(R Z1901 u69 69),Z3158⟩,⟨(R Z522 u107 107),(R (R Z1346 u59 59) u155 155),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3521⟩,⟨(R u71 Z714 71),Z1487,Z2385,Z3930⟩,⟨Z929,Z1627,Z2736,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4024,(R u1 Z15 1),(R u1 Z15 1)⟩,Z951,(R Z1637 u128 128),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z312 71),Z4146,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1144 71),(R u6 Z1918 6),(R (R (R Z3182 u61 61) u64 64) u190 190)⟩,⟨Z530,(R Z1369 u89 89),(R (R Z2165 u105 105) u110 110),Z3555⟩,⟨(R u71 Z726 71),Z1500,Z2392,Z3937⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4048,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1004,(R u50 Z1710 50),(R u120 Z2793 120)⟩,⟨(R u1 Z377 1),Z1200,(R u7 Z1968 7),(R u123 Z3256 123)⟩,⟨Z580,Z1405,Z2262,Z3670⟩,⟨Z781,Z1523,(R Z2430 u107 107),(R Z3954 u32 32)⟩⟩,⟨⟨⟨Z141,Z4074,Z141,Z141⟩,(R Z1051 u69 69),(R u100 Z1839 100),(R u120 Z2841 120)⟩,⟨Z437,Z1271,(R u71 Z2004 71),Z3375⟩,⟨(R Z628 u69 69),Z1423,(R (R Z2300 u61 61) u173 173),Z3866⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1555 u32 32),(R (R Z2485 u110 110) u128 128),Z3980⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4100 u32 32),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1100 70),(R Z1876 u5 5),(R (R u120 Z2910 120) u128 128)⟩,⟨Z477,(R (R Z1318 u89 89) u122 122),(R u57 (R u43 Z2078 43) 57),Z3441⟩,⟨(R Z682 u110 110),(R (R Z1454 u61 61) u157 157),Z2339,Z3911⟩,⟨Z898,Z1581,(R u120 (R u100 Z2692 100) 120),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4031,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z976 u52 52) u148 148),(R u1 Z1644 1),(R u50 Z2759 50)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4165,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1152 71),(R u6 Z1924 6),(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128)⟩,⟨(R (R Z553 u44 44) u140 140),Z1379,(R (R Z2169 u110 110) u122 122),Z3602⟩,⟨(R u71 Z732 71),Z1509,Z2396,Z3941⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4054,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1025 u5 5),Z1724,(R u51 Z2817 51)⟩,⟨(R u1 Z386 1),Z1210,(R u7 Z1976 7),Z3318⟩,⟨(R Z601 u5 5),Z1409,(R u100 Z2266 100),Z3746⟩,⟨Z789,Z1529,Z2435,Z3962⟩⟩,⟨⟨⟨Z188,Z4079,Z188,Z188⟩,(R u6 Z1067 6),(R u100 Z1846 100),(R u120 Z2888 120)⟩,⟨Z450,Z1277,(R u100 Z2038 100),Z3382⟩,⟨(R u6 Z644 6),Z1428,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3899⟩,⟨(R u50 Z854 50),Z1563,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3984⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4118,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1110,Z1884,(R u123 (R u121 Z3026 121) 123)⟩,⟨(R u43 Z484 43),Z1322,Z2117,Z3470⟩,⟨(R u7 Z695 7),(R (R Z1476 u89 89) u125 125),Z2343,Z3917⟩,⟨(R u51 Z907 51),Z1585,Z2704,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4035 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,Z986,(R u1 Z1655 1),(R u50 Z2770 50)⟩,⟨(R u71 (R u70 Z342 70) 71),Z1158,(R u70 Z1941 70),Z3231⟩,⟨Z566,Z1389,(R u43 Z2188 43),Z3632⟩,⟨Z752,Z1513,Z2410,Z3945⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4061,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1034,(R u51 (R u43 Z1760 43) 51),Z2821⟩,⟨(R (R Z417 u89 89) u105 105),(R u57 Z1226 57),(R u71 Z1991 71),Z3325⟩,⟨Z612,Z1415,(R Z2272 u107 107),Z3816⟩,⟨(R u1 Z798 1),Z1534,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3970⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4087,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1077 6),(R u100 Z1850 100),(R u120 Z2897 120)⟩,⟨Z457,(R (R Z1292 u58 58) u154 154),(R u120 (R u100 Z2049 100) 120),Z3388⟩,⟨(R u6 Z651 6),Z1433,(R (R Z2328 u105 105) u125 125),Z3903⟩,⟨(R u50 Z863 50),Z1567,(R u51 Z2613 51),Z3988⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4132,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1122 7),Z1892,Z3052⟩,⟨Z501,Z1336,Z2135,Z3501⟩,⟨(R u7 Z703 7),(R (R Z1480 u89 89) u125 125),Z2351,Z3923⟩,⟨Z919,Z1618,(R (R (R Z2726 u49 49) u61 61) u181 181),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4043,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1000,(R u65 Z1673 65),(R u120 Z2782 120)⟩,⟨Z368,(R u120 Z1193 120),(R Z1952 u110 110),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z574,(R Z1400 u32 32),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3661⟩,⟨Z772,Z1518,Z2418,Z3950⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4066,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1041,(R u100 Z1833 100),(R u120 Z2834 120)⟩,⟨Z428,(R u57 Z1234 57),(R u71 Z1999 71),Z3352⟩,⟨Z619,Z1419,Z2283,Z3821⟩,⟨(R (R Z814 u49 49) u145 145),Z1549,Z2470,Z3976⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4093 u32 32),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1093 70),Z1866,(R (R u120 Z2906 120) u128 128)⟩,⟨Z466,Z1307,(R u57 Z2070 57),Z3415⟩,⟨(R u70 Z667 70),(R (R Z1450 u61 61) u157 157),Z2333,Z3907⟩,⟨Z876,Z1572,(R (R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59) u179 179),Z3994⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4139,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1129 7),Z1905,Z3178⟩,⟨(R Z525 u107 107),(R (R Z1347 u59 59) u155 155),(R (R Z2142 u58 58) u170 170),Z3524⟩,⟨(R u71 Z717 71),Z1488,(R u43 Z2387 43),Z3933⟩,⟨Z935,Z1630,Z2742,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4027,(R u1 Z16 1),(R u1 Z16 1)⟩,Z954,(R Z1638 u128 128),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z313 71),Z4159,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1146 71),(R u6 Z1920 6),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨(R (R Z550 u44 44) u140 140),Z1375,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3560⟩,⟨(R u71 Z727 71),(R Z1502 u32 32),(R u43 Z2393 43),Z3938⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4049,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1013,(R Z1715 u36 36),(R u120 Z2794 120)⟩,⟨(R u1 Z379 1),(R u120 Z1202 120),(R u7 Z1971 7),Z3257⟩,⟨Z590,Z1406,(R u100 Z2263 100),Z3689⟩,⟨Z784,Z1525,(R Z2431 u107 107),Z3957⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4075,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z1053 u69 69),(R u100 Z1840 100),Z2847⟩,⟨Z440,Z1272,Z2005,Z3376⟩,⟨Z633,Z1424,(R (R Z2301 u61 61) u173 173),Z3868⟩,⟨Z845,(R Z1558 u32 32),(R Z2486 u128 128),Z3981⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4101 u32 32),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1102 70),Z1880,(R (R u120 Z2911 120) u128 128)⟩,⟨(R u43 Z478 43),(R (R Z1319 u89 89) u122 122),(R u57 (R u43 Z2080 43) 57),Z3443⟩,⟨Z686,Z1457,Z2340,Z3912⟩,⟨Z900,Z1582,(R u100 Z2693 100),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4032,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z977 u52 52) u148 148),(R u1 Z1647 1),(R u50 Z2760 50)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4166,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1153 71),(R u6 Z1925 6),(R (R (R Z3208 u110 110) u125 125) u128 128)⟩,⟨Z554,Z1383,(R u43 Z2181 43),Z3610⟩,⟨Z735,Z1510,Z2398,Z3942⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4055,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1027 u5 5),(R u100 Z1730 100),(R u51 Z2818 51)⟩,⟨(R u65 Z396 65),(R u57 Z1220 57),(R u7 Z1977 7),Z3319⟩,⟨(R Z602 u5 5),Z1412,(R u100 Z2267 100),Z3756⟩,⟨Z790,Z1530,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3963⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4081,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1073 6),(R u100 Z1847 100),(R u120 Z2889 120)⟩,⟨Z451,Z1280,(R u120 (R u100 Z2043 100) 120),Z3384⟩,⟨(R u6 Z647 6),Z1429,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3900⟩,⟨Z856,Z1564,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3985⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4120,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1116 7),Z1886,(R u123 (R u121 Z3029 121) 123)⟩,⟨(R u43 Z490 43),Z1327,Z2122,Z3471⟩,⟨(R u7 Z697 7),(R (R Z1477 u89 89) u125 125),Z2345,Z3918⟩,⟨(R u51 Z911 51),Z1586,(R (R (R Z2721 u49 49) u61 61) u181 181),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4037,(R u65 Z27 65),(R u65 Z27 65)⟩,Z994,(R u1 Z1658 1),(R u50 Z2771 50)⟩,⟨(R u71 (R u70 Z343 70) 71),Z1163,(R u70 Z1944 70),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z567,Z1390,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3633⟩,⟨(R Z760 u32 32),Z1514,Z2411,Z3946⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4062,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1035,(R u51 (R u43 Z1763 43) 51),(R u51 Z2823 51)⟩,⟨Z421,(R u57 Z1229 57),(R u71 Z1993 71),Z3327⟩,⟨Z613,Z1416,Z2276,Z3817⟩,⟨(R u1 Z800 1),Z1545,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3973⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4088,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1086 70),(R u100 Z1851 100),(R u120 Z2898 120)⟩,⟨Z459,(R (R Z1293 u58 58) u154 154),(R u120 Z2051 120),Z3390⟩,⟨(R u6 Z653 6),Z1434,Z2330,Z3904⟩,⟨Z866,Z1569,(R (R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59) u179 179),(R Z3989 u32 32)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4135,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1124 7),Z1895,(R u123 Z3088 123)⟩,⟨Z503,(R (R Z1344 u59 59) u155 155),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3517⟩,⟨(R u7 Z704 7),Z1481,Z2382,Z3924⟩,⟨Z925,Z1619,Z2729,Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4045,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1001,(R (R Z1687 u105 105) u113 113),(R u120 Z2783 120)⟩,⟨(R u1 Z370 1),Z1194,Z1958,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨Z577,Z1402,(R (R (R u43 Z2196 43) u59 59) u171 171),Z3663⟩,⟨Z775,Z1519,Z2422,Z3951⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4068,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1043,(R u100 Z1836 100),(R u120 Z2835 120)⟩,⟨Z431,(R u57 Z1235 57),(R u71 Z2000 71),Z3353⟩,⟨Z622,Z1420,Z2289,Z3823⟩,⟨(R u65 Z821 65),Z1550,(R (R Z2482 u110 110) u128 128),Z3977⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4094 u32 32),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1095 70),Z1869,(R (R u120 Z2907 120) u128 128)⟩,⟨Z468,Z1312,(R u57 Z2072 57),Z3417⟩,⟨(R u70 Z670 70),(R (R Z1451 u61 61) u157 157),Z2335,Z3908⟩,⟨Z882,Z1573,(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179),Z3997⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4142,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1130 7),(R u6 Z1912 6),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z526 u107 107),(R u123 Z1355 123),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3546⟩,⟨(R u71 Z720 71),Z1490,(R u43 Z2388 43),Z3934⟩,⟨(R Z947 u115 115),Z1634,(R (R Z2747 u113 113) u125 125),(R Z4019 u32 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
