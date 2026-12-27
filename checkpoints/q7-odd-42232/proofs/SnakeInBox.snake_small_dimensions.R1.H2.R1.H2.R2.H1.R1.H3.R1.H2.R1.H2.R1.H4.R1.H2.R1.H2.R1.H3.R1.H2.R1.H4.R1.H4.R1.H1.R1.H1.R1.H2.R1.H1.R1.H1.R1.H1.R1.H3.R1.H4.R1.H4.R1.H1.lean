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
private def s2438325 : Store4 := (node (node (node (node (node (lf 548883) (lf 1080961229026328744) (lf 14966972615) (lf 3277083)) (node (lf 100615985504407) (lf 136901614297269) (lf 139652943691934) (lf 128655343566906)) (node (lf 14966579351) (lf 69823216705567) (lf 1071985919098699946) (lf 14966579351)) (node (lf 128104984289445) (lf 43985364615176) (lf 2007251) (lf 128104984289445))) (node (node (lf 630829) (lf 12282388643) (lf 753732) (lf 3162443)) (node (lf 7969822190145161576596) (lf 34638710399019) (lf 1053968771877191842) (lf 139652607492186)) (node (lf 15235080355) (lf 140200551833759) (lf 139104127639725) (lf 15235080355)) (node (lf 102816082649251) (lf 8560262138234951729288) (lf 8389492828) (lf 102816082649251))) (node (node (lf 3422740499) (lf 6936804533563976614036) (lf 122610245001371) (lf 128653061865496)) (node (lf 981871590655615122) (lf 855786745484361882) (lf 1071984270166999238) (lf 136355548954736)) (node (lf 94569275629730) (lf 15235326147) (lf 69826438291535) (lf 94569275629730)) (node (lf 15906218155) (lf 1053955576194228418) (lf 2089201) (lf 15906218155))) (node (node (lf 3556974613) (lf 828762948696850582) (lf 138553297944780) (lf 128654940913716)) (node (lf 8117414157133615939732) (lf 103916399665309) (lf 1117024664621465768) (lf 8117414157133615939732)) (node (lf 100617059360931) (lf 13691846853) (lf 140203773452463) (lf 100617059360931)) (node (lf 11745452199) (lf 15906611405) (lf 3244301) (lf 11745452199)))) (node (node (node (lf 1597587) (lf 3557187619) (lf 1712209) (lf 3195179)) (node (lf 100066162565266) (lf 101717107875993) (lf 811075) (lf 139650460008506)) (node (lf 10805829785) (lf 12819325111) (lf 7315742797) (lf 10805829785)) (node (lf 8560081976655523119240) (lf 128107132035271) (lf 1728691) (lf 8560081976655523119240))) (node (node (lf 1679533) (lf 1482805) (lf 770118) (lf 3318163)) (node (lf 1269787) (lf 270248416591036442) (lf 7315431461) (lf 2031736)) (node (lf 29139809902627) (lf 1564849) (lf 1135037413930401964) (lf 29139809902627)) (node (lf 837765199746654370) (lf 12175256455500821782594) (lf 16980484317) (lf 837765199746654370))) (node (node (lf 14161191059) (lf 9002857884217955877012) (lf 999920078253801626) (lf 100066832859176)) (node (lf 4093878299) (lf 68723570860085) (lf 1071983720075411622) (lf 139654620758136)) (node (lf 1368103) (lf 8338874188302428700867) (lf 132507192090831) (lf 1368103)) (node (lf 15906349229) (lf 6241755205) (lf 2040049) (lf 15906349229))) (node (node (lf 99516071190675) (lf 31339772813337) (lf 1826911) (lf 139650057355316)) (node (lf 4228112411) (lf 12685058221) (lf 59930565173291) (lf 4228112411)) (node (lf 819750800968704162) (lf 6912794691) (lf 62129789829200) (lf 819750800968704162)) (node (lf 16040452263) (lf 6376005711) (lf 3162383) (lf 16040452263)))) (node (node (node (lf 145138219417609) (lf 3691405331) (lf 132505178595529) (lf 3178813)) (node (lf 101715094462613) (lf 16711622837) (lf 6913024035) (lf 128656283091016)) (node (lf 2617548835) (lf 12819292335) (lf 7584194605) (lf 2617548835)) (node (lf 1400875) (lf 119311039013061) (lf 16980549813) (lf 1400875))) (node (node (lf 1433759) (lf 270246767524986916) (lf 136903761928345) (lf 3252619)) (node (lf 102814874558611) (lf 103916399648923) (lf 7248314404) (lf 131956831289446)) (node (lf 3020234789) (lf 1450145) (lf 69826572574827) (lf 3020234789)) (node (lf 7315234859) (lf 129206509478091) (lf 8523726942) (lf 7315234859))) (node (node (lf 14161240211) (lf 279253966913945638) (lf 6241869901) (lf 131952670539816)) (node (lf 10805813403) (lf 68723570810909) (lf 136904835915977) (lf 10805813403)) (node (lf 56628540203047) (lf 565315) (lf 140203907735759) (lf 56628540203047)) (node (lf 3154468903) (lf 13758980293) (lf 3195139) (lf 3154468903))) (node (node (lf 98966516703378) (lf 66524279136281) (lf 69825364451359) (lf 128655075131446)) (node (lf 10805829787) (lf 16980091037) (lf 131407546245291) (lf 10805829787)) (node (lf 1384489) (lf 127007083520195) (lf 16175194345) (lf 1384489)) (node (lf 62125695688745) (lf 7449862223) (lf 3293455) (lf 62125695688745)))) (node (node (node (lf 13423018121) (lf 12550840499) (lf 131955422773448) (lf 3309887)) (node (lf 119307817394325) (lf 16711622825) (lf 15504007363) (lf 1785946)) (node (lf 11476967587) (lf 17114325151) (lf 8389500973) (lf 11476967587)) (node (lf 129204361732267) (lf 128107668971721) (lf 16712016057) (lf 129204361732267))) (node (node (lf 1204243) (lf 270246767524872212) (lf 1794139) (lf 100065759117336)) (node (lf 120407194820755) (lf 855787295844221098) (lf 56631426072614) (lf 131957099724906)) (node (lf 95119098552483) (lf 6644359235) (lf 69826572574767) (lf 95119098552483)) (node (lf 7315365933) (lf 120410416439491) (lf 17114587327) (lf 7315365933))) (node (node (lf 1677893651) (lf 101717107859607) (lf 8389369933) (lf 100067638165556)) (node (lf 10805813397) (lf 12685107373) (lf 136905372803241) (lf 10805813397)) (node (lf 127004935774371) (lf 630853) (lf 131407411994799) (lf 127004935774371)) (node (lf 7449600047) (lf 14832771277) (lf 3178761) (lf 7449600047))) (node (node (lf 3691241495) (lf 11511025036863824265240) (lf 140202699612319) (lf 139650191573046)) (node (lf 10671579287) (lf 34638576148527) (lf 1071986469458690250) (lf 10671579287)) (node (lf 128104447402149) (lf 126457663250626) (lf 8892402629997261095088) (lf 128104447402149)) (node (lf 132503030849705) (lf 16040730831) (lf 3277077) (lf 132503030849705))))) (node (node (node (node (lf 548899) (lf 1466419) (lf 16040714439) (lf 3227941)) (node (lf 100615985488019) (lf 12416639145) (lf 1859683) (lf 131953878499386)) (node (lf 14966841503) (lf 69823216672815) (lf 1941613) (lf 14966841503)) (node (lf 128104447385737) (lf 119310502125765) (lf 2007219) (lf 128104447385737))) (node (node (lf 147339658756124) (lf 12282388627) (lf 753684) (lf 3342667)) (node (lf 7969822186296669536392) (lf 33539064487979) (lf 7315677253) (lf 1884262)) (node (lf 15235113123) (lf 9371806279240076607646) (lf 1135039063399416012) (lf 15235113123)) (node (lf 129204361715875) (lf 8560262142083443769480) (lf 8389492796) (lf 129204361715875))) (node (node (lf 10134659219) (lf 9002857885867424759972) (lf 120410684874907) (lf 131951596797976)) (node (lf 981886983818403986) (lf 1548349) (lf 1071984270166999206) (lf 138554572243056)) (node (lf 98967322140834) (lf 13624729795) (lf 69826438291503) (lf 98967322140834)) (node (lf 11879686309) (lf 1679437) (lf 16980582641) (lf 11879686309))) (node (node (lf 3557007381) (lf 855785096552431766) (lf 121510666272924) (lf 131953475846196)) (node (lf 1302559) (lf 139100906021045) (lf 1117020816129196200) (lf 1302559)) (node (lf 127005338427555) (lf 1630279) (lf 9372026984762365821102) (lf 127005338427555)) (node (lf 12819226795) (lf 8707854109071898132676) (lf 3260685) (lf 12819226795)))) (node (node (node (lf 1597603) (lf 3557187603) (lf 1513254010252525640) (lf 3309867)) (node (lf 1253401) (lf 136901614297257) (lf 811043) (lf 119860189937736)) (node (lf 10805813401) (lf 12819325103) (lf 7315742765) (lf 10805813401)) (node (lf 8560118005452542083208) (lf 114912455614601) (lf 134155586912434) (lf 8560118005452542083208))) (node (node (lf 13691617436) (lf 33538661834789) (lf 770070) (lf 3162479)) (node (lf 10404368998033204142098) (lf 279255615845777434) (lf 7248560196) (lf 2064508)) (node (lf 2751766563) (lf 1564833) (lf 1135039063399170220) (lf 2751766563)) (node (lf 1053937981860438178) (lf 12175328519692063703115) (lf 1139544861982818492) (lf 1053937981860438178))) (node (node (lf 10403111059) (lf 9002857885867424645268) (lf 990912328639266970) (lf 102265856147496)) (node (lf 4093878293) (lf 68723570860077) (lf 136905372803303) (lf 139654889193596)) (node (lf 56628540153895) (lf 1613893) (lf 132507192090799) (lf 56628540153895)) (node (lf 8707709976289488486564) (lf 7315497029) (lf 139654890193136) (lf 8707709976289488486564))) (node (node (lf 99516339626131) (lf 66524279136309) (lf 6376087631) (lf 102266795671606)) (node (lf 4228112407) (lf 12685058205) (lf 495455339820105802) (lf 4228112407)) (node (lf 1035923583082487970) (lf 6912860231) (lf 62129789829168) (lf 1035923583082487970)) (node (lf 16040583343) (lf 7449747535) (lf 3211535) (lf 16040583343)))) (node (node (node (lf 145140366901257) (lf 3959840803) (lf 132505178579145) (lf 3277117)) (node (lf 119307280507029) (lf 101716973658265) (lf 7181459523) (lf 131954818023496)) (node (lf 2885984291) (lf 12819292319) (lf 68727060930637) (lf 2885984291)) (node (lf 10994520702001000833058) (lf 128107132035269) (lf 138555110105268) (lf 10994520702001000833058))) (node (node (lf 1695903) (lf 270246767524986900) (lf 16644776136) (lf 3187075)) (node (lf 120407060603027) (lf 103916399583387) (lf 1892455) (lf 136354877866086)) (node (lf 3557105701) (lf 855787295642878112) (lf 69826572574823) (lf 3557105701)) (node (lf 4094042157) (lf 120410282221763) (lf 8523726910) (lf 4094042157))) (node (node (lf 7748434236364146507923) (lf 279253966913945622) (lf 8389369947) (lf 136350717116456)) (node (lf 10537361557) (lf 11658617006051033448476) (lf 136904835915945) (lf 10537361557)) (node (lf 10846928735012546469922) (lf 5167980613) (lf 140203907735727) (lf 10846928735012546469922)) (node (lf 4228243499) (lf 14832738507) (lf 3219847) (lf 4228243499))) (node (node (lf 1237015) (lf 66524279119913) (lf 8523604047) (lf 131953610063926)) (node (lf 10805829783) (lf 139100905971885) (lf 130307900137643) (lf 10805829783)) (node (lf 252227970163572744) (lf 127007486189767) (lf 16175177961) (lf 252227970163572744)) (node (lf 1369121227842879528) (lf 14027448523) (lf 3326223) (lf 1369121227842879528)))) (node (node (node (lf 13423149193) (lf 12148170915) (lf 14698569923) (lf 3350935)) (node (lf 119309428007061) (lf 16711622809) (lf 15504007331) (lf 131956025983066)) (node (lf 15235063971) (lf 140200551866543) (lf 132507057873101) (lf 15235063971)) (node (lf 102815948431523) (lf 8560262142083443769540) (lf 1121530463204868280) (lf 102815948431523))) (node (node (lf 1543675923) (lf 99517816152213) (lf 121510733439131) (lf 102264782405656)) (node (lf 120409073901723) (lf 855787295844221082) (lf 131407277777095) (lf 136355146301546)) (node (lf 99517145063587) (lf 441393450110713923) (lf 69826438324327) (lf 99517145063587)) (node (lf 11879686315) (lf 129206509461699) (lf 140203706269886) (lf 11879686315))) (node (node (lf 3556941843) (lf 105015642742935) (lf 8389369885) (lf 102266661453876)) (node (lf 12684894365) (lf 12685107357) (lf 132506789159081) (lf 12684894365)) (node (lf 100617059377319) (lf 112713432342723) (lf 140203773485263) (lf 100617059377319)) (node (lf 11879702699) (lf 15906513101) (lf 3211529) (lf 11879702699))) (node (node (lf 10256632915856673923090) (lf 12416639157) (lf 139652943790286) (lf 109963645616186)) (node (lf 12819095707) (lf 34638576148511) (lf 1071986469458690218) (lf 12819095707)) (node (lf 128104984289447) (lf 1646665) (lf 811059) (lf 128104984289447)) (node (lf 11879686313) (lf 13893198023) (lf 3227927) (lf 11879686313))))) (node (node (node (node (lf 141841429446674) (lf 3691421747) (lf 16040845519) (lf 3309861)) (node (lf 86871620378770) (lf 12416639129) (lf 843875) (lf 136351925076026)) (node (lf 8191210140627843104918) (lf 69823216672799) (lf 7584194667) (lf 8191210140627843104918)) (node (lf 6789194545579406164104) (lf 128106595147973) (lf 1859795) (lf 6789194545579406164104))) (node (node (lf 1417373) (lf 12550824099) (lf 557076) (lf 3178833)) (node (lf 7969822190145161576584) (lf 279256166205636650) (lf 7315677221) (lf 1917034)) (node (lf 8338730055520019054755) (lf 1564861) (lf 1135039063399415980) (lf 8338730055520019054755)) (node (lf 129205167055019) (lf 8560262142083443753096) (lf 8389361724) (lf 129205167055019))) (node (node (lf 10403094675) (lf 9002857885867424759956) (lf 999920078253867210) (lf 138548666662936)) (node (lf 981886983952621714) (lf 33539064504365) (lf 1044962122311188646) (lf 139654083887216)) (node (lf 98967590576290) (lf 14161600707) (lf 110620845065368920025317422) (lf 98967590576290)) (node (lf 12684992677) (lf 5436448837) (lf 2072825) (lf 12684992677))) (node (node (lf 10182836931263069331474) (lf 855784546461073558) (lf 138553297944732) (lf 136351522422836)) (node (lf 6375612447) (lf 139100906021037) (lf 1117024664621220008) (lf 6375612447)) (node (lf 127005875298467) (lf 4899528771) (lf 9372026984762097385646) (lf 127005875298467)) (node (lf 16040452267) (lf 1695823) (lf 3293453) (lf 16040452267)))) (node (node (node (lf 13020446866) (lf 3959873587) (lf 114912858317001) (lf 3326257)) (node (lf 252219172996694024) (lf 12416622761) (lf 7181492323) (lf 1638472)) (node (lf 88521290514584) (lf 12819325087) (lf 8389533805) (lf 88521290514584)) (node (lf 8560118009301034123400) (lf 128107668906183) (lf 16980582645) (lf 8560118009301034123400))) (node (node (lf 385055) (lf 33538661834773) (lf 573462) (lf 3285391)) (node (lf 102815008792731) (lf 105016045559979) (lf 7248560164) (lf 2080894)) (node (lf 3557072931) (lf 1548473) (lf 1957999) (lf 3557072931)) (node (lf 1053944578930204834) (lf 113813212455107) (lf 2089087) (lf 1053944578930204834))) (node (node (lf 14161207443) (lf 1499191) (lf 999919527894007962) (lf 1376296)) (node (lf 6241361941) (lf 68723570860061) (lf 132506789404873) (lf 6241361941)) (node (lf 56628003266595) (lf 5167947843) (lf 132507192058063) (lf 56628003266595)) (node (lf 1433647) (lf 7315628109) (lf 3162371) (lf 1433647))) (node (node (lf 99516339658901) (lf 31339772715033) (lf 8523604059) (lf 1490998)) (node (lf 6375596055) (lf 16980091061) (lf 495455339820105770) (lf 6375596055)) (node (lf 1035927981531660455) (lf 12027736546106405347394) (lf 508967238280806448) (lf 1035927981531660455)) (node (lf 8781505959783715651750) (lf 6375989319) (lf 3244303) (lf 8781505959783715651750)))) (node (node (node (lf 110512261243017) (lf 3959840787) (lf 114912791199944) (lf 3309885)) (node (lf 119307817394327) (lf 136901614280873) (lf 7181459491) (lf 138551887888456)) (node (lf 6644129827) (lf 17114325175) (lf 68727060930605) (lf 6644129827)) (node (lf 10994736874783114616866) (lf 128107668906181) (lf 2039929) (lf 10994736874783114616866))) (node (node (lf 1695919) (lf 252230719546621972) (lf 14564262040) (lf 3219847)) (node (lf 120409073885339) (lf 105015911276699) (lf 60480052543558) (lf 138553901154406)) (node (lf 3557138469) (lf 4765294659) (lf 62129856897071) (lf 3557138469)) (node (lf 4094009381) (lf 129206375243971) (lf 8523595838) (lf 4094009381))) (node (node (lf 1220629) (lf 252231819058266134) (lf 68725718605901) (lf 138549740404776)) (node (lf 12684861595) (lf 11658900734477227884572) (lf 128108608430249) (lf 12684861595)) (node (lf 96218610196643) (lf 5167980613) (lf 140203773485287) (lf 96218610196643)) (node (lf 4228243495) (lf 15906480331) (lf 3227907) (lf 4228243495))) (node (node (lf 3691192343) (lf 66524279119897) (lf 8523603999) (lf 136351656640566)) (node (lf 12819112095) (lf 139100905971869) (lf 131407411765419) (lf 12819112095)) (node (lf 97318121824421) (lf 127007486173379) (lf 16175177905) (lf 97318121824421)) (node (lf 11879702701) (lf 14027448519) (lf 3178773) (lf 11879702701)))) (node (node (node (lf 368669) (lf 12148170899) (lf 14698569875) (lf 3227975)) (node (lf 6789122479188201341064) (lf 136901614182553) (lf 15772442819) (lf 136354072559706)) (node (lf 11476983971) (lf 140200551866527) (lf 132507057873069) (lf 11476983971)) (node (lf 129204227498147) (lf 7969930299079227113608) (lf 2072701) (lf 129204227498147))) (node (node (lf 3422724115) (lf 103915996881045) (lf 121510733373595) (lf 1245208)) (node (lf 120409073868947) (lf 855787295844155546) (lf 131407143526599) (lf 138554169589866)) (node (lf 99517413499043) (lf 13356277955) (lf 69826438324303) (lf 99517413499043)) (node (lf 11611234469) (lf 129207314800843) (lf 2089213) (lf 11611234469))) (node (node (lf 29139004497941) (lf 855785096552530086) (lf 139103053766861) (lf 1474612)) (node (lf 14832345237) (lf 16980091067) (lf 136904835670185) (lf 14832345237)) (node (lf 127005338443943) (lf 13423386818) (lf 140203773485231) (lf 127005338443943)) (node (lf 11879702695) (lf 14832738501) (lf 3178765) (lf 11879702695))) (node (node (lf 87421443301523) (lf 101717107974313) (lf 122610177917086) (lf 1523770)) (node (lf 14966579355) (lf 69823216705591) (lf 1071986469458493610) (lf 14966579355)) (node (lf 128104447402121) (lf 44535120437257) (lf 802866) (lf 128104447402121)) (node (lf 132503030833321) (lf 14966972619) (lf 3277079) (lf 132503030833321))))) (node (node (node (node (lf 1335443) (lf 3959857203) (lf 8781650092566125297862) (lf 3227943)) (node (lf 100065759912082) (lf 16711622839) (lf 876643) (lf 138550948364346)) (node (lf 10805829789) (lf 11732412989545260630046) (lf 8389501035) (lf 10805829789)) (node (lf 8560118009301034123428) (lf 110514274869385) (lf 1859763) (lf 8560118009301034123428))) (node (node (lf 1679517) (lf 12550824083) (lf 6174572564) (lf 3342673)) (node (lf 7969822190145161560200) (lf 279256166205636634) (lf 6644342821) (lf 1966192)) (node (lf 1351717) (lf 1564857) (lf 1080994218401956012) (lf 1351717)) (node (lf 129205167022243) (lf 1663051) (lf 16980549869) (lf 129205167022243))) (node (node (lf 12013707411) (lf 9002839869819446395028) (lf 999920078253867162) (lf 139648178307096)) (node (lf 1286173) (lf 33539064504349) (lf 1071984270166769830) (lf 138555109113976)) (node (lf 98967590600869) (lf 15235342531) (lf 132507192090855) (lf 98967590600869)) (node (lf 15906218149) (lf 6241787981) (lf 2072817) (lf 15906218149))) (node (node (lf 86321931657363) (lf 1515577) (lf 138553297830044) (lf 138550545711156)) (node (lf 2080595991) (lf 139100906021021) (lf 1925227) (lf 2080595991)) (node (lf 127005875364007) (lf 6912811079) (lf 1974385) (lf 127005875364007)) (node (lf 12819226791) (lf 5436465223) (lf 3326221) (lf 12819226791)))) (node (node (node (lf 40134926082057) (lf 3691405347) (lf 132505178595533) (lf 3309881)) (node (lf 88520954929301) (lf 12416622745) (lf 6913024067) (lf 126457259802696)) (node (lf 1335331) (lf 17114325179) (lf 7584194637) (lf 1335331)) (node (lf 8560118009301034107016) (lf 119310502125705) (lf 16712114357) (lf 8560118009301034107016))) (node (node (lf 148439304618014) (lf 29140480991253) (lf 6308806678) (lf 3309935)) (node (lf 120407194837147) (lf 105016045559963) (lf 6577225764) (lf 128658296356966)) (node (lf 29140078370853) (lf 1548449) (lf 62129856929895) (lf 29140078370853)) (node (lf 1053944579064422562) (lf 120410416455883) (lf 69826438225983) (lf 1053944579064422562))) (node (node (lf 12013756563) (lf 34638307680279) (lf 1810525) (lf 128654135607336)) (node (lf 6241624093) (lf 68723570810925) (lf 132506789404841) (lf 6241624093)) (node (lf 56628540137507) (lf 5167947843) (lf 132507192058031) (lf 56628540137507)) (node (lf 3288719399) (lf 14027432139) (lf 3187075) (lf 3288719399))) (node (node (lf 85772108734610) (lf 66524279136297) (lf 69825364451407) (lf 126456051843126)) (node (lf 6375858207) (lf 16980091053) (lf 131407546245323) (lf 6375858207)) (node (lf 1035927981531652258) (lf 113812943986883) (lf 62129655382064) (lf 1035927981531652258)) (node (lf 1450033) (lf 7449731143) (lf 3260687) (lf 1450033)))) (node (node (node (lf 11275534473) (lf 12282405043) (lf 131955422773452) (lf 3277119)) (node (lf 88520954912905) (lf 12416524441) (lf 15772475619) (lf 139651399532616)) (node (lf 11208532131) (lf 17114325167) (lf 8389501005) (lf 11208532131)) (node (lf 102816082665643) (lf 128106595131529) (lf 16712114409) (lf 102816082665643))) (node (node (lf 13825851550) (lf 270245118056103956) (lf 16644776088) (lf 92369177608216)) (node (lf 102815008776339) (lf 105015911211163) (lf 60480052543526) (lf 139653412798566)) (node (lf 10773132750418941878306) (lf 6644342851) (lf 69826572574799) (lf 10773132750418941878306)) (node (lf 7315234853) (lf 129207314784459) (lf 17114718399) (lf 7315234853))) (node (node (lf 29138736029715) (lf 279253966913847318) (lf 68725718605853) (lf 139649252048936)) (node (lf 14832345243) (lf 12685107381) (lf 136905372803273) (lf 14832345243)) (node (lf 100616656707747) (lf 598085) (lf 131407411994831) (lf 100616656707747)) (node (lf 7449468967) (lf 14027432133) (lf 3350935) (lf 7449468967))) (node (node (lf 3691175955) (lf 66524279021593) (lf 140202699612367) (lf 138550679928886)) (node (lf 14966595743) (lf 1564735) (lf 129207851638955) (lf 14966595743)) (node (lf 92919941079177) (lf 113263121064130) (lf 16175145137) (lf 92919941079177)) (node (lf 11879702697) (lf 14966989007) (lf 3227925) (lf 11879702697)))) (node (node (node (lf 630813) (lf 12550856883) (lf 6241689621) (lf 3342663)) (node (lf 7969714099905612644488) (lf 1531963) (lf 15772442787) (lf 138553095848026)) (node (lf 12013854883) (lf 140200551833775) (lf 139104127639757) (lf 12013854883)) (node (lf 129205167038635) (lf 8560226109437932765320) (lf 68726792364093) (lf 129205167038635))) (node (node (lf 1812127763) (lf 134702322458773) (lf 122610245066907) (lf 126454038577176)) (node (lf 837756402579759250) (lf 846779546229620890) (lf 131407143297191) (lf 139653681234026)) (node (lf 99517413531813) (lf 13624713411) (lf 69826438324271) (lf 99517413531813)) (node (lf 12684992683) (lf 129207314768067) (lf 2089209) (lf 12684992683))) (node (node (lf 1946361877) (lf 855785096552530070) (lf 139103053766813) (lf 126455917625396)) (node (lf 14832607389) (lf 103916399665325) (lf 1117024664621465800) (lf 14832607389)) (node (lf 127005875314855) (lf 13691822274) (lf 140203773452495) (lf 127005875314855)) (node (lf 16040468655) (lf 15906480325) (lf 3195149) (lf 16040468655))) (node (node (lf 100615582834835) (lf 101717107974297) (lf 139652943790238) (lf 126456320278586)) (node (lf 12819095703) (lf 69823216705583) (lf 1062978719843958954) (lf 12819095703)) (node (lf 97318121808009) (lf 43985364631620) (lf 2007267) (lf 97318121808009)) (node (lf 16174686377) (lf 16040714443) (lf 3195163) (lf 16174686377))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1312366c13b048d 0xcfc27c46cf82be 0x17ac01746d18682 0x174431a85ea8da7) (w 0x54436ac005005e 0xee41a4414f829e 0x1b5e1ab868c82a3 0x1b3a36cc2fd0b65)) (q (w 0xb5c15d46cf8b0e 0x147c01546db8432 0xd9c25a46dd8a42 0x188431986248dbf) (w 0x173431985dc8dc3 0x1b9600286e38046 0x1b9e24e83bf09fd 0x12da2e6c5cd0009))) (q (q (w 0x174c2ef46e98a5e 0x17ae2f585df8046 0x14040e483d50055 0x117401546eb89f6) (w 0x1409a86e28ddb 0x1bbe24b858a8dc7 0xaea378c07504a5 0x2f422346f3861a)) (q (w 0x1bde02a84228deb 0x1be631e80610cb9 0x53e03c8077029d 0x1a8a37dc3d50895) (w 0x52409246fd8a5e 0x1c060f580368dff 0x1402381c58f0b15 0x134c26247058a8e)))) (q (q (q (w 0x1414276470782b2 0x69c2804709890e 0x158420180368e17 0x1c0620187008e1b) (w 0x174c2e884890009 0x1c3e24284ac8ba7 0x982388c357095d 0x1872389c2170502)) (q (w 0xfc425a461d8c62 0x15f238ac36b0852 0x18c430347178406 0x1c6624284ae8c0f) (w 0x166a38dc5330b65 0x98238ec58f052a 0xaa38fc21704fa 0x9ec12f472185de))) (q (q (w 0xc3c36d4723842e 0x85c140825e8e4b 0x1ca610f825e8e4f 0x16c2395c2e30575) (w 0xfbc2d8472d8a6e 0xbdc2da472f8852 0x1cce16e82ba8e63 0x1cca39ac50d0e1d)) (q (w 0x18d42ff4733843e 0x1cde10c82ba8bff 0x1ce62da83f10b65 0x12d239dc3eb0b61) (w 0x79c01b473d86c6 0x1d060af871e8e7f 0x1ca23a1c15f0985 0x14cc25b47298612))))) (q (q (q (q (w 0xbac0374745890a 0x12e23a3c243048e 0x121425a4749890a 0xc54391474b8a66) (w 0x1d3e2a085b08e9b 0x16823a8c0bd0581 0xb2415347538a1a 0xbc2eb85f28eab)) (q (w 0xa340ff83328baf 0x86416b82428be7 0x1cee1f4873a8eaf 0x1b7a3acc50d0b45) (w 0x18b430b475b891a 0x185e01783070bde 0x16c23aec1490991 0x16442d5475f8a5a))) (q (q (w 0x1d8e1b984c08ec3 0x1bb23b2c2ed0489 0xf741af46ed88be 0x1da6141825c8ecf) (w 0x632390c2f10e41 0x91a3b5c28302be 0xd7a12cc11704b2 0x1dbe19f876d87a2)) (q (w 0x18ba310c6330c41 0xbc2a285f10c52 0x1dc61ab84aa8c5f 0x17323b9c5070b41) (w 0x18421145cd8b9e 0x1dd6103857c8b9f 0x8a3bbc4870af9 0x18421245dd8bba)))) (q (q (q (w 0x1dee1b1842c8ef3 0x17422f5c5eb005d 0x141425545d18c6a 0x8342be477d890e) (w 0x1e06108857c8eff 0x12aa3c1c5070b45 0x1426243850906b2 0x12aa3c2c4690889)) (q (w 0x14ec25b435586aa 0x1e2629d84b48f0f 0x16c23c5c4870959 0x594264478d8a62) (w 0x1e4620e80be8f1f 0x108208dc11b0b15 0x1e56227879386ae 0x8d23cbc0750855))) (q (q (w 0x4cc38c47998266 0xd1c1a0839e8f37 0x1c00484a08f3b 0x1e8624b84f88f3f) (w 0x12aa3d1c0610469 0xd2c1ce47a58a06 0x1ea63cf858a8f4f 0x16c2385c49f0e15)) (q (w 0xb242d247ab8a66 0x1ebe2b284f88f5b 0x12ba3d8c50d0955 0x14ec2d847b3824e) (w 0x17b62f6802e8f6b 0x10a23dbc5050f15 0x113c3a947b986c6 0x1ef6242857c8f77)))))) (q (q (q (q (q (w 0xdfa3dfc04b0575 0xa5c199437f86ae 0x1f0e29684fa8f83 0x2fa3e2c50d0ee1) (w 0x13dc16047c7809e 0x121c282877089ef 0x1f2e1a584208f93 0x8c23e6c0730859)) (q (w 0x18b42fe47cf840e 0x17f6017807b0bde 0x18aa3e6c3630f99 0xc3c2dd462b8c66) (w 0x1f4e19f83c08fa3 0x1aba2f4c6330bd1 0x19aa319c485090e 0x1a2a3eac207040a))) (q (q (w 0x12143b8468b86ae 0xc4c040825e8faf 0xcb4192825c8fb3 0x1f761f384288fb7) (w 0x1f7e18284750b69 0x149a217c367085d 0x9723f0c027004a 0x1443d447e382be)) (q (w 0x148c014852480a3 0xae406a86ea8a47 0x121425b45258582 0x1ea616185a28dd7) (w 0x15ac09381ef0309 0x1f9e0c887088fcb 0xae23dfc2270f7d 0x69c15c47e98432)))) (q (q (q (w 0x1fb62aa85ba8fd7 0x1fbe00a84310149 0xae23f8c58f0ead 0x2723f9c11f023a) (w 0x4640a247f5802a 0x17462e880048fef 0x17923fcc46d0851 0x9422f2c0230c52)) (q (w 0x6aa3fdc1d903ae 0x17a401747fd8382 0x1ffe0cf82b88bd3 0x200628d851d0055) (w 0x29a401c4f30895 0xef42034805802a 0x125c2ab84f8900f 0x11b42da4809877a))) (q (q (w 0x2036206839c9017 0x292407c3bd0889 0x87c3f14811802a 0x4ec09f81aa9027) (w 0x5243bd84c6902b 0x1f4a40bc07504ae 0xa443f847d387a2 0x1fde0de87f68fe3)) (q (w 0x1c12383c49b0e0d 0x8643954705892e 0x1f6614287d88e57 0x1d6a14ec29d0fdd) (w 0x88412c475b8a5e 0x146027805084b3 0x123f7c271102d 0x178c01140058baa))))) (q (q (q (q (w 0x17862f080228bab 0xba011c5e70045 0x17c401745e38bde 0x179e31a8608805f) (w 0x17ea2f7c6310bed 0x18c430145f18c62 0x1631880048bef 0x178a2eac62d0ba9)) (q (w 0x18a401745e38c5a 0x17ee30d860c805f 0x1cca011c61b0045 0x4c438746038612) (w 0x13e40e085008c13 0x186e1df83488c1b 0x502314c4d10b35 0x18b61238245038a))) (q (q (w 0x18c627c860d0a55 0x50231ac027017d 0x1cce122824b0436 0x130237ec6fd0d49) (w 0x40404248178932 0x15c42b984f89033 0x11fc019847a9037 0x127c10d858a88f7)) (q (w 0x2076018848088ff 0x16d240fc4050aca 0x141c35c482185fa 0x121c25548238a1a) (w 0x209e28384aa904b 0x209435f48298c66 0x20b607e80be9057 0x2084339878d0ce1)))) (q (q (q (w 0x20c628386be905f 0x12343c3482b9056 0x20ce26684c08f0f 0x20d6280860d0351) (w 0x13e241bc03507fa 0x200427d48399002 0x58c264483b834e 0x7940f48124907b)) (q (w 0x21062838670907f 0x18de138826f0c6d 0x18dc32482770c71 0x14960d385248c6f) (w 0x18e61fb84010745 0x1a62421c19909f9 0x1e62422c6ad08da 0x8343de484780c2))) (q (q (w 0x212e1ac84209093 0x17f2426c22102d5 0xbfc2f5484f85fe 0x100c1bb48518602) (w 0x215617e825290a7 0x8c242bc14b0f0d 0x15f2162c2c5025e 0xc042da44938926)) (q (w 0x216e29986d890b3 0x9cc162c2070589 0x1a8c29986a690bb 0x218629886d890bf) (w 0x212a431c5470981 0x16c2e685dd08a2 0x8d4244848b00c6 0x81c099857d10ba))))))) (q (q (q (q (q (q (w 0xff43e9445184e6 0x219609984b09097 0x8ca433c1330f9d 0xb1e10382c700c6) (w 0x21a624f819d09f5 0x1082435c3570961 0x16c211434d869a 0xcde19b857c90db)) (q (w 0xdb4437c3570849 0x187c2f8807b00b6 0x213a03dc5d70bda 0x4740d445f18602) (w 0x1a9c29886a4909f 0x174e24585d290e3 0x1b4c2ee834d0ba1 0x11cc397434d8bd2))) (q (q (w 0x219e13988668e5f 0x1f3c16281290dc9 0xee01d842a8253 0x2aa162c4e90329) (w 0x105201fc0e7007e 0x14642d140e7879e 0x1f3e106885489d3 0x1b4a304c5190c11)) (q (w 0xb1a42ac30105fe 0x174c2be487384e6 0x12441a9836c90eb 0x1874216857d0842) (w 0xd342f685df0006 0xbf418088550be2 0x15f2001c47305fe 0x17fc05582ab022a)))) (q (q (q (w 0x14e423a834d0da6 0x1a9c00185b30e72 0x21cc42e886d0b8e 0xe21c864d040e) (w 0x122c24483cd0dc9 0x16c20f857d0962 0x21740018133046a 0x1934139820710e6)) (q (w 0xc22886988007 0x9cc10388470c9a 0xce403d40038c9a 0x81c214842b0afa) (w 0x1a9c29b8533108e 0x16c418082ff0b8e 0x9cc00188210b6a 0x81c355864d0d52))) (q (q (w 0x1ee0b384c88007 0x162a1a6c0fd0895 0x1bc21a9c221093e 0x88c2c5441f85fa) (w 0x219c3264451883a 0xe35480030592 0x112a1a6c34d0889 0xce41b645f1905a)) (q (w 0x17fe21886288673 0x1aac314c2c90eb1 0x1d6635380030b8a 0x1d6208ac1150589) (w 0x1ada001c0030b92 0xd9421442c5890a 0x197400186ac86cb 0xb2c28a85a28eb3))))) (q (q (q (q (w 0x211e16685a48a2b 0x102c011c0230c4d 0x217629885b290ab 0x219e17f85390b65) (w 0x1eda439c0550849 0xfec1bb48778266 0x113c21148798686 0x115422b885090f7)) (q (w 0x21fe1b6842c90fb 0x16c2440c0610465 0x151c261446f88de 0x20d62c388349107) (w 0x8ca374c48d0dd1 0x952119c0570416 0x1b4a12ac25303aa 0x32442c3ed01de))) (q (q (w 0x222624c88878936 0x1d12445c28f0ead 0x177c442488d83aa 0xfb41e2840a911f) (w 0x15a42f486250956 0x223407784850a1a 0x16c41f683670b66 0xa0412e488d8a66)) (q (w 0x14cc44684b49123 0x8242be488d890a 0xb3c27448938916 0x13a624b8862859f) (w 0x1ff2371c12d0dc5 0x218e39b82bf03c6 0x6fe15d81bf0581 0xaa44ac33d06f1)))) (q (q (q (w 0x1b52179c2f305ea 0x14a217ac36906d6 0x1e2a44bc027004a 0x155c41a4899826a) (w 0xd641a886e4906b 0x227626883769137 0x227e244848b0b99 0x228608180fd0579)) (q (w 0x1e4a451c1330959 0x4cc3c548a588b2 0x15f42518420914f 0x129c21244a38b42) (w 0x13ea454c57d094f 0x1fec2d948ab834a 0xc4413147fb8606 0xb242d148ad82b6))) (q (q (w 0x22c60fb81ec915f 0x11cc39648b382ba 0x33c065842288e7 0x22d6030887a8e5b) (w 0xae2440c2751101 0xb7415c48b785ae 0xb4a45dc30f1173 0x168245ec5d50c26)) (q (w 0x230628b88bf88b2 0x230e16a85d50c25 0x16d2462c3c90b41 0x231e182825301da) (w 0x17a2464c73b0815 0x5a426448cb8a7a 0x233e2988708919b 0x18413482050f31)))))) (q (q (q (q (q (w 0x22162e8888484d3 0x234605380f30111 0x234e0d2831b0581 0x131a46ac1e109f5) (w 0x114c21148d782ba 0x236e22985a491b3 0x16ea46ec1e702d5 0x11dc2dd48df8ae2)) (q (w 0x101427c48e18ab6 0x152427c48e3888a 0x11b421548e5877a 0x23a629d85b291cf) (w 0x984475c3130109 0x15dc2e548ed84ba 0x114c21045778666 0x23560f488d491df))) (q (q (w 0x5aa252c4a50af9 0x17411c48d591aa 0x3e4042405d85a2 0x125c2ac88aa91e3) (w 0x23d6141826291e7 0x82411a48f7862a 0xc244094209825a 0x4ac37248138506)) (q (w 0xfb4215412b8262 0xeac19d48f9885a 0x1b8a1d5c3690677 0x502371c35906a2) (w 0x23ee1228249052a 0x23f624b85550991 0x23fe13582050461 0x16c2480c1410485)))) (q (q (q (w 0x374037490388da 0x241e0de81a8920b 0x1d1a06ac0d5017d 0x23b2484c2470092) (w 0x8143de48ed8b12 0x206602688189217 0x1b64128852d0eb9 0x83c002425185fa)) (q (w 0x160c120475d8f02 0xdc426242418496 0xd5628b83548497 0x15f23c0c15d0985) (w 0x344060490d8426 0xc8c0198562921f 0xb342ee491183d6 0x244e2d085a50a26))) (q (q (w 0x3238ec4d30e39 0x245e1128915844e 0x246616f82e10055 0x1ba48dc1a709fd) (w 0x237412f491d8012 0x215c34048dd84c2 0x13aa48fc66b0d12 0xb8c3f449218a0a)) (q (w 0x249617886dc9247 0x3440a081750665 0x97415c82bb023a 0x94184827b0482) (w 0x249c06986da924f 0x22541d249278612 0x10c04448958746 0x5a2494c0a7014a))))) (q (q (q (q (w 0x2f4225492b8fe6 0x24be1a0835e925b 0x12b2498c4530b41 0x2f415f49338a0e) (w 0x24de1a38378926b 0x1112115c22b0af9 0xfc42b44939877e 0x107437a43e987d2)) (q (w 0x1bd614187e287e3 0x24ee29c83030b65 0x162a49ec40b0add 0x2134131493f8836) (w 0x116c2d2484d84be 0x16d4075842a9283 0x251600380be9287 0x251e22b84550bbd))) (q (q (w 0x5024a4c5110bb9 0x49c121494b822e 0x121c3c184ad0586 0x85c448494d8a0e) (w 0x254624284aa929f 0x1baa4a9c1270959 0x25562a185b303aa 0x12b24abc5050ad1)) (q (w 0xdda088c48b0222 0x45c3a349598686 0x47e003811f12b7 0x256a0f9c5fb03e5) (w 0x69c27d45fb800e 0x109c02a824092b7 0x1cf41ce4427824e 0x164417185aa8e7b)))) (q (q (q (w 0x257e08c814092bb 0x23c24b0c009017d 0x1d8c01b48f18096 0x241e08c89068ec7) (w 0x452427c1e1109d 0xa0c45641158362 0x22b624f891a8363 0x1e2241ec49b1079)) (q (w 0x101441b4789891a 0x246e2438920906f 0x1d6247dc58f11f5 0x15ec3ae45ad8b5a) (w 0x118401384648ebb 0x1196285889888c3 0x942414c4e71051 0x7a401b4251841a))) (q (q (w 0x248600a818c9133 0x1c024b1c015031d 0x13e4411496581fe 0xf5c1af49678a06) (w 0xde44b4c3a10746 0x25b618c803692d7 0x111406b83dd08cd 0x105a4b7c76f089a)) (q (w 0x119a4b8c3f3079e 0x111406b897387b2 0xf8a4bac971089a 0x1a621c3c3870716) (w 0x12c05f497788a6 0x25ee286868292f3 0x2fa4bec02508cd 0x25fe226844501ae)))))))) (q (q (q (q (q (q (q (w 0x19624c0c1330c95 0x209a32cc65b041a 0x22c40a34827890e 0x163c32e48b1822e) (w 0x26160ac818a9307 0x39a4c3c15b0ed1 0x3fc02940e787e6 0x2626227842087e7)) (q (w 0x24824c5c20d0eed 0x14ec330492189b6 0x263e05a82be931b 0x16ea4bcc0f912f1) (w 0x2404249918ac2 0x2656112800c9327 0x265e00583bb0355 0x127c4ccc1e30351))) (q (q (w 0x6a24cdc4f909fa 0x267627f84f903ca 0x1c1af80290289 0x7a40b4499f8012) (w 0x26862c384c5102e 0x98426289650985 0x1bb41d9844492cb 0x13ea4d1c41b0056)) (q (w 0xa3c39949a58dba 0x71c120473380da 0x121c49949a78392 0x1a7c40586ca9267) (w 0x26ae1b984c69353 0xaa4d6c4cd0a9a 0xaec0cf89af816a 0x26ce2c189b18572)))) (q (q (q (w 0xda4dac1b91179 0x26624dbc5490a96 0x66c15c49b9856e 0x16cc39c862e9377) (w 0xb9c172802a937b 0xb6c16c802a937f 0xafc07d80c09383 0x68e0d180369387)) (q (w 0x17a436989471225 0x14542da873908e2 0x17a4489447190ce 0xc06180851510fa) (w 0x11c4180853708dd 0x214c262430190ce 0x1c343a1446f8986 0x1da404085870d9e))) (q (q (w 0x11c60af831511ee 0x32386c58d0b15 0x1ffa3b4c8ed02ae 0xedc015485385ca) (w 0x111c22280b510fb 0xbac174802a91ef 0x27160af8260928f 0x1ca24e3c06d0489)) (q (w 0x14fc46549c9850a 0x13e409181a89197 0x504120412389fa 0x1d962c887649397) (w 0x27362af8561006d 0x8024e7c3f506ed 0x59c3b141c38386 0x940a049d18986))))) (q (q (q (q (w 0x27563a3806f13a7 0xd224ebc55b0b75 0x27661d6840707ae 0x276e10b827d0fc5) (w 0x17824eec3bf1339 0x153c01b45f78bee 0x155c01b454f8a9a 0xc4401b49df8ab2)) (q (w 0x259437a49e18626 0x279618482ba93c7 0x98a4f3c2831389 0x157c4d549e98102) (w 0x27ae0fb81849357 0x1b3e26a83710d9d 0x14a4f6c2210019 0x1dbc1cf49ef80d2))) (q (q (w 0x27ce09f824093e3 0x271a4c2c13b1309 0xd224e3c02b128e 0x27d61ad839f079e) (w 0x27de0ff84cf0319 0xbe617c82fb0da5 0x22217dc41b1271 0x263a49cc0f90096)) (q (w 0x146c400898f9232 0x20e24fcc21909f6 0x17aa4fdc02b076e 0xb9c01549fd8372) (w 0xf5c1c2840685cf 0x1a924ffc35f06ba 0x1af2500c6a70efa 0x12ba501c6c30efa)))) (q (q (q (w 0xa4c0374a05890e 0x162a503c2430492 0x22b45004a098b26 0x1b0c3db86bc9417) (w 0x283e16e85aa941b 0x28461a5876f1415 0x1ae432888a70cc5 0x1ab437e85b28ca3)) (q (w 0xc240b64a138d4e 0x1a4a50ac12502db 0x1ae250bc6b106ce 0x286636286b10f0e) (w 0x1d6e35e875b0d69 0x199a50dc88d0d45 0x1e6e35a86550f36 0x1ac435c8a170f11))) (q (q (w 0xa541214a178d8a 0x1a543ad86c2943b 0x924445806e8eb7 0x20c44518668943f) (w 0x18cc3cd85b50cae 0x1e6c08d8a1e8f37 0x89400382f70b56 0x5b43d981248237)) (q (w 0x11a423b811b0afe 0x112c22282b7055e 0x22b43198225006a 0x11dc2a889fe8237) (w 0x1dbc2b889fe82db 0x2852157c00b1422 0x1e6a156c225055a 0xbdc15685ab143e)))))) (q (q (q (q (q (w 0x11a41128035000e 0x46416b82be855b 0xabc21f82ad028e 0x46c2c2858102da) (w 0xa445684cd09b6 0xd7c3b7835d004e 0x2844112800b0696 0xab641586ca8237)) (q (w 0x193a157c5071145 0x12bc41486610266 0x16d435645518c66 0x5b422484690c9f) (w 0x11223cdc76f05ee 0x1e3c509482b88ee 0x112c20285851336 0xa417b879b0892))) (q (q (w 0x20ac191835d070a 0x2c1af8027017e 0xd4019876f000e 0x9ec121411b8236) (w 0x16aa415c9470f37 0x81c3aa48318e42 0x27fe3ac86868eab 0x1a0a508c0d3017d)) (q (w 0x1d64344867f111a 0x1a0250ac9ff1427 0xc343864b055e 0x112c2c48124855f) (w 0xdc39f80bf03c6 0x3ec2244a21800e 0x28865108a238206 0x1eca512c00b06b9)))) (q (q (q (w 0x18cc2574a278c66 0x13e441e8a269453 0x9c510803703d6 0xd2c1af876f1446) (w 0x46c51283850016 0x1a14440863a9443 0x289642f85b29103 0x1dbc01385f10889)) (q (w 0x1c510858506be 0xc2c01b4a218016 0x28ae22480bb144f 0x208c35e85050d85) (w 0x28be2da82ac945b 0x40c5134a3188d2 0x288408d876f1456 0x28860d081248237))) (q (q (w 0x28ae35f877d0d89 0xd741b080090c69 0x28ce44686c08c6b 0x32411c8230b45) (w 0x28de20d8a35883a 0x28aa508c0451421 0xc5c2404a398b6a 0xd40188a37088a)) (q (w 0x1f1251dc76f0236 0x1a5c36586c5090e 0x28dc22247c58d7e 0x1dbc51ec03708ee) (w 0x28dc5188444947f 0x288c17b834b147e 0x288c51e4a318ede 0xbdc51c4a3d8ede))))) (q (q (q (q (w 0x290610b8764947f 0x111423485c7147d 0x28ec5188a3d146e 0x28c63b7811b0696) (w 0x322cbc5970b15 0x134c4664a3b8836 0x28f605e800c919b 0x1dbc51fca350896)) (q (w 0x291614982449487 0x291e340877d0d05 0x196c524c507114d 0x1d6434086870c96) (w 0x293602580849497 0x291a4c6c98d0cbd 0x260432d4a4f8eb2 0x294610b82469303))) (q (q (w 0x32529c0350901 0x1e5c31d4a55867e 0x294450884488c77 0x2946415827b07a2) (w 0x247e33f891f0c95 0x19dc35a88570ca9 0x107449648578d7a 0x295e01b83fd125b)) (q (w 0x29561f88a550889 0x210e0f588431335 0x101449780291335 0xdc51b8445106e) (w 0x20de3b78a231086 0x1b243638a330d65 0x28c408d88368d67 0x10744078036906f)))) (q (q (q (w 0x161415b84fe9087 0x32497c4450892 0x112a368c1eb0da2 0x13e427e8585056e) (w 0xadc2028036856f 0x288c496892f0da2 0x20dc518811b0ede 0x28b431984aa8237)) (q (w 0x1b4620d844c856f 0x46c41bc34b1311 0x24be01a83228237 0xd824c4c9470489) (w 0x85c415499b87ba 0x24be019892e9057 0x924121827f00dd 0x28ce10e800c9463))) (q (q (w 0x1ba23fc58b08fe 0x29661218241043a 0x201e23b855b100d 0x1b2a0a1c2250285) (w 0x13fa3d8c6c50f62 0x8640a14a5b833e 0x1ac429d86b88287 0x14cc29886ae94bb)) (q (w 0x4cc3334a5d94ba 0x1a044c08a0494bf 0x19c4420882494c3 0x209e41386809083) (w 0x1af433b853b0db1 0x2102531c6870d6a 0x18cc48f88570efe 0x210417e8826923f))))))) (q (q (q (q (q (q (w 0x1a1c17e8676904f 0x298c41385b49083 0x9ec5254a63855a 0xd40b5826314cb) (w 0x25e407e80070902 0x1dbc2258027105a 0x2632533c76706be 0x18cc15785b104f6)) (q (w 0xd2c2348a62855f 0xd7426684db14ce 0x26364b785c10236 0x2102533c16704c9) (w 0x1112413ca2f104e 0x1444164a2f8ede 0x3f607e8a1094d3 0x162c2c8875914c1))) (q (q (w 0x13c2e084db0696 0x9c41684cd0f3e 0xd741af876f0896 0x13e4c68767145e) (w 0xab45258723123d 0x9623cfc44912f2 0xabc12f825d10e6 0xab4234800d1496)) (q (w 0x9c3cf846914c6 0x97413f881884b3 0x962157c58904ca 0x1dbc26684db0b8e) (w 0x10743b3835f06ba 0x170402785810b12 0x1962027c11b0696 0x46c46f42598faa)))) (q (q (q (w 0x111407e844a8cb3 0x99408e800c8f3f 0x6a23eac0f90172 0x13f424f881994a6) (w 0x1dbc014844509f2 0x26dc02785c106be 0x206427e48df809e 0x260438c867e9033)) (q (w 0x1dbc1a647198eb2 0x19b246fc76711be 0x1dbc40d491f8db2 0x13e02788df0b0a) (w 0x1f4a46fc8270559 0x29742d8498d87fe 0x1972530ca2b1497 0x20943524a6b915e))) (q (q (w 0x1112536ca2d0696 0x29b24c6c5bb131a 0xa245264a6f809e 0xdc0ad825d04ca) (w 0xd340d1899c949b 0xd7c3b7802909fe 0x29c624b88090ece 0x1d644c0897b0961)) (q (w 0x29c4270498193fe 0x27b24ffca6f009e 0x1eb433149ed8446 0x1592539c7530d06) (w 0x4e40924a758062 0xa343d9824694ef 0x25ec2cf82a88f67 0x1912539ca730956))))) (q (q (q (q (w 0x29cc322c6670ef2 0x267c12c8185052e 0x213c0ed8a4d0f66 0x267427e84830322) (w 0x1f1c01b80070aba 0x112c3cf80a9105a 0xd7c3b780270052 0x46c23c834b0ece)) (q (w 0x25bc1c98807072e 0x29c402784df070a 0xda3d9ca6f13fe 0x15fc3b784f90aba) (w 0xe1440384790f66 0x29bc53884df0726 0x6a21c9c96f009e 0x20620d4c4fd006a))) (q (q (w 0xd344168007103e 0x1dbc01380290896 0x1ec23d9c76706be 0x42c40242c5858a) (w 0x25bc1c987b28f63 0xe4e537804f14e2 0x13fa403c1e10991 0x112240cc4f903ca)) (q (w 0x68e05f81a3080a 0x232406781b50045 0x1d4c2b484b10b46 0x16cc35388410a1a) (w 0x1f5422440238d5a 0x13544c08023055e 0x14b41bd85890aaa 0x91e14682468047)))) (q (q (q (w 0x191453984850d45 0x27e04f824704b2 0x1c4037828d0149 0x3c407c87d5013e) (w 0x159423c84490152 0x16242c0802309c2 0xcc4838191083a 0x20644ce811d0346)) (q (w 0xe541cb84f909fe 0x1dbc01380290786 0x10743b3835f06ba 0xd2c53783930b0a) (w 0x16f4011c04f0236 0x162c2c88a4e813f 0x16ac1768a4e848f 0xabc2bf8246855f))) (q (q (w 0x9c26a844b0f8e 0xd2c1af835d0ede 0x27c0118767009e 0x19c43be8672848f) (w 0x91c2de8a608727 0x28bc234804f0696 0x291a123c0230ece 0x28ac51c839305fa)) (q (w 0x191653882468727 0x1dbc22285bd0f65 0x10c00647d58ece 0x13c32287d49083) (w 0x19aa123c2470046 0x1e5c323463b8c76 0x1dc17a46458cf2 0x1f4c1db835e8fab)))))) (q (q (q (q (q (w 0x1d9c1238033069a 0xdc41e800c848f 0x20143b483929193 0xcb419782af00e2) (w 0x13c1a5809f05da 0xd741ca85810b56 0x9c05f844908d2 0x1dbc3b3841d06be)) (q (w 0x267205fc023048e 0x2fc27c84ff0346 0x1dbc20e85850ece 0x91c1af8029004e) (w 0x18cc12c857c817f 0x29c15784d50ed2 0xbb4196832f00e2 0xd2c2de85810b56))) (q (q (w 0xd741ca8397009e 0x91c20e835f004e 0x10820d1c0230ece 0x4da157c425019a) (w 0x220432d45f78bee 0x1c405382590eb2 0xcb419787db09aa 0x47404f856505da)) (q (w 0x340d184f909fe 0xe5c05f80330062 0x1dbc1618027072a 0x10742d5835f06ba) (w 0x91c2c285810b12 0x8e02780230ece 0x13e2c4883f146d 0x1c635286e90d45)))) (q (q (q (w 0x65204fc4790cb1 0x2fe15482a703a6 0x65632e87790c79 0x111c22584770fa5) (w 0x85c13e82428347 0x7d60fa81ca848f 0xef447142a98332 0x19663c68682865b)) (q (w 0x196e08080f90891 0x196641786590d01 0x16c4352853b0d45 0x14ee29d86de8d03) (w 0x24612e809104c9 0xda36fc7590cf9 0xd343e346e98102 0x8a3b4c5890896))) (q (q (w 0x196c05247c78b7e 0x1f4e148832f1252 0x1ebe40c832d0f5d 0xb0c27c88231405) (w 0x252c5288243103e 0x1c9c10b88910cb6 0xa442c7876f0696 0x241c3e987468e4f)) (q (w 0x1ebc40c84ff083a 0x215a3e9c2910b1e 0xb0c3e98a2d0b46 0x46427f8a288fa7) (w 0x1f4c12181270282 0xa44162858f0ed2 0xa4013876f0e4e 0x1ecc53447278696))))) (q (q (q (q (w 0x1c9c2c284450896 0x1d9c3e3811b0b1e 0xe541af80270ede 0x134426e84d7072e) (w 0x134450a802306ba 0x8c1ae84d709ba 0x59c12e43978f8e 0x1c0d4805082cf)) (q (w 0xd3440f882d0902 0x285a028c4450896 0x6a6156875b1436 0xe5a393c0351039) (w 0x1592011c0230b8a 0x287a1cbc4f91032 0xda3adc21905ae 0x25542f547b39442))) (q (q (w 0x50408c88b68f8f 0x22b415b47d38432 0x1dbc496834b001a 0x22da15bc02312ba) (w 0x5b404f80370342 0x24b415b800d0432 0x27e08d80230ede 0x160422284690d01)) (q (w 0x9c15687d30eb6 0xd7c00688ad0052 0x27c4ae834b125a 0x46c3b782b709b6) (w 0x3204fc02306ba 0x27c266816d9416 0x8c3b7892d0696 0x123429d409f86ba)))) (q (q (q (w 0x1b2c35a86bd0d2a 0x92404d8242856f 0x27e3b3809e8137 0x26ea29dc1a70581) (w 0x229c35e475b85b2 0x5b23b3c6550cce 0x1dbc20e80230696 0x1f4e1ae84cd02db)) (q (w 0x154440eca5f0ca9 0xd2c2a8c633095e 0x5b404f835d09b6 0x16140b6881b0fa6) (w 0x16040118a0f0ede 0x1ecc0b18036813f 0x28020b6c2250936 0x101426447b38696))) (q (q (w 0x141c40e47d38802 0xd7240dca05104a 0x11123d9c7b3099a 0x8a3b6c09f0eda) (w 0x2ec160481d9486 0x69c417c037103f 0x2024479881d044a 0x1ece011811b0f66)) (q (w 0x111422383d1135d 0x1a0634086ac903b 0x212c51f483f88d2 0x212e011809f14aa) (w 0xdc0d088bb14d9 0x89408d898d08ee 0x27c0d180bb1096 0x20720d1c5c10046))))))))) (q (q (q (q (q (q (q (q (w 0x89404f811b0eb6 0x1b2a3adc0231096 0x1a0240ec6bf1052 0x1d6c23487b30346) (w 0x14ee112853a8347 0xace22582b309fd 0x28fc22089150575 0x1a063b680230236)) (q (w 0x1a043adc2250fd5 0x1a060d180230236 0xb040cf82db0055 0xf441598441122a) (w 0x110427b42b38566 0xace1598a3f0b0e 0xb6e45684410a75 0x1db416d809f0565))) (q (q (w 0x1a0408d80230346 0x27e2c685aa8047 0x20720d1c3f10019 0x206401b42b39496) (w 0xb6e20d834d065a 0xcb61a5881b0d49 0xd8401488070355 0x46c19682190572)) (q (w 0x15c41a0833d0016 0xcb641f84cf099a 0x112c15883411411 0xcb416b833f0836) (w 0x8c19f834105b6 0x11a41a58a60865b 0xb640cb81f487a3 0x170419685ca83eb)))) (q (q (q (w 0xcfc1a082db14da 0x13de2e3832d8046 0x10ac03989c90329 0x292c26a84c902d2) (w 0xdc20284f71456 0x16ac2c182b9032e 0xd2c015836105ca 0x11a419e800b0236)) (q (w 0x25741a082db069a 0x106c22580b5065a 0x13220cac023067e 0xae40d581e103ca) (w 0x137c16e85ab0b06 0x654014835b09ee 0xb6c19e800b0236 0x8c19f832d0682))) (q (q (w 0x237a0cac32d0b7a 0x138c0ff83330506 0xab4532882685cb 0xab62bb82e5099e) (w 0x136c38c827b14c5 0x11a42bb82ad099a 0x3441a680d50696 0x106c2258009105a)) (q (w 0x65419f834105b6 0x17042e5811b0046 0xab63cb863c81a3 0xcfc16d80d114d9) (w 0x1b7a068c0230682 0x18d42e383d109aa 0x16442de834d0896 0xd3416d80d50b56))))) (q (q (q (q (w 0x240ca80d10896 0x8c1a0833f0836 0x65624386bc81a3 0xcfc20d80d10889) (w 0x1fc42a840d18046 0xd8401481410696 0xd0416d84d90016 0x132c26b8023067e)) (q (w 0xb9606885c301a2 0x135c1b080270be1 0x106c19f80d105ca 0xaca172c0230012) (w 0xcf4005834b119a 0xb0c41142b38682 0xd8401481ab0572 0x9740b58a0309a2))) (q (q (w 0xd2c159821f050e 0x134c0d442878016 0xdc202828709ba 0x46c52984690696) (w 0xb941a082db01a2 0x8c19f841b069a 0x158a0d4c0d10b7e 0x1ea45184287880a)) (q (w 0xa410b858f0282 0x28b41b086df004e 0x284a196c34b1406 0xcb4268816b129e) (w 0x280c00580090566 0x292c3e2416b8696 0xa1c0b584dd09a6 0x34408d872708d2)))) (q (q (q (w 0x8c19f834105b6 0x3442df81a905ca 0x165c15880d48237 0x27e04f844b069a) (w 0x34404f811b0889 0x2420d833f0682 0xaf2011c8370046 0x85c518409f9382)) (q (w 0x3562cc833281a3 0x168208dc2f31461 0x2ec226416b945a 0x72a0d4c41b006e) (w 0x78c0d54287928e 0x25f2158c737057e 0xee401b42b38052 0xb962a588aa85b7))) (q (q (w 0x271a196c5890581 0xf4c233433d851e 0xfc415d844d01be 0xecc015433f817a) (w 0x106c2238445016a 0x132e113893487a3 0xad615a83b90899 0x279226bca5707e1)) (q (w 0x13cc15f44d9843e 0x138e47b84490b12 0x23227bc9c109b1 0x81c152408d81ca) (w 0x3b404640e58592 0x16cc0c887c2811b 0x2cc22340ed854a 0x22bc28180ec8aa3)))))) (q (q (q (q (q (w 0x123c25a40ed8592 0x15c60368240891f 0x17722bbc07f0019 0x97a2ccc45b08b2) (w 0x8142be45c393c2 0xb1c30c83070be3 0x3bc0ea888f005e 0x1e1c232850911d2)) (q (w 0x97231ac78907da 0x223a340c21704f6 0x23a40da83c9019e 0x1dcc3c1878912aa) (w 0xb4a36fc9331052 0x16c42da853d10a2 0x12aa169c5d50c26 0x169229ec3590a2e))) (q (q (w 0x177c309c45b0e5a 0x1ce438cc4750da6 0xfb61f687188edb 0xbd430c8213060d) (w 0x104214824f005e 0x106215857d01d6 0x8a183c1bd12bd 0x250230cc34b0f4a)) (q (w 0xedc1f142d185a2 0x16bc1f684b48f4b 0xfb6242853d12aa 0x121429e89550e31) (w 0x16be30483ed0e72 0x145e28b88c512a1 0x1084304c3cd0955 0x127430d471986b2)))) (q (q (q (w 0x1db61f6876c8c37 0x1a8c32685af0d55 0x8644d845af8b8e 0x1042da47b39232) (w 0x1f0e22d88468083 0x1023f5c67d10a2 0x16bc2d885410a86 0x214c1734041890a)) (q (w 0x10435142e79362 0x15041b584b48083 0x16be113833e8a83 0x149624f82250a49) (w 0x67c403c13f0395 0x3216fc2df03fa 0x27040e584cb0272 0x7f417d819f0052))) (q (q (w 0x263c015481b8566 0xb940d4481d8432 0xb9624e83bf11ca 0x209e40e83b709fd) (w 0xafc416c4cb1329 0x113241bc0b501be 0x13fc2c2883f947a 0x20dc23383b7115a)) (q (w 0xda41bc46905ca 0x34113833f07e6 0x37405a844d077a 0x119c1db883e81bb) (w 0x69c0d28a3501ba 0x37623482e5106e 0x110c2d982f70581 0x161427d84ff0a5a))))) (q (q (q (q (w 0x69c51a433f8b12 0xb9406e88f7067e 0x37602084691036 0x1a52172c3b71159) (w 0x138a19fc6b50fae 0x16842d1844f0586 0x200405a833f0a06 0x136c06e85030a3a)) (q (w 0xe0206ec4690082 0x6740e540118022 0x120c2be41398272 0x6c40cc84fb04b2) (w 0xfce10387bc8703 0x4e2271c7750ccd 0xa1a174c00d05d2 0x111c05c88430332))) (q (q (w 0xa409f82e9083a 0xacc17d804103fa 0x27b40ab8a768333 0x14b433e86d90cda) (w 0x67624f819d10d2 0x2e44db83811085 0x3420e844712f2 0xbec0128199033a)) (q (w 0x37423480410566 0x19f43d6865c8173 0x2c24e89dc8333 0xa342138710833b) (w 0x1a8c346848506ae 0x136c22785a50586 0xabc2f242878082 0x1c4428c81370c0a)))) (q (q (q (w 0x145c1ab810f0ee2 0x1a8c346800d090a 0x8a40ce8171021f 0x2cc43e413789b6) (w 0x2ce20e8447088a 0x11a40208287026e 0x3b209bc0b901ba 0x43c10382cf07da)) (q (w 0x2cc006849f0d46 0x4dc0cc844f0cfa 0x11a402084db02e2 0x1aac06e80b9033a) (w 0x2e6457867c8167 0x223a059c5730165 0x1db206ec1d5055e 0x25543888771036e))) (q (q (w 0x3b629e86af0d22 0x141c3b886df0d1d 0x142c06e40ed81da 0x1e2447483570a12) (w 0x1af434a833f0f0e 0x10426d80ed0d6a 0xb7a059c0b30c66 0x136c34640dd8a3a)) (q (w 0x15fc12140ed8082 0x9c4fd82d7051a 0x16d429682f70f66 0x86438881270b62) (w 0x104076848501ba 0x1faa06ec6a30166 0x145c24287710a32 0x2cc076874f0b6a))))))) (q (q (q (q (q (q (w 0x37635586a301ba 0x15f4076c22f0849 0x12141ab87110cba 0xdfa087c4db0d1a) (w 0x18ac2a283ef07d6 0x16d40ec88a50bba 0x197c16782d10b62 0x374087868f0d6a)) (q (w 0x2cc02084db0ace 0x27044d840dd89ce 0x12b40da85a2821f 0x1ed434841378a32) (w 0xbdc47a8670836f 0x16d41b2814f0292 0x10bc03987890e92 0x6de0db874f06ce))) (q (q (w 0x1e0c067822b05a5 0x12b41aa81370ee6 0x6dc34786af0a0e 0x2cc06e82b70c66) (w 0x1972020c04109b6 0x102059c67d040e 0x176c00840418b8e 0xa3409f81848023)) (q (w 0x11143c8844881bb 0xa1e0f182ba836f 0x173215bc225057d 0x84e2be82150426) (w 0x10435642d386a2 0xb7e28d82e48083 0x36e06c80db0489 0x1a9a0aac15513d5)))) (q (q (q (w 0x286c35542e5911a 0x1772174c0410d4e 0x6d422d88bd05a6 0x168a169c5a30b42) (w 0xb4a115c6690456 0x8a4169c5a10792 0x1cd4162850d090a 0x1b2c35b80410d8a)) (q (w 0x121439a822b05d2 0x1b14365850d0d6e 0xaa115c04105d2 0xbdc49142c5827e) (w 0x291403686dc85d3 0x5ba19fc5910b56 0x374154882b0272 0x1bb42d4813f03f6))) (q (q (w 0xaa6176859108ba 0x42c07089390fe9 0xcfc36e821700da 0x164400a82a90b56) (w 0x2962154c28d05da 0x1644376845f027e 0x20721b2c28d05da 0x321b3c0b51006)) (q (w 0xd9c035879f077e 0x16ac28f86dd0a42 0x254a1b3c2ed0b22 0x86c1b3437f8a06) (w 0xbb42c882430482 0xe0638786a286cf 0x49c121858906cd 0xd942d585030702))))) (q (q (q (q (w 0x138414684df0552 0x8ac2c882ed0082 0x7842d481ca8553 0x20ac121821b02de) (w 0x1bb409f81fb01ba 0xa34176859108ba 0x5bc0f383328703 0xe740fd80dd0132)) (q (w 0x1dbc1ea83430a4e 0x1da410d800d12e2 0x91c1218241043a 0x16ac3f0837f1116) (w 0xbb414680150702 0x1a921c0c6330b22 0x90c3b483a709d6 0x140c3f0837f0eae))) (q (q (w 0x29741c083650b56 0xbb414682a90c66 0x164402084df09c2 0x4fc12142a98456) (w 0x14cc30c873c86cb 0x15a4204837f890a 0x10435343818a66 0xfe43fb84fc87d7)) (q (w 0x5244b88417030a 0x14840fd874506fe 0x54154845d0dda 0x138426f822b052e) (w 0x1d2a1bfc3eb0082 0x1ebc4b8839d06c6 0x8c2d5857f0b02 0x138426f822b002a)))) (q (q (q (w 0xdfe1bf83eb0082 0x541bf85030701 0xfac02084e109be 0x15fc2c2805086ff) (w 0x8c1f1840d072e 0xbc4492845d076e 0xdfc16e872105de 0xbbe02084df0456)) (q (w 0x197426587750cf9 0x6143fb86e7001a 0x1bb429081fb0272 0xb9c33e42f1852e) (w 0x197451282f70eea 0x16ac2c1848505cf 0x1f94387437f8f4a 0xbc41bf43818a66))) (q (q (w 0xbc63a28149090a 0xbc4390845d0f49 0x1d140a483810a06 0xaa41778399072a) (w 0x137c1158297002a 0xbbe1f5804109c2 0x5241c085050d49 0x137c14b80150e8a)) (q (w 0xbbc1f5804109c2 0x49c3f381ca85df 0x1e12178c1fb0f6e 0xdfe48d878d074e) (w 0x18f2177c2ef0d45 0xaa4227865d0b9e 0x1dd4341438185de 0x160c17343eb8cc6)))))) (q (q (q (q (q (w 0xaa41c084851062 0x142173c0410456 0xe5c2bf8585141e 0xa41db87a5081a) (w 0x137c1c082e7004e 0x146011822b0082 0x1a8a173c8b50c7d 0xbc4330405180a2)) (q (w 0x18d42d842f18cc6 0xe0632186b904ea 0x4441a881d11109 0x1c243da88e910da) (w 0x173c32085050efa 0xe04088c74b0e8a 0x74652e89bf05e2 0x7441f581110cb9))) (q (q (w 0x117437686a314ba 0xaa411584e1089e 0x104028863305de 0x340c886fe83a3) (w 0x106c20e87090e8a 0x49c1bf85850b12 0x198c3308505095a 0xe0652e838085e3)) (q (w 0xe9c20483e31061 0xdfc48d85690b02 0x1a9c52e86a50a0a 0x104011805103a2) (w 0x4441c040518456 0x197a088ca5d0cba 0x1484319811105ce 0x2152088c44f0dda)))) (q (q (q (w 0x1d2c09a83c507ce 0x14cc38789510ad2 0x8cc30a82d483a3 0xd64371829f0bca) (w 0x1b74063859d07d6 0x190c256813504ea 0x197424289510a06 0xaa417780510a06)) (q (w 0x19740e880410456 0x14428186dd018e 0x137c1bd822b0552 0x121417842338082) (w 0x102c0f9862685cf 0x1d2c3a281cf07ce 0x7400f856b0ad2 0x1a9c52e817103a2))) (q (q (w 0x140c1198a5d05ce 0xaa417780510222 0x138426f837b0456 0x1ab435486a30082) (w 0x7e2bf8244803b 0x902020c41b0c35 0x14614980a30306 0xc6c088c5250019)) (q (w 0x1a1c3bf8676839f 0x7ce20e85ae83a3 0x6de01383e1036d 0x19ca115c1fb0665) (w 0xa344c442338efe 0xa3409d82408553 0x22bc169895085cf 0x1a9c242850d0e6a))))) (q (q (q (q (w 0x292169c6a30cfa 0x18c207ac0f501fe 0xc542dd42ef877a 0xd661de860c85e3) (w 0x321bfc1bd0dcd 0xe0620183ff0692 0x91a1cbc27f0109 0xf2430443c5827e)) (q (w 0xfae18f85ba87cf 0x321f6c3ff0781 0x49c3884427822e 0x137e38b8243085f) (w 0x1a5a177c1b705dd 0xf8429544e186ae 0x142e0198a7489d7 0x1ba28cc1e702dd))) (q (q (w 0x71c4d38243008e 0x80c37b8244808f 0x114069806e8a8b 0x23b42138746808b) (w 0x15ce10b841d0836 0xe920e2c1c50055 0x16be2c0896f12ea 0x1aac35182e50d59)) (q (w 0x176e2df85c905cb 0x181640c890709fd 0x176a304c3d50a4d 0x53425b45db8b8a) (w 0xa5c4b1414d8a6a 0x1b4c0a685cc896f 0x243a0a6c5df0bba 0xd44cb40f181e2)))) (q (q (q (w 0x185613d8a408a6b 0x20ea027c585009d 0x85c4934619893e 0x189e2c78a1c8c37) (w 0x372315c49b0f1d 0x15740e740dd83f6 0x18d600589a0839f 0x1cca31fc21910c5)) (q (w 0x8641584641804a 0x15ce2c085728563 0x46a321c7f71161 0xb8430d411b8b22) (w 0x186e175864085c3 0x46a320c6430289 0x1454489411b842e 0x197e1ed84168c87))) (q (q (w 0x120408080f70539 0x10c400a84dd0c72 0x246c28483a8853b 0x62c0ee816e8753) (w 0x176c35441dd831e 0x19a603c87d48cc3 0x149233bc49d127d 0x16d42d882f70a5a)) (q (w 0x1b7e15984ea8d5f 0x73c24e83bf0a01 0x6a20e7c55d034a 0x2f446941a9877e) (w 0x5ca0e7c1cf044e 0x17642ee8013025e 0x4be1b4848e8027 0xaf20dfc1bf0355)))))))) (q (q (q (q (q (q (q (w 0x13ac37d42bd887a 0x6944fc448f8a56 0x1f4029454b8a96 0xb7c48c45d980d2) (w 0x152401b80bb057e 0x127c0d3854b13f2 0xd443ae42df8432 0x152e2e282e48a93)) (q (w 0xd8215ec2bd14b5 0x72424746e387be 0xe841a089688393 0x1a343e486a48683) (w 0xf5c20b448f8d4e 0x1a9237bc3a30742 0x1bee2d185078a0e 0x632143c287057d))) (q (q (w 0x1c3e0fc86ff82b6 0x14ae01380250a55 0x6a601880330351 0x2ec0f9853b0019) (w 0xf4400641a98352 0x65e1f881a1032e 0xcb60cb832d088d 0x1d42390c1c70289)) (q (w 0x20b41434733844e 0x13b624684ec8e6b 0x100e26184030989 0x1cf61ff83fb0981) (w 0x1d1626288990981 0x117c36e819f0579 0xaf622e89bf0dda 0x1324464811d103d)))) (q (q (q (w 0x58c08e882e8e8f 0x21c435641638986 0x18d61b886348e97 0x1d3e2ed83f11111) (w 0x14962928559006d 0x110c15c83e30389 0xcb40cb804f016a 0xd742c587470ac6)) (q (w 0x7162ed8917001a 0x1d46269815d0989 0x131426081e90ac5 0x6a447980368ebb) (w 0x155c17d81108edb 0xb6c222411187e2 0xb6e01a80330836 0xaf640482bd0dbd))) (q (q (w 0x23dc16c875b0019 0x7d23c1c3f105f6 0x1d4415c81430a46 0x17141e8834305b2) (w 0x246c3524143832e 0xa4320852d0d4e 0x341e0870302da 0x1e0c01b8143122e)) (q (w 0x111422383a70176 0x28ea0a1c3f10bb6 0xfc42ed81a90a4a 0x7120b6c1430b8a) (w 0x16041f8841906ee 0x5b429181430836 0xa640c641978b8a 0x270416c8387028e))))) (q (q (q (q (w 0xcb415c844305ae 0x158c0ef804f03ca 0x13443ae8163097e 0x5b40068523032e) (w 0x176c0a185890836 0x1322027c5c507e2 0x18ac26989c11256 0xffc39e83af07f6)) (q (w 0xb0c37d4143806a 0x13220b6c6ab028f 0xac1f183f907ea 0x5b43f982b90336) (w 0x1714291891706ba 0x195443b8666832f 0xb0c35286fb0d86 0x1c1c21387f30fe2))) (q (q (w 0x65c26883730806 0x340a18449016a 0x1d3c027811105b6 0x13e2ed83f10b8a) (w 0x176c2e286df0ed9 0x1dcc3554111809e 0x168435541438d4a 0x13c2278142832f)) (q (w 0x65a088c1110b8a 0x176a0cbca2d089e 0xdd40a8419b9112 0x28dc006896f02a3) (w 0x1fca0e2c19b0bb6 0x165a0efc5c502da 0x100c0b682bb0876 0xaf40e2822503be)))) (q (q (q (w 0x7cc0cd804f0222 0x13e2e485db0b8a 0x44620e82270e19 0x1d1439f87010985) (w 0x77e1868a268337 0xad400641e5809e 0x44651b81110e1a 0x7120fac3750691)) (q (w 0x28dc088844d017a 0x2332088c04f03ca 0x4441ff873d07f6 0xd402785db0612) (w 0xfec315411183ca 0x155c38541c587fe 0x16cc3564299877a 0x1a9c42e86a4856b))) (q (q (w 0xa6c2ff42b98f8a 0x1d8c29682b48537 0xa6401a80330572 0x134415c42b58bb6) (w 0x4442e28299056a 0x79402782f70bb6 0x6ac06f84ca809f 0xf4c2e282b308ce)) (q (w 0x3405e83f1089a 0x161424c849b092e 0x176c0f28035009e 0x158c3a3404f8b92) (w 0x2c0038031061a 0x6ac26540df844a 0x6fe0df82c08223 0x11041df81c90e69)))))) (q (q (q (q (q (w 0x23cc2ac81a50a02 0x13441bb883c8393 0x684160819b03d6 0x101426041a1806e) (w 0xad624081e58802 0x120215cc5db009e 0x13640b442bd82a2 0x1204393816d0fa6)) (q (w 0x13c15e800d017a 0xae4291802309a6 0x8942cb42bd8bb6 0xafa15cc2b9057a) (w 0x6843e9811d02da 0x106c20e843f001a 0x13c2ed82b90b12 0x87c2cb41a18b8a))) (q (q (w 0x72426987d302d2 0xad40e480370b8a 0x176c02781a10b8a 0xad414c8036856b) (w 0x171402785db0392 0xa6424041c98342 0x72420d841d001a 0x68602785db0342)) (q (w 0x1d741a181970699 0x6fc48b85c50066 0x176c01881030176 0x6aa0cbc04f0342) (w 0x5b445080d50376 0x171407b8031032e 0x35602781a10206 0x89406f889d02c5)))) (q (q (q (w 0xc401985630016 0x6fc2c480d481bf 0x2ec01885db01be 0x35602781a10206) (w 0x26cc14d85b10c89 0xd241ee89c109ee 0x14b405d846906e2 0xd3415984eb09f2)) (q (w 0x6842ed81030b8a 0x37e06a83bf009e 0xd3207bc5b10d59 0x1541db816390f6) (w 0x341138053021e 0x35429d810101be 0x13c0d081030176 0xd244cd834c81bf))) (q (q (w 0x1540b1410f877e 0x89c399805309ea 0x404260810f001a 0x2ec06a853b0bb6) (w 0x13c0d080df0206 0x13e429680f682c7 0xd0c1a682b309d6 0x11a406f816306ee)) (q (w 0x68406a85c50066 0x13ac27c40df809e 0x43c1a684bb0566 0x165c113800d077e) (w 0x176c2e280df09a2 0x40c05d80d50a76 0x14ec51b804f0342 0x68405d810301aa))))) (q (q (q (q (w 0x89c0df40d5809e 0x35206fc031001a 0x78439940d58b92 0xc941598110821f) (w 0x2f426b81bf0b8a 0x161c0278727001a 0x35424b849b0932 0x40c06f41118bb6)) (q (w 0x126c24b81110176 0x176c02780d50932 0x341b88816809f 0x16fc02740d58ac2) (w 0x4462ac850081bf 0x1d120b1c9d50c59 0x278a0b6c73d0686 0x1e020cbc15f0516))) (q (q (w 0xc7c53341a18ab2 0x8961a188168393 0xda113c1090f81 0x16aa0a8c49902a2) (w 0x29ac33e428b87aa 0xad618b89908533 0x7f40c781c70af1 0x7f409f818e8573)) (q (w 0x7f613f825e831f 0xd2215ec4d5030d 0x138c34342db86e2 0xcb614b8810864b) (w 0xc7c0b0822104c9 0xc7e24b876282c3 0x1a9432e88770c99 0x10a41b184c686bb)))) (q (q (q (w 0xdde1ae84d502ba 0x102a1c3c4d511ad 0x1c541d489570dc2 0xd4428486a30dfa) (w 0x99433643a78efa 0x15f40a4814f0406 0x1c4246836b06d2 0x1922038c0730d46)) (q (w 0x854106812b0392 0x14242be83510406 0x4ae24387b70efa 0xd240f084410581) (w 0x28dc444800d0992 0x20f410c86db017a 0x2f41bb8650817b 0xe1c2918a2d0046))) (q (q (w 0x8e234842906c6 0x8c06a810f098d 0x10a41b1883d091e 0x15842e0831708d2) (w 0x170424740238b7a 0x1d9c39181d0817b 0x4ac33e40d5832a 0x208c39686a70d4a)) (q (w 0x16f418b8a2d01aa 0x10a40398363070e 0x15842e084690856 0x1a0a011c023017a) (w 0x1c421440bd8466 0x11a435386a50856 0x8e2e08023062e 0x34212834b0081))))))) (q (q (q (q (q (q (w 0x18f201cc0390076 0xa643cb821d13de 0x110446486ab0cda 0x13ec2808503077e) (w 0x20f447e8a3703c2 0x10a4215836300e6 0x73c23c847708d2 0x8c24b85bd0aba)) (q (w 0xec3dc807a8077 0x8c24b855d08d2 0x10a4334842a8077 0x19f4106857d0922) (w 0x73423486a30cda 0x1c601181cf0076 0x167c22d82730251 0x66432e864d0a26))) (q (q (w 0x1d340d880390532 0xd8c1b4807302c2 0x19f435384290856 0x16f40e786a30d56) (w 0xec33084690b82 0x682011c02300e2 0xda01cc49709a6 0x8e23c84770046)) (q (w 0xee20d834312fd 0x13ec4d285a90aa1 0x27c2038c41d092e 0xe5c132407b92e2) (w 0xe9a06ac21704ba 0x43e31986a50f92 0x1a9a094c0230569 0x4a4087c439021e)))) (q (q (q (w 0x154c2dd412b839e 0x4ae095831b0046 0x19f429782a30e11 0x1aac41186a70d4a) (w 0x53e35186330afa 0x58633e88490cd9 0x1a8c0a7855d07d6 0x4a4011812b0b7a)) (q (w 0x12340e841298b82 0x1dfc336412b8d7a 0x1dc47c414f8cfa 0x7f20ccc5e90b9a) (w 0x53a0e4c2170102 0x6aa0a7c6a3091a 0x18cc05e41ab837a 0x2ec18e82ba817b))) (q (q (w 0x15fc24d862c837b 0x66403b8254839f 0x6662f085dd000a 0x6f40df81650fb5) (w 0x6fe18a821f0176 0x17c20e8c5bd0d55 0x1a9432e81fd890e 0x6f401b42558cda)) (q (w 0x157c12a82d70432 0x6f601181290fa2 0x19f4336898b0d49 0x6fc01b41bd837a) (w 0x2ce0598776837f 0x3e42b987bb088d 0x2cc13d87230392 0x6fc18a86a5006e))))) (q (q (q (q (w 0x157c0e881290046 0x1a9c0de802305e2 0x159c08741bd8b82 0x1704353410f837a) (w 0x4ac35a410f821e 0x53e0a786a48257 0x6f625b811702dd 0x6a409488e1006d)) (q (w 0xc3c2de8023021e 0x1fb419080368353 0x47608e8168837f 0x4a4011896d0fd9) (w 0x1d4c1194169821e 0x58435141c9890a 0x5a60b481a902c3 0x1c5422d82150299))) (q (q (w 0x14543a9853d0afa 0xdc353848501c6 0x1a8c097867d0d56 0xc542e085bb0a5a) (w 0x4a40118169037e 0x38e2de81a9021e 0x4a628a85990c85 0x28442687f50865)) (q (w 0x4be14280810212 0x125c40485c105dd 0x38c1de855b0066 0x8c08781a90b7a) (w 0x238418a81a902c2 0x672011c10f01c6 0x22fa071c2b309d6 0x1f742b4410f8a26)))) (q (q (q (w 0x7c42f4414d87d2 0x5a632c86be82c3 0x11a4356878d0d49 0x93c2be41a98046) (w 0x19cc23485b50856 0x1ae424380230d8a 0x7f433141a98352 0x6720dfc6b90ce6)) (q (w 0x15c11a419d86fe 0x1fd202bc2750416 0x7c603e81d18212 0x2220fec0ff0645) (w 0x9561bc82338012 0x22409d81570315 0x2f2132c00d02af 0x95205ec1690f6e))) (q (q (w 0x9560b780350062 0xa664a389f30055 0xe8c1d0810b07ae 0xa8e14b8015100a) (w 0x7dc0c6873f0665 0x5ba15ac0350062 0xad40c6833304b6 0xaa42c0834884b7)) (q (w 0xb0603f8217001a 0x1343b2844d08c1 0x24e404480e1043a 0x105c01983f70582) (w 0xb0604a82970722 0xb04177c7cb073d 0x3840ff844f00f6 0x544a3802b04b6)))))) (q (q (q (q (q (w 0x4fc0498095052e 0x5ba160c9390276 0x7fc2bc818d03d2 0x3410e876505ca) (w 0x4ec1cf835b07be 0xb9426d84130f9a 0x5410e807f0eca 0xe7a18dc093052e)) (q (w 0x5426d84130f9a 0x6043e689f4863b 0x162404480ff044e 0x5417687650c2a) (w 0xc6c0068093052e 0xc7417243218276 0xc6c006832106b6 0x26dc2bc431b8276))) (q (q (w 0x3425081f11002 0xbac18d84130f3a 0x12dc08b825b128e 0x540ff84db1242) (w 0xc7604a8093052e 0xc862c3876505c9 0x89c0c087cd0581 0x185410e808901fe)) (q (w 0xc6c17289470eca 0xa5c049831d0642 0x90417682e48583 0xa5c049831d0582) (w 0xc6e4bb85a48583 0xb04011831d8d56 0x5aa190c2ed0586 0xec4095836992ee)))) (q (q (q (w 0xe641c6802b080e 0xdc49c825b01c2 0xc5c18c83150652 0x4fc17385b90b6e) (w 0x16f423085c10482 0x1004177412b8046 0x5ae0b589d707ee 0xdc09781c90d45)) (q (w 0x1aac4bb867d02d6 0x4ac199818103ee 0x16f42e082410046 0x24c04a80150642) (w 0x4ae16082970862 0x24e407c817501a9 0xc3c39b83330f7e 0xb0419082410256))) (q (q (w 0x35604a8093052e 0x1f400688890495 0x7a095c9ab006e 0xc640448763043a) (w 0x4ac0ba83330b6e 0x544c28095056a 0x13542388093052e 0xc6c506401f81aa)) (q (w 0xe7c1ef8579025f 0x27341b9840d063e 0x4ba0b5c023006e 0xc6408085c10fda) (w 0x13540c6815d02d6 0x5d4095412f8046 0xbb44a3812f03ee 0x2614093801f0586))))) (q (q (q (q (w 0x35426a8297002a 0xb0c176831c803f 0xa5c011801f0482 0x112c18e401f8126) (w 0x172a095c76f0586 0xdc2bf84c10a9a 0x1d9409582b5048a 0x8740f8804d0096)) (q (w 0xd6c1c183dd001a 0x544c280950862 0x35400f84d5052e 0x10341cf404b8126) (w 0x1312097c3730257 0xccc1b8816b82ea 0x1f407f800d1112 0x25412082b5006e))) (q (q (w 0x135414b8015130a 0xc7204ac09301aa 0x22241b889f50836 0x6320e4c07d001a) (w 0x4ba125c15d03ee 0x35426a80150096 0xe7c20885ca8097 0x2410e876506be)) (q (w 0xdc1b9876b0112 0xaa2160c4d50496 0x5d4262857f0b0e 0x12c4a382c10482) (w 0x24c218803706e6 0x35426a824b003e 0x251a00fc015052e 0x25416182ed0392)))) (q (q (w 0x13544c2801f0066 0x7e14b801501aa 0x12e4a3822b0055 0x1b41d183a107ae) (w 0x424006880506e2 0x261400f807d01fe 0x25626a8297002a 0xfe41a087430111)) (w 0xdcc15183a300d2 0x13541258095006e 0x25600f8297002a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,92367500042293),(2,218257487577106),(8,14462607681895216250904),(9,7869763114865550529410070061744152),(14,1144050660432199899),(15,8006792251032191836311),(17,2089179),(23,222656339492894),(28,1121525515335098537),(29,67103463558839744693780626),(31,1270064574820999191),(32,1058466322244468931),(34,10403119253),(35,604186374962882274493014966424),(37,61662227391855946120822940),(39,139654688628923),(40,576945347238037414244772921492),(43,544964694386090003),(46,4611938249145994944537),(56,626469599635679657752752636051),(61,8855482102108055453832),(70,427872753006354440),(72,7010587004609114611861),(74,8523301085096059281559),(77,73752481730196617297166489),(79,918838790138970266),(89,12483723371),(92,102262970875957),(94,628946084140262214076398813220),(95,737844302162181460226912567322),(104,73751411796522343066730642),(109,9002839869819446370461),(110,815246651652620424),(111,16711901371),(113,76171182131344441756639418),(114,562984042241630250),(115,14027415752),(118,37386952532005),(120,119857573224594),(122,7969853728537095381128),(123,17046552670),(126,122608030015637),(135,8389533773),(136,8671010170415783207082),(138,1342132618984276011),(141,76472085186465617415471250),(142,819750801170038951),(143,9002839869818708189336),(145,71939794188730202393526444),(148,213313645322299),(149,70125335413043445706031240),(151,70126220865768382243831944),(155,8389410861),(156,71335294173751263377039523),(161,16913350748),(163,15705022589),(166,62129789829199),(167,128658297012406),(168,69823546702512806597869726),(170,6789190041979644567688),(171,4705974644691773629529419974590600),(176,14352075838988166176798),(177,604170356437490934879188353170),(179,8523251547150365376687),(180,76775645036628912779378782),(181,70126220951332925262340261),(182,8560329705973593170078),(199,72846340749793457857699976),(202,138554169589859),(203,75264192600716638376313001),(204,1541626554889703464073367184982044),(205,8560329705973794463902),(206,8707921669112951423141),(208,8671014676765800259753),(209,8191345281054606319778),(212,1080992568396439734),(213,1053937981793280162),(216,100617059377302),(219,71637046152936537535758494),(222,4706088541220496656489365472862361),(223,1080992565644656752),(225,1080961229026295973),(226,1040445327000658083),(231,69823841733316148160954516),(232,60755311598649999612887188),(238,574473698252265855907775398024),(239,13825990843),(242,1044962122311393487),(248,60755311598649999612870803),(249,9298158932676165722259),(250,69823804956935886315487427),(254,9371806279240076607639),(260,30789882634260),(265,213861588811835),(274,1071984270166810819),(275,7010609521507941212313),(277,7010609525906256240800),(281,107214598815895),(288,846777897163456660),(291,9002857885317668872356),(293,8560329682881969725576),(296,69823804902848700724215863),(298,8486398590299007107223),(300,102266796671027),(301,38552277297492472051428280274001256584),(306,4705999404399696450725256631566472),(308,30240126869529),(323,846779546229661850),(325,9335151500566149554364),(332,7527100343922078220436),(333,1121530463137636505),(334,9372067508360704237721),(337,574469467639158567403231846548),(342,10201317431),(343,557085),(344,70729097265500169176367258),(345,16913244333),(346,70124634342178756970676360),(347,846779545692692634),(348,596759038582046463027678879880),(350,69822882502621565881204900),(354,918833841128644764),(355,32439351549981),(359,8389042221),(360,8389042205),(361,131956831895677),(365,69823804956933137469309123),(367,8892389109849510027427),(368,102816619602077),(370,139654890127590),(371,846776247090700436),(372,1139513522210029631),(376,140203706269879),(377,139101912670389),(378,3800349060048760324114),(380,1765453939111059511),(381,1058467972988494019),(384,572025879736836155),(387,11476992165),(402,1135009372759359586),(406,7969898756287098986646),(411,4631060530),(412,12027736557651680100423),(413,6693457642115383086335111113244739),(414,9002929941811993870489),(415,626468692387718947242868285593),(416,8560311686077391356040),(422,990912328639266975),(425,1099007515789025443),(426,68726054035529),(428,8781708649257691111597),(430,128654941421681),(434,73751411801025943633764521),(435,626468692387858574774638125220),(436,1135039063197958269),(448,72241656596165144261968018),(457,76775645036628912779280452),(469,6693457643626835562802872377180227),(482,9002857885317668905129),(499,6577430605),(500,62129655504975),(502,1076488967493869762),(505,6912696373),(513,1044962122311262374),(527,4685738737890257944601),(531,106663836426386),(535,11073765449),(552,1099002568590680211),(562,7181082669),(567,8560329705973391835302),(569,8523751503),(573,17047478490),(575,9003069578141601644725),(585,7181197362),(593,8389361714),(594,7315275813),(595,6644080660),(603,8560194570494699405465),(620,103366643867802),(623,9002857885867424104521),(624,139651399532613),(628,1085496718383702214),(629,1135039063399309484),(630,495455339820146730),(643,15704498285),(645,1144046262788341919),(650,68727060521005),(651,8389451853),(652,1035932929870848162),(657,138554573168874),(661,138554573168797),(666,932356736383549611),(670,8389410893),(672,69825901379663),(674,9002857885867424055347),(676,218257689075763),(677,139654688800998),(679,132507192058014),(696,6936804533563037032601),(699,873798943896707223),(726,98967321829435),(727,5111773883283580249216887905919112),(737,927842690590458006),(743,6174449689),(744,216058464321554),(745,26374594578),(746,220457182003228),(747,224855362748446),(748,63475284052850869712134291),(749,2040038),(750,213310356422684),(751,216059135492124),(752,217708402933788),(753,220457316237342),(754,222656205258780),(755,3219755),(756,213860246470686),(757,2878034374362090684444),(758,217708537167902),(759,3252501),(760,6577119285),(761,8892186430823445373088),(763,22971509232241996432949276),(765,73751264213560905069519000),(766,23576045938027306682605586),(769,139100771770522),(770,8707921672961711882405),(771,3252519),(772,1080994218401947820),(774,1071985919098699949),(777,1024029),(778,139100503318676),(779,2877975834164675854366),(780,8892402629444485013660),(781,1098977826156290201),(782,3252551),(784,3187019),(787,9187325324955051434148),(788,68727060521013),(790,73751264213560905136619668),(791,33854018603831621241389086),(792,76171182144862937689981130),(793,15705358435),(794,70126220838741285646262440),(795,819747501359702073),(796,8560293671679284551816),(797,837769596450357306),(799,71637488735172821102379162),(802,1144014371111813214),(807,17046421566),(812,8855491099960185708638),(813,990912328102043799),(815,131957301846222),(827,1099007516393103538),(832,104465887043750),(837,119860189937733),(855,1058448727709048926),(857,9372081032906099441784),(870,73751264213560905203736724),(871,8523301092793580413097),(872,999919527357079706),(873,215509513912350),(874,2877989338365145890834),(875,1638469),(876,69826370822199),(877,104466155479194),(878,139104127639708),(879,138554573168861),(881,15906439365),(882,2804202360970796040210),(883,1062978719374139562),(884,927842140230459543),(885,7382818854),(886,139103053766828),(887,1099007517198532786),(888,279253966913945625),(889,846779546229530778),(890,1040435979809603753),(891,72544109439018734414512264),(892,12080840725),(893,15704498236),(895,70124486763723117825433736),(896,131404995747998),(897,1121520566123536562),(898,1085496718316355754),(900,62129789820970),(901,1071985917487964323),(903,72846340749794557503545480),(904,6577266724),(905,1121496924677259414),(906,6913015887),(907,1466466),(908,802893),(909,69826572509246),(910,1121523315305259177),(911,824258248953872534),(912,130304208838818),(913,104465887043734),(914,140200283381914),(915,17047478447),(916,102816686727318),(917,1139515171880214682),(918,499741),(919,1040463),(920,12818833502),(923,855787295844245658),(924,8523472958),(925,8523489359),(926,1044962122311262411),(927,113262516822174),(928,1040432131384615062),(929,8781695141208057634985),(932,6912786470),(933,139654084771951),(934,140200014946454),(937,8389533788),(938,562984042241630234),(939,1098981125765111972),(940,139650057699387),(941,1058450378654703779),(942,628946084140271246017618886854),(943,16040058974),(944,1139540462862303413),(946,1139511872942653588),(948,8117553791813754970268),(949,8560329682332281020552),(952,7248560201),(954,6577152053),(955,876594),(956,4563836953),(957,1630230),(963,69826169856038),(964,69826169856070),(965,7248633892),(966,69826572542046),(969,753737),(970,1810505),(971,6308683801),(972,252230719546662932),(973,9002857885317668946084),(974,8560311681679344820360),(975,8117553796212875280533),(976,1071986469458731210),(977,252230719546621977),(979,7969930299079226622021),(980,12684599404),(981,69826572509278),(984,65289410679062857379946644),(987,7584178212),(988,1630302),(990,843826),(993,8389091357),(994,9372081028507650031742),(995,38387195153366215794343964),(998,1630359),(999,571989592027619350),(1001,1040455773703495846),(1004,100617260621977),(1007,8523276319),(1008,131957302050973),(1009,8523251547150365376681),(1012,855787295844245674),(1014,1148547113099706558),(1015,71939646596718675664232473),(1018,60755311598650549368701076),(1020,8523571270),(1021,571987942693027887),(1022,1067481766225600674),(1023,8670825501939333480621),(1024,132507057873052),(1026,65289410679062857581273236),(1027,71333560148283137287602345),(1029,8523571262),(1030,65289632134584929007206536),(1031,8670969634721743126735),(1033,127006143865001),(1034,8633891473697612832933),(1035,1071984270166769859),(1040,69825297080375),(1041,131957099831356),(1042,7248633924),(1043,584378731273516561667997401258),(1044,126452226678852),(1045,1098990471546839204),(1049,8892402627248079315142),(1050,581901641568073349944506171554),(1052,8892402629447102578844),(1056,106663500767381),(1057,71032583247640517277892755),(1058,17047437407),(1063,102266125508775),(1064,38386272807148185243189276),(1065,9335110951675620638893),(1068,69825297080351),(1069,572019281995718711),(1070,69826572542014),(1071,131956831412335),(1072,572019282264154167),(1074,59378191736873),(1075,69826572148783),(1077,7248355364),(1079,598036),(1081,1220676),(1082,26374193170),(1084,13624737991),(1085,1810452),(1087,12027736546106405306390),(1089,8892389116999288766630),(1091,127008828309650),(1092,15504007314),(1093,1098981125563646105),(1094,69827377897575),(1097,434211),(1098,70126184012814281074090120),(1099,138554371817629),(1100,131405465313438),(1101,310772565826306066),(1103,26106159122),(1105,59380205002793),(1106,8389238857),(1108,3355746324),(1111,68726724976693),(1113,8781690615065019236521),(1115,855786745685754026),(1116,1139515171880190122),(1118,2804179850670448672796),(1120,1024077),(1121,4575134837390646280220),(1123,571987942693027871),(1125,1751970081485447198),(1127,69826572541994),(1128,534845714274290528294783828104),(1130,71335294362929935181734050),(1132,8389353492),(1133,8389353532),(1134,69520023853916902279889046),(1139,8523571222),(1140,69826169856062),(1141,860288144343490706),(1143,8389353540),(1144,10403119255),(1145,1062978720179380399),(1146,855784545857093782),(1147,71032583247640519694049452),(1149,75262569062031781549850772),(1151,544968543952085028),(1152,604171565474004530247731839138),(1153,8523726939),(1154,121506236637330),(1156,73752260351253334273065112),(1157,6912663605),(1158,6577152035),(1160,76775645059173299799933110),(1163,13020651699),(1164,112162871140533),(1166,107212853936277),(1167,100064081854523),(1168,72845197051658138817970329),(1169,1139515171880214698),(1172,65288783480752204265234568),(1175,1144028117624897718),(1176,8389492827),(1177,8389484580),(1179,126459072594119),(1180,12215083159),(1181,69826572116015),(1182,101553938298221154844344368),(1185,8523595807),(1186,837759151493054619),(1187,13691756725),(1188,1747458785142210588),(1190,9002839869819446075499),(1194,8523669551),(1196,113263322398919),(1197,8781713157805590405283),(1200,878304192523108507),(1202,574474002033287802400930152614),(1203,8855509136350269907053),(1205,70126184012813181226860680),(1207,1135029166586609861),(1208,16107839691),(1209,138553297871004),(1211,14630756445),(1212,102265051635863),(1213,1080966173539803194),(1217,16712114228),(1218,70126220762172394527023240),(1219,855784546461147305),(1221,7181131831),(1225,107212988154007),(1228,860289794953273506),(1230,71335294344902343740719266),(1233,9335052420823920246940),(1234,9335124487216131555484),(1235,1067454278904684692),(1236,1144052858447953982),(1238,1085494517682479270),(1242,4021732515179359797276),(1243,132507192090782),(1244,860282098304696475),(1246,38387527320874626991898654),(1248,13691756731),(1249,539799590273130441112164728978),(1250,8523224525002509721750),(1253,56826302738952798155849876),(1255,114912388505794),(1256,71939646596776409353871518),(1257,92370051023005),(1260,589327771199949475862355165379),(1261,1040435979809628329),(1263,131407411994782),(1264,13825990839),(1265,574474002033256276653447127206),(1267,1040432131183288470),(1268,7010591510957521100953),(1270,13020618931),(1274,574472490285780533497394913416),(1275,8892371076208338976904),(1278,32946106618881253572853788),(1282,7181205540),(1283,604171565363310550058253123730),(1287,1139544861982818491),(1288,102265185853589),(1292,9372026982013317546022),(1297,990912328102305951),(1298,131956831412286),(1302,138554573144173),(1305,106664776065186),(1307,14698569890),(1310,986394983572717723),(1314,73751411787513494880067732),(1316,68726657818665),(1325,8707921672961711890605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438325,get4 s2438325 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438325 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x251c01581fb04b5 0x1bfa06ac84106b6 0xdbc01b808903ee 0x55c42080d50742) (w 0x54034806d011e 0x55e04a801f052e 0x63409d815b04a9 0xa5c00a81f7096e)) (q (w 0x56e00f82a3012a 0x1fc0b783310319 0xdc1b78265000e 0x55c40282a302b6) (w 0x25400f8297002a 0x16ac1b486aa82af 0xf6c32d82bb0c0a 0xd0c01585f307b2))) (q (q (w 0x4fc11f823d126e 0x3540ee83a10476 0x225407c80ff1082 0x25404080150066) (w 0x55c084880500da 0x25aa040c01f052e 0x55c01980810016 0x20604a801f002a)) (q (w 0x86c1768591140d 0x25dc3a940d58276 0x10920abc6a70d56 0x196c0ab415b8696) (w 0x56c1ce897107b2 0x3fc02584db01aa 0x55c17687608393 0xf641ed83cf0cb6)))) (q (q (q (w 0x724420835b073a 0x3fc025805509b6 0x60438b8a068393 0x164436e83330c66) (w 0x196c1f1815705da 0xd0c43d80ff0096 0x7241c2838906f2 0x424402805500da)) (q (w 0xa5c00a803300fa 0x20426d8095003e 0x726011801c80fb 0x23c10e876502ad) (w 0x5403e89290112 0x72426d801f052e 0x1f604a808109ba 0x72426d861502ad))) (q (q (w 0x1f404a808109ba 0x96e26d815684ab 0x20426e82658392 0xdbc4064095812a) (w 0xac199835b13c2 0x344420813f0302 0x254176859101aa 0x1fc12a806d011e)) (q (w 0x7c14b801500fa 0x1b43d8401f8102 0xd6c015407d852e 0xfdc0b7839d01ba) (w 0xf642d54081806a 0xe7426d840d0cbe 0x21ca047c35b0742 0x5bc01a865f0f4e))))) (q (q (q (q (w 0x78426d81cb002a 0x20ac25b84d502de 0xac09f80dd03f6 0x342c882ed011e) (w 0x28c034807d01aa 0x25600a8297003e 0x14040e5c77702d1 0x61410181e903c2)) (q (w 0xd1c1a18591140e 0x2114078872b0362 0xdc0fb82ed0b7a 0x34196810906de) (w 0x28c034807d01aa 0x95600a8297003e 0x164412a823b0b15 0x3540068347068a))) (q (q (w 0xa5c051806900fa 0xcb4195801f002a 0x4fc0ee4255803e 0x8c2ed89a3003a) (w 0x742e38254803b 0xdc41b780370362 0x341968109012a 0x28c034807d01aa)) (q (w 0x25600a8297003e 0x95623e80230901 0x20412a42a386de 0x7ec25b811b09aa) (w 0xa8c047802b027e 0x164406a800d012a 0x28c034807d05da 0xcb40848015052e)))) (q (q (q (w 0x55401b4081803e 0x42412a408f8276 0x55a04ac01f065a 0x136c26a84dd0392) (w 0x20400a80950c72 0x45c1b7800c812b 0x10440c684b70746 0x55c14b801503fe)) (q (w 0xa5c051806904b6 0x46e040801f002a 0x55609f81fb096d 0xdcc1d1840d0056) (w 0xa8e03e801509aa 0xdbc1a089f50055 0x45c006813f146e 0x1a403e818d096e))) (q (q (w 0xa5c05185db0392 0xaa6151801f002a 0xac206815b0749 0x176c0e482a903f6) (w 0x28c02a807d0236 0xa8c00a8297003e 0x11144b988948237 0x55a0adc5db0392)) (q (w 0x77409f802b0826 0x56c01b81b1112a 0x341b883450686 0x25408d8109011e) (w 0x28c034807d0102 0x7c1968015052e 0xd141a1815b04b6 0x20403e800d06e2)))))) (q (q (q (q (q (w 0xcb4084811b011e 0xa5c0518069012a 0xaa04ac01f002a 0xe8437b83d7031e) (w 0xa8e12d815b912a 0xa5c26a824b006d 0x7c1968109002a 0x7240ad42a98236)) (q (w 0x25415482a30bb6 0x5403e80810236 0xd6c006407d852e 0x54209839f0103) (w 0x11141ec839e812b 0x1ec0068a3706b6 0x10c400a81c9012a 0x136c04a411b84aa))) (q (q (w 0x26414c811b02ae 0x5414b808f00fa 0x63c04a802a8237 0x55c04ac297002a) (w 0x96c00a8297011e 0xad411e84b6811f 0x5414b809d03ee 0x23c0e48037003e)) (q (w 0x23e03e84310236 0x7cc0a781b709f9 0xe7a08dc15700f6 0x46c209857907be) (w 0x63439f889903c2 0x6c4132803704aa 0x1a401b829903ee 0x7c14b8015011e)))) (q (q (q (w 0x632047c07d0862 0x46e14b8015037a 0x53e0ab802305c9 0xc4c113415b83fe) (w 0x12dc08d823d036f 0x1f4218826502b6 0xa5c084809d0062 0x1fd20dec01f002a)) (q (w 0x7c14b806d0216 0x46c195872283e7 0xa5c3fa826502b6 0xd403e8431003e) (w 0x96e0f981bd011e 0x45c3a680950b95 0x56c0c6811b096e 0x7c14b801504ca))) (q (q (w 0x6f404780350862 0x1f412d806903e6 0x5d40db816e811f 0x5243a486a282b7) (w 0xd8c0a781ff1242 0x16ea047c297011e 0xd40f481e704aa 0x53e00f874d0236)) (q (w 0xd6c01b836f0255 0x320dbc00d0257 0xf6c2d541bd80d2 0x96e2c882ed07b2) (w 0x109c15a815b0255 0xbb403e80690132 0xa5c00a818d011e 0x12dc09f802b0276))))) (q (q (q (q (w 0x1edc0b4415b83e6 0x269400e88451432 0x340f481e10e4e 0x87410c8109029e) (w 0x1d943fa811b0b0e 0x49c09d815b0c2a 0x540c684b70292 0x171c0f9801f052e)) (q (w 0x4240db401d811e 0x1d943fa82e7043a 0xbb400f8297002a 0x85c11d81dc8237) (w 0x1e741cf83450b16 0x354006825b06b6 0x7dc015811b00d2 0xa5c00a801d03f6))) (q (q (w 0x76047859103e6 0x34606881790e3d 0xc8c158887b067d 0x154176823b0b7a) (w 0x161c2c483488293 0x6040a48332829f 0x3041d6814f0136 0x16441768297006e)) (q (w 0x35400680990052 0xed4091409b80d2 0xccc18680bd0dba 0x159401481270302) (w 0x7242de88450066 0x30c19481048247 0x11ec0918757030a 0x3440b7809b0b7a)))) (q (q (q (w 0x7242c882ed052e 0x1a406a800d0132 0x2f424e89a48137 0xc5c0c28845024e) (w 0x79c0f581e30616 0x26c0fb81b10666 0x1a404c80d5001a 0x26e0e482ed052e)) (q (w 0x340a783d30515 0x26c3b282e7043a 0x26e2c882ed052e 0x35402582470a31) (w 0x1a404c813f01ba 0xe3404d82990056 0x16442e3801d072a 0xa5c00a808f05da))) (q (q (w 0x7cc03e8431003e 0x7426a8154803b 0xdc41ad839e8097 0x96c08d8069001a) (w 0x5426a89850496 0x12c015801d052e 0x15b4353408f83e6 0x1d5c0f7899d145a)) (q (w 0x5426a8985096e 0x23c025801d052e 0xccc18c85ca8137 0x14b404d823d02ea) (w 0xb6c2c08817098a 0x92c21884990256 0x102403d808f052e 0x7426a839f07b6))))))) (q (q (q (q (q (q (w 0x7cc025802b002a 0x4ac0e8807d0132 0x2614125801f001a 0x7414b801509aa) (w 0x1f60f9804b0056 0x20403e83710019 0xa5c00a84d5130a 0x7cc025802b003a)) (q (w 0x794222815680fb 0x23c122857f0b02 0xf741b9807b043a 0x1a40f88037025e) (w 0x135414b824b00fa 0x12c0158015003a 0x1a43fa832f03e6 0x1ee00f829700fa))) (q (q (w 0x4bc2a683df0af1 0xdc4213407d8826 0x42404e8069012a 0x27dc25b807d006e) (w 0x12c015807b03fe 0x7426a824b130a 0xa5c00a801f03e6 0x16d43bb86be803b)) (q (w 0x12e0808254803f 0x65a03dc73d0781 0x20624b807d89a6 0x23e2c1857f00f9) (w 0x252204ac9770d55 0xd5c34a40998a1e 0x236405ec4250137 0x34636b84208187)))) (q (q (q (w 0x1074006815908dd 0x12a06ec5850836 0x10c0b1411b87fa 0xf425141238c5a) (w 0x8b444f857c807b 0x17542fc803d00ca 0x6e406583cb0bba 0xf646d85a10842)) (q (w 0x230a095c6dd0b55 0x8d411880cb0372 0x11bc1a284c4825f 0xb8c4e189228293) (w 0x7642da41558432 0xcd421241578b62 0x6ec100415b8ba2 0x5a624b888282c7))) (q (q (w 0x5a20b7c3731065 0x13e20b4c15f099e 0x125c28d8579079e 0x16844d4418d8a8e) (w 0x1a1423688208363 0x6de364869d0cea 0x6ee32387ef0cf1 0x61a0e4c9e113b5)) (q (w 0x12b20e8c4cf03fe 0x49c024858b0906 0xbb43b2824300de 0x21140e541dd8b22) (w 0x16241018219069a 0x64125803703ba 0x28ca0e5c1c9051a 0x1edc35f41e78436))))) (q (q (q (q (w 0xd3442286590d8a 0x49c01b8815057e 0xbdc2da81ba83d3 0x12f442281b703da) (w 0x18fc2c5844b035a 0x5dc0bf804903d2 0x90c022806f0276 0xe6c1b881e70eca)) (q (w 0x140c0e481cb074a 0x171c2c882ed051a 0x9c21b85bd0b52 0xf6c1ea83df0052) (w 0x7720dbc5c50a3e 0x6ee013828d0a06 0x161c2c481f503cd 0xf7c1ea81b70376))) (q (q (w 0x1f840238526836f 0x171c2c882ed051a 0x16d43224047836e 0x5d419981b785ee) (w 0x21141a284c502be 0x162c09d8a37001a 0x1644176828d0486 0x36403584970b7a)) (q (w 0x20d20ddc0470dba 0x72e24b803702da 0x19140e587310209 0x21c1b3847b108a) (w 0x86410b823b001a 0x3640dd85890436 0x16a414680d300d6 0x125c0d086dd0b7a)))) (q (q (q (w 0x1d7c261406b808e 0xccc42281750c8a 0x41c07080fb015e 0x86410e800d0396) (w 0x90412282e70c2a 0x125c36e81a100d6 0x1644176828d008e 0x19b2023c5a90b7a)) (q (w 0xbdc395863b05fa 0x1ae42286450b6a 0xdc00683bf0699 0x125c2c587d3043a) (w 0x32043c7270352 0xefc27984ef00e2 0x164404384450c12 0x5e4038ca370b52))) (q (q (w 0x6a2043c1c70276 0x1142c4844706ce 0xa3404382410486 0x171c2de859105da) (w 0x1aa043c0470b52 0x1ee4264406b808a 0x161c32285b10a5a 0x2114120824502f2)) (q (w 0xbb4146808700d6 0x11e2de80470b22 0x276c30a804311d5 0x1382023c0470e82) (w 0x1d92035c3930cb2 0x161c24c849b037a 0x28dc422864e810f 0x85c4ed858b05ee)))))) (q (q (q (q (q (w 0x24c07f8928815f 0x10cc0524093851a 0x7414681830126 0x1da4422801e8127) (w 0x1cfa00fc2030686 0x7c264817d01ea 0x90c488892f0866 0xbdc19580930eae)) (q (w 0x2bc036801d051a 0xda00fc069001a 0x24e0ae817b044e 0x1c4052c84500d5) (w 0x7405781090456 0x35400f80930432 0x16f42d4806d00d2 0x16442e2828d010e))) (q (q (w 0x612038c2ed008e 0x7dc069c333012e 0x7c0498071006e 0x16a4036806901aa) (w 0x11c14680870b7a 0x8ec17685910b8a 0xd40a880a480e3 0x2bc10c80710066)) (q (w 0x21c03480d5001a 0x1b8c2de8591051a 0x162c023801d00da 0x11c14680870b22) (w 0x3c415d806a80e3 0x90c42281810666 0x7403885890836 0x35400f800d015e)))) (q (q (q (w 0x16f42d4806d00d2 0x1714023828d010e 0x1d7200fc2ed0b22 0x292038c4c10702) (w 0x86403883430ed2 0x1644038c00d0b16 0x55403540a58dc6 0x2114262815d0ffa)) (q (w 0x7c05280dd068a 0x1a406a800d015e 0x21c00e859100da 0x16a42de828d008e) (w 0x10cc4688050803f 0x162410e80710306 0xb9c30a87e10dc6 0x16a400f8241048a))) (q (q (w 0x17142c882ed0b7a 0xa340238087003a 0x72c07c809c803f 0x1460fb818102fe) (w 0xc8c06283bf0221 0x14419989b901f6 0x342de85a901c2 0xb9c30a8219043a)) (q (w 0x42c036833d0482 0x7c28f86dd0a42 0x164402380870b8e 0x16c200fc28d05da) (w 0x16c43654047908a 0x1a8427088ee80a3 0x14602885b100d7 0x1b2a035c5b300d5))))) (q (q (q (q (w 0x144035869f08da 0x2664280852d0aaa 0xbdc24b82190ed2 0x296435869480e3) (w 0x26640f1830d006d 0x288c2aa806a815f 0x2bc280852d0e02 0x16041a48375014a)) (q (w 0x125c0068071048a 0x90409382e7003a 0x1c6146833305ee 0x31610e80fb0bb1) (w 0x125c0578111006d 0x13040bc84c881ab 0x14c039877b01bb 0x3542ab85011372))) (q (q (w 0x8741228581018a 0xb9c24b833300e2 0x272029c28d0482 0x5d40bf84c50f9a) (w 0x125c28180530302 0x269c275801d0dc6 0x14ac14c83d50482 0x1fb2029c28d003e)) (q (w 0x35401c85cb04aa 0x292038c2e7006e 0x3442180950b42 0x1c401a83750802) (w 0x13ac173801d0a06 0xf541208127134e 0xa3400f852b0532 0x372038c0530212)))) (q (q (q (w 0x14c084807113be 0x14e24b828d0482 0x292038c18102d5 0x1c419982f700d6) (w 0x8fc11d800d0cee 0x125c14681270276 0x1ae0848069003a 0xd2400681590249)) (q (w 0x11fa038c2430b02 0x1c42c18589029e 0x1a424b828d00d6 0x15542ac84f1006e) (w 0x1b8c281852d09de 0x1ae029801d003e 0x10940d884530d15 0x10417b8319017a))) (q (q (w 0x5640068093006e 0x1ac26084c902ba 0x7c37184970a06 0x14c0348055003a) (w 0x53c2c082428083 0x56400683bb0692 0x1042ab80dd0992 0x743718497051a)) (q (w 0x1a2a020c05300d2 0x1ae05e842511b2 0x18c41f08071869a 0x15400f801d092e) (w 0xdc1a1834500a6 0x1ce020837502ba 0x34c0fb8071006d 0x140430683e1015e)))))))) (q (q (q (q (q (q (q (w 0x7424b80730c62 0x2c0298055003e 0x1041ba8343068a 0x21140284071851a) (w 0x61c0fd84eb069a 0x156425d84bf006e 0xa34038852d0aaa 0xd0c1a2801f003a)) (q (w 0x1bba028c04106ea 0xd14028823f0476 0x1aa020c04100a6 0x69c2c084eb0f3e) (w 0x49412181c109e6 0x340ac821b0276 0x14c02a80690082 0x7c00e8497051a))) (q (q (w 0x14616d84348083 0x14e2c085891211 0x19f2034c1c70281 0x16ca035c66d1042) (w 0xada038c54305fe 0x36c0864073834e 0x29617d81a28127 0x2be27d83ff09fd)) (q (w 0x177a05ec219057d 0x226a062c5d1069e 0x12a402b8239019e 0x109403082750412) (w 0x27a202bc0610a22 0xdcc00c40d38512 0x131c03f89f70392 0x3fc4b2854f1112)))) (q (q (q (w 0x133c13e874113b6 0x1c842bc40d582be 0x7e438782bd0716 0x133c26389ad006e) (w 0x5140c540db82be 0x36c4e780190572 0x222424d84c700fe 0x271407f89650a9e)) (q (w 0x36e0af84cf0fc6 0x3762008101006d 0x912078c0450489 0x15c207ac06d04fe) (w 0x20c00640f98526 0x1a9428286a68107 0x16242c2807c820b 0xc4444816c80fb))) (q (q (w 0x41e1ff856307da 0x41c112888700f5 0x41e14a86cc80f7 0x94014806f0531) (w 0x8744a38626804b 0xa54014813f004a 0x4362d186aa804b 0x1d2c088c91f0cf9)) (q (w 0x436516810c824b 0x5162e285c90586 0x1724011874b0db1 0x8c027866d0cfa) (w 0x51447d80430e82 0x176c0128007043a 0x1ea012c0230d5a 0x32021c0230766))))) (q (q (q (q (w 0x41e2c781e7020e 0x1c742e2896f00a1 0x114083841b1112 0x41c02185db004a) (w 0x176c2e484d3008a 0x1bc0834051804a 0x8c03d8043004e 0x10e2ed85c909a6)) (q (w 0x112448286d1020d 0x10e012804300a2 0xe3c1b889850019 0x10c0f2875d086a) (w 0x1c7414a80251112 0x176c26980230b92 0x19f4164865c804b 0x10c0ca83248087))) (q (q (w 0x8c012804f021a 0x88c0cb40258b8a 0x1724012404389a6 0x1a9c430867c804b) (w 0x1f143a1866d0d4a 0xc601880330ac6 0x10c262803b08dd 0x1f12019c4d302be)) (q (w 0x1204019403b824a 0xec0af80310806 0x134c01185c5009e 0x1fc4f340318bb6) (w 0xec01885871112 0x17242ed8023009e 0x16ba018c5c5004a 0xa6c00a8431053a)))) (q (q (q (w 0x171401185c90062 0x562ed84d3004a 0x66a012c54f098d 0xbac19940318206) (w 0xee01e84228067 0x161c130812111b9 0x11441a9800c807b 0xce14680328087)) (q (w 0x212027c0070111 0x1c0604051800e 0x2600480c0800f 0x32026c04d0019) (w 0x19c00640498092 0x1be05b800c80cf 0x27b2006c0b10019 0x15543d0407b8d9e))) (q (q (w 0x21610b80f480ff 0x72a044c20d083d 0x126c420400b8016 0x4b406240b18932) (w 0x2de2e984ad0956 0x1f1a060c72d1369 0x25ec49840c58a2e 0x1444098886a81eb)) (q (w 0x14607f8050820f 0x85c0b2825d0e26 0x125c021410d8502 0x1bd414189648087) (w 0x4862c1857f02be 0x15e2096c4751285 0x39e26781ff01ce 0x5161358205118d)))))) (q (q (q (q (q (w 0xf1c05b88650021 0x972008c021079a 0x4d425840b792ca 0x170a09ac5dd0132) (w 0x4ec0e8414f842e 0xee229803a82a3 0x556267815f098d 0x5ae25c81d70969)) (q (w 0x24720b6c5ad0cf9 0x18b4029804913a6 0x2092024c58f0e06 0x23c426c417586ae) (w 0x43402441798e52 0x79a086c281042e 0x1c0a0bdc2170c6a 0x2534352417d946e))) (q (q (w 0x5ec35582910b1e 0x247a0bfc5c50bb6 0x211406f867d021a 0x3de07b84970d5a) (w 0x14b426185fb0091 0x163c2cd843101ee 0x5fc0bd84970522 0x13442a540498bb6)) (q (w 0x1ba412f40498092 0x122c48640f782ce 0x57c03d89e2821b 0x1bca0bdc4d500f7) (w 0x28f415f417f8176 0xb601680aa8303 0x1ac2018c1e50061 0x81c25241838f7a)))) (q (q (q (w 0xb408a4185915e 0x2ac07480e50eaa 0x22bc103805b0afa 0x182c05f845305a2) (w 0x224c2ea85e50c02 0x22bc1e68207059e 0x8dc16485a5019a 0x22bc28384e70592)) (q (w 0x582016c185040e 0x1322055c56b029a 0x168205fc49713be 0xbb43cd40e58a0e) (w 0xaa074c2170b22 0x16140a4400d801a 0x11c06f8110822b 0x14b43dc84c0808f))) (q (q (w 0x23c24b84d3008e 0x2e2023c5bf0d5a 0x2114353850d01be 0x16342df80470d56) (w 0xaa023c5c91306 0x67c03780ad076a 0x2c4122408f834e 0x276c13e874112ca)) (q (w 0x2742056c21702be 0x2e63ec80b18a9e 0x19b2088c01d0c99 0x446088814984de) (w 0xfa0a6c4530ea5 0xfe15282ab0192 0x326344898b0d7d 0x1ab20b0c5950b95))))) (q (q (q (q (w 0xba20c2c84500d6 0x222c35685b5060e 0x21140b08591030a 0xec34c4161803a) (w 0x58404585c70d56 0xa3c2a2877682c3 0x6720c2c2ed0b22 0x86410d81e700d2)) (q (w 0x217435341878482 0x18941e3840a8317 0x193439780ab0ad2 0x62c18286a70a62) (w 0x61422785ab0a06 0x164433686ad06f6 0x1a9400e85c705da 0x164430d812a8157))) (q (q (w 0x1b9c0c0418585da 0x864445819f027a 0x18040c8803e8303 0x14b404385e309f6) (w 0x1b643e78a250e72 0x231c3fd867d05fa 0x164421c828f0a8a 0x1bb40c085c705da)) (q (w 0x2ac0c2844f0b52 0x1ab400e859105da 0xfe088866d02c2 0x16942d0861313f9) (w 0x1fec355872f1182 0x2ae2a28087918e 0xc1c16f86df104d 0x19f402a82411396)))) (q (q (q (w 0x15fc043820d0846 0x60622782b30156 0x11a4296835911ed 0x16d40c5c5b3006e) (w 0xc1c3f482f70616 0x19f402a817f0482 0x160c043820d0846 0x2ae055857f0b02)) (q (w 0xbdc185818b02ad 0x17d40bf87e90bd2 0x84410680650cfa 0x160c2c0857f0452) (w 0x1ef41b6418b819a 0x1940008077085a 0x17a42eb85f50c3e 0x904183818b0ff6))) (q (q (w 0x1f7c1148055019a 0x1dc43f40018e5e 0x187c2e98485019b 0x15f419b85d70da6) (w 0x62e39787df0ff6 0x203a0cac5490bd9 0x7340ab803708d2 0x83433e817f032a)) (q (w 0x160c00084250316 0x2ac39787df0b02 0x1c2c05240018302 0x16cc23483bd0a5a) (w 0x7341818157006e 0x83433e817f032a 0xdec212818b0406 0x912052c72f0fbe))))))) (q (q (q (q (q (q (w 0x40528055030e 0x1122000c37b0302 0x208415384690152 0x113c33e820d05fa) (w 0x21c1068686814b 0xb5c1db80a50b4a 0x600082c3128e 0x17d403281950849)) (q (w 0x8a42d9853f1196 0x56a043c2110116 0x1b4c21685f500ca 0x21c181824f0bd2) (w 0x1f7c045822908b6 0x1cbc3558211041e 0x33400240878d4a 0x12342eb85ed0c3e))) (q (q (w 0x1f7c2be872f092a 0x1a9404384930ff6 0x1ab401f80010286 0x74147808b06f6) (w 0x60b0866d0222 0x83404a84a30d55 0x168408780c0807f 0x8c04a82290b4a)) (q (w 0x76c0b140878d56 0x1a9c01f8086814b 0x19b400085c10046 0x972000c0010b7a) (w 0x95a01fc26100a2 0x13fa028c07504da 0x155c2804075893e 0x88401f4087892e)))) (q (q (q (w 0x11a42248844807f 0x17b430381528153 0x30610c88b68157 0x1a6a066c5c50d3d) (w 0x25406685c90ea6 0x1240b640958b8a 0x44629b86d2819b 0x50e1b984110745)) (q (w 0x1ea0a9c2730f31 0x7c2d5407b8506 0x113c072415b85da 0x58e4c9884082c3) (w 0x18e02d80630dc9 0xbea0b6c5e70da5 0x12408a40e381c6 0x1c0c0be813b022e))) (q (q (w 0x125c07181e70486 0x172406f82910b1e 0x1a3208ac5db0046 0x54243804909be) (w 0x8c148858f0d4a 0x1a34093886a8093 0x4540f384d10486 0x11a406f804901c6)) (q (w 0x1a8c148858f0b3a 0x8c35686a7111a 0x16fc422850d0f52 0x1f402140498d4e) (w 0xb432e4043808e 0x211406f867d0092 0x472023c5c90b7e 0xc447a404983c2))))) (q (q (q (q (w 0xe4071800b0202 0x134c0b48081092e 0x176c00a804302be 0x1bc15d400b81be) (w 0x37c00580cc802b 0xe616688508063 0x12c2021c45301a1 0x2144005864d0262)) (q (w 0x116c22c85b500d6 0x16743c9804708e6 0x1ab4286868d0dae 0x1a9c06f867d0046) (w 0x2c02180948017 0xc4035400b8b92 0x1ab406f800b008e 0x2e2e4859d0046))) (q (q (w 0x1724018c14d0d4d 0x73a005c00b012a 0x11e24d8499037a 0x1772037c73d12b1) (w 0x15d4199407d859e 0x1d240b580aa8103 0xffc44c4095890a 0x33627f84fb0a16)) (q (w 0x17aa005c00b0d55 0x19206fc72f1182 0x10aa032c425055e 0x1e603c825301de) (w 0x4a2071c0cb1179 0x53a08ac8670bd2 0x2784199809301e6 0x452049c27b042e)))) (q (q (q (w 0x1dc43a40f388e6 0xec429a800c822f 0x6940cf808f006e 0x23e10287fa801b) (w 0x924122828d0281 0x19208ec2d70432 0x1962f0889b0bde 0xbcc04282c50485)) (q (w 0x256a094c2170b22 0x87c3774131893e 0x2e2e2800a82d7 0x6aa0b6c16d0325) (w 0x161c02341198232 0x8e0118698808f 0x1084211805f1135 0x5648b801480bf))) (q (q (w 0x5f6244848b0331 0x62037c06f0981 0x13920bfc189052e 0x2c33241818016) (w 0x62600586c6830f 0x172a0c5c00b0b25 0x2c36041938016 0x65e00586ba832b)) (q (w 0x1aa20ccc00b086d 0x2c329419b8016 0x68e0058432833b 0x36a005c00b0d65) (w 0x5543a183470b0e 0x113434c4155899e 0x6ae22486988353 0x5520d8c4450d31)))))) (q (q (q (q (q (w 0x170435641558a9e 0x360d3800c8377 0xa620d0c4970341 0x15340b741c1851a) (w 0x53e13d814e82df 0x50a03dc4d500f5 0x9fc0944143899a 0x71e18889868253)) (q (w 0x36a0adc59102b5 0x133405c40db93da 0xe616580388173 0x42047c26b011d) (w 0x15ec0be40118792 0x72e51b869882fb 0x1a620e6c3b70d31 0xef434c41cf877e))) (q (q (w 0x76e22e869883af 0x1a620eec4430d31 0x2d434c40bb8176 0x78621e8698816b) (w 0x1a620f1c45f0d31 0x28f434c41e58772 0x7ae223869883d3 0x220f6c44b0d31)) (q (w 0x10e400340098872 0x7be21c8462800f 0x2de24d8165016d 0x1fc178811b0e99) (w 0x1fe32e85030aaa 0x1fe03f85c11459 0x9fc2bb89c5008d 0x46e24d8499042e)))) (q (q (q (w 0x7b203fc5bd00fd 0xaea07ec1b101fa 0xa1c08c41f18176 0x1c0de4119817a) (w 0x11408c40078012 0x4660e9816c8013 0x7420b6c1910181 0xaea0bfc1ff02fe)) (q (w 0x9cc32641d183be 0x7ce05a81ec83a7 0x13e20fac1cd0361 0x11d408a41f783ae) (w 0x19c0e781ec822b 0x2d403980e10396 0x19b4135865c80cf 0x42c0f1806681c3))) (q (q (w 0x122c0da85f680cf 0x1b4a0fcc4ab0962 0xaa100c72f0fbe 0x7da101c4f9039a) (w 0x4420fbc4970aae 0x270400a41118a72 0x73c0e681df006e 0x125c09884f903ae)) (q (w 0x7c401b401591e6 0x23cc2c1855703be 0x5616e8a0f002a 0x296c0ef81e1013d) (w 0x7a415f409f833e 0x27a098c587093a 0x66a098c131015e 0x127427c40e181c2))))) (q (q (q (q (w 0x39c3d041e1839e 0x78430c81e883e3 0x2ec39b4207816a 0x7dc47981df006e) (w 0x73427f420985ae 0x15fc24f8900839b 0x8460eb81b0841f 0x7aa10dc165007d)) (q (w 0x714043421d8096 0x32606486788443 0x26da08cc1190e11 0x13e2103c2070176) (w 0x462111c49d076a 0x217429883e901de 0x2d403941198f1a 0x80e36e8202844b))) (q (q (w 0x8ae2be80ed0e21 0x1b52116c8930231 0x125c0bd423186a2 0x8de3fd89bc82f7) (w 0x82c44d80ed095d 0x8b611686a481db 0x7d2008c05b0021 0x8bc50241f583b6)) (q (w 0x15f4105889b084a 0x8be23284871126 0x7d40f581e30055 0x18c25382348473) (w 0x11a443c81b080c7 0x239a11ac82104a2 0x1dc216423b80ee 0x17b430e80050672)))) (q (q (q (w 0x15f449d88930912 0x442002c2050fbe 0x231c36c87cf022e 0x278406e821080ef) (w 0x279c37a81c7017e 0x3ac31740bf82be 0x10a421581d907de 0x37623689031016)) (q (w 0xbdc30b86f50005 0x11b4096880b02ae 0x16c2e94003849a 0x24ec002820110de) (w 0x16242872f0cde 0x227a075c86f0d21 0x1ac2088c13500b6 0x45e33986631216))) (q (q (w 0x1de2088c1110849 0x4d632e863d0dae 0x13cc48b81df1171 0x4ac0f981cf03ae) (w 0x4c20abc2dd0b56 0xac0cf81fb0272 0xb740f181db0dba 0x4ac11281ca8263)) (q (w 0x169c09cc2dd02ae 0x1dc33e41578262 0x19ea03bc6a70cda 0xd9410141c78ee2) (w 0x56c0f081e303ce 0xbb42c88497003e 0x14b429986a3051a 0x1d9200fc67d123e))))))))) (q (q (q (q (q (q (q (q (w 0x164410c87570012 0x22a43d1400985da 0x18f432e86f9040a 0xda0ecc0e10cda) (w 0x78610881eb0176 0x1da0f5c1cf0351 0x119411641f384b2 0x1a9c35281050cba)) (q (w 0x4c409c41fb853e 0x11436d82f71016 0x164410c80090eca 0x1ac004c1d9051a) (w 0x19f442d86a280d7 0x11b400f42018cda 0x1a9c035800903b2 0x7c0048124803f))) (q (q (w 0x7e156866c8013 0x1b6c42980450239 0xbdc0ec85910432 0x1932035c6af0b6a) (w 0x19b431e865d04d2 0xc9c078411d8012 0xac0cf8853017a 0x86409c81e303b6)) (q (w 0x228a05ec2dd0b22 0x11b405e405780ae 0x7ec035c06b023a 0xbdc0b68708817b) (w 0x1ac352885d0a62 0x19f2035c6a7017a 0x18dc035863d0112 0x21d2004c66d0012)))) (q (q (q (w 0x142f8406b8476 0x1ac0988157002a 0x8140a284730da6 0xcfa002c93b0cba) (w 0x410c868d0f2a 0x19b416e8009000a 0x1ae22780d0800b 0x15bc432837d0025)) (q (w 0x6cc04c802102e6 0x23fc065861105aa 0x51409981530bd2 0x4e49d859d040a) (w 0x86000806b0309 0x1cec2b4850f025d 0x81409980130a6e 0x19b432680210cba))) (q (q (w 0x4e14f808b0b3a 0xaa033c2dd00cd 0x540fb81db013e 0x2200ac6dd092e) (w 0x382009c0050026 0x2400280130042 0x1e2c0898118800b 0x41432e84650e12)) (q (w 0xa7c009c6a50e96 0x1edc0754021800a 0x222c3b2812700aa 0x1644000806b8432) (w 0x1400482970042 0x4147806a8043 0x24010835d0b22 0x23c3174005800a))))) (q (q (q (q (w 0x45c3ef872f0966 0x139c33186731206 0x19c00a81828043 0x2433182050042) (w 0x21ca00ac0050ce6 0x864349876506ae 0x2400a8001051e 0x140df8015800a)) (q (w 0x222c21786928043 0x121c01085910002 0x2400280150d72 0x1407081f2800b) (w 0x86163822e802b 0x19b433e820d00ed 0x8043ca815a80cf 0x1a34033826f0c9a))) (q (q (w 0x5400080050cda 0x2172002c6a70012 0x3bc05540098542 0x1bac3d5854103aa) (w 0x1a8c42f84850e36 0x1974449813502f6 0x141418171049a 0x15ec02b85ce802b)) (q (w 0x1974326806102a6 0x10140fa40578c7a 0x1b74015849d09f2 0x2d40f481cb006e) (w 0x5402b40618176 0x4c13a8020802b 0x54352863d0cba 0x69400680608027)))) (q (q (q (w 0x87c3ad88531172 0x3616e83090c06 0x1eac39780030d45 0xe10f800d08da) (w 0x1e4c15780110221 0x1a3436b877510de 0x1a8a006c08b02f6 0x1d64142800d07e6)) (q (w 0x1432e80030cfa 0x64427640038026 0x87c40988b90d46 0x228c32680b30612) (w 0x1d2c082865d090e 0xe00180050d4a 0x276c3a0831302c5 0x72c0228238801b))) (q (q (w 0x1a8c3d5846908da 0x342c882ed078a 0xc30a80e90276 0x884034400d800a) (w 0x4624b8307015e 0x278404981670385 0x4e13d82170022 0x48c01e80cd04c5)) (q (w 0x56183821700d2 0xbdc00a811f007d 0x16440068013144a 0xc13d80e905da) (w 0x14b4481400d800a 0x4ec0ed81bd0446 0x1b7407486150252 0xbb400280850256)))))) (q (q (q (q (q (w 0x278407b40138b22 0x73a008c011002b 0x127401484ff03de 0x8618381bd0282) (w 0x4f403a83d30679 0x4ac00983070042 0xbb42c880850dba 0x140748615042e)) (q (w 0x1a92006c003001a 0x3a400681270f6e 0x1ab435380050006 0x42c03680a68007) (w 0x16f40014005851e 0x1daa001c5c70336 0x37a006c1ff099e 0x1e40be4013825a))) (q (q (w 0xb44076857c8043 0x8aa01ec893059e 0x1a5404d86b5090a 0x227c03e403f8006) (w 0x21bc22c805b0456 0x1a3c1ab82d10f26 0x114242803c808b 0x2004103403f807e)) (q (w 0x9cc02e4045816a 0x10b404a85fd0266 0x81410582f5018a 0xb3c2be8893025a) (w 0xbd202bc9550a82 0x1e243c388e903aa 0x15ec01e86aa80b7 0x18a01ec65d0006)))) (q (q (q (w 0x1aaa02ec4891182 0x122c02e40618006 0xf403082cf0afa 0x126406d403d8cba) (w 0x121402b405d80f6 0x74c133805d0d46 0x1ab401e865d01c2 0x34a02bc5c100c2)) (q (w 0x640af81550626 0x19740e9803f001a 0xf4070826700ae 0x1d6c0e5400d8336) (w 0x24f201fc30902d6 0x4c2f481b30c4a 0x24ec2d187df0e5e 0x204c016867c80af))) (q (q (w 0x18401e80e103a6 0xc172402d8cba 0x18e018802280bb 0x34016806100ba) (w 0x6745248196805b 0xc0c48813007e 0x18a42d1867d0586 0x24c400181890a1a)) (q (w 0x62c00181890a1a 0x3840068195030e 0xf601e8003005a 0xc0c4814d0045) (w 0xb401e800b032a 0x8da005c003001a 0x1682006c2fd118e 0x1742016c51308aa))))) (q (q (q (q (w 0x1b4c3fc86230676 0x85409682f50bae 0xfe0018686807b 0x14a2035c0030a45) (w 0xc23340758006 0x1e600186ca80ef 0x64a03ec0030d69 0xc44b40858006)) (q (w 0x24e00186de811f 0x14aa04ac0030185 0x245c0e840038006 0x1140d481cf03ae) (w 0x26e23a88588133 0x1ffa009c6130025 0x8a4005409f85b2 0x43402c805e814f))) (q (q (w 0x236202cc45311b2 0x17e05388db01c6 0x121409b89550025 0x842055c67f0d12) (w 0xbdc4f085b508d2 0x20a402c83aa815f 0x1c5403286210426 0x1f0c10a85dd1136)) (q (w 0x4dc086857d0a7a 0x1a8c05380ab090a 0x16c118803c80b3 0x854096871900e2) (w 0x15f408684850a82 0x1f42428079007e 0x4dc45e403d80b2 0x1662e0803c807f)))) (q (q (q (w 0xb4a02dc03b0045 0x2e202cc06100b2 0x19600582170236 0x2c41b88083029d) (w 0x2dc24b84e902de 0x2c266821704f6 0x2c09080ac80e3 0x53c478821c80f3)) (q (w 0xb0c03c80170286 0x113c49885a30396 0x9ec05b80e50a0e 0x1940cc84cd042e) (w 0x19b200bc00b00e2 0x19f431e86ad0112 0x5c03cc00100e3 0x5e2e0800b00b2))) (q (q (w 0x1bc203ec5031261 0x7da044c46b05f2 0x2ae02c808b0076 0x1ab435388670025) (w 0x4e411867d0596 0x85c00a80ab002e 0x2c02c8001051e 0x20c08081ea8157)) (q (w 0x23c40b280370396 0x27840a7868102ce 0x2c13d821703ee 0x53406e86c48107) (w 0x5c27380590966 0x2b602c80ab0106 0x2c0e5813b00a5 0x2ac056807080a7))))))) (q (q (q (q (q (q (w 0x19f418086a680e3 0x2446740ab8d5a 0x208c33e86a70d4a 0x5c03880128013) (w 0x75c2c080fc8027 0x4400a82430482 0x46005827b042e 0x3f442081d7029d)) (q (w 0x1a40e58241123a 0x168c16180110436 0x9ec03d85a1089e 0xc02c84970a06) (w 0x1e400580170026 0x4c00b806b0016 0x24c2001c01300fa 0x4e053802300fe))) (q (q (w 0x18f42ef820d0111 0x168422b866d003e 0x1a9c28a802d0a1a 0x4c000802301ea) (w 0x2c02c80170006 0x20c0fb80148007 0x4e005827b042e 0x7c2006c20d0019)) (q (w 0x72c11a40178a8e 0x3e409d866d0cfa 0x2c227800300b2 0x213c0378704805b) (w 0x1684016801913ee 0x5c28188010a3a 0x7fc0dd818d128e 0x125c1468169099e)))) (q (q (q (w 0x2c00180590a8e 0x21e402484c88033 0x125c27c84fb0026 0xc02c80190a8e) (w 0x2bc06c8080805b 0x113c10d81cb1396 0x68c35685a1000a 0x140c00d802304f6)) (q (w 0x146c4a3851d1002 0x3fc02740498016 0x1b404e80811396 0x13e005828f0216) (w 0x12cc336800d0cf9 0x5f2035c56700b2 0x1dc40078797011a 0x191c33c82cb114a))) (q (q (w 0x1ac34486970cae 0x13c06380030b46 0x200428e89470092 0x6c01685030a36) (w 0x139c00180590032 0x1ab2007c00b0046 0x3c02c801300ce 0x41c0be40198046)) (q (w 0x192c3ef810f0c26 0x19ec4bd866b038e 0xb600186890d06 0x26c079800d0ce5) (w 0x12ac1068020801b 0x276c18980be8043 0x7e2024c00b042e 0x1a0c33d810f06ae))))) (q (q (q (q (w 0x29c2d085a3019e 0x138408781f8809f 0x124027800d0d8a 0x5c4146804100a6) (w 0xb0c27380590966 0x168422785a3019e 0x3c00180190a06 0x12600580a70046)) (q (w 0x90407e84ef00dd 0x9ec05b81cb00d2 0x13e0058497042e 0x138433c810f0041) (w 0xb400682cb0d8a 0x113c0248181009e 0x168c2d082c3019e 0x16425980190a06))) (q (q (w 0x8c007800309ce 0x1a92006c0030086 0x34283868d02ea 0x18f2001c0610006) (w 0x20e2006c64d04ee 0x3e0d481b101ae 0x6633682710c79 0x352010c1490c99)) (q (w 0x1bea016c00b042e 0x4c1e1867d0072 0x7941a486e306c2 0x15dc0e5837507ca) (w 0xbdc340872302ca 0xc13380150236 0x2a201cc00b042e 0xdd40f289d900ee)))) (q (q (q (w 0x2c23481bd1422 0x25e40f281a88087 0x46c02180a30aee 0x1410b87d9002a) (w 0x582021c00b08d2 0x7144a280a9001e 0x15343ec811b0086 0x68c0028217002a)) (q (w 0x11a401680650036 0x20e4352400f8016 0x16040e5894d038a 0xec01c85b5001e) (w 0x68c00d854d000a 0x22c032811b002a 0xb410b800304ce 0xc006800b007a))) (q (q (w 0x1ab4030803d005a 0x2c0ac8150800b 0x1afc2708824801f 0x153420785788037) (w 0xc0028018805b 0xe600580050002 0xcc05081a103f9 0x5c400806d0216)) (q (w 0x5e00581ff099e 0x17cc08588070055 0x105401a892f035e 0x2c4a381ff0af2) (w 0x6ac40580c88057 0x1bc17b810301f6 0x12640ae80810646 0x63c0de817f012e)))))) (q (q (q (q (q (w 0x1d40e08077027e 0x133c4a3802b011e 0x99c0d18017001e 0xf400280390006) (w 0x2a42da402b8016 0x9417b89cf12c2 0x133c01b815d1166 0x2540e580fc804b)) (q (w 0xec0d5403380aa 0x28449c804b006b 0x22c01281090066 0xa40d6802700c2) (w 0x3c00281a3002e 0xe4073800304ce 0x133c2bc83d9005a 0x9601581ff007a))) (q (q (w 0x15fc013c1770985 0x28c1978a450482 0x7b2014c00b0142 0xa449c804d0076) (w 0x22c00781e7037a 0x941f083d5099e 0x5c03085070036 0xc13380050346)) (q (w 0x2c015803d0072 0xcbc01382408053 0x8cc01980a10146 0x133c00780290932) (w 0x6c01283e107aa 0x68c00b80610a0e 0xe40018267000a 0x9e005802b007a)))) (q (q (q (w 0x28449c81010069 0xf8401381090066 0x3c015802507aa 0x184283801b0116) (w 0x99c00281a3002e 0x3e01e80390006 0x16cc17b8147044d 0x6c007852d0a9e)) (q (w 0x99c0d180170a0e 0xe403081ff0006 0x1400c8005007a 0x84001400f8006) (w 0x174002c00f000a 0x219c04d802e801f 0x9e4307867d0d4e 0x9340b880030116))) (q (q (w 0x3c35681c907ca 0x5e00580a7000a 0x1d4c352844f015d 0x1a9c40581cb10ba) (w 0xbdc00b821b00c2 0x1ab4001826713b6 0x3e005800f000a 0x208439c81150d4d)) (q (w 0x1ab433e866d05fa 0x3e007800500c2 0x24c2d182c30021 0x75c009855712ce) (w 0x11c35680ab0012 0x85c133805d002a 0xc002800f0042 0xc00680610016))))) (q (q (q (q (w 0x17040314003801e 0x262001c0610006 0xbdc0e585b508d2 0x11436d80730d5a) (w 0x16005800305ae 0x116c22c86d703f1 0x29c37d850701ca 0x3601d80048013)) (q (w 0x170403081710012 0x26005808b003a 0x168c1f380cf007d 0xa7c28380e50c66) (w 0x242007c0a70006 0x200410789cb11aa 0x194007809f0eb6 0x864000830905c2))) (q (q (w 0xc004828f05ae 0xd5445e40018016 0x33c3528487026e 0x29c07286fb0d1a) (w 0xc14f800d0013 0x1842e0808b0002 0xb5c02082088003 0x402e400d8016)) (q (w 0x44018800c8023 0x74001829f0012 0x22c02d800b0002 0x424003400980c2) (w 0x294120833300da 0x1c9418780c1060e 0x2c14782d70046 0xc0008009010a)))) (q (q (q (w 0x246428d81cc8003 0x1140d38073093e 0xf9c01f40078016 0x16840678003053e) (w 0x2635280a7090e 0x2a006c28d0015 0x1b6c005401185ae 0x5613d800a8027)) (q (w 0x2a00bc0a71179 0x82400540198182 0x6e41e5805e8017 0xc14f85a50842) (w 0x69400c401b88a6 0x11a40db40198616 0x11404c84d90026 0x4006801100a6))) (q (q (w 0x6c2d0400d8006 0x3402e401b88a6 0x8a006c00f0036 0x36006801d8036) (w 0x1adc323814b00a1 0xbdc2da866d0cae 0x26426c801308d2 0x114000800d0022)) (q (w 0x6c00180070396 0x1e00e800f00ba 0x168a002c01b0009 0x1600285070012) (w 0x113c0f08469003d 0x6400585030b42 0x19c2004c0030002 0x21ac49986b900ae)))))))) (q (q (w 0x39422c80cf0a0e 0x5e2005c823036a 0xc0088001002a 0x77404381de8003) (w 0x72c0d380730eb6 0x1c00080090022 0x1afa003c01b0006 0x5c0da89330016)) (q (w 0x33c001829f08b2 0x1c07288230002 0x66c030801d000a 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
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
  intro h32 h42 h43 h44 h48 h50 h52 h58 h59 h61 h64 h96 h107 h112 h114 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438325 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z1212 u72 72),(R u71 Z2002 71),Z3446⟩,⟨Z506,Z1405,(R (R Z2433 u107 107) u112 112),Z4085⟩,⟨(R u71 Z730 71),Z1550,(R Z2752 u125 125),(R u71 Z730 71)⟩,⟨Z990,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u121 Z2933 121),Z990⟩⟩,⟨⟨(R u6 Z263 6),(R u121 Z1257 121),(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58) u170 170),Z3661⟩,⟨Z576,Z1430,(R Z2537 u114 114),Z4139⟩,⟨(R u65 Z834 65),Z1579,Z2788,(R u65 Z834 65)⟩,⟨Z1041,Z1849,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z1041⟩⟩,⟨⟨(R u1 Z382 1),Z1316,Z2317,Z4027⟩,⟨(R Z628 u69 69),(R Z1480 u125 125),(R Z2641 u123 123),Z4162⟩,⟨(R (R Z894 u66 66) u114 114),(R u65 Z1676 65),Z2823,(R (R Z894 u66 66) u114 114)⟩,⟨(R u70 Z1093 70),(R Z1901 u69 69),(R u128 (R u96 Z3299 96) 128),(R u70 Z1093 70)⟩⟩,⟨⟨(R u42 Z437 42),(R Z1372 u123 123),(R (R Z2376 u106 106) u112 112),Z4058⟩,⟨Z682,Z1513,(R Z2695 u114 114),Z682⟩,⟨Z935,(R (R (R Z1745 u66 66) u106 106) u114 114),Z2850,Z935⟩,⟨(R u71 Z1148 71),(R u70 Z1951 70),Z3375,(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1225 57),Z2011,Z3519⟩,⟨(R (R Z526 u67 67) u107 107),Z1409,(R u57 (R u50 Z2496 50) 57),Z4089⟩,⟨(R u96 Z771 96),(R u96 Z1561 96),(R u50 Z2759 50),(R u96 Z771 96)⟩,⟨Z1000,Z1831,(R u121 Z2944 121),Z1000⟩⟩,⟨⟨(R u70 Z279 70),Z1269,(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59) u171 171),Z3756⟩,⟨Z580,(R (R Z1453 u61 61) u157 157),(R u50 Z2560 50),(R (R Z4144 u48 48) u112 112)⟩,⟨Z847,(R u128 (R u96 Z1622 96) 128),(R Z2804 u114 114),Z847⟩,⟨(R Z1051 u69 69),(R Z1874 u5 5),(R u128 Z3198 128),(R Z1051 u69 69)⟩⟩,⟨⟨(R u65 Z403 65),Z1320,(R Z2326 u125 125),Z4033⟩,⟨(R u6 Z641 6),Z1488,(R Z2646 u123 123),Z4166⟩,⟨Z898,Z1687,Z2835,Z898⟩,⟨(R u70 Z1103 70),(R u6 Z1923 6),(R u128 (R u96 Z3308 96) 128),(R u70 Z1103 70)⟩⟩,⟨⟨Z450,Z1378,Z2382,Z4062⟩,⟨(R u7 Z700 7),(R u96 Z1518 96),Z2707,(R u7 Z700 7)⟩,⟨(R Z945 u67 67),(R u43 Z1760 43),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z945 u67 67)⟩,⟨(R u71 Z1155 71),(R u7 Z1967 7),Z3382,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u57 Z1232 57),Z2043,Z3598⟩,⟨Z556,(R u96 Z1414 96),(R u57 Z2503 57),Z4108⟩,⟨(R u1 Z795 1),(R u96 Z1565 96),(R u50 Z2766 50),(R u1 Z795 1)⟩,⟨Z1004,Z1836,(R u121 Z2979 121),Z1004⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1291 u58 58) u154 154),Z2269,Z3854⟩,⟨Z612,Z1460,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z4154⟩,⟨(R u50 Z858 50),(R u128 (R u96 Z1633 96) 128),Z2808,(R u50 Z858 50)⟩,⟨(R u6 Z1067 6),Z1881,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u6 Z1067 6)⟩⟩,⟨⟨(R u65 Z412 65),(R (R Z1344 u59 59) u155 155),(R u42 Z2334 42),Z4044⟩,⟨(R u70 Z661 70),Z1500,Z2681,(R u70 Z661 70)⟩,⟨Z916,(R u50 (R u42 Z1701 42) 50),Z2840,Z916⟩,⟨(R u7 Z1122 7),(R u70 Z1938 70),Z3319,(R u7 Z1122 7)⟩⟩,⟨⟨(R (R Z472 u66 66) u106 106),Z1385,Z2398,Z4072⟩,⟨(R u71 Z714 71),(R u96 Z1523 96),Z2730,(R u71 Z714 71)⟩,⟨Z951,Z1775,(R u128 Z2890 128),Z951⟩,⟨Z1170,(R u7 Z1978 7),Z3388,Z1170⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u121 Z1249 121),(R (R Z2062 u72 72) u112 112),Z3611⟩,⟨Z566,(R u96 Z1419 96),(R u121 Z2528 121),(R (R Z4132 u48 48) u112 112)⟩,⟨(R u65 Z824 65),(R u96 Z1570 96),(R u50 Z2771 50),(R u65 Z824 65)⟩,⟨Z1034,Z1842,(R u128 Z3096 128),Z1034⟩⟩,⟨⟨Z368,(R (R Z1295 u58 58) u154 154),Z2276,Z4017⟩,⟨Z619,(R Z1476 u125 125),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4158⟩,⟨Z872,(R u1 Z1656 1),Z2815,Z872⟩,⟨(R u6 Z1077 6),Z1889,(R u128 Z3247 128),(R u6 Z1077 6)⟩⟩,⟨⟨(R u42 Z425 42),Z1356,(R u42 Z2346 42),Z4048⟩,⟨(R u70 Z670 70),(R u96 Z1509 96),Z2691,(R u70 Z670 70)⟩,⟨Z928,(R u50 (R u42 Z1710 42) 50),Z2845,Z928⟩,⟨(R u7 Z1130 7),(R u70 Z1946 70),Z3351,(R u7 Z1130 7)⟩⟩,⟨⟨(R u43 Z493 43),(R Z1396 u32 32),Z2424,Z4076⟩,⟨(R u71 Z723 71),Z1545,(R Z2747 u125 125),(R u71 Z723 71)⟩,⟨Z981,(R (R Z1798 u67 67) u107 107),Z2908,Z981⟩,⟨Z1196,(R u71 Z1994 71),Z3417,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1216,(R u71 Z2003 71),Z3491⟩,⟨Z512,(R u96 Z1406 96),Z2488,Z4086⟩,⟨(R u71 Z732 71),Z1552,Z2753,(R u71 Z732 71)⟩,⟨Z993,Z1827,(R u121 Z2934 121),Z993⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u121 Z1258 121),(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170),Z3670⟩,⟨Z577,Z1433,(R u50 Z2547 50),(R (R Z4141 u48 48) u112 112)⟩,⟨(R u65 Z837 65),Z1586,(R Z2800 u114 114),(R u65 Z837 65)⟩,⟨Z1043,Z1850,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z1043⟩⟩,⟨⟨(R u65 Z396 65),Z1317,Z2320,Z4028⟩,⟨(R Z631 u69 69),Z1481,(R Z2642 u123 123),Z4163⟩,⟨(R (R Z895 u66 66) u114 114),(R u65 Z1679 65),Z2824,(R (R Z895 u66 66) u114 114)⟩,⟨(R u70 Z1095 70),Z1905,(R u128 Z3301 128),(R u70 Z1095 70)⟩⟩,⟨⟨(R u42 Z440 42),(R Z1373 u123 123),(R (R Z2377 u106 106) u112 112),Z4059⟩,⟨Z686,Z1514,(R Z2697 u114 114),Z686⟩,⟨Z937,Z1746,Z2856,Z937⟩,⟨(R u71 Z1150 71),Z1952,Z3376,(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z1226 57),(R (R Z2033 u8 8) u48 48),Z3524⟩,⟨Z527,Z1410,(R u57 (R u50 Z2497 50) 57),Z4104⟩,⟨(R u96 Z777 96),(R u96 Z1562 96),(R u50 Z2760 50),(R u96 Z777 96)⟩,⟨Z1001,Z1832,(R (R (R u121 Z2945 121) u123 123) u125 125),Z1001⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1274,(R (R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59) u171 171),Z3818⟩,⟨(R Z602 u5 5),(R (R Z1454 u61 61) u157 157),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),(R (R Z4145 u48 48) u112 112)⟩,⟨(R u50 Z849 50),(R u128 (R u96 Z1623 96) 128),(R Z2805 u114 114),(R u50 Z849 50)⟩,⟨(R Z1053 u69 69),(R Z1876 u5 5),(R Z3209 u125 125),(R Z1053 u69 69)⟩⟩,⟨⟨(R u65 Z405 65),Z1321,(R Z2327 u125 125),Z4034⟩,⟨(R u6 Z650 6),Z1490,Z2678,Z4167⟩,⟨Z907,Z1693,Z2836,Z907⟩,⟨Z1105,(R u6 Z1924 6),(R u128 (R Z3311 u112 112) 128),Z1105⟩⟩,⟨⟨Z453,Z1379,(R u43 Z2393 43),Z4063⟩,⟨(R u7 Z703 7),(R u96 Z1519 96),(R (R Z2721 u61 61) u181 181),(R u7 Z703 7)⟩,⟨(R Z947 u67 67),(R u43 Z1763 43),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z947 u67 67)⟩,⟨(R u71 Z1156 71),(R u7 Z1968 7),Z3384,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u57 Z1234 57),Z2049,Z3602⟩,⟨Z557,Z1415,(R u57 Z2505 57),Z4109⟩,⟨(R u1 Z798 1),(R u96 Z1566 96),Z2767,(R u1 Z798 1)⟩,⟨(R Z1025 u5 5),Z1837,(R (R Z2998 u106 106) u114 114),(R Z1025 u5 5)⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1292 u58 58) u154 154),(R (R (R Z2270 u106 106) u107 107) u112 112),Z3866⟩,⟨Z613,Z1462,Z2594,Z4155⟩,⟨(R u50 Z860 50),(R u96 Z1634 96),Z2811,(R u50 Z860 50)⟩,⟨(R u6 Z1071 6),Z1883,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u6 Z1071 6)⟩⟩,⟨⟨Z417,(R (R Z1345 u59 59) u155 155),(R u42 Z2335 42),Z4045⟩,⟨(R u70 Z664 70),(R Z1502 u32 32),Z2682,(R u70 Z664 70)⟩,⟨(R Z919 u3 3),(R u42 Z1704 42),Z2841,(R Z919 u3 3)⟩,⟨(R u7 Z1124 7),(R u70 Z1940 70),Z3320,(R u7 Z1124 7)⟩⟩,⟨⟨Z474,Z1390,(R u43 Z2399 43),Z4073⟩,⟨(R u71 Z717 71),Z1525,Z2736,(R u71 Z717 71)⟩,⟨(R (R Z977 u52 52) u148 148),Z1778,(R u128 Z2896 128),(R (R Z977 u52 52) u148 148)⟩,⟨(R (R Z1184 u8 8) u32 32),(R u71 Z1988 71),Z3390,(R (R Z1184 u8 8) u32 32)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u121 Z1251 121),(R u121 Z2107 121),Z3613⟩,⟨Z569,(R u96 Z1420 96),(R u121 Z2529 121),Z4136⟩,⟨(R u65 Z828 65),Z1575,Z2782,(R u65 Z828 65)⟩,⟨Z1035,Z1846,(R Z3102 u123 123),Z1035⟩⟩,⟨⟨(R u1 Z370 1),Z1303,Z2309,Z4018⟩,⟨Z622,(R Z1477 u125 125),Z2626,Z4159⟩,⟨Z873,(R (R Z1661 u41 41) u161 161),Z2817,Z873⟩,⟨(R u70 Z1086 70),Z1890,(R (R Z3263 u123 123) u125 125),(R u70 Z1086 70)⟩⟩,⟨⟨(R u42 Z431 42),Z1365,(R u42 Z2348 42),Z4049⟩,⟨(R u70 Z673 70),(R u96 Z1510 96),Z2692,(R u70 Z673 70)⟩,⟨Z929,Z1720,Z2846,Z929⟩,⟨(R u71 Z1139 71),(R u70 Z1947 70),Z3352,(R u71 Z1139 71)⟩⟩,⟨⟨(R Z495 u3 3),(R u96 Z1402 96),(R (R Z2429 u107 107) u112 112),Z4078⟩,⟨(R u71 Z726 71),Z1546,(R Z2748 u125 125),(R u71 Z726 71)⟩,⟨Z984,Z1799,(R u57 Z2927 57),Z984⟩,⟨(R u96 Z1200 96),(R u71 Z1997 71),Z3425,(R u96 Z1200 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u57 Z1220 57),(R u71 Z2004 71),Z3495⟩,⟨(R (R Z522 u67 67) u107 107),(R u96 Z1407 96),(R u57 (R u50 Z2490 50) 57),Z4087⟩,⟨Z735,Z1553,(R u50 Z2754 50),Z735⟩,⟨Z998,Z1828,(R u121 Z2942 121),Z998⟩⟩,⟨⟨(R u70 Z277 70),(R u121 Z1260 121),(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170),Z3689⟩,⟨Z578,(R (R Z1450 u61 61) u157 157),(R u50 Z2548 50),(R (R Z4142 u48 48) u112 112)⟩,⟨Z840,(R u128 (R u96 Z1617 96) 128),(R Z2801 u114 114),Z840⟩,⟨Z1045,Z1851,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z1045⟩⟩,⟨⟨(R u65 Z399 65),Z1318,(R Z2323 u125 125),Z4030⟩,⟨(R Z632 u69 69),Z1486,(R Z2644 u123 123),Z4164⟩,⟨(R (R Z896 u66 66) u114 114),(R u65 Z1681 65),Z2829,(R (R Z896 u66 66) u114 114)⟩,⟨(R u70 Z1100 70),(R u6 Z1918 6),(R u128 (R u96 Z3303 96) 128),(R u70 Z1100 70)⟩⟩,⟨⟨(R Z442 u2 2),(R Z1374 u123 123),(R (R Z2378 u106 106) u112 112),Z4060⟩,⟨(R u7 Z695 7),Z1516,(R Z2699 u114 114),(R u7 Z695 7)⟩,⟨Z939,(R u43 Z1748 43),Z2857,Z939⟩,⟨(R u71 Z1152 71),Z1958,Z3378,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u57 Z1229 57),Z2038,Z3551⟩,⟨(R (R Z552 u44 44) u140 140),(R u96 Z1412 96),(R u57 Z2499 57),(R (R Z4105 u48 48) u112 112)⟩,⟨(R (R Z787 u72 72) u112 112),(R u96 Z1563 96),(R u50 Z2764 50),(R (R Z787 u72 72) u112 112)⟩,⟨Z1002,Z1833,(R u121 Z2973 121),Z1002⟩⟩,⟨⟨(R u7 Z295 7),Z1275,(R (R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59) u171 171),Z3823⟩,⟨Z609,Z1456,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),(R (R Z4146 u48 48) u112 112)⟩,⟨(R u50 Z854 50),(R u128 (R u96 Z1626 96) 128),Z2806,(R u50 Z854 50)⟩,⟨(R Z1055 u69 69),Z1879,Z3211,(R Z1055 u69 69)⟩⟩,⟨⟨(R u65 Z409 65),Z1322,(R Z2328 u125 125),(R (R Z4040 u48 48) u112 112)⟩,⟨(R u6 Z651 6),Z1491,Z2679,(R u6 Z651 6)⟩,⟨Z911,(R u42 Z1698 42),Z2838,Z911⟩,⟨Z1110,(R u6 Z1925 6),Z3317,Z1110⟩⟩,⟨⟨Z459,Z1383,(R u43 Z2394 43),(R (R Z4069 u48 48) u112 112)⟩,⟨(R u7 Z704 7),(R u96 Z1520 96),(R (R Z2722 u61 61) u181 181),(R u7 Z704 7)⟩,⟨(R Z949 u67 67),(R Z1769 u3 3),(R (R Z2883 u64 64) u184 184),(R Z949 u67 67)⟩,⟨Z1158,(R u7 Z1976 7),Z3385,Z1158⟩⟩⟩,⟨⟨⟨Z187,(R u57 Z1235 57),(R (R Z2059 u72 72) u112 112),Z3603⟩,⟨Z560,Z1416,(R u57 Z2506 57),Z4111⟩,⟨(R u1 Z811 1),(R u96 Z1567 96),Z2768,(R u1 Z811 1)⟩,⟨(R Z1027 u5 5),Z1839,Z3052,(R Z1027 u5 5)⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1293 u58 58) u154 154),(R (R (R Z2271 u106 106) u107 107) u112 112),Z3868⟩,⟨Z616,Z1466,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4156⟩,⟨(R u50 Z863 50),(R u1 Z1644 1),Z2813,(R u50 Z863 50)⟩,⟨(R u6 Z1074 6),Z1884,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u6 Z1074 6)⟩⟩,⟨⟨Z421,(R (R Z1346 u59 59) u155 155),Z2337,Z4046⟩,⟨(R u70 Z667 70),(R Z1505 u32 32),Z2683,(R u70 Z667 70)⟩,⟨Z925,(R u50 Z1705 50),Z2843,Z925⟩,⟨(R u7 Z1127 7),(R u70 Z1941 70),Z3321,(R u7 Z1127 7)⟩⟩,⟨⟨(R u43 Z484 43),Z1391,(R u43 Z2401 43),Z4074⟩,⟨(R u71 Z720 71),Z1526,Z2742,(R u71 Z720 71)⟩,⟨Z978,Z1784,(R u128 Z2900 128),Z978⟩,⟨(R u96 Z1191 96),(R u71 Z1991 71),Z3412,(R u96 Z1191 96)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u121 Z1252 121),(R u121 Z2109 121),Z3645⟩,⟨Z574,Z1421,(R u121 Z2531 121),Z4137⟩,⟨(R u65 Z830 65),Z1576,Z2783,(R u65 Z830 65)⟩,⟨Z1037,Z1847,Z3158,Z1037⟩⟩,⟨⟨(R u1 Z376 1),Z1312,Z2311,(R (R Z4024 u48 48) u112 112)⟩,⟨Z625,(R Z1478 u125 125),Z2632,Z4160⟩,⟨Z876,(R u65 Z1670 65),Z2820,Z876⟩,⟨(R u70 Z1089 70),Z1892,(R u128 (R u96 Z3294 96) 128),(R u70 Z1089 70)⟩⟩,⟨⟨Z433,(R Z1370 u123 123),Z2363,(R (R Z4055 u48 48) u112 112)⟩,⟨(R u70 Z677 70),(R u96 Z1511 96),Z2693,(R u70 Z677 70)⟩,⟨Z931,(R (R (R Z1743 u66 66) u106 106) u114 114),Z2847,Z931⟩,⟨(R u71 Z1142 71),(R u70 Z1949 70),Z3372,(R u71 Z1142 71)⟩⟩,⟨⟨Z501,Z1403,(R (R Z2430 u107 107) u112 112),(R (R Z4082 u48 48) u112 112)⟩,⟨(R u71 Z727 71),Z1547,(R Z2750 u125 125),(R u71 Z727 71)⟩,⟨Z987,Z1812,(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185),Z987⟩,⟨Z1202,(R u71 Z1999 71),Z3427,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z1223 57),Z2005,Z3501⟩,⟨(R (R Z524 u67 67) u107 107),(R u96 Z1408 96),(R u57 (R u50 Z2493 50) 57),Z4088⟩,⟨(R u96 Z768 96),(R Z1555 u32 32),(R u50 Z2758 50),(R u96 Z768 96)⟩,⟨Z999,Z1829,(R u121 Z2943 121),Z999⟩⟩,⟨⟨(R u70 Z278 70),(R u121 Z1261 121),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3696⟩,⟨Z579,(R (R Z1451 u61 61) u157 157),(R u50 Z2551 50),(R (R Z4143 u48 48) u112 112)⟩,⟨Z845,(R u128 (R u96 Z1620 96) 128),(R Z2802 u114 114),Z845⟩,⟨Z1048,Z1852,(R u128 Z3195 128),Z1048⟩⟩,⟨⟨(R u65 Z402 65),Z1319,(R Z2325 u125 125),Z4031⟩,⟨Z633,Z1487,(R Z2645 u123 123),Z4165⟩,⟨(R (R Z897 u66 66) u114 114),(R u65 Z1682 65),Z2833,(R (R Z897 u66 66) u114 114)⟩,⟨(R u70 Z1102 70),(R u6 Z1920 6),(R u128 (R u96 Z3305 96) 128),(R u70 Z1102 70)⟩⟩,⟨⟨Z448,Z1375,(R (R Z2381 u106 106) u112 112),Z4061⟩,⟨(R u7 Z697 7),Z1517,Z2700,(R u7 Z697 7)⟩,⟨Z942,(R u43 Z1754 43),Z2859,Z942⟩,⟨(R u71 Z1153 71),(R u7 Z1965 7),Z3380,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨Z161,(R u57 Z1231 57),Z2040,Z3586⟩,⟨Z554,(R u96 Z1413 96),(R u57 Z2502 57),Z4107⟩,⟨Z792,(R u96 Z1564 96),(R u50 Z2765 50),Z792⟩,⟨Z1003,Z1834,(R u121 Z2976 121),Z1003⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1277,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3824⟩,⟨Z610,Z1457,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z4153⟩,⟨Z856,(R u128 (R u96 Z1629 96) 128),Z2807,Z856⟩,⟨(R Z1056 u69 69),Z1880,Z3231,(R Z1056 u69 69)⟩⟩,⟨⟨(R u65 Z411 65),Z1334,Z2329,Z4043⟩,⟨(R u6 Z653 6),Z1499,Z2680,(R u6 Z653 6)⟩,⟨Z913,(R u50 Z1699 50),Z2839,Z913⟩,⟨(R u7 Z1116 7),(R u70 Z1935 70),Z3318,(R u7 Z1116 7)⟩⟩,⟨⟨(R (R Z469 u66 66) u106 106),Z1384,Z2396,Z4071⟩,⟨(R u7 Z706 7),(R u96 Z1522 96),Z2729,(R u7 Z706 7)⟩,⟨(R Z950 u67 67),Z1773,(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z950 u67 67)⟩,⟨Z1163,(R u7 Z1977 7),Z3386,Z1163⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u121 Z1246 121),(R (R Z2061 u72 72) u112 112),Z3610⟩,⟨Z564,(R u96 Z1418 96),(R u121 Z2525 121),Z4112⟩,⟨(R u65 Z821 65),(R u96 Z1569 96),(R u50 Z2770 50),(R u65 Z821 65)⟩,⟨Z1032,Z1841,(R u128 Z3089 128),Z1032⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z1294 u58 58) u154 154),(R (R (R Z2272 u106 106) u107 107) u112 112),Z4015⟩,⟨Z618,Z1468,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4157⟩,⟨(R Z866 u2 2),(R u1 Z1650 1),Z2814,(R Z866 u2 2)⟩,⟨(R u6 Z1076 6),Z1886,(R u128 Z3246 128),(R u6 Z1076 6)⟩⟩,⟨⟨Z424,(R (R Z1347 u59 59) u155 155),Z2339,Z4047⟩,⟨(R u70 Z668 70),(R u96 Z1508 96),Z2690,(R u70 Z668 70)⟩,⟨Z926,(R u50 (R u42 Z1707 42) 50),Z2844,Z926⟩,⟨(R u7 Z1129 7),(R u70 Z1944 70),Z3328,(R u7 Z1129 7)⟩⟩,⟨⟨(R u43 Z490 43),Z1395,Z2422,Z4075⟩,⟨(R u71 Z721 71),Z1534,Z2745,(R u71 Z721 71)⟩,⟨Z980,(R (R Z1794 u67 67) u107 107),(R u128 Z2903 128),Z980⟩,⟨(R u96 Z1194 96),(R u71 Z1993 71),Z3415,(R u96 Z1194 96)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u121 Z1255 121),(R u42 Z2135 42),Z3651⟩,⟨Z575,Z1428,(R u121 Z2532 121),Z4138⟩,⟨(R u65 Z832 65),Z1578,Z2787,(R u65 Z832 65)⟩,⟨Z1039,Z1848,Z3178,Z1039⟩⟩,⟨⟨(R u1 Z379 1),Z1315,Z2315,Z4026⟩,⟨(R Z627 u69 69),(R Z1479 u125 125),Z2639,Z4161⟩,⟨Z882,(R u65 Z1673 65),Z2821,Z882⟩,⟨(R u70 Z1091 70),Z1895,(R u128 (R u96 Z3297 96) 128),(R u70 Z1091 70)⟩⟩,⟨⟨(R u42 Z434 42),(R Z1371 u123 123),Z2365,Z4057⟩,⟨(R u70 Z679 70),Z1512,(R Z2694 u114 114),(R u70 Z679 70)⟩,⟨Z933,(R (R (R Z1744 u66 66) u106 106) u114 114),Z2849,Z933⟩,⟨(R u71 Z1146 71),(R u70 Z1950 70),Z3373,(R u71 Z1146 71)⟩⟩,⟨⟨Z503,Z1404,(R (R Z2431 u107 107) u112 112),Z4084⟩,⟨(R u71 Z729 71),Z1549,(R Z2751 u125 125),(R u71 Z729 71)⟩,⟨Z989,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u121 Z2932 121),Z989⟩,⟨(R u96 Z1207 96),(R u71 Z2000 71),Z3443,(R u96 Z1207 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
