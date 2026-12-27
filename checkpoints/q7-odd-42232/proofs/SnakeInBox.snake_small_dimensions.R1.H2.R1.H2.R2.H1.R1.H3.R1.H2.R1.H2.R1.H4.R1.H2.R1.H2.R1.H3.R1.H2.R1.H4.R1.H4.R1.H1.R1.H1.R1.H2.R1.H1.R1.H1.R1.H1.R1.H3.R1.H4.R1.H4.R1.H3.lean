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
private def s2473922 : Store4 := (node (node (node (node (node (lf 548883) (lf 11611234469) (lf 16040714443) (lf 12482723845)) (node (lf 270353) (lf 31339638464533) (lf 6913024035) (lf 126454038577176)) (node (lf 10404224882845128286226) (lf 855787295844221098) (lf 62129856929895) (lf 983152)) (node (lf 88253503491431971867082756) (lf 1630279) (lf 3227925) (lf 88253503491431971867082756))) (node (node (lf 303109) (lf 4228243495) (lf 753684) (lf 1089662)) (node (lf 14161191059) (lf 34638441930791) (lf 60480052543558) (lf 100067638165556)) (node (lf 10805813403) (lf 12685107357) (lf 131407344681134) (lf 10805813403)) (node (lf 100616656707747) (lf 43985364631620) (lf 3178801) (lf 100616656707747))) (node (node (lf 40134926082057) (lf 11216124826914660876304) (lf 990912328639266970) (lf 15704580202)) (node (lf 99516339626131) (lf 1515577) (lf 1925227) (lf 12214796342)) (node (lf 12819112095) (lf 12819292335) (lf 2007220) (lf 12819112095)) (node (lf 252224121671548936) (lf 129207314784459) (lf 3342663) (lf 252224121671548936))) (node (node (lf 253969) (lf 12282405043) (lf 69825364451407) (lf 15435874321)) (node (lf 711652314142883974) (lf 101717107875993) (lf 1941613) (lf 13422788680)) (node (lf 3422855203) (lf 15235326147) (lf 3178761) (lf 3422855203)) (node (lf 129204227498147) (lf 14027432133) (lf 3187075) (lf 129204227498147)))) (node (node (node (lf 1335429) (lf 12685025453) (lf 1712209) (lf 14630469637)) (node (lf 1319057) (lf 252230719546621972) (lf 15504007363) (lf 10201563160)) (node (lf 120409073885339) (lf 1548349) (lf 62129856897071) (lf 1032312)) (node (lf 774711505958748292) (lf 6912811079) (lf 3195163) (lf 774711505958748292))) (node (node (lf 1351813) (lf 11879702695) (lf 770118) (lf 1187975)) (node (lf 7748434236364146507923) (lf 30239992635415) (lf 131407277777095) (lf 126455917625396)) (node (lf 12684861589) (lf 1564735) (lf 62129789829168) (lf 12684861589)) (node (lf 127005875314855) (lf 128107132035271) (lf 3178809) (lf 127005875314855))) (node (node (lf 7379382255801213173892) (lf 797232803100295312) (lf 8389369947) (lf 1015815)) (node (lf 1237015) (lf 66524279136297) (lf 495455339820105770) (lf 119859250413626)) (node (lf 12819095703) (lf 12819341473) (lf 8389361724) (lf 12819095703)) (node (lf 128104447402149) (lf 129207314768067) (lf 3342667) (lf 128104447402149))) (node (node (lf 1302673) (lf 12550856883) (lf 12913288357382577569822) (lf 1187952)) (node (lf 252219172996694024) (lf 1531963) (lf 7315742797) (lf 14630715482)) (node (lf 6644129827) (lf 1613893) (lf 3178765) (lf 6644129827)) (node (lf 129205167022243) (lf 15906611405) (lf 1106053) (lf 129205167022243)))) (node (node (node (lf 1597575) (lf 15906349229) (lf 12396716465226540220432) (lf 15704563818)) (node (lf 1543675923) (lf 134702322458773) (lf 7315677253) (lf 102265856147496)) (node (lf 120409073868947) (lf 68723570860077) (lf 69826438324303) (lf 120409073868947)) (node (lf 56627600613411) (lf 113812943986883) (lf 3195173) (lf 56627600613411))) (node (node (lf 188423) (lf 16040452267) (lf 14564262040) (lf 12080701492)) (node (lf 3556941843) (lf 252231819058266134) (lf 1071984270166999206) (lf 12080611380)) (node (lf 1302559) (lf 69823216705583) (lf 802866) (lf 1302559)) (node (lf 127005875364007) (lf 8560262142083443769480) (lf 3277117) (lf 127005875364007))) (node (node (lf 9887797121271134814212) (lf 3557187619) (lf 8389369933) (lf 10201735192)) (node (lf 3691192343) (lf 66524279119897) (lf 130307900334283) (lf 12483231802)) (node (lf 10805829785) (lf 1450145) (lf 8523595838) (lf 10805829785)) (node (lf 6789194545579406164104) (lf 6241755211) (lf 3195229) (lf 6789194545579406164104))) (node (node (lf 1433735) (lf 12550824083) (lf 999920078052524192) (lf 1032209)) (node (lf 6789122479188201341064) (lf 279256166205636634) (lf 68727060930637) (lf 15435956326)) (node (lf 8338730055520019054755) (lf 565315) (lf 3293453) (lf 8338730055520019054755)) (node (lf 3020251173) (lf 7449747535) (lf 1187973) (lf 3020251173)))) (node (node (node (lf 873787397950718084) (lf 4228259887) (lf 14698569923) (lf 1089656)) (node (lf 3422740499) (lf 9002839869819446395028) (lf 7248560164) (lf 11275206696)) (node (lf 4093878299) (lf 11658617006051033448476) (lf 110620845065368920025317422) (lf 4093878299)) (node (lf 56628540203047) (lf 927851487757353094) (lf 3162411) (lf 56628540203047))) (node (node (lf 1237127) (lf 1450033) (lf 120410684874907) (lf 13422878792)) (node (lf 3557007381) (lf 855785096552530070) (lf 128108608430249) (lf 119858981978166)) (node (lf 4228112407) (lf 11732412989545260630046) (lf 1859795) (lf 4228112407)) (node (lf 1384489) (lf 12175328519692063703115) (lf 3309887) (lf 1384489))) (node (node (lf 1417373) (lf 3691405331) (lf 14832853149) (lf 12215001142)) (node (lf 87421443301523) (lf 101717107974313) (lf 1071986469458690250) (lf 126457259802696)) (node (lf 1319065) (lf 5033730115) (lf 3219847) (lf 1319065)) (node (lf 8560118009301034107016) (lf 7315497029) (lf 3285391) (lf 8560118009301034107016))) (node (node (lf 1695919) (lf 33538661834773) (lf 811075) (lf 100065759117336)) (node (lf 7969822190145161560200) (lf 105016045559979) (lf 15906717900) (lf 15704391786)) (node (lf 29140078370853) (lf 630853) (lf 3244303) (lf 29140078370853)) (node (lf 4094009381) (lf 7449862223) (lf 12080021509) (lf 4094009381))))) (node (node (node (node (lf 548899) (lf 12684992683) (lf 14966972615) (lf 12483338298)) (node (lf 401425) (lf 33538661720085) (lf 7181459523) (lf 128653061865496)) (node (lf 10404368998033204142098) (lf 855787295844221082) (lf 69826572574827) (lf 1015920)) (node (lf 99517145063587) (lf 4899528771) (lf 3277077) (lf 99517145063587))) (node (node (lf 565253) (lf 7449468967) (lf 557076) (lf 139271)) (node (lf 10403111059) (lf 34638441930775) (lf 60480052543526) (lf 102266661453876)) (node (lf 10537361557) (lf 103916399665309) (lf 131407076245678) (lf 10537361557)) (node (lf 127004935774371) (lf 40136872591368) (lf 3211569) (lf 127004935774371))) (node (node (lf 79790579942186610048679940) (lf 11879702701) (lf 999919527894007962) (lf 917511)) (node (lf 99516339658901) (lf 31339772813353) (lf 59930565173291) (lf 12214829110)) (node (lf 10671579287) (lf 12819292319) (lf 68726792364093) (lf 10671579287)) (node (lf 252227970163589128) (lf 120410416439491) (lf 3162443) (lf 252227970163589128))) (node (node (lf 385041) (lf 12550840499) (lf 69825364451359) (lf 15436226662)) (node (lf 819742003734659206) (lf 12416622761) (lf 7584194667) (lf 13422805064)) (node (lf 2886000675) (lf 13624729795) (lf 3211529) (lf 2886000675)) (node (lf 129205167038635) (lf 15906513101) (lf 3219847) (lf 129205167038635)))) (node (node (node (lf 1597573) (lf 15906250925) (lf 62127843434569) (lf 14630821978)) (node (lf 1450129) (lf 270245118056103956) (lf 15504007331) (lf 10201579544)) (node (lf 102815008776339) (lf 33539064504365) (lf 69826572574799) (lf 1032316)) (node (lf 810742502000967812) (lf 6912794691) (lf 3244315) (lf 810742502000967812))) (node (node (lf 1613957) (lf 16040468655) (lf 770070) (lf 10201653272)) (node (lf 1220629) (lf 34638307581975) (lf 128108608413863) (lf 128654940913716)) (node (lf 14832345237) (lf 34638576148527) (lf 62129789599792) (lf 14832345237)) (node (lf 100617059360931) (lf 128106595131529) (lf 3211577) (lf 100617059360931))) (node (node (lf 7379454313395251101828) (lf 1466419) (lf 6241869853) (lf 1106044)) (node (lf 30238247673875) (lf 66524279136281) (lf 495455339819909162) (lf 126456320278586)) (node (lf 14966579351) (lf 1564861) (lf 69826438225983) (lf 14966579351)) (node (lf 128104984289447) (lf 1053955576194228418) (lf 3178833) (lf 128104984289447))) (node (node (lf 1433745) (lf 12282388643) (lf 14967070927) (lf 1187960)) (node (lf 88520954929301) (lf 34638710399019) (lf 8389533805) (lf 14630748250)) (node (lf 11208532131) (lf 4899512387) (lf 3195149) (lf 11208532131)) (node (lf 837765199746654370) (lf 1695823) (lf 139269) (lf 837765199746654370)))) (node (node (node (lf 1335443) (lf 8707709976289488486564) (lf 14027448525) (lf 917509)) (node (lf 1812111379) (lf 6936804533563976614036) (lf 7315677221) (lf 119858042454056)) (node (lf 837756402579759250) (lf 68723570860061) (lf 69826438324271) (lf 837756402579759250)) (node (lf 56628003282983) (lf 127007083520195) (lf 3227941) (lf 56628003282983))) (node (node (lf 319495) (lf 12819226791) (lf 1794139) (lf 12214919222)) (node (lf 29139004497941) (lf 279253966913847318) (lf 1044962122311188646) (lf 12080627764)) (node (lf 2080595991) (lf 69823216705567) (lf 2007267) (lf 2080595991)) (node (lf 6715398561535624495238) (lf 8560262142083443753096) (lf 3309885) (lf 6715398561535624495238))) (node (node (lf 1286289) (lf 3557187603) (lf 8389369885) (lf 11274616849)) (node (lf 3691175955) (lf 66524279021593) (lf 130307900334251) (lf 12483264570)) (node (lf 1319071) (lf 855787295642878112) (lf 3162371) (lf 1319071)) (node (lf 8560118009301034123428) (lf 5436448837) (lf 3342685) (lf 8560118009301034123428))) (node (node (lf 1695879) (lf 1482805) (lf 1859683) (lf 1187966)) (node (lf 7969714099905612644488) (lf 279256166205571098) (lf 68727060930605) (lf 15436021862)) (node (lf 1351717) (lf 5167980613) (lf 3326221) (lf 1351717)) (node (lf 7315234859) (lf 6375989323) (lf 10201636888) (lf 7315234859)))) (node (node (node (lf 1089541) (lf 7449485359) (lf 14698569875) (lf 1015813)) (node (lf 225194276496244755) (lf 9002857884217955877012) (lf 6577225764) (lf 11275272232)) (node (lf 4093878293) (lf 11658900734477227884572) (lf 110621361574202983892762670) (lf 4093878293)) (node (lf 88858040197222780681601030) (lf 1035941177349128326) (lf 3195179) (lf 88858040197222780681601030))) (node (node (lf 1368199) (lf 62125695688745) (lf 999920078253867210) (lf 14630838362)) (node (lf 83417800140907063963435012) (lf 828762948696850582) (lf 15638249672) (lf 126456051843126)) (node (lf 6375596055) (lf 12819325111) (lf 1859763) (lf 6375596055)) (node (lf 31339370061861) (lf 120410416455883) (lf 3350935) (lf 31339370061861))) (node (node (lf 1679517) (lf 3959840803) (lf 121510666272924) (lf 12482723857)) (node (lf 100615582834835) (lf 101717107974297) (lf 1071986469458690218) (lf 128656283091016)) (node (lf 1335331) (lf 6644359235) (lf 3227907) (lf 1335331)) (node (lf 10994520702001000833058) (lf 7315628109) (lf 3309935) (lf 10994520702001000833058))) (node (node (lf 927837191354318982) (lf 29140480991253) (lf 811043) (lf 102264782405656)) (node (lf 1269787) (lf 105016045559963) (lf 15906717868) (lf 15704457322)) (node (lf 3020234789) (lf 112713432342723) (lf 3260687) (lf 3020234789)) (node (lf 7315234853) (lf 16040730831) (lf 12080685108) (lf 7315234853))))) (node (node (node (node (lf 9518817198302440767492) (lf 15906218155) (lf 16040714439) (lf 13422362629)) (node (lf 663569) (lf 270246767524986916) (lf 7181459491) (lf 10201464856)) (node (lf 120407194837147) (lf 846779546229620890) (lf 69826572574823) (lf 1032304)) (node (lf 99517413499043) (lf 56629748359235) (lf 3162391) (lf 99517413499043))) (node (node (lf 1122437) (lf 7449600047) (lf 6174572564) (lf 1187847)) (node (lf 14161207443) (lf 34638307680295) (lf 56631426072614) (lf 109963242962996)) (node (lf 12684861595) (lf 12685058221) (lf 62129856946257) (lf 12684861595)) (node (lf 100617059377319) (lf 43985364631560) (lf 3309873) (lf 100617059377319))) (node (node (lf 79791760533807327459983364) (lf 11879702697) (lf 1810525) (lf 1106032)) (node (lf 702645114753925252) (lf 31339772813337) (lf 61030076801067) (lf 12214845494)) (node (lf 12819095707) (lf 860289795624386718) (lf 8389492828) (lf 12819095707)) (node (lf 252227970163572744) (lf 129206509461699) (lf 3195211) (lf 252227970163572744))) (node (node (lf 385055) (lf 12148170915) (lf 8523604047) (lf 15704662122)) (node (lf 1253401) (lf 12416622745) (lf 68727060930667) (lf 126458467762266)) (node (lf 3422871587) (lf 14161600707) (lf 3227913) (lf 3422871587)) (node (lf 129204361715875) (lf 14832738501) (lf 1105925) (lf 129204361715875)))) (node (node (node (lf 1204359) (lf 12684992677) (lf 62127843418185) (lf 15435874309)) (node (lf 1712273) (lf 270246767524872212) (lf 15772442819) (lf 98967321215016)) (node (lf 120407194820755) (lf 33539064504349) (lf 69826572574767) (lf 120407194820755)) (node (lf 810742502202318980) (lf 6912860231) (lf 3277083) (lf 810742502202318980))) (node (node (lf 1105927) (lf 11745452199) (lf 573462) (lf 11274616839)) (node (lf 29138736029715) (lf 279253966913945638) (lf 131407143297191) (lf 12080513076)) (node (lf 14832607389) (lf 34638576148511) (lf 62129655382064) (lf 14832607389)) (node (lf 127005338427555) (lf 7969930299079227113608) (lf 3309881) (lf 127005338427555))) (node (node (lf 237585) (lf 3691421747) (lf 68725718605901) (lf 1032199)) (node (lf 1677910035) (lf 31339638497305) (lf 131407546245323) (lf 128655343566906)) (node (lf 14966841503) (lf 1548473) (lf 8523726942) (lf 14966841503)) (node (lf 97318121808009) (lf 1679437) (lf 3211601) (lf 97318121808009))) (node (node (lf 1695889) (lf 12282388627) (lf 14967070879) (lf 1015825)) (node (lf 88520954912905) (lf 34638576115755) (lf 7584194637) (lf 14630764634)) (node (lf 11476967587) (lf 5167947843) (lf 3244301) (lf 11476967587)) (node (lf 1053937981860438178) (lf 5436465223) (lf 1187845) (lf 1053937981860438178)))) (node (node (node (lf 1597587) (lf 1433647) (lf 14027448521) (lf 1089648)) (node (lf 3422724115) (lf 9002857885867424759972) (lf 6644342821) (lf 126455112319016)) (node (lf 981871590655615122) (lf 68723570810925) (lf 69826438291535) (lf 981871590655615122)) (node (lf 56628540153895) (lf 127007486189767) (lf 3227943) (lf 56628540153895))) (node (node (lf 581639) (lf 16040452263) (lf 52233044189211) (lf 12482723847)) (node (lf 1946361877) (lf 105015642742935) (lf 1071984270166769830) (lf 102266795671606)) (node (lf 4228112411) (lf 69823216672815) (lf 2007251) (lf 4228112411)) (node (lf 8486285992611741450374) (lf 1663051) (lf 3162431) (lf 8486285992611741450374))) (node (node (lf 1679505) (lf 3959873587) (lf 12839492372788972978204) (lf 11275477032)) (node (lf 3691241495) (lf 11511025036863824265240) (lf 130307900137643) (lf 12483280954)) (node (lf 10805813401) (lf 1597507) (lf 3187075) (lf 10805813401)) (node (lf 8560118005452542083208) (lf 6241787981) (lf 3162463) (lf 8560118005452542083208))) (node (node (lf 1433759) (lf 33538930286643) (lf 843875) (lf 92369177608216)) (node (lf 7969822190145161576596) (lf 270248416591036442) (lf 8389501005) (lf 15436054630)) (node (lf 2751766563) (lf 5167980613) (lf 3162383) (lf 2751766563)) (node (lf 3288703013) (lf 6375989319) (lf 11274616837) (lf 3288703013)))) (node (node (node (lf 73733) (lf 4228243499) (lf 6241689621) (lf 1089660)) (node (lf 10134659219) (lf 9002857885867424645268) (lf 7248314404) (lf 11275305000)) (node (lf 6241361941) (lf 12685107381) (lf 131407411994831) (lf 6241361941)) (node (lf 88859811084653856798556166) (lf 1646665) (lf 3244331) (lf 88859811084653856798556166))) (node (node (lf 1630343) (lf 62125695672361) (lf 999920078253867162) (lf 15435874311)) (node (lf 86321931657363) (lf 855785096552431766) (lf 15638249640) (lf 128655075131446)) (node (lf 6375858207) (lf 12819325103) (lf 1728691) (lf 6375858207)) (node (lf 26940786647049) (lf 129206509478091) (lf 3211591) (lf 26940786647049))) (node (node (lf 1679533) (lf 3959840787) (lf 1826911) (lf 12483436602)) (node (lf 100615985504407) (lf 12416639145) (lf 1062978719843958954) (lf 13422690376)) (node (lf 2617548835) (lf 441393450110713923) (lf 3260675) (lf 2617548835)) (node (lf 10994736874783114616866) (lf 14832738507) (lf 3342703) (lf 10994736874783114616866))) (node (node (lf 1187857) (lf 33538930286629) (lf 7181492323) (lf 109961363914776)) (node (lf 50031738740763) (lf 105015911211163) (lf 15906472108) (lf 15704490090)) (node (lf 3557105701) (lf 112163408068740) (lf 3293455) (lf 3557105701)) (node (lf 7315365933) (lf 13893198023) (lf 12214255621) (lf 7315365933))))) (node (node (node (node (lf 1204357) (lf 11879686309) (lf 16040845519) (lf 13422862408)) (node (lf 1187977) (lf 270246767524986900) (lf 15772475619) (lf 10201530392)) (node (lf 120407060603027) (lf 855786745484361882) (lf 62129856897103) (lf 1015928)) (node (lf 99517413531813) (lf 5302198343) (lf 3277079) (lf 99517413531813))) (node (node (lf 1220741) (lf 11879702699) (lf 6375923735) (lf 1105937)) (node (lf 12013756563) (lf 34638307680279) (lf 60480052314150) (lf 119858847760436)) (node (lf 14832345243) (lf 12685058205) (lf 62129789829200) (lf 14832345243)) (node (lf 127005338443943) (lf 43985364615176) (lf 3277107) (lf 127005338443943))) (node (node (lf 110512261243017) (lf 11879686313) (lf 6241869901) (lf 1106040)) (node (lf 810733704834072708) (lf 66524279136309) (lf 495455339820105802) (lf 109963645616186)) (node (lf 14966579355) (lf 12819341497) (lf 8389492796) (lf 14966579355)) (node (lf 97318121824421) (lf 129207314800843) (lf 3293515) (lf 97318121824421))) (node (node (lf 9961593105864873607174) (lf 12148170899) (lf 8523603999) (lf 917521)) (node (lf 252215324504653832) (lf 12416524441) (lf 8389501035) (lf 14630649946)) (node (lf 6644097059) (lf 8338874188302428700867) (lf 3293449) (lf 6644097059)) (node (lf 129205167055019) (lf 15906480325) (lf 1089543) (lf 129205167055019)))) (node (node (node (lf 1335431) (lf 15906218149) (lf 12396576851988690042896) (lf 15436128358)) (node (lf 1204243) (lf 99517816152213) (lf 15772442787) (lf 100066832859176)) (node (lf 120409073901723) (lf 68723570860085) (lf 69826438324327) (lf 120409073901723)) (node (lf 1368103) (lf 98531217785703672605851654) (lf 3277089) (lf 1368103))) (node (node (lf 73735) (lf 12819226795) (lf 14564270233) (lf 11275395112)) (node (lf 1677893651) (lf 279253966913945622) (lf 1071984270166999238) (lf 12080578612)) (node (lf 8117414157133615939732) (lf 69823216705591) (lf 811059) (lf 8117414157133615939732)) (node (lf 127005875298467) (lf 8560262138234951729288) (lf 3178813) (lf 127005875298467))) (node (node (lf 630829) (lf 3959857203) (lf 68725718605853) (lf 1106046)) (node (lf 2080579607) (lf 66524279119913) (lf 131407546245291) (lf 12483166266)) (node (lf 1297054836638056464) (lf 1548465) (lf 8523726910) (lf 1297054836638056464)) (node (lf 128104984289445) (lf 5167996997) (lf 3342673) (lf 128104984289445))) (node (node (lf 1302663) (lf 12550824099) (lf 1826977) (lf 1187964)) (node (lf 119307280490633) (lf 279256166205636650) (lf 7584194605) (lf 128658296356966)) (node (lf 11476983971) (lf 5167947843) (lf 3260685) (lf 11476983971)) (node (lf 1417261) (lf 6376005711) (lf 1089553) (lf 1417261)))) (node (node (node (lf 1597603) (lf 3288719399) (lf 14027432137) (lf 983045)) (node (lf 1812127763) (lf 9002857885867424759956) (lf 7248560196) (lf 128654135607336)) (node (lf 1946378261) (lf 68723570810909) (lf 69826438291503) (lf 1946378261)) (node (lf 56628540137507) (lf 127007486173379) (lf 3309863) (lf 56628540137507))) (node (node (lf 1122439) (lf 16040583343) (lf 51683221266458) (lf 12483354682)) (node (lf 3556974613) (lf 855785096552530086) (lf 1071983720075411622) (lf 109963377180726)) (node (lf 6375596059) (lf 69823216672799) (lf 2007219) (lf 6375596059)) (node (lf 8486322024707295297670) (lf 12175256455500821782594) (lf 3277119) (lf 8486322024707295297670))) (node (node (lf 1286277) (lf 3691405347) (lf 14832853197) (lf 12080783412)) (node (lf 84022336846697872777953286) (lf 12416639157) (lf 131407411962059) (lf 119860189937736)) (node (lf 1319069) (lf 4765294659) (lf 3195139) (lf 1319069)) (node (lf 8560118009301034123400) (lf 6241755205) (lf 3318163) (lf 8560118009301034123400))) (node (node (lf 1695903) (lf 33538661834789) (lf 876643) (lf 98966247473176)) (node (lf 7969822190145161576584) (lf 279255615845777434) (lf 8389500973) (lf 15436071014)) (node (lf 3557072931) (lf 598085) (lf 3211535) (lf 3557072931)) (node (lf 4094042157) (lf 7449731143) (lf 11275378728) (lf 4094042157)))) (node (node (node (lf 172037) (lf 7449468971) (lf 753732) (lf 1032197)) (node (lf 10403094675) (lf 1499191) (lf 1892455) (lf 11275321384)) (node (lf 6241624093) (lf 12685107373) (lf 131407411994799) (lf 6241624093)) (node (lf 88859811120685952352403462) (lf 44535120453641) (lf 3309867) (lf 88859811120685952352403462))) (node (node (lf 1122313) (lf 11215841098488869093392) (lf 999920078253801626) (lf 15436144742)) (node (lf 99516071190675) (lf 855784546461073558) (lf 15638003880) (lf 12214730806)) (node (lf 10805829783) (lf 12819325087) (lf 134155586912434) (lf 10805829783)) (node (lf 252227970163589156) (lf 120410282221763) (lf 3227975) (lf 252227970163589156))) (node (node (lf 918828892453732484) (lf 92484965266054652776169490) (lf 8523604059) (lf 13422960712)) (node (lf 100615985488019) (lf 12416639129) (lf 1071985919098699946) (lf 13422755912)) (node (lf 2885984291) (lf 13356277955) (lf 3350935) (lf 2885984291)) (node (lf 129204361732267) (lf 15906480331) (lf 3252619) (lf 129204361732267))) (node (node (lf 139273) (lf 33538930286613) (lf 6913024067) (lf 119856968712216)) (node (lf 50031738707987) (lf 102816351084699) (lf 1957999) (lf 15704506474)) (node (lf 3557138469) (lf 112163609419908) (lf 3326223) (lf 3557138469)) (node (lf 11879686315) (lf 14966972619) (lf 12214902838) (lf 11879686315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3da386c1a90965 0x15dc033470f85c2 0x155c2f185768e23 0x664389c00500ce) (w 0xcbc2a74715832e 0x1c3629d870c8e2f 0x1c66131831d0605 0x1c6e2ba85e10b95)) (q (w 0x1442a985e10ad1 0xf2426e471d800a 0x154c002471f891a 0x1c862aa80b10aa7) (w 0x1442b5c5590ad5 0x17a392c5770e47 0x136c26f821107be 0x1ca6243853e8e4f))) (q (q (w 0xaba395c1950559 0xcfc181472d81a2 0x1cc6088843c8e5f 0x1cce181814d0879) (w 0x1c5239ac0ab0841 0x110239bc0d501a6 0x122c00c473987be 0x1cf611b807a8e77)) (q (w 0x1cfe23b84e30991 0x1cf23a0c1e909bd 0x11e40024405880a 0x12622acc5590aae) (w 0xddc24d473d88ea 0x93c18782848e87 0x16fe2ef85be8e8b 0xfe425047478af2)))) (q (q (q (w 0x16523a4c38d0852 0x9ac00c45958bbe 0x11d424d474b84da 0x1d3e282854e8e9b) (w 0x1d4613082d90575 0x1d4e13082d70571 0x1d56011801f0845 0x15323abc2690571)) (q (w 0xfdc2a647598a16 0xca42a8475b8852 0x1d7e275873c8ebb 0x15dc2c4c5e30b11) (w 0xc0a2bbc0670206 0xfe42a7476184c6 0xfc42a647638aa2 0x1d9e119807a8ecb))) (q (q (w 0x12c23a8c1a90ea1 0xcec3ab47698352 0x11d428284a28eaf 0xa6419380c48ed7) (w 0x11d4252476d852a 0x1dc623a84a08edf 0x843a647738a0a 0x1dde30687758046)) (q (w 0x15123bcc5150a99 0xc3c178477b89d6 0x19c2af857e8efb 0x98c18e82948abf) (w 0x1dfe12283528aff 0x1d922eac5e10ba9 0x13ac2a3476587de 0x15ec2ec85b68f03))))) (q (q (q (q (w 0xaea3c1c0670672 0x63c2584785831e 0x63c25b478788e6 0x1e2e0ac80f68f13) (w 0x1e2a3c6c395095d 0xf941be478b85ce 0x1e4616e82b68f1f 0x176a2e1c5e10b85)) (q (w 0x19c28c857d0bae 0x1e561bb84968f27 0x154a3cbc4e70a89 0x2dc21045538aaa) (w 0x1e6623b85308aab 0x108a2b4c56900a1 0x2cc143479b816e 0x1e7612682ae8167))) (q (q (w 0x19a3cfc3810859 0x178c2ab47258e4a 0x11dc27184968aaf 0x1e8e12c85308f43) (w 0x125a3d2c4e70a8d 0x13a623b84e906f2 0x125a3d3c25d0a61 0x143c25147a986ea)) (q (w 0x1eb628784a08f57 0x15323d7c4770931 0x6bc25b47b18a06 0x1ed620d81128f67) (w 0x10aa3dbc377083d 0x3dc32847b981a2 0x17c4244873a8f77 0x654251473b8c52)))) (q (q (q (w 0x1efe05b82888f7b 0x1cf23a3c74700cd 0x9a418047c182fa 0x1d0624787408f87) (w 0x15223e2c5050a99 0x32421547c7861e 0x1f2e27584968f93 0x10b23e6c0c901e1)) (q (w 0x15e403347cf8712 0x1f4615584a68af3 0x1dc23e9c4e30f5d 0xe0421447d58712) (w 0x1f6607986508faf 0x153a3edc4450ef5 0xb9c1a947dd8652 0x17c4314874a8fbf))) (q (q (w 0x29e05381128c53 0x1e52213c4270749 0x10b23a5c47709c6 0x93c14247e18192) (w 0x15ec2ec85868fc7 0x1f822c3c06701ae 0x13ac33447e18702 0x1f9633784450a8a)) (q (w 0x1bba2bac5e10ae9 0x1b1a3f3c47508ee 0xec3b347e98f6e 0x1fae1bb86d68ecf) (w 0x1fb61a180dd0571 0xd2e1a6834b056d 0x15423f7c3ed0851 0x1fce19b87f188ce)))))) (q (q (q (q (q (w 0x13ea3fac1a9056d 0x136a27cc4f900ba 0xc741a944fb89c2 0xc0409287268fef) (w 0x11d42514125860e 0x1fe618485468e4f 0xc023fdc2630601 0x1c6c03347fd83d2)) (q (w 0x11be23783528e37 0x1fe21f8c3f10a59 0x85c15647ff89d6 0x15ac2d142178432) (w 0x122b5c23f00a2 0x13942a345578aae 0x200e22f84289003 0x15c602885d70ae1))) (q (q (w 0xa862a782a10ed5 0xab2402c11d050d 0x19a403c2250446 0x78c18045758aea) (w 0x202e02380f89013 0xf1c243851d09b1 0x203e1ea8526901b 0x3da408c45f0aa1)) (q (w 0x9a43fa4813808e 0x6260148188902b 0xdfa0c5c0290315 0xac1be437f8056) (w 0x6d601d81b486fb 0x6320dbc03b036d 0xe4071418d8052 0x6ce01d81b281c7)))) (q (q (q (w 0x1012070c03901c1 0xdc0244405807a 0x92604582488093 0x312063c027018d) (w 0xdc02540c5804e 0x12e01e8398806f 0x1e3a1ccc03d0735 0x7c05d439b8056)) (q (w 0x104604284108177 0x112021c01d0085 0x214207401d803a 0xe3e01a838e808b) (w 0x66a0cfc033033d 0xcc0ce419b8066 0x35e01880d6833b 0x8fa0c0c0210301))) (q (q (w 0x2040a7423f8106 0x53e04182408103 0x1c52120c2df0fd9 0xc439b440f8066) (w 0x156e2ad80048e2b 0x142002c55d0009 0x15b4028455d8ade 0x1462b980508adb)) (q (w 0x19a2b7c57b00cd 0x169c12f40678afa 0x15ce2f0858484bf 0x16d22bdc5e10b31) (w 0x178c2c8457d8bc2 0x16462f1859a8b0b 0x17422ccc5e30b89 0x177c2b2459b8bc6))))) (q (q (q (q (w 0x16062ef85808acb 0x156a2c9c5df0b25 0x1764002455b8bbe 0x15762ec855c800b) (w 0x159a2b7c5d90add 0x175c2e345678bae 0x19e2eb80668b4f 0x62028c5bb00a1)) (q (w 0x1cc00c40398072 0x16d62f2801880e7 0x62016c02d0031 0xf400c403b8076) (w 0x1be0378018807b 0x62038c0710031 0x18ec00c45bb8c4e 0x171e31b80188b8b))) (q (q (w 0x622e8c62f0031 0x18ac00c45d78c7e 0x177e31880188bb3 0x622f0c6390031) (w 0x193c00c45e38c82 0x189e32380188bcb 0x62315c64b0031 0x191400c462f8c66)) (q (w 0x36006807a8033 0x1ea007c00f00f5 0x17a403d40118022 0x10e017804280f7) (w 0x10a00ec02f0039 0x1fc00e402f80fe 0x10e0128048803b 0x16d201bc025006d)))) (q (q (q (w 0x179c01640498036 0x1fe2f785ba805b 0x171203dc5f100f5 0x180c2e345b58c16) (w 0x17162fb85d08b77 0x17622e3c60f0bad 0x17ec2ef45d18be6 0x176630385e08baf)) (q (w 0x17922efc6110bc5 0x186431345e18c42 0x179630e862a8bc7 0x622f4c5ff0c5d) (w 0x5ec39e40198c2a 0x136410284de8be3 0x18761e483668c17 0xa6414b820d0311))) (q (q (w 0x136430584fc8c4f 0xf401d84b68c57 0xa4013829c8c5f 0xde04380368c63) (w 0x38a319c489095d 0x99429f46378296 0x9c14c4639891e 0xcbc2a8463b8052)) (q (w 0x13ac27386f88c7f 0x191623b84968c83 0x191e3f384e7092d 0x1bfa325c6450dfd) (w 0x192e325864f89ce 0x12da39bc47d0f55 0x8d40b8478f835a 0x1040e247ab8462))))))) (q (q (q (q (q (q (w 0xb2433a47ed85a6 0xb4c33c48178596 0x49240bc8170d1e 0x954156481983d2) (w 0x1a34163868e9037 0xb2416786a0903b 0xde420f481d903a 0x20861988586903f)) (q (w 0x15341fb8747071d 0x1c923a3c0350662 0x14aa411c3330662 0xcbc15748258476) (w 0x70c0ae819e904f 0x5e4142415d838a 0x120c29841798616 0x198431e8724833f))) (q (q (w 0x20a619985508617 0xb3c0bcc24f02f1 0x20b611c852a9057 0x1c4a40fc447103d) (w 0x87c2bb482f8902 0x15de0be849c843f 0xc243f1c17d0fc5 0x20ce02083a69063)) (q (w 0x20d6008800d0075 0x93c18680b9050d 0x20e605c8420906f 0x20ee24781e109b5) (w 0x107a41ec3770939 0x2c4210436d86da 0x86c11181be907f 0x88e23b86fa8437)))) (q (q (q (w 0x2082420c3770845 0xf5c21148218666 0x11ec2ac48438842 0x21161fb84288ab3) (w 0xdb62b4836d0aad 0xe8a423c4750e85 0x140c356484986ee 0x1414354484b8d56)) (q (w 0xdb4388484d8d5a 0x11943bc436d8aea 0x1d6e232875a909f 0x772428c0b90515) (w 0xb3c3f144c5898a 0x130e26181dc8fc7 0x17122f1c00f0bc5 0x8640e14853801e))) (q (q (w 0x4cc04b810290ab 0xbc421a8550812f 0x4400785d68267 0x151a21ac657001a) (w 0x2166188885789ee 0x17c2413c255104d 0xcc438845f189ee 0x1434412485b8666)) (q (w 0x151c0f982ee904b 0xc34059485d8622 0x77417b40b3849e 0x149c1ed872290bf) (w 0x14c2430c54b10b6 0xc3440248638ab2 0x12041b9838e90cb 0x16fc2168531083e))))) (q (q (q (q (w 0xdb42bc87230006 0xcbc199885b1042 0xf5439140038662 0x87a1b6c85b10c2) (w 0xbc417780b1026e 0x219210fc24f050e 0xf6c2bb4821849e 0x21960d582b690c3)) (q (w 0x1cb2433c1470881 0x155c42d472d865e 0x219e433843a90d3 0xb3405981790e45) (w 0xd6e1ad838e859b 0x1e02435c7c90571 0x13cc294486d861e 0x8fc296486f847a))) (q (q (w 0x5a60b484c290e3 0x10a2261c4750ded 0xc3c3f148738706 0x12040c884a28fc7) (w 0x21d627985468323 0x8f429648778622 0x219243dc4f310f3 0xc4c2a4486584d6)) (q (w 0x13ee27d852c90fb 0xa2424c80ad0ab1 0xb3443fc17d09da 0x19b4324824f1103) (w 0xd4a441c2cf0c36 0xb7c0ae82391062 0x220c344801d02b2 0x216c2bc85650b2a)))) (q (q (q (w 0x1b0c16785050a16 0x192433687070e06 0xcbc1998329073a 0x5762a8854d0662) (w 0x119442d887f1045 0x186c3368649049e 0x165616780b31056 0x20dc1b6883f0005)) (q (w 0x19b43248465049e 0x20ac16780038c36 0x2204388436d8b2a 0x19b4324824f08ce) (w 0x217a2cac2cf0c36 0x2c40e0810302ce 0x1c8c421824f0506 0x93c41b821f0a62))) (q (q (w 0x16442c4882b059e 0x58c0ee42838e22 0x159400e828282c7 0xe74233845f0af2) (w 0x165430d866d0c92 0x1d8c2a785030a1a 0x574383870306da 0xe0425f84ae82bb)) (q (w 0x1bf4141c4870852 0x1ec427f85050dea 0x20ca1b6c7030a9a 0x208c206852707b2) (w 0x109c07445898a96 0x163c1668081081a 0x153c286856f0e22 0x5e423384650b12)))))) (q (q (q (q (q (w 0x19b432480b30082 0x107a040c2cf0c36 0x20dc391837310c2 0xc2a7850d0e22) (w 0x19b4324846708ca 0x5e438186e10c36 0x1b841b68081059e 0xe0ae87070e06)) (q (w 0x206127830d10a1 0x153a059c5610039 0xc421640e98a06 0x14342a74031806a) (w 0x14aa0bcc33102bb 0x1d1a166c0850106 0x11e421485510666 0x108a186c53108ea))) (q (q (w 0x93c186436d8156 0x1152186c39d0ca6 0x108c1bc84950102 0x166c2ac80b1107e) (w 0x117c29881790e22 0x194c127846708ca 0x112040c62d0bea 0x20418644278b96)) (q (w 0x1a52186c0030d32 0x13fc28286970506 0x20434c854d0f62 0xe0018699061a) (w 0x15343d885050ddd 0xa0e3e480f68103 0xc361b183fd0095 0x1c422c4c0b71081)))) (q (q (q (w 0x1114210458f90c6 0x16563f187008b23 0x18b6226844f1045 0x1656001886d0b29) (w 0x1a62329c86d0d31 0x2dc143474789d6 0xc2ca86529057 0x1656230854c8007)) (q (w 0x21a2329c15901f1 0xe2418c383070e 0xa1a419c00f0022 0x10b2421c0ad04a6) (w 0x88415848518706 0x4f4388485f855e 0x177a434c3f510c3 0x1daa43fc4890916))) (q (q (w 0x1c8c43448818442 0xfd41e980449107 0x149c2ba85cb092e 0x4f423a84eb059a) (w 0xe2401a854f1102 0x2206282854d07ea 0x1282441c0351105 0x220623a85051102)) (q (w 0x221623d82510a61 0xa1242bc31510ad 0x80c18348878a5e 0xd7c1cc42038606) (w 0xe2c1c687129113 0x54406e80f09117 0x62446c027004a 0x13ac00c488f8ef6))))) (q (q (q (q (w 0xde41b8871c9123 0x225644085c69127 0x11ec2a948978032 0x10f42da489988f2) (w 0x10f422485b49137 0x227e22e842a913b 0x1eda450c17d0931 0x5f43d748a388a2)) (q (w 0x92c3cc86108f5f 0x14c4248841e8c23 0x107414448a58a8a 0x22a62bb817d114f) (w 0x14c4455c4950845 0x175c2e880b70512 0x2400382e305ce 0x136a456c2c10016))) (q (q (w 0x201c2a748af83ce 0x18c42fd48b1866a 0x2400388908c63 0x4ec38848b38016) (w 0x5e43b182af0e46 0x6c197885d0c7e 0x6412585ef0bce 0x15142288547023e)) (q (w 0x2c00480071166 0x22d6069809a8497 0x18c245bc30f0a8d 0xb042a38309061e) (w 0x1882318c8b30a6e 0x17ec13085ff0496 0x18c44598547061e 0x217c441842c8497)))) (q (q (q (w 0x6c06887b9055e 0x11943ac46318bde 0x8543f987110eb3 0x642f785e700f6) (w 0xf1c0058009000e 0x14f421e843b021e 0x47c2288723088a 0x17bc2a383150036)) (q (w 0x151422485b50c42 0x98c2eb82690bfe 0x2412585bb1166 0x1c4203dc0070016) (w 0x1544286850b066e 0x184403d845d0a9a 0x114418a87230c42 0x6c2a28547023e))) (q (q (w 0x6445985ef0bce 0x9a42ff82630bae 0x242f2824b0b76 0x108203dc0070016) (w 0x107a125c11f0236 0x3ca308c3d307aa 0x9c0128159085e 0x22e610b852a9107)) (q (w 0x17ea45dc31d0601 0x1ec16082c70c76 0x15742d883188c77 0xd241a380f0917b) (w 0xeda1a3c027004a 0xb1c30c434986b2 0x9c012865286b3 0x4cc410821e8ca7)))))))) (q (q (q (q (q (q (q (w 0x1f1c2a7863f0ec6 0xcbc12a85ef0bce 0x87e3108359061e 0x58e17787a502c5) (w 0x13d41acc4510a89 0x58c18985691043 0x4ec03385750b3e 0x1d8c15782ad100e)) (q (w 0x6c42e854f0c7e 0xcbc12a85ef0bce 0x1114099889a82c7 0x18dc1bb8143083e) (w 0x10bc078860701c6 0x14d418481590ca6 0xb2c31d82930be6 0x1c01481630582))) (q (q (w 0x9c012800b0012 0x1884197825500f6 0x18642ff821f0bf6 0x2400385e50c06) (w 0x15742d841338016 0x108c08f83d70636 0x2dc2f7801b0aaa 0x2400385e482c7)) (q (w 0x1c447421f8016 0x16c610f800b0012 0x114422983150c61 0x1c21785d11056) (w 0xb1c126800b0012 0x34444185f28c63 0xebc1c0842d0192 0x2252015c02b004a)))) (q (q (q (w 0x64318802b0972 0xae0058009000e 0x1c42318c31510e9 0x1d9406487f310be) (w 0xbc0ac83a701e2 0x1c8c2c485630be6 0x11442298377115a 0x9c012801b10ae)) (q (w 0x6e412685ef0bce 0x17fc163802b0c0e 0xae2d88621043e 0x93414285431151) (w 0x22922c4c2c702fa 0x15122c4c589049a 0x13d42bb85b187ae 0xabc09d85508c6f))) (q (q (w 0x11e43904337866e 0xf6424d863b88f6 0x7f418d85b30ae2 0x46c2f785e70036) (w 0x16cc31d88a08b67 0x179c00d8289050a 0x16ce0be82c7049a 0xddc2b080b70039)) (q (w 0x7dc0fe81c50aee 0xa24142811b0636 0x16bc0be82c7049a 0x7617485890b66) (w 0x15d20e2c7650089 0x742e242858a22 0x2c00480070056 0x1cfa00ec1330bfe))))) (q (q (q (q (w 0x6c45e402b8a06 0xcdc38d401b8bde 0x1fb4285852f008a 0x21bc10d84990a5a) (w 0x151c00d817b03ee 0x1dec275845108a6 0x174430a85ef0bce 0xb0417185c505ca)) (q (w 0x1ec013831d0526 0x2c2fd85e50052 0xba400e80070012 0x6e2ff86210266) (w 0x186200ec0b50841 0xe1c214401b8036 0x1124210413388ca 0xc6e22485488437))) (q (q (w 0x10b21c3c3ed0821 0x10c41c481590f9a 0xfb63038027004a 0x144616f815906a5) (w 0x162621d840709b1 0xfb6329842f07d9 0x17ec14987ff0bc9 0xfb42e882d10b67)) (q (w 0x2c00480070052 0x179e160807b004e 0x1ec15d87e1096d 0xd1c14945ef8036) (w 0xb3c16985fb0be6 0x17bc15a81a90b8a 0x13fc28185df090e 0xa419486210a9e)))) (q (q (q (w 0x9c0058009000e 0xd1e160801b00f6 0x1fd42e282cf0b65 0xa42f3860f068e) (w 0x9c0058009000e 0x1854160801b00f6 0xa061408422868f 0xba1a3c3470c31)) (q (w 0x117c21545618ac2 0x179e06487848b67 0x2400384eb0bc9 0x1fe42f245ef8016) (w 0x17bc2bb85fb0526 0x24003802906ee 0x17be03d80270016 0xdae1b584790935))) (q (q (w 0x2400385ef0031 0x143c2a745ef8016 0x17be2f786068bff 0x63c2e383890edd) (w 0x17bc2fb81d50352 0x2c00480070052 0x17be303801b004a 0xadc15d834301c1)) (q (w 0x1856224841e8bef 0x179418488b30a8d 0x174405b85fb0526 0x108c03d80270052) (w 0xddc0058009000e 0x44c44e45d18c0e 0xa4c18e85e50a6a 0x2400380290532)))))) (q (q (q (q (q (w 0x1ec02b80270016 0x205425f4057888a 0x14c230cc01b0676 0x1d1445b863b8926) (w 0x175c30c8603049e 0x3c43e4845d00ae 0x2234013802502b2 0xddc1a3841f0036)) (q (w 0x24003800b0c0e 0x17441f6860f0bca 0x2c00480070bde 0x643b585c680af) (w 0xa40ea81a9031e 0x940058009000e 0x14bc45440258036 0xc2414985d71142))) (q (q (w 0x9c014877b0a8e 0x87c275834700f6 0x2400385c50032 0x220400c40278016) (w 0x9425c88968053 0x2c0048007004e 0x96310821f00ae 0x58a013c4630aa1)) (q (w 0x126421081fd0a86 0xa24146852f049e 0x2dc16e85c502fa 0x6c0058009000e) (w 0x382003c025068e 0xb5c2fd40098286 0x1e00d8025000e 0x2e243851f115d)))) (q (q (q (w 0x9400382df0be5 0xb7415e40078036 0x5dc12882888037 0xb7419d8814804b) (w 0x156c0fe856c80af 0x14bc129824b0932 0x941b88289051a 0x1c72012c42302fa)) (q (w 0x10aa03dc17b02ea 0xd720b1c42d07ea 0xd1e1c5821f8772 0x21821aec2ed0a61) (w 0x117c2a643b987de 0x171610081ea87db 0x1db202fc00700bd 0x1c09245d1800e))) (q (q (w 0x17be003862e824b 0xea01ec0070079 0x1c039403b800e 0xe6003803880e7) (w 0x1c2037c00700dd 0x1c40c4071800e 0x17ee00388348be7 0x10a2003c0071065)) (q (w 0x2842e8435786ae 0x14f42fb40a18532 0xab427f87888bef 0x156a301c32f0e2e) (w 0x1272303c7a304ae 0xa4a307c0230042 0x15a2149c29d0a6e 0xc3c18a83390afa))))) (q (q (q (q (w 0x15f627a87a8853b 0x17a30cc25b0a61 0x15a2096c3e9025a 0x15142a484f10626) (w 0x57610c815c8c43 0x18be13782710bd1 0xa54094821100bd 0x7a426e46538532)) (q (w 0x1d1600a80c48e43 0x157c0ba8219037d 0xe3c2de85c10aae 0x86627184c682eb) (w 0x4840c481c706a5 0xadc180830302de 0x16419d82d70526 0x48409187188243))) (q (q (w 0x2243fb41218676 0x165c0cd408b8116 0x2204334419b80ce 0x22241d944e38cde) (w 0x14bc14445bd8762 0x117423847658936 0x1e1604680890edb 0xec41d9835f06f9)) (q (w 0x1e26046808700aa 0xe4c314875d057d 0x63c0ba44ab8956 0x154427f850b096e) (w 0x189403e85ed0a9a 0x198c3d88665090e 0xeb41be842906aa 0x33c06686590956)))) (q (q (q (w 0x234043805501a2 0x19543f28785073a 0x32433186690972 0xda43eb83ac80ab) (w 0x15432880f306da 0x1e140468089010e 0x1eea02ac0c90fca 0x32402a82c105a6)) (q (w 0x12e432a8089010e 0x10ac27186630f12 0x1e1202ac7e50f0a 0x38a046c42b0fca) (w 0x3ce07c80f7013a 0x108c05580b70fb1 0x97a0bac089010e 0xa9c0b08831000a))) (q (q (w 0x5d424d85510706 0x1e141bb84290a62 0x11cc39d87e5011e 0x198c312807d0bda) (w 0x32402a865f09c6 0x3243a94175811a 0x2342a8832904bf 0x218a1aac7e50f0a)) (q (w 0x18942f680d3054e 0x244129828886db 0x19542ad82cf02fa 0x12dc21a81a9110a) (w 0xe0c1b6865906aa 0x10a438885790702 0x1a42f6806d0266 0x4e4312807d00d6))))))) (q (q (q (q (q (q (w 0x15442a6822509fe 0x1540ba865f011a 0x138c33187e50f0a 0x236088844080ab) (w 0x19aa099c4490a89 0x139c24c417580aa 0xdb6088830486ab 0x10ea1c1c2770a61)) (q (w 0xfe429344ab8792 0x1dec33743ef87de 0x18a628b854e89c7 0x1cc2271c4e30cd1) (w 0xfe442246658836 0x1cc616e87f487f3 0x1c440e2815d0a55 0x17b402887230b9e))) (q (q (w 0x14a239dc62500fa 0x1d76279854703ee 0x19bc2a684670e76 0x33c233842a8e77) (w 0x1e160fb852c819f 0x172c27981c50a8e 0x33c38885750e46 0x10c41ce873b0a1a)) (q (w 0x19a433980550eb6 0x1944312807d0bda 0x19bc271845108a6 0x143419a854e80ab) (w 0x716022852c819f 0x19aa218c4190a7d 0x119c339405580aa 0x1cee22985488ca3)))) (q (q (q (w 0x11442a284f50cdd 0x5d433947898cde 0x33c318872482eb 0xb9432c84350fe6) (w 0x1a42f6806d05be 0x1ea6312807d00d6 0x151c3ddc1f91079 0x33c388872309e6)) (q (w 0x189403e85ed0fe6 0xcec04544f38eb6 0x21dc32b865d0117 0x119c38846578c62) (w 0x189441181790aa2 0x1f262f6807d0e46 0x1f362a881390855 0x31a328c6730ca2))) (q (q (w 0x32406b80f1011e 0x394044808700a6 0x195416781c280a7 0xe241cf8663102a) (w 0x14ac1108053085a 0x15d4286815d0a9e 0x197419d808b086a 0x195c2b485730f92)) (q (w 0x19a43d484f30cb2 0x17b403684e308a6 0x189403e806b00d2 0x10bc32f875b0f12) (w 0x1540ba866b0cde 0x44a029c6510ce6 0x113439140558026 0x13bc2b44069889e))))) (q (q (q (q (w 0xc240b9829480d7 0x139c23b87a50932 0x1f623a849680db 0x1c9a043c1f90e49) (w 0x22628b854f0442 0x136a045c3630095 0x5b40c440d783d2 0x20f40de83a682eb)) (q (w 0x7e40fb81be837b 0xe7e1718294837f 0x44a226c7230771 0xcbc40d444f802a) (w 0x13ce00785fa89c7 0x17ba2b9c0530ecd 0x14c0068011001e 0x2605180088bdb))) (q (q (w 0x171a2fdc78d0bd9 0x14c007800d0022 0x1896243887e8b8f 0x5a22e2c16d0b89) (w 0x123c390416983e6 0x1946245878e83e7 0xee232ac03510d1 0x11f43d643b9810a)) (q (w 0x86623b821888fb 0x222a185c60d0615 0x8403d4035806a 0x195e0dc800280f7) (w 0x181a14ec3170539 0x130432346078a5e 0x180e12a86028c8f 0x8d4279c05309e5)))) (q (q (q (w 0x197602381d88cb3 0xdf232fc1490809 0xdf61d783b107c2 0x342f246638732) (w 0x19a6029800f0022 0x14dc29981e70249 0x34003412580a6 0x28c089400780a6)) (q (w 0x19be27586ce8cd7 0x110c21d81270225 0x1c861ee83ca8ce7 0x14dc29981ad02e1) (w 0x12bc2018572835b 0x1d9e0a685330962 0x1e423c4c1a303a9 0x2204356478d834a))) (q (q (w 0x1e4606c806e8f1f 0x6023d4c77b0d61 0x1e620cbc195032e 0xb2c35047ad84aa) (w 0x19ae0a1866a8f93 0x175a3ebc01501c1 0x10f22ebc27104de 0xf0402f8459020a)) (q (w 0x8bc0f5410580a6 0x3400885ba8fb3 0x7aa3f2c053001e 0x7ae26e84d90462) (w 0x12cc31982350365 0x197c25842358a76 0x12c602982bb0966 0x18ce029801110a5)))))) (q (q (q (q (q (w 0x197e108820f0525 0x178e02980110bc5 0xd520c5c20d0315 0x2044385435588ee) (w 0x7f445e47ed8dd6 0x17e029805e8fef 0x10a202c0530809 0x14c008404380a6)) (q (w 0x36029800c8023 0x17ca007c053001d 0x14c32945f380a6 0x14e029812c8ca7) (w 0x1e4a096c2fd0fb1 0x17a3c9c54f0ec6 0x3a40cc321063e 0x1a431041e583ca))) (q (q (w 0x1d8c23185750e22 0x1a60bc88770aa2 0x21dc31685750c41 0x142c2ca462d8666) (w 0x5e4034862d0b2b 0xc4c188871c80d3 0xbdc179825b04ba 0x4241e0805e85e7)) (q (w 0x17a316c43d0876 0xaea38ec327064a 0x30c14b481b8352 0x20c616f87569057) (w 0x412142c5130509 0x1040e0410588da 0x10407341c185a6 0x1640c4404185a6)))) (q (q (q (w 0xe9a073c5d1018a 0x1fd21c3c3a3070e 0x15b2289c26105b2 0x147400347f58b26) (w 0x2bc03d48338a3e 0xd0400382ba906b 0xd0c2b9826105ae 0x214e189856a908b)) (q (w 0x101c0a68237001d 0x3400885e090bb 0x534203823710c3 0x21a6258873090c7) (w 0x206a43ac33b0605 0x2174431487f85ba 0x12e41c9870c90bb 0x8ce11981b28e1b))) (q (q (w 0x1e22431c1870525 0x1c7441547898306 0x13ac24c482b80be 0x218600788609107) (w 0xcae195832d0e21 0x38a196c4190955 0x1bf2255c1430146 0x1bf2444c7030f42)) (q (w 0x1b72445c7030fa6 0xa52446c6f10712 0x1df2447c71d05ae 0x48c089477d849e) (w 0x225e44086ce912b 0x226e0a68145087d 0x227611b822f09b5 0x228637f87a10e09))))) (q (q (q (q (w 0x1c020c2c1850425 0x19042a348a99102 0x106420d8070915b 0x225604f8894915f) (w 0x62459c2d70c4d 0x139c3d748bf801a 0x1b1416386b289cf 0xa6e38e829a8f5f)) (q (w 0x230634e86570d61 0x1b4a425c84b0d65 0x106c04648c19182 0x1c1c45486f2811b) (w 0x1e41a248a98e12 0x230e16b8296868b 0x22ca462c71d052d 0x98444748b384c2))) (q (q (w 0xd1603b8344911f 0x1ba463c45900bd 0x14fe29f863904ce 0x1a31cc2c90e55) (w 0x1f2c38548c98292 0x78c26e47cb8e0a 0x1bc428786f89197 0x141428186ee8a1f)) (q (w 0x5f4358450f8a1e 0x1b4c19786c282fb 0x23360a388948ddf 0xadc01c81ab000d) (w 0x233422041ab8572 0x79426d48cf8876 0xcbc39548d1891e 0x234e18782f48e57)))) (q (q (q (w 0x1ba46ac8810d7d 0x1d4291410d821a 0x3c014886091af 0x1f2a014c6690b8e) (w 0x3401444c38986 0xb1c16886788053 0x136411884dc8cf3 0x236617182988f97)) (q (w 0x1a2a46dc09d0071 0xd23dcc6c50f72 0x19442f748dd81a6 0x47420f45ef8bda) (w 0x1fd40c046518846 0x14f43d588ae8feb 0xbc410e81dc915f 0x11ac21d42f185ea))) (q (q (w 0xec00d48df878e 0xb24395401b8072 0x90c109472b84aa 0xf1c2c4424383be) (w 0x28e05180388b13 0xaf627980070579 0x29a470c0dd000d 0x238e29e844110ce)) (q (w 0xa20d8c1b1056d 0xa6038807300de 0x239626c87cb0a45 0x1522392c0890e49) (w 0x1a72473c4250236 0x101c25b417d82fa 0x43c18348e98806 0x1ff613787fc91d7))))))))) (q (q (q (q (q (q (q (q (w 0x219c2c487cb0021 0x11dc37e48ed8832 0x11ac236801091df 0x231e22b88c691e3) (w 0x178a317c2690c5d 0xb9441545e3801a 0xdb6138836c9057 0xc0243ac26910e9)) (q (w 0x14a2479c31f040a 0xb2435a48f58a0a 0xf4c20848f78d22 0x21521d1c3a3074a) (w 0x93c17741938326 0x173c1d143a5861e 0xb5c15e43a38abe 0x1ada15ec06f00e2))) (q (q (w 0x1f3a1e9c6a5058e 0x1282208c3890fa2 0x36c01c47d188fe 0x114c228856890ab) (w 0x227e44f843c91f3 0x23ee36787170d7d 0x14c247ec8450571 0xb5c15b48ff849a)) (q (w 0xfcc1a4490184c2 0xde427a84968693 0x114c12585489207 0x119c3888723120b) (w 0xce2484c3f5120f 0x19c01a85b904b6 0x4e404c8429054e 0x5d204cc42b0a62)))) (q (q (q (w 0xc5c39d41758402 0x128401989088b73 0x2243ba854b0e4e 0x1f2019c4751206) (w 0x17a2d8c4f50b62 0xf6c24b473b83c6 0x24261bc841f0eeb 0x1cea30ec48d0c39)) (q (w 0x1cee18183010212 0x18ca43ec45310f9 0x7840c24633801a 0x14541c684a0830b) (w 0xe361e0881883c3 0x17ca485c1f30ffa 0x182a2f9c48f04de 0xe9a486c48d0792))) (q (q (w 0xbc1c3490f805e 0x108a1c3c5630b9a 0x206439d427b84f6 0x12640fc85468e77) (w 0x158c487491189ee 0xb8c0c381d08ac7 0x10ec3da843e921f 0x244e11783028f6b)) (q (w 0x154a48ac26f0609 0xdc4298825d04b6 0x1e9e3d3855284b7 0x5c247fc8ff0d89) (w 0x2444483491783d2 0x184c33384750a2a 0xca28ac8810c86 0xce23a854f1222))))) (q (q (q (q (w 0xca3cec2c70f39 0x199c2d880890a2a 0x11d404c40339102 0x220432186130cce) (w 0xcc04485510ef2 0x2663d1840e8067 0x14c411081650335 0x119c1c580990a9e)) (q (w 0x1442e984548133 0x1dac1fa809882cb 0x11d425e81b90ee6 0x141433686490c36) (w 0x1c0a04cc0330e06 0xce01980990f8a 0x7dc0ae83d50899 0x47c29485270a9e))) (q (q (w 0x66e02287848133 0x15d42e58821120e 0x15142a380990a1a 0x18f4233860d09d6) (w 0x1bc41ce84650cc2 0x11c14140998dea 0xa0e1718159085e 0xc2c38885591221)) (q (w 0x20842158139019a 0x1a04306863d0cc2 0x14342858283019b 0x151c2a68551023e) (w 0x1bc427580990a8a 0x12f401984bb0dea 0x914478832c8507 0x3e407b835311b6)))) (q (q (q (w 0xb9c0ac842f008e 0x142c19485f3019a 0x47c36584ff0a1a 0x2042a884450612) (w 0x15142a388b70a9a 0x1aa437a86f109d6 0x12f401980990506 0x1f1437a40338976)) (q (w 0x22f412d85688103 0x151c2a281f908a6 0x3361c185468133 0xf5c04c42838d66) (w 0x187c33882730a8a 0x130c27584750c9a 0x1c2c37b87050ebe 0x11d43af82830066))) (q (q (w 0x1c1438584eb0dee 0x8240e840338066 0x78c1b64099841a 0x1a8c168867a8413) (w 0x82438f85e08507 0x106430e41e383c6 0x12341e488ec8413 0x1294154853086db)) (q (w 0x10d418787e48553 0x16c1f487b48707 0x11363378544881f 0x231225dc24706a5) (w 0x60c14944bd85c6 0x3c44844c385c6 0x52407b4515801a 0x196c45e41418282)))))) (q (q (q (q (q (w 0x18761eb87748ba7 0x1aba321c4450a89 0xeec3da42c38586 0xeee03b805b08ae) (w 0x1c7e13088450355 0x1b523b9c16b0075 0xddc3714775912e 0x1e1600788be8ef3)) (q (w 0x140628785010dfd 0x235a287c3e909f9 0x141438547b580ee 0x48c06248918e06) (w 0x1dcc2e8409f813e 0x98420d84190bee 0x1f2c2e284dc818b 0x17161bb86c68247))) (q (q (w 0x19722e8c5070e21 0x84402945f785ce 0x175e13185d680a7 0xd2232ec539115d) (w 0x9840904349879e 0xf3e24587b28243 0x14023b9c24f11a5 0x91c4874501893e)) (q (w 0x8d600b82348f67 0x145215ec0730579 0x18042e945158022 0x1c7e16b871e8ba7) (w 0x92062c5350189 0xc8c09040258eaa 0xc8e43b86208243 0x1886277817f0e79)))) (q (q (q (w 0x34008800f0bb1 0x225e3ba86d28bb3 0x6da457c4eb0e09 0x22fe0ec81d50452) (w 0x1b0a462c0d511b9 0x123421848d391aa 0xe2e1c587d08863 0xe3a101c20303d9)) (q (w 0x2342f0435786ae 0x13f42878738811b 0x2fc06c80a88bc3 0xdfe1f3837e8e73) (w 0xdf20c6c20d0319 0x10f2106c3af06c2 0xc121b0c4430e42 0x211c37a437d9226))) (q (q (w 0x1c860d281d687cf 0x1f4602d805909f9 0x1aa4359878f0d61 0x1b1446986ba8f1f) (w 0x23560298304908f 0x1a12316c8c70c59 0x4ba340c6811102 0x225c365415782ae)) (q (w 0x235e3408688912f 0x12ba46ec2270601 0x12ba476c40107fa 0x8d2483c4b30cb2) (w 0x20f436d42358726 0x244e11b8520921f 0xf3e20083fd079d 0xff61e3851d0e81))))) (q (q (q (q (w 0x246636e85030db5 0x243a48dc74b0d49 0x80c183490f86aa 0x100c20384ae8407) (w 0x247e28f84de923b 0x1f7a073c0e70c4d 0x12e40e947df82a2 0x248e1c983669243)) (q (w 0x16c1df806f0225 0xefe17388128227 0x19de33c87c90ced 0x1a7233cc7710de9) (w 0x69c49047478e8e 0xd523b8c2e3048a 0x10aa3e4c37100f6 0x14c42408429118a))) (q (q (w 0x6062c281808903 0x1b7a0cbc1970559 0x34c0b1458586ee 0x1c9a409c5750aa6) (w 0x8040f641998332 0x14cc24586268403 0x204c069885e918b 0x204e2b685690ab6)) (q (w 0x248635f82c70d59 0xc8a0ccc5090331 0xf2a191c87711f2 0xd84339800d0226) (w 0x1e1c1564113801a 0x13c41ac43618a62 0xfbc3f7852686b3 0x8ee11d857487df)))) (q (q (q (w 0x44006800f0bbd 0x13a43e4864489e3 0xf6c20f44e589ca 0x184429384e987b2) (w 0x19ce00887848bbf 0x1c2c37e87b10e05 0x140c10c478588ba 0x94c05682888433)) (q (w 0x5407140ad85a2 0x6840ea47878732 0xe43e4c0e30306 0x1e403a87868fdf) (w 0x218c02f4787836e 0x5541f088638e3a 0x11c40583b1075e 0x15cc1a9415585ce))) (q (q (w 0x1e403a824503ae 0xd4c15a81b68ae7 0x1bda2b9c57303ae 0x71c25948f98ebe) (w 0x69c12281d6924b 0x1c7425d805e924f 0xec41d783e11253 0x1bc40583930186)) (q (w 0x10bc06c814902a2 0x12e417380470f12 0x8343b480e281b3 0x5541d880bf07f6) (w 0x249c06c8007072a 0x10bc17380470972 0x17c123857281b3 0x83646d837b0e3a))))))) (q (q (q (q (q (q (w 0x1c07182450e41 0x236c10683af0722 0x2fc06180eb0f92 0x36421782e7008e) (w 0x60c0d2878681c7 0x11c12285f703ae 0x10bc0aa80d905ce 0x6dc1a881d6841b)) (q (w 0xe443f7801301b6 0x202c0aa820d000e 0x10bc173804701c6 0x105c02f40e381b2) (w 0x1dc2de88bf030e 0x30c06c80dd008e 0xb9c07181511016 0x5c3314155885e))) (q (q (w 0x11c071807702aa 0x11c206cc0d9085e 0x38e20b83ad0736 0x38a0aac3690845) (w 0x524494814b002e 0xdec20b83ac81c7 0x52449480e311b6 0x16440a5847081c7)) (q (w 0x2ac06180e30752 0xb9c02381511016 0x3ca06cc0d9085e 0xb9c02380d902b2) (w 0x56440540d9885e 0xeb2071c42f05ce 0x11c21780c90f3e 0x1c1a08928841b)))) (q (q (q (w 0x8321a8c415082e 0x30c075835102aa 0x36406e80e30156 0x11c3c540d985ce) (w 0x14f41b340d981b2 0x10bc06c40e38a76 0x161c000838e81b3 0x157c2e0842b0852)) (q (w 0x3ae47683ca8003 0x1b82035c4ed00d5 0xb9e211820d86ee 0x27407343518436) (w 0x254452409d8c4e 0x39e44c8530812b 0x160c04a80bb04f2 0x46c1ec85690aba))) (q (q (w 0xc6c2a2841f03fa 0x2361b6808c812b 0x1b1434582611055 0x20ba13cc2c905a6) (w 0x1c5425384a50a12 0x6c2f4438f81a6 0x153c233838f0652 0x14143e287cf0716)) (q (w 0xe2403f8049005a 0x3c0068673109e 0x6e2ec85c70022 0x17ba1c5c7b10ce5) (w 0x15341c584ff0c4a 0x340078011007a 0x151c043883c8717 0xb400c8515019e))))) (q (q (q (q (w 0x3c006807f0092 0x1dec08f88a30022 0x44007800d0032 0xe0a043c5150a8e) (w 0x21c2f4875100ae 0x3c00685150a8e 0x119c23280070022 0x176400d86690716)) (q (w 0x1140ae871a8037 0x1dec293852907aa 0x1fc01680190a2a 0x1194008800f001a) (w 0x12d427f854d08ce 0xf427980290972 0xe740078011001a 0x4400685e50036))) (q (q (w 0x17ba00dc861001e 0x3c006803d090e 0x18bc15f40298022 0x154c0598192810f) (w 0x104406880d3006a 0x4e423f84a70322 0x128c29782b1055a 0x21a059c1950592)) (q (w 0x195c2dd40878676 0x18cc008800f001a 0x17a20c8c4350036 0x1c2798087810e) (w 0x64e008800f001a 0x124016854b0166 0x6c319886100fe 0x3c008800d0bc6)))) (q (q (q (w 0x10ac15384808167 0x44006807f0092 0x2cc2a68517001e 0x1c279808710c2) (w 0x2ce0078011001a 0x95c154813b0069 0x18e4159852f04b2 0x145c0c982c9032a)) (q (w 0x124059854f0aa2 0x6c319886100fe 0x3c008800d0bc6 0x1cac38f85e88167) (w 0x3405985bb0322 0x18cc2f18011001e 0x171a059c8610036 0xa627f80b30052))) (q (q (w 0x3c29c84870225 0x17bc05985c70022 0x13fc22e845f0b6a 0x171c01e854f0aa2) (w 0x44006800f0166 0x10d415e85e8807b 0xf41948657065e 0x44007800d0b76)) (q (w 0x22f201ec01b0c66 0x1e5c0f7811f0c3a 0x121c18081ed0f4a 0x1242f684730c4a) (w 0x19a405985c700fe 0xf418e85d705d2 0x10d400780110652 0xf5445e4113801a)))))) (q (q (q (q (q (w 0x1dec2a38527023e 0xba403f80490a2a 0x3401e801910de 0x6c319800f0022) (w 0x44e334811309fe 0xd5408f817b0631 0xa142d787a50f2e 0x6c319807f005a)) (q (w 0x44006803d05d2 0x15442a78467001e 0x17b209dc6690226 0x153c27f813b0c4a) (w 0x2cc2e3800d0226 0x16e42ef87228167 0xb423287110c62 0x153409e807f0092))) (q (q (w 0x1c01e8087066a 0x6427980290a9e 0x2cc007800d0022 0x139c27840078cd2) (w 0x6c31980b3000e 0x1af2003c8610cd2 0xddc33e400d8e96 0x15341128550801f)) (q (w 0x660ff82488023 0x6e0ac842f077d 0xd4a014c5450e15 0x15143f6402d828a) (w 0x1cc0388006807b 0x2114289404980de 0x1c6281870080df 0x23ea039c5290e09)))) (q (q (q (w 0x1a12039c0730a52 0x12203fc6bf0596 0x1b12043c41b0832 0x1a059c68b0596) (w 0x44e0d381cb0fbe 0x3b61a980ed03a1 0x185209dc54d0e15 0x64e37681918ef2)) (q (w 0x64a09dc13b0a9a 0x117c38541938a9e 0x13fc09d81930dd6 0x98c47187d909be) (w 0x1b820e5c329090e 0xcfc00341d1907a 0x8be3ec822f03db 0x13fc202889b0325))) (q (q (w 0xe5c0e8822f09be 0x72c14b853506ce 0x130c06c84870092 0xd4c194829302e6) (w 0x51439c41cb85c6 0x247c003414584ce 0x12da12cc487045e 0x1e7c0e4c4af0392)) (q (w 0x137c09680a90192 0x14d40a282590a3a 0xd4c0e58267052e 0xb8c14984c3090e) (w 0x12cc3f080f08153 0x2a40e781c7039a 0x3641bf848709c2 0xf7c149865f0a1e))))) (q (q (q (q (w 0x56417187d110c6 0x4b60e789248153 0xd4c194819303a1 0xa3c0248431025a) (w 0xb8c0b981830522 0x54405f80d9090e 0x1240d18170825b 0x51614a853506ce)) (q (w 0x14dc29e80e30a7d 0x121c171812d028a 0x147c2678007017e 0xdfc27084ff099a) (w 0x1faa096c0a901b2 0xb9c211803d0892 0xec08982090652 0x4b425784b70346))) (q (q (w 0x3641bf848709c2 0xf605480bf0156 0xd9c07185350529 0x12dc0d1803b078a) (w 0xb8c01e851d0392 0x2fc06c837f090e 0x86c3f5403b8152 0x219c01ec2e70846)) (q (w 0x121c31583e901c7 0xd9405480ab01b2 0xe5c0d3800706c6 0x38c00341138076) (w 0xfa411780ed048a 0x44c31584df0c16 0x2a405580d9090e 0xe5c1b18365002e)))) (q (q (q (w 0x4ea071c2e30076 0x143c1f188670eda 0x544077824709fa 0x12b400381d503a6) (w 0x38c27f851f0952 0xd9405480d905c6 0x38e01d839706c6 0x1ca2076c14b01e5)) (q (w 0xd940718291051e 0xf201dc03b0152 0x7a429a850f119e 0x5c414a820509aa) (w 0x1240d182650306 0x2a405580bf0076 0xee06c848705c6 0x1c4a01ec0d90079))) (q (q (w 0x3f407f82250816 0xbbc17a85290a5a 0x11ec3fa81f103ea 0x20f4328852f08f2) (w 0x1bac10686d30f2a 0x19b432487030dc2 0x6e401e801f0a8e 0xf3418480d904e6)) (q (w 0x151a01ec31d0e3a 0x3ec2f040a989c2 0x23640f8853505ea 0x14bc23d81730fea) (w 0x107c3ca883d023a 0x19b4370820d0da6 0x9cc0dc80ab0152 0x151c17340e389c2)))))))) (q (q (q (q (q (q (q (w 0x238c3aa84e101c6 0x3643e884e1007a 0xc7402982110612 0xec38e83df079a) (w 0x38e47d8704807b 0x28629a853d0141 0x622077c91d120d 0xef400340fd841e)) (q (w 0x3fe41984d90016 0x153a089c13f08e1 0x2452096c5170662 0x22343b7413b83d2) (w 0x1994024413f9102 0x49c02f4145865a 0x156a093c30311e6 0x14141f64193910a))) (q (q (w 0x1b8444086d8838f 0xb743ab41cb8dba 0x136c20084dc839b 0x7461318304839f) (w 0x74e2ab836f0e45 0x67623a847b0339 0x1a082c10510cd 0x1220fac4030296)) (q (w 0x304024420984e2 0x99413380488183 0x1a7c00186908423 0x2374124422f8676) (w 0x7fc180424584d2 0x7fe1348353048a 0x80c24380a901fd 0xc1c0b7822d036a)))) (q (q (q (w 0x196409284308153 0x9a415b80070356 0x6bc09f869481ff 0x11ac2388145085e) (w 0xadc0c780ff0826 0x1a5a07fc8c704d2 0x2a408a80ff1002 0x90441882b701b6)) (q (w 0xc2418f88190642 0x19d4134815903fe 0x1a7c0018691045e 0x2074168869d0d32) (w 0x49a054c68d0582 0xd2206dc3e900a6 0x167c2d3806708c6 0xe207fc3f303b6))) (q (q (w 0x246c356403981be 0x49646b868a81bf 0x11c204ac0950841 0x822093c159085e) (w 0x41c024413f84de 0x4164638104820f 0x6ae38588910a9d 0x1c3a0dac0170731)) (q (w 0xdcc20f41db808e 0x4c0704203888e 0x4e009811481c3 0x31a08ac0150229) (w 0x23c0244015802a 0x2960528048811f 0x122063c26d0091 0x2fc02441118222))))) (q (q (q (q (w 0x2f605e8048817f 0x31a024c10b0091 0x42e38680c784d6 0x236a104c2550e59) (w 0x74a117c4890916 0x156424c849702ee 0x94c058828882ef 0x91612587f683a7)) (q (w 0x92124c5b10e49 0x155405b842307ae 0x1a8c16082df0cf6 0x196c31a87530572) (w 0x1b3a012c6b50a6e 0xf1c12cc6cd0a06 0x962133c7e50daa 0x99c21d88c70c16))) (q (q (w 0x1b5427f85350a66 0x96635a83410686 0x96439880250d21 0x72012c5370d6a) (w 0x19bc099401d88a6 0x13bc0bd883c84b3 0x3860a480e084cf 0x6a439882dd0961)) (q (w 0x92136c5370a66 0x12c415a854f08d6 0x14dc2998329108a 0x9636a86b505ae) (w 0x1d4c0648009113d 0x111422486c9004a 0x1fda138c6b50a6a 0x2d42a285491042)))) (q (q (q (w 0x150413982710842 0x1b4c33d86010cb6 0x13fc0d885fa84e3 0x22f4364886f004a) (w 0xd642a3813308a6 0x196c367866f089a 0xb5c29b85330c02 0x1ad413686910d46)) (q (w 0x941208270804b 0x1f32012c6b50a6e 0x20942ba827188ce 0x1442b485cf008a) (w 0xd6401285b90c62 0x180432d86350d9e 0x1a4436a875b073a 0x9636986b504da))) (q (q (w 0x157c45e85cf0335 0x15041ac875b04e6 0x33c2268547023e 0x196c31a86d30cde) (w 0x1b3c36a87f30c02 0xa4624a88a6851f 0x96012839d051d 0x225a154c2730a81)) (q (w 0x71c3644025804a 0x94367849f0066 0x117443540338daa 0x102446f8127108a) (w 0x7dc1aa852d0d9a 0xb0447b88bd03f2 0x14dc29a86010cb6 0x1b3c1ac86d10972)))))) (q (q (q (q (q (w 0xcc365866f0a8e 0x71e35186d3004a 0x12dc15b83951089 0x6fc437818f09fe) (w 0x14cc300865b117a 0x1b3c25c86910a6e 0xcc365866f0a8e 0x6fe35186d3004a)) (q (w 0x1b3c1ac81c705ca 0x6fa0e3c6a30da6 0x71c16b867b05a6 0x114c364828f0d6a) (w 0xd643bd84450892 0x1a441ce86a30da6 0xcc36586cf0972 0x9615486d1004a))) (q (q (w 0xb1c18b88050a91 0x93419b4033849a 0x114c47341bf858e 0x9436386d306ee) (w 0xa3e01287e8838f 0x150c41e81f90ba5 0x943638273038e 0xaa63378546838f)) (q (w 0x9436388a3038e 0x962a086d3051e 0xf540bb85770ac5 0xada0bbc04f07b6) (w 0x5fc24e41c78962 0x452147c56900d6 0x4a051c0a30286 0x1d5c38c80a30286)))) (q (q (q (w 0x4e09082d70676 0x1a051c26111f9 0x25208ac3410686 0x97c2d940958892) (w 0xa9429841218652 0xe8429284968287 0x97e1bb83890faa 0x1742152c2371191)) (q (w 0xac37e42b38a12 0x179c0e0402b8e06 0x69404c40418082 0x26608a80070976) (w 0x1a0d2c10f0e65 0xdf421e844107fe 0x1ef442941a5834a 0x66430e85290a8e))) (q (q (w 0x1dec43b84eb08ea 0x1c5c30f870b0dee 0x225c42380e3059a 0xcac2c981968333) (w 0x19c430e87230ada 0x1d7c28384750c9a 0x15620cbc2551102 0xc2c388861d01a6)) (q (w 0x1bdc413850b066e 0xc4c0cb86610c7a 0x13ac3078547116e 0x954403877b10ee) (w 0x70644886f4832f 0x454051886511b5 0x4c446f83c9000e 0xa4c1598535119e))))) (q (q (q (q (w 0x187416b8723052a 0x1404326867102e6 0x1114440875f08ea 0x208c3f842b384c2) (w 0x1bdc31e86610616 0x1bdc285817906b2 0xc24189878f0566 0x183c2a388b7108e)) (q (w 0x1dec43b84eb032e 0x16ca0cbc1c1112e 0x2443a42b381a2 0x8d410842b58eae) (w 0x454288423584c2 0x6c447082b8857b 0xafe23d86188573 0xcf43e583c10e75))) (q (q (w 0x1a7c41a868a859b 0x2ac14982e305ca 0xb7e0b986710c9a 0x108a173c8ff0d65) (w 0x42c43442f58ef2 0x107424e410b8352 0x43c39742df85be 0x1b14164869e860f)) (q (w 0x11143bd870a8617 0x11e40c943218e0a 0x93c29886230bd6 0x40c0b487728327) (w 0x1340c9858b0b3a 0x14c445b806300c2 0x124c145404d849e 0x22dc298804d0162)))) (q (q (q (w 0x1f1c127830f0892 0x1860328102809b 0x18e45b824f0c75 0xe943be806102d1) (w 0x2c42988103026a 0x11242dc88b7049e 0x15c42c6859f05e2 0x93c42b88850aba)) (q (w 0x22dc1ed801f009a 0xa2c1878549023a 0x22dc32084c1061e 0x10bc01b404d849e) (w 0x13201bc0f101ea 0x7cc046404d80c6 0xdb446588c680c3 0x78a031c48d0792))) (q (q (w 0xc8421d4065863e 0xf2448688f310ba 0x1841c681a4811b 0x18c463813f0222) (w 0x2182030c065010e 0x7cc166833f078e 0x184137848f1216 0xf1c0f685f280c3)) (q (w 0xcfc4754063899a 0x1acc066888280cb 0x1842708301063a 0xb9c0c1839e819b) (w 0x237c21f853505f6 0x1b143de869f0642 0x1bdc23a80cd0676 0x21841fe84070e0a))))))) (q (q (q (q (q (q (w 0x18c3a084ff00ca 0x442031c06103d2 0x2174221862d011a 0x1961e3808700c2) (w 0xbf40d284450051 0xf1c03284df05f2 0x184270833f10c2 0x442014c063010e)) (q (w 0x5141e0844111e2 0x21c01480db0e76 0xc02014c06100c6 0xa40f3833d0ff2) (w 0x1102014c06109c2 0x1344269811111aa 0xa429c848d091e 0x15ac294402980c2))) (q (q (w 0x1bdc31087c10066 0x149c10a891f07aa 0x137c38284ff11e2 0x111421d844105fe) (w 0x1b1435983c90a8a 0x14f41348263027e 0x18427080290a76 0xa6384861f0ce2)) (q (w 0x1b54019c04d0d65 0x82c23740618052 0x10f42f08115064a 0x452031c2d711be) (w 0x1bdc1e0840f11d2 0x5ac3af84fd056e 0xc2414a8173041e 0x21c06282410a8e)))) (q (q (q (w 0x138401485390a6a 0x19616b82610e0a 0x16c046c66b0ea5 0x27a062c11509fa) (w 0xc94105865f057a 0x19446f8063018a 0x18e030802905ae 0x197c44a81530059)) (q (w 0x39a016c20b064a 0x63c15883230196 0x1344108810d02e2 0x19c40a38867065a) (w 0x1b1412a861f0c9a 0x39c19140658d16 0x19402a844f011e 0x81401682c105ca))) (q (q (w 0x19343388059041e 0x95403087050c3e 0xa436a80630d8a 0x1bdc01e8036805b) (w 0x1ee424082e502b2 0x1c335845d042a 0x16c1e0840f112a 0x237c01684fd020a)) (q (w 0x954030861f0ce2 0xa436a80630d8a 0x154c16f88b4805b 0x11e42a383230612) (w 0x1dec298845308a2 0x3ec016808702b6 0x138430f864d0ce2 0x1b1412a80610e0a))))) (q (q (q (q (w 0xb601486d500c6 0x58c04d813708d1 0x154c16f80d30856 0x151c19183090baa) (w 0x14c4229845108f2 0x19c4043815b0ef6 0x954219861f0c9a 0x194c0d680be806f)) (q (w 0x120417286f70cbe 0x1b1430f86710f72 0x1c10a8211041e 0xf2426a845d08da) (w 0x110421e85e10782 0x954016803711be 0x1c1403080630d8a 0x190c27080290daa))) (q (q (w 0x124412d402d89c2 0x13dc1898569083e 0x19c42a2854909ea 0xa436a861f0c9a) (w 0x9844614037888a 0x3040838156807b 0x5bc46d405980be 0x21143a98293056e)) (q (w 0x79202dc21105ae 0x2264409808f0262 0x954164853108f2 0x21dc191805b0d8a) (w 0x1dec15f845308a2 0x187c326867102ea 0x136c406803706da 0xb426c83c10e3a)))) (q (q (q (w 0x1c143f186b3090e 0x1c2401486d50d3e 0x20ec08281e480b7 0x434236843c80c3) (w 0x21840ef805880c7 0xfbc11d406580c6 0x19c419184eb0a52 0x4c427f861f0c9a)) (q (w 0x203402d851f000e 0xa436a869f0e0a 0x48c14d405b805a 0x14e429a83bb112a) (w 0xf1c46f846b087e 0x1d7a062c36d0422 0x1c12065c65d02e6 0x3360b9805b11f2))) (q (q (w 0x33410987ab00b1 0x84447283c10e3a 0x148c115823106da 0x1f8c35987b5018a) (w 0xdc38486d50d3e 0x33602d8029005a 0x1ef446788b30d89 0x11cc299848f09ae)) (q (w 0x31429180cb019a 0xdc01684ff0f6a 0x1a7c38287e30d66 0x1bdc38480290daa) (w 0x65c0cc40cb80b6 0x189c45982c1019b 0x90c0b9888281cf 0x3041e0805f0e3a)))))) (q (q (q (q (q (w 0x18c43080e7119e 0x14cc29c848f11be 0xdb4108870508e6 0x1c74043806481cf) (w 0x9e444780cc80cb 0x20ec0b680610a6a 0x136c1e083c700ca 0x16c06580e709b2)) (q (w 0x1a7c38287e30d66 0xdb401486d50e12 0x218202dc02d006e 0x612030c8d10f56) (w 0xa5429a8105048e 0xbd2032c18305c6 0x28446c80d90156 0x19419281050a6a))) (q (q (w 0x60c1b6821105c6 0x194062806080cb 0xa40c1836d0422 0x18602d802d006e) (w 0xa4c12180c100bd 0x21843e583c10e3a 0x16c171836d00c6 0xb403080870b12)) (q (w 0x1c7402c4063806e 0x18c0c381230782 0xdc1b6802900c2 0x1b54019805b005a) (w 0xafc3fa402d8052 0x151c39e83130622 0x1342398903115e 0x6e401684870dee)))) (q (q (q (w 0x187c01486d500b6 0x57411f40298ce2 0x12dc41982ba805b 0x19042a24033890e) (w 0x16615581c2806f 0x21429684eb0cd9 0x62a02dc6670106 0xd3c0eb81d90346)) (q (w 0x5443c883be80c3 0x12c4117829680c7 0x6a428982d90ea2 0xa9c2c7406584c2) (w 0x34c3ad85510022 0x1a62041c05b0856 0x1c8a042c6951102 0x157c38885cf0336))) (q (q (w 0x151c3ad8271019e 0x114c22886990e8e 0x1a7c34785f5073a 0x1a62062c03100b6) (w 0x31606c80c50ef6 0x32e2d982a31021 0x31606c80c50d39 0x314066c2c90d85)) (q (w 0x12dc26684f881cf 0x3c642383931246 0x8d415283ab01ed 0x3c41af8847096e) (w 0x82c1a983450466 0x994131853d0a76 0x3640ac842f0422 0xf7c49140f185ca))))) (q (q (w 0x14f429d84fd06f6 0x3c407bc8470422 0x3c419280f681e3 0xdec1da892281e3) (w 0x1c7423b8503098e 0x8a426d83530d7a 0x12dc0d9822d0466 0x99429e853b05ca)) (q (w 0x36427582110726 0x98c03940f78d7e 0x8e43ee835280e7 0x3dc27f87ff00e6) (w 0x3c442384eb0d8a 0x31416482e50d7e 0x39c15901ce 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16949563685900829422271319307379146758),(1,92367500042293),(2,14794586003383372529668),(3,13825851550),(4,10403119255),(5,1062978720179380399),(6,1053942375946723382),(7,109961363890200),(8,8523595823),(9,119859318284469),(10,107214464581781),(12,97318457401512),(13,110512261243030),(14,8388845593),(18,16443195450),(19,69825095778335),(20,129207314137213),(21,128651384291370),(22,11216192416093779099688),(23,145138219417609),(24,7),(25,581901641235950890175106957470),(26,255037108223340089959562477572),(27,15704498268),(28,873798943896756375),(29,71637525822316302254284953),(30,1098981675453816980),(32,3732416506927949220889058504548372),(33,13423018121),(34,1513254010252525640),(36,873801142920011931),(37,113263121064130),(38,8389091381),(40,15089778950057228369924),(41,15906611389),(42,837759151493054619),(43,127006143865001),(44,19042647941991035507499016),(45,17),(47,13691617436),(48,70126220784692042669564040),(49,65289410724098853989245081),(50,73753035326177461187027113),(51,14942214005766452543494),(52,314474553079723567647203311620),(53,14315182367881767813124),(54,9002839869819446075499),(55,1040444775902650537),(56,69827042336875),(57,60755237865727895419166777),(61,188186834760201105790816354310),(62,7248601156),(63,819738703186231353),(64,1035897741606002782),(65,4685896363325782016004),(66,1035920281795797032),(67,14698569890),(68,8523669551),(69,113263322398919),(70,7010600518157782450331),(71,13020446739),(74,4612095859188691943428),(75,1270064574820999191),(76,510086913525566492833177911432),(78,604170356437490934879188353175),(79,10403119253),(80,950360688592978072),(81,927842690590482582),(82,116011497177239),(83,837767947586076827),(84,810740300024061992),(86,544964694386090003),(89,819738703521849401),(93,10182836931263069331474),(94,873787398689071253),(95,873797844385079445),(96,873797844385112213),(98,905323592807555112),(99,13020618931),(101,69825095737399),(102,819723310022991913),(103,69826572116015),(107,8781713157805590405283),(108,110513066680473),(109,1067474620473893042),(111,109963243249716),(112,105014300442775),(113,102266796114030),(116,69826572542014),(117,70730720777161780380655810),(118,552186546304760354808939077768),(119,8560329705974935371934),(121,65288783480752204265234568),(126,130303403532450),(127,172879228499638258845803380607088704225286),(133,70126220951334574999658665),(136,986394983572717723),(137,8191345279406278172823),(138,13825990839),(144,824258246134685759),(145,8707921672961711882405),(146,15436283928),(147,999920077515595929),(150,69825901060143),(153,8389492827),(157,1058449279075770522),(159,13020651699),(160,7969853728537095381128),(161,53880298070055),(162,8670969634721742938274),(167,1369155862660481064),(170,1613844),(174,69826572066863),(178,307037240588836579333829165060),(186,11476992165),(187,126597835794832815154867041431360632832004),(188,69826572148783),(190,98967321804837),(192,14499375053308271304738),(196,94569275629730),(198,103915929796773),(200,109959619518555),(206,1324112719359836199),(207,7181197362),(213,8322342974),(216,8523251547150365376687),(218,126457663250595),(219,1035927981531652258),(222,3984857048028191006761),(223,572023676820955167),(224,15436054639),(226,101553938298221154844344368),(227,70126220951325229083672742),(228,8781690634857772032165),(229,126457260007496),(230,102816619503766),(231,1062978719843999914),(232,846779546430947482),(233,30789882642451),(237,65289410674559257953902742),(240,69825901379663),(242,1058459173606678686),(245,71335294344902343740719266),(246,113262516986030),(250,122608902586519),(255,57430913249740898260287648),(256,1053937981793280162),(257,6107537481),(260,571989592027619353),(262,13422788677),(264,13020602547),(267,252231819058356271),(268,69826572542026),(269,8389353492),(271,6693457642115383086335111113244739),(273,15704457315),(279,127008827957397),(290,32946032764349315459186692),(292,21104029989325219710870354255985819652),(293,499741),(300,102262970736698),(303,62129319985225),(307,62127306285097),(310,1103509467558240425),(312,1040415),(317,37386952532005),(320,37387220983845),(321,6862999526923884249145),(322,117572721930475793989894150),(327,960675625444070579713356201988),(328,3652874199296746364978),(329,846777897163456660),(333,9002929941811993804948),(334,20770729053268071102268319071845089284),(336,4685981961960171184183),(340,102262970482746),(345,69825095720985),(346,846779546632380568),(348,69823066997088299727077529),(351,483363),(353,810713907450011689),(377,20770729060696013753853394523672068100),(387,986391685037965471),(389,819747499614871609),(390,13624737991),(397,8389353532),(400,1810558),(401,14315236413278399889412),(411,571987942693027871),(419,6693457643626835562802872377180227),(420,1486240109874995269),(421,103916131205286),(424,13422518292),(426,8389484580),(427,98531217857764565245812805),(428,8389533773),(429,12027736557651680100423),(430,53880298102827),(432,71939646596686239668559922),(437,4899495972),(446,846779546229661850),(451,118478862735219878479069208),(461,14832672962),(465,2271823016320594566124354790293510),(476,14462675240287337824262),(487,1040445327000658083),(489,7379517383580169338937),(499,126452159291428),(502,8523726939),(503,62129789829199),(504,508967788036612144),(508,909391),(531,1747441190875791432),(574,69826169856070),(597,12215083159),(605,7010609525906256240800),(606,9002929941811993845908),(610,90069069184355891866329122),(625,571989592027619366),(626,309519165923537076751903621126),(627,68726657818665),(628,893005),(636,1941738),(637,71939757254692061242327088),(647,15906611372),(648,855787295575769241),(649,1040435979809628329),(681,14351864145614343290884),(683,14499438098204019703812),(684,1769969080590188548),(685,14647012050793696116740),(687,15089787958356128956422),(688,213307940339721),(690,3252489),(691,3318025),(692,14315015698961427202052),(693,188181697009966716149051817988),(694,14610163604140780027908),(695,14794640053176776130566),(696,14942204997467551956996),(698,14351918195407746891782),(699,59378191736873),(700,14610172612439680614406),(701,3186987),(702,68726054035529),(703,1098981125765111972),(704,3252501),(706,13422755909),(714,69826572410959),(716,3219787),(717,3219805),(732,8389042205),(735,3252551),(737,3187019),(738,109963645591610),(745,56217854791930927072509980),(760,68726389317673),(761,1071985916682657955),(767,69826169856062),(769,69823804902848700724215863),(771,14647012062340782800900),(773,1071985919098699949),(775,884741),(776,663629),(782,6577430605),(784,62129319616557),(788,69825901084719),(792,68727060471853),(795,68724644552745),(799,69825297080375),(800,15704498285),(802,7248633924),(803,126452226678852),(805,128651317190724),(807,128651317190765),(808,557085),(810,14462675234789779685392),(823,102262970884154),(827,819754098429468729),(828,126452159594566),(832,1035911485702774808),(887,837769594772881471),(904,14462598659850004201478),(907,69826370822199),(908,104466155479194),(910,13691756725),(913,14499483139698522718212),(915,7382818854),(916,1099007517198532786),(920,1040435979809603753),(922,1220700),(923,69826169856038),(927,62129789820970),(928,1071985917487964323),(929,6577266724),(930,107212853936277),(932,6913015887),(933,7584178249),(934,6912770084),(935,69826572509246),(937,104465887043734),(938,5),(940,8523751503),(941,1040463),(942,68727060938797),(943,68727060881444),(944,855787295844245658),(945,8523472958),(946,306275564543836180),(947,9039976580387847266495),(949,69826572509222),(951,6912786470),(952,8523301085096462065828),(954,102262970835002),(955,1884165),(956,13422805061),(957,8389533788),(959,7010609525906390458528),(960,8389533756),(961,193137688850243785514731831302),(962,15705301116),(965,972870438513459336),(966,855784546461147305),(967,15436513332),(969,2576143350272859703850055873200134),(970,7248560201),(971,8389484636),(972,876594),(973,4563836953),(974,544969643463712790),(976,7584178244),(977,6577119251),(979,117571651816631147593515012),(980,98963630555188),(982,7181131831),(983,819754096684638265),(984,69826572542046),(985,815246651652620424),(987,753737),(989,59378527346733),(991,252230719546621977),(993,855787295844262058),(994,69826572509278),(999,6912811030),(1000,1941661),(1001,7584178212),(1002,7382818889),(1003,107212988154007),(1004,860289794953273506),(1005,14832083057),(1008,1630359),(1011,15705358435),(1017,8523276319),(1018,1541591888941272553707278082113540),(1019,269893900405549592242462785540),(1021,855787295844245674),(1022,1058450378654703779),(1025,8523571270),(1027,499930348655099951),(1028,8670825501939333480621),(1029,65289410679062857581273236),(1031,508967238280912973),(1032,8523571262),(1033,847518161394742433962626944524475050959618052),(1034,8523251548799699968169),(1035,819747501359702073),(1036,13691756731),(1037,8523224525002509721750),(1038,819754099503210553),(1039,745549),(1040,1024077),(1041,21103076649220553042591711637287256068),(1042,572019280452116521),(1043,571989592027619350),(1044,69825297080351),(1046,97314363261008),(1051,32439351549981),(1052,6174449693),(1054,7248355364),(1055,6174449683),(1056,598036),(1057,270246767524782099),(1059,15436529718),(1060,4899520520),(1061,128654940954676),(1062,1035926878865449012),(1064,4899495958),(1066,873798943896707223),(1067,8389042221),(1068,8389091373),(1069,118479416146543790858043398),(1071,252231819058339862),(1073,7527100343922078220436),(1078,68727060521013),(1080,91882531741305218944827432),(1081,6308831299),(1082,103366643867802),(1083,68727060521005),(1084,508966136889843753),(1085,563012081197359145),(1086,8389091357),(1087,1040432131183288470),(1089,68727060840484),(1090,434211),(1091,445889352217042980),(1092,15704490052),(1093,15704490020),(1097,170849024859902946555495235588),(1099,15436562490),(1100,1751954682080706564),(1102,1062978719843868847),(1104,15704506436),(1105,8389238857),(1108,1884280),(1109,6644080660),(1110,15704498236),(1111,8456740973),(1112,571987942693027887),(1115,68726724976693),(1116,34156213048128250493419567),(1117,855786745685754026),(1118,188185324230183448801647394820),(1120,837768498012741756),(1122,69823841733316148160954516),(1126,122608030015637),(1129,100064081797174),(1133,106663500767381),(1142,1044962122311262411),(1143,15704490083),(1146,572019282331623472),(1147,6863008542919232012345),(1152,104465887043750),(1153,8389410893),(1154,1024029),(1156,802893),(1159,1053952272356966436),(1160,8389410861),(1161,131407344681151),(1163,71032730672951778725888163),(1164,1053952272491208776),(1167,8671010170415783207082),(1168,819754096349020217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2473922,get4 s2473922 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2473922 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d6c00882710001 0x39e02d80310f8a 0x39a078c4490ef5 0x1b14072839d08ba) (w 0x3de06282c90d7e 0x1b14072839d01cd 0x3ee06282c90d7e 0x314164845f0d89)) (q (w 0x115c238410381f6 0x17cc0a24105882e 0x1c27f86bd067a 0xce4183854f01d2) (w 0x15d42db832311ee 0x102420a88250ade 0x119423387db024e 0x40c35c81050e3a))) (q (q (w 0x5642fe80d901f6 0x1cc21786c30d8a 0x3dc06282c90d7e 0x1c8a039c03100b6) (w 0x209438880c590f6 0x119c22e81270812 0x3941ce80e708ca 0xc402d86bf0bfa)) (q (w 0x1a3c362845308a2 0x39e22286c301b2 0x39c361877b0d7d 0x34c08f84e481cf) (w 0x1bfc21585470a8a 0x1a7c01487050c9e 0x16c018845d01b2 0x1fec113835281ef)))) (q (q (q (w 0x16421540fb867a 0x3ec1a986910472 0xc7415440598652 0x18fc2a880590612) (w 0x39c03980d901ee 0x564079803f08ba 0x11ac2368007085e 0x79c3fd40f785ca)) (q (w 0x18fc369831d067a 0x1c07b87850e16 0x39c22e846b08da 0x18fc02c855081ef) (w 0x152c416835280b3 0x89c27d41038652 0x8f42e941078472 0x15142a3852d023e))) (q (q (w 0x41c1a9889d09c2 0x13fc36586cd090e 0x40c2a7874f01d2 0x20842af85cf008a) (w 0x1a4436787f30eb6 0x16c01882150da6 0xbdc08c80968207 0x59c0f784c505de)) (q (w 0x16342cf853100be 0x3d42b780670186 0xcdc04bc0c90ec6 0x209c271832f0e2e) (w 0x9cc02c810304aa 0x1c7407d82150866 0x16602d803105ca 0x30e36a87ad0dfd))))) (q (q (q (q (w 0xe7402c870b0052 0x41438e80fb01b2 0xfc1728159085e 0x1cc172807501e6) (w 0x10bc0ac80f701ce 0x121408f8812807f 0x21dc2a28547033e 0x193c37f83590a62)) (q (w 0x187c38580290e0a 0xa602d803104aa 0xcbc27180970e2d 0x95401488271162) (w 0x16c018843305ca 0x11448280c48053 0x20842af87110b9e 0x1a4436780cf0eb6))) (q (q (w 0xa436986d50c02 0xc1a014c03100b6 0x1c74098802904c6 0x5d4255830480b3) (w 0x1cd4131829301ea 0x1054238844505ca 0x41438e8059000e 0xe7406c807301ce)) (q (w 0x56407b842f007e 0xa43f9832080eb 0x1c20a847100ea 0x3641ce803f00b2) (w 0x3dc08280e700e6 0x1c12014c42f02b2 0xfe376870b01e2 0x1d543f9845f0105)))) (q (q (q (w 0x11443c40598062 0x13ac2ba85cb0ad2 0x1b9c4108905019e 0x1d6c02c86930dd6) (w 0xc402d87f30eaa 0x39c06c839d007e 0x1d5412240298052 0x89c00c403f80b6)) (q (w 0xaec07082b68033 0x1ce02d856880b3 0x15b203ac05b0e45 0x16c028408380b6) (w 0x25e02d857080a3 0x19e018805b00cd 0x316018805b0abd 0x38602d80310ae9))) (q (q (w 0x39e018805b0af1 0x3d6018805b0e21 0x156a07bc0310aa5 0xc42ab40fb8062) (w 0x1601880048207 0x41602d80311045 0x41e018805b10b5 0xd2086c0310ab1)) (q (w 0x16c32a403580b6 0x47601883b88233 0x1ee018805b00f5 0x1fda098c05b0539) (w 0xc4034413780b6 0x16c142406980b6 0xc444c41458062 0x16c01882f282a7)))))) (q (q (q (q (q (w 0x16c018879282af 0x16c01883a282b7 0x59e02d88bc82c7 0x1e9a0b2c05b02c9) (w 0x16c2b541698062 0xc402d84e482d7 0x5c602d832282df 0x616018805b1025)) (q (w 0x224a0c5c05b0fe9 0x20c7c03100b6 0x1aa000c03100b6 0x16c07f406b80b6) (w 0xc412440ff8062 0x16c3c1419380b6 0x16c14741978062 0xc402d80948333))) (q (q (w 0xc402d8176812b 0xc6018860680b7 0x62a0bbc0e100e5 0xddc3a1849703f6) (w 0x67e07b80728337 0x39a002c0050b19 0xb0c36041a581f6 0x1bea0d6c81d0d36)) (q (w 0x4543bf407180e2 0x14a20d9c07905ba 0x384213415d82ba 0x7662cc80f48387) (w 0x77e243851d09bd 0x1620f1c5c300e5 0x98c45d405984d6 0x7ee10b816a83e7)))) (q (q (q (w 0x202a102c50b01e9 0x81c0eb420b85c2 0x3740ed41d583aa 0xb8442a82ba81bb) (w 0x42e16e810a83af 0x2e605880b9033d 0x14602280510b9d 0xc0a0edc10d01e9)) (q (w 0x45c08040498092 0x2fc46241018126 0x22a05fc48b0912 0x215c039408b91da) (w 0x21b403486a6822f 0xc7419d81fe840f 0x1ca0ffc15905b6 0xa3412880f7062a))) (q (q (w 0xb4405b87bf015a 0x9dc1488530815b 0x2dc16884210846 0x210c0b080f6841f) (w 0x18c4039820f050e 0x1084229845105a2 0x18242118371016e 0x2b207bc6e9016e)) (q (w 0x114430480f706e2 0x2dc211842108a6 0x98439440ad8dd2 0x3de0a58112816f) (w 0x5da089c26f122d 0x2ea0b0c75b1042 0x10aa05dc4230ca2 0x35606a82af027a))))) (q (q (q (q (w 0x6120bbc3f907dd 0x83e297847901aa 0x14b429488070385 0x5dc10780d503ee) (w 0x19fa0e1c47b0a5e 0xb1c16586a70052 0x220c2a386d70386 0x20842758609107a)) (q (w 0x70e229829f0dd2 0xdc424a80310a61 0x46e08d81668063 0x83e2a4827f0841) (w 0x144411c88f50dd9 0x1b943c083090a86 0x83c364833b102a 0xb4433f86e7009a))) (q (q (w 0xb3c34982c70d72 0x151a107c2c10dd2 0x54406e421384fa 0x54610786a681bb) (w 0x64e23a81e10325 0xe1a0b4c2bf02d1 0x9c4070420f80ea 0x8560bc81710eb6)) (q (w 0x5c60bc80e102e1 0x182419982178eb2 0x1d8c3048170844f 0x119c37686eb044e) (w 0x1bac37682270aa2 0x89c00986c8844f 0xc640fc81c28027 0x1ae42a28547023e)))) (q (q (q (w 0x3842d784eb04e6 0x1ae406787590fe6 0x89c37586ed0026 0xcf40f640138dce) (w 0x34c08685308387 0xcdc3ce80f503db 0xcec28686b9049a 0x81c364854f0ec6)) (q (w 0x4c35386090dce 0x1ba437686eb0652 0x89c0a886ea844f 0x78c1db41518026) (w 0x132c24183d107e6 0x47429341e38992 0x153c407815d00ea 0x19fa0aec6090a9a))) (q (q (w 0xc0400c8511015a 0x6fc35c826900ae 0x1a9c304807301c2 0x6618486e90026) (w 0x2b602b86370d25 0x19c2d2863710e1 0xf5405686b9037e 0x142c28686e50032)) (q (w 0x151c2a2815d0a0a 0x13ac37480130d4e 0x4c30482070d92 0xc5c3c0401982a2) (w 0x2b43188018815b 0x1bac00986a70dda 0x14bc14840138dce 0x2b612688b08033))))))) (q (q (q (q (q (q (w 0x8dc0a68407000d 0x54619480e8829b 0x576070856102c5 0x107c058805b02c9) (w 0x16e1bb879b0846 0x18a20b1c0910205 0x160405d4207866a 0x35a041c083031e)) (q (w 0x35407a40d7891e 0x8a61348728844f 0x802089c48f0225 0x14ec05f416d82da) (w 0x108405a818e817f 0x3142ee40b5883e 0x12609f80488403 0x4fe23c847b0309))) (q (q (w 0x107a045c08b095d 0x12f40c441858046 0x30602f80c10536 0x4a040c0810e05) (w 0x10fc00941898886 0x8b621d80128457 0x1d9a054c0a90d35 0x1ebc384414d829a)) (q (w 0x8d647b86d08467 0x1b4211bc3d30dbd 0x121c48f423b8506 0x8fe1718862847b) (w 0x42a051c2d70145 0xd043c6410b8972 0x62e010818a8483 0x75a0c7c023031d)))) (q (q (q (w 0x7c05c40c7818e 0x26616e80988173 0x182060c2110181 0xb1c0564061869a) (w 0x4fe297813e815b 0x4a043c0870025 0xf2400941d78782 0x9161e380128487)) (q (w 0x4a123c4570025 0x11ac009424988b2 0x9462368012849f 0x4a12dc4390025) (w 0x424009410f821e 0x9961e180128213 0x4a088c1110025 0x1104009426b887a))) (q (q (w 0x9be219845a8027 0x71a016c02d029d 0x1a220a7c48b035e 0x9cc168823b009a) (w 0x215440d80be838f 0x122c244826105b6 0x16405282ba8477 0x8b44668012814b)) (q (w 0x5160a2854e84ef 0x5b60e8837d02d9 0x62413583dd01d5 0x746162868681d7) (w 0x944181853d04d5 0x92402f4279821e 0xb3c0544283848e 0xd5c05d40a984e6))))) (q (q (q (q (w 0xb1c06985810b7e 0x10a4215800101ce 0x4ac00a839a8003 0x10bc0238127075a) (w 0xf941378282802b 0xecc07980f70256 0x234c35d84b903aa 0x11c0ac80f90f16)) (q (w 0x18c07940bb885e 0x56402381a30726 0x544238063885e 0x10bc023815901f2) (w 0x10bc3c5815901da 0xb0411980bb008e 0x211a00ac677035a 0x5541d740bb834e))) (q (q (w 0x3e405588470972 0x11c21782c102b2 0x6d40db40ed835a 0x105405d80ed00c6) (w 0x6b416086c1002a 0x10bc3f0878a802b 0x12ca031c1ad008e 0x56407c84b9045e)) (q (w 0x211c023842f0f16 0x540d682c100c6 0x1b0a00ac6c10cee 0x1e0449040638f02) (w 0xc2436086c30177 0x1d418b854681db 0x13ac016852d081a 0x1d8c07085a101ea)))) (q (q (q (w 0x6b40dc854f0a1a 0x8dc36188570bfa 0x248411986a1002a 0x154411984670d82) (w 0x26c0a940f78466 0x126403981350272 0x9f413a83170262 0x1034031801104fe)) (q (w 0x1b0c27585fd0a5a 0x18c2a5852880c7 0x8e436184eb10ae 0x56407b832906a6) (w 0xb0407689210466 0x8dc36086a10cee 0x93c1164015802a 0x21c04dc24500c7))) (q (q (w 0x91426c40ed8506 0x33c0fb816a81ef 0x3e62a383590a52 0x1b44222813304f1) (w 0x4ae357804d0a8a 0x1acc2a8846702e1 0x1272098c6b10bf2 0xdd42d1847b0302)) (q (w 0x7dc0b5802d0afa 0x59c1978130805b 0xf5408f86b30bf2 0x151428587bb0263) (w 0x1acc49086b10a8e 0x14b42708015058e 0x15142a3811f005a 0x1ac42fc84e10372)))))) (q (q (q (q (q (w 0x5416386b30a1a 0xb611b8921035a 0xb43bd845301f1 0x248427081b90d62) (w 0xb1c2fc81ad0d66 0x90c009402d802a 0x4ec0978087017a 0x12ec27e40bd8212)) (q (w 0x12e42388061082e 0x14c25d850e8213 0x3cc0a0814b0212 0x11c0ac842f0036) (w 0xb1c016878f00a7 0xb600a81ad0582 0xb416080531151 0x161424e4053835a))) (q (q (w 0x1c1c10984e10213 0xb4357805309c2 0x14e140883c805b 0x4be00381e50479) (w 0x1aba09ac2130939 0x50600a867703a2 0x127423d81f90315 0xb40a04155892e)) (q (w 0x1d6c3f980f4805b 0x1ac20d3c0750303 0x2ee00a82c70176 0xa820dac1d700bd) (w 0x1acc3548921109a 0x1ea20dbc015058e 0x7464908015058e 0x142c0b581310a59)))) (q (q (q (w 0x11442a180f90a1a 0x1acc2fc81b903a2 0x1ac41898311035a 0x248405d8015058e) (w 0x2f40da84d88263 0x13fc4258283090e 0x59c07c813303de 0xc242fc824b007e)) (q (w 0x248435983590d46 0x6dc05d802d0372 0xb1c09881ad0d62 0xfe0a08159002a) (w 0x2ee243851d01ed 0x12205ec50d0409 0x75c0e180071032 0x35c26c82450486))) (q (q (w 0x422024c00b090e 0x35e38384eb02fe 0x33c2a6811d0a9d 0x151c18b807501ef) (w 0x1b7c30b840d01ae 0x13ac293870709d6 0x1c1c38080150d5e 0x1b4206bc233007e)) (q (w 0x13ac0658049116e 0x141437987070e02 0x8cc06b84ff00e2 0x1c0400a86af005a) (w 0x51c0974015807e 0x75c0f58013045a 0x184095402d8176 0x52445484eb0972))))) (q (q (q (q (w 0x564217801b01e6 0x6b400a80470582 0xfc38387010282 0x1c0878760807f) (w 0xc7405d800b0386 0x148411881f28017 0x51c05340499226 0xa4a030c013045a)) (q (w 0x8b2038c12304ee 0x6bc02c40a7848a 0x1660d080588197 0x77a06bc26500c5) (w 0x30c36240f3879e 0x3e63bc88a08187 0x3635b800d0d7d 0x66a084c2010a31))) (q (q (w 0x14bc12682570c3a 0x6740dc84be823b 0x48e156853106c2 0x1152095c65108a9) (w 0x1edc1d38651081a 0x944003412f86ee 0x210415f81628263 0x97a0a0c8730856)) (q (w 0xf6c296414788ea 0x9ec3a14149881a 0x11e405c41638a62 0x66e1b881a482ff) (w 0x1d4035837900f9 0x142035c0f501c2 0x94413540518c22 0x22c40ad407d821e)))) (q (q (q (w 0x56e2258838821f 0x94c0c7827b0935 0x843b285f8833b 0x10da00fc023003e) (w 0x221400284210202 0x1641f841f06e2 0x8605c88ab0511 0x8b2080c6450df1)) (q (w 0x18fc301845d061a 0xd6c069842c8343 0x11e407385bf01f6 0x1fcc29880cf110a) (w 0x7b405e40d3849a 0x3ee19b8717104e 0x40c1b8812b083d 0x166c297825d1212))) (q (q (w 0x4540fa80a68257 0x21fc39882410066 0x422019c2dd0352 0x10ac11283f70272) (w 0x117c1f688110852 0x65c39880028213 0x9c440880110652 0x74a001c29f08be)) (q (w 0x39c08681990062 0x4629880f501c2 0x8740f882ed01fd 0x1ec439f879902be) (w 0x1f4c3d0821901d2 0x2c40a940318a06 0xddc420810d8332 0x43608684228273)))))))) (q (q (q (q (q (q (q (w 0x6220d2c7950d8d 0x56c00841ad8486 0x9340678461103e 0x3cc07e4011837e) (w 0x3ce2438175039e 0x3cc0dac1150571 0x41e0a0810681e7 0x4fa0b0c27102c1)) (q (w 0x7f405c41b781aa 0x1edc1b5888707b6 0x5f442085770e86 0x1b8410688850d3a) (w 0x16e40ce85308173 0x58a0bec88510ae 0x1b8410686f508ea 0x58c0a98116833b))) (q (q (w 0x1edc42084510162 0x183436c83770b72 0x45c23a817c822f 0x61404a4117833a) (w 0x88401a41538892 0x61623e87370bfe 0x67636980570d85 0x11ec23c88210041)) (q (w 0x14bc0be40218a62 0x21a010c8570042 0x73e19d82290ffa 0x1d6c13881710d46) (w 0x17e435880310d56 0xc243bd84490a82 0x1ac435684eb0a8e 0x7dc2e581c483a3)))) (q (q (q (w 0x1fcc3ad816101c2 0x1a840e2c0cf0a8e 0x1dec228845303a2 0x1ac435684eb0bf2) (w 0x4640ab41d1873a 0x2440ee842b085a 0x1ec2bd81790126 0x55403a807302ce)) (q (w 0x151c23d847903f2 0x37c3ca8841107a 0xddc3bd845108a6 0x1ab427581d10d4a) (w 0x1e3c35885f90d66 0x1ff40c681128123 0x8a40018087035e 0x42c46082690676))) (q (q (w 0xc43ad86fd090e 0x842a087030e16 0x1b0c3ad80d28007 0x843aa87030e16) (w 0xe1ce849f0006 0x38429880190331 0x6fc126863f000a 0x1b0c0088595015a)) (q (w 0x56c40f87030e16 0xc04840058eaa 0x122406381c68007 0x15c08581a90916) (w 0x582008c03f0152 0xc63ad8051104a 0xe04880110005 0x9c40bc80b103b5))))) (q (q (q (q (w 0x67421181630eb6 0x834381870b0172 0xa7c00f80210dc2 0x16c02781388023) (w 0x1c0c002865102c6 0x7c01086e1041a 0x1600180910022 0x221427684ef02fd)) (q (w 0x1c0c029884102c6 0x4d2008c6e1041a 0x44026866f0b8a 0x1400a80a900ae) (w 0x65a001c0030122 0xfd40358143106e 0x11d43108089027a 0x1c9c2a786790a9a))) (q (q (w 0x704381870b0dea 0x6ca002c0210eee 0x1c04c805f0252 0xda41d68415082e) (w 0x2ac21684230702 0x6c023820b0192 0x494217815901ba 0x24401f80a905a2)) (q (w 0xc04880050006 0xc08b8090800b 0x139c37d4003800a 0x1c1c02b81cf0d36) (w 0x5f400c810c800b 0xd6427585450b72 0x1c1c38086af0c2e 0xc2400240118006)))) (q (q (q (w 0x13ac43685470da2 0x1c1c27581330e0e 0xfc38086af0a82 0xc45480110006) (w 0xcbc19b810e8007 0xd2409e81d8800b 0x1ec4074821d07e6 0x1bf4444802b0432)) (q (w 0x5ac1f8851a8023 0x5604b85db100e 0x5600a81fb0a51 0x200c2e4821f0205) (w 0x9c401a80c501ea 0xcec3e1401984ba 0x5ac07b852a8037 0x119c414401f80ea))) (q (q (w 0x1f404d80068043 0x1414067801e806b 0xfe40388b8803f 0x49a013c333004d) (w 0x1361278047882a 0x382027c31f1011 0xa029c1790042 0x2bc05a405b84e6)) (q (w 0x17e224821b057e 0x16c18d811b0435 0x1f63ba86ca80d7 0x4542a8845d014d) (w 0x17c1a340918652 0x20c2e181690c8e 0x974039818f0e92 0xafc298890310fa)))))) (q (q (q (q (q (w 0x1f423a87771222 0x5c4378408380b6 0x183437b875b0042 0x6203ec07d0106) (w 0x242409681850336 0x11d40f0825d04e2 0x186c00cc531057e 0x1bd423a870b0da6)) (q (w 0x14143ae407d80fa 0x93c02a822a8107 0x90c038405580ee 0x24440b340718006) (w 0x1b32049c05b00ef 0x1b6012800300da 0x19204cc0d90005 0x3ba032c00304da))) (q (q (w 0x138409940a783ea 0x2b60bd81668153 0x1f407281530175 0x1514222804c815f) (w 0xb9413081b50c82 0x4cc001802900fa 0x9840da80af0c82 0xc03e802905ca)) (q (w 0xe40a581ac809b 0x6bc003c007010e 0x28c48081b10012 0xb5c13080bb022a) (w 0x42438240398006 0x1f424f80f1015f 0x1f402680390982 0x21c0c180a08163)))) (q (q (q (w 0x24140e240a18006 0x1b3c33786b51042 0x30205ac39d0daa 0xa540388183030e) (w 0x2e600182e30e3a 0x121c05c805d0059 0x1a1410486be805b 0x89a02ec021042e)) (q (w 0x14412a8075007e 0x208443b8177003a 0x1c1434586c509d6 0x2c41ce80b500ba) (w 0x19200ec04d0eaa 0x9740c7403f8972 0x1be40808799057e 0xc6018869680cb))) (q (q (w 0x1ec407482eb03c5 0xc4408f80310a06 0x5bc12e87988063 0x194018869f0dfe) (w 0xc2401f806d0622 0x190401b88ad023e 0xb5c1308755073a 0x2c6001807d003a)) (q (w 0x1d5405a805d0185 0x13600e804d0162 0x740268449006d 0x91429a8276803b) (w 0x3cc0da82950526 0x13600182d704c2 0x9dc46d82450145 0x3f404382930e8a))))) (q (q (q (q (w 0x151c184804d0196 0xb5c0858545088a 0x1f4403e848709c2 0x3d2026c003003a) (w 0x95403a80d510be 0x1b140bb845101a2 0xc4402e87050d16 0x15143aa811f016a)) (q (w 0x138402680290a8e 0x7427c8003003a 0xa00ec01d0152 0x2ec0da404d816e) (w 0xc16b82610072 0x1612a80048073 0x18202ec09f047d 0x8441218071064e))) (q (q (w 0x85c35f40618006 0x2a60d080718042 0x21f4228811d0029 0x1b143bd84eb10ee) (w 0x9405487050dc6 0x130424f8061005a 0xe400e8755090e 0xc17181b900fa)) (q (w 0xc243c080e2802b 0x12c25b829509fe 0x21c00b81a30306 0x5e00185350a7a) (w 0x91c1248735047d 0xb8c00b8015088a 0xe400e80bb090e 0x4fa00ac00300fa)))) (q (q (q (w 0x1fcc1ac890504ce 0x19bc35a81a50d22 0x1d5436a86cf0d8e 0x1435f4017803a) (w 0xb612a80fa800b 0x1601082170009 0x12e24b8255036d 0x21dc1ac84eb10fa)) (q (w 0x1438287790d8a 0xe43aa8015002e 0x74260807d093e 0x144c1a18032802b) (w 0x552019c00304c2 0x1b1c1ac806186ee 0x15142a3811f0d9e 0xd640aa40a980b6))) (q (q (w 0x2a400287050ef2 0xb8c01d80a10066 0x130403e849f0372 0x151c08f83090c1e) (w 0x542708545088a 0xce001805b003a 0xa4c13b84cd0115 0xb5c0a7808701fa)) (q (w 0x22e001848704c2 0x1de436283590095 0x5c00283110e0a 0x111401984bf0116) (w 0x151c2a28309023e 0x127c00a84e10c1e 0x5600e84c100fa 0x25200bc66f0151))))))) (q (q (q (q (q (q (w 0x1a40c8403380be 0x183a025c755015e 0x12c12c405f89d6 0x1f400a84c1093e) (w 0x18740494015803a 0x151c08f86cd08ee 0x12e320860f006e 0x1b6c34180410d2d)) (q (w 0x192a020c00304c2 0x228c030408b8ef2 0x18602d86411232 0x153c00683290a25) (w 0xc0dc80610e2e 0x6d44768062801b 0x9840a78087017e 0x102030c00305ae))) (q (q (w 0x2ac0b9875302a2 0x98401e8295013a 0x29a01ec00305ae 0x6c4004826b04a2) (w 0x9840a780870ea6 0x8b2020c00305ae 0x10408a814d11da 0x21c030803d0a66)) (q (w 0xc13082d7029e 0xf43a58004807b 0x3425f80650062 0x47c184807d093e) (w 0x19043078545088a 0x3e4456804b0622 0x15142248015003a 0x1092002c0150c82)))) (q (q (q (w 0x5602d85490236 0x7603981050289 0x10b4095835b0a61 0x182c07640318c36) (w 0x28c0d7851d048a 0x170401880c90576 0x8415f80c501ea 0xe7424f82d70eb2)) (q (w 0x44130848702f2 0x1f400187030e16 0x1b0a018c0050da6 0x1b4c30d8031005a) (w 0xb600287030e16 0x1438581211021 0x3a2018c003005a 0x1bf4477802b06ba))) (q (q (w 0x1bbc408403d8e06 0x14385802d0062 0x2440468012805b 0xa6438e853503ae) (w 0x5cc05584450526 0x1f4441e8841083e 0x98416b803909c2 0x4410680138006)) (q (w 0x1c0c01686e10e16 0x502008c07d000a 0x9c07a861b08be 0x1b840bc80110b2a) (w 0x1c2c3698703005a 0x165c0914011800a 0xcdc3b184ff00ce 0x1b0c37782550e2e))))) (q (q (q (q (w 0x1b4c03e81790022 0x14381802d0e16 0x4642c8192800b 0x9e33d82cb0d69) (w 0xb634f82d30d15 0x1a22018c24f0261 0x1542020c69d05a6 0xb2c344404b820e)) (q (w 0x33434e40618d86 0x19616586b680c7 0x1bdc37181470e09 0x91c02e818880cf) (w 0xc04d82450492 0x5c400886f080bb 0x463bb875b0042 0x208448882bf0315))) (q (q (w 0x1bdc382875f08ea 0x1ce02d89050022 0x1c2c00cc4750031 0x225c3bb80730dea) (w 0x72c37140738372 0x2360aa854680fb 0x1bc41ac837709d6 0x9c002409180b6)) (q (w 0x14c42486dc804f 0x153c27f84b70702 0x228c43b807480a7 0x14c3718705120a) (w 0x1c2a049c755002e 0xbc04986d300a6 0x16a42d585ad0ace 0x39406c823b05aa)))) (q (q (q (w 0x6a414f81b9000a 0x1bc1f585130652 0x14e001805b00e6 0x9840d4834b007d) (w 0x21440cf403f8006 0x216445182bf10fa 0x32049c7550dba 0x17401b88ad08a6)) (q (w 0x154422e809300d2 0x5c064832900de 0x6a405287550372 0x98443f87d7011e) (w 0xfc02c85130686 0x14c00282c100e6 0x9140ef400d8006 0x1f64006808b0322))) (q (q (w 0x144c00282c100b2 0x6a402187b300de 0xc0398053007e 0x22244088012801b) (w 0x34385820d0dc2 0x1cc2898329007e 0x21f4107400d8006 0x1b741bb88a310b2)) (q (w 0x16b40c082d4807f 0xd6443e809700ea 0x1d5401f887702f2 0x228c046403f80b6) (w 0x1de4382890509d6 0x1400b803f0dc6 0xbc097401780b6 0x2f4073859b0aca)))))) (q (q (q (q (q (w 0x117c2338717019e 0x1c0c37085510eb6 0x1b4c38586c30dde 0x6e407280d9002e) (w 0x3a00bc003001a 0x11440aa837700ca 0x13ac3bd854708a6 0x3e02d807f00c2)) (q (w 0x14b42e6850b0089 0x5e40b580750a52 0x114c22883110c1e 0x13ac3bd839d0a8e) (w 0x184013807f001e 0x6e400680170166 0xb4c042400d800a 0x42007c0410d02))) (q (q (w 0x6437a401190fa 0x14429640118022 0x17c427581bb0e92 0x21f40a3875f08ea) (w 0x1c2c37b869f0e0a 0x1444b87550022 0x138401c4011801a 0x11c422280370a8a)) (q (w 0x91430540178062 0x105400b40198a3a 0x5e03c8159085e 0x9c400e80130df1) (w 0x21f4451837710b2 0x4e3aa86cf0dba 0xb04012804d00d9 0x760018261000a)))) (q (q (q (w 0x74012c02102e1 0x12fc0a780870026 0x9840da83eb002e 0x1d5400880050582) (w 0x1d5404a8003001a 0x154076401381ca 0x91400c87d10a1e 0x12c00040178072)) (q (w 0x5e4010801708be 0x186c3698703007a 0x2fc24f80e50026 0x9840da83eb001a) (w 0xc00880050582 0x1114023808a8003 0x4cc3bd8031002e 0x4385870509d6))) (q (q (w 0x2fc13081b500f2 0x14160800d0022 0x17f403840018006 0x18c014803f0592) (w 0x39400082350616 0x6001800d000a 0x96442c87550065 0x1a1416986988023)) (q (w 0x1d541f580248027 0x24018826a8043 0x8408a80a30362 0x74009877b088a) (w 0x98400880cb010e 0xb40208817001e 0x3400282c10002 0x47c03b40018006))))) (q (q (q (q (w 0xdc3f385470c3a 0x1ddc00082e90c82 0xddc00a400580b6 0x7f400082e909ea) (w 0x2a006c5490a8a 0x3e001831d0076 0x81c0ae8083003d 0x1f3c06481cd108e)) (q (w 0x9c445180910712 0x1ddc033875b120a 0x6e4072800f00fa 0x4600180d90002) (w 0x11440b381f9121d 0xdc456860f08a6 0x417480110c82 0x54c001805b01b2))) (q (q (w 0x7043ea401181ca 0x364370800f0dea 0x33c0d3400f8006 0x20f40ce84ef0027) (w 0x2ac149817307ce 0x3c10183510ca2 0xc74174870b1112 0x834381861b05ca)) (q (w 0x406c80110dc2 0x114c0e2400f8006 0x1b743bd84eb06b2 0x4637186050d6e) (w 0x1dbc3d1838500f5 0xddc0ca84750e9a 0x151c056883c802b 0x54378800b09c2)))) (q (q (q (w 0x417486990d7e 0x56001805b1146 0x20f400ec0ad02a9 0xba400a84eb0a8e) (w 0x16c45183770002 0x22b400e890e802b 0x3422980150c82 0x228c1bb800105d2)) (q (w 0x17c309400d80b6 0x540068010802b 0x3c00081ff0052 0x3607281530006) (w 0x13b420681bd0291 0x4432881648023 0x1b8438182670c36 0xa4370820d0f6e))) (q (q (w 0x3c006869d03fe 0x4a008c0030002 0x834101865104ce 0x7fc01486c30dc2) (w 0x1a74381870b0022 0x4007800d0c36 0xb8c001400d8006 0x460c18002801f)) (q (w 0xa009c1870005 0x98c001401d863a 0x861498002803f 0xa012c2610005) (w 0xb5c00140278e32 0xb62bf80028053 0x59a017c05b026d 0x1dc4001403380b6))))))))) (q (q (q (q (q (w 0xee05180028073 0xa01ec1f30005 0x5b4001400b8016 0xe0248002807f) (w 0x7f401183d900d5 0x41748549083e 0x79c01e40238892 0x8c2a2403d867a)) (q (w 0x70c02740238892 0xd4018828300ba 0x3c00f80230142 0x14000803d001a) (w 0x1524274802e8083 0x1ddc00082e90a8a 0x13fc3a0402f920a 0x4ec194825b0a9e))) (q (q (w 0x111401a80870ffa 0x401e801d005e 0x20840198546805f 0x1a7c37b88af0be2) (w 0x1ddc00082e9005e 0x140118041120a 0x15142228034800b 0x401e800b09c2)) (q (w 0x1be40e286bc805f 0x190400a883d06aa 0x7e401b8451023e 0xa415a4041915a) (w 0x10e000801d001a 0x1ff412d81df0385 0x7404381e90276 0x4002802f008b)))) (q (q (q (w 0x5d401040058046 0x21d400d8029013e 0x1bfa00dc00d0002 0xcc0fc83550082) (w 0x5400082e908a2 0xdc4568043023e 0xacc3614005800a 0x2240a18196802b)) (q (w 0x128409e83f50ed6 0x1c0c04081c10356 0x11d4385800105d2 0x70a011c0050dea) (w 0xd406d82830032 0xf400f80450016 0x15c00d400b890e 0x2c00a8001003a))) (q (q (w 0x14385800d0d12 0x3fa006c0230002 0x3a410e81f102be 0x222401582190f62) (w 0x3437e87031116 0x14385800105d2 0x1c02002c7070003 0x4454400d8002)) (q (w 0x342758004802b 0x1d543f981708033 0x34285800d000a 0x1a00dc6c10e2e) (w 0xec0d880cb0012 0xa400b8115036a 0x6c00a8487004a 0x3c400086d10e12))))) (q (q (q (w 0x54005800d000a 0x1e006800501e2 0x2600380010df5 0x143aa82150e11) (w 0x70a005c001001a 0x62401380eb04ca 0x840188533013e 0x12e400e8039005a)) (q (w 0x1c00780990142 0xc0e44017802a 0x44424480d70726 0x4c008803f0506) (w 0x7c04c80a1002e 0x54003800f003a 0xc3a586de8007 0x24006800b0da2))) (q (q (w 0x114c01940038002 0x143aa8797115a 0x12640bd8009000e 0x88c001869b1206) (w 0x400280190016 0x640028133000e 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H3 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  intro h32 h42 h43 h44 h50 h52 h58 h59 h61 h64 h96 h107 h112 h114 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have u124 := (R u128 (R u112 (R u96 Z3309 96) 112) 128)
  have u120 := (R u128 (R u112 (R u96 Z3310 96) 112) 128)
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
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2473922 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u70 Z1089 70),(R u71 Z2000 71),Z3911⟩,⟨(R u7 (R u6 Z317 6) 7),Z1283,(R u57 Z2503 57),Z4026⟩,⟨(R Z601 u5 5),(R Z1476 u125 125),Z2807,(R (R Z4162 u120 120) u124 124)⟩,⟨Z866,Z1746,Z3415,Z866⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),(R u7 Z1127 7),(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170),(R Z3938 u127 127)⟩,⟨(R u65 Z403 65),Z1327,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4048⟩,⟨(R u70 Z661 70),(R u96 Z1510 96),(R (R Z2856 u120 120) u127 127),(R u70 Z661 70)⟩,⟨Z926,(R (R (R Z1820 u44 44) u52 52) u164 164),Z3545,Z926⟩⟩,⟨⟨Z161,(R Z1189 u32 32),(R Z2327 u125 125),Z3970⟩,⟨Z453,Z1375,Z2700,(R Z4074 u124 124)⟩,⟨(R u71 Z720 71),(R u96 Z1565 96),(R (R (R (R Z2998 u106 106) u114 114) u124 124) u126 126),(R u71 Z720 71)⟩,⟨(R (R Z975 u52 52) u148 148),Z1886,Z3651,(R (R Z975 u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z285 7),(R u121 Z1246 121),Z2396,Z4003⟩,⟨(R Z522 u107 107),Z1409,Z2753,(R Z4111 u126 126)⟩,⟨(R u1 Z800 1),(R u65 Z1676 65),Z3351,(R u1 Z800 1)⟩,⟨Z1037,(R u70 Z1944 70),Z3866,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u70 Z1097 70),Z2011,Z3921⟩,⟨(R u71 (R u70 Z343 70) 71),(R (R Z1293 u58 58) u154 154),(R u121 Z2528 121),(R Z4030 u126 126)⟩,⟨Z616,Z1481,Z2813,(R (R Z4166 u124 124) u127 127)⟩,⟨(R Z894 u114 114),(R u43 Z1754 43),Z3443,(R Z894 u114 114)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u71 Z1142 71),(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59) u171 171),Z3942⟩,⟨Z417,Z1336,Z2626,Z4057⟩,⟨(R u70 Z676 70),Z1534,(R (R (R Z2881 u52 52) u64 64) u184 184),(R u70 Z676 70)⟩,⟨Z933,Z1831,Z3581,Z933⟩⟩,⟨⟨Z189,(R Z1212 u120 120),(R u42 Z2335 42),(R Z3975 u126 126)⟩,⟨Z474,Z1384,(R (R Z2722 u61 61) u181 181),Z4081⟩,⟨(R u71 Z729 71),(R u96 Z1616 96),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 Z729 71)⟩,⟨Z981,Z1895,Z3670,Z981⟩⟩,⟨⟨(R u71 Z301 71),(R u121 Z1255 121),(R Z2406 u48 48),(R Z4008 u120 120)⟩,⟨(R (R Z552 u44 44) u140 140),Z1428,(R u50 Z2759 50),(R Z4137 u124 124)⟩,⟨(R u1 Z811 1),Z1693,Z3372,(R u1 Z811 1)⟩,⟨Z1048,(R u70 Z1951 70),Z3898,Z1048⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u70 Z1103 70),(R Z2035 u48 48),Z3930⟩,⟨(R u1 Z370 1),Z1315,(R u50 Z2547 50),Z4034⟩,⟨Z625,Z1490,Z2820,Z625⟩,⟨Z902,Z1773,Z3489,Z902⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1152 71),(R (R (R Z2273 u106 106) u107 107) u124 124),Z3948⟩,⟨(R u42 Z431 42),(R (R Z1346 u59 59) u155 155),(R Z2642 u123 123),(R Z4061 u126 126)⟩,⟨Z686,Z1549,(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185),Z686⟩,⟨Z942,Z1850,Z3602,Z942⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z1225 57),(R u42 Z2346 42),Z3980⟩,⟨(R u43 Z484 43),Z1391,Z2732,(R Z4087 u124 124)⟩,⟨(R u96 Z771 96),(R u128 (R u96 Z1633 96) 128),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u96 Z771 96)⟩,⟨Z998,(R u6 Z1914 6),Z3743,Z998⟩⟩,⟨⟨(R u71 Z309 71),(R u121 Z1261 121),(R u112 Z2483 112),(R Z4013 u127 127)⟩,⟨Z574,(R (R Z1451 u61 61) u157 157),Z2767,(R Z4154 u120 120)⟩,⟨Z840,(R u50 (R u42 Z1701 42) 50),Z3378,Z840⟩,⟨(R u6 Z1063 6),(R u7 Z1968 7),Z3902,(R u6 Z1063 6)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u7 Z1118 7),(R u121 Z2107 121),(R Z3934 u124 124)⟩,⟨(R u1 Z382 1),Z1319,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),(R Z4044 u120 120)⟩,⟨(R u6 Z641 6),(R Z1502 u32 32),Z2829,(R u6 Z641 6)⟩,⟨Z916,(R Z1794 u107 107),Z3517,Z916⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1163,Z2320,Z3956⟩,⟨(R u42 Z440 42),(R Z1371 u123 123),Z2683,Z4068⟩,⟨(R u7 Z703 7),(R Z1555 u32 32),(R u121 Z2942 121),(R u7 Z703 7)⟩,⟨Z951,(R Z1876 u5 5),Z3611,Z951⟩⟩,⟨⟨(R u70 Z277 70),(R u57 Z1232 57),(R u112 Z2359 112),Z3986⟩,⟨Z501,Z1403,(R Z2747 u125 125),Z4107⟩,⟨(R u112 (R u96 Z784 96) 112),(R u1 Z1647 1),Z3320,(R u112 (R u96 Z784 96) 112)⟩,⟨Z1003,(R u6 Z1924 6),Z3823,Z1003⟩⟩,⟨⟨(R u71 Z313 71),Z1275,(R u57 (R u50 Z2496 50) 57),Z4017⟩,⟨Z579,Z1456,(R (R (R Z2800 u114 114) u120 120) u126 126),(R Z4158 u120 120)⟩,⟨Z856,(R u50 (R u42 Z1710 42) 50),Z3385,Z856⟩,⟨(R u6 Z1074 6),(R u7 Z1978 7),Z3907,(R u6 Z1074 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u70 Z1091 70),(R u71 Z2002 71),Z3912⟩,⟨(R u7 (R u6 Z318 6) 7),Z1286,(R u57 Z2505 57),Z4027⟩,⟨(R Z602 u5 5),(R Z1477 u125 125),Z2808,(R (R Z4163 u120 120) u126 126)⟩,⟨Z873,(R u43 Z1748 43),Z3417,Z873⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u7 Z1129 7),(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170),Z3939⟩,⟨(R u65 Z405 65),Z1328,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4049⟩,⟨(R u70 Z664 70),Z1513,(R (R Z2857 u120 120) u127 127),(R u70 Z664 70)⟩,⟨Z928,(R (R (R Z1823 u44 44) u52 52) u164 164),Z3546,Z928⟩⟩,⟨⟨Z162,(R u96 Z1191 96),(R Z2328 u125 125),(R Z3971 u120 120)⟩,⟨Z459,Z1377,Z2707,(R Z4075 u126 126)⟩,⟨(R u71 Z723 71),(R u96 Z1566 96),Z3178,(R u71 Z723 71)⟩,⟨(R (R Z976 u52 52) u148 148),Z1889,Z3661,(R (R Z976 u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z286 7),(R u121 Z1249 121),Z2398,Z4004⟩,⟨(R Z526 u107 107),(R u96 Z1412 96),(R u50 Z2754 50),(R Z4112 u127 127)⟩,⟨(R u1 Z804 1),(R u65 Z1679 65),Z3352,(R u1 Z804 1)⟩,⟨Z1039,(R u70 Z1947 70),Z3868,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u70 Z1099 70),Z2017,Z3922⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R Z1294 u58 58) u154 154),(R u121 Z2529 121),(R Z4031 u127 127)⟩,⟨Z618,Z1486,Z2814,(R (R Z4167 u126 126) u127 127)⟩,⟨(R Z896 u114 114),(R u43 Z1760 43),Z3445,(R Z896 u114 114)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u71 Z1146 71),(R (R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59) u171 171),Z3944⟩,⟨Z421,Z1339,Z2630,Z4058⟩,⟨(R u70 Z677 70),Z1545,(R (R (R Z2884 u52 52) u64 64) u184 184),(R u70 Z677 70)⟩,⟨Z935,Z1841,Z3582,Z935⟩⟩,⟨⟨Z190,Z1216,(R u42 Z2336 42),(R Z3976 u126 126)⟩,⟨Z477,Z1385,(R (R Z2724 u61 61) u181 181),Z4084⟩,⟨(R u71 Z730 71),(R u128 (R u96 Z1617 96) 128),Z3231,(R u71 Z730 71)⟩,⟨Z984,(R Z1901 u69 69),Z3689,Z984⟩⟩,⟨⟨(R u71 Z302 71),(R u121 Z1257 121),(R u112 Z2410 112),(R Z4010 u124 124)⟩,⟨Z554,Z1430,(R u50 Z2764 50),(R Z4138 u126 126)⟩,⟨(R u65 Z821 65),(R u50 Z1696 50),Z3373,(R u65 Z821 65)⟩,⟨(R Z1051 u69 69),Z1958,Z3899,(R Z1051 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1105,(R u112 Z2039 112),(R Z3931 u120 120)⟩,⟨(R u1 Z373 1),Z1316,(R u50 Z2548 50),Z4039⟩,⟨(R Z627 u69 69),Z1491,Z2821,(R Z627 u69 69)⟩,⟨Z905,Z1775,Z3491,Z905⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1153 71),Z2276,Z3950⟩,⟨Z433,(R (R Z1347 u59 59) u155 155),(R Z2644 u123 123),(R Z4062 u127 127)⟩,⟨(R u7 Z697 7),Z1550,(R u121 Z2932 121),(R u7 Z697 7)⟩,⟨Z945,Z1851,Z3603,Z945⟩⟩,⟨⟨(R u70 Z271 70),(R u57 Z1226 57),(R u42 Z2348 42),Z3981⟩,⟨(R u43 Z490 43),Z1395,Z2733,(R Z4088 u126 126)⟩,⟨(R u112 (R u96 Z775 96) 112),(R u96 Z1634 96),Z3317,(R u112 (R u96 Z775 96) 112)⟩,⟨Z999,(R u6 Z1918 6),Z3749,Z999⟩⟩,⟨⟨(R u71 Z310 71),Z1269,Z2488,(R Z4014 u127 127)⟩,⟨Z575,(R (R Z1452 u61 61) u157 157),Z2768,(R Z4155 u124 124)⟩,⟨Z845,(R u42 Z1704 42),Z3380,Z845⟩,⟨(R u6 Z1067 6),(R u7 Z1973 7),Z3904,(R u6 Z1067 6)⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1120 7),(R u121 Z2109 121),(R Z3935 u126 126)⟩,⟨(R (R Z391 u41 41) u137 137),Z1320,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),(R Z4045 u124 124)⟩,⟨(R u6 Z650 6),(R Z1505 u32 32),Z2832,(R u6 Z650 6)⟩,⟨Z919,(R Z1798 u107 107),Z3519,Z919⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1170,(R Z2323 u125 125),Z3962⟩,⟨Z442,(R Z1372 u123 123),(R (R (R Z2694 u114 114) u120 120) u124 124),Z4071⟩,⟨(R u7 Z704 7),(R u96 Z1561 96),(R u121 Z2943 121),(R u7 Z704 7)⟩,⟨Z962,Z1880,Z3613,Z962⟩⟩,⟨⟨(R u70 Z278 70),(R u57 Z1234 57),(R (R Z2380 u106 106) u126 126),Z3987⟩,⟨Z503,Z1404,(R Z2748 u125 125),Z4108⟩,⟨Z792,(R u1 Z1656 1),Z3321,Z792⟩,⟨(R Z1025 u5 5),(R u6 Z1925 6),Z3824,(R Z1025 u5 5)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1277,(R u57 (R u50 Z2497 50) 57),Z4018⟩,⟨Z580,Z1457,(R (R (R Z2801 u114 114) u120 120) u126 126),(R Z4159 u124 124)⟩,⟨(R u50 Z858 50),Z1720,Z3386,(R u50 Z858 50)⟩,⟨(R u6 Z1076 6),(R u71 Z1994 71),Z3908,(R u6 Z1076 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u70 Z1093 70),(R u71 Z2003 71),Z3915⟩,⟨(R u7 (R u6 Z319 6) 7),(R (R Z1291 u58 58) u154 154),(R u57 Z2506 57),(R Z4028 u120 120)⟩,⟨Z610,(R Z1479 u125 125),Z2811,(R (R Z4164 u120 120) u127 127)⟩,⟨Z876,Z1749,Z3422,Z876⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u7 Z1130 7),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3940⟩,⟨(R u65 Z409 65),Z1333,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4051⟩,⟨(R u70 Z667 70),(R u96 Z1518 96),Z2862,(R u70 Z667 70)⟩,⟨Z929,(R (R (R Z1824 u44 44) u52 52) u164 164),Z3550,Z929⟩⟩,⟨⟨Z163,(R u96 Z1194 96),Z2329,(R Z3972 u120 120)⟩,⟨(R Z469 u106 106),Z1378,Z2713,(R Z4076 u127 127)⟩,⟨(R u71 Z726 71),(R Z1586 u127 127),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 Z726 71)⟩,⟨(R (R Z977 u52 52) u148 148),Z1890,Z3663,(R (R Z977 u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z295 7),(R u121 Z1251 121),(R u43 Z2399 43),Z4006⟩,⟨Z527,(R u96 Z1413 96),Z2755,Z4134⟩,⟨(R u1 Z806 1),(R u65 Z1681 65),Z3353,(R u1 Z806 1)⟩,⟨Z1043,(R u70 Z1949 70),Z3896,Z1043⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u70 Z1100 70),Z2023,Z3927⟩,⟨(R u71 (R u70 Z345 70) 71),(R (R Z1295 u58 58) u154 154),(R u121 Z2531 121),Z4032⟩,⟨Z619,Z1487,Z2815,Z619⟩,⟨(R Z897 u114 114),(R u43 Z1763 43),Z3446,(R Z897 u114 114)⟩⟩,⟨⟨Z88,(R u71 Z1148 71),(R (R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59) u171 171),Z3945⟩,⟨Z424,(R (R Z1344 u59 59) u155 155),Z2639,(R Z4059 u120 120)⟩,⟨(R u70 Z679 70),Z1546,(R (R (R Z2885 u52 52) u64 64) u184 184),(R u70 Z679 70)⟩,⟨Z937,Z1847,Z3586,Z937⟩⟩,⟨⟨(R u6 Z255 6),(R u57 Z1220 57),Z2337,(R Z3977 u127 127)⟩,⟨(R u43 Z478 43),Z1389,Z2729,Z4085⟩,⟨(R u71 Z732 71),(R u128 (R u96 Z1626 96) 128),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u71 Z732 71)⟩,⟨Z989,Z1905,Z3690,Z989⟩⟩,⟨⟨(R u71 Z303 71),(R u121 Z1258 121),(R u112 Z2412 112),(R Z4011 u126 126)⟩,⟨Z564,Z1439,(R u50 Z2765 50),(R Z4139 u127 127)⟩,⟨(R u65 Z824 65),(R u42 Z1698 42),Z3375,(R u65 Z824 65)⟩,⟨(R Z1053 u69 69),(R u7 Z1965 7),Z3900,(R Z1053 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1110,(R u112 Z2042 112),(R Z3932 u120 120)⟩,⟨(R u1 Z376 1),Z1317,(R u50 Z2551 50),Z4042⟩,⟨(R Z628 u69 69),Z1499,Z2823,(R Z628 u69 69)⟩,⟨Z907,Z1778,Z3501,Z907⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1155 71),Z2280,Z3951⟩,⟨(R u42 Z434 42),Z1365,(R Z2645 u123 123),Z4063⟩,⟨(R u7 Z700 7),Z1552,(R u121 Z2933 121),(R u7 Z700 7)⟩,⟨Z947,Z1852,Z3606,Z947⟩⟩,⟨⟨(R u70 Z273 70),(R u57 Z1229 57),(R Z2353 u48 48),Z3982⟩,⟨(R u43 Z493 43),(R Z1396 u32 32),Z2736,(R Z4089 u127 127)⟩,⟨(R u96 Z777 96),Z1640,Z3318,(R u96 Z777 96)⟩,⟨Z1001,(R u6 Z1920 6),Z3750,Z1001⟩⟩,⟨⟨(R u71 Z311 71),Z1270,(R u57 (R u50 Z2490 50) 57),Z4015⟩,⟨Z576,(R (R Z1453 u61 61) u157 157),(R u50 Z2770 50),(R Z4156 u126 126)⟩,⟨(R u50 Z849 50),(R u50 Z1705 50),Z3382,(R u50 Z849 50)⟩,⟨(R u6 Z1069 6),(R u7 Z1976 7),Z3905,(R u6 Z1069 6)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u7 Z1124 7),(R u42 Z2135 42),(R Z3936 u126 126)⟩,⟨(R u65 Z396 65),Z1321,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),(R Z4046 u126 126)⟩,⟨(R u6 Z651 6),(R u96 Z1508 96),Z2844,(R u6 Z651 6)⟩,⟨Z921,Z1799,Z3521,Z921⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1176,(R Z2325 u125 125),Z3967⟩,⟨Z448,(R Z1373 u123 123),(R (R (R Z2695 u114 114) u120 120) u124 124),Z4072⟩,⟨(R u7 Z706 7),(R u96 Z1562 96),(R u121 Z2944 121),(R u7 Z706 7)⟩,⟨Z963,Z1881,Z3644,Z963⟩⟩,⟨⟨(R u70 Z279 70),(R u57 Z1235 57),Z2382,Z3988⟩,⟨Z506,(R u96 Z1406 96),(R Z2751 u125 125),(R Z4109 u120 120)⟩,⟨(R u1 Z795 1),(R (R Z1661 u41 41) u161 161),Z3323,(R u1 Z795 1)⟩,⟨(R Z1027 u5 5),(R u70 Z1940 70),Z3825,(R Z1027 u5 5)⟩⟩,⟨⟨Z315,Z1280,(R u57 Z2499 57),Z4020⟩,⟨Z596,Z1468,(R (R (R Z2805 u114 114) u120 120) u126 126),(R Z4160 u126 126)⟩,⟨(R u50 Z860 50),(R (R Z1744 u106 106) u114 114),Z3388,(R u50 Z860 50)⟩,⟨(R u6 Z1077 6),(R u71 Z1997 71),Z3909,(R u6 Z1077 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u70 Z1095 70),(R u71 Z2004 71),Z3916⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R Z1292 u58 58) u154 154),(R u121 Z2525 121),(R Z4029 u124 124)⟩,⟨Z613,(R Z1480 u125 125),Z2812,(R (R Z4165 u124 124) u126 126)⟩,⟨Z882,(R u43 Z1751 43),Z3427,Z882⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u71 Z1139 71),(R u43 Z2188 43),Z3941⟩,⟨(R u65 Z411 65),Z1334,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4054⟩,⟨(R u70 Z668 70),(R u96 Z1519 96),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u70 Z668 70)⟩,⟨Z931,(R (R (R Z1825 u44 44) u52 52) u164 164),Z3559,Z931⟩⟩,⟨⟨Z187,(R u96 Z1200 96),(R u42 Z2334 42),(R Z3974 u124 124)⟩,⟨(R Z472 u106 106),Z1379,(R (R Z2721 u61 61) u181 181),Z4078⟩,⟨(R u71 Z727 71),(R u96 Z1614 96),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 Z727 71)⟩,⟨Z978,Z1892,Z3668,Z978⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u121 Z1252 121),(R u43 Z2401 43),(R Z4007 u120 120)⟩,⟨(R (R Z551 u44 44) u140 140),(R u96 Z1418 96),(R u50 Z2758 50),(R Z4136 u120 120)⟩,⟨(R u1 Z808 1),Z1687,Z3357,(R u1 Z808 1)⟩,⟨Z1045,(R u70 Z1950 70),Z3897,Z1045⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u70 Z1102 70),(R Z2033 u48 48),Z3928⟩,⟨Z368,Z1303,(R u121 Z2532 121),Z4033⟩,⟨Z622,Z1488,Z2817,Z622⟩,⟨Z898,Z1769,Z3472,Z898⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1150 71),(R u112 Z2267 112),Z3946⟩,⟨(R u42 Z425 42),(R (R Z1345 u59 59) u155 155),(R Z2641 u123 123),(R Z4060 u124 124)⟩,⟨Z682,Z1547,(R u57 Z2927 57),Z682⟩,⟨Z939,Z1849,Z3598,Z939⟩⟩,⟨⟨(R u6 Z263 6),(R u57 Z1223 57),Z2339,(R Z3978 u127 127)⟩,⟨(R u43 Z481 43),Z1390,Z2730,(R Z4086 u120 120)⟩,⟨(R (R Z763 u32 32) u48 48),(R u128 (R u96 Z1628 96) 128),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R (R Z763 u32 32) u48 48)⟩,⟨Z990,(R u6 Z1912 6),Z3696,Z990⟩⟩,⟨⟨(R u71 Z308 71),(R u121 Z1260 121),(R u128 (R u112 Z2471 112) 128),(R Z4012 u126 126)⟩,⟨Z568,(R (R Z1450 u61 61) u157 157),(R u50 Z2766 50),Z4153⟩,⟨(R u65 Z830 65),(R u50 Z1699 50),Z3376,(R u65 Z830 65)⟩,⟨Z1057,(R u7 Z1967 7),Z3901,Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1116 7),(R u112 Z2048 112),(R Z3933 u124 124)⟩,⟨(R u1 Z379 1),Z1318,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z4043⟩,⟨(R u6 Z638 6),Z1500,Z2824,(R u6 Z638 6)⟩,⟨Z913,Z1784,Z3505,Z913⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1156 71),(R (R (R Z2299 u41 41) u61 61) u173 173),Z3952⟩,⟨(R u42 Z437 42),(R Z1370 u123 123),(R Z2646 u123 123),Z4065⟩,⟨(R u7 Z701 7),Z1553,(R u121 Z2934 121),(R u7 Z701 7)⟩,⟨Z950,(R Z1874 u5 5),Z3610,Z950⟩⟩,⟨⟨(R u70 Z274 70),(R u57 Z1231 57),(R u112 Z2357 112),Z3984⟩,⟨Z495,(R u96 Z1402 96),Z2738,Z4104⟩,⟨(R u112 (R u96 Z781 96) 112),(R u1 Z1644 1),Z3319,(R u112 (R u96 Z781 96) 112)⟩,⟨Z1002,(R u6 Z1923 6),Z3756,Z1002⟩⟩,⟨⟨(R u71 Z312 71),Z1274,(R u57 (R u50 Z2493 50) 57),Z4016⟩,⟨Z578,(R (R Z1454 u61 61) u157 157),(R u50 Z2771 50),(R Z4157 u127 127)⟩,⟨(R u50 Z854 50),(R u50 (R u42 Z1707 42) 50),Z3384,(R u50 Z854 50)⟩,⟨(R u6 Z1071 6),(R u7 Z1977 7),Z3906,(R u6 Z1071 6)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u7 Z1126 7),(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58) u170 170),(R Z3937 u127 127)⟩,⟨(R u65 Z399 65),Z1322,Z2594,(R Z4047 u127 127)⟩,⟨(R u6 Z653 6),(R u96 Z1509 96),Z2845,(R u6 Z653 6)⟩,⟨Z924,Z1806,Z3524,Z924⟩⟩,⟨⟨Z141,(R Z1184 u32 32),(R Z2326 u125 125),Z3968⟩,⟨Z450,(R Z1374 u123 123),(R (R (R Z2699 u114 114) u120 120) u124 124),(R Z4073 u120 120)⟩,⟨(R u71 Z717 71),(R u96 Z1563 96),(R (R (R u121 Z2945 121) u123 123) u125 125),(R u71 Z717 71)⟩,⟨(R (R Z973 u52 52) u148 148),Z1883,Z3645,(R (R Z973 u52 52) u148 148)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1237,(R u43 Z2394 43),Z3992⟩,⟨Z512,(R u96 Z1407 96),(R Z2752 u125 125),(R Z4110 u124 124)⟩,⟨(R u1 Z798 1),(R u65 Z1670 65),Z3328,(R u1 Z798 1)⟩,⟨Z1034,(R u70 Z1941 70),Z3854,Z1034⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1281,(R u57 Z2502 57),Z4023⟩,⟨Z599,Z1471,Z2806,(R Z4161 u127 127)⟩,⟨(R u50 Z863 50),(R (R Z1745 u106 106) u114 114),Z3390,(R u50 Z863 50)⟩,⟨(R u70 Z1086 70),(R u71 Z1999 71),Z3910,(R u70 Z1086 70)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
