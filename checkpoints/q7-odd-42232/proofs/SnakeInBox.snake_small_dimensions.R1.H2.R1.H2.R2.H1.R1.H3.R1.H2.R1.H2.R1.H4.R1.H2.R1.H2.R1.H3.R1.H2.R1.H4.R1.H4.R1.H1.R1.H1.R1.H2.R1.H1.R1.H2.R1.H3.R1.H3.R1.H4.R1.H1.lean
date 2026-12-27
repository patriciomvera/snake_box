import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s2421387 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (lf 127005875314855) (lf 40136872591368) (lf 7315677253)) (node (node (lf 253959) (lf 16107044871) (lf 253959) (lf 253959)) (lf 11879702695) (lf 1712209) (lf 7584194637)) (node (node (lf 30238650343447) (lf 119858847760436) (lf 30238650343447) (lf 30238650343447)) (lf 1499289) (lf 118761685827734) (lf 16712016089)) (node (node (lf 4228112407) (lf 136355146301546) (lf 4228112407) (lf 4228112407)) (lf 2105521) (lf 123709890928845) (lf 3178789))) (node (node (node (lf 1597603) (lf 12482723845) (lf 1597603) (lf 1597603)) (lf 15637749925) (lf 12175256455500821782594) (lf 60480052314150)) (node (node (lf 927837191354318982) (lf 13422960712) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702701) (lf 132506252353741) (lf 7584211047)) (node (node (lf 7895918115861830975622) (lf 109963645616186) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638710399003) (lf 119311307448473) (lf 7382745150)) (node (lf 10625473221738958618640) (lf 1613893) (lf 6376054815) (lf 3309875))) (node (node (node (lf 1122439) (lf 16107044869) (lf 1122439) (lf 1122439)) (lf 837765199746654370) (lf 7315497029) (lf 128108608430249)) (node (node (lf 3422740499) (lf 16644186232) (lf 3422740499) (lf 3422740499)) (lf 92484965266054652776169490) (lf 1744981) (lf 131407411994799)) (node (node (lf 50031738707987) (lf 131954818023496) (lf 50031738707987) (lf 50031738707987)) (lf 68723570810925) (lf 414381199000682522) (lf 3326211)) (node (lf 93469629776035) (lf 954875284410613892) (lf 53332690051105) (lf 3162439))) (node (node (node (lf 237573) (lf 12482723847) (lf 237573) (lf 237573)) (lf 15906218155) (lf 5302214727) (lf 61030076801067)) (node (node (lf 46732801155093) (lf 100066832859176) (lf 46732801155093) (lf 46732801155093)) (lf 34638307680279) (lf 120960574849172) (lf 141303419314385)) (node (node (lf 6241394717) (lf 14362312790) (lf 6241394717) (lf 6241394717)) (lf 12819325111) (lf 68725718605853) (lf 3326223)) (node (lf 1368103) (lf 127007486189767) (lf 123709622460577) (lf 3195229)))) (node (node (node (node (lf 286739) (lf 139269) (lf 286739) (lf 286739)) (lf 127005875364007) (lf 128107132035269) (lf 7248560196)) (node (node (lf 647199) (lf 1106044) (lf 647199) (lf 647199)) (lf 12819226795) (lf 53331750395977) (lf 8389501005)) (node (node (lf 47832447049751) (lf 131953475846196) (lf 47832447049751) (lf 47832447049751)) (lf 16711606425) (lf 119311441764553) (lf 1794235)) (node (node (lf 10805829783) (lf 16644014200) (lf 10805829783) (lf 10805829783)) (lf 4765294659) (lf 1826911) (lf 3162407))) (node (node (node (lf 172037) (lf 14227767301) (lf 172037) (lf 172037)) (lf 58827831894059) (lf 129206509478091) (lf 131407143297191)) (node (node (lf 401425) (lf 14362484822) (lf 401425) (lf 401425)) (lf 16174686381) (lf 8855446076609906966672) (lf 61030076833839)) (node (node (lf 18143619768329) (lf 123157785346106) (lf 18143619768329) (lf 18143619768329)) (lf 279256166205636650) (lf 136904298930329) (lf 17249018081)) (node (lf 123705863938201) (lf 5167947843) (lf 123710025195679) (lf 3309885))) (node (node (node (lf 1122313) (lf 1089660) (lf 1122313) (lf 1122313)) (lf 1053944579064422562) (lf 14832738507) (lf 136904835670185)) (node (node (lf 3025491222364862709779) (lf 98966247473176) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 29140480991253) (lf 51132995510293) (lf 1076488969238724782)) (node (node (lf 87421711769747) (lf 123159530176596) (lf 87421711769747) (lf 87421711769747)) (lf 12685107381) (lf 14967070923) (lf 3227913)) (node (lf 3557072931) (lf 56629748359235) (lf 53332622934048) (lf 3162443))) (node (node (node (lf 630829) (lf 14227767303) (lf 630829) (lf 630829)) (lf 8707709976289488486564) (lf 7449731143) (lf 486447590205374506)) (node (node (lf 83418980840616371454885892) (lf 117659019165736) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 34088551858198) (lf 52232641470487) (lf 9445818464107210014896)) (node (node (lf 10805813403) (lf 131956025983066) (lf 10805813403) (lf 10805813403)) (lf 12819292319) (lf 68725987057741) (lf 3277077)) (node (lf 56628003282983) (lf 127008023109831) (lf 9445746397716005126304) (lf 3162463)))) (node (node (node (node (lf 1204357) (lf 10200743941) (lf 1204357) (lf 1204357)) (lf 22542605918217) (lf 8560226109437932765320) (lf 7248314404)) (node (node (lf 1433745) (lf 11275477032) (lf 1433745) (lf 1433745)) (lf 16040583343) (lf 101553310987325458780586000) (lf 132507057873069)) (node (node (lf 118207768879251) (lf 116560447045686) (lf 118207768879251) (lf 118207768879251)) (lf 12148088985) (lf 136904298930391) (lf 8389492796)) (node (lf 14966579355) (lf 5033746499) (lf 6510338135) (lf 3162411))) (node (node (node (lf 1220741) (lf 14630469637) (lf 1220741) (lf 1220741)) (lf 10994736881380318609451) (lf 1679437) (lf 127558852591782)) (node (node (lf 1450129) (lf 15033573472) (lf 1450129) (lf 1450129)) (lf 3959857203) (lf 5704933443) (lf 7449927727)) (node (node (lf 13745371906056) (lf 136351925076026) (lf 13745371906056) (lf 13745371906056)) (lf 279255615845777434) (lf 1794139) (lf 3187075)) (node (lf 2885984291) (lf 5704851525) (lf 122610245099679) (lf 3277119))) (node (node (node (lf 79791760605864921497911300) (lf 10200743943) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315234859) (lf 14832738501) (lf 1117020816129196200)) (node (node (lf 84672462880915) (lf 117657945423896) (lf 84672462880915) (lf 84672462880915)) (lf 29140413874196) (lf 50583239688212) (lf 62129789599792)) (node (node (lf 981871590655615122) (lf 136353669906516) (lf 981871590655615122) (lf 981871590655615122)) (lf 12685058205) (lf 53332555817045) (lf 3260685)) (node (lf 3557138469) (lf 56630687883331) (lf 123710025212113) (lf 3342667))) (node (node (node (lf 1679505) (lf 14630469639) (lf 1679505) (lf 1679505)) (lf 7449485359) (lf 14966989007) (lf 7584194667)) (node (node (lf 117108525703317) (lf 128654135607336) (lf 117108525703317) (lf 117108525703317)) (lf 12282290327) (lf 51682885648406) (lf 9445818463007429755056)) (node (node (lf 14832607389) (lf 131956428636256) (lf 14832607389) (lf 14832607389)) (lf 17248542909) (lf 105180088500219139439820828) (lf 3162395)) (node (lf 56628540203047) (lf 1646665) (lf 876643) (lf 3342701)))) (node (node (node (node (lf 1335431) (lf 12080021509) (lf 1335431) (lf 1335431)) (lf 22542538801160) (lf 1663051) (lf 61029808136231)) (node (node (lf 1695879) (lf 12215001142) (lf 1695879) (lf 1695879)) (lf 62125695672361) (lf 132505178595529) (lf 131957301805228)) (node (node (lf 118208171532435) (lf 126456051843126) (lf 118208171532435) (lf 118208171532435)) (lf 2039961) (lf 123709622493385) (lf 7449862207)) (node (lf 8191210140627843104918) (lf 6644392003) (lf 6376087639) (lf 3178801))) (node (node (node (lf 73735) (lf 15435874309) (lf 73735) (lf 73735)) (lf 129204227498147) (lf 5436448837) (lf 132506789404873)) (node (node (lf 1812111379) (lf 15704662122) (lf 1812111379) (lf 1812111379)) (lf 3691405347) (lf 5839151123) (lf 132507192090799)) (node (node (lf 7969714099905612644488) (lf 119860189937736) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33539064504349) (lf 52232909905947) (lf 3252619)) (node (lf 6644097059) (lf 117111747289283) (lf 1008928926440472734) (lf 3195205))) (node (node (node (lf 7379454313395251101828) (lf 12080021511) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4094009381) (lf 5436465227) (lf 61030211084331)) (node (node (lf 46731190509587) (lf 128653061865496) (lf 46731190509587) (lf 46731190509587)) (lf 12148056213) (lf 120960776315076) (lf 132507192074449)) (node (node (lf 4093878299) (lf 126458199326806) (lf 4093878299) (lf 4093878299)) (lf 4228341791) (lf 51133398294605) (lf 3211535)) (node (lf 774711505958748292) (lf 98531217821735768159698950) (lf 123710025113761) (lf 3342673))) (node (node (node (lf 918828892453732484) (lf 15435874311) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228243495) (lf 14966972615) (lf 7315742765)) (node (node (lf 7822122132367603810436) (lf 102266661453876) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12282405033) (lf 122610110881943) (lf 6577340466)) (node (node (lf 6375612447) (lf 131956831289446) (lf 6375612447) (lf 6375612447)) (lf 12819243169) (lf 123709890977997) (lf 3178785)) (node (lf 96218610196643) (lf 44535120437257) (lf 6913024067) (lf 3309935))))) (node (node (node (node (node (lf 155655) (lf 57349) (lf 155655) (lf 155655)) (lf 100617059360931) (lf 43985364631560) (lf 7315677221)) (node (node (lf 385031) (lf 16107233392) (lf 385031) (lf 385031)) (lf 12819243183) (lf 53331750412361) (lf 7584194605)) (node (node (lf 47830836387863) (lf 123157382692916) (lf 47830836387863) (lf 47830836387863)) (lf 2039991) (lf 999917878962077846) (lf 140754200363224)) (node (node (lf 6375596055) (lf 15704490090) (lf 6375596055) (lf 6375596055)) (lf 2105505) (lf 123709890928797) (lf 3195173))) (node (node (node (lf 873787397950718084) (lf 12483338298) (lf 873787397950718084) (lf 873787397950718084)) (lf 15637815465) (lf 12175328513094859710530) (lf 131407277777095)) (node (node (lf 1187857) (lf 14227767313) (lf 1187857) (lf 1187857)) (lf 11879702697) (lf 132506252353737) (lf 7584211023)) (node (node (lf 1253401) (lf 116560715481146) (lf 1253401) (lf 1253401)) (lf 33539064487979) (lf 136903762026649) (lf 7382745150)) (node (lf 10625756950164884652048) (lf 46734143692867) (lf 105784551419033653416149022) (lf 3178813))) (node (node (node (lf 1237127) (lf 16107217008) (lf 1237127) (lf 1237127)) (lf 1053937981860438178) (lf 7315628109) (lf 136905372803273)) (node (node (lf 5570224147) (lf 1015825) (lf 5570224147) (lf 5570224147)) (lf 1482805) (lf 51132995625029) (lf 1080995317913796814)) (node (node (lf 10404224882845128286226) (lf 13422788680) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723570810909) (lf 423388398255423514) (lf 3350935)) (node (lf 1351717) (lf 954875284611965060) (lf 53332689952801) (lf 3211591))) (node (node (node (lf 630789) (lf 12483354682) (lf 630789) (lf 630789)) (lf 15906250925) (lf 6375989323) (lf 495455339820105802)) (node (node (lf 46732801187861) (lf 102265856147496) (lf 46732801187861) (lf 46732801187861)) (lf 30239992635415) (lf 990910679573102740) (lf 141303419314353)) (node (node (lf 4093878293) (lf 123159932829786) (lf 4093878293) (lf 4093878293)) (lf 12819325103) (lf 53332555767885) (lf 3178773)) (node (lf 30239321546787) (lf 127008023060679) (lf 9445746397716005191888) (lf 3244381)))) (node (node (node (node (lf 548883) (lf 1187845) (lf 548883) (lf 548883)) (lf 6715398561535624495238) (lf 128107668906181) (lf 7248560164)) (node (node (lf 647215) (lf 10200743953) (lf 647215) (lf 647215)) (lf 16040452267) (lf 62127843418185) (lf 8389500973)) (node (node (lf 84022336846697872777953286) (lf 12080611380) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1482921) (lf 136903762043093) (lf 15705260218)) (node (lf 14966595743) (lf 5033730115) (lf 53332690034775) (lf 3211559))) (node (node (node (lf 303109) (lf 14228168788) (lf 303109) (lf 303109)) (lf 58827831861283) (lf 981897982156300482) (lf 130857454854342)) (node (node (lf 663569) (lf 14630469649) (lf 663569) (lf 663569)) (lf 16174686377) (lf 8855446076609772716176) (lf 7449960527)) (node (node (lf 18143619751945) (lf 126456320278586) (lf 18143619751945) (lf 18143619751945)) (lf 279256166205636634) (lf 9150562459341049888920) (lf 17248952545)) (node (lf 15100813469) (lf 5704818755) (lf 123710025162959) (lf 3162431))) (node (node (node (lf 40134926082057) (lf 139271) (lf 40134926082057) (lf 40134926082057)) (lf 1417261) (lf 14027432133) (lf 1117024664621465800)) (node (node (lf 10134659219) (lf 100065759117336) (lf 10134659219) (lf 10134659219)) (lf 33538661720085) (lf 50583239802948) (lf 1974385)) (node (node (lf 102815008792731) (lf 126458065109076) (lf 102815008792731) (lf 102815008792731)) (lf 12685107373) (lf 14967070875) (lf 3178765)) (node (lf 29140078370853) (lf 47834058006599) (lf 436900847076114464) (lf 3195211))) (node (node (node (lf 9887797121271134814212) (lf 14228185172) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1433647) (lf 7449862223) (lf 495454789460115498)) (node (node (lf 83418980840616371656237060) (lf 119858042454056) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 30239925518358) (lf 47834326425623) (lf 8892402629997261095088)) (node (node (lf 10537361557) (lf 14630748250) (lf 10537361557) (lf 10537361557)) (lf 105015911309487) (lf 68725987057693) (lf 3211543)) (node (lf 56628540153895) (lf 7896134315035445444742) (lf 9445746397715736690848) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 10201636888) (lf 1335429) (lf 1335429)) (lf 26940786647049) (lf 8560262138234951729288) (lf 1892455)) (node (node (lf 1695889) (lf 12080021521) (lf 1695889) (lf 1695889)) (lf 8781505959783715651750) (lf 101553901283135817486237712) (lf 131957302051020)) (node (node (lf 118208171548823) (lf 117659958689846) (lf 118208171548823) (lf 118208171548823)) (lf 16711590057) (lf 123709622509721) (lf 8389361724)) (node (lf 12819095703) (lf 5570617411) (lf 53332690001951) (lf 3195179))) (node (node (node (lf 1351813) (lf 14630821978) (lf 1351813) (lf 1351813)) (lf 96218878664867) (lf 5167996997) (lf 1071984270166769830)) (node (node (lf 1712273) (lf 15435874321) (lf 1712273) (lf 1712273)) (lf 3557187619) (lf 5704933395) (lf 110620845065368920025317422)) (node (node (lf 17593863946248) (lf 12483264570) (lf 17593863946248) (lf 17593863946248)) (lf 855787295844155546) (lf 52233044189211) (lf 3195139)) (node (lf 3422855203) (lf 5704884293) (lf 1008928926708973774) (lf 3309887))) (node (node (node (lf 110512261243017) (lf 10201653272) (lf 110512261243017) (lf 110512261243017)) (lf 3288703013) (lf 15906480325) (lf 1117024664621220008)) (node (node (lf 1220629) (lf 119856968712216) (lf 1220629) (lf 1220629)) (lf 270245118056103956) (lf 121510599237829) (lf 62129655382064)) (node (node (lf 1286173) (lf 14228095060) (lf 1286173) (lf 1286173)) (lf 1564735) (lf 53332555817037) (lf 3293453)) (node (lf 88253503491431971867082756) (lf 56630687948871) (lf 141302345490653) (lf 3178833))) (node (node (node (lf 1417373) (lf 14630838362) (lf 1417373) (lf 1417373)) (lf 3154468903) (lf 16040730831) (lf 68727060930667)) (node (node (lf 117110136316053) (lf 131952670539816) (lf 117110136316053) (lf 117110136316053)) (lf 105015642742935) (lf 47834259308566) (lf 811091)) (node (node (lf 1302559) (lf 136354475212896) (lf 1302559) (lf 1302559)) (lf 1564849) (lf 105181121531399715726917660) (lf 3195163)) (node (lf 88858040197222780681601030) (lf 44535120453701) (lf 811075) (lf 3162479)))) (node (node (node (node (lf 1597575) (lf 12080685108) (lf 1597575) (lf 1597575)) (lf 26391030841352) (lf 58829979623499) (lf 60480052543558)) (node (node (lf 1433759) (lf 12482723857) (lf 1433759) (lf 1433759)) (lf 11215841098488869093392) (lf 132506252353743) (lf 1957999)) (node (node (lf 118209782145171) (lf 128655075131446) (lf 118209782145171) (lf 118209782145171)) (lf 16711491737) (lf 136904298930389) (lf 901214)) (node (lf 1318945) (lf 3615931174303144902723) (lf 6376087631) (lf 3211569))) (node (node (node (lf 188423) (lf 15436128358) (lf 188423) (lf 188423)) (lf 129204361715875) (lf 6241787981) (lf 132506789404841)) (node (node (lf 3422724115) (lf 16107044881) (lf 3422724115) (lf 3422724115)) (lf 3691405331) (lf 6107586627) (lf 132507192058063)) (node (node (lf 1269787) (lf 123158724870216) (lf 1269787) (lf 1269787)) (lf 68723570860085) (lf 423388948615282762) (lf 3260675)) (node (lf 6644129827) (lf 117111747322053) (lf 1004422578034032798) (lf 3227973))) (node (node (node (lf 237585) (lf 12080701492) (lf 237585) (lf 237585)) (lf 7315234853) (lf 5436465223) (lf 59930565173323)) (node (node (lf 46732801122323) (lf 131951596797976) (lf 46732801122323) (lf 46732801122323)) (lf 103366241058964) (lf 990910679573102740) (lf 132507191877809)) (node (node (lf 6241361947) (lf 128657222615126) (lf 6241361947) (lf 6241361947)) (lf 4228309039) (lf 68725718605909) (lf 3244303)) (node (lf 810740302977712260) (lf 118210990497987) (lf 141302345490593) (lf 3162451))) (node (node (node (lf 253969) (lf 15436144742) (lf 253969) (lf 253969)) (lf 7449468967) (lf 16040714439) (lf 68726792478797)) (node (node (lf 1237015) (lf 109963242962996) (lf 1237015) (lf 1237015)) (lf 12282405017) (lf 122609976533143) (lf 2039929)) (node (node (lf 2080595991) (lf 136354877866086) (lf 2080595991) (lf 2080595991)) (lf 17248542881) (lf 123709890977949) (lf 3211553)) (node (lf 127004935774371) (lf 43985364631620) (lf 6913024035) (lf 3342703))))) (node (node (node (node (node (lf 286727) (lf 1105925) (lf 286727) (lf 286727)) (lf 127005338427555) (lf 43985364615176) (lf 6644342821)) (node (node (lf 647175) (lf 16643981319) (lf 647175) (lf 647175)) (lf 16040468655) (lf 62127843434569) (lf 68727060930637)) (node (node (lf 47832447000599) (lf 126455917625396) (lf 47832447000599) (lf 47832447000599)) (lf 12282306713) (lf 122060220711062) (lf 1925339)) (node (node (lf 6375858207) (lf 136355548954736) (lf 6375858207) (lf 6375858207)) (lf 1153025970829394080) (lf 1008927827197264028) (lf 3227941))) (node (node (node (lf 1089541) (lf 13422362629) (lf 1089541) (lf 1089541)) (lf 8560081976655523119240) (lf 12175328519692063703115) (lf 131407277777063)) (node (node (lf 139273) (lf 14228267092) (lf 139273) (lf 139273)) (lf 132503030849705) (lf 8265082710607389065360) (lf 7584210991)) (node (node (lf 18143619768341) (lf 117660227125306) (lf 18143619768341) (lf 18143619768341)) (lf 34638576115755) (lf 136904298930377) (lf 141303956250849)) (node (lf 10805829789) (lf 4899512387) (lf 123710025195735) (lf 3195197))) (node (node (node (lf 1368199) (lf 16643981317) (lf 1368199) (lf 1368199)) (lf 1053944579064430763) (lf 14027432139) (lf 136905372803241)) (node (node (lf 3422773267) (lf 1187964) (lf 3422773267) (lf 3422773267)) (lf 33538661834789) (lf 51132995624981) (lf 1080995317913796782)) (node (node (lf 10404368998033204142098) (lf 117661971955796) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11658617006051033448476) (lf 14967087323) (lf 3178761)) (node (lf 29139809902627) (lf 1630279) (lf 53332555735073) (lf 3227975))) (node (node (node (lf 368669) (lf 13422362631) (lf 368669) (lf 368669)) (lf 15906218149) (lf 7449731147) (lf 495455339820105770)) (node (node (lf 83417800140907063963435012) (lf 109962437656616) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 34638307581975) (lf 1761367) (lf 132506789224625)) (node (node (lf 6241361941) (lf 126458467762266) (lf 6241361941) (lf 6241361941)) (lf 12819325087) (lf 68725987057749) (lf 3195157)) (node (lf 56627600613411) (lf 118211393151171) (lf 8302034753247350751392) (lf 3277149)))) (node (node (node (node (lf 548899) (lf 1089553) (lf 548899) (lf 548899)) (lf 8486322024707295297670) (lf 8560262142083443769540) (lf 6577225764)) (node (node (lf 9961593105864873607174) (lf 10201735192) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 62128917192781) (lf 110016824881924623630434348)) (node (node (lf 84023517438318590189256710) (lf 102266795671606) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1482905) (lf 119311441764505) (lf 68726792364093)) (node (lf 10671579287) (lf 5570601027) (lf 6510338139) (lf 3227943))) (node (node (node (lf 565253) (lf 14362001413) (lf 565253) (lf 565253)) (lf 10994520702001000833058) (lf 1053955576194228418) (lf 130857454854310)) (node (node (lf 1187977) (lf 14630920282) (lf 1187977) (lf 1187977)) (lf 8855234388183685070992) (lf 5839167571) (lf 7449960495)) (node (node (lf 144128933447761928) (lf 128655343566906) (lf 144128933447761928) (lf 144128933447761928)) (lf 279256166205571098) (lf 9150593986187843141784) (lf 141303889133792)) (node (lf 15100813465) (lf 46734412161093) (lf 123710025162911) (lf 3211583))) (node (node (node (lf 79790579942186610048679940) (lf 1187847) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3020251173) (lf 14832771277) (lf 1117024664621465768)) (node (node (lf 10403094675) (lf 102264782405656) (lf 10403094675) (lf 10403094675)) (lf 32988906012708) (lf 50583239802900) (lf 62129789829200)) (node (node (lf 120407194820755) (lf 128657088397396) (lf 120407194820755) (lf 120407194820755)) (lf 12685107357) (lf 999920078253801626) (lf 3195149)) (node (lf 3020234789) (lf 56630151028807) (lf 53332622835744) (lf 3260747))) (node (node (node (lf 1286289) (lf 14362001415) (lf 1286289) (lf 1286289)) (lf 3288719399) (lf 14027448523) (lf 1071986469458493610)) (node (node (lf 117108257235091) (lf 123156577386536) (lf 117108257235091) (lf 117108257235091)) (lf 34088551759894) (lf 52232641372183) (lf 9445818464107209818288)) (node (node (lf 12684861595) (lf 126458870415456) (lf 12684861595) (lf 12684861595)) (lf 860289795624386718) (lf 68725718556749) (lf 3227927)) (node (lf 56628003266595) (lf 8486430125394151096454) (lf 9445746396616225063072) (lf 3342687)))) (node (node (node (node (lf 1597573) (lf 11274616837) (lf 1597573) (lf 1597573)) (lf 216195324652584968) (lf 8560262142083443769480) (lf 61029808365639)) (node (node (lf 1302663) (lf 12080783412) (lf 1302663) (lf 1302663)) (lf 1450033) (lf 101553901350691461298487312) (lf 131957302050988)) (node (node (lf 118209782161559) (lf 119858981978166) (lf 118209782161559) (lf 118209782161559)) (lf 1384601) (lf 136903762043081) (lf 68726725247036)) (node (lf 14966579351) (lf 6644359235) (lf 6510338127) (lf 3244331))) (node (node (node (lf 1613957) (lf 15033171973) (lf 1613957) (lf 1613957)) (lf 102816082665643) (lf 6241755211) (lf 130857387475110)) (node (node (lf 1204243) (lf 15436226662) (lf 1204243) (lf 1204243)) (lf 3557187603) (lf 6107619411) (lf 132507192090855)) (node (node (lf 17593863929864) (lf 116561655005256) (lf 17593863929864) (lf 17593863929864)) (lf 1548349) (lf 51133398278171) (lf 3219847)) (node (lf 2886000675) (lf 97926090784102505085681668) (lf 1008928926708973726) (lf 3350935))) (node (node (node (lf 6198790635083801870468) (lf 11274616839) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4094042157) (lf 8707854109071898132676) (lf 1925227)) (node (node (lf 29138736029715) (lf 123155503644696) (lf 29138736029715) (lf 29138736029715)) (lf 32988905898004) (lf 119311307415701) (lf 132507192107217)) (node (node (lf 2214830107) (lf 119861129461846) (lf 2214830107) (lf 2214830107)) (lf 4228341815) (lf 68725987057755) (lf 3326221)) (node (lf 95119098552483) (lf 98530627489893313900199942) (lf 123710025212065) (lf 3211601))) (node (node (node (lf 1679517) (lf 15033171975) (lf 1679517) (lf 1679517)) (lf 4228243499) (lf 13893198023) (lf 8389501035)) (node (node (lf 117110136348821) (lf 11275305000) (lf 117110136348821) (lf 117110136348821)) (lf 104465886920854) (lf 51682885550102) (lf 811059)) (node (node (lf 2214846487) (lf 15033401440) (lf 2214846487) (lf 2214846487)) (lf 1564833) (lf 105181121531399715324264476) (lf 3244315)) (node (lf 88859811084653856798556166) (lf 40136939708425) (lf 811043) (lf 3211631)))) (node (node (node (node (lf 1335443) (lf 12214255621) (lf 1335443) (lf 1335443)) (lf 26391030824968) (lf 58829979639883) (lf 60480052543526)) (node (node (lf 1695903) (lf 12483436602) (lf 1695903) (lf 1695903)) (lf 11216124826914795126800) (lf 123709085556937) (lf 62129856929895)) (node (node (lf 118209782210711) (lf 131953610063926) (lf 118209782210711) (lf 118209782210711)) (lf 1531963) (lf 123709622493337) (lf 901182)) (node (lf 53328528793625) (lf 13356277955) (lf 6376087583) (lf 3244337))) (node (node (node (lf 319495) (lf 15704342533) (lf 319495) (lf 319495)) (lf 129205167055019) (lf 7315529805) (lf 136904835915977)) (node (node (lf 5570207763) (lf 16107315312) (lf 5570207763) (lf 5570207763)) (lf 3959840803) (lf 6107586579) (lf 132507192058031)) (node (node (lf 50031738724379) (lf 126457259802696) (lf 50031738724379) (lf 50031738724379)) (lf 68723570860077) (lf 423388948615282714) (lf 3293443)) (node (lf 3615787041520735256611) (lf 918844288368394372) (lf 1843297) (lf 3293509))) (node (node (node (lf 368657) (lf 12214255623) (lf 368657) (lf 368657)) (lf 7315365933) (lf 6376005711) (lf 59930565173291)) (node (node (lf 29139004497941) (lf 10201563160) (lf 29139004497941) (lf 29139004497941)) (lf 1499191) (lf 120960776315028) (lf 141303419347177)) (node (node (lf 2214830101) (lf 131955757547606) (lf 2214830101) (lf 2214830101)) (lf 4228309023) (lf 51133398294557) (lf 3260687)) (node (lf 810742502000967812) (lf 127007083520195) (lf 141302345474265) (lf 3277139))) (node (node (node (lf 385041) (lf 15704342535) (lf 385041) (lf 385041)) (lf 7449600047) (lf 16040845519) (lf 68726792478765)) (node (node (lf 30238247673875) (lf 116560312827956) (lf 30238247673875) (lf 30238247673875)) (lf 16711606453) (lf 122060287959238) (lf 141303956185305)) (node (node (lf 4228112411) (lf 15436054630) (lf 4228112411) (lf 4228112411)) (lf 1548449) (lf 121510733455565) (lf 3244321)) (node (lf 100617059377319) (lf 360328107062231048) (lf 7181459523) (lf 3252619))))) (node (node (node (node (node (lf 548871) (lf 1089543) (lf 548871) (lf 548871)) (lf 127005875298467) (lf 128106595147973) (lf 7315431461)) (node (node (lf 385055) (lf 1015815) (lf 385055) (lf 385055)) (lf 11745452199) (lf 62128917192783) (lf 68727060930605)) (node (node (lf 47832446984211) (lf 128654940913716) (lf 47832446984211) (lf 47832446984211)) (lf 16711606441) (lf 123709622509781) (lf 1925307)) (node (node (lf 10805829787) (lf 16107143280) (lf 10805829787) (lf 10805829787)) (lf 1597507) (lf 1008927826794610844) (lf 3309861))) (node (node (node (lf 73733) (lf 13422862408) (lf 73733) (lf 73733)) (lf 58827831877675) (lf 120410416455883) (lf 128108608413863)) (node (node (lf 270353) (lf 14362001425) (lf 270353) (lf 270353)) (lf 16174686383) (lf 8855378520966094717072) (lf 7449960551)) (node (node (lf 13745439023113) (lf 119859250413626) (lf 13745439023113) (lf 13745439023113)) (lf 34638576115739) (lf 123709622395033) (lf 17249018097)) (node (lf 15100813471) (lf 46734412128323) (lf 123710025195727) (lf 3277117))) (node (node (node (lf 1630343) (lf 1015813) (lf 1630343) (lf 1630343)) (lf 1053944578930204834) (lf 13758980293) (lf 132506789159081)) (node (node (lf 5570256915) (lf 92369177608216) (lf 5570256915) (lf 5570256915)) (lf 33538661834773) (lf 46734814781461) (lf 1080995317913600174)) (node (node (lf 10404369013426501156891) (lf 119860995244116) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11658900734477227884572) (lf 14832853147) (lf 3211529)) (node (lf 2751766563) (lf 47833655337027) (lf 53332622934096) (lf 3342663))) (node (node (node (lf 630813) (lf 13422878792) (lf 630813) (lf 630813)) (lf 15906349229) (lf 6375989319) (lf 495455339819909162)) (node (node (lf 83418980732527781374738436) (lf 116559507521576) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 34088551858214) (lf 52232641470535) (lf 9445818464107210014928)) (node (node (lf 6241624093) (lf 128657491050586) (lf 6241624093) (lf 6241624093)) (lf 12819292335) (lf 53332555767837) (lf 3227925)) (node (lf 30239724216359) (lf 127008023044291) (lf 9445746397716005191840) (lf 3342685)))) (node (node (node (node (lf 9518817198302440767492) (lf 1187973) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 7969930299079227113608) (lf 59380205125668)) (node (node (lf 1302673) (lf 11274616849) (lf 1302673) (lf 1302673)) (lf 16040452263) (lf 62128917192777) (lf 132507057873101)) (node (node (lf 84023517546408279781031942) (lf 109963377180726) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 2039989) (lf 123709622509769) (lf 8389492828)) (node (lf 12819095707) (lf 6644342851) (lf 53332690001999) (lf 3309863))) (node (node (node (lf 1122437) (lf 14362386518) (lf 1122437) (lf 1122437)) (lf 10994736874783114616866) (lf 1053962173263995074) (lf 1071984270166769830)) (node (node (lf 1319057) (lf 15033171985) (lf 1319057) (lf 1319057)) (lf 3691421747) (lf 6107603027) (lf 7449927759)) (node (node (lf 17593863946260) (lf 131953878499386) (lf 17593863946260) (lf 17593863946260)) (lf 270248416591036442) (lf 9150593986187708924056) (lf 3162371)) (node (lf 2617548835) (lf 5167980613) (lf 122610245099727) (lf 3244351))) (node (node (node (lf 79791760533807327459983364) (lf 1105937) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4094009387) (lf 15906513101) (lf 1080992019110232232)) (node (node (lf 10403111059) (lf 116558433779736) (lf 10403111059) (lf 10403111059)) (lf 32988906012692) (lf 46734747664404) (lf 62129789829168)) (node (node (lf 837756402579759250) (lf 131955623329876) (lf 837756402579759250) (lf 837756402579759250)) (lf 12685058221) (lf 1810525) (lf 3244301)) (node (lf 3557105701) (lf 56630687899719) (lf 53332488618016) (lf 3293515))) (node (node (node (lf 1417361) (lf 14362402902) (lf 1417361) (lf 1417361)) (lf 4228259887) (lf 14027448519) (lf 1941613)) (node (node (lf 117110136283283) (lf 126455112319016) (lf 117110136283283) (lf 117110136283283)) (lf 279253416822489110) (lf 51682885648454) (lf 9445818464106941382832)) (node (node (lf 14832345237) (lf 128657893703776) (lf 14832345237) (lf 14832345237)) (lf 1564861) (lf 68725718556701) (lf 3277079)) (node (lf 56628540137507) (lf 8486466157489704943750) (lf 843875) (lf 3244397)))) (node (node (node (node (lf 1204359) (lf 11275378728) (lf 1204359) (lf 1204359)) (lf 26391030841380) (lf 8560262142083443753096) (lf 61029808365607)) (node (node (lf 1433735) (lf 12214255633) (lf 1433735) (lf 1433735)) (lf 62125695688745) (lf 114912858317001) (lf 130307833036972)) (node (node (lf 100615985488019) (lf 123157516910646) (lf 100615985488019) (lf 100615985488019)) (lf 2039977) (lf 119311441666201) (lf 68726725247036)) (node (lf 14966841503) (lf 5570650179) (lf 6510338079) (lf 3309867))) (node (node (node (lf 1105927) (lf 15033475168) (lf 1105927) (lf 1105927)) (lf 129204361732267) (lf 7315497035) (lf 136905372803303)) (node (node (lf 1543675923) (lf 15704342545) (lf 1543675923) (lf 1543675923)) (lf 3959873587) (lf 5839151171) (lf 132507192090831)) (node (node (lf 10268893333) (lf 117661166649416) (lf 10268893333) (lf 10268893333)) (lf 33539064504365) (lf 52232909905995) (lf 3227907)) (node (lf 3422871587) (lf 117111478853827) (lf 1008928926708908190) (lf 3178821))) (node (node (node (lf 7379382255801213173892) (lf 11275395112) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7315267629) (lf 1695823) (lf 61030211084363)) (node (node (lf 46730922074131) (lf 126454038577176) (lf 46730922074131) (lf 46730922074131)) (lf 12685058197) (lf 121510330671253) (lf 141303419363561)) (node (node (lf 1946378261) (lf 123159664394326) (lf 1946378261) (lf 1946378261)) (lf 4228341807) (lf 53332555816989) (lf 3162383)) (node (lf 99517413499043) (lf 98531217785703672605851654) (lf 123710025179345) (lf 3244369))) (node (node (node (lf 1679533) (lf 15033491552) (lf 1679533) (lf 1679533)) (lf 7449468971) (lf 16040714443) (lf 7315742797)) (node (node (lf 6641530511650192507012) (lf 100067638165556) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1499317) (lf 423386199232135190) (lf 679987)) (node (node (lf 4228128799) (lf 128658296356966) (lf 4228128799) (lf 4228128799)) (lf 2105535) (lf 123709890978005) (lf 3277083)) (node (lf 88859811120685952352403462) (lf 44535120453641) (lf 7181492323) (lf 3285391)))) (node (node (node (node (lf 1597587) (lf 12214902838) (lf 1597587) (lf 1597587)) (lf 15637749927) (lf 58829979607107) (lf 56631426072614)) (node (node (lf 1695919) (lf 13422362641) (lf 1695919) (lf 1695919)) (lf 11216124826914660876304) (lf 132505178579145) (lf 7584211051)) (node (node (lf 6715326495144419672198) (lf 12214829110) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 34638710399019) (lf 136903762026697) (lf 770110)) (node (lf 53328528777241) (lf 13624713411) (lf 6376054863) (lf 3309873))) (node (node (node (lf 581639) (lf 15704563818) (lf 581639) (lf 581639)) (lf 129205167022243) (lf 6241755205) (lf 136904835915945)) (node (node (lf 1812127763) (lf 16643981329) (lf 1812127763) (lf 1812127763)) (lf 3959840787) (lf 102157552558725185994768402) (lf 131407411994831)) (node (node (lf 50031738740763) (lf 128656283091016) (lf 50031738740763) (lf 50031738740763)) (lf 68723570860061) (lf 423388948615217178) (lf 3318163)) (node (lf 11476983971) (lf 954873085387358340) (lf 53332690051153) (lf 3342661))) (node (node (node (lf 630801) (lf 12214919222) (lf 630801) (lf 630801)) (lf 11879686315) (lf 7449747535) (lf 61030076801099)) (node (node (lf 46731190542357) (lf 98967321215016) (lf 46731190542357) (lf 46731190542357)) (lf 34638307680295) (lf 118761551593620) (lf 141303419347153)) (node (node (lf 4093911069) (lf 136353804124246) (lf 4093911069) (lf 4093911069)) (lf 11732412989545260630046) (lf 68725718605901) (lf 3293455)) (node (lf 810742502202318980) (lf 118211393167559) (lf 123709890896033) (lf 3178845))) (node (node (node (lf 647185) (lf 15704580202) (lf 647185) (lf 647185)) (lf 11879702699) (lf 8781650092566125297862) (lf 8389533805)) (node (node (lf 47830433718291) (lf 117659824472116) (lf 47830433718291) (lf 47830433718291)) (lf 1499305) (lf 122060287959190) (lf 17249018089)) (node (node (lf 6375596059) (lf 131957099724906) (lf 6375596059) (lf 6375596059)) (lf 1450145) (lf 121510733455517) (lf 3277089)) (node (lf 127005338443943) (lf 360328107062231048) (lf 7181459491) (lf 3187075))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d624c5c7590119 0x3c04687331002 0x263e0f781f1131b 0x1c724c8c3e309f9) (w 0x1ffc3e9499386aa 0x1ffc3a549958eae 0x2666035872f132f 0x1cbc007499b801e)) (q (w 0x267e0ff8292933b 0x1ac4d0c7350e99 0x26624d2c7591347 0x3a4ccc00f03a2) (w 0x7ac17349a78e66 0x26ae08282e89353 0x19aa4d6c3a10c19 0x19d433149af8be2))) (q (q (w 0x1aec05049b18be2 0x17c433886649367 0x1f243ff87b6936b 0x26e628584fe936f) (w 0x1cd439985f3001d 0x26f625786f89377 0x26fe342868700d5 0x18324e0c5ef0c15)) (q (w 0xcec16649c38762 0x116c20249c58562 0x1c9438149c78802 0x9c4e349c98c6e) (w 0x142428049c7805a 0x273625784ce9397 0x1f124e7c5f70df1 0x27463ad87c58ffa)))) (q (q (q (w 0x18324e9c3e30c61 0xf8c4e549d58de6 0xac01482d093af 0x1c6a4edc2b113b3) (w 0x1e324eec4ef08d2 0x17bc30649df8ffa 0x278e016802b13c3 0x1c4a4f2c3cd0c35)) (q (w 0x1a8438e49e78aaa 0x27ae2c4871e93d3 0x8624f6c5b10a09 0x13fa4f7c02b004e) (w 0x163438f49f18b12 0xb401489cc93e7 0x27d63948702939b 0x86440a49f78a22))) (q (q (w 0x27ee1dc84d893f3 0xa44fec4ad099d 0x85440a49ff805a 0x280e351871a9403) (w 0x1dca502c5910e3d 0x5143ac87739002 0x11ac38e4a07811a 0x1ffc3b84a098e3e)) (q (w 0x282e4f584fe8ee3 0x140a506c3bb09b1 0x190c3814a0f87c6 0x284e2d284fe9423) (w 0x1c6a50ac5890e35 0x16542e68a1788be 0x286e31b87029433 0x287635186a50119))))) (q (q (q (q (w 0x287e01480270269 0x2092510c3e30c55 0x804316482587fa 0x17bc350861c9447) (w 0x289e2f7861e944b 0x17bc30d4a29879e 0x1c6a516c6a11457 0x1a8438d4a2f8d5e)) (q (w 0x28ce15782d09463 0x141251ac67f0e1d 0xe741f64a378b12 0x28ee37b84ce9473) (w 0x173251ec9e31071 0xcec1954a3f891e 0x2343a187609483 0x20923b0c7ed0e87))) (q (q (w 0x13fc2828509078a 0x170c2e084d11052 0xb401480270b12 0xb9418589f88b87) (w 0x3ec01585c30e3e 0x27e60138029026a 0x287640488031439 0x119c22e850f1049)) (q (w 0x1c6c1ad808d13e2 0x1cc43ab8a1d0e3a 0x68c39587791082 0xb440189f9106a) (w 0x40407d80611012 0x20640138029026a 0xc2c5004825905a 0x20841a48385052a)))) (q (q (q (w 0x9c1a982e506aa 0x141c50549f98056 0x1fa42d189cd1052 0x20d40d187790e62) (w 0x1c7438f846b0b86 0x66c030880913f2 0x20b407d8101026a 0x206441280270052)) (q (w 0x170e22e8a1680c3 0x20621fec3c507f9 0x186030881d05ee 0x1fa601580291465) (w 0xbd440a81e113dd 0x276c410836105fe 0x1843f4881d104b 0x19fc388406181f6))) (q (q (w 0x27e61e7861a93df 0x209617b88251031 0x20923d2c8010f49 0x414412c81d01f6) (w 0x1fdc3d8406180c2 0x1ec6046835f0eba 0x18b2416c9ff1059 0xc344084a0183c2)) (q (w 0x19d441e4a0b80c2 0x28761aa8a04942f 0x1c7a521c1e10c69 0x291e17a8a4586a6) (w 0x282c40c87e91049 0x282e35d862a904b 0x29262d583df0a05 0x292e37882850dcd)))))) (q (q (q (q (q (w 0x1402526c69b0e35 0x1af44d94a4f87c6 0x294628685009367 0x18aa529c6f31385) (w 0x149c2f54a5587c2 0x6240c9838494af 0x296e025813494b3 0x82a52ec4510781)) (q (w 0xf9c31586310d7a 0x4740504a5f8042 0x18ac28286bd0d76 0x282a52fc3e714be) (w 0x8143164a0b87d2 0x111c1e04a618d7a 0x1ffc3e44a63873e 0x29960e782d08f93))) (q (q (w 0x1fac3fc4a6781c2 0x29a604686b30ebe 0x1c7438f846b0b2e 0x29b61d8860894d7) (w 0x1c3a537c0e1059d 0xf3c2774a718cea 0xd4c19a838494e7 0x2676398899c94eb)) (q (w 0x133253bc2770459 0x29ee2568a7981c2 0x1aa53ec5890bd1 0x19043154a7f8e96) (w 0x3f4080898e9503 0x2a0e426880b0146 0x2262542c30b1129 0x1a9c30e4a8785fe)))) (q (q (q (w 0x27f607089fc9513 0x1082545c0dd059d 0x19ae3358665086e 0xd5437c822d097a) (w 0x1e3400781f3056a 0x1ce439987930f96 0x2343ac875b0e6a 0x1c6c38e8279030a)) (q (w 0x191c45083c9079a 0x187430d81e1044a 0x202c05880ad0146 0x744353820f109a) (w 0x17c418588950392 0xba239cc1c31172 0x1e6c14d478d855e 0x1332546c26d0146))) (q (q (w 0x36425982cf02ce 0x3c03583b5056a 0x1cd4399874d0f72 0xe2421c83f3151a) (w 0x187430d86cd0d9e 0x83c426880b0146 0x2a3e24786cc951b 0x1441da80d70261)) (q (w 0x1cbc3a387bd001e 0x1cc439a873f1506 0x1e0c3c3888d1132 0x74c18882f90f02) (w 0x116c1298a8d112a 0x6bc1c4843907e6 0x187430d86cd0d9e 0x213440580a30c12))))) (q (q (q (q (w 0x22f4338869d041e 0x1a7645c85f10e72 0x1ce617582af1509 0x141c44688a9020a) (w 0x19a23c1c8a50a3a 0x3c1c5866314ee 0x1e04398872f0f22 0x6cc15b82bb03a6)) (q (w 0x8b439f87968f0f 0x264c3a981b104ea 0x1a6c03586650e3a 0x15ac375843f04b2) (w 0x231434b870f0e22 0x2c4051807100de 0x181c2f8880b0166 0x4142794a779172))) (q (q (w 0x22a41e284ad150b 0x149c2878411111a 0x1e0e3c183b11142 0x80444c8a771162) (w 0x2b431d822503c2 0x22d41d080b30162 0x1e0a53bc1c30d3a 0x2c4056822503c2)) (q (w 0x1e0e1d081c30166 0x1cf40fa873f0f1d 0x12e4174800f04f2 0x1cfe426880b0dee) (w 0x7d403589970f11 0x4cc129827102ba 0xfd436986cd0262 0x6bc39f84f307e6)))) (q (q (q (w 0x414426880b0146 0xfcc12986d287eb 0x1bdc15784f30f0e 0x22a408283f505d6) (w 0x229428e8507111a 0x228453683af074a 0x213440587830c82 0x181c45a820f0be2)) (q (w 0x1cfe37b82ea87eb 0x1cfe39f859109e1 0x2323c1c8a91162 0xeac4d34787934a) (w 0xc5444647358e6a 0x1e0e4548783020a 0x19043c4c3150a59 0x2b43c181e1044a))) (q (q (w 0x1bec45a81c30162 0x1a7c366478387ea 0x26963038997891e 0x2b432083e30821) (w 0x200439949a78166 0x269c4d288a08e67 0x22d41fa88b10f06 0x29dc45e8a870742)) (q (w 0x18221fac69d1172 0x1e0e2f8869d8ce2 0x18aa4d2c6751189 0x269430449a78d36) (w 0xfd61fa88b90be2 0xfd61fa83171181 0x266a53bc2b70df1 0x202c05180d701be))))))) (q (q (q (q (q (q (w 0x19d43884a8d909a 0x1822549c8c51523 0x2a562f886770766 0x2a5e25884b31335) (w 0x3c17b80fd1131 0x1d2c09887310e5e 0x15ac270806b01a6 0x202c051870f0a9e)) (q (w 0xbdc44c4a99909a 0x2a760f5861e9537 0x1382549c3351525 0x2a6254fc54f0742) (w 0x1c3c304843f074a 0x135446285f10cea 0x12c45c8a9305b6 0x141c45885091142))) (q (q (w 0x22344548891112a 0x2a4e2b2870e89ab 0x29b4450850f1162 0x135445288c50cea) (w 0x73c0e188b90be2 0xfd444881c7039a 0x73c44a830d1152 0x231226ac3f51122)) (q (w 0x1c544624a998aca 0x181c06982db066a 0x70c54c84cb099a 0x2a4238ac8a5095a) (w 0x2d407c82db066a 0x1d2c398872f001e 0x2a34266856f00d6 0xeac4508527111a)))) (q (q (q (w 0x203c33a860914da 0x213440580a300da 0x229454a84ad0be2 0x1c540e188c51162) (w 0x71c0e7889509aa 0x22e41fa8891039a 0xbdc39f88988e2b 0x84445085191162)) (q (w 0x2672397c1310096 0xebc3044731896e 0x203e0828a9a8e7f 0x73c44a80d30e5e) (w 0x13541fa88910e2a 0x73c44a81c305b6 0xb6a26ac3f51122 0x70c26a888d01e6))) (q (q (w 0x224438a81cf112a 0x2a7c38b44d587ea 0xb5c46286750c12 0x225438a84d5066a) (w 0x17c41fa8891039e 0x123c36942d79172 0x135615b82e887eb 0x1c6a38ac3530e39)) (q (w 0x2a7e34f872f8b22 0x182a550c6a70c35 0x1a7c38d4aa38be2 0x2a9e1038630954b) (w 0x1be2554c2070c69 0x6742e64aab895a 0x2abe25684cc955b 0x17a2558c4ad0995))))) (q (q (q (q (w 0x19d43054ab38a9e 0x2ade34d86ea956b 0x13c255cc3b10995 0x2ae44504abb820a) (w 0x2afe0e782d4957b 0x1872560c4ad14e5 0x1842561c5ef03de 0x73c1664ac5839e)) (q (w 0x2b2624785c6958f 0xb42565c1eb0c39 0x27440464acd81c2 0x2b3e337860893a3) (w 0x137a568c1cf1381 0x16da569c0d30742 0x1c4a56ac5d30a8a 0x23c56a4ad78676))) (q (q (w 0xcd43894ad58126 0x2bc38f8353070a 0x19bc3764ad98162 0x2c438d870f0d36) (w 0x153c56c4adb8166 0x2b5656a88c50b12 0x2b6631c85ef1169 0x224256ec4b51575)) (q (w 0x153c3894adf839e 0x2b8e2a78a3495c3 0x2282572c0fb05d1 0x19cc3874ae7881e) (w 0x2bae1aa871e95d3 0x1d743fb877f0341 0x1c42c24aed811a 0x5644df4aef80da)))) (q (q (q (w 0x2b6c3878713117a 0x1d64400874d118a 0x9f42348181011a 0x1c6c38f84ef09e2) (w 0x28c405854f0a7a 0x22b425a85dd109a 0x1d6c04645dd95de 0x2b6e17286208eb7)) (q (w 0x177645685990bb9 0x28aa578c6711545 0x12bc55c4af3879e 0x143c45288a115eb) (w 0x2bbc2ee88a90a0e 0x22f22eec8ad0a9e 0x7ec3164aef8e56 0x230639488c095ef))) (q (q (w 0x22e257cc7071139 0x19bc33a86eb0d6a 0x223257dc0b30162 0x2b8c4624afd8272) (w 0x17ac39588bd15ff 0x161456a80b3015e 0x16162ee806d00e2 0xb422eecae509fd)) (q (w 0xec41fd4adf95be 0x2c061d884d095cb 0x1412581ca351189 0x2c1600f83e7023e) (w 0x1b32583ca750e39 0x1c1445c4b098cfe 0x2c3638e86a71617 0x1612587c7091139)))))) (q (q (q (q (q (w 0x161a586c8b5161a 0x57c2e44b118e56 0x2c341aa8b0e9627 0x29aa586c8990b0a) (w 0x264c173827b0cea 0x21340518355056e 0x153c3878b0f0c26 0x2bfc2c285771162)) (q (w 0x1b40388b0d1622 0x22644628aff117a 0x1ad433a88b880db 0x2cc058866f0dda) (w 0x1c741a9838494d7 0x19bc19a86ed0d36 0x2c4057870f0e26 0x22f42a7806d0166))) (q (q (w 0x2c3a036c8c515fe 0x161417b889515ae 0x1b6462854f00da 0x2c2a57fc5091321) (w 0x2c4645e8b0d8d3e 0x100a50dc7271435 0x153c38744ed89da 0x2c5e1e78a2c962b)) (q (w 0x2b41e283cf15cd 0x1a0c3054ae78166 0x2c6e15882cc9633 0x42c3ae87f70edd) (w 0x1ffc3f94b1d811a 0x2bee31c8afa8fe7 0x2c7e018803509c1 0x1d5a590c39f0859)))) (q (q (q (w 0x17c44bb4b238ffe 0x142c26e4b258bde 0xac4157890c964f 0x2cae28a8a109653) (w 0x13ba596c5ef14d9 0x168438f4b2f88b6 0x1c4a599c35d1663 0x13d2589c56b1626)) (q (w 0x81c17a4b35879e 0xadc1aa832a966f 0x18442f983b49673 0x1ffc3e04b3b8c16) (w 0x1a4c03b86948f83 0x1a562f7861c8d27 0x2cf639584a30ddd 0x1a9c59fc7071299))) (q (q (w 0x1bcc2794b419296 0x2d1625a89469687 0x186a5a3c3350e21 0x162427e4b439686) (w 0x1c6c5a5c50f1693 0x163438d4b4d8e5a 0x26564ca808c969f 0x16345a8c6a70e35)) (q (w 0x1c1c4a3894d16a7 0x19bc3784b558e12 0x254c03c849f0e22 0x127e19a834d0696) (w 0x12440c2835b1329 0x16f438d871d0b86 0x2d5e45188690e5a 0x25225acc1e105d5))))) (q (q (q (q (w 0x18cc4a54b5b8e5e 0x2d762aa870e8c67 0x2d323dcc8010f71 0x253c51686a1078a) (w 0x19044a58317128a 0x139c37c4b4d8c8e 0x2d3451686a10e36 0x191c4a5894f0bde)) (q (w 0xc2c47e82af0c82 0xb9a5a6c2ff1222 0x252a5afc26f04da 0x1a6c3508b619442) (w 0x28d421d8b5696c7 0x1b2c4a9867f0d9a 0x24441f88b6316af 0x25145a6831705fe))) (q (q (w 0x1eee3fe87ba96c7 0x2d9603583b50e9e 0xd0c1a08569071a 0x2d9e388870f0c12) (w 0x2d8634d8b5516c1 0x186c37c839307a9 0x1c244a34b698bde 0x25245b08b4f16d7)) (q (w 0x25145b1894f0e56 0x18643194b61969a 0x1a6c38c84f5078a 0x1e6a319c1e1020a) (w 0xa6c4d0c06b1342 0x1cac5ab894e96c7 0xbac174863316b6 0xfc45a68b61020a)))) (q (q (q (w 0x23f41578315119e 0xc5c17f89110616 0xf1451b871a8c67 0x28de175862101f6) (w 0x1e7c1da87eb0f79 0x1b3c366829b0872 0x1cce399800e8f7b 0x4bc02880d50e8e)) (q (w 0x2d9c37c4b4d8266 0x252433789530bde 0xaac3238b3d0dd2 0x228c41486a1129e) (w 0x2a025abc69b07e2 0x2d5c4a58a8187c6 0x23f431982af0d36 0x2d5e17f89110616))) (q (q (w 0x18241a083890f79 0x28b44a9867f0e22 0x7c445188290bde 0x23f44a282af146e) (w 0xbfc48883f10616 0x1ef64a28b57041e 0x127e452882b093d 0x273c5a683930c35)) (q (w 0x28dc4a682e50bee 0xe140cd87070e3a 0x228c4148869093e 0x233c15783f11586) (w 0x1ef44a782ab0c8e 0xc5418588fd0c66 0x2d5c10782ff1222 0x143c4a4449f928a)))))))) (q (q (q (q (q (q (q (w 0x251c2c4858d09fa 0xf8c5ab87090e36 0x127e4a2849f1296 0x4c409980dd0345) (w 0x1ffc3bf874500a2 0x2343ae87570fee 0x2daa319c5910b3e 0xd743198abb096a)) (q (w 0x21a441488a306b6 0xfc424f810505d2 0xbfc48882af041e 0xc54467830b11fa) (w 0x18ce34f8b3e893f 0x1ef6387855516d5 0x28de157810505d5 0x1b3c38883410535))) (q (q (w 0x1ba422786ee969b 0x2d5e2aa8946889f 0x13ba5adc6730e21 0x1d4a5b0c599096a) (w 0x26823a9c06b0fd6 0x2d341a183410916 0xb3a5a6c7110d9a 0xd0c1674b6782ca)) (q (w 0x12143684b6b81ba 0x1d5c3cd808d0536 0x1d2c3a687ff1002 0x2d343438b6b137e) (w 0x18cc38e835b06ba 0x228c414886912a6 0xc2c47e82af041e 0xc5446782ff1222)))) (q (q (q (w 0x25224dfc49f126a 0x19d459f47bd8f7a 0x165c38f47bd8f7a 0xb9a5a6c35d167f) (w 0x1aa5b6c27d04f6 0x1c3c1a183410ad2 0xd0c3894b6f8e22 0x1aa5b9c56b16e3)) (q (w 0x2dbc5bac6890d16 0x2343ac88010e9a 0x228c41488691432 0x2dcc1578b6d169a) (w 0x1cac3de895296ef 0x18b23dec9bf129e 0x100c31d812916b2 0x23435784691296))) (q (q (w 0x1a6c5bb8b6d0b8a 0x1c3c1578b4d10d2 0x2dbc3a587ff0eae 0x2322e2c8291146) (w 0x1c7438d835b0b2a 0x1d2c3ff87570b8a 0x228c414886916de 0x1d345ba45c5969a)) (q (w 0x1d2e04687591002 0x2dcc451882910d2 0xb3a3abc2af16da 0x171c201870d0256) (w 0x1d5c2ca845f08d2 0x1d5e1578b4d16ee 0x1c6c1ad85950e95 0x20a443487570e3a))))) (q (q (q (q (w 0x1d2e5b98b4d1146 0xf3c5a145c58b8a 0x2c8e591808c8eaf 0xb325a1c1650e25) (w 0x1e25acc25504a6 0x267a5bac68f0d22 0x126c03c80a104c2 0x18ec377844f0dd2)) (q (w 0x6ac0d38b4104c3 0xe140cd8b771292 0x244443588a51056 0xc2c47e87bd05fe) (w 0x1a6c4df894f0556 0x1bb42508948889f 0x1c4403c866f0e96 0x113c19a834d0696))) (q (q (w 0x24443de88a51056 0x233c18588fd05fe 0xaac24f8935062a 0x254c34d89bf129e) (w 0x17162e2894e889f 0x1e4050823504d1 0x1ba4250849b0442 0x1adc05042358dda)) (q (w 0x354097474b8d72 0xb941e6898f133f 0x273c30e861b0726 0x25344d9894b0bee) (w 0x20a443488a50e96 0x1d2e157886b1146 0x26c44a38537139d 0x252c5ba8709129a)))) (q (q (q (w 0x69c3a58261046a 0x20ac1c2819b0356 0xabc3de886b114a 0x252438e835d0e36) (w 0x253c155844f0b8a 0x233c18588fd137e 0x244424f8935062a 0x12842f4423585fe)) (q (w 0xd2c38980790a9e 0x8d419a834d06fa 0x1c6c2c485c51292 0x24443de88a51056) (w 0x233c18588fd05fe 0x253c24f8935062a 0x8d64a9844f137e 0x2dbc33e867b00d5))) (q (q (w 0x2343ac88010e9a 0x1c52130cb730d56 0x252c11a894f0d42 0x1cac5aa894886fb) (w 0x1b321bec94b06fa 0x18cc38e444f8876 0x127e4a7823506a6 0xd4c5058a051289)) (q (w 0x21ac1b283630142 0x25241be863b114a 0xdf611a849f0e56 0x11ce37484730de1) (w 0x8d41a98b410e39 0x178c0d6852a8b8b 0xfa431a46338bd2 0x1bbc237862a8e97)))))) (q (q (q (q (q (w 0x127c15589b30c76 0xd94050837d0b8a 0x8d443588a506c6 0xdf601a8a62846b) (w 0x76a24fc4471641 0xcc0ec41db8066 0x77601981dc83b3 0xef21e1c0350785)) (q (w 0xd41e043bd806a 0x836022820c8783 0x82a0efc03303bd 0x10c090420b808a) (w 0x47e021811e8243 0x15202bc04100ad 0x2c415640558082 0x3e601880f8855b))) (q (q (w 0x129a07bc03101ed 0x2cc25444a78166 0x129605984a48953 0x162255c0b30955) (w 0xd41df40598082 0xfb602383ec877f 0xfba1f5c04707d5 0xd452e43ef808e)) (q (w 0x1d360238a388b8b 0x142072c02901c9 0x2ac2494051804e 0x125605584948927) (w 0x132075c02901d5 0x9c027404d804e 0x12460558490809f 0xf5a1dac02d0769)))) (q (q (q (w 0xfc1ec43d7807e 0xf5601f83d487b3 0x7ca0fbc03d03ed 0xf40fa41f3807a) (w 0x42e01d810a83eb 0x74a087c03b021d 0x2a414d41d38056 0x3a601480e88537)) (q (w 0x68a073c02901cd 0x29c0d041a3814e 0xa7e054829e8343 0x43214ec0a90539) (w 0x6c582410d8076 0x1ef601e898e8eb3 0x3a4c7c01b14bd 0x1cec00747378e6e))) (q (q (w 0x1cf639e800e8e77 0x1aa007c741001d 0x1d3c03547418ea2 0x1ae3aa806a8e9f) (w 0x2323a8c75d0119 0x1e84160408d8ebe 0x1d563ed84be8583 0x1e4225fc7dd097d)) (q (w 0x1ffc3d5475d8ffe 0x1d563ff87548ebf 0x1e4a3b2c8010ec9 0x20043e547919002) (w 0x1e8640087e08f27 0x1d9a3a4c7fd0e91 0x1ff43b647678ffa 0x1e163fe87848edb))))) (q (q (q (q (w 0x1f3239bc7fd0e6d 0x1fdc39d47ab8fee 0x1d063fb87408e77 0x1f3a3a8c7f70ea1) (w 0x1fac39e47cb8fd6 0x2363f5808c8e7b 0x1aa007c7b5001d 0x10c011406b8f6a)) (q (w 0x26604c80228087 0x8a3dac8050045 0x1040114037806e 0x11602280228083) (w 0x8a023c0470045 0x25c0114095812a 0x1f364278022812f 0x8a3e7c8730045))) (q (q (w 0x215c01147db90c6 0x1f8643d80228fbb 0x8a3f5c8530045 0x219c01147f790b6) (w 0x1ffe43f80228ffb 0x8a400c8770045 0x217c01148059112 0x214e4358022909f)) (q (w 0x8a42bc86f0045 0x5c05040239106 0x6600c80a0802f 0x14200dc01b0141) (w 0xe402640518072 0x13e01c804e809b 0x132028c0a500a1 0x294027404d814a)))) (q (q (q (w 0x15e0178056809f 0x16202ac02f00a9 0x943da4059805e 0xde40380368143) (w 0x1f32020c02f0081 0x20cc3e747b5901a 0x1f3e41187da8f9b 0x1f823edc8170fb9)) (q (w 0x204c3f547dd9076 0x1fae40d87f68fc3 0x1ffa3fbc8270ff9 0x20dc40047fd907e) (w 0x200642488048fff 0x214a402c81f109d 0x20bc42b48179056 0x8e42180229067))) (q (q (w 0x271241dc1cd1381 0x13ac175483f839e 0x7ac37c861f1093 0x11431a484f8bde) (w 0x1d40a74853808e 0x137c0b784d890af 0x234c082891490b7 0x166056805890bf)) (q (w 0x103a431c3b7081d 0x65409048678776 0x26404a85b890d7 0x16d404e85b28b73) (w 0x19fc33a897e8b67 0x21be2f886088b6b 0x2c94439c6750c11 0x2474552891a90ef))))))) (q (q (q (q (q (q (w 0x259a43fcaeb10f7 0x2a22441c96f0aaa 0x11e41f748898bee 0x11c02185009367) (w 0x28e631c862a937f 0x702102c2050c69 0x87252ec28b051e 0x19d448d4a5f8096)) (q (w 0x2a2608284f494c7 0x121e24684870f0d 0x2c1623884790829 0x2552590c2b705cd) (w 0x255a5a0c58d0b22 0x2d065a089630b32 0x172450c85630f0d 0x2dbe25a84f096ab))) (q (q (w 0x171c05c84591319 0x14f429d85f30bea 0x11662a886f9099a 0x223c38f835906ae) (w 0x262a5bbc855102a 0x55429e4b798ee6 0x170c3a8877f0342 0x12bc2a885c70b92)) (q (w 0x2dee2f786f882ab 0x158c5bec3b30995 0xcdc4ce8a7f16ff 0x17cc2fa80e301b6) (w 0xac437c82d11636 0xf5c00787c69703 0x1dfa230c03f08c2 0x1eae0d084230f56)))) (q (q (q (w 0x2e0e0d087410efd 0x50a5c2c76d0eb5 0xac437c4b7996f2 0x23ac0e78b80970f) (w 0x2e0641888711156 0x6c00b80190f99 0x29c2e648ad915a 0x27441eb4b898156)) (q (w 0xfc1ab871b08d2 0x2e2e31e870293a3 0x2c6a5c6c0bf0a85 0x123c2014b8f8642) (w 0x2e3e5c7853c9723 0x2c6a5c9c303123d 0x155c2a98a7f066e 0x11a45918b8f172b))) (q (q (w 0x2e2401f83570e36 0x1d9c3a74b8f8302 0x5060a0899a972f 0x1be24d0c9a10539) (w 0x2e3c38f4b998be2 0x1e1a5c7c4ef09e2 0xce45cdc35906ae 0x1c6c35586770cf2)) (q (w 0x19dc4d14b9d8e3e 0x2e3a5cfc60b1316 0x258447a84b5039e 0x25ac4ba890b108e) (w 0xa5c3684b8f9682 0x2e8623784a4852f 0x2e8e240869b0dcd 0x13325d2c35505d1))))) (q (q (q (q (w 0x2a944a74ba78aa2 0x1f2453f4ba9929a 0xc0c4874bab8846 0x2ebe0f58888975b) (w 0x87410d81af03ed 0x268c0e58b949763 0x72c1664b958aae 0x6542db4bb3866e)) (q (w 0x2bfc4eb8a2108fa 0x2ede24485c6976b 0x2eda5dcc11501ed 0x7944c64bbb8aa6) (w 0x6842e74bbd83d2 0x2f0625d86f8977f 0x45427f4bc38bfa 0xb425e3c50d178b))) (q (q (w 0x73c569c60d15a6 0x22cc43c87869793 0x2f3628587029797 0x17c43058b9d1635) (w 0xd6438f4b9d839e 0x2f462c6896a979f 0x2f4e346806b0fe1 0x2b4c2a786f30a79)) (q (w 0x2f5616880d309ba 0x262c59184891729 0x66c50c85cd0b92 0x250c52f8295070a) (w 0x276c286850911ba 0x221c15882cd066a 0x11044d14b959186 0x28bc5ebc60d1316)))) (q (q (q (w 0x2f660e785ef15a2 0x2f525edc4650f0d 0xd5c190896b172a 0xb3438f835306b2) (w 0x23d45e881cf0562 0x12f439b4b8f971e 0x25d45c7890a972b 0x2f7607088c6971f)) (q (w 0x23ac2c684af16ed 0x2ae25bbc2b111ce 0x26725efc4af0aa2 0x29e25f0c4b10966) (w 0x1eaa5f1c551095e 0x21432f843301c6 0x132c26685c9000e 0x2f8c0aa86f90a76))) (q (q (w 0x1c6c15884af0aa2 0x1c7c1ab83591712 0x1bcc263860c800f 0x2e04263c2d102ab) (w 0x1c32fc2b1039e 0x2eca003cb7712a6 0x158c4d147ab8562 0x197c4a34b818ace)) (q (w 0x1e5bb80070b1a 0x1a7c4c9465f971e 0x2ece35a862a96ef 0x29fc5f1c55916f9) (w 0x17d407180db133a 0x1be43d582d10be6 0x20d443a82b1039e 0x1c725f2c4af115e)))))) (q (q (q (q (q (w 0x1a6c50a4be78d5a 0x23b45f2896297d3 0x197e5c7865f1292 0x4fc1ab832708b1) (w 0x12bc2c6853d0e3e 0x216444989010aa2 0x197c47e89031032 0x9dc503413f971e)) (q (w 0x197e0e78b1a88b3 0x281e2f886ad173d 0x17bc56886b117ad 0x12343664b8f839e) (w 0x1c144c14b9f8d02 0x230c4438b9d17af 0x12c2024b9d908e 0x2e765ce88f497cb))) (q (q (w 0x250c5b48aff12f9 0x2e7c14e88dd14be 0x268c3cc87c7178e 0x247c4c58b230e86) (w 0x221c38e899306ae 0x2da64b088471186 0xce45b48a0717ad 0x221c15881cf0cbe)) (q (w 0x23d43d588471186 0x16442ca85970b12 0x4ae095821a96d3 0x254a5cfc04b0435) (w 0x2e765ce8b6996d2 0x2fae00d80170089 0xff20c5c18b0709 0x268c31a83af0912)))) (q (q (q (w 0x9c410c898b03c2 0xff634d8a5f0096 0xb3a5cecb9d027d 0x2fb6158833901c6) (w 0x182a5f7c4ad09e1 0x2fce2f88bf1839e 0x18425fac5151715 0xc6446c4bf78762)) (q (w 0x2fee1f985cc97f3 0x2e045fec5c30b8d 0x2ffe3bc877b1646 0xba45b68b850219) (w 0x12c41d384ca970b 0x12cc06d84cc874f 0x2e041d387371803 0x2c8c3ad898b14fe))) (q (q (w 0xe3e1c786f89807 0x85a602c2770f0d 0x132a603c27104f6 0x872529c3b114a6) (w 0x862604c0a50152 0x852605c039007a 0x12340da804f053a 0x5142e783310912)) (q (w 0x29fc3b98b810342 0x262c3a287790f32 0x16546038c031646 0x276438e871f0b2e) (w 0x38406d87ab17da 0x2d5210ac2b105a2 0x133a244cbff0342 0x36c1eb848d8762))))) (q (q (q (q (w 0x1d6c3e3876d0216 0xfa45f54b558e86 0x145c5274bff840e 0x300e1e28a2a949f) (w 0x247a606c115149d 0x8541aa8c0f8602 0x30464618887039e 0x23d24f8c0fb13e1)) (q (w 0x902608c5311822 0xac41684241837e 0x28c2609c1cf01c2 0x2fc0874c158b22) (w 0x12c42598732982f 0x304460988dc9833 0x4fe09f8b9d11ea 0x2e764b8869f12dd))) (q (q (w 0x2fba09fc13f12e9 0x17d44dd4c118b22 0x183415e87349377 0x18d239ac9bb0df2) (w 0x1e4c4c54c1b87c6 0x29fc1d38732983b 0x13321d3c0df01ae 0x262c5c083a71832)) (q (w 0x135447b43a79646 0x145c27f80fb022a 0x307e31c8a2089ab 0x1cca610c3b10801) (w 0xecc1d58a7f01b2 0x2e0460c84cd0996 0x242206ccb231316 0x241a611c9070d3e)))) (q (q (q (w 0x4fc4854c258be2 0x2ff62ca8bfc827f 0x28ba613c56515ad 0x11a42774c298b3e) (w 0x27762cf89dc9857 0x8ba616c59f09e1 0x5dc2e446618cc2 0x30c63d589a2985f)) (q (w 0x30ce004800d097d 0x13d261ac1c51335 0x267a61bc03f0076 0x9441978145182e) (w 0x287c3bb876f1346 0x16442e087511316 0xd541ac82b10b2a 0x18409845c186ae))) (q (q (w 0x8ba4cfc029004e 0x2e0c2e6465d8cba 0x16545fe85c30ad2 0x68424185cc943f) (w 0x1bc25c1c77b1316 0x287c4c54c178552 0x12e42784a1f9346 0x20fc09f4c39816e)) (q (w 0x15a412d8a1e9877 0x2b5c5b987111636 0x215440a888f0676 0xcbc0e4822e987b) (w 0x1ddc3ae8261028a 0x17043a08a7f0e36 0xb3c2b4825b01aa 0x2b5c5b987111636))))))))) (q (q (q (q (q (q (q (q (w 0xd64158833b187a 0x215440a888f06ae 0x13bc061810a8b83 0x14c42e0410b89ea) (w 0x2ede2b48bb6987b 0x30f609f8c3b1879 0x20725cbcb9701cd 0x3ec09947e98fd2)) (q (w 0x2172620c88b187f 0x3012621c03b05d2 0x2c6c194871d04b6 0x2b5c38885690562) (w 0x20544478c058676 0x16542cb8b7310aa 0x643ed4c458e3e 0x30f441f8c44988f))) (q (q (w 0x1d043f24c3d827e 0x56c1954c458ae2 0x1c4422187ab188a 0x20fc4764c4995ae) (w 0x30f609f8c3d1897 0x31360c081770265 0x313e24183cb0805 0x4ca628c26f0435)) (q (w 0x2fc0a24c538096 0x155456b417b82f6 0xcac299871e98ab 0x315662a88ea8a67) (w 0x30f409f8c3b11da 0x2d5e2b28b569877 0x30f64c586891345 0x20641ac8c5786ae)))) (q (q (q (w 0x132a62cc89310b2 0xec434481c7152e 0x10f45df4c5b94a6 0x2ff45918a1f0ef2) (w 0x1ac460f89048ef3 0x24244d188fb1316 0x206451a868918b6 0x2efe34d889310b2)) (q (w 0x173c2688bbd0255 0x10f4220829d0d66 0x2400686850cf6 0xe9c4d187990ff2) (w 0x15944c58b23011a 0x23fc2cb8bbe8257 0x3164502871d0e3e 0x1c3c5fe833d067e))) (q (q (w 0x2efe48185650e26 0x1aac62cc705120d 0x2efc46f4c5b8e36 0x6c00c87ea977f) (w 0x1c4a62ec895002e 0x3ec27f4c5f867a 0xadc1aa85dc98c3 0x23fc2868bc711ee)) (q (w 0x1c422eec5890b22 0x319619e8c638d16 0xc0447b4c679346 0x240c2ee8aeb18d3) (w 0x17764648bbf11fa 0x224c42c881918ad 0x23ea62bc5950b2e 0x241410d8aff0096))))) (q (q (q (q (w 0x31ae13886b104f6 0xcfc62b871d187a 0x2064389870f067a 0x162446f889310b2) (w 0x164447f85950b2e 0x315e633898a987b 0x224c42c881906ae 0xcb415f814498cf)) (q (w 0xcf438882510652 0x31ac4c587731346 0x15a42b58c670e3a 0x16542c888ff187a) (w 0x216440c85890b2e 0x30f646f85311126 0x2ff419e843d0f0d 0xd64389870f0b8e))) (q (q (w 0x315a635c71f06ae 0xd5c635856918b6 0x30f438f8b1306b2 0x216440c89030bba) (w 0x4fc5df88fd1126 0xc0c47b45dd9876 0x2e9615b8ba4977f 0x100a61ec68b1075)) (q (w 0x2efa62bc5c308d2 0xd5c4c54c5b86aa 0x1a9414b4c6d86b2 0x31be0bd8b38852f) (w 0xcf438882510651 0x1c4c19f8c6a98e3 0x155444988591032 0x31ce48189010b1a)))) (q (q (q (w 0x31ca63ac3011191 0x4fe09f8c3b0bba 0x8522eec30111b9 0x30ee4438215839e) (w 0x31ce05580a70b9d 0x122263bc0d314c9 0x1eac5f689db110e 0x31e638f835706b2)) (q (w 0xe9c01d80390261 0x1eac4ed82d1038a 0x299263dc0e10562 0xce45454c7d8562) (w 0x304c4a94a8b8562 0x31ea63fc8f51827 0xd5c1ac8c7317fa 0x177263dc9530e3e))) (q (q (w 0xd5448f4c7f98fe 0x85662182149903 0x31cc29882b11902 0xba405b8a649887) (w 0x24441aa8993170a 0xac462188a310d2 0x310e2c885950b2e 0x310a639c22f0661)) (q (w 0x6bc60c4c439826 0x38453c898b05a2 0x30045c28b2116da 0x239c47083551326) (w 0x310c447881510aa 0xac42cb85950b22 0x225c63d8c789887 0x310c57588e11222)))))) (q (q (q (q (q (w 0x221c6364c4398fe 0x1eac4ed8b811876 0x227a61dc5950a62 0x145c63cc3c50806) (w 0x229c08a84ff0a0a 0x162461d80a51116 0x31b261dc5bf0b22 0x2e0410a835510ba)) (q (w 0x165415887ab13b6 0x293c63c8504842b 0x2c8407d81eb1166 0x222c453835505d2) (w 0x30ec10a80a5112e 0x16442c485310562 0x268a10ac9530b7e 0x1c6463686cd0886))) (q (q (w 0x85660982149877 0x93c13b8b811315 0x23d25c0c3310656 0xc044284215842a) (w 0x276c5c4848910ba 0xd5c1ac8aeb0f56 0x26ec37c44898e3e 0x12262b3848893b7)) (q (w 0x254a63dc33916cd 0x10fc56244898912 0x23d4609848898ff 0x1e0038c43042a) (w 0x31b461d843b1345 0x36c0bf8458842b 0xac4167832b0652 0x1e003897488b3)))) (q (q (q (w 0x31ea244c1cf140d 0x31dc26e4c138562 0x310e0f58b209877 0xfc01c8b9110c9) (w 0x1b4412b829a9723 0x25aa63dc48f0d9a 0x163400384c116d2 0x320e28484fe96d3)) (q (w 0x3da642cc571735 0x2742643c16b019a 0x1be427785f30c2a 0xd6438d82b1096a) (w 0x13ba30acb890e3e 0x1ccc25b86f9072a 0x73c10c49d181fe 0x322e01c803d1913))) (q (q (w 0x315a646c2090c69 0x10ec2e44c8f8096 0x1aac2444c918b9a 0x221c244c7051306) (w 0x25f2649c8471186 0x324c38d4c9597b2 0x1eac5b4871f06b2 0xff2649c8f51516)) (q (w 0x14244a1804b18ae 0x73c32f832117aa 0x1c6c38f83590562 0x1eac42388c3110e) (w 0xd5c1ac8c951516 0x211c46188870e3e 0x16cc4b58a8b0f56 0x23d45b480071926))))) (q (q (q (q (w 0x221c1ac848887fb 0x1c6c54588471186 0x122647a87ab0e3e 0x1c7c0258bbb1909) (w 0x2bfc64a45b38e36 0x16cc4a1861512c2 0x2a2c1fe848912d6 0xd5c1ac80070f56)) (q (w 0x230c4438b690e3e 0x247c2ee88f5108e 0x150a003cb6915d6 0x43a1fec53d086a) (w 0x12c52d813301aa 0x1e0038974821f 0x2dcc6024489907e 0x170438f8a090b2e))) (q (q (w 0x215440a888f0a62 0x1226003848918aa 0xcec244865f11d9 0x1ccc6364007800e) (w 0xe7420383bc8913 0x170634f8bd68b67 0x30c230ac19d0f0d 0x14544c84b699516)) (q (w 0x2f5e1ca83d697ab 0x27ba602c4ad09dd 0x2ac2434c318676 0xa6434386ce890f) (w 0x321625b84ee98ab 0x1b4a649c54f15ad 0x6ec32e4c958536 0x19765b4898a8377)))) (q (q (q (w 0x321264bc0d309c1 0x1d243a74c99878e 0x268c0e68b3a9937 0x111c1de4c9d8f72) (w 0x79430e4c9f873e 0x1c4854ca18bf6 0x162426a88fe9947 0x2f1226ac71f140a)) (q (w 0xd546344ca58a2e 0x2fc5c084cc98d3 0xba45c284b3016e 0x4a410d4b81856e) (w 0x18b447f81e109ea 0x1a6c50c84691442 0x1acc33e8710994f 0x1d0c5cd87fb067a))) (q (q (w 0x2682654c35706b2 0x13d4094821904a6 0x288431688ff03c2 0x32a450c8469194e) (w 0xd5c36589050c72 0x2c4c63585690d36 0x268640c889310b2 0x26843578c651735)) (q (w 0x20645898c6b0ad2 0x240c63a889310b2 0x268647d835511ee 0x1c6a653cc65143d) (w 0x319a4d0c8df1342 0x2edc38d8359191e 0x2c4c5db8ca71626 0x206448188df1342))))))) (q (q (q (q (q (q (w 0xd5c1ac889310b2 0x141408d87ea9343 0x18e41f1898f154e 0x300c27e498f912a) (w 0x317c1d34c038a12 0x328460188fd0aca 0x216440c898f120a 0x1c42601c8df1126)) (q (w 0xa7412b8c5f867a 0x4c405e86f898cf 0x14145de80fb057e 0x12c30d83c50792) (w 0x319c5d8821b0bde 0x232460188fb0096 0x23fc3cc89df18d2 0x164438c8b230eb6))) (q (q (w 0x23dc4d085890b2a 0x237c1ac835506ae 0x224c42c88191206 0x300e38f89a18d96) (w 0xa9c1b3823b0525 0x4743f58c5d0406 0x13fc1ed83df0236 0x1de2101c50909fa)) (q (w 0x1c3c19e833f0256 0x80c47e85650e26 0x241435386b1120e 0x216440c88df131e) (w 0x23f2095c69b1126 0x232448283a715fe 0x135463881eb03c6 0x23dc15b8b2116da)))) (q (q (q (w 0x240c46f871d0256 0x4ae44988591032 0x1e644ef8c671761 0x86a101cb230eb6) (w 0x12c101827104f6 0xb74449885918ea 0x16fc303870e8407 0x86c30c84010806)) (q (w 0x1de21d3c04b14be 0x1c4c387833d067e 0x23245e388fd0aca 0x2c8c3cc8c67074e) (w 0x216440c82030d62 0x16542cb85891126 0x1cca101c59111fe 0x12c07e8401074a))) (q (q (w 0x2e0428688fc874f 0x14141e283a71192 0x3ec0f1898b09fe 0xadc1748b2116da) (w 0x23ec38e820311ee 0x16542c888ff0256 0x268460185890b2e 0x237c09f872d0d96)) (q (w 0x224c42c88191206 0x1c7a095cca3000e 0x1a1c388420398b6 0x29fa26ac33d074f) (w 0x4aa30ccb13176e 0x1852101c0070406 0x2b245db85cd0ad6 0xcfc3894615891e))))) (q (q (q (q (w 0x1c3a4d0c56b131f 0x29fc5c0c5690d0a 0x2f1e59184d51342 0x224c42c881906ae) (w 0x1c72601c5950b2e 0x1a7c62c4c5b8d4a 0x16344808c030e3a 0x1c48189090406)) (q (w 0x1bcc27742039946 0x1c9c1014c038c36 0x26ea095c13f0256 0x1a04168860b01aa) (w 0x80e5b4813f839e 0x211c46188870562 0x247c3518c6d0bba 0xd5444388c3130e))) (q (q (w 0x264262cc71f0e36 0x167c4b089918a1e 0x4fc5cd4c678b12 0xac4633813f98da) (w 0x1eac42388c3110e 0x119c5164c679516 0x2a2c633897d027e 0x211c46188870562)) (q (w 0x177448f413f8f56 0x4fc634c35518cf 0x1684101898a827f 0x211c46188870562) (w 0x2bfc53389528407 0x1624158820312c2 0x1664382896a8407 0x2c8448f4ca39306)))) (q (q (q (w 0x18d428181e1022a 0x149c651896107c6 0x1a944be820311ba 0x1c7434d869f0d42) (w 0x16244c3813f1412 0x86209fc12b18b2 0x13ac0e286f90372 0x4cc087840313a2)) (q (w 0x2a2c5b481a30916 0x1dfc2ee82b10096 0x1a8c3a8898b0ede 0x1c6c1ac8357123e) (w 0x221c2de871f15d6 0x250c4c388471186 0x6e62208be4821f 0x1c645cd848b0d9a))) (q (q (w 0x13b627681328407 0x1dfc5b481a30916 0x1c7435287511316 0x1eac2d0859f0406) (w 0x100a3b7ca8b0096 0x19724e8c5c308ce 0x100c099848b02f2 0x13f427f83c501f6)) (q (w 0x197602585890a0e 0x1d445b4c77f0345 0x254c0708a5b02f2 0x80c38e86a50cba) (w 0x2a2c3b7896113a2 0x230c44385bd0096 0x1c72101c7ab108e 0x16644b58c690b82)))))) (q (q (q (q (q (w 0x2fc63945c1930e 0x1a7c0468b850f2e 0x78c504818304f6 0xd541748b211326) (w 0x23742e08301123e 0x250c3d5810f0406 0xac444388c3130e 0xeb42ac84ca821f)) (q (w 0x4ac09f810e8407 0xecc3408ac4821f 0x156603587d8827f 0x9b610c826d0539) (w 0x10e45cd45c1843a 0x1dbe3a2804e8cbb 0x13ca62cc69f0e39 0x17aa639c03f0076))) (q (q (w 0x17b2651c0af0166 0x328c05780b315aa 0x328e0e78c0895ab 0x316a653c3b10f05) (w 0x2a43684ca986ae 0x16ac5f54cab8156 0x1f4c2484cad8b5a 0x43e08788f4995f)) (q (w 0x1c6c55286a112ed 0x32ce0e78af09963 0x12323b0c7610b45 0x5840d14cb581c2) (w 0x32e62bb84dc996f 0x16ca65dc9db1315 0x32f659384df0b02 0x239a65fc04b1841)))) (q (q (q (w 0x6b42f34cc1895a 0x157c2b08b9a9987 0x15bc2b68b9a998b 0x332641f810e998f) (w 0x332e19486590e39 0x23ca666c7290bc5 0x9341174ccf9862 0x33246674cd18362)) (q (w 0x15dc4b5410f821e 0x26b64d684da999f 0xa7410b4cd38de6 0x1e6c66bc1f719ab) (w 0x1be44dd85f50f16 0x2f643658ccf19a6 0x31f406980d50596 0xd541ac82b112a6))) (q (q (w 0x2f6619b833906ae 0x34c16589ad12a5 0x14fc379854f18fa 0x1c6c19084650a86) (w 0x19a4221853e935b 0x6f45de86b30836 0x12f425d8733038a 0x1d0c3fd83fd0de6)) (q (w 0x2f644d68c6d1736 0xd5c1ac86cb0562 0xc7c19083370672 0x221c4ec8c690e36) (w 0xaa437643218562 0x4ac190865e8837 0x2b4a190c8c3021e 0x25ac2cd8c6d1376))))) (q (q (q (q (w 0xac416880d31972 0xb446048c6701aa 0xac444389d9039e 0x2bfc4b049ad86aa) (w 0xc844d6895297b3 0x32c07b43218256 0x31a6257853c935b 0x1e6c2fa85ef19ad)) (q (w 0x55439a86f90f16 0x27641688c8b01b6 0xcdc39ac2b1039e 0x197c1ab83550d96) (w 0x333e25085ec98fb 0xc860878c7d0641 0x197263ec4b51731 0x197620184010b86))) (q (q (w 0x277c3cf829d1761 0xf3c1e5875b011a 0x250c4b0804b0cba 0xd541ac85190a0e) (w 0x211c461888706ae 0x197439a89528cbb 0x1b2c63387ab1516 0x1c6a32ec35706aa)) (q (w 0x101444f47358b36 0xc82633c0ab014a 0xc86087812b0cba 0x1d3232ec3a109b1) (w 0x138a669c50108f2 0xc82271c031006a 0x1ad43164321907e 0x33662cd8a2e99af)))) (q (q (q (w 0x12261e383cb0911 0x336e00c801b0085 0x337625b83c709e5 0x337e174827905d5) (w 0x119c670c1851315 0x33960c6811e99c7 0x2892673c1010f79 0xfcc3044ce984f2)) (q (w 0x1a842f7867f0d9a 0x33ae4d18ce287e7 0x1242676c50b09f9 0xe2421c83d50b22) (w 0x1f4c3e3860908ce 0x32ac3668b230e86 0x33a40c285ef0cfe 0x119c1f9803f0e3a))) (q (q (w 0x33aa1f9c6a10e36 0xfcc30d4ce9807e 0x1be21f9c5ef0d42 0x318a675c5f50566) (w 0x7244cc4c638682 0x166c21b8baa9333 0x14f42a083990cb6 0x5c3ff43998df2)) (q (w 0xed232dc8b10032 0x1bd416647ff8866 0x1f52677c60b1757 0x182264ec491193a) (w 0x6d41164cf18cba 0x163c5444cf384e6 0xfbe1ce83ee8b1f 0x263267ac0e1099d)))))))) (q (q (q (q (q (q (q (w 0x105a67bc3d107a6 0x1cc34b4cf98c86 0x744551469780ea 0x33ee28384dc9547) (w 0x8a67ec4ad1575 0xeac4cd4cff8cfe 0x340e0718d018766 0x341630f81031779)) (q (w 0x1792683c3f30fb9 0x133a37ec5e90dfa 0x17d44ce4d098de6 0x1af41054d0b8be6) (w 0x132a686c62b0c62 0x307a300c6f90c02 0x13241684d0f8d6a 0x344e30284ce9a23))) (q (q (w 0xb440e48be10df2 0x1f8463180e114fe 0x4418583150fd6 0x201c00a8013004a) (w 0x18043874d15901a 0x159458f88169a2f 0x5400980110a9e 0xd6c6748a2a9a33)) (q (w 0x1ad438e871b0fba 0x4c01280110d36 0x1c7268dc80d002a 0x262c68ec35b16da) (w 0x1c42690c9a31a3f 0x33a42794d238676 0x41455d82e919be 0x34964068025095a)))) (q (q (q (w 0x262a693c59f1405 0x165438d4d2986ba 0x58c5574d2b8d46 0x10ec5584d2d82ce) (w 0x149c09c4d2f8872 0x34c6018802f035a 0xd1259fc359167d 0x28d2699c7410f4e)) (q (w 0x153c58f4d358aca 0x446138ad7102e 0x13c258fc0150026 0x164c6174c278212) (w 0x34de1c58420985f 0x2c8a69cc36f05b5 0xb9c2b48a7f04e6 0x31c41948b4d1412))) (q (q (w 0xb6c19a87131342 0x201c01880250066 0x207c1aa82b7101a 0x2c7c3f542739046) (w 0x4c008883704e6 0x3112139c823002a 0x14cc609844308b2 0x31c438e8aeb1412)) (q (w 0x201c012871115ae 0xcec1aa82b7101a 0x138e27188168fd7 0x8ba3f5c5bd0fd5) (w 0x1c4419481e31996 0xb6c18583350fb6 0x5400980110066 0xadc1aa8c710062))))) (q (q (q (q (w 0x2db40c1808d0f2e 0x2bac50482e905ce 0xadc40688070e3a 0x207c3f5881b06aa) (w 0x26aa139c82304e6 0x20023f5c355056e 0x208e00a80130022 0x1d043d3427384e6)) (q (w 0x9d41184b1f868e 0x26740f781bd05ce 0x2f4165860d074a 0x1d741578807004a) (w 0x337c6944d3b8bde 0xf244ce80c305d2 0x20344038025079a 0xb440e4860707f6))) (q (q (w 0x1f742f786f91a76 0x1bb437484810c76 0x29fc4d187fd1a36 0xd0c33786890cea) (w 0x44389870f18c6 0x203400a8013004a 0x28d40114d1b855e 0x34a600a80130022)) (q (w 0x2ff41a086891a41 0x1c4c3878b73169a 0xabc4068807004a 0xa3c314820c9a43) (w 0x128c1128b3d0822 0x1cac68d87f70c8e 0x34a41558d21106e 0x5400980110066)))) (q (q (q (w 0xc7440f8035005e 0x105a106c82304e6 0xd401784a30a1e 0x205c28484da9a37) (w 0x20cc68d88370aca 0x7843f082eb020a 0xaac3238225062a 0x5400980110066)) (q (w 0xabc01a8031005e 0x346441b4d1b8a9e 0x15bc1a08d249a33 0x20bc4158a6f0ada) (w 0x149c28785190fc2 0xabc00a80130022 0x12b426d88169a43 0xc400a80130022))) (q (q (w 0x34c44094d25806a 0x349427980fb020a 0x20cc1f18d069a4b 0x4420983c51a4a) (w 0xd401780150026 0x34943208d069a4b 0x346c0118d191a42 0x153c00a80130022)) (q (w 0x121424587869a0f 0x1c74366818506b6 0x203440380250e36 0xd7408082e8890b) (w 0x1e6421d8c949a37 0x2db44c58b231346 0x19fc63184850d46 0x2dac4068807004a)))))) (q (q (q (q (q (w 0xe9a242c2af1a36 0x2f8426743a78682 0xb441d88a7f0392 0x201c012856d01c2) (w 0x2dac63184e3101a 0x4c00883150fc2 0x209c2a782af002a 0x1c6430d44e39a0e)) (q (w 0x1f742f783cf166a 0x78415582250c76 0x121417582e91086 0x147441787e1020a) (w 0x4c00880330a0e 0x83c157802f002a 0x3452017cd07104e 0xbc415856d0ade))) (q (q (w 0x208c40f84e3055e 0x354064402f841a 0x33ac2f9899d01fa 0xabc40380250df2) (w 0x8340178d18890b 0x1c1c3fe402f9046 0x1c345f885f1041b 0xb3400a80130022)) (q (w 0x136a271c1cf055e 0x2f41cc87cd0aee 0x4440b80e70a3a 0xc400a8013004a) (w 0xd6409880d006a 0xd41ccc1550c01 0x2dc66f8778806b 0xd441b839901ce)))) (q (q (q (w 0x1d3c3b382d1100e 0xd0c406870f0d12 0x318c01282af059a 0xe6605c8142806b) (w 0xc743b884e3006a 0xabc166834305a2 0x10fc3874035839e 0x18063448ac509c7)) (q (w 0xd7417481830e3d 0x297c5af829c8ef3 0x183433f838d076a 0x50c24286f317e2) (w 0x1de401a80e101aa 0x1d3c3cd87710f76 0xd0c30089a314fe 0x9463182d1059a))) (q (q (w 0x73c157831d101a 0x12162328542806b 0x4c00880351001 0x170c2484035802a) (w 0x20ae3558b22904f 0x4401780350fb5 0x9cc40f80150026 0xd61058634805f)) (q (w 0xb6a40fc69f1369 0xcc017881b0692 0x299a017c2730062 0xa5453a4031855e) (w 0x7ac51b40338336 0x20be2c58aba84e7 0x20de38f8a090ec1 0x13ba421c5f30e6d))))) (q (q (q (q (w 0x30d253ac59f0796 0x277c0fa4b5f8396 0x341e233861a986b 0x133268ac50d09bd) (w 0x1c4a68cc4af0ab6 0x66c53e4d218ab6 0xec46848a6c94fb 0xe8e1d1899a9a13)) (q (w 0x34962e7845d0925 0x1be2694c45b0929 0x1c7a698c2bb0966 0x2ac20bbc17702f2) (w 0x166438f4d3b8aca 0x34fe1e484009a7b 0x12526a0c7450099 0x126c3734d438b86))) (q (q (w 0x351e2cc84f09a8b 0x35261d285f30c19 0x352e24082950dd5 0x270a6a6c6a70e39) (w 0x353e0e78a650dea 0x8a6a3c4b51a8d 0x37416a4d5187e6 0x8343e74d538686)) (q (w 0x4c008883f0cea 0x167438f420d802a 0x34fe0258d3e9aab 0x32fa6abc6a10da1) (w 0x16645394d59879e 0x14126aec4b51ab7 0x162c2774d5f87da 0x1494381458b896a)))) (q (q (q (w 0x182c10688229ac3 0xbfc3ed81cf0dea 0x540098011005e 0x17cc300899a9ac7) (w 0x94106860b0bea 0x1f6c0e7880d100e 0x4c008802f05fe 0x37406a8823002a)) (q (w 0x1f6c0e78d6305a2 0x4c008802f05fe 0x18ec5114025802a 0x1f6e2cc8aa4841b) (w 0x4c0088c631001 0x1002008c025002a 0x4e0258be51a52 0xbdc40d40158faa))) (q (q (w 0x204a008c02f0022 0x4601780110602 0x2e2a012c0e11a9d 0x190c6b0402f8a4a) (w 0x2036082812e900f 0x204e0e482b305a1 0x206e0e681c71335 0x4ba411c69b0c69)) (q (w 0x187253ec4f114fa 0x301c30e4b8b8d62 0x16842784d6183d2 0x18e42084d638206) (w 0x10941cd4d658946 0x109635a862e8737 0x26661d983ab1331 0x359e19881b503e9))))))) (q (q (q (q (q (q (w 0xc4e16d831303b1 0xb32670c45d19c1 0x16345754d69855e 0x35b62cc871a9ad7) (w 0xef20b6c16d029d 0x15945b24d6f88a6 0x1c3c5b9838d0ad2 0x4403c4b658df2)) (q (w 0x2dd60088b7480f3 0x11a429c01110a5 0x444df40478022 0x1160088044937f) (w 0x10a04cc0110131 0x4404a40438022 0x16e600885b8812b 0x2faa04bc011012d))) (q (q (w 0x445ff4beb8022 0x336e0088cda97ff 0x3212008c0111959 0x310c4924c858712) (w 0x5c3f04cad92b2 0x1f8644680190036 0x264c173869b1485 0x180c5d54a4386aa)) (q (w 0xb401586109ae3 0x128c39585ec9ae7 0x35de2bb8cfa9aeb 0x6400b801b1009) (w 0x57c3c34d799132 0x2edc2e385c90906 0xd7c3af8a7e8907 0x1cfa3afc33b0682)))) (q (q (q (w 0x7fc316473f8d12 0x128c28c85e29af7 0x5f40ad8b789afb 0x11fa5bcc5430a76) (w 0x53a6bfc6bb0b56 0x1534384818702d2 0x2e5625d8b9482d3 0x1b1a6c0c50b09b1)) (q (w 0x360e148836d013a 0xb246c2c6030df1 0x12dc25c8d049b0f 0x13bc27a86af0de6) (w 0xcfc53f4d059806 0x362638787130d0a 0xf5a62dc26f18b5 0x164438d84ef08d2))) (q (q (w 0x13bc2348a689b17 0x164460884ad0302 0x2ebc4964d8d84fa 0x1bdc4244d8f921a) (w 0x198e33886629093 0x7ca6c8c2ab0dd1 0x22f26c9c08d0f1e 0x365639588c507e6)) (q (w 0xfbe20a83ef082d 0x365e30686f505a1 0x1e1a6ccc0f309b9 0x1a2c34486b1185e) (w 0x1c3c3978c29140a 0x2134051880b1626 0x2a642654d9b8b22 0x12b42778ae70742))))) (q (q (q (q (w 0x124c2e64a99914a 0x262c0c08177166a 0x1ac403589a30fb2 0x2c4c3448c29140a) (w 0x96c462872f07e6 0x28c40586090c1a 0x2a6432e85ef109a 0x365456a4a999162)) (q (w 0x73c18a889095cf 0x16445738a989b2b 0x231254ccae71162 0x2b9c2a788b11b36) (w 0x17944584a999532 0x2cc05785890b22 0x31746ca82d095cf 0x24c09c80d301e6))) (q (q (w 0x2bc0568091011e 0x22f4351898a9b2b 0x19bc0e386eb0e66 0x80444886090c1a) (w 0x2234544889905ea 0xd4c13e81811b2a 0x3ec38d871f0d36 0x1bcc37b84b9096e)) (q (w 0xe841e084ef09ea 0x105420b83c5073a 0x2b4051880b00e2 0x22d442680b30162) (w 0x365654c806d15ce 0x1a9435181c71319 0x1bcc25b871b0c1a 0x366e42680a31016)))) (q (q (q (w 0x26ec304867f1189 0x202c35286a31316 0xe8438d884d0146 0x291a6cec639117a) (w 0x36742074a478c4e 0x40c07f8899148e 0x2b9c05980ad020a 0x367607d88b500da)) (q (w 0xe846cfc1cf1b2d 0x291c17d840f18ba 0x2cc048808f0126 0x4e406986411122) (w 0x3172523c0ad015e 0x133c45280f31b3e 0x24404780931b36 0x204c3994d9b81a6))) (q (q (w 0x1a8c079898b18ba 0x12b438d88a50d4a 0x321420783c509de 0x4240838d9b0742) (w 0x4e40698a471132 0x202c0498d9d111a 0x2b40518091011e 0x2b9c42680b3015e)) (q (w 0x22f4320889100da 0x365407d88b50c72 0x71c3994a479532 0xf5c1d087c30c1a) (w 0x12e425b86a3081e 0x13c438d83c50de6 0x224445e8a4709ea 0x2b9c6ca86410c72)))))) (q (q (q (w 0x2b440583f100da 0x2a6445a884d0166 0x71c2448b0e948f 0x28c40583a10c1a) (w 0x1c7c26c88a1109a 0x2c42244c06d15ce 0x229424488910c76 0x2fbc37984b9115a)) (q (w 0x1c6c27a84f11a8e 0x23c049806d15ce 0x291c54c88b50122 0x22c42c88ac88913) (w 0x2c462a785850aee 0x13d41e289a70e35 0x122454c88b515ce 0x1c3c33786ea990b))) (q (w 0x22f42c8871b0d36 0x15dc58888b1118a 0x2c4642854f0b0a 0x122452388a10166) (w 0x13c40368ae68913 0x122624488a5095a 0x133c06980e115f9 0x2bf605780ad095a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,123156577083445),(7,15089733908562725355524),(8,68010305569549354142023824),(9,831929559864841930209755471897),(10,970578844264804520998457384985),(11,927837191354343568),(12,927837191689978000),(13,927848737300267152),(17,1080970574069645424),(18,382846104058011673),(23,1153058409308496073),(24,382836208453361689),(25,1152956143317164065),(26,71939609554645283163668642),(27,106663500726279),(32,106663500726409),(33,106663500767378),(34,106663836401810),(35,109414427410578),(38,145138219417609),(39,145140366901257),(40,145140367032329),(42,92369178460297),(43,109961364504713),(44,13423149193),(48,1677910021),(53,15089778950057228369924),(54,1810577),(60,112161730035856),(70,14942214005766452543494),(74,106663500832914),(75,106664373272722),(76,113812473921682),(80,106663500726277),(108,16118613646840965749856204609550336004),(114,10182836931263069331474),(115,10182981046451145187346),(116,10182981059645553156114),(117,10182981059645553180693),(123,810733705035423890),(124,954848893111279762),(133,84023812842954239150112792),(134,10256777031044749778962),(135,1080962877890191413),(143,819742003801809042),(144,963857191877664914),(149,123157383282747),(159,508953492304863273),(160,123875410563966681466545386598760192196612),(170,46734814511125),(180,8191345281055142977682),(182,851282594758877330),(187,270367),(189,1270064574820999191),(197,9445737372922416595103),(208,1297054836638056472),(209,1297089471455674396),(220,4021750538374968844313),(221,10994750414719189090347),(233,10773132750418941878306),(236,94569275629730),(237,98967322140834),(238,98967590576290),(239,98967590600869),(249,10846928735012546469922),(250,10847144907794660253730),(251,10847144912193109418018),(257,409874300838453321),(258,1071983718196175011),(261,819750800968704162),(262,1085498367583641769),(266,153823416317171362189928496922863763243012),(282,116560783286356),(288,837765199746654375),(304,20771439046553802663298130937492062212),(310,91882494582084901965955080),(313,3800421122591875735577),(331,62127776063529),(333,1369121227842879528),(334,1369155862660497452),(335,1369155862660481064),(342,1080961229026328744),(352,122103647846613067556470802),(363,128657424261157),(393,9187325324954648723604),(400,6641584505911412957225),(446,14228742341),(455,45084607799346),(460,10404224882845128286229),(461,54832805004209218390840193327301165123),(465,115708633899865784369771796588578694283268),(467,68727060471853),(474,11953868503918762827842),(478,112163609419970),(479,116561655931074),(480,116561924366530),(481,116561924391109),(490,12027664488512367419458),(491,12027736546106405347394),(492,12027736550504854511682),(501,963883583378350274),(502,1035941177416278210),(503,574473699433001613256558190728),(505,8389533799),(506,508966138030923824),(510,423388398255448090),(525,9445818464107209818285),(530,8892389116999288537254),(551,508967238280912973),(556,1237820680773418691505349101235053078585147398),(560,252562438029986288850331385860),(569,9445818463007429746864),(577,1393928620086824383383787193400215114419847172),(578,4095600572761775923226),(579,2292152470062705267505270049783812),(580,118756987297814),(582,46734747705364),(584,12396644407632502292552),(585,12396716465226540220488),(586,12396716473473078771788),(591,128656686538949),(594,1008921229322191048),(595,1080978823360118984),(596,1080987069898670284),(597,1080987069898653896),(607,120895902762751938202714130),(611,382851601616224292),(618,68727060521005),(625,68726725124165),(630,28715198309644372872994824),(665,3431504259364954791986),(684,12433447803443052937220),(706,14832844945),(709,53332421566534),(711,3579060206902641614873),(729,128106796474565),(730,131957099831405),(732,8265145765399547363474),(736,11216124824165680447496),(737,663631),(738,121510263562434),(750,12281937944),(768,68724644552745),(778,1393950398656808399067026775367510177429372932),(780,960679252996409779283183140868),(793,5192910944804581875748044407439560),(813,8265069193209423577184),(814,120960776314949),(815,32989308690473),(816,90069069184355891866329122),(817,508967238213845066),(821,817073675336435017756311044138),(841,16108069098),(842,7382818854),(843,15906717853),(846,62129588420676),(894,75264229467180991491211424),(906,1564782),(919,7382769751),(920,117571246064808974679588868),(921,14499438098204019703812),(922,7382720591),(923,14647012050793696116740),(924,761188055309926422),(925,14794586003383372529668),(926,14942159955973048942596),(927,68726054035529),(928,14794631044877875544068),(929,15089787958356128956422),(932,3252489),(933,1071983719337287846),(934,1035941177416278213),(935,14610163604140780027908),(936,14794640053176776130566),(937,14942204997467551956996),(938,117571356758811707972272146),(939,495452589698654230),(940,69823657405494696363671704),(941,14610172612439680614406),(942,3186987),(943,170153812404372038469782069836555776819204),(944,1947346557762028715567063146561542),(946,3219733),(947,3252501),(950,3252503),(951,213310087823369),(952,3186971),(953,3219739),(956,3691397151),(961,7584178244),(962,3252517),(963,1582216129875072045039775274549252),(964,9150593986187843141801),(966,34088551882774),(968,3219755),(969,3219787),(976,3219805),(978,3219773),(981,32439150157865),(984,193137688850243785514731831302),(986,106663500726289),(988,3219781),(989,3252549),(990,2089281327771555914135819929124868),(992,3187015),(994,3252551),(996,3187019),(997,3318091),(998,981891382267494490),(999,873800593164091450),(1005,62129588363351),(1006,1035934577795940454),(1008,927837191354384408),(1012,12214247429),(1013,47832715681817),(1017,3187055),(1019,900826588974825544),(1022,1053948976305422442),(1023,11953868503369007013954),(1024,106663500726396),(1026,873798394140835894),(1027,1153058409979584713),(1030,391843406298685460),(1031,815231252985749527),(1033,3557056532),(1035,954869784503271508),(1037,1541626550355567458638367574507524),(1039,7584178218),(1041,127006881923183),(1042,188421),(1043,1513262256791060552),(1045,117572131616617501670113286),(1046,14361993221),(1047,3579078225700002914329),(1049,963876983758012502),(1051,237711691546853571082783424518),(1053,59380540481577),(1055,68723436593193),(1057,14647160669581399343108),(1060,391858802078965798),(1063,463918594066366505),(1065,1071983717927633042),(1067,923340188796805266),(1069,118761551593629),(1071,8043600154838470156311),(1073,65289853509024612403929224),(1075,65289853509026811628535944),(1077,1004420374849577106),(1079,7248633924),(1081,68726658187332),(1083,1053968765031374916),(1085,1080992565643952182),(1087,1080992565643952187),(1089,8634085152667758051421),(1092,7181492262),(1110,981897980142665818),(1120,141302344851576),(1221,14462598659850004201478),(1222,1582191371073917402547305542893572),(1223,68725651234845),(1224,1040455223880638665),(1225,7382458423),(1226,12433456811741953523718),(1227,508966138702209097),(1228,1724175668055445663579429754945540),(1229,1541626551262151142884897198227460),(1230,14351864145614343290884),(1231,204805),(1232,68725986779165),(1233,14499483139698522718212),(1234,9731678315),(1235,127558852591727),(1236,463904850171019305),(1237,391847256133091353),(1238,810733705035440277),(1239,60480320782378),(1240,68726859587658),(1241,1035950524204638402),(1242,62129789820970),(1243,2711877),(1244,1121518367436087446),(1245,1769969080590188548),(1246,53882177364018),(1247,972895730032459922),(1248,7248601124),(1249,53881774612516),(1250,68723436593188),(1251,5302198277),(1252,1121528813870391512),(1253,968391031363518614),(1254,6107602949),(1255,58830784970802),(1256,52232104517640),(1257,1044962121573015718),(1258,5570592804),(1259,1040449725718405270),(1260,3557179397),(1261,14499510164594150653956),(1262,5839142991),(1263,3252519),(1264,6912770084),(1265,843781),(1266,495452590436900937),(1267,68725987041340),(1268,7584145470),(1269,1826878),(1270,986406529182982294),(1271,8389533756),(1272,118761684983831),(1273,6510305342),(1274,136904768757976),(1275,136904768757975),(1276,495452590436966473),(1277,990910679573176515),(1278,391859901389250585),(1279,5839167493),(1280,130857454854183),(1281,7584071759),(1282,6510272574),(1283,18445208852475244106111465812607942660),(1284,647230),(1285,1085495069049020623),(1286,990910679573176521),(1287,8523395679932774949014),(1288,1153058409979510985),(1289,1013430327178879126),(1290,1826926),(1291,128651249950725),(1292,6510207008),(1293,136905372786904),(1294,53332152901687),(1295,170157301891495157497078416101100096634884),(1296,1071984270166909129),(1297,1071984270166646953),(1298,7584145446),(1299,6912786470),(1300,56630687899686),(1301,7382818886),(1302,7584145478),(1303,6912983119),(1304,7584145502),(1305,30240126828564),(1306,8389533788),(1307,391843407708078105),(1308,1085498367583789254),(1309,46733808001044),(1310,1884165),(1311,508960090515644448),(1312,4611965274043435073562),(1313,1040440369533607986),(1314,1564766),(1315,118760745869399),(1316,8302007728900203421846),(1317,9445818463007429755055),(1318,1957982),(1319,1040449724912705686),(1320,968391031161823382),(1321,50583239729188),(1322,1071984270166843593),(1323,77379554490082916455153817),(1324,1153024870512320663),(1325,328785314934104084),(1326,131403384914083),(1327,328789163828871193),(1328,1085495069048692899),(1329,1053942376752324662),(1330,29140413915156),(1331,382835108740407321),(1332,2271904730338006148787891343589382),(1333,9445818460252811534445),(1334,59380205264969),(1335,382838957232504857),(1336,8389484636),(1337,463922444504809545),(1338,47834259382345),(1339,53881573171255),(1340,414377900465627161),(1341,414379000178581529),(1342,5192853998051100365851717953306644),(1343,14315015698961427202052),(1344,1071983719337238697),(1345,359033744110604699735278428183),(1346,391858252256043033),(1347,11342585910),(1348,423386198426705945),(1349,32439150026777),(1350,359028303870629451561504546837),(1351,508967238280945737),(1352,8389484604),(1353,68726725288021),(1354,7181344845),(1355,1724210337328127398455371941068804),(1356,118756987428951),(1357,12147892278),(1358,463924642386993193),(1359,62129588412503),(1360,58830785101894),(1361,59380808982573),(1362,7584178270),(1363,1044962120432017571),(1364,1071983718196240547),(1365,53881908928562),(1366,436900846270406681),(1367,50583374045204),(1368,50583374045252),(1369,9445746397715199426653),(1370,68726658187300),(1371,8892393620597372223599),(1372,50583239802953),(1373,423386199232012313),(1374,900799646241824850),(1375,32988905938964),(1376,463922444504834121),(1377,60480052191267),(1378,59378191736873),(1379,32988906012713),(1380,508960090515800137),(1381,495452590436704297),(1382,382835108740366361),(1383,15905603652),(1384,59380540547113),(1385,7969952760442783154212),(1386,140752589619345),(1387,68725651234869),(1388,1085495616790995043),(1389,4058747605464855797783),(1390,423388398590812185),(1391,756684455548436500),(1392,14832083004),(1393,14832083057),(1394,46734613487686),(1395,990910675008872535),(1396,68727060914268),(1397,6308716599),(1398,193132549993065123368197554182),(1399,141302344851568),(1400,7584178212),(1401,60480052453449),(1402,50583642480713),(1403,1071984270166532259),(1404,15771770938),(1405,8892371085552576864365),(1406,65287528935481868728959029),(1407,1040453574143418569),(1408,50583239729172),(1409,9731711068),(1410,8560293671679284551816),(1411,1153018272368410685),(1412,68727060938832),(1413,14698029162),(1414,120406254952559),(1415,14698029114),(1417,68725987065885),(1418,14832083052),(1419,62129319895113),(1420,62128984006692),(1421,32989308690468),(1422,1582161660512826952449269436645382),(1423,307032101584110996091390001156),(1424,34088820334630),(1425,14351918195407746891782),(1426,15705358435),(1427,1121517267924459668),(1428,102266795630643),(1429,1153058409979502793),(1430,59380540809289),(1431,423386199232225359),(1432,5838979103),(1433,5838921759),(1434,463922444504735766),(1435,1040435979809480854),(1436,32989308706842),(1437,97926976263849039387459588),(1438,8892402627797768020144),(1439,6510043167),(1440,123159933796447),(1441,68723503505429),(1442,981901272838471763),(1443,12684599404),(1444,118761685827679),(1445,1013428127148851295),(1446,6510010399),(1447,7382769755),(1448,7181492318),(1449,58830785093723),(1450,76333226649854127458494310721527581163962546719424518),(1451,981901275388715101),(1452,29140413980717),(1453,68727060914236),(1454,68726725288027),(1455,12629004730224578821920678820347691012),(1456,6107619398),(1457,188181697009966716149051817988),(1458,170159130026328651384667212895127003594756),(1459,418867754251468829),(1460,1801492629721169948),(1461,562979093835128857),(1462,61026586738735),(1463,51683154124822),(1464,68725651185693),(1465,68725986730013),(1466,1085497818096042128),(1467,62129588101175),(1468,127961291594075644193300841144209903845382),(1469,6912884786),(1470,50583239802957),(1471,53332018872397),(1472,68727060832333),(1473,65134139419947223963412705665458765830),(1474,151099661696032835897648551077282467414022),(1475,53881573171253),(1476,6510329873),(1477,56631425884198),(1478,3468397758508429402131),(1479,151102486305501592598293289490979265495044),(1480,109958746873863),(1481,16711122998),(1482,14647124667723489001476),(1483,1703910586891928834940339568640004),(1484,7181320242),(1485,1582216135013560243774555336785924),(1486,1080992568462663776),(1487,328789163828887577),(1488,1008921229187940551),(1489,9445818463007428960337),(1490,3959873558),(1491,436899197338927124),(1492,1080992567657218132),(1493,54429852540964),(1494,136902620020790),(1495,58830784749609),(1496,88859811120687052333850632),(1497,1085496718383702214),(1498,70126220942336723674374345),(1499,563003286044123209),(1500,64986515123351000804663442),(1501,436900847008981065),(1502,17115392637100354808231985657279463428),(1503,136901277696052),(1504,53882177216562),(1505,58829979541554),(1506,999917878961954969),(1507,20771479586608467004649132729946914820),(1508,7969952760442783154217),(1509,4665206772184756009858194104090628),(1510,1153058409375523029),(1511,6308716575),(1512,119855089721439),(1513,2515296122368746694291070814126084),(1514,1121523315708190921),(1515,12027736557651680100423),(1516,8523395678282567352406),(1517,18444580090350495426673754292363509764),(1518,6198790602642570936341),(1519,53332421550153),(1520,14351949740946371952644),(1521,50033483989069),(1522,360328106927792153),(1523,7181156399),(1524,1958111),(1525,7600842276523591581840),(1526,46733204037661),(1527,51682885672982),(1528,59380205002793),(1529,59380808982569),(1530,1153058409308414153),(1531,59379332751396),(1532,136904902000664),(1533,3579091728801565548576),(1534,6510313551),(1535,571993285255278369058466283664),(1536,50583239565331),(1537,495452590168531014),(1538,51682885673030),(1539,61026049794084),(1540,2751758353),(1541,2751758343),(1542,1040449724912951449),(1543,10268672054),(1544,53332153114646),(1545,51131250548765),(1546,62129319977047),(1547,9445818463007429755053),(1548,14499523693536048365572),(1549,1071983719337238694),(1550,12212095882857438904326),(1551,1085498367583903945),(1552,46734143701000),(1553,1080992565509873716),(1554,128654940856372),(1555,423386199232012319),(1556,6912925775),(1557,499951241523773519),(1558,47834259382294),(1559,436899747228803103),(1560,68727060521013),(1561,14757800630218742456355),(1562,14647174186978827886626),(1563,6308945927),(1564,51682885148691),(1565,8117540287053260275753),(1566,68726389317673),(1567,83015275585544),(1568,684630158635835400),(1569,463904850439495721),(1570,1947341606001797778061369811271684),(1571,510089935508051612032952303656),(1572,1393927258292580415225663574009109884010889220),(1573,8264898018485197037621),(1574,34636696854536),(1575,436896997912944648),(1576,283752617799368712),(1577,328785314934104086),(1578,563012083210625065),(1579,61028197539848),(1580,7584178238),(1581,7583703087),(1582,927840490963058740),(1583,68726724976685),(1584,122060287959063),(1585,8389042221),(1586,8389091373),(1587,13422329873),(1588,423388948615307290),(1589,2535541389237231394347857255383044),(1590,14462598669197799194630),(1591,85232590967013041462542359),(1592,562984042241605677),(1593,5839142919),(1594,100617393963032),(1595,81917173448745),(1596,900829332249911304),(1597,91882531750321765860360232),(1598,58829979705394),(1599,486439892214521897),(1600,100063880142907),(1601,999917329072070806),(1603,98966449619093),(1604,29139809910792),(1605,3557105671),(1606,1071983718196240559),(1607,499942994246705177),(1608,53332622811168),(1609,121504423960629),(1610,91882531741305218944827432),(1611,120960574849045),(1612,51682885574723),(1613,9777116656828877504516),(1614,147017934949717811776614935177537794473988),(1615,13624737989),(1616,60480052076579),(1617,3557105681),(1618,999917328266616985),(1619,62129588314185),(1620,7583785007),(1621,7584202769),(1622,69521130672021539085803561),(1623,14315105791298295660616),(1624,128658296414302),(1625,62129588052009),(1626,382851053202612249),(1627,1297089475482230814),(1628,1013430327178862740),(1629,1663350721258835474842090330963972),(1630,616564567795119657949796556948),(1631,382846105198862361),(1632,954855485818429480),(1633,9445746397716005191833),(1634,20771073923561113647448597567545327620),(1635,20771073908705833176024034268755836932),(1636,8855247895676448055337),(1637,4021872127317698371634),(1638,9187491980684071469264),(1639,77380144799410672119685280),(1640,1342130966160039973),(1641,69521462848593782441025686),(1642,91882494568574103083860004),(1643,1085496718383702182),(1644,6912958543),(1645,7600842271575050961040),(1646,47833655304214),(1647,30239925592086),(1648,118478235568433871456436230),(1649,118478235523397875182731270),(1650,819740354534367378),(1651,17115392637104586048578121610167451652),(1652,1927017100693637863179502787624964),(1653,5503361059),(1654,1121518367436087494),(1655,59377654865956),(1656,990910679572381794),(1657,1342104577746755623),(1658,382851052867067929),(1659,17115575191167699038926681480905146372),(1660,75264524574546076341141640),(1661,1013430876867567764),(1662,423386199433338905),(1663,8855310942778535420013),(1664,1724175665335251888982071854546948),(1665,14124447072712326717601454937149063172),(1666,2089320948200227010608081496227844),(1667,495452590437032015),(1668,59379332751380),(1669,1751954682080706564),(1670,72846340961471986796920994),(1671,1085496718316462281),(1672,3431477241615011430436),(1673,445903097857089556),(1674,968391031027605652),(1675,563000536661114930),(1676,68725584338964),(1677,30239925461017),(1678,3691397167),(1679,118477608262034627120726022),(1680,68725584339004),(1681,68726724976693),(1682,831929559901820997195992203296),(1683,7584014415),(1684,12396716473473078755399),(1685,7584096335),(1686,47834460561437),(1687,47834460725325),(1688,53881774465043),(1689,188185324230183448801647394820),(1690,68727060832341),(1691,12175256455500821782597),(1692,105015508500628),(1693,563003285574426692),(1694,6107619390),(1695,3800358079344857653273),(1696,213307940339721),(1697,1513271053890756684),(1698,77380144857966264442429647),(1699,6107619350),(1700,4899495972),(1701,8892402629997260054577),(1702,7181492286),(1703,382846104058011668),(1704,8855310942778535420007),(1705,562979092895604761),(1706,6107414559),(1707,62129319837744),(1708,3800421139085892329497),(1709,463920795237367881),(1710,56630956449865),(1711,69521425950597087592202390),(1712,463924640843374628),(1713,47834258989081),(1714,72846304040963891955007624),(1715,5963280981982132467249294055104538),(1716,32989040255012),(1717,53332421337143),(1718,7382720599),(1719,130305551278274),(1720,59930027982901),(1721,884741),(1722,8892344074404938457248),(1723,1013430327111753876),(1724,927841590474686518),(1725,1071984270166581417),(1726,77380144799411771899814089),(1727,596756922703639258788502520006),(1728,1121517267924459716),(1729,8855513644347206090934),(1730,59928887050277),(1731,490937442917195797),(1732,960679253586696574746052657156),(1733,98531217871280312601346114),(1734,18611443550928947072031358512093331462),(1735,8633913996089231884329),(1736,9445818464107210014889),(1737,1582161660513195954890786157494278),(1739,37386952409108),(1740,990910679572979865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2421387,get4 s2421387 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2421387 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x804448881b0431 0x101421d863103c2 0x223408281271132 0x34c0b28c390272) (w 0x132c26783c5078e 0x202c25683b109de 0x213405780ad0146 0xe7426c412781f6)) (q (w 0x1c6c34d862b07d6 0x1b45738127114a 0x22d424484e50126 0x49e52388a11532) (w 0x225409c880f1119 0xec42678afd01a6 0x3ec05780ad095a 0x41c17089da901f))) (q (q (w 0x2bf6426880b13b7 0x73c05b82b505a1 0x80467588910e6e 0x226417b863518ba) (w 0x1d6c1e283c715fa 0x24c53a84ef1316 0x28c048808f1016 0x9f434d8181109a)) (q (w 0x2284244871f0e36 0x22d40368ae7148e 0x34c26d4b119532 0x72430683a11026) (w 0x28c405898b0e66 0x31dc4484c85909a 0x22f41d0863b09b6 0x321422f86a307f6)))) (q (q (q (w 0x24c44c82f718ba 0x9f40c08091011e 0x203c452871f0e36 0x1b45738a471142) (w 0x1bcc54c88b5024e 0x13ac25b84b90dee 0x3172093c4891622 0xc3418a80d315be)) (q (w 0x49c082888d0272 0x23c0498b110dee 0x3ec05780ad0122 0x1a9439041278912) (w 0x34c09a43fb86b6 0x12262ad870e88bf 0x124a275c7d50925 0x8c40de45598ab2))) (q (q (w 0x29fc39b875d0566 0x2134051880b0e9e 0xd0c5a182d4901f 0x203c0f28736948f) (w 0x202c051874f109a 0x18246c3860c901f 0x2b7e344870e9533 0x1722573c21f05e9)) (q (w 0x38451d4b11833a 0x49c4544a3b94de 0x2cc05785e50b4a 0x18ac10f86529687) (w 0x3fc5aa4c778c6a 0x6044c589bb15fa 0x1c6c38f86a50d46 0x28c40585ef072a))))) (q (q (q (q (w 0x12b427784f1109a 0x117423586cc95fb 0x15b412c8a8c88bb 0x1c3c30885f30bea) (w 0xec45368d090e22 0x2d5633f8488951b 0x35d45a188bd115a 0x24404780930a1e)) (q (w 0x231403688a9015e 0x17a45f486ec990b 0x19bc33f88bd0e56 0x2bc64288a1151a) (w 0x1b446280b30162 0x2c0c5774a8d911a 0x2fa62358c2a9607 0x262c4138c5b0da1))) (q (q (w 0x202c03589a30fb2 0x1b3a368c84d0146 0x1b44343871104aa 0x23142de871b0b42) (w 0x1c4412a86d28da3 0x268c3e98687104e 0x1a946b1898b1646 0x277429583f10da2)) (q (w 0x202c39588bd024e 0x13042de884d0146 0x2a34256888d09ca 0x2314581856d0ade) (w 0xd6c38e46d18df6 0x124436948278d4a 0x1b4636888c09607 0x17a2460cabb1535)))) (q (q (q (w 0x2bc460858900da 0x2a3425686d10166 0x1a9438d48c1911a 0x268c2f4898b0b12) (w 0xe9c2a7856f0ada 0x2bc051880b14f6 0x2774368884d0166 0x2a3425688c51ac6)) (q (w 0x230444a4a9b911a 0x356445a48959536 0x191431b88a11122 0x2306546888d0a4a) (w 0x331c04680ff0581 0x358c55d84f1038e 0x182c61e8ad10e1e 0x22d444886f913ba))) (q (q (w 0x14ac31c8ad90c8e 0x1bb4377866f1182 0x1c7c38d869b04fa 0x22f403685e90b12) (w 0x2bc051880b112a 0x130442680b30162 0x12b444684e5118a 0xb063688ad5151a)) (q (w 0xeb62b683ad0995 0x2312368c56f0e25 0x23142b6870f0d12 0xfec1a18bda912b) (w 0x1c4c1d3853b0e36 0xc3462e82af0ef2 0x244047880b0126 0x22b42ad884d0146)))))) (q (q (q (q (q (w 0x17945a188990b12 0x1cac45e806d0602 0x244047809315aa 0xb0446280b3015e) (w 0x149c55e43fb912a 0x2d1a460c2c107f6 0xd4c45a838514d6 0x18cc2c4871f14e6)) (q (w 0x2cc05880af0e56 0x228428988a90982 0xb041fd85290a4e 0xe9c3c34529918a) (w 0x226462e8b33104e 0x202c0498301061a 0x21340518091011e 0x29ae0c084f08c67))) (q (q (w 0x18cc45e4a8d8e3e 0x23042a7856f0a52 0x22a446289dd112a 0xfee16083fb0a26) (w 0x22b428985a50bc9 0x12b425788a900da 0x2bc048808f0126 0xb061fd82c10166)) (q (w 0xb0445285770b09 0x23c04985ba87f7 0x2cc05783fb0bd2 0xb044528ad50a0e) (w 0x16165528b0a8a53 0xfec2f485290b12 0x2d1a294c0b3015e 0xd4c37683850cde)))) (q (q (q (w 0x22f438d871f0d36 0x2bc2f485890a52 0xfec46280b30162 0x1cac2c288bc8163) (w 0x33146c445298162 0x1ecc1af858589aa 0x358c55d8b23011a 0x1a9429488ad096a)) (q (w 0x24c38d871f1406 0x28c048808f1016 0x1cac45e88c5109a 0x2c4093851d111a) (w 0x27ba093c2c1114a 0x2c8c6c4821502ce 0x28c405835709aa 0x85646288bd109a))) (q (q (w 0x14a642680a30f61 0x167c3958215161d 0x49c2cc88ad0b42 0x23c04880930162) (w 0x854586871c842b 0x24c0938599115a 0x1cac45e8091011e 0x161429441278162)) (q (w 0x2134051880b1646 0x2314058872b117a 0x22440258c4c842b 0xc04446821505fe) (w 0x24c5a188ad1132 0x1a94351808f0122 0x17942c4871b0e3e 0x229409388a90a0e))))) (q (q (q (q (w 0x2bc1fd80b30582 0x856058872b117a 0x16162b0855f1345 0x22e410a8aeb15f1) (w 0x141c2f28589154a 0x2cc05781271152 0x22f41fd82c1114a 0x902093c0b10e56)) (q (w 0x1a6c33686350e0e 0x2a9438d842b1172 0x1a6445a83e310c6 0x1bc03886cb07e6) (w 0x23142c480ad0122 0x24c0478b430b76 0xfec05780b30bca 0x229409388a10a32))) (q (q (w 0x1be0588aef0582 0x29fa038c7051159 0x155453840ad8d06 0x1c2445c88ad015f) (w 0x24404780930e0e 0x2b32058c06f1162 0x7c07b40b3855e 0x85615789aa824f)) (q (w 0x1c2160c5ef0c11 0x268445c8c6b0b1a 0x23c405809314e2 0x22c442680a30122) (w 0x22c42b2889d00de 0x2314058806f118a 0x29fc5b68b2280e3 0x202c4d08993056e)))) (q (q (q (w 0x22c45a6884d0146 0x2c444e43fb80de 0x2ff417b889907f6 0x22c438786890d16) (w 0x1e1a058c8c500de 0xb5c32e43fb84b2 0x2c42a7860b0c12 0x19d42f88071114a)) (q (w 0x22b438288c51172 0x1bc45880b10aaa 0x23c0488093118a 0xc5461d889080e3) (w 0x1b41808899055e 0x244047807118ba 0xd745c1406d8126 0x26740f182e706b6))) (q (q (w 0x30e407387630eca 0xabc6b482d102c6 0xc044488899039e 0x2134051880b062a) (w 0x244047807118ba 0x326426081230126 0x22a42c885211142 0x1bc458806d0a1a)) (q (w 0x17c457e8d8c80db 0x281438d86f90bde 0x1c462e884d0146 0x16440498091011e) (w 0x2c6256806f1162 0x60413e82b10a51 0x1c6c4ee80b105c2 0x16442568bef140a))))))) (q (q (q (q (q (q (w 0x1c462e806f1162 0x22940498091011e 0xabc18088988163 0x337c50c898a85af) (w 0x1dac3bd810d0342 0x36c0aa86f91376 0x22440e782d101c6 0xc0444c8b4d062a)) (q (w 0x22c442680a31016 0xb5c452812300de 0x1c462e806d0162 0x1b60498091011e) (w 0x2c61578d1b1a3d 0x15a417f89a31132 0x2134051880b0e1e 0x55603788b116e6))) (q (q (w 0x2c642680a30161 0x1ac438e82790d29 0x268c0588a8685af 0x28c40581550d12) (w 0x22344628c6316e6 0x317403788b100da 0x24c048808f00e2 0x315c09487388163)) (q (w 0x288431688a103c2 0x18ec1af8a891152 0x1a8c3a988bd0f66 0x15a445a869b08d2) (w 0x28645fe8a2f0e36 0x22404585951412 0x23145b98c630162 0x1bc45880a31016)))) (q (q (q (w 0x1c462e806d111a 0x22e0498091011e 0x22c42ca8aeb150d 0x5ec6b340b180de) (w 0x262c3ad877313be 0xba4590858d16da 0x22641aa8aeb1326 0x83c42680a305fe)) (q (w 0x31745458b3f0562 0x24c048808f00e2 0x22c058806d111a 0xcc20aac06f1162) (w 0x1e44306817b19a2 0x2a0c4c5838d0ee6 0x2c842c68b6d0d4e 0xd54575899305d2))) (q (q (w 0x2a2c59f884d0146 0x22c4058806d111a 0x5542f786f900de 0x23c0388c5d0562) (w 0x2a1c04580930122 0x3544d2880e8117 0xb34168825d01ba 0x1bc00386f7071a)) (q (w 0x1b444685ef1ac2 0x2b440e789e10882 0x1c462e808b1122 0x2c60498091011e) (w 0x124c0ce85970b99 0x352430d86af171e 0xad44ce87d90712 0x33ac37c8a7f00d6))))) (q (q (q (q (w 0x202c5b98c6307e6 0x1bc458884d0146 0x11042f7806d111a 0x224456881cf13c2) (w 0x23c0388c5d0116 0x231405880930122 0x1be406a88428163 0x33ac0e7884d05a2)) (q (w 0x22c44886010e9e 0x22344628c6316e6 0x317403788b100da 0x24c048808f00e2) (w 0x22820aac80b0146 0x19fc6a488bd15f6 0x1bd415a8bf10e6e 0x1804675874f02aa))) (q (q (w 0x202c4628b7318c6 0x1bc458884d0146 0x31740458891039e 0x24c048808f00e2) (w 0x297a037c0b1116a 0xed433f804b04da 0x1d4c3df879f118a 0x11041c680dd00d6)) (q (w 0xb341688acd04ba 0x1bcc37b8bf10c1a 0x22c44881cf00de 0x28c405806d111a) (w 0x244047807118ba 0x841f5406d8126 0x17d40d7860a80df 0x22e15782ea80e3)))) (q (q (q (w 0x2ae2047c67f15a1 0x17bc6784091895a 0x96412a82168127 0x2c62ca8a2e8147) (w 0x33820aac33b059d 0x7407b426d9346 0x16342aa85c68a53 0x19761aa8b208c67)) (q (w 0x1a664a98c1112c1 0x214a39cc01917d5 0x1b400b801b0032 0x1f723b2ca550ec7) (w 0x1b400c80170036 0x202e0678ce48fbb 0x6ea120c2870481 0xe2c3ff41bb84a2))) (q (q (w 0x1ffe01f8ce284a3 0x2a82407c0ab19c1 0xe4423048438bee 0x198e2f8866288c3) (w 0x2bb2426c8391795 0xf45de488d814e 0x43e161810e9123 0x266244ac03f19ed)) (q (w 0xac40d48998056 0xc8610783209037 0x32723afc3430ebd 0x27c362489d8156) (w 0x19e455146c38d86 0x228632a88768d8b 0xc82452c20f1991 0xadc52143218586)))))) (q (q (q (q (q (w 0x1ce603687389153 0x1ce2458c11d09fd 0x5c40048b5851e 0x22e603680190036) (w 0x22f6036801719b5 0x24ba460c0cf029d 0x73c47148c58cfe 0x238c047892a9333)) (q (w 0xadc47b408f925e 0xe742e249a591f2 0xc5c02a8cf9082a 0x128c29285e30632) (w 0x210a4f7c06d0c86 0x17c44394a03879e 0x9f42328a6890e7 0x290e38f871b0a76))) (q (q (w 0x168438f818109ed 0x2956104862c89ef 0x210a541c51109f9 0x3140a14a87878a) (w 0x6ac5ba86ec9537 0x2422550c06d0bb2 0x4ac47c4aa387e6 0xd5415b82ee957b)) (q (w 0x46608c809485df 0xe6256ac6470de1 0xe662a0853b02fe 0x364256cc1ad0bd5) (w 0x1a9c4834aed8e56 0x2be61ef84fc95df 0x2bee1f4849b1afd 0x1b7e2f386df0bc9)))) (q (q (q (w 0xbd2460c18d1181 0x19044e94afd8236 0x34bc12e89a293a7 0x2c4c389870f1316) (w 0x2d3461486b10b8e 0x2c2e2c8872f0aca 0x6400b801b0f9d 0x160c03c4b0d80da)) (q (w 0x47a587c06d0b02 0x2e0e27f8b438196 0x2e3e036801b188d 0x49413e825d143d) (w 0x2c4c38f87130882 0x1c3c26584cd0b92 0x164425685650e5e 0x1c945954bbd9822))) (q (q (w 0x17ac22684a69797 0x7ac4b6444d8bce 0x19d45964bdb922e 0x11e423e8aa897d7) (w 0x2ad62f88ab49857 0x1b42bf857d00f1 0x270412e82cc8afb 0x12cc3de457f83a2)) (q (w 0x9746994c3b8962 0x1e60368078988f 0x15202bc06d00ad 0x1b45ba405580da) (w 0x6e036801a96eb 0x6200bc06d002d 0x1b45ff401980da 0x315e0368cda97ff))))) (q (q (q (q (w 0x29a2008c06d0021 0x1e2036c71d1412 0x179a1a5c34d0696 0x8ec00c46e18dc2) (w 0x29a62b087868477 0x2c8c4c585851b11 0x135438f8a090b3a 0x2c8c6c445859952)) (q (w 0x32161ac84d5198a 0x321439ac6a30e69 0x2b5a2c2cca90b0a 0x14ce19d82b10a66) (w 0x266a642c58316e9 0xaf415f833f067a 0x2caa196c331065a 0x12bc5d34c9d8e4e))) (q (q (w 0xd441a78078974f 0x1b8c36e826886a3 0x1b8e25684f28dbb 0x862415c6ad1055) (w 0x12c0984cc58096 0x10046948404998f 0x5c00c88329993 0x5c02348338036)) (q (w 0x1d3a66dc3e707d2 0x1af445e47858f0a 0x1afc45e4ce18d76 0x338431a4ce38d82) (w 0x6466d42f385e6 0x33c61f3863499cb 0xfa41b4836719c9 0x4741b482f499cb)))) (q (q (q (w 0x1aec35e801899ef 0xf9c0234cf98c6a 0x34a610089d29a3f 0x356626f885b01ed) (w 0x2bf257cc50915f1 0x237257ec0170412 0x5026b3c4010096 0x3cc68a413d827a)) (q (w 0x50615f86f881e7 0x182a52bc4a314ad 0x1cac6674d158cfe 0x7a4354861c999f) (w 0x2b663958ad88d53 0x35fe4be855b12c9 0x264c6c3c2ff123d 0x261c34f87091266))) (q (q (w 0xb9a6c6c7051306 0x1cac6be4d958f7a 0x31126cec5771b37 0x1e0c4ad4d9f8876) (w 0x2a4c4b84da192ba 0x36963c1896e9b47 0x369e4c38aa51305 0x18426d4c5f10c19)) (q (w 0x2bc44c14dab8b6a 0x257c2c889729b5b 0x260c5a8897c9b5f 0x260c54f89749b63) (w 0x25026d9c98712c2 0x25f26dac979079e 0x30564b08975182a 0x36de4ae859112e1)))))))) (q (q (q (q (q (q (q (w 0x36e64b6859112b1 0x16444ba4dbb87e6 0x36d44214dbd92c2 0x36d64bc897f12ba) (w 0x30544c34dbf9962 0x370e592860c9b83 0x37164c18d4d12f9 0x1bb26e3c67517e1)) (q (w 0x23c21b9c37706e6 0x18344508907039e 0x15326e5cb251b93 0x53c6e6c35313d6) (w 0xf046e8c0751b9f 0x2741be801d0042 0x101c27e4dd38e12 0x12b44914dd58816))) (q (q (w 0x2f6c4764dd7924a 0x253c256895c97b7 0x178c1bd85e49bb3 0x376e3c1898286f7) (w 0x18226eec2b11481 0x376c4c34ddf8b6a 0x18326efcddf1bb7 0xdcc6df4de18386)) (q (w 0x16242d7847d1856 0x112c0a7854d0e0a 0x741de8075088e 0x1c2404f836d0042) (w 0x35344964447813a 0x24ca6f1c12b1256 0x5ac0a74de58256 0x30ac23b854c82d7)))) (q (q (q (w 0x366c6f14c2b9552 0x24ba6cdc64d0c8e 0x4ac4958de787e6 0x366a6f5cde51bd3) (w 0x366e17b82ff0606 0x366c2d382ff1bc5 0x13740b58c2b05ee 0xdb41a9809d003a)) (q (w 0x101c382809d013e 0x1c246e984470816 0x65c0c7854c888f 0x29162c48a449857) (w 0x373a6cdc72b0dd9 0xdf46158075003a 0x36e2615c0210782 0x1c7c38e8db70d42))) (q (q (w 0x260c33889869b9f 0x1c246154dd38b6a 0x746e883bc9857 0x111c24f809b0042) (w 0x15340b584dc9ba3 0x74223849f148a 0x30ac04d8dd10816 0x1c1424f4c2b8e0a)) (q (w 0x37460cb818f0a9a 0x111c6e88c2b0031 0x30ae0eb8268888f 0xefa223c709088d) (w 0x17926f6c407073a 0x10241b94def82d2 0xa4431a830b0ca2 0xf0a6f8cded051a))))) (q (q (q (q (w 0x215a6f9c4090896 0x37d61df83c3003e 0x37d46f1c6471bc5 0x366c4f5837d0a9a) (w 0x26c6f983531be2 0xa3414886350506 0x2d2438f4df19bda 0xddc1ba85ed1b9e)) (q (w 0xd4c6f8864b0816 0xa3414886351be6 0x1bfc3764df19bda 0x37c414882831be6) (w 0x37a617e8de88dff 0x261a6fbc5b50e21 0x36da34ec9830d3a 0x33346fccdb31b76))) (q (q (w 0x37d420584fd0e3e 0x37cc6f6837d0a9a 0xdd42f64ccd93d6 0x37c437f8ccc86eb) (w 0x26c6f683530c6a 0x5aa37fc28d0522 0xddc1ba416b819a 0xdde31c8de286eb)) (q (w 0x3732666c12b1245 0x1b241b94dcd86fa 0x37c617b83769bc7 0x378c23f86d70bc6) (w 0x1b5e1b683530c72 0x6c00b88570781 0x248c549892890af 0xbdc6d9812b0b6a)))) (q (q (q (w 0x1b5c361864106ea 0x152c27e818f06da 0x37d4205885708fe 0xdf46e6818f0a96) (w 0xdd637f8df31bda 0x9a201ac63f0069 0x1c241ba41db83b6 0x102422584a486eb)) (q (w 0x24b43c1892e8a97 0x260c353897c8daf 0x215e33a8bf28dff 0x24b449988e311f2) (w 0x152c1b94bf38256 0x241c6228ad69b9b 0x37144508689125a 0x370c304802b04b6))) (q (q (w 0x19441858b2518ce 0xe740a7863502a6 0x366c22583bd003e 0x14c46e685bd0a36) (w 0x27c26083530742 0x102c141828d0522 0xdd404d816b09ba 0x21bc69189068507)) (q (w 0x4826e2c5b50dae 0xe741f540cf819e 0x36341858dc487d7 0x1c0420583a10ca6) (w 0x127c2a6816b09ba 0x37161f586349b1b 0x127c2a682831b19 0xa0e1ba809f0136)))))) (q (q (q (q (q (w 0x37126c6c09d1ba1 0x29141414dc58c72 0x24bc0aa89088507 0xfae20383ea9ba3) (w 0xbce66d82f30a09 0x22f408d83e5008d 0x19421f2c4ff09fa 0xf942058dfb85fe)) (q (w 0x14b2179c36705e6 0x3bc1bb4dfd8602 0x127c1cf8c9f0132 0x37f21bbc16b0a9a) (w 0xbcc1bb84dd0816 0xbce1818d8d06a6 0xdde00d8017137d 0x111c1a989eb05e5))) (q (q (w 0xa446e642f386ea 0x3634179836d013e 0x1b6424d876285e7 0x5c35d8d9a8db3) (w 0x1b642f4816906f2 0x35f464f8dfb0e56 0xc0c1b3872b1b1a 0xd4c4f5837505e6)) (q (w 0xde60b584dc85e7 0xbcc141c28306d9 0x2bbc48242f39b1a 0x2bbe17f86528db3) (w 0x1b5a1bcc3790a99 0x37ee17b8dcd8256 0x24944948a9f125d 0x19046fd4dfd925a)))) (q (q (q (w 0x2bba6ffc3a1193e 0x37fc1bc8aef8816 0x380638083789bff 0x36346ff863d193e) (w 0x102c285864a9bff 0xd4c6ff8dcf07ca 0xdea1f2c3671b1a 0x36341bc849f08da)) (q (w 0xdee1f2830315de 0xdea1f2c99911f1 0xc5c327437b948a 0xbcc1bd828295df) (w 0x1c241ba8d8d088e 0xbce4cf88108507 0x23a21bac35105b5 0x242a1bdc913195a))) (q (q (w 0x111e49988f5114a 0x1d8a656c8c10a99 0x363c4714d8d8d8e 0x2ebc47a4d8f9256) (w 0x37fe4c1891f12fa 0xa0a701c37104d1 0x1c3c34e42838e0a 0x254c55889608d3b)) (q (w 0x381e59286089c0b 0x1a6c38e4e099ba6 0xdce1a983731c17 0xdcc706cdd30e1d) (w 0x102c27e854f1c0a 0x11446f68df30786 0xdce52283a10506 0x2c9234ecdd30d39))))) (q (q (q (q (w 0x378436e4a458c6a 0x291434e841b06e2 0xe84144828d0522 0x11442d9857d0a9e) (w 0xdcc2bb809f0a96 0x70c70142898506 0xa363258dc30836 0x18ec31a83690415)) (q (w 0x382c146847f0ec6 0x25d2146c3530552 0x36dc6d08591146a 0x1c7c2a7828d06e3) (w 0x2fca146c24906a6 0x1c4c4c146dd85ee 0x70c13483351a9a 0x1b7431d8dc31b72))) (q (q (w 0x12ac04e86e506da 0x1c7c124828d0a96 0xd4c64f83bd0042 0x15dc144857d0a9e) (w 0xdcc26984fd0742 0x9a614184510b66 0x378a146c3531be1 0x18e4146836d013a)) (q (w 0x102414185770512 0x112146c37304d2 0x34e4068863503ae 0xdb46c18193031e) (w 0x37f4320812b1bf6 0x9a41db828d1b9e 0x135c2bb83530742 0xdcc26984fd0afa)))) (q (q (q (w 0xa2414184510b66 0x24b443b8932831f 0xdbc0ed42698256 0x92432282a9061e) (w 0xc0c6c1803483b7 0xef401081db1c12 0x16cc1b9857d0742 0x63c144828308a2)) (q (w 0x18f4187826883b7 0xe840c781db0c92 0x151414183730aee 0x134c27e418f8506) (w 0x13f420584510786 0x63e382818e83b7 0x92649281051199 0x5be0b7817105b5))) (q (q (w 0x3e616d82fb01f1 0x5c6491810f11f9 0x9a64a984ad12c1 0x2332141c57b00f1) (w 0x23e4495892504e6 0x1a72139c90d11c6 0x85446e4289964a 0xa364b0890b123e)) (q (w 0xdb66d285911b41 0xdbe4ad859112dd 0x23621b9c6470779 0x152e478893f17ca) (w 0x11fa2bec6430779 0x1c240c7469d8b4e 0x25e4353897e831f 0x1a8434f897690ef))))))) (q (q (q (q (q (q (w 0x27424f487790ee 0x34e62bb85c4948b 0x5a6c1c1cf1215 0x824022847f029a) (w 0x194459b86270c4a 0x112c46082f5043e 0x327c1de854d00ea 0x284e2838a129b4b)) (q (w 0x15342f2818706f1 0x25dc585896e9b87 0x21f448d895b129a 0x20f2585c8a1116e) (w 0x37fc585802b1b52 0x191c6ea8bf305ee 0x2c2e1d083bf0c72 0x378e6d286470db9))) (q (q (w 0x37c648d8a6310dd 0x22a4439c8731259 0x22a448f4e039be2 0xfac701ce031266) (w 0xe841bc84ff013a 0x1e1a707c651193e 0x282419f8b6d0076 0x264c5d2877918e2)) (q (w 0x21cc15b83551672 0x359c47a4c719be2 0xf141798c711286 0x14b463385050a1a) (w 0xe847078bf3061a 0x359e64f854d0276 0x18340e1821f0381 0x33404d8095048a)))) (q (q (q (w 0x153403b84dd06f2 0xbcc638421f964a 0x264a707c43118e3 0x25f44c1891f0d4e) (w 0x4ec7074e119266 0x256c50e896e9c1f 0x383c28688a1125a 0x87c6338e111be2)) (q (w 0x10c44608d670c76 0x327c1de854d00ea 0x87e6f18b0b0742 0x2e9437c84e906f5) (w 0x37c415b835515d6 0x37545928d8f1bfe 0x378c10f86390c8e 0x10242f1421f8742))) (q (q (w 0x319c638437b8816 0x25843f588dc9617 0x14745858933123e 0x4ec4608dc31426) (w 0x153403a84310896 0x327c1de83bf1b4a 0xe8410f872b06f6 0x37841ba421f831e)) (q (w 0xdcc31c8b2517e6 0x171426b8d39077a 0x87e1d0821f08a2 0x81c59b84fb19f1) (w 0x16bc2d88afd137e 0x21ac59b85b886e7 0xdcc5f98d9901de 0x1121b9c54509ba))))) (q (q (q (q (w 0x13e457e82f5166e 0x2fca022c5af0b62 0xdcc022852d05f6 0xd544394373877e) (w 0x320449943759be2 0x21ce38f83750b73 0xe842c4865106e6 0x46c17c80f686e7)) (q (w 0x284e2d783ed0a02 0x25bc6148b131735 0x21f4496895b12ee 0xac12d86ff1142) (w 0x1c7c38d860d0c12 0x1372585cb2518ce 0x2c2c27c85451426 0x13e657383050b12))) (q (q (w 0x3844509c3750e3d 0xdcc31d84f9166f 0xef41df80750862 0x2cda1b9c5890742) (w 0xdcc31c86470dba 0x87c2c4818f0742 0x1af41048dc486e7 0x315c39c82f489f3)) (q (w 0x13e627c8c71802e 0x741238a4d0525 0xa940fe830510d6 0x19442c48ae7117a) (w 0x16942d385a909f2 0x1af41538d9a89f3 0x33e62c488729903 0x33e2390c5b90e41)))) (q (q (q (w 0xe841de807709f2 0x13e610f8373031e 0x35d41bf8a4d0dd9 0x102469c85890e56) (w 0x87c1b984f90816 0xdce1aa8910843f 0x250a27ccb291349 0x26964b0897d14e6)) (q (w 0x26fa594c3551351 0xcba67cc5010196 0x27844954d678676 0x35d26e2c12b07ca) (w 0x1c1410f4de1834e 0x378e17b8e02843f 0x194c203864d0742 0x16a42d380189c1f))) (q (q (w 0x37be42982051bde 0x3634709c20910e5 0x36362c485a90b4e 0x373270ac12b1bf9) (w 0xe0c2f24dcd8742 0x1024205837b86f6 0x1d8a70bc6530707 0x16242d485a71c26)) (q (w 0x18d47078dcd1c2e 0x194c203864d0742 0xbd47014dcd8b8a 0x19341d0854d1182) (w 0x1d41be8653080e 0x1a6c1e085c5142a 0x37363268dcd0c4a 0x1532707caa910a5)))))) (q (q (q (q (q (w 0xbd44608121148a 0x3bc7018e0f0c4a 0xe8426e8d9901ea 0xdb61b68db6948b) (w 0x385e7078e1390e6 0x385c06882f11c25 0xdb438d40d18c6a 0x135c2a380d10d36)) (q (w 0x19341d08dd5148a 0x373432984070816 0x10c16c8a5c81a3 0x189423e82f50d8e) (w 0x13740778e031c1e 0x19341d080d10a8a 0x373432984070816 0x37bc2a4837a81a3))) (q (q (w 0xb6620484070816 0x7021b6c477093d 0x1b1c145809703ae 0x18941b68dc30b4e) (w 0x3d4077807905b2 0x19340688d391972 0x37341dd84090816 0x4dc07b40d18ca6)) (q (w 0x81452e81df00e6 0x22f426e80cb19f2 0x14042d885af0a8a 0x102c3268e151baa) (w 0x3446e68653080e 0xe846c6838281a3 0x21aa07bc64d0ca6 0x21cc17a80cb026e)))) (q (q (q (w 0xdb46e185890b4a 0x34e465c80f70c6a 0x102c32683a101a2 0x37343298409080e) (w 0xa22068c21f031e 0x153c22883bd0c82 0x24445de891681ef 0x207444b885d1226)) (q (w 0x23041aa835915ce 0x15346e78db31bfa 0x162459b41d789fa 0x374c6588da28513) (w 0xb662c48ba91b4e 0x37cc1bd41d783ae 0x21dc38d436d8816 0xdb423bc58906f7))) (q (q (w 0x1d46f6837d03ae 0xefc320840b0782 0x1b1c0fd863483af 0x27404d83eb012a) (w 0x13741bc84ff019a 0x9140e040cd8a9a 0x7ee0a78d1f0136 0x5c12382a30525)) (q (w 0x8840fd801d029a 0x1414313862307d2 0x1d446080770c96 0x7ee6918902829b) (w 0x368443f859112ea 0x14b46fe83111ba6 0x153446080cd029a 0x192c64f81d71b4a))))) (q (q (q (q (w 0x3361de80750742 0xbe45738afd1771 0x1d42d885af10e6 0xbfc43f414d8b12) (w 0x192c26e814d1bfa 0x284c6d3414d8b12 0x114182852c8443 0x3342c4814d0442)) (q (w 0x75c1d083bd0c96 0x3361f9891c808b 0xd5417f89190b72 0x7020a6cdcf1bfa) (w 0x3c403c81d50466 0x315c0fc82ff1686 0x16c42d78cf90196 0x13740a684fd1396))) (q (q (w 0x102c20386410776 0x3112022c1d7008a 0x36ac0b3802b04b2 0x319c6ed870f0e22) (w 0x14c41de84311ba6 0x5362de84c10742 0xe0a0eac5a509f9 0x1140a6864108ee)) (q (w 0xe8406880f703ae 0x33a022c21f031e 0x31c40fe82f5060a 0x242c4fe88dc819f) (w 0x3542068c96112a6 0x5c45c87dd0032 0x24ac575891881ef 0x75e575892e829b)))) (q (q (q (w 0x1120fcc56512d9 0x2a9449740458e0a 0x1c7c43d8355125a 0x8ce0658042843f) (w 0x8163b1820510a5 0x91626781650995 0x2512123c78503a5 0x22ba151c9570aca)) (q (w 0x10242f243119712 0xf3c54e436d8816 0xe0e4ec881886fb 0xcbc1958275045d) (w 0x24a42c889248657 0xfae15b8b288777 0x17a2111c2230709 0x61e2d4854d030e))) (q (q (w 0x24a20c6c18d0a99 0x164448944078e5e 0x6360ca818c88ef 0x248a296c72b030d) (w 0x151e49989290aca 0x241a2a4cdb90299 0x2422311c92d021e 0x1532312c92f021e)) (q (w 0x33e24f80cf142a 0x24123c2c0d305b5 0xfb2429c92b1a46 0x34ec4a6486b88f2) (w 0x21ee4c1895b12de 0x246a460c51d1b31 0x27f649688f107d6 0x264c38d847717b5))))))))) (q (q (q (q (q (q (q (q (w 0x15244fe86a71112 0x7e44be49fd9b1e 0x261c2b2897083f3 0xa8e15189609427) (w 0x23e20fcc1f91295 0x32b427f408f811e 0x2742388378948b 0xfb42804379894e)) (q (w 0x11c62d885af1686 0x297646f8acb11ed 0x15342f1846d093d 0x321c238854c88db) (w 0x127e350899288e3 0x43c484890511ee 0x261c24f891e953b 0x87a24fc93312fa))) (q (q (w 0x1c147044afd8b12 0xefc31e86430742 0x2a7404743bf808a 0x127e181808f893e) (w 0x192424f830f0089 0xfcc6da449f808a 0x11424f8aee953b 0x1c841ba8722893f)) (q (w 0xc0c1bf8d9b0d36 0x178c2f685890e0a 0x127c2be87250896 0xefc28d8d390742) (w 0xc0c10f4721808a 0x1c146e185891653 0x18dc64f83bd0896 0x34e428d87210c7a)))) (q (q (q (w 0x3da390c045077e 0x3de04b8099012a 0x37046da8dbb1b7d 0x9ce09582729753) (w 0x1374181831908e2 0x327c228830f0e02 0x127c32186450afa 0x11c63908045077e)) (q (w 0x153224fc18d0241 0xc0c18c8c8715fa 0xc3c38084dd0e0a 0x18dc64f83bd08a2) (w 0x1141df84710c7a 0x11c616b8786877f 0x21ea2bec2fb093d 0x2532390cddf0be2))) (q (q (w 0x280c4a1487b8aca 0x2bf64be89611306 0x253a5dcc709077d 0x1a7c4c34a139426) (w 0x2f6e6c188f4977b 0x23c448d81cf1ad1 0x19d45ed4c57920e 0x241a633cda910de)) (q (w 0xa4a638c90b1142 0x1fcc30c41fd83fa 0x73c47347f38d66 0x2a943114cad91fa) (w 0xbfc43946238c4a 0x21ca69cc6511a3f 0x323443946dd8dba 0x16242d3801b0d7a))))) (q (q (q (q (w 0x16241ce83a11a72 0x2ee438485a90e0a 0x48417a8b3690e7 0x35d437681ad116a) (w 0x169c2c4872b054e 0x102431c85a90b4a 0x16a400d88730816 0x7c0c783a10b4e)) (q (w 0x4865dc87090e0a 0xe8438285891a71 0x18ec2c486dc8813 0x1c2438283a10812) (w 0xbdc14444098242 0x1c1431c86471b8a 0x1c2409084090742 0x8242be82f48243))) (q (q (w 0x102652686348513 0xe74325865303fe 0x16a42d3801b0b12 0x21dc067821e8afb) (w 0x882067c7050c9a 0x33c32086230512 0x16942d4801b0afa 0xe7c00f83a10b4e)) (q (w 0x194a067c7050b12 0x87e1d085891a3e 0x882144c70505b1 0xa2432085891bf6) (w 0x484067821f076e 0x2ee40c783a10e0a 0x1b942f440cf8e12 0x5b4090c72b070a)))) (q (q (q (w 0x87e2a6870902d2 0x3774110c6751259 0x31c457e871106ea 0x4ec090833506a2) (w 0x19442a6818d15ce 0xb6637085e48513 0xe84296844b0511 0x152e633854a8513)) (q (w 0x152a2bec6751a45 0x112c6f983510a3a 0xe8429681210902 0x27b4144863b05b2) (w 0xe740c7821f031a 0xe7c0b487050e12 0x102c0678bb9003e 0xe7c067816905b2))) (q (q (w 0x47a090cbb9003e 0x1e24282850d05fe 0x87e0b58df509ba 0x13e44968a41120d) (w 0x36e41ba830b1a9a 0x27b45738afd166e 0x4ec328821f031a 0x2fca09dc3a10a9a)) (q (w 0x4ec10fc63b1bc6 0x1c2400f839d0742 0x27f209dc39f0e0a 0x18e43238dc505ee) (w 0xe84090813b1baa 0x33c3828709031e 0xdd438e41219772 0x1a6c63b413b9bb6)))))) (q (q (q (q (q (w 0x147424f8ae70276 0x5ac6fa8d7709ba 0x4ee1d0864b0ca6 0x26c3638c770c95) (w 0x7c1ce813b013a 0xe7c2a687050e12 0x7c1cf816906da 0x88c5a38dda8277)) (q (w 0x88e3298dd30e5a 0x88a144c5f11305 0x1c1400f81690742 0x1c82111c39f0276) (w 0x4ec11183b71baa 0xe8406787050242 0x3112067cbb9031e 0x372c7084121916e))) (q (q (w 0x19141d0830f0606 0x1c1406787090c6e 0x24ac5f589228277 0x3844095892d1242) (w 0xe120c7c303061e 0x2b144784223854e 0x21bc483436d90de 0xd41bd436d86da)) (q (w 0x2ea2205c39d0042 0x21ec4b7449f8c7e 0x250c4cb89748a5b 0x1594488454b9306) (w 0x299c46e4623922e 0xd236ec95311ea 0x2d1c07c46e18606 0x385403a807703b2)))) (q (q (q (w 0x1d66d98dd30786 0x102c03a863d1bd1 0x1d66d98021003e 0x3e66e9854b130d) (w 0x16243828b29019d 0x137209dc7090276 0xc641878c870e02 0x61a0ecc39f0a9a)) (q (w 0x1b7448541878e4a 0x191431b818e8817 0x37d46f981870c86 0x1c242a6864303b2) (w 0xde42f24187873e 0x1b1c370418f8a36 0x193c700809d0136 0x5b4039831283b3))) (q (q (w 0x762039c14f02d6 0x33b41dc818f093e 0x7c0b4839d076e 0x61c1cf80210e12) (w 0x5a46f986fc829f 0x385417e803482d3 0x37e41bd40358c9e 0x1b1c4f680350c7e)) (q (w 0x37d404e809b031a 0x1cc04d8074806b 0x37543618deb1bf2 0x5a401a86490c7a) (w 0x15343848187029e 0xe7406787050276 0x2ee400f8021073e 0x369a01ac5450043))))) (q (q (q (q (w 0x2c2a039cdd30e1e 0x1c3c344867506de 0x1c2402283b715fa 0x15dc2a783a10e0a) (w 0x16cc27e40458042 0x134c01a8451008a 0xc3c13940458042 0x33b438483030632)) (q (w 0xd422886450b66 0x1d602280210aee 0x1c241df83b71751 0x1d42d98ced0e0a) (w 0x842bb803508a2 0x2ac44a64045808a 0x33e6e58e0480eb 0x33c70582f706e9))) (q (q (w 0x15ec39580790836 0x381432387091be6 0x114401a83c31baa 0x11438280210a9e) (w 0x70c0b740cf8742 0x33c2c38bf30c1a 0x1c1459287090742 0x8422883c30c8e)) (q (w 0xe843828e09008a 0x13f42898758808b 0x1ce1b88072819f 0x18e46e9870f1c09) (w 0x1ca09dc3a10786 0x76c09d8577043e 0x1c1438483bf073a 0x84228854f0742)))) (q (q (q (w 0x2132010c045006a 0x106c03c403593ba 0x144c0d682d880e7 0xacc0f281bc8277) (w 0xa720b4c1c5029f 0x13620b5cb230f32 0xd8c111416d8aee 0x6c45e8d5e82df)) (q (w 0x6362898ad8830f 0x25820c7c5790505 0xa4a0dec943079e 0x159449d41c5854e) (w 0x10e424a41d9926a 0x4ca0edc4010806 0x7a4628417982f2 0xcec1588328843f))) (q (q (w 0x5e60c181788447 0x76e3a187d903b5 0x9ce1e78adb0ead 0x29fa141c5f90c35) (w 0x24b2149c56f0ada 0x13f216cc92b0d4e 0x130c4e742fd8a12 0x199465683e50646)) (q (w 0x372455a8a711522 0x2c9435387090cea 0x23bc6e389048627 0xc4e59283130647) (w 0x119c0c280d90ec1 0x1c6c30d8ca10e3a 0x106c0c785e286df 0x1cac251850f0b4a))))))) (q (q (q (q (q (q (w 0x1cdc118814e86e3 0x30043a9874f0f2e 0xdba0a7c56516e6 0x14c427283710d36) (w 0xad4523899a86e3 0xdc44ad8aab0566 0x35841d5814f12de 0x1a2c3448dc9107e)) (q (w 0x25345f881cf0cde 0x20f44bb890711e2 0x2c9418988b710fa 0x61419087b0829f) (w 0xbf2189cd4d08ce 0x34da17ec3c50b12 0x1efc3e4806b00fe 0x9640b382510f6e))) (q (q (w 0x29c454889b1087e 0x1a9c6e48ab513c6 0x130459283f10a62 0x186a191cb250646) (w 0x35f217ec71b05fa 0x36744b743758aee 0xed21bcc5890b22 0x1c24496439f8f7e)) (q (w 0xc8c48388f1107e 0x210a0a7c651029e 0x1a540f481eb0626 0x23d437f890b0e36) (w 0x221c461897d1306 0xabc37c414f829e 0x128c28785e28627 0xee60d68a568647)))) (q (q (q (w 0xc944488391135d 0xe4c1ea43bf857e 0x1be21e1c46709ce 0x1f141af83c3077e) (w 0xf4046875b0f66 0x61423381eb03d2 0xefc17b8896877f 0x1a9c34a81eb0e36)) (q (w 0xfc46a6884313c6 0x59c67443bf964a 0xb5c6a68259087e 0x22845388a911086) (w 0x205447a8495956a 0x1a9c1df871b111e 0x34da1dfc14f0ca2 0x1cac2f1449f88c6))) (q (q (w 0x25644b6850f0946 0x26c441585a10b2e 0x1ac53f87d1093e 0x9642a7843f02ce) (w 0x2ad44508a711522 0x162441c88791166 0xd12269c53112fa 0x1c6c38f86ab1736)) (q (w 0x59c2a2c7410f4e 0x29c454881cd087e 0x22cc1618ab51142 0x134c4be883910f2) (w 0x53c32883bf11de 0xecc2b68074877f 0x1c6430d836f19d2 0x253441e887d116e))))) (q (q (q (q (w 0xecc344860880eb 0x15bc696871289a7 0x1c6403a836f0a97 0x30f441e887d116e) (w 0x165c06c4075929a 0x19bc58a85e281b3 0x128c61e83710a1e 0x152c4d1436f8e56)) (q (w 0x33521b8c5a11316 0x2340e381e50f3e 0xdbc4b7859701b2 0x1d4504837112b6) (w 0x21f445b86cb0a62 0xb5c61e8589107a 0x256a03ac94d09a6 0x36638c82fd06f2))) (q (q (w 0xbb41e280fb0a05 0x246a17ec1eb0c3e 0x23c428482fd05ee 0x25bc2c8895b01b2) (w 0x23c403a85891b3a 0x53c59286511306 0xdba03ac3bf12ee 0x311c38940d98b4a)) (q (w 0x2a4c2b28b1318d6 0x1ecc15e835e85fb 0x13bc170808d112a 0x2aac25681810182) (w 0x1ac406c895b17de 0x20f4517871f0e36 0xbf44b788b710fa 0x21f445b82c309a6)))) (q (q (q (w 0x2c944a68983107a 0x11206cc8f112ee 0x5b2022c3a1159e 0x5dc2e642fd8a32) (w 0x1f644c5849306df 0x2b7a1b8c06b1346 0x2c4c1b883798ad2 0x30f402282fd12de)) (q (w 0x20f443e88b707e2 0x25dc38d86b1145e 0x23c403a80d91306 0x1b2c592814f077e) (w 0xd0c36840758ca2 0xfc01e861e81b3 0x1a2427182c0829f 0x11562bc8454877f))) (q (q (w 0x1a52271c4430c11 0x1d22c3c1e90d62 0x124c2e740758e0a 0x9bc13c82168d87) (w 0x4ba368cc070e3a 0x2a841c240c18182 0x1b7635c82a706c6 0x124a370c56f131d)) (q (w 0x26845cd46fd8fa6 0x1cb600b8b8e8e43 0x30aa3accb730f0d 0x124c55642398472) (w 0xf4c30d44939316 0x1f6424943d38d5e 0x11c2249c06b1346 0x2cb44a9478996e6)))))) (q (q (q (q (q (w 0x10123d9c97d1286 0xb2c26847b7809a 0x253448389c30762 0xb2e5388713127e) (w 0x1d1c3ea804d1991 0xec42b78a3b1346 0x22dc41e893f129a 0x21ce33a86890e1a)) (q (w 0x125243dcc190489 0x252c4a688a31052 0x33a443d8c6c932f 0x21ee13c81af08ce) (w 0x29b444f84951279 0x12524cdc6751ae6 0x25b44b78835115e 0x29b46318872935f))) (q (q (w 0x266c2b2893f120e 0x1b2c4cb830b0596 0x21ea165cb25041e 0x270c1d88a950cf2) (w 0x1ecc44488431a9a 0x260c4a189531266 0x211c44388c312fa 0x1d432387090596)) (q (w 0x1d62165c705164a 0x1d664d785950b2e 0x13042de8c131889 0x2b5c1df883d116e) (w 0x241c1df82d70eb2 0x21f441e8977125a 0x1d664968c65116e 0x3534332831f1135)))) (q (q (q (w 0x35cc54886a7092a 0x1d6433a88530cea 0x2c9429887090616 0xb2e165870500ea) (w 0x33cc33c824d0c15 0x19ac0da81f306aa 0x1d6c3c8879313be 0x119c3ff83c9030a)) (q (w 0x22244218d4d04f2 0x25f44c189430dfe 0x14c416588871186 0x2c9403a8647041e) (w 0x38c54b42cb8e0a 0x1c823acc4d10996 0xb24267472198ca 0x1cfc37983ac8f67))) (q (q (w 0xb4c0e4832a90a7 0x2e6c3c8816502b6 0x2b5c632871f18da 0x21ce158833b077e) (w 0x100a43dc3cf1511 0x2ac05288a7079e 0x1c7c39f8720932f 0x1c424cdc5ef145e)) (q (w 0x1a2c30589af84b2 0x27f65a8893e939f 0x21cc48d82f7120d 0x1a9c16c8355116e) (w 0x278c0a7871b0e3e 0x1c143848b25145e 0xcfc2a242d98596 0x1cfc4e78a911a46))))) (q (q (q (q (w 0x24f44bb892b0cea 0xb6445988791072 0xb2c3828709164a 0x1c146d880750c8e) (w 0x110434640758596 0x164449d42cb8c1a 0x1d1c3db42d9926e 0x131e26386f88a8b)) (q (w 0x1ede1a583630709 0x2a8232dc01b0cb5 0x62a439c2a70d72 0x5044ce418b832e) (w 0x14846cc414197c2 0x11602282fc8a43 0x258205ec0bd01cd 0x254a073c95d07e6))) (q (q (w 0x178a51dc94f07e6 0x702520c579093a 0x1c144bf41c1847e 0xfcc42088bb092a) (w 0x1c141bd423f80ea 0x8fe03a823f092b 0x1ef2022c5ef0089 0x6dc6c94a479a62)) (q (w 0x291c38e86f904f2 0x39c25685a107a2 0x1ac3f38572948f 0x119c5a58a468fcf) (w 0x83c5168a25078a 0x211c2f7864b0c9a 0x261c35088c3110e 0x11403a8a3b047e)))) (q (q (q (w 0x361a022c0750c96 0x28c44c34a2585ca 0x11603a823f008a 0x9b211fc70510ed) (w 0x1c7412a8c5b0876 0x8fc0b386cf0d9a 0x21e4459870f0e22 0x25f44bc867f1072)) (q (w 0x25e43828cb0847f 0x1d4022823f04db 0x8fe1f98970808b 0x1c4413882551099) (w 0x15a42b586d30d9a 0x16542cb8a350b7e 0x291e4be896d0cfe 0x165c1df8c630f11))) (q (q (w 0x220442088bb0b2a 0x24244bc8987092a 0x209c426478992e2 0x28d42b4856b18c6) (w 0x241448c85950b2e 0x1be252bc3f312da 0x1d6c3e28a2d0786 0x165c157869503e2)) (q (w 0x247c2f786a10b2a 0x230c4be89751216 0x16245e28a57110e 0x9b20f8c51707e2) (w 0x28c44be426d87e6 0x1e240f8826d84da 0x193432580450616 0xe2454c41f180ea)))))))) (q (q (q (q (q (q (q (w 0x1441ea83c30262 0x28943ad87490f8a 0x221c107871d04f2 0x165c34a8a2d1186) (w 0x25d446e890b0b2a 0x291c2f786a107e6 0xc2c3c4826d07e2 0x192c32681f109ca)) (q (w 0xdc20f8c075008a 0x2c4c4e783d305ae 0x36dc4ae85ef077e 0x22044c3897912e2) (w 0x1482136c8bb1082 0x12521b8c70f0a9e 0x9b460a83f3148e 0x192c1f8804503e2))) (q (q (w 0xb145b2404580ea 0x282422c40758e22 0x139c38d41f18e3e 0x1166088804284db) (w 0x17a224ac6f7109d 0x14b44c145218356 0x187c17186f88c97 0x22cc4cb889e85c7)) (q (w 0x317419d8b0c8c9b 0x213e6d689868f13 0x258448f84ad14ed 0x33fa4cbc93312a6) (w 0x2412512c0170032 0x10fc2714a478bde 0x24f433a8a6c89c7 0x2c944bb897d1296)))) (q (q (q (w 0x2a5e353893e94af 0x239449f8baf121d 0xdce1b989229533 0xc3c26c8c8708d9) (w 0x15dc28d831909ba 0x2a8600f811e88db 0x239c47e867515a1 0xec46e54aad929a)) (q (w 0x247a54ccaad1532 0x2a644c188f5175e 0x11b43228643061e 0x2a660228303008a) (w 0xc3c1d88ac51209 0x252c49e897d0cea 0x11b454c88ef12ee 0x11b602286450c86))) (q (q (w 0x1c6a54cc3b11141 0x4aa16cca9705b2 0x2b3e4918a97861e 0x2a6456cca971259) (w 0x114322846d159e 0x24fc5d78bac9533 0x19143218a9911ca 0xfac48f4a99808a)) (q (w 0x2a6449988f50606 0x190c52b80450c8a 0x210c56c4a57808a 0x249254ccced078a) (w 0x295c54c8a97080e 0x1a9c022864508da 0x25bc2c8899a880f 0x20f443e88b712b6))))) (q (q (q (q (w 0x2a6416c8407125a 0x190c322846d14ae 0x2a1c67642d9808a 0x25841e78c02880f) (w 0x250c37f84071b7a 0x11432182d91306 0x24aa16cca5708da 0x191423682d9152e)) (q (w 0xb660228727008a 0x2712203ccc111d1 0xb62236c8fd195a 0xc3c02242d98e0a) (w 0x28ec59689408c8b 0x146c26c499b87e6 0x2c5c4b04a578aee 0x261a543c9871286))) (q (q (w 0x266c07c46a18d42 0xfcc22340f99ba6 0x266e16c86450c4a 0x192416c870501f1) (w 0x2a1a07cc0451336 0x192416c8705153a 0x28aa4cdc0451336 0x2a0c38283c510ee)) (q (w 0x11416c899b01f2 0x84382869281f3 0xbf63248deb05fa 0x137c065831b1ab1) (w 0x193c38286930042 0x26e4285864505b2 0xbf402280f91336 0x11407c864505b2)))) (q (q (q (w 0x25e419d8b5a81f3 0x1914482870512ee 0x3e44be892b05b2 0x299c37b84ca81f3) (w 0x238c49088cd0762 0xb660958abd1246 0x2aaa17ec12b1255 0x258427c831b8bde)) (q (w 0x23e453c88cc8c8b 0x1926666812b1bae 0x23d24cdc33b158d 0x24b2533c91f07d6) (w 0x15943244a878e0a 0xb62322cccd0c8a 0x333428a840b0aca 0xb6627c86450e06))) (q (q (w 0x25d44948c4b1205 0xc0c18c82fd05b2 0x3e4393830f062e 0xc3c18b8dea85b3) (w 0x25d411f896c85fb 0xb6616c82fc847f 0x23a2205c2b11555 0x1c145564645958e)) (q (w 0x19264a5830f062e 0x1bc437786910d91 0x2a7627c86f89533 0x23bc46b80251279) (w 0x266c4744aad920a 0x248218dc31b11fe 0x266e47188cd004a 0x13e4556831b11f2)))))) (q (q (q (q (q (w 0xc3c18b831913ee 0x1c94324830313de 0x252a18dc2d901f2 0xc5c04746499476) (w 0xc0c18d808f861e 0x17bc18189968637 0xb644fb831b12fa 0x287448840f981f2)) (q (w 0x264c48b42d99292 0x7e60fc8ad68637 0x2d42398c4b90e61 0x10cc69b49978b22) (w 0x127e219849e9477 0x752104c20917fd 0xac46b34ac78a0e 0x5a62fd8168959f))) (q (q (w 0x1aa20aac2b102a9 0x176c43946a98bee 0x21ce00d8a248bb7 0x27ba452c2c31149) (w 0xf9c06749ef8e4e 0x5ae054816a819f 0x2272512cd731675 0x1aac503489d9ae6)) (q (w 0x120e5c48482940f 0x31aa249cb890925 0x41c6ca4ad99712 0x1a56dc2e90212) (w 0x13546c440078b7a 0x986356826095bf 0x270203ac02b00e9 0x1332573c68303a2)))) (q (q (q (w 0x159c2664b0b81c6 0x2aac4af4b0d81c6 0x3e449882b112a2 0x2c5e07c897b0bde) (w 0x5c00d80190fed 0x2ca6183812a8fef 0x244a16cc94505b2 0xb64181840b15d6)) (q (w 0x243216cc2c30b12 0x2cee67e8b378606 0x248c59d83191199 0xb662c482d9124a) (w 0x2c5a59dcde71265 0x102c49542d985b2 0x25f25a3c94b12b2 0xb642f7892b03f2))) (q (q (w 0x190c2518a4a83f3 0xc5c23642d98e4a 0xc5c322446d92a6 0x191619d82b10816) (w 0x128c18b805507dd 0x19142364a4b8a4a 0x190c52546458586 0xc0c2dc4a4b8632)) (q (w 0x250c52586a10e46 0x11b432289611582 0x7e42d385890586 0xc0c27c41f9962e) (w 0x248c49282c31556 0x43a0fccb4703f2 0xc0c48c4645862e 0x162418c88d719fa))))) (q (q (q (q (w 0x7e42f789591296 0x102c4af41f9962e 0x25444bd89310bde 0xc5c095440b83f2) (w 0x102c18788f90e47 0x1c7c5bf87208817 0x25cc44288bf108a 0x26244af84ad1852)) (q (w 0x24c46d7895112f6 0x29dc5df440b8816 0x291c47e88ff095a 0x336066891e908b) (w 0x22a45fc19f0b91 0x72c10e4931820e 0x25463a28a7f009e 0x1cda141c3d10505))) (q (q (w 0x1c24205495f8576 0x30fc282440b8df6 0x104c22584a892e7 0x298c5964413882a) (w 0x19d448344a9921e 0x242c56688dc92f7 0x292e485891f055e 0x29de02380430a09)) (q (w 0x20f443e88b70f0d 0x252c5a8894c9583 0x2414551890a962f 0x25f453389329547) (w 0x24b41f588f094cf 0x53425489fd17d6 0xc5c1818a67162e 0x1c1438480f90b12)))) (q (q (q (w 0x12a464e82fc8953 0x246217ec40b0e12 0xabc537440b819a 0x39e07389588953) (w 0x23e2150c2a10f6d 0x2cec4954845908a 0x7e4187884493fb 0x7720fcc6fb0e12)) (q (w 0x9446e426584ca 0x254c4a1890b11ea 0x169438480f8908b 0x18aa07cc2fd03f2) (w 0x25320fcc631116a 0x2fdc49f42fd8d3e 0x6c00c8a76916b 0x250434f893e94cf))) (q (q (w 0x22d655a88b49283 0x2c5e1d881cf11c9 0x253a596c31700a9 0xa2c31642fd85fa) (w 0xa04316428b850e 0x11f43154285850a 0x298400c4b3b88f2 0x24bc590891c94c3)) (q (w 0x2d1e3608d7a9643 0xdf41e786f31509 0x2d2e1c68608950b 0x26225b2c1ff0c5d) (w 0x24a24c4c9810cea 0x2fc447a41fb83f6 0xdf44784b8f9216 0x2ea64bb895b127e))))))) (q (q (q (w 0x25ca55bc481156d 0x330a4b9c3c507ee 0x2bcc4924bad8a3a 0x28a44b04bb99242) (w 0x10e42e34a299286 0x26dc51d4439887e 0x674243425184a2 0x242c51b891e833b)) (q (w 0x25f2243c96111ba 0xa940fe49b79456 0x224c651888e83fb 0x28ae15486e8854b) (w 0x25bc4818cb311d9 0x2d963208b64977f 0x116c0ba81251119 0x2fbc63985c70b92))) (w 0x12b45898aaf180a 0x1758aca 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,92365486776373),(7,15089733908562725355524),(8,8302039254095380144290),(9,831929559864841930209755471897),(10,970578844264804520998457384985),(11,113261375897747),(12,113261375938718),(13,113262785314974),(16,129758010237125),(17,1080970574069645424),(18,382846104058011673),(23,1153058409308496073),(24,382836208453361689),(25,1152956143317164065),(26,4665206774905060600029083534082076),(27,106663500726279),(32,106663500726409),(33,106663500767378),(34,136355080093915),(35,109414427410578),(38,145138219417609),(39,145140366901257),(40,145140367032329),(42,11275534473),(43,13423018121),(44,13423149193),(48,1677910021),(53,15089778950057228369924),(54,277330609097560008754959876102),(55,963883583378350243),(56,7248076835),(57,77380144857966262831644828),(58,20771378177042071702229884386209472528),(60,13691617436),(69,30240126844950),(70,14942214005766452543494),(71,1121528264047149238),(72,50583374045257),(73,990910679572381799),(74,106663500832914),(75,106664373272722),(76,113812473921682),(80,106663500726277),(81,33538124881958),(86,117269973957713831009583108),(87,68726658179163),(88,6913007695),(89,382836208453320729),(94,10182981076687983411221),(96,229701174859825171),(102,131953609990198),(103,69823768117495332001464478),(104,7896161325634938699844),(108,68725181423645),(114,10182836931263069331474),(115,131956832125014),(116,10182981059645553156114),(117,10182981059645553180693),(121,968391031027835033),(123,1080990367426560146),(124,136904634491092),(133,84023812842954239150112792),(134,10256777031044749778962),(135,131952670105653),(140,968380583385489559),(143,819742003801809042),(144,38882069049839374748392625251593453572),(147,878300893853974677),(149,123157383282747),(157,72846377827951733141856409),(158,15121510078609214046209153087049875460),(159,508953492304863273),(160,963146972382850174830203944964),(166,1035930181091246174),(167,6913015815),(170,68723436593172),(180,463899901496205347),(181,33852800861986789043453958),(182,1013430327178862788),(183,9445818436616130519200),(184,8855392020768249675860),(186,4612122919274128515118),(187,270367),(188,52228882898952),(189,1270064574820999191),(195,69521425950597087592038558),(197,1153044112771252383),(198,8892344075504383033497),(199,123709890977964),(206,18777313034753681551416683047986184196),(208,1297054836638056472),(209,1297089471455674396),(220,4021750538374968844313),(221,1342132618984276011),(222,963880279742406727),(224,1058448727910678691),(226,8892402604704668139686),(233,10773132750418941878306),(234,1013430327178879174),(235,1080966172667265079),(236,8265096218102433816648),(237,18611139245451484388492640042694541318),(238,98967590576290),(239,98967590600869),(248,18444864068848583629472182061162954758),(249,10846928735012546469922),(250,10847144907794660253730),(251,10847144912193109418018),(252,1044962120969011358),(253,8264979113517006028896),(254,72846562137745039782396073),(257,409874300838453321),(258,71939609590682877617750162),(260,8523364145387386757278),(261,819750800968704162),(262,1085498367583641769),(266,391847256133115929),(271,463905399389888520),(272,1053944575775580218),(273,562984042241630250),(281,106663500767381),(282,116560783286356),(284,71335294173754012357468323),(285,1058459173606678686),(287,131956832206944),(288,102266125508775),(290,46734747664413),(291,1541591888941272553707278082113540),(292,7896044216645155479575),(296,3320792278522405650501),(304,2535576055487524739163338091577348),(306,130304208838818),(308,117661972267091),(310,60478978678855),(313,4058747614811375788087),(321,60480052453443),(322,127558852419759),(324,15704490083),(325,127558852403371),(326,7896026217646117584958),(329,117270416607518954876960772),(331,62127776063529),(333,1369121227842879528),(334,1369155862660497452),(335,1369155862660481064),(336,9445651802879356674208),(337,1008923978503004246),(338,12080971793),(342,1080961229026328744),(352,7248601156),(357,901257829432726516781994573860),(363,843823),(364,9187564045975026213039),(369,3800470677032324751383),(375,32439284318230),(377,1245189),(382,1080992567657357396),(392,15033155601),(393,53881573138485),(397,1008906379471880251),(400,34638576132137),(401,77380144799411771899830473),(405,737844302162181460226912567322),(406,20770729060696013753853394523672068100),(421,13691756731),(424,13691756725),(438,1053941280126369860),(439,53332622835743),(440,7859218298441441452140),(441,954865387798429759),(442,77380144799411771832705225),(443,7969961827023786885278),(444,8389402701),(445,131957100691550),(446,3800470679781305147433),(449,12080005125),(455,45084607799346),(460,698225990808482368784529850389),(461,54832805004209218390840193327301165123),(463,15052921508301967499330),(465,115708633899865784369771796588578694283268),(467,68727060471853),(470,562996688169050185),(474,11953868503918762827842),(476,9445818456959444656281),(477,1008923976758190138),(478,112163609419970),(479,8389451853),(480,116561924366530),(481,1468225710895726663),(489,56631426211919),(490,12027664488512367419458),(491,12027736546106405347394),(492,12027736550504854511682),(498,837768498012176421),(501,56628808704041),(502,1035941177416278210),(503,574473699433001613256558190728),(505,8389533799),(506,508966138030923824),(509,12961514573075396092700485439597887492),(510,423388398255448090),(515,963886879764799528),(516,127006881923166),(517,131956831862838),(521,594281344819634416248291901576),(525,9445818464107209818285),(530,8892389116999288537254),(540,53332622811205),(547,1080966177231274108),(550,633897843965326329546490314912),(551,508967238280912973),(554,71334925378498971968291012),(556,968380583385440407),(558,62129655504975),(559,81915763957768),(560,30830375736082308503060484),(566,1121512867528081467),(568,2089281330793464594269274963492868),(569,9445818463007429746864),(571,963870382325751862),(577,170157302256692429612278710131862196502532),(578,4095600572761775923226),(579,7896026217646117584934),(580,68726725238869),(582,46734747705364),(584,12396644407632502292552),(585,1248973776296091386660318682958286283830509572),(586,463918595945455657),(591,1486240109874995269),(594,1008921229322191048),(595,1080978823360118984),(596,382838957366747161),(597,1080987069898653896),(607,120895902762751938202714130),(611,441399496283668516),(617,68726054101069),(618,68727060521005),(625,6577430605),(629,14462751801482010001480),(630,28715198309644372872994824),(635,47834259308575),(636,102266796671027),(656,9445746397716005126301),(660,810737553594581141),(662,8634085149369223168093),(665,562999985361608757),(674,14462607681895216250904),(675,1008922877246545978),(676,8486511197883152646246),(677,68725315903517),(684,2271830445472209030954462866440196),(702,68726657867829),(703,56628406009901),(706,37783101236977822825758724),(707,6912598057),(709,53332421566534),(711,3579060206902641614873),(729,128106796474565),(730,131957099831405),(732,102266796212287),(736,11216124824165680447496),(737,663631),(738,121510263562434),(749,8892389113150460780705),(750,12281937944),(768,68724644552745),(778,1393950398656808399067026775367510177429372932),(780,960679252996409779283183140868),(785,8265096208206829166646),(786,1080966177231274096),(793,68725987041360),(802,136905304268853),(804,131956832108628),(805,1053965472334954589),(806,126458200129553),(813,1008919577906888800),(814,3959873574),(815,32989308690473),(816,90069069184355891866329122),(817,62129789821002),(821,817073675336435017756311044138),(841,16108069098),(842,7382818854),(843,15906717853),(844,963886876812124182),(846,71939388288306286689861830),(848,131949717741671),(852,58830784684073),(865,831929559901807478700528697376),(866,7181082669),(872,3154452516),(875,1080992565912174650),(876,1053968768722395188),(878,633898146565729629323939766447),(879,72846525401904322818277536),(880,68725181472797),(881,47834460635158),(894,14315177848892333588552),(895,128658296504431),(906,1564782),(912,2535541384400937838110422790619140),(913,136904231518267),(918,927837192025522216),(919,7382769751),(920,14351958748145626693636),(921,14499438098204019703812),(922,7584047183),(923,14647012050793696116740),(924,113261375971486),(925,14794586003383372529668),(926,14942159955973048942596),(927,68726054035529),(928,14794631044877875544068),(929,15089787958356128956422),(932,3252489),(933,1071983719337287846),(934,1035941177416278213),(935,14610163604140780027908),(936,14794640053176776130566),(937,14942204997467551956996),(938,117571356758811707972272146),(939,495452589698654230),(940,15287846144530282596244116079808397316),(941,14610172612439680614406),(942,3186987),(943,20770729053268071102268319071845089284),(944,1947346557762028715567063146561542),(945,1071983718733037726),(946,8781695141206379839646),(947,3252501),(950,3252503),(951,213310087823369),(952,3186971),(953,3219739),(956,3691397151),(961,7584178244),(962,103366241058837),(963,1582216129875072045039775274549252),(964,62266542709692423493099581),(966,34088551882774),(968,3219755),(969,3219787),(976,3219805),(978,3219773),(981,32439150157865),(984,193137688850243785514731831302),(985,3136315825087020687397),(986,106663500726289),(987,9445651802879423799456),(988,3219781),(989,3252549),(990,2089281327771555914135819929124868),(992,3187015),(994,3252551),(996,3187019),(997,3318091),(998,981891382267494490),(999,873800593164091450),(1005,62129588363351),(1006,1035941175671111782),(1008,927837191354384408),(1011,2515256503451195987853398637674500),(1012,12214247429),(1013,47832715681817),(1017,11419230534481782016249010021600059365858983673860),(1019,927851486079336520),(1022,1053948976305422442),(1023,14462675234789779685392),(1024,106663500726396),(1026,873798394140835894),(1027,1153058409979584713),(1029,100065961246871),(1030,391843406298685460),(1031,14462675240287337824262),(1033,3557056532),(1035,954869784503271508),(1037,188186834760201105790816354310),(1039,7584178218),(1041,127006881923183),(1042,188421),(1043,7583752239),(1045,14352066847730554765318),(1046,14361993221),(1047,3579078225700002914329),(1049,963883581633183830),(1051,237711691546853571082783424518),(1053,59380540481577),(1055,68723436593193),(1057,7181492294),(1058,7822320306145646018684),(1060,391858802078965798),(1062,569483248557709473859642834972),(1063,131957099823140),(1065,68725181620297),(1067,68726657818665),(1069,118761551593629),(1071,8043600154838470156311),(1073,65289853509024612403929224),(1075,65289853509026811628535944),(1077,1035950523265114306),(1079,7248633924),(1081,8855364992571938938989),(1083,131957100691567),(1085,3800452665382795665433),(1087,1080992565643952187),(1089,8634085152667758051421),(1092,7181492262),(1094,23575750731575332442406918),(1096,2089281327771039405301756061679620),(1098,2089303612203088261587729672962052),(1100,210470662604424519479910858758),(1102,2190737947072354134568794595860508),(1104,126452226678852),(1106,131945355190313),(1108,127006881046583),(1110,981897980142665818),(1112,999917878961954975),(1114,8633977015148269445156),(1116,113261375897724),(1118,113261375897751),(1119,436900847075696665),(1120,1013430876733087897),(1122,1080966173539803194),(1176,391843407708078099),(1184,1080992566852051016),(1192,64469099436977683058063609892345872388),(1199,119988322814695694584037380),(1209,67103315453395321059803161),(1213,1053941277240696884),(1220,136355146301549),(1221,14462598659850004201478),(1222,1582191371073917402547305542893572),(1223,68725651234845),(1224,1040455223880638665),(1225,7382458423),(1226,12433456811741953523718),(1227,58830785093719),(1228,837761893560393765),(1229,60453153926215184675192885),(1230,14351864145614343290884),(1231,204805),(1232,68725986779165),(1233,14499483139698522718212),(1234,8486466154186136076370),(1235,127558852591727),(1236,463904850171019305),(1237,391847256133091353),(1238,810733705035440277),(1239,68726724861989),(1240,68726859587658),(1241,1035950524204638402),(1242,62129789820970),(1243,126452159594566),(1244,1121518367436087446),(1245,1769969080590188548),(1246,53882177364018),(1247,972895730032459922),(1248,7248601124),(1249,53881774612516),(1250,68723436593188),(1251,5302198277),(1252,1121528813870391512),(1253,968391031363518614),(1254,6107602949),(1255,8389410861),(1256,52232104517640),(1257,1040449724912836774),(1258,5570592804),(1259,1040449725718405270),(1260,3557179397),(1261,973047168040435299358265622532),(1262,5839142991),(1263,3252519),(1264,6912770084),(1265,843781),(1266,495452590436900937),(1267,68725987041340),(1268,7584145470),(1269,1826878),(1270,986406529182982294),(1271,9187564039927511023817),(1272,118761684983831),(1273,6510305342),(1274,136904768757976),(1275,136904768757975),(1276,495452590436966473),(1277,990910679573176515),(1278,131956831895610),(1279,5839167493),(1280,130857454854183),(1281,58830785011785),(1282,6510272574),(1283,2251612398473254804894584372510724),(1284,647230),(1285,1085495069049020623),(1286,990910679573176521),(1287,8523395679932774949014),(1288,1153058409979510985),(1289,1080987070099226717),(1290,1826926),(1291,128651249950725),(1292,6510207008),(1293,136905372786904),(1294,53332152901687),(1295,170157301891495157497078416101100096634884),(1296,1071984270166909129),(1297,1071984270166646953),(1298,11953976594708134690852),(1299,6912786470),(1300,963880279742406694),(1301,9445818464107210014893),(1302,7584145478),(1303,6912983119),(1304,7584145502),(1305,30240126828564),(1306,8389533788),(1307,391843407708078105),(1308,1085498367583789254),(1309,1486237360290619461),(1310,1884165),(1311,508960090515644448),(1312,77379554490088964776108233),(1313,18611342128974990463307539328226426886),(1314,549711876443434446675173130396),(1315,126455917600820),(1316,8302007728900203421846),(1317,6715425574334409383972),(1318,1957982),(1319,1040449724912705686),(1320,968391031161823382),(1321,50583239729188),(1322,1071984270166646959),(1323,1121520016971964612),(1324,1153024870512320663),(1325,328785314934104084),(1326,55012766376997380338499636),(1327,328789163828871193),(1328,8892375605648972603550),(1329,1053942376752324662),(1330,29140413915156),(1331,8191322755908301471890),(1332,170156637581812646928428209682656945815556),(1333,423386199232077855),(1334,59380205264969),(1335,382838957232504857),(1336,8389484636),(1337,463922444504809545),(1338,47834259382345),(1339,999917327796682898),(1340,414377900465627161),(1341,414379000178581529),(1342,5192853998051100365851717953306644),(1343,14315015698961427202052),(1344,1071983719337238697),(1345,1121520017173307590),(1346,3800421132487614603289),(1347,120409006358586),(1348,423386198426705945),(1349,32439150026777),(1350,51682885648415),(1351,508967238280945737),(1352,8389484604),(1353,68726725288021),(1354,7181344845),(1355,136904231419963),(1356,5192893615759947158607380237107373),(1357,10404224894390134603803),(1358,837769598329438290),(1359,62129588412503),(1360,878301993499820183),(1361,131956831846452),(1362,7584178270),(1363,1044962120432017571),(1364,1071983718196240547),(1365,53881908928562),(1366,69520614136210963471056981),(1367,50583374045204),(1368,50583374045252),(1369,9445746397715199426653),(1370,8389484580),(1371,8892393620595224207441),(1372,50583239802953),(1373,423386199232012313),(1374,1008908583193346100),(1375,32988905938964),(1376,579387977797812130688010534940),(1377,60480052191267),(1378,59378191736873),(1379,1013430327111753926),(1380,508960090515800137),(1381,495452590436704297),(1382,382835108740366361),(1383,562982392571445274),(1384,59380540547113),(1385,7969952760442783154212),(1386,77380144848943669944123561),(1387,68725651234869),(1388,309514329740872972942853586948),(1389,2089303614319446441790814719967236),(1390,423388398590812185),(1391,117270416697594796721700868),(1392,14832083004),(1393,14832083057),(1394,46734613487686),(1395,62129319616557),(1396,68727060914268),(1397,6308716599),(1398,8892402629997261234345),(1399,1121528264248836296),(1400,7584178212),(1401,60480052453449),(1402,50583642480713),(1403,1071984270166532259),(1404,999917329072120009),(1405,8892371098751414689994),(1406,1053968771004825724),(1407,1040453574143418569),(1408,50583239729172),(1409,831929862539108766377941991472),(1410,8560293671679284551816),(1411,1153018272368410685),(1412,68727060938832),(1413,414377900465627165),(1414,436895898602479645),(1415,123709890928812),(1416,436900847075713049),(1417,68725987065885),(1418,14832083052),(1419,7379454280955094016037),(1420,62128984006692),(1421,32989308690468),(1422,1582161660512826952449269436645382),(1423,307032101584110996091390001156),(1424,8855274924974350516262),(1425,14351918195407746891782),(1426,15705358435),(1427,1121517267924459668),(1428,1121519464799961147),(1429,1153058409979502793),(1430,16711352457),(1431,423386199232225359),(1432,5838979103),(1433,5838921759),(1434,463922444504735766),(1435,136901680382006),(1436,32989308706842),(1437,127558852796623),(1438,8892402627797768020144),(1439,6510043167),(1440,123159933796447),(1441,819742003801809045),(1442,981901272838471763),(1443,1058473471284469929),(1444,118761685827679),(1445,59380205248579),(1446,6510010399),(1447,7382769755),(1448,7181492318),(1449,58830785093723),(1450,68727060783189),(1451,981901275388715101),(1452,29140413980717),(1453,68727060914236),(1454,68726725288027),(1455,12629004730224578821920678820347691012),(1456,6107619398),(1457,188181697009966716149051817988),(1458,8781690621113876734121),(1459,418867754251468829),(1460,1801492629721169948),(1461,562979093835128857),(1462,61026586738735),(1463,51683154124822),(1464,68725651185693),(1465,68725986730013),(1466,132507057873052),(1467,62129588101175),(1468,127961291594075644193300841144209903845382),(1469,6912884786),(1470,50583239802957),(1471,53332018872397),(1472,68727060832333),(1473,67103352950425747769720981),(1474,151099661696032835897648551077282467414022),(1475,53881573171253),(1476,6510329873),(1477,56631425884198),(1478,3468397758508429402131),(1479,810740300225806434),(1480,109958746873863),(1481,16711122998),(1482,14647124667723489001476),(1483,1703910586891928834940339568640004),(1484,7181320242),(1485,1582216135013560243774555336785924),(1486,1080992568462663776),(1487,328789163828887577),(1488,1008921229187940551),(1489,9445818463007428960337),(1490,3959873558),(1491,53332421550100),(1492,579425459516293085669589008439),(1493,54429852540964),(1494,9445746397716005167257),(1495,58830784749609),(1496,88859811120687052333850632),(1497,1085496718383702214),(1498,70126220942336723674374345),(1499,563003286044123209),(1500,7896107285735126392890),(1501,436900847008981065),(1502,131949717741675),(1503,8634085131779922862176),(1504,53882177216562),(1505,58829979541554),(1507,20771479586608467004649132729946914820),(1508,7969952760442783154217),(1509,1121528813467656393),(1510,1153058409375523029),(1511,6308716575),(1512,119855089721439),(1513,2515296122368746694291070814126084),(1514,1121523315708190921),(1515,12027736557651680100423),(1516,8523395678282567352406),(1517,98967321804837),(1518,6198790602642570936341),(1519,53332421550153),(1520,14351949740946371952644),(1521,50033483989069),(1522,360328106927792153),(1523,7181156399),(1524,61028734484559),(1526,46733204037661),(1527,51682885672982),(1528,59380205002793),(1530,1153058409308414153),(1531,59379332751396),(1532,136904902000664),(1533,3579091728801565548576),(1534,6510313551),(1536,50583239565331),(1538,51682885673030),(1540,2751758353),(1541,2751758343),(1542,1040449724912951449),(1543,10268672054),(1544,53332153114646),(1545,51131250548765),(1547,9445818463007429755053),(1548,14499523693536048365572),(1549,1071983719337238694),(1550,12212095882857438904326),(1551,1085498367583903945),(1552,46734143701000),(1553,1080992565509873716),(1554,128654940856372),(1555,423386199232012319),(1556,6912925775),(1558,47834259382294),(1559,436899747228803103),(1560,68727060521013),(1561,14757800630218742456355),(1562,14647174186978827886626),(1563,6308945927),(1564,51682885148691),(1565,2089298664070889265111775794298884),(1566,68726389317673),(1567,83015275585544),(1568,684630158635835400),(1569,463904850439495721),(1570,1947341606001797778061369811271684),(1571,269893900405549592242462785540),(1572,1393927258292580415225663574009109884010889220),(1574,34636696854536),(1575,436896997912944648),(1577,328785314934104086),(1578,563012083210625065),(1579,8633895980595573243964),(1580,7584178238),(1581,7583703087),(1582,927840490963058740),(1583,68726724976685),(1584,122060287959063),(1585,8389042221),(1586,8389091373),(1588,423388948615307290),(1590,14462598669197799194630),(1591,85232590967013041462542359),(1593,5839142919),(1594,100617393963032),(1596,900829332249911304),(1597,91882531750321765860360232),(1598,58829979705394),(1599,486439892214521897),(1600,8892393620048757522607),(1601,999917329072070806),(1602,8892398125847408255189),(1604,29139809910792),(1605,3557105671),(1606,1071983718196240559),(1607,499942994246705177),(1608,53332622811168),(1609,121504423960629),(1610,91882531741305218944827432),(1611,120960574849045),(1612,51682885574723),(1613,9777116656828877504516),(1614,136905372655817),(1615,13624737989),(1616,60480052076579),(1617,3557105681),(1618,999917328266616985),(1619,62129588314185),(1620,7583785007),(1621,7584202769),(1622,954862088324022309),(1623,14315105791298295660616),(1625,62129588052009),(1626,382851053202612249),(1627,1297089475482230814),(1628,1013430327178862740),(1629,1663350721258835474842090330963972),(1630,616564567795119657949796556948),(1631,382846105198862361),(1634,328785315336847385),(1635,328785314464317460),(1636,101553901350688712183808008),(1637,4021872127317698371634),(1639,8892344074404938490016),(1640,1342130966160039973),(1641,69521462848593782441025686),(1643,1085496718383702182),(1644,6912958543),(1645,8523364145386782736542),(1646,47833655304214),(1647,30239925592086),(1648,1085498917339250839),(1649,1076489519061254295),(1650,1040449724778799287),(1651,17115392637104586048578121610167451652),(1652,1927017100693637863179502787624964),(1653,5503361059),(1654,1121518367436087494),(1655,59377654865956),(1656,1071983719337189542),(1658,382851052867067929),(1659,118209782268063),(1660,7969961822627082551445),(1661,1013430876867567764),(1662,423386199433338905),(1664,1724175665335251888982071854546948),(1665,14124447072712326717601454937149063172),(1666,2089320948200227010608081496227844),(1667,495452590437032015),(1668,59379332751380),(1669,1751954682080706564),(1670,72846340961471986796920994),(1671,1085496718316462281),(1672,3431477241615011430436),(1673,445903097857089556),(1674,68727060840484),(1675,563000536661114930),(1676,68725584338964),(1677,30239925461017),(1678,3691397167),(1680,68725584339004),(1681,68726724976693),(1682,831929559901820997195992203296),(1683,7584014415),(1684,1040449724912951465),(1685,7584096335),(1686,47834460561437),(1687,47834460725325),(1688,53881774465043),(1689,188185324230183448801647394820),(1690,68727060832341),(1694,6107619390),(1695,3800358079344857653273),(1696,213307940339721),(1697,1513271053890756684),(1698,77380144857966264442429647),(1699,6107619350),(1700,4899495972),(1701,8892402629997260054577),(1702,7181492286),(1703,382846104058011668),(1705,562979092895604761),(1706,6107414559),(1707,62129319837744),(1708,7969952814327376576658),(1709,463920795237367881),(1710,56630956449865),(1713,47834258989081),(1714,72846304040963891955007624),(1716,32989040255012),(1717,53332421337143),(1718,7382720599),(1719,130305551278274),(1720,59930027982901),(1721,884741),(1722,8892344074404938457248),(1724,927841590474686518),(1726,77380144799411771899814089),(1727,1035947767908507733),(1728,1121517267924459716),(1730,59928887050277),(1731,11342413878),(1733,98531217871280312601346114),(1736,9445818464107210014889),(1739,37386952409108),(1741,8892402629996791333040),(1743,1947341606001797800579367948124164),(1748,7181205540),(1755,1080987070233444447),(1756,1035951073959657567),(1758,123159664623711),(1763,563008783870500905),(1768,72542412176389830355599380),(1769,16108044397),(1771,963886880972759098),(1772,1080981572541087827),(1773,131957099823172),(1776,8892344074404938457247),(1778,1008908583193346172),(1784,1053942376751988790),(1787,131957099831356),(1791,1053968768857079932),(1795,128658296373316),(1798,131957099831388)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2421387 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x309a5e2c03b1639 0xabc55545938b26 0xec371886c97d7 0x41c6164bf3807e) (w 0x337a5ffcb23133a 0x29fc39b8bff020e 0x17c45f54bff8e9e 0x301e0df820a9807)) (q (w 0xa4e26a829315bd 0x28d2533c01714cd 0x2b7e49789330a8e 0xb9a60ac3a109a1) (w 0x643fe4a019402 0xcaa3fec01b002e 0x7843174c27828a 0x198e34f86629857))) (q (q (w 0x23da417c4b5105d 0x3112616c90d1a46 0xd0c37c874f172a 0x29c454884e3058a) (w 0x2ad40e486c50be2 0xad406a82d09897 0x319e25e86f898a3 0x125e1f084970821)) (q (w 0x31ae25784ad12a9 0x13bc58e800b07ad 0x1d0c3e384ad17de 0x23e451b88cc87af) (w 0x1be251bc925121a 0xabc4de45ff8bfe 0x2c761c483d4937b 0x284245fc557117d)))) (q (q (q (w 0xf344c64a118e4e 0x1a040564c718792 0x26e44358500815b 0x137c6ac80cb003e) (w 0x6543a68cec803f 0x334c4dc40cb813a 0x153c6c0486b8a16 0x32e0658b4298ef)) (q (w 0x21ac3a6809d1685 0x2d166358b448e9b 0x133c643c3b11285 0x217c4aa4cb19a32) (w 0x25ac33a896690bf 0x298e531891e9983 0x2d165a28c6b1289 0x330e4ab84ad1291))) (q (q (w 0x2552666c70712dd 0x334e4ab89610aaa 0x3356499870912d5 0x32e2679c7071245) (w 0x2ec68b4cff8a36 0xb1c68586f88177 0x1d043b480bb01ca 0x9740b1844114fe)) (q (w 0x12bc690870f0996 0x12f425d8ce68177 0xabc37c878d05ce 0xb1e37b82ce81cb) (w 0x293c60f811319c1 0x1e3638389268ed3 0x293e27d819503f1 0x44c0888a610085))))) (q (q (q (q (w 0x33861f384ff0223 0x2c9a507c50f141d 0x2c8a673c4df08a2 0x2c4c30c8a1f191e) (w 0x29dc4194619976e 0x103e251840e9a3f 0x4e224ec49d10cd 0x2842078c0f10352)) (q (w 0x641bb41398a3e 0xdde2c48aea8353 0x1f82508c1eb0d29 0x70c62e8d790166) (w 0x89418582ff062a 0x6400b80410e72 0xbfc4024d378036 0x85438c87569a73))) (q (q (w 0x35e43f08a89020a 0xc2c17f831518ba 0x1d5e3fb87dd079e 0xbfc4c589db1af1) (w 0x1c6c6a3818104fa 0x28401b89dd1a7a 0x6400d80170f6a 0x8124edc599096a)) (q (w 0x11c38d8d3b8d36 0x354600b80190036 0x209c38883fb17ed 0x28401b802310e6) (w 0x6c00c80170f6a 0x109631d842487f7 0x59c25683ad07f5 0x6400b8023146a)))) (q (q (q (w 0xfee43987110036 0x15c4034848b1929 0x2c8c3d0879907f6 0x1ed401b88271316) (w 0x5c0118a3502ce 0x21cc388801b0032 0x6c00c80171a72 0x312c62e43fb841e)) (q (w 0x109469b830b0ffa 0x1ce41fd863b0556 0x11c3da80a1006e 0x167c00c801b002e) (w 0x276c45c8d510b42 0xfee2de87f70eae 0x89454c830b03b9 0xaac39584a30c8e))) (q (q (w 0x265207bc04101ee 0x1b3c21d849118b6 0x8c4398a350d9a 0x1ed401b8739084a) (w 0x6c00c8017008e 0x1bc422983c083bb 0x1cac2518d6506ea 0x167c0ee86c70556)) (q (w 0x1a6c38d85890b42 0x276c320862f0f9a 0x11c020873901ee 0x16f400c801b002e) (w 0x5c40083fb07e2 0x2cf207bc0190036 0x10520eec2ab0c8e 0x8a1bac4a30c8e)))))) (q (q (q (q (q (w 0x274c3ee83751462 0x1ce428785030b12 0x5c0238041117a 0x29da020c0190036) (w 0x20ca1e0c019002e 0x31720d4c0f70352 0xec42578cf50616 0x144c28387e1102e)) (q (w 0x6c00c80170352 0x169445680410fee 0x20ca020c0f71066 0x6c02080f70782) (w 0x5c4178d1e8083 0x172207bc0190036 0x2dcc0d4cbfd111a 0x3dc400858d0aaa))) (q (q (w 0xbfc6bc82af0ef2 0x27cc2db871b04fa 0x5c01b85310b1a 0x10432d801b0032) (w 0x1f7430b86f881ef 0x1a6c5c287630186 0xdc38e8a051412 0x6c00c80170f6a)) (q (w 0x1f3a1e0c2e705d2 0x1c243bc83c106aa 0x6400d80f70f9a 0xbfc6bc82af002e) (w 0xf0662e80410cb6 0x1f3c3fe82611325 0xdc38487051172 0x6400b87b50142)))) (q (q (q (w 0xabc1e08d1b0036 0x3dc3e682ff1af2 0x196c00d8019002e 0x1061858c5d0082) (w 0x1ff207bca671065 0x1dbc10f43c18e0e 0x4140838895133a 0x17e43108ca104e6)) (q (w 0x1bd417582e70302 0x61a10fc1eb0c3a 0x162427388331396 0x11c45e8b511086) (w 0x184c00c801b002e 0x313461e8618830f 0x12c38d871f0d62 0x1fdc3f085890cb6))) (q (q (w 0x272c5288a770a0e 0x28401b88bd137e 0x6c00b80470f6a 0x9ce020872d0032) (w 0x1f340c387050ff9 0x6c1398833096a 0x26a20c3c0170032 0x1bdc3798acb0e32)) (q (w 0xd861b082f484e7 0x31221fdcb870f9e 0x1e2400383210a66 0xfec37a83610f9e) (w 0x22f439c82f718ba 0x10439687b50142 0x6440281870982 0x1d6a003c01b002e))))) (q (q (q (q (w 0xad439b88911716 0x18821fdc6f50566 0x109651786af08ce 0x20ca0c3c18716f5) (w 0xf241e887f71396 0x1bd430f8047117a 0x61c020872d03d6 0x6c00b8019000e)) (q (w 0xd7408082ec8b6f 0x1f842db87370eb6 0x2b2c62e86b1061a 0x1bd415782bb0572) (w 0x1c0f58425030e 0x5c3da80a1006e 0x104396801b0032 0x61e6a683c0800f))) (q (q (w 0xd6c1ae84250eb5 0xdc17b8d7903d6 0x6c00c80170f6a 0x3da2dbc0410e5a) (w 0x1ac42c4875b0b42 0x16dc38e871f1412 0x6c00b87b5006e 0x7c438e40f78032)) (q (w 0x1f3c3c483210a66 0x6400b87b5006e 0x364020872d0036 0xd8440241f198ba) (w 0x1ac43ad835d06c3 0xdc45e87390d5e 0x3dc0f881870f6a 0x6c00b8007102e)))) (q (q (q (w 0x7ac21245b78032 0x185e3d7875b06be 0x1f843a7856d14f1 0x85c37983010396) (w 0xd6c137861d100a 0x1c6c0c2861703d2 0x7c418e81870b6e 0xdc07b8c5d01b2)) (q (w 0x10439687b50142 0x6c00b8007102e 0x161c39640f78032 0x1ce41b041cb8082) (w 0x6c00c8017117a 0x13342b285a284df 0x1cdc3f680b71a32 0x1bd42fc874305d6))) (q (q (w 0x9cc565821f084a 0x32840e5826f03d6 0x28401b8719030a 0x205c020872d0f6a) (w 0x6400d8017000e 0x2d441e0403781ee 0x201201bc187006e 0x7c41f580f785ee)) (q (w 0x1c40b80370f9e 0x1cb400d8019002e 0x6c00b88010082 0x12c0ed40078032) (w 0x61e21c84ca806f 0x1c3ee80470409 0x72e00b801b0032 0xb340b1825d163d))))))) (q (q (q (q (q (q (w 0x34ec38e41f185a2 0x6400387dd008e 0x3172102c01b002e 0x814190835501ee) (w 0x6c00c80170f9e 0x34ca07bc0410e5a 0x17c439f8167039a 0x1fdc5488a71156a)) (q (w 0x1ff43638d0d0c72 0x1cb402387b50142 0xc7400387dd0082 0x317400c801b05ee) (w 0x10ec6994047802e 0x28d438886cd02ce 0xc743da80a110e6 0x11c35a802318aa))) (q (q (w 0x6400d801701ee 0x10439680070fba 0x1e45c81cb0d36 0x1c3a00bc70701ed) (w 0x6e2b680198cf6 0x8e33e83410e21 0x1c00b88570ff9 0x1e45c80410e5a)) (q (w 0x104a00bc67f16b9 0x18f457f8041960a 0x244a023c50b07c6 0x34c16840a19ada) (w 0x1c6c13e871e81ef 0xf4045885c8397 0xe2426742058076 0x2e5a10fc7331832)))) (q (q (q (w 0x2440982cd02c6 0x14c1ba426f8392 0x27c45d242738a4e 0x1cdc20f8b7886c3) (w 0x2e921bac2b90576 0x13f21e0caeb09d2 0x244a209ca0b19c2 0xab2212c925056e)) (q (w 0x944a2425f84be 0xab646888e9126e 0x25aa21cc3e11471 0x4428245878b32) (w 0x179c251852a8023 0x1aec003452b8bd2 0x18ec66b45a38d7a 0x90466b45b78402))) (q (q (w 0xd2c1b283848483 0x1a3c25086e68c2f 0x1c1c120866c8c43 0x1dc34786eb088a) (w 0x166457542418d6a 0x26404b8006888b 0x1a7c4c24095812a 0x13fc1f1852e812f)) (q (w 0x16644b040998a0a 0xd961b280068a5f 0x18be35f86c1000d 0x23620fccb3b03f1) (w 0x160c26e465b8d3e 0x6242f2467b81ea 0x13f20c4c5ad09fe 0x16ac2f2c501149e))))) (q (q (q (q (w 0x1af61f3868f89fa 0x2f02363c3b70819 0x1cac29045f98bf2 0x245c57589288a43) (w 0x1ac41ab871c8e5b 0xb5c3458a688e73 0x1d5e1df87110e26 0xeb406f80d70745)) (q (w 0xe8e2578d190996 0x2f1a1d6c70706f5 0x2aec46a47638b2e 0x33ac39b476f92ae) (w 0x1d2e35f874a8f13 0xea639983a91345 0x1ed62f785f503e9 0x1ade35b86b9000d))) (q (q (w 0x4cc09a80b701d1 0x10602084fc81d3 0x171a208cc150821 0x187a0cec5c9033a) (w 0x17ee2fd86f9036e 0x1ae60d685270bd9 0x127a3e6c67511e1 0x1e5c3e5808d0b3a)) (q (w 0x23f23e5c463045a 0x17923e7c8fb194e 0x18f41f18bd508fa 0xa0437447dd8a2a) (w 0x16644b24281851e 0x45c021428f92b2 0x239450188e88087 0xab447f411791e2)))) (q (q (q (w 0x240425788fc855b 0x232c012890e8fc3 0x1fb647b88e11222 0x1fde48984b51229) (w 0x231a3fecb4309bd 0x29cc47f4801996a 0x1f3e3e78908900b 0x113240bc02511e9)) (q (w 0x20ce04e81a70b5a 0x23b2439c99b1245 0xf9c315488d804a 0x2e7418d89289123) (w 0x1f763ee8a208637 0x1f7223bc477122d 0x1c1c4bf47dd8c7a 0x21c04486b2915b))) (q (q (w 0xabc2f78bc88113 0x5d60e581749173 0x1bcc38784c30c11 0x150c1fe8422917b) (w 0x1c35f876487fb 0x1d9625689dc8d7f 0x13fc282850f07d9 0x1c6c407871c87db)) (q (w 0x237249bc6cd1952 0x29ea4c2c9611576 0xc6446d49958ab6 0x80e25782029353) (w 0x237447a8cc71285 0x23d46628942937f 0x47e00e811e9397 0x25200ec01d02a1)))))) (q (q (q (q (q (w 0x3b404a40b5816a 0x46e08d809481db 0x2520a4c1490129 0x2bbc022409581de) (w 0x546402890481df 0x2c3c2e985d50541 0xf145a442a18b02 0x11bc2d584fc8ba7)) (q (w 0x143c347446f894e 0x7241d444a787c6 0xea64dd860b0c12 0x131a2eac78f03e9) (w 0xb42402c6f30dee 0x34624edc2b501b6 0x165c58840bb8176 0x165c0bb85c893e3))) (q (q (w 0x6860bb81a09407 0x10262c484fb0811 0x11c227dc017125d 0x11043874471877e) (w 0x1332510c56d1562 0x29462b78a3181be 0x299e49188c50911 0x33aa534c4e316f9)) (q (w 0x2a72539c1c9100a 0xb7449584af0bde 0x3e44938923061e 0x13e41754a77966e) (w 0x24ac48681eb061e 0x14041e28a2694f3 0x29dc2858a7901f6 0x238c495890d03d6)))) (q (q (q (w 0x23e253bc303062e 0xc6418782490116 0x24ac471890d03d6 0x29de18b830314ee) (w 0xba0eac3e303a9 0x29ee53b8a798e52 0x130418c831710e5 0x21ce4948a7b11f2)) (q (w 0x21ca53dc0d7099d 0x16f42a34873861e 0x28da439c4c110e6 0x2a7c5434a3783c2) (w 0xe845f24a87924a 0x2a1c247854f1b02 0x249c18b88e31242 0x21cc49189290aaa))) (q (q (w 0x2b1447c4a87919a 0x136418788c50742 0x21cc491854f0a3e 0x2a1a28fc8e30d96) (w 0x24cc18b851f0632 0x29fc0f187308a3f 0x17c4362831305d6 0x23e4410889b10c2)) (q (w 0x92449284f911c6 0x28dc66b4a87921a 0x148c18b8a87125a 0x29da51bca770c6e) (w 0x2a1e28f892f1436 0xc0c543850b146d 0xc3c499856b0ad2 0x248c494851f125e))))) (q (q (q (q (w 0x351c622451f90e6 0x59c18c824918fe 0x226c46287110682 0x238c4e485bd1042) (w 0x147c28d87030c7e 0x249453b88731246 0x28de47c890d1266 0xf9451b80f719f5)) (q (w 0x18fc2a788f909f2 0x248c28f851b0e06 0x4c207bca7710e6 0xc3c07b487381a6) (w 0x1c3c181851f0e52 0x24b207bc9330cfe 0xbac0f08cd710ae 0x238c48684f90492))) (q (q (w 0x1c9c18b8303179a 0x29dc07b892f0c6e 0xc3c47c89330632 0x147e28d89f481ef) (w 0x24324fac51b1391 0xc6418188cd0166 0xc3c18b88f907ca 0x102059c0f71246)) (q (w 0x2fd41f18729165a 0x300468140418a2a 0x344207bcaaf0996 0x2d9c38943e58c0a) (w 0x279228ac2af0686 0xabc3bc49e58d5e 0x23e427c82ce946f 0x2a1e0bb81a294ef)))) (q (q (q (w 0x134420280e10099 0x1d1453f8443087a 0x73c0e881c917c2 0xec4379860d14da) (w 0xea456285449533 0x151603484430876 0x1abe51786af1a0d 0x1842517c4510779)) (q (w 0x2a7653f80ad03a2 0x2bbe28383e909f9 0x1b9a588c35510b9 0x2362596c6390932) (w 0xda40034b378cea 0x19d449f436786ce 0x2cee33a894c86d3 0x2a325a4c67512b5))) (q (q (w 0x11c44bb4a8d8b42 0x2d9e33a868b116e 0x2d9a5bdc5271ae9 0x25ba5c5c765151a) (w 0x63c2904b978cea 0x115420d8bc180f2 0x16445cb44558e56 0x106c2138bc0978f)) (q (w 0x1cac24d869d0b4e 0x19d43458ac0884f 0x1a2c41e87f28d3b 0x1a740c08b350cea) (w 0x72c38f85b50d96 0x4a40d047f38e36 0x1a2c3a08c4f0efe 0x28641e5883d09ea)))))))) (q (q (q (q (q (q (q (w 0x1c6c2b587f30d56 0x6865e384430622 0x2edc0d08bfd0fe5 0x2f1c5cb83111626) (w 0x30bc589869c8343 0x1c7c0e58bfd176e 0x4423f9cbc7172e 0x7e2088c3e707d2)) (q (w 0x2ede28084fd0226 0x46a2ffc2b90bfd 0xf9c1f4811d14c2 0x1c15386e894c3) (w 0x224408d4bc18b46 0x35145e04bc98b46 0x2c3a5e0c72b0b46 0x4ac0594bd58552))) (q (q (w 0x2ee2ad80ba982b 0x25da617c581164d 0x11cc3644c498cea 0x16bc00344738dd2) (w 0x156c57a4c4f8b62 0x31562838b3b15eb 0x31766608b4f172e 0x22dc41e87211259)) (q (w 0x1c8633a868910fa 0x25ec24080e10821 0x2e5c2b282f70b8e 0x140459d85890a1e) (w 0x15459b89d70a0a 0xbfc31c83e3181a 0x4745e444118b6a 0x18e41f18aa70822)))) (q (q (q (w 0xbc431844118b6a 0x13d25e4c5b50c72 0x303607d8b49178e 0xaa40c78d6d1981) (w 0x1b9c2f486f10d36 0x128c39581a7032a 0x18e43378c0d1782 0xf142088b490b6a)) (q (w 0x1c5417a4bc99792 0x2f2438ac69b0c52 0x2f2439586e69793 0x16d425186390cde) (w 0x1ac1cf860c9793 0x12dc34586891036 0xc4401d80c30de6 0x301458984f509de))) (q (q (w 0x2f245cb82f3178e 0x10445a482ff0f9a 0xc4618083c506d2 0x18ac660869b1ad9) (w 0x18e42088b490e12 0x20fc49644118b6a 0x104417f87cd0cea 0xda418882f712f6)) (q (w 0x104617b897a8623 0x2cda21cc6bb0871 0x2ec25e3c7cd004a 0x5ac17d8b370096) (w 0x1b2c3e6832112f6 0xd5c0b982dd0b6a 0xd5c3ad89df05fe 0x33042cf8709125a))))) (q (q (q (q (w 0x22dc38e8d6d0e36 0x184c33a868b10fa 0x168c0b9869b0622 0x2d3c66042fb8b6a) (w 0x1a6c67b862913da 0x168c17d8b49023a 0x47438a43578b6a 0x16d42d182fb1692)) (q (w 0xd5c5cb85ad0a0a 0x168c17d8b49023a 0x320400342fb8b6a 0xd5e2d685ab0bae) (w 0x78459b81cf1989 0xbfc17a87cd0602 0x175e17b897b0622 0xd9c2d789f31981))) (q (q (w 0xd5c5cb85d706a6 0x16d433785050a02 0x16be0e5869c86af 0xbec1ab82f10c69) (w 0x16ac2d6800686af 0x1c5667283568c53 0x175e38a811d0bad 0x5e44f6c15d0d39)) (q (w 0x282438f8133087a 0x1f340258cc70806 0x298408a863b166e 0x1c17a826b01f6) (w 0xc442da85d70412 0x1c541ab83e9078a 0x10f42e189ec8baf 0x331c2018133189a)))) (q (q (q (w 0x18ec59b87cd0096 0x9ac07d8a61022a 0x16d4104800705ea 0xd5c1f483c50622) (w 0x100a08ac5d70e2a 0x175e025821b1a96 0x19bc2eb8301166d 0x47417a81e10b6a)) (q (w 0x189c1e282fb0622 0x47417a82010f9a 0x4561ab8715022a 0x13b2100ca5b166d) (w 0x350c1808b370096 0x268c3bd87d50346 0x16d4365883d0d16 0x6842de807d0d12))) (q (q (w 0xbd65a486750396 0x8021abc1cf0da1 0x153c0b08165175a 0xd0c06c87131676) (w 0x1044276c5b50e56 0xbd40d081cb0b12 0x45410687cd1692 0xbd62da831105f6)) (q (w 0x374389816114b5 0x170c20141618686 0x12c0b0869d0796 0x1db43d745d78d12) (w 0x2824085832106be 0x1c7a085c3cb0b3e 0x1c4c2c48c130f62 0x42c34e834309da)))))) (q (q (q (q (q (w 0x25ec1528c8b0bae 0xb7434481a105ee 0x45410687cd1692 0xbd42da831105f6) (w 0x109c64680068217 0x12d427a8cc1078a 0x168438f8a8d0302 0x2d240d0810b02e6)) (q (w 0x19bc18882fb022a 0x414629410b8b6a 0xe14186819b166e 0x145403c897b069e) (w 0x16d40d0872b02a6 0x24b40d687b6822b 0x1c6c64786ab166e 0x16d439582a715d6))) (q (q (w 0x45434e859f041b 0x6845998c810942 0x42c53186890cde 0x9ac31c83690f9a) (w 0x4562da863b054e 0x33040d0c7090441 0x8341aa859b054b 0x1f340858a631412)) (q (w 0x128431d863906d2 0x8362da866f1902 0x137409a80df1675 0x177c59b8b830096) (w 0xc340cd85d90bc2 0x1e44bd834f070a 0x83434e81530a2a 0x19bc3958c810942)))) (q (q (q (w 0x1f340858a630d12 0x9ac04d863906d2 0x2d242da863b054e 0x1a2c30c420d822a) (w 0x2142ca89c70e36 0x21f403642f580fe 0x26842c682a485f7 0x2e5c17a869d1626)) (q (w 0xda43e68689041a 0x16d431d826b0c72 0x177c0d58a44841b 0x10b41c287090bc2) (w 0x12840678cc106a2 0x1cac64085890b3a 0x28dc5cb871f12f6 0x2d241068b4d06ba))) (q (q (w 0x42c531866f022a 0x16d4153809b013e 0x16c33a82fa813f 0x16d436585970d3a) (w 0x456504871f0d12 0x16c19f8ccb05f5 0x88415b87790d3a 0x27c1a983631412)) (q (w 0x184c34486cb04d6 0x27e2da810b14c6 0x25ec025830d166d 0x79c13882af0436) (w 0x109a106c3691a3a 0x2d246608b9707d2 0x19bc599859d169a 0x9c60858a630b6a))))) (q (q (q (q (w 0x126c213847508a9 0x112462a85e2854b 0x2d240678afb085e 0x330408585890b32) (w 0x33e2da849b013a 0x106425a8afb1691 0x1c4c0ac853f0a7a 0x1c7c1ae869d0ac2)) (q (w 0x1a2439580cf0396 0x18e41b4810b14c6 0x33e2da84571982 0xbd63448b4d0b5d) (w 0x115c0858a631626 0x2e5c2c680cf172e 0x1c72067ccc1019e 0x802106c35b041a))) (q (q (w 0x1c4c0af8163061a 0x1a7428a856112f6 0x298c344859b041a 0x1f3431c83690216) (w 0x5cc66085b50c76 0x80604f80cf000e 0x195c211887d1839 0x14fc29e839708ca)) (q (w 0x16c2b0871302b2 0x1c345ca8a428623 0x25ec62b82af04de 0x1a2c572874f061a) (w 0x323c3558b37107a 0x1fc04285c308d2 0x72c38d83110d3a 0x298c30986890d96)))) (q (q (q (w 0x1f3431c83690216 0x5cc66085b50c76 0x80404f80cf000e 0x298c57581a0810b) (w 0x682067c0850216 0x1b2c0b982fb06aa 0x1f34042820d0c26 0x298c2da86390c76)) (q (w 0x68633a88b70216 0xbec5cb87090e41 0x1c22b8271054a 0x19d445b81a10b46) (w 0x8410680cf0b12 0x18e43e6809f010a 0x16d4365866f0c76 0x2160858a630c26))) (q (q (w 0x2e5c3098d1d0229 0x298c11082b706aa 0x2f0404fc7090216 0x33e33785b5010a) (w 0x1bac08ac4810c65 0x2e5c0678cc1054e 0x168c33780851782 0x21450541a18b6a)) (q (w 0x8060d080070b6a 0x126459683810dd5 0x8045a487f306d2 0x33042aa81a1000e) (w 0x168c5e08b97019e 0x33e04285b50cde 0x15545898bfd05e9 0x6860858a630b1a))))))) (q (q (q (q (q (q (w 0x68466085bd013d 0x90c0df862c813f 0x8841a5814b0666 0x834036835306aa) (w 0x19d403c887d116e 0x1f3425184a10552 0x1cac6c886e70dd2 0x1b2c337809f172e)) (q (w 0x42c53186130b6a 0x33c0b9809b010a 0x1b6c25086168137 0x1a720a5c1a70e56) (w 0x330468c859b02c6 0x1c4c587818f1676 0x17a4378854f0552 0x8842c4835b0296))) (q (q (w 0x19bc4c9871b0e3a 0x1cac34d81730d12 0x33c04d81a70b6a 0x2160858a63010a) (w 0x216042809f172d 0x2cda04dc7090165 0xc3c4bd409f8632 0x42e5878bac819f)) (q (w 0x6861b48af51981 0x2fcc0a984ad1715 0x128428980791692 0x16d40c785e90bce) (w 0x63e0d08085142e 0x884180899314c5 0x11cc37487b70d36 0x1140c780770552)))) (q (q (q (w 0x21433783b90342 0x6b42da872b0df6 0xa9c52686e880ef 0x1142d485a7000e) (w 0x1cac37d80850cde 0x1a720c7c5890b6a 0x14ec0be84650622 0x1c6c38f81cb18d2)) (q (w 0x686257855b0d12 0x1dc2c4818f1982 0x1c0ca80f080ef 0x1ba415482a700f2) (w 0x128c24d865100b2 0x16628e872b0942 0x17b4078c41b161d 0xc5438d869b00b2))) (q (q (w 0x1dc59d851d0df6 0x21439581ad0b12 0xe1202cc66f0b6a 0x1ba423983350522) (w 0x16d433786510e26 0x153c18a80850df6 0xee40858bad0552 0x6b403b8b3b00b2)) (q (w 0x25ea02cc5b50e56 0xd9c53180e50616 0x126c45b89771982 0x36446cd8675008a) (w 0x19bc38e8a090d36 0x1bec0428b25142e 0xaac02c8b370e56 0x48203bc3530b6a))))) (q (q (q (q (w 0xb3c665825b02ca 0xd5429987131ad2 0x16d4250834b0442 0x29bc2de8a170d12) (w 0x16459b8335055e 0x39457085e881cb 0xcd417f897b14c6 0x1cac03b83850616)) (q (w 0x1a7203bc5b50556 0x298c4bd835b0686 0x153c38982ff0616 0x1c745a48c5d0bc6) (w 0xda42cd8d6d0b3a 0x114323871b1982 0x19bc6cd86f10d36 0x1cac37d80850d12))) (q (q (w 0x3122085c5b50556 0x15845b84121810a 0xd7417f8a62831f 0x6fe0908a170eae) (w 0x70c17f8d6914c5 0xaac3378281044a 0x1d5c0df8d548403 0x16d410080451982)) (q (w 0x1abc0a786fb142e 0x6fe0428b250242 0x2d9c17f8a3714c5 0x19d445b81bf0686) (w 0x1c4bd814f0d5e 0x128c24d830b00ae 0x2145928a170216 0x16d402c872b0242)))) (q (q (q (w 0x2b5203bc077034e 0x584208410b8946 0x2b2c0c28a630d3a 0x1a6c135871b0e3a) (w 0x1a2433786e908e6 0x48435785b50e56 0x16459b8085164a 0x12043038be482c3)) (q (w 0x1ec415f8c66837f 0x1a7402d8c710ec2 0x1c744fc861b030a 0x6fc373869b0e36) (w 0x86c0d781eb03d2 0x19440b0829514be 0x1a2433783f10096 0x1cac2de86fb142e))) (q (q (w 0x1f3402c8b370b6a 0x2c9409086af029e 0x2c3c6be4161810a 0x33042878a40835f) (w 0x29442568d191692 0x2cec0a9807901be 0x2d9a0dfc5b5035e 0x2c94090814f142e)) (q (w 0x1143734201810a 0x1c74106ccc10d36 0x1bec33781850b3a 0x1c6c0d0820c8443) (w 0x2cec0df82010442 0x1cac37d866f035e 0x4843578059166e 0xda42518085164a)))))) (q (q (q (q (q (w 0x6be2da807702c2 0x16c2b0898f0f61 0x330411081e90402 0x1c6c38e861d1596) (w 0x106c378869b008a 0xda425181af0552 0x1f340a786af02c2 0x214592866f00ee)) (q (w 0x16d439586fb0242 0x1cac155810a80ef 0xbfc0728a628217 0x1764185838512f6) (w 0x16d4395866f1b36 0xd4c38d869b02c2 0x1dc2c483690e3e 0x16d41b481610556))) (q (q (w 0x1e423c886681cb 0x17b46f081ab000e 0x68459d8b0f0a32 0x106c15380451982) (w 0x1c6c34d8d9b0dce 0x15403b85890df6 0x394251810b00b2 0x19bc2da80850e56)) (q (w 0x2c4c2ac85cc80b3 0x15ac3e986c280ef 0x1dc2cb84711646 0x1c4a03bc2d70162) (w 0x5dc238856b02be 0x19d434588b700ee 0x285c34485b50d96 0x2e5c09080b107e2)))) (q (q (q (w 0xb7c37c407780b2 0x2c940a7807681cb 0x279203bc121010a 0x5860908085164a) (w 0x68630d83f70269 0x1bac1558a5b0f99 0x58c24081a10d36 0x15ac0cf87130b9e)) (q (w 0x165c6608b67008a 0x285c2da866f0b1a 0x214592814f0df6 0x1645cb836902c2) (w 0x220a022c12100ee 0x1c844f8819f8e12 0x114589871f16ce 0x53c50b867502c2))) (q (q (w 0x1dc02c8b9706d2 0x1160428b250242 0x2e5c5a6830114c5 0x2d9c0228b3700b2) (w 0x214592814f142e 0x48402c8b971626 0xda40428b2513ca 0x25ea0b0c12100ee)) (q (w 0x165c34e8b73061a 0x186c1e681a185ae 0x1645cb83690d12 0x214592812100ee) (w 0x1de0b08045166e 0x1645cb86890341 0x11ac0228b370242 0x7a022c16100ee))))) (q (q (q (q (w 0x142c0108059861e 0x2d2418c8b2b179a 0x19bc2c685911982 0x26242da8727010a) (w 0x22e40674077808a 0x146c53183170f9a 0x48403b8b970606 0x2f1a03bc0451312)) (q (w 0xda44bd83170632 0x16345cb89ef061e 0x1dc59d80f91982 0x1144c480850b12) (w 0x2c1436440778b6a 0xb6429289ef0dce 0x941b486430946 0x1c9c3378b3700aa))) (q (q (w 0x262459d80850b6a 0x2622012c7cd008a 0x92067c0450632 0x1144c480cf062e) (w 0x454373402592f6 0x1c9c337871b0d36 0x3e466080770b6a 0x1de0228989010a)) (q (w 0x1dc3218ab906d1 0x156c2da8025172e 0x21407c8cc1095e 0xc3c59d80451312) (w 0x2622012c0451312 0x16d203bc045061e 0x1144c480250272 0x484542809e819f)))) (q (q (q (w 0xc5c3e680cf06d2 0x1144c4830314c6 0x21ac07d82ea813f 0x27c5a48319003e) (w 0x1f3453181eb055e 0x48404283170606 0x25ec0228989004a 0x1f3203bc0cf00ee)) (q (w 0x148c59b8a85062e 0x9403b850b1692 0x33c1b480451312 0xc0c53140258242) (w 0x960228989004a 0x26a03bc02114ad 0x9ec30d409f8256 0x16b445840cf8c3e))) (q (q (w 0x4862d58af8822b 0x31da0b0c3db0d8d 0x686304870f0742 0x6be187885711ed) (w 0x246c0d7831711c1 0x6fe5a68260835f 0xa4c68480d71a15 0x23f447d88c914da)) (q (w 0x4ac283850f0a26 0x19fc44988591032 0x24dc3828c228403 0x15b424489a31202) (w 0x224c42c881911fa 0x1c4419f8a3518ca 0xffa106c9090cfe 0xf1430886d30426))))))))) (q (q (q (q (q (q (q (q (w 0x3114563843f0916 0x216440c85851202 0x13042de867f1126 0x2402109c8df11f6) (w 0x83410981d50b0a 0x224c42c88190256 0xcfc51a8c651546 0x2424100867f0e22)) (q (w 0x234c070894683ab 0x8362ad83a28403 0x752109cca71221 0x8860598447021e) (w 0x137a121c70712cd 0x9c65a18aa1077a 0x144454185010b5a 0x111c0aa81d484f7))) (q (q (w 0x26e400382a10166 0xf9c29482331066 0x136442d863f07d2 0x2f341878319003e) (w 0xdb2119c0d30a22 0x207c4c142819ba6 0x1c1c1404291930e 0xe843a6863f0442)) (q (w 0x2f3418783190466 0x8ce2888cbc8443 0x2f3411983030441 0x49c2948cf88443) (w 0xbc4204864e8467 0x14442808bcd060e 0x30ba140c2211506 0x16b4140827b1686)))) (q (q (q (w 0x14441108a830a02 0x1c1c4c142218632 0x886394822084f7 0x351a11bc2370cd9) (w 0x7843a54281820a 0xb663208a22854b 0x25f216fc3ab0c19 0x18f443b42f18d42)) (q (w 0x215c187890885eb 0x21dc31f869f11e6 0xd7469e42fb977a 0xc0c110891b12b6) (w 0x157c2ad8ac1129a 0x25bc1a183410e1e 0x1a943518b5d0e22 0x25fc4b3830f120e))) (q (q (w 0x374c17a82fb1306 0x14b438084d8860f 0x374c2de870f0a9e 0xc1c4c186930042) (w 0x2c8c5cd8b308623 0x15b42b7829309aa 0xf1420040918122 0x2444ad85a51506)) (q (w 0x22dc41e887d0096 0x2cc49f83b111e2 0x1dc17e8bf90e12 0x1a94351831112de) (w 0xbd431f897f1306 0xbec43b83070d26 0x25a434f896680ef 0xbee1e28b6085eb))))) (q (q (q (q (w 0xc1e14c868707e9 0x18542cb86011581 0x20f443e86a30d4a 0x672188c69f116e) (w 0x11c4ad8591033e 0xd0c1a08311127e 0x374c41f87110166 0x21dc18b88f100aa)) (q (w 0x260c41e887d0d4a 0x308c32d85bd0d3e 0x26c4b3419d861e 0x214244809b82aa) (w 0xbf41878c2301c2 0x1a7c4c1865b033a 0x1dc28f415590ee 0x55634f815512de))) (q (q (w 0x67634f8e0d1305 0x3840ce855b0135 0x1a7c32d89831846 0xc64187815505fa) (w 0x24740df8c228137 0x21044408303061e 0x2e7404d897f1176 0x25a203bc0770a3e)) (q (w 0x37420aac92f0e12 0x6764d482af01c2 0x6743848d1905e9 0x308c0708303123a) (w 0xbf404d89a9061e 0x1de04d898700ee 0x263204dca2f09bd 0x201a081c10301fe)))) (q (q (q (w 0x69c30b419d8e4a 0x14040ca8270833f 0x1620dfc50b19da 0x21aa02cc50b1436) (w 0x26544ae4137826e 0x9c64d4894f12d2 0xfcc33f8d7f0e1d 0x16641f9896a8623)) (q (w 0x1c6a147c0e7051e 0x58c09a434b80ee 0x342c4a8434f82be 0x73c58f8b1904aa) (w 0xe0615e86f886d3 0x65408f43978bea 0x1c4a08fcaff13ae 0xe341c741958ac2))) (q (q (w 0x20242f98788871f 0xe8e15886f91096 0x1e540a281bb159d 0x1ec02d83a30eea) (w 0xac437c8d2300fa 0x36c30182d28377 0x156c69186f90376 0xb3a0ddc2b10676)) (q (w 0xcec15881bb098a 0x1c1401241bb95ae 0x180c69143a39a46 0x229c6498cfa8773) (w 0x27141dc86f9096a 0x22bc0dd88a30562 0xcec1d188ab13ce 0xee633f86d28377)))))) (q (q (q (q (q (w 0x14d45ca87950655 0x180c37c87051156 0x348c3898a91004a 0xb4c0e4884b1012) (w 0xac40dd80d300ba 0x2f7465641bb8676 0xb3c4e282c3107e 0xc6418b833b0562)) (q (w 0x73c18b88ea85a7 0x279c1d183cb938a 0xc5c47643a38676 0xcec1d18b1b039e) (w 0x157c34487168747 0x88c12681b1027a 0x23ac59c83550bf2 0x6ec470885511de))) (q (q (w 0xcec15889c513b2 0xb3c0698cb9107e 0xcec1588303062e 0xe8c16989f50a36) (w 0x6c4567413d8c8a 0x82a169c535172a 0x126c251828500de 0x1b9c374862d0c56)) (q (w 0x82e668822280df 0x348c15882d31b09 0x15843a7833b0e26 0x1c4c221802b0376) (w 0x2714691825b0676 0x142be832a8447 0x131462282230a6a 0x1d4c3cb85bd059e)))) (q (q (q (w 0x110c30186f904b6 0xac19d87131a46 0xa1615881bb138a 0x21d44f38a91184d) (w 0xe0018081000a 0x514043817d0415 0xac4548832b018e 0x1d4c3cb87410eee)) (q (w 0x1c4c22181bb0056 0x2714691825b0676 0xcbc1ac8144800b 0x1400481b10652) (w 0x180c37c80030446 0x1d4c3bb8797050a 0xac0dd82b10e82 0x1c4c22189c504b6))) (q (q (w 0x1c4c6098d230676 0x15dc5d640038676 0x21e104862c800b 0x2832063c5191ae9) (w 0x17220a2c079161e 0x11a41ea41bb9a4a 0x82665081e5144e 0xa6a105c6ff136d)) (q (w 0xc34445422398b6 0x34c05280a7026a 0xac638288aa850b 0x2a405583b91185) (w 0x18e463c863485a7 0xcae05280ab0d6a 0x22ea08ec11d19c5 0x86c0f0832b05a6))))) (q (q (q (q (w 0x32aa169c0a9014a 0x414099432b8d36 0x18ac19588ba865f 0x2d84158433b9766) (w 0x100c44f83e3114e 0x294055833b078a 0x9438842b185a6 0x230c15882db066a)) (q (w 0x328c4494285850a 0x3022142c2850563 0x1362142c2850386 0xbdc15842d3876e) (w 0x29410d81eb112e 0x17c142884d0152 0x1f402e807f00b6 0xec4202428580f6))) (q (q (w 0x223a158c0a50156 0x2e2219dc28505fe 0x29c19743a38b22 0xcbe19d8897014a) (w 0xede142830b111d 0x58438d858907d9 0x3842878a491146 0x29c1978135114e)) (q (w 0x128c34d888b014a 0xa14447864703ba 0x229c64188a282c3 0x173c19785890aca) (w 0x2ac0b088af0b9a 0x223c18a888b014e 0xedc4498c3f050a 0x222c30980a5014e)))) (q (q (q (w 0x230c142888f062a 0x5846ab88ba82c3 0x223a054c0a90156 0x283a0b0c28503ba) (w 0x4cc2c488a701f6 0xc54445871b065e 0x29405381610d36 0xa1444780a91166)) (q (w 0x22cc320862c82c3 0xcac142888f0152 0x229a0b0c1611176 0x58445783a313a6) (w 0xa1444780a91166 0x143462085048153 0x100c45183c509fa 0x29405380ab0562))) (q (q (w 0x162445380a9113e 0x32aa0b0c3a31712 0x18c431d88bb1046 0x2ac3268403078a) (w 0x1394142888f014a 0x222a195c0a9113e 0x140407d8133062a 0x29c15888a30a0e)) (q (w 0x5844578285111e 0x100c1e2832b114e 0x2a444f80ab014a 0x2ae2c08cce8153) (w 0x1c420b0c49b000d 0x197444d42b1960e 0xcec44b87070657 0x225a197c0a903c2))))))) (q (q (q (q (q (q (w 0x2a40f0833b0656 0x1bbc0d381608153 0x222a0b0c72b070a 0xe8445184e108be) (w 0x1824244854f062a 0x22ac461802514e2 0x2b042f880a90e12 0x223c05280a7065e)) (q (w 0x1f403f805b050a 0x16e02e805f00f6 0x16c01380390f0d 0x9c64d805080bb) (w 0x15b45be405f80b6 0x264c23b871a80f7 0x1fe2c3896080fb 0x1c7c0e582e11975))) (q (q (w 0x16c5f781070eca 0x29e15c895e814b 0x2142054c591186d 0x100a142c0d30262) (w 0xfc45c842e18902 0x53e2f7814e8657 0xcbe31e83190081 0xc3c19dcc8b10b1)) (q (w 0x2eda1d1c31710aa 0xede32083e30a2e 0x18ec3208b911101 0xa121dcc14f10f2) (w 0x3082142c2db061a 0xa121e6c039007e 0x21841a480390076 0xbbc04588590386)))) (q (q (q (w 0xe401e82190076 0xa163a08b688117 0xcec04582f710b9 0xbbe18588588117) (w 0xf344328d29040a 0x21540a7887917e6 0x2152045c8690116 0xf401c82ff1912)) (q (w 0x86c42a433b840a 0xe437582950556 0x16fc53843cd807a 0x1a6c35a871b10fa) (w 0xfa6443814f10f2 0x14340698cc710a1 0x22c01d84d909c2 0x1c3c3038c0a87db))) (q (q (w 0xee442a83ed0a9e 0x10041d083e9079a 0xe401f84030902 0xee644380a910da) (w 0x1c3c10c860707fd 0x13f42d984d90a9e 0x221c01e8039007e 0xffa1e6c08b0a0e)) (q (w 0xf342e884d90742 0xfc64084810942 0x215404585070072 0xee443a8bc10c76) (w 0xf360a7887910ca 0x21e41f4c5ab15dd 0x1a1f6c08b029e 0xee443a83ed079a))))) (q (q (q (q (w 0x14a426f43cd90ca 0xe141de811906a2 0x44c0c983e70552 0x13fc27e8b0f0b06) (w 0x69c2d685e70156 0x53c43c8507079a 0xee443a872b0116 0x66c096411390ca)) (q (w 0x142f480d310a2 0x1624438857709c2 0x13d424083a1096a 0x21b4201840109e6) (w 0xe401d803f0226 0xee443a872b0116 0x812002c88110ca 0xe84200411385fe))) (q (q (w 0x22c01c803f09b2 0x145718886825b 0x21d40458507025a 0x4b643280050656) (w 0xcac43a816d0115 0x214443984e082db 0x21c42bb816d0a3a 0x100427983a1096a)) (q (w 0xcac43a812d10da 0xe401d803f000a 0xa12002c8650116 0x4cc129848b02ba) (w 0x331c662821b0806 0x20401d8803007e 0x16c195803d0072 0xfc1868850807f)))) (q (q (q (w 0x206432830b10aa 0xfc42883010409 0x20442c811310aa 0xbdc42c403f90ca) (w 0x59c38840818676 0x1bd439f89a30e1e 0x1e6c040885d05d6 0x86410d8253053a)) (q (w 0xf401c803b1006 0xfc33788870106 0xcec42c830b10aa 0x1602d8865000a) (w 0xbba01fc18b0bd5 0x138c62240818226 0x1bcc25a815d0e1e 0x200c63981330262))) (q (q (w 0x22c26080390076 0xb6a01dc05b110e 0x16b41a882f71686 0xf8c4eb8aff093a) (w 0x48c02a803b10da 0x14642de814f10f2 0x22c6458859000a 0xf410c81cd0386)) (q (w 0xee04088550072 0x22c01d837110a1 0x322c42c8005110e 0x2cf201dc08110aa) (w 0x19fc44086390d6a 0x22140a78879008a 0xec00288870746 0xf401c821b052a)))))) (q (q (q (q (q (w 0x21d201cc08110aa 0x2c4201dc0390152 0x28c42c8d3305ee 0x1a6c5b288551916) (w 0x1c6c38f8b130ad2 0x21c4627870f0e22 0x21d401e880316ba 0x16241f188870072)) (q (w 0x1401d886d15fe 0x16c045814f10f2 0x19fc68788808073 0x22140a78879008a) (w 0x1443688870746 0x2dea002c03b0072 0x34b46234039835a 0xcc40ac817a8077))) (q (q (w 0x27fc01d403d8652 0x2c4c0d4403b80b6 0x97a022c0050396 0x93c330408184fe) (w 0x1e5c37c8b390662 0x2e1404680c3017e 0x2e9468e877908d6 0xadc4c98aeb06aa)) (q (w 0x33ea041c05b000a 0x18e4253408b961e 0x216042870e8153 0x1ef205fc47d0b75) (w 0x14130411380b6 0x16c53f412d80b6 0x53e02d89a28263 0x1aa0acc05b0e9d)))) (q (q (q (w 0x16c3a9406b80b6 0x5ee02d874082db 0x236002805b0119 0x64e002805b0ea1) (w 0x6a6002805b0e85 0x81602d80051645 0x86e002805b0eb5 0x94e002805b1315)) (q (w 0x1cda12fc0051339 0x143994261800a 0xa16002873a84ff 0x1cf2007c005001d) (w 0x16c5c242db800a 0x1456c42ef800a 0x1402d8a1e8653 0xcee02d8c448657))) (q (q (w 0xdc602d80051735 0xe8e002805b18d9 0x281a1dcc0051375 0x2f821e6c05b000a) (w 0x1460c43ed800a 0xfde02d8ce887eb 0x1ffa1ffc05b1129 0x14407440180b6)) (q (w 0x1402d88988813 0x1402d881a8823 0x109e00284828833 0x10be02d80051a09) (w 0x2e52224c05b0ebd 0x16c5bc4455800a 0x16c5214457800a 0x16c61d445f800a))))) (q (q (q (q (w 0x11ce02d8c4688d7 0x11d602d80050b09 0x11f6002805b1055 0xcb2241c0051a15) (w 0x1b2196c05b000a 0x1d62036c05b000a 0x76a245c05b000a 0x1d820edc05b000a)) (q (w 0x124a253c05b000a 0x140b54493800a 0x1d602d807482d7 0x1f9a276c05b1a65) (w 0x140a0450580b6 0x143602d89508283 0x2d8a28ac05b17a5 0x14398451780b6))) (q (q (w 0x149602d8bc48a3b 0xa4a294c05b15b5 0x16c5ff429380b6 0x16c1234533800a) (w 0x1402d8036848f 0x7c602d81f0806f 0x14d602d80051895 0x1566002805b1a01)) (q (w 0xf5e002805b07ad 0xfee02d800507f5 0x836002805b0419 0x15f602d800516bd) (w 0x1606002805b0ec5 0x2b2137c05b04dd 0x141ba40ad80b6 0x1410f437580b6)))) (q (q (q (w 0x1402d87ca843f 0x16c00284708b0b 0x1402d87b088e3 0x16c00283a88b0f) (w 0x16c00280f68753 0x16c002809081ef 0x1402d88368123 0x16be02d8a9c8b57)) (q (w 0x40e002805b0205 0x2ee002805b0175 0x15122dac05b1b3d 0x2a622a2c00500b6) (w 0xda22e7c00500b6 0x29202dc05b000a 0x1405340a5800a 0x29e08282ec800b))) (q (q (w 0x39c2cc828f12d1 0xa3e1ff84f281cf 0x91a1b4c2050261 0xec44e1860904b6) (w 0x177e12f81308baf 0xd6c15c82bb051d 0x41405382eb06ba 0x12d448040a783d6)) (q (w 0xa143bb428f91fe 0x17e6130821a850b 0x155425a85930089 0x13ca291c52311aa) (w 0x116427f42e385c6 0x11542ab815888b3 0x260230ac5430a7e 0x943874097812e)))))))) (q (q (q (q (q (q (w 0x187e0b3833a8c33 0x1dc04b462784b2 0x25842838974812f 0x8a411581028c57) (w 0x18c61028cae8453 0x94a321c76702b1 0x25426e46458f26 0x193e3e481308c9b)) (q (w 0x6fa32dc6450845 0x86a228c4510b66 0x32c43546618f8a 0x18e435d8a4e8197) (w 0x1a1e60f8aff13ae 0x7ca171c6f705c5 0x2c9a34ec21b13be 0x92065cd810196))) (q (q (w 0x1a8c12946c38e0e 0x53c3cd85c08d8f 0x1b6e18789008d93 0xc5c380c85711d5) (w 0x1c1c36d896712d6 0x12840cf80068e2b 0x24520cfcd9b0936 0xf2c4b5471785ee)) (q (w 0xf2e36d87150166 0x56436dc4550df1 0xf8424c84148e2b 0x1834007839e87c3) (w 0x3e37a82b3056a 0x2bfc1f185b103f1 0xb6e16d85d483f3 0xe7e06d80e30bbd)))) (q (q (q (w 0x27a24cc79104a5 0x27e1878b41062e 0x301a2d8c7071265 0x1c1c2234287850e) (w 0x124403587d88bab 0xc0c508891e8e43 0x23d4398c97d05e2 0x183239bc3170e67)) (q (w 0x35b41e5473b876a 0xc646de89848e7b 0x2e4c4b083cb096a 0x1bec38d80970e0a) (w 0x18fc28f40979b7a 0xf2a31fc0970e6e 0xb440698cff1a8e 0x242c5ed8105055e))) (q (q (w 0x18fc181830f123e 0xc6446e8961012e 0x2c9c2a78ac8812f 0x25d41688bd101a6) (w 0x261c04b89430442 0x11e53c80468c7f 0x242c1578bdb0c7d 0xc3c48f84470e12)) (q (w 0x1cdc18c8055008e 0x882023c303012e 0xc5c02340978fba 0xb34019828c808f) (w 0xb0c16e8133043a 0x23744b08105055e 0x4e45e689430096 0x237402386370e4e))))) (q (q (q (q (w 0xc3c48581cf0632 0xa3610286fc8067 0xa3231fc4830c19 0xcc5c9428d8b86) (w 0x1bee23e81308067 0xce18b803311e9 0x258418b837d11e9 0x247c019897d0bde)) (q (w 0x1144381437d8606 0x32c285872700b2 0xc0c023803300b3 0xce4a1837d0632) (w 0xce0198139008d 0xc3c47a80311215 0x237418b803312a6 0x242a023c319123e))) (q (q (w 0xc24422437d861e 0xc5c0198047061e 0xc2661c8482808f 0x18f44d3873d12c1) (w 0x9a403f84ef078a 0x1cc4019804712c2 0x111a03fc31711ea 0x1fc3848317061e)) (q (w 0x11c3ee873280ff 0x9ea03fc31700fe 0x2f444be8de516a2 0xb0c01980f912ea) (w 0x1fc0ce831706fa 0x33f45c9437d808e 0x2fd44b0819d1b7a 0x254c18c872711ba)))) (q (q (q (w 0x1fc019837d008e 0x257465988e88067 0x2004472404792b6 0xdf619f837080ff) (w 0x2232277c76f122d 0x1bf646a893b062e 0x1f4a09ec13d0165 0xc3c48147318282)) (q (w 0x13ba37ec3190dfa 0x330c04f83190606 0x13be37e8c9d0982 0x1c2404f83030e59) (w 0xcbe27786fd065e 0xf2c2778b5512e1 0xcbe277823f065e 0xc3c277c7071829))) (q (q (w 0x1c1c30c46fd8696 0xc3c09580b30e67 0xcbe19783170aca 0x50a39bc77304a5) (w 0x161a0abc0b902ae 0x72c058853d02fa 0x23ca39ec58d0e3e 0xc4418c88db0062)) (q (w 0xc3c55187090816 0x2f2c18b87dd0606 0x28d41384031865e 0x9c61e5855b0982) (w 0x9c4017c02f1545 0xc40ce830f0e52 0x2ca018c32f0e12 0xc5c0178271821e)))))) (q (q (q (q (q (w 0xcbc18780310e52 0x23fa017c32f033a 0x13e46918c251556 0x2cc2888705004a) (w 0xcbc07c87091392 0x2ae447d40318982 0x12bc01780b315ae 0x1ba188c3cb0ab6)) (q (w 0x272431b86b50a22 0x1bc2f78aac80df 0x186401783170e52 0xf2c244866f0ab6) (w 0x1fb2037c32f0062 0x13b2197c4c10626 0x206446486891462 0x348412e806f065e))) (q (q (w 0xf2c2ad84af0912 0xc5c0188311063a 0x349c0484031805e 0x2cc0ea8ca9055a) (w 0x2ae42ad83cb0e12 0x23ec48488190982 0x754059402f805e 0x12b43f088ff0e12)) (q (w 0x1cca017c4c1005e 0x2cc38483cb0ab6 0xc5c018802f021e 0xbe18783030632) (w 0xc648380e111b1 0x20a00cc5690031 0x1e7a037c65d03c6 0xabc66f4091811a)))) (q (q (q (w 0xcbe38389768623 0xd5415b8d1b0b55 0xf2e46989270fd6 0x1d0661884751201) (w 0x2a9c35e811b0a01 0x8723a1c3e30c72 0x1d0a013c0270056 0xd0409847438a1e)) (q (w 0x314416a82b304be 0x11ca3a5c0e1159a 0x1c3c3898329087a 0x2442194cb130b8e) (w 0xe94304474d805e 0xc3c4fa84ee8e9f 0x247c0178911035e 0x2a7c48d44ef862e))) (q (q (w 0x14023a9c91d0ea3 0x1d4a280c50b0ffa 0xf1428089130e0e 0x123c5f284030742) (w 0x20fc05988cb0096 0x238418c88f7123a 0x243c187891f062e 0x2c5426c450189de)) (q (w 0x19fc56247538a36 0x1d4a3abc31711c2 0x140448b87570742 0xc3c47b891f0cfe) (w 0x1d42280c4ef123a 0xc3c47b82710e0e 0x18f402089171226 0xc6418b850114f2))))) (q (q (q (w 0x247a280c4ef123a 0x14043a8c911005e 0x13be277891c8a03 0x1b2c23b83170df9) (w 0x20419944ef89de 0x19fc38883350316 0x23dc0c8819704e2 0xc3c3948a79089a)) (q (w 0x27d428d891d034e 0x13bc019802f1222 0x206280809d062e 0x1ca453c86371065) (w 0x245204ec9f70a22 0x20fc05987090c66 0x23dc48e848f123e 0x245c487831711c2))) (w 0xc3c2808081013a 0x317 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8389091381),(2,1787965339641208836),(3,13825851550),(7,207996898847144977467435155460),(8,68010010345082981123899542),(9,831929559864841930209755471897),(10,970578844264804520998457384985),(11,68727060832347),(12,68726658179149),(13,68726658080845),(14,981874339568910491),(15,5050889509017264529007674656194712),(16,129758010237125),(17,68726657818669),(18,15704498285),(19,3221561349),(23,16711131221),(24,8633886957998994792469),(25,2039932),(26,4665206774905060600029083534082076),(27,2271867583673276902892168712273945),(28,1085491220020011161),(29,32946438700815224335188020),(30,85232590976020240381853719),(31,633893310161398315570353668255),(32,75264487753128168283250840),(33,873798943896756375),(34,4612122919274463608856),(35,8855491115352408637493),(38,145138219417609),(39,145140366901257),(40,145140367032329),(42,11275534473),(43,13423018121),(44,616566985831221823245229932696),(45,1382800022567873343455079863823789300792836100),(46,23576857594774246886965257),(47,2804229382568962916361),(48,1677910021),(53,1842014031989407748),(54,4132548110150694977566),(55,387342007238205464),(56,7248076835),(57,77380144857966262831644828),(58,2535568625127206018338608933863461),(59,136905305702511),(60,13691617436),(61,68725181661261),(62,1008923976489877563),(63,60452489771334103252508712),(64,1121523315171049526),(65,387342007238148120),(66,128658363621468),(67,71939646596770361905701022),(68,13503521126143666995231),(69,1013428127953944724),(70,222656339492894),(71,1121528264047149238),(72,167680758104094),(73,990910679572381799),(74,959373385405841557),(75,9187559539626619887829),(76,614088083216772623535688581270),(77,8154433775210545561748),(78,1121523315909517471),(79,136904231796831),(80,963870383198134326),(81,33538124881958),(82,28412966877263663062040580),(83,31133049957870935476477956),(84,1085494518890553545),(85,8892344072205713907872),(86,1747458785141817348),(87,68726658179163),(88,6913007695),(89,16711630906),(90,13020446739),(93,562999986904825860),(94,10182981076687983411221),(95,1076482921119531166),(96,229701174859825171),(99,8892344074404737130656),(101,616563660916283001540808458392),(102,131953609990198),(103,56631426072623),(104,7896161325634938699844),(108,68725181423645),(114,441397847687356455),(115,1080990369037598815),(116,83418980840618570947960840),(117,10182981059645553180693),(118,959373384130699413),(119,1080992019110387912),(120,633898146676459634463824584912),(121,968391031027835033),(123,227807264501402405606068076548),(124,136904634491092),(129,215425143324316055107249823748),(133,1085497267669508265),(134,10256777031044749778962),(135,131952670105653),(136,72846340961481333786484887),(137,255039224581488759049782706180),(138,1013428677844066463),(139,8634040106778765353000),(140,968380583385489559),(141,968380584794800279),(142,8818602140153620652183),(143,69823399142073763710132376),(144,1013428127954231497),(147,878300893853974677),(149,123157383282747),(150,37783027522080015229632516),(152,1747438439814627332),(155,616563660731806546457431056533),(156,136905372639433),(157,72846377827951733141856409),(158,136901680930869),(159,508953492304863273),(160,117571651902203390482202628),(162,8302007727800288903324),(164,873787398823321755),(165,8892407127548030836895),(166,1035930181091246174),(167,1769956437951479812),(168,69521130645004340710416436),(170,131948912263226),(171,1270046982769172501),(172,1783467236833591300),(176,596759038582123027520885751982),(180,463899901496205347),(181,4132421980222996709406),(182,1823999633479925764),(183,9445818436616130519200),(184,8855392020768249675860),(186,563003286044205141),(187,270367),(188,52228882898952),(189,1805985234970443780),(195,3579091739247865643085),(196,8302025743849005645983),(197,9187559539624941895734),(198,8892344075504383033497),(199,68725584076829),(201,220457316237342),(202,68725584134173),(206,136905372737737),(207,633898146676459634461542580398),(208,9187446939733619212386),(209,1297089471455674396),(212,224855362748446),(215,1121524962290540598),(220,4021750538374968844313),(221,101553901355201108105560096),(222,963880279742406727),(223,616559127186155482906608713880),(224,1058448727910678691),(226,8892402604704668139686),(229,770095),(233,10773132750418941878306),(234,72543482087569745882079284),(235,1080966172667265079),(236,8265096218102433816648),(237,277327585897616809435079098376),(238,1085498367181136041),(239,98967590600869),(248,307042075775525143942646759428),(249,10846928735012546469922),(250,10847144907794660253730),(251,10847144912193109418018),(252,8560329702126107926729),(253,8264979113517006028896),(254,72846562137745039782396073),(256,8043735262827290992661),(257,50033483948105),(258,213860246470686),(260,98531254715220616708169763),(261,128658296504390),(262,309512516020016581033465159684),(265,7822239204514619531318),(266,391847256133115929),(269,217708537167902),(271,118780098043404113621958660),(272,9187559536327413899464),(273,1369156412416294952),(276,2170433252734053109969206095568900),(281,65289927250953363277414549),(282,116560783286356),(283,8781713157803979694253),(284,71335294173754012357468323),(285,1058459173606678686),(287,131956832206944),(288,8892389116999288594608),(289,119859317653594),(290,46734747664413),(291,188182603630526434778720468996),(292,7896044216645155479575),(296,3320792278522405650501),(297,215509513912350),(303,1751936541212688388),(304,1787965338231652356),(306,130304208838818),(308,117661972267091),(310,60478978678855),(311,207996898146096640123558100996),(312,1121528261094211637),(313,8892344063958369771673),(317,12550373482),(319,1769950939722170372),(320,50033617985561),(321,60480052453443),(322,1274554980711415812),(323,100067035119783),(324,15704490083),(325,127558852403371),(326,4132435505867030642718),(327,981902378591215668),(328,131957099823146),(329,14315236413280145072132),(331,62127776063529),(333,1369121227842879528),(334,1369155862660497452),(335,1369155862660481064),(336,8302039257396532437167),(337,1008923978503004246),(338,1058472920455176231),(342,64685353669688806492799062),(344,9445525687243027365996),(352,7248601156),(355,45633759518740),(357,901257829432726516781994573860),(361,990910679573143747),(363,843823),(364,1071983718397567145),(365,252559716987521837669936152580),(367,53881774563364),(368,114903864623112),(369,3800470679781103820851),(375,2251560415268433628941305742819346),(376,131956831387759),(377,1245189),(378,1080992568060010586),(381,13355409495),(382,1080992567657357396),(387,4612194978516494032937),(388,14352012797392025985028),(392,30240126918678),(393,53881573138485),(397,8855491120851175522400),(400,34638576132137),(401,77380144799411771899830473),(404,4612122919274463789060),(405,2535541383795368038074350596980740),(406,309507981847167220024070062084),(407,126456387420262),(413,237712598388891330329757057028),(421,136905305702494),(423,33537051009032),(424,13691756725),(427,3557154857),(432,972895723387838519),(434,113262516986030),(435,13825990839),(436,23576857594774246886965252),(438,1053941280126369860),(439,53332622835743),(440,23576857671343687828996100),(441,954865387798429759),(442,4426843578381645708049639030916835372039520260),(443,14965760055),(444,8389402701),(445,131957100691550),(446,309508586679016413513128443908),(448,53881573171235),(449,12080005125),(455,4631060530),(459,5503410211),(460,698225990808482368784529850389),(461,54832805004209218390840193327301165123),(463,210472778704296257388619669508),(465,215509514051643),(467,68727060471853),(468,118780946512572209063673860),(470,131956831903838),(474,11953868503918762827842),(475,1040449724912836761),(476,216060678782980),(477,1008923976758190138),(478,112163609419970),(479,8389451853),(480,47834326327351),(481,1468225710895726663),(485,65893320042392635933384750),(486,33551639295715910269239300),(489,56631426211919),(490,12027664488512367419458),(491,16949563708187680023882734124367331352),(492,12027736550504854511682),(496,72846340961481884079562888),(498,3652874208093711802418),(500,1040455223410860239),(501,56628808704041),(502,1751946989861617668),(503,574473699433001613256558190728),(505,8389533799),(506,1769961388371099652),(507,235231579674516340720154148868),(509,255039224581479758448336027652),(510,817072465930968527615249891354),(511,255041944849009797557095907332),(512,1765463285496799278),(515,963886879764799528),(516,1765463286167887918),(517,131956831862838),(519,72846082639502610794053768),(520,3136257270044453732370),(521,72846340961485183218540697),(524,2804202359321729925138),(525,9445818464107209818285),(530,963872587053187123),(531,20771155060631400099155115982893334532),(535,31133308234814211884261380),(540,132506654990537),(546,50033618018359),(547,1080966177231274108),(548,2535489386385262585726113167949828),(551,508967238280912973),(552,5050896938168657515807610586448024),(554,1787979085415464964),(555,1906771832616264286537480967405586),(556,8191327264457073377433),(558,62129655504975),(559,277330609097704149235897352222),(560,30830375736082308503060484),(565,255041340828965974745089818628),(566,1121512867528081467),(567,72543851184606650820034760),(568,37782732243541308081405956),(569,32946032764349315459284996),(570,563012081935671300),(571,1008923976489754678),(574,213862461562910),(577,213861655527428),(578,4095600572761775923226),(579,7896026217646117584934),(580,68726725238869),(581,227806659706388154569925607428),(582,46734747705364),(584,12396644407632502292552),(585,152462619176768968098183432978306431131652),(586,463918595945455657),(587,70126220865768382243831944),(588,164382223220766),(590,68010047306142167665787016),(591,1486240109874995269),(594,1008921229322191048),(595,29017724957496355705962526),(596,382838957366747161),(597,1080987069898653896),(607,120895902762751938202714130),(611,441399496283668516),(617,68726054101069),(618,68727060521005),(625,6577430605),(629,14462751801482010001480),(630,22971841336692315527544836),(635,47834259308575),(636,102266796671027),(637,8855274893637262729274),(640,1121523313023369270),(642,307038147393944822736010575876),(646,7869763114865439826423780504436740),(650,307042983687591149205452980228),(651,22971398560786952654913540),(654,1751948089373245444),(655,136904768757973),(656,8892344075504718577821),(657,41376765165887081480164884071265525784),(658,23576045938027306682605586),(660,255041945107354301976417812484),(661,42540326499454122751438858546780045464),(662,8634085149369223168093),(663,117656066449499),(665,118431889817069935260239142110500416094212),(666,4612167956369712259076),(674,1886454757971060501856610796322820),(675,1008922877246545978),(676,8486511197883152646246),(677,68725315903517),(684,25692219515670119061798916),(702,188186835202940982906828505092),(703,56628406009901),(704,309519165554845417148132999172),(706,235231277369251942769885536290),(707,2877975834164675854366),(709,53332421566534),(711,3579060206902641614873),(713,436896998114123807),(721,132507192058014),(725,3542180233401858375710),(727,117269973809090646937665540),(728,15771598906),(729,128106796474565),(730,237712598388891333078536126468),(731,1085496718316200105),(732,102266796212287),(736,11216124824165680447496),(737,663631),(738,121510263562434),(743,3136320331435426938884),(745,118761684983879),(746,1080993115266154620),(747,1987886613936826247715452528852996),(749,8892389113150460780705),(750,12281937944),(751,22972025741072761161400324),(754,8560329700476840427718),(764,23576488659887275137712132),(765,56630352330787),(767,58829375463459),(768,68724644552745),(778,1967626491787464317237145949650948),(779,9445651802879423676575),(780,15704498268),(783,237712598388891330330898038788),(784,77380144857965714686615757),(785,8265096208206829166646),(786,1080966177231274096),(787,237712598388891330330897981444),(788,123710025162926),(789,977398225450041430),(791,131407411994782),(792,29017208394613598349279262),(799,1751937640858533892),(801,1247538881176502276),(802,181974409265182),(804,131956832108628),(805,1053965472334954589),(806,8117540287062723698850),(807,1490733261054509060),(813,32039412254177979615526942),(814,3959873574),(815,32989308690473),(816,179775386009630),(817,7584178250),(821,817073675336435017756311044138),(829,1013428677709832349),(835,1085494518219448521),(839,8560329705424709935302),(841,16108069098),(842,7382818854),(843,15906717853),(844,963886876812124182),(846,23576045938032805247467550),(848,131949717741671),(852,58830784684073),(855,6913015887),(859,132507192090782),(860,9445746396615688134809),(862,8560329705424709935299),(863,8671014676764122529950),(865,12550381677),(866,7181082669),(867,1765473183785664542),(868,277321540013996005395974389764),(872,3154452516),(875,1080992565912174650),(876,1053968768722395188),(877,14647156197320001077252),(878,633898146565729629323939766447),(879,72846525401904322818277536),(880,68725181472797),(881,47834460635158),(893,33551639439835496391606276),(895,128658296504431),(896,8043537089601420869685),(906,242663753566461070070711025668),(907,119858914869302),(912,237708971168674597677161480196),(913,136904231518267),(918,1008908583326974046),(919,7382769751),(920,101855616247213211211022340),(921,12550381660),(922,7584047183),(923,155586130198558),(924,6912696367),(925,97926607328967565196673060),(926,31133418937808199902249014),(927,68726054035529),(928,8043591132797351714820),(929,8892371098751414640823),(932,3252489),(933,2535511673235163099246396581289988),(934,1121512867662635062),(935,59380205166659),(936,136903426228278),(938,117571356758811707972272146),(942,3186987),(946,5839167567),(947,3252501),(948,1085494518219350169),(952,3186971),(953,3219739),(956,3691397151),(961,7584178244),(962,103366241058837),(966,129207246733370),(968,3219755),(969,3219787),(976,3219805),(978,3219773),(981,32439150157865),(985,3136315825087020687397),(986,1324112719359836199),(988,3219781),(989,3252549),(992,3187015),(994,3252551),(996,3187019),(999,8855392028464830570548),(1005,62129588363351),(1006,136904701567177),(1012,12214247429),(1013,47832715681817),(1019,981902378725433398),(1026,46734814650404),(1027,1153058409979584713),(1029,100065961246871),(1030,391843406298685460),(1033,3557056532),(1035,6198664501854346846233),(1039,7584178218),(1042,188421),(1043,7583752239),(1046,14361993221),(1047,436899197472923673),(1053,59380540481577),(1055,68723436593193),(1057,7181492294),(1058,7822320306145646018684),(1060,391858802078965798),(1062,569483248557709473859642834972),(1063,131957099823140),(1065,68725181620297),(1067,68726657818665),(1069,118761551593629),(1071,8043744286523381202967),(1073,65289853509024612403929224),(1079,7248633924),(1085,3800452665382795665433),(1087,1080992565643952187),(1092,7181492262),(1096,1071984270166909123),(1102,2190737947072354134568794595860508),(1104,126452226678852),(1106,131945355190313),(1108,127006881046583),(1110,131953945608298),(1114,8633977015148269445156),(1118,68726725189715),(1119,436900847008587801),(1120,1013430876733087897),(1122,1080966173539803194),(1176,391843407708078099),(1184,1080992566852051016),(1209,67103315453395321059803161),(1224,1040455223880638665),(1225,7382458423),(1227,58830785093719),(1228,837761893560393765),(1229,60453153926215184675192885),(1231,204805),(1232,68725986779165),(1234,8486466154186136076370),(1237,391847256133091353),(1238,810733705035440277),(1239,68726724861989),(1240,68726859587658),(1241,1035950524204638402),(1242,62129789820970),(1243,126452159594566),(1246,441402796966076469),(1247,7379454317792424280084),(1248,7248601124),(1249,53881774612516),(1253,7379454302393490243609),(1254,6107602949),(1255,8389410861),(1256,52232104517640),(1258,5570592804),(1259,1040449725718405270),(1261,46732801245203),(1262,5839142991),(1263,3252519),(1264,6912770084),(1265,843781),(1266,56631426146377),(1268,7584145470),(1269,1826878),(1273,6510305342),(1274,1121528813870391509),(1277,990910679573176515),(1278,131956831895610),(1280,8781695141197050732594),(1281,6510313503),(1282,6510272574),(1284,647230),(1285,1085495069049020623),(1287,8523409194030191943830),(1289,1080987070099226717),(1290,1826926),(1292,6510207008),(1293,136905372786904),(1294,53332152901687),(1296,68725315903565),(1297,1071984270166646953),(1298,11953976594708134690852),(1299,6912786470),(1300,963880279742406694),(1301,9445818464107210014893),(1302,7584145478),(1305,30240126828564),(1306,8389533788),(1307,3691421727),(1308,1085498367583789254),(1309,1486237360290619461),(1310,1884165),(1311,508960090515644448),(1315,126455917600820),(1317,6715425574334409383972),(1318,1957982),(1320,562996688168656921),(1321,50583239729188),(1322,1071984270166646959),(1324,1153024870512320663),(1325,328785314934104084),(1326,55012766376997380338499636),(1327,328789163828871193),(1330,29140413915156),(1331,8855392020764558057530),(1332,53881774686285),(1333,423386199232077855),(1334,59380205264969),(1335,382838957232504857),(1337,5704687651),(1338,47834259382345),(1339,6863008549512208138260),(1340,136904701649097),(1341,382851052866838547),(1342,5192853998051100365851717953306644),(1344,1071983719337238697),(1347,158336117121052),(1348,423386198426705945),(1349,32439150026777),(1350,5839142943),(1351,508967238280945737),(1352,8389484604),(1353,68726725288021),(1354,7181344845),(1355,136904231419963),(1357,10404224894390134603803),(1360,878301993499820183),(1361,131956831846452),(1362,7584178270),(1364,1071983718196240547),(1365,53881908928562),(1367,50583374045204),(1368,50583374045252),(1369,9445746397715199426653),(1370,8389484580),(1371,8892393620595224207441),(1372,50583239802953),(1373,423386199232012313),(1374,1008908583193346100),(1375,32988905938964),(1376,579387977797812130688010534940),(1377,60480052191267),(1378,59378191736873),(1380,508960090515800137),(1381,495452590436704297),(1382,382835108740366361),(1384,59380540547113),(1385,7969952760442783154212),(1390,423388398590812185),(1391,1080987070099832890),(1395,62129319616557),(1396,68727060914268),(1397,6308716599),(1398,8892402629997261234345),(1400,7584178212),(1401,60480052453449),(1403,1071984270166532259),(1406,1053968771004825724),(1407,1040453574143418569),(1408,50583239729172),(1409,831929862539108766377941991472),(1412,68727060938832),(1413,414377900465627165),(1414,436895898602479645),(1415,123709890928812),(1417,68725987065885),(1418,14832083052),(1419,7379454280955094016037),(1421,32989308690468),(1422,12027664488512367419461),(1424,8855274924974350516262),(1426,15705358435),(1428,1121519464799961147),(1430,77380144857966264375173321),(1431,423386199232225359),(1433,5838921759),(1434,463922444504735766),(1436,32989308706842),(1438,8892402627797768020144),(1439,6510043167),(1440,123159933796447),(1441,819742003801809045),(1442,119861130461267),(1443,1058473471284469929),(1445,59380205248579),(1446,6510010399),(1447,7382769755),(1448,7181492318),(1449,58830785093723),(1451,981901275388715101),(1452,29140413980717),(1453,68727060914236),(1454,68726725288027),(1456,6107619398),(1461,562979093835128857),(1462,61026586738735),(1463,51683154124822),(1465,68725986730013),(1466,132507057873052),(1467,62129588101175),(1471,53332018872397),(1472,68727060832333),(1475,53881573171253),(1478,3468397758508429402131),(1479,810740300225806434),(1484,7181320242),(1487,328789163828887577),(1488,1008921229187940551),(1489,9445818463007428960337),(1490,3959873558),(1491,53332421550100),(1492,579425459516293085669589008439),(1493,54429852540964),(1494,9445746397716005167257),(1495,58830784749609),(1496,88859811120687052333850632),(1497,1085496718383702214),(1498,70126220942336723674374345),(1499,8560329700476840362137),(1500,7896107285735126392890),(1501,436900847008981065),(1502,131949717741675),(1503,8634085131779922862176),(1504,8892393620598916128926),(1505,58829979541554),(1510,1153058409375523029),(1511,6308716575),(1514,1085491220087218353),(1515,12027736557651680100423),(1516,8523395678282567352406),(1517,98967321804837),(1519,53332421550153),(1521,50033483989069),(1522,360328106927792153),(1523,7181156399),(1524,61028734484559),(1525,441400597942820917),(1526,46733204037661),(1527,51682885672982),(1528,59380205002793),(1531,59379332751396),(1533,3579091728801565548576),(1534,6510313551),(1536,50583239565331),(1537,481932994589155381),(1538,51682885673030),(1543,10268672054),(1544,53332153114646),(1547,9445818463007429755053),(1549,1071983719337238694),(1551,1085498367583903945),(1554,128654940856372),(1556,6912925775),(1557,1071984270166769703),(1558,6863008549516570624054),(1561,14757800630218742456355),(1562,14647174186978827886626),(1564,51682885148691),(1566,68726389317673),(1569,463904850439495721),(1574,34636696854536),(1576,29139474259987),(1580,7584178238),(1583,68726724976685),(1584,122060287959063),(1585,8389042221),(1586,8389091373),(1588,423388948615307290),(1589,119861129420883),(1591,85232590967013041462542359),(1594,100617393963032),(1597,91882531750321765860360232),(1598,58829979705394),(1600,8892393620048757522607),(1602,8892398125847408255189),(1603,109959484973125),(1606,1071983718196240559),(1608,53332622811168),(1611,120960574849045),(1612,51682885574723),(1614,136905372655817),(1615,13624737989),(1618,999917328266616985),(1619,62129588314185),(1620,7583785007),(1622,954862088324022309),(1624,900769958958088212),(1625,62129588052009),(1627,1297089475482230814),(1631,382846105198862361),(1633,1008923978503028819),(1634,328785315336847385),(1635,328785314464317460),(1636,101553901350688712183808008),(1638,123157852536928),(1640,1342130966160039973),(1641,1008926177660477526),(1642,8322236474),(1643,1085496718383702182),(1644,6912958543),(1645,8523364145386782736542),(1646,47833655304214),(1651,9187451444438664585364),(1653,5503361059),(1655,59377654865956),(1656,1071983719337189542),(1657,129206844031034),(1661,1013430876867567764),(1668,59379332751380),(1671,1085496718316462281),(1673,445903097857089556),(1674,68727060840484),(1675,563000536661114930),(1676,68725584338964),(1677,30239925461017),(1678,3691397167),(1680,68725584339004),(1681,68726724976693),(1683,7584014415),(1684,1040449724912951465),(1685,7584096335),(1687,47834460725325),(1688,53881774465043),(1690,68727060832341),(1694,6107619390),(1695,3800358079344857653273),(1696,213307940339721),(1699,6107619350),(1700,4899495972),(1702,7181492286),(1703,382846104058011668),(1705,562979092895604761),(1706,6107414559),(1709,463920795237367881),(1710,56630956449865),(1713,47834258989081),(1716,32989040255012),(1717,53332421337143),(1718,7382720599),(1719,130305551278274),(1720,59930027982901),(1721,884741),(1726,77380144799411771899814089),(1728,1121517267924459716),(1731,11342413878),(1733,98531217871280312601346114),(1739,37386952409108),(1741,8892402629996791333040),(1748,7181205540),(1755,1080987070233444447),(1756,1035951073959657567),(1758,123159664623711),(1763,563008783870500905),(1769,16108044397),(1771,963886880972759098),(1772,1080981572541087827),(1773,131957099823172),(1776,8892344074404938457247),(1778,1008908583193346172),(1784,1053942376751988790),(1787,131957099831356),(1791,1053968768857079932),(1795,128658296373316)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2421387 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18dc48f8bcd0e99 0x8ca0c5c0810316 0xe841e284df10b6 0x142c18784050806) (w 0x2474017848f1222 0x12c0c58727123e 0x238418c88cb121e 0x20404e8917062e)) (q (w 0x3274020409d8a02 0x20418c809d0c7a 0x20601780328083 0x2761e78591085d) (w 0xfc404e80591225 0x238418c88cb103a 0x10448c80cd062e 0x243a04ec9170ea2))) (q (q (w 0x2464066809d0272 0x356a04ec7510082 0x245402c89130fee 0x1d440d783190e0a) (w 0x3343928807121e 0x247c04e80411232 0x1660f08cc48083 0x17bc51380cf0d39)) (q (w 0x1165018044813b 0x3365018bfd0b0d 0xda20c5c6b50dd5 0x2fba0c8c9dd1442) (w 0x65e08482e9030a 0x2fa422e8b2f0d99 0x17cc0cb8532835f 0x2db431842338dea)))) (q (q (q (w 0x65c12a86d30d9e 0x17d437a81af0466 0x20c45fb8d150e22 0x31ac4aa807b0cfe) (w 0x65e2b784c116ae 0xeac30280050df1 0x6be0b184ec800b 0x8ce03882b905cd)) (q (w 0x11c2174cc350435 0x234a202c5ef0d5e 0x814149444d861a 0x27ec32642939952) (w 0xf2c15b8d1c89df 0x16b45a143cb924e 0x140657f89d719f6 0x2a941ae845d094d))) (q (q (w 0x1c1c4b3867318b2 0xbdc48a88270b7a 0x65c2b8445d92d6 0x59c1a2806904b2) (w 0xb0c48a870f0e22 0x8143d187df0cfe 0x11742728d271666 0xbdc48a88270b7a)) (q (w 0xf2a0cbc92712d6 0x24542de831d061a 0xbb20cbc19705ee 0x2ccc0808955054a) (w 0x7ac18588ea854b 0x60c17682a512ca 0x255424d818d11a6 0xd7438f85891666))))) (q (q (q (q (w 0x189a152c19712d2 0x138c548845d94da 0x24e40128619156a 0x259c6a68965183e) (w 0x1c7434d85bd1062 0xd8c11e81c48c4f 0x78431382a5000e 0x2e9417686f5124e)) (q (w 0x2ccc4aa81730ef2 0x1c7c0c1871d0d36 0x25ac0cb896906ba 0x16245a28aba8307) (w 0x128c0d58521018e 0x13b40e68ab4838b 0x2dd42188967054b 0x153c0b381c500f2))) (q (q (w 0x20c4337870f0e22 0x23ac154896b0586 0x25540cb89690556 0x29a0e2c30d11a6) (w 0x1b9c31c8965092a 0x1cac4188955038a 0x234c25182ab11d6 0x16f418683cb063a)) (q (w 0x11fa053c19712d2 0x1c4b3842907be 0x6ac0d38baf00f2 0x143c60f85eb12ca) (w 0x1cac25180a70c52 0xaac47582a70552 0x53a053c19712d2 0x153c3bd870f0d12)))) (q (q (q (w 0x5742f481a3039a 0xb940998cc70336 0x12c5cf81e70b56 0x20c40c688d314be) (w 0x25ac0c1872b0b7a 0x24e415588eb052a 0xa9c31484e5014e 0x25920c6c19712d2)) (q (w 0x2e7c0f081eb0c5a 0xa54372830d11a6 0xaac053893911d6 0x1e120d1c19712d2) (w 0xf2c0e18cc70692 0x7160918a5f020a 0x68c0c68955089a 0xaac47580a71272))) (q (q (w 0x65c4b485bd052a 0x12843378d9a814f 0x63619a83510e22 0x23ac0d1c25514bd) (w 0x18e431d84ed1272 0x27043088965087e 0x322172c1671062 0x97c0a380fd0f0a)) (q (w 0x1bd42fa85f30ee2 0xd1427187a30de6 0xb940e1825909da 0x3260b382c31062) (w 0x51e4b28baf12cd 0x19bc38780c90e21 0x234c39586ef1b36 0x63418683cb063a)))))) (q (q (q (q (q (w 0x25ac0cb89690b7a 0x68e12c81a28193 0x1c4421f816709da 0x140c42f42e58e1e) (w 0x17842ec813301f6 0x19bc0cf816f0336 0x2f9420183c505ca 0x24e418588eb0096)) (q (w 0xc7406484810946 0x63418688d30796 0xb0c2de8831014e 0x65c4b4872b12d6) (w 0x5aa053c18305ba 0x274425381c504ae 0x168c0a340c98096 0x288401d41478d6e))) (q (q (w 0x14643898955128e 0x17a42f5854f0a1e 0x24e42518147034e 0x1cac16185bd0192) (w 0x1c6c2c489930306 0x29c34d871d06b6 0x11344b5819712d2 0x2aca01dc30b11d6)) (q (w 0x51c38781a70296 0x23ac38d85890076 0x1a6c4c989270616 0x25a4395896b014e) (w 0x64201dc717032e 0x117455a40a78a96 0x259c01286191522 0x3262f8873f1062)))) (q (q (q (w 0x1be20a3c36306c9 0x60e08384e90772 0x10820c6c7410f19 0x17f421a84630c9e) (w 0x1b320cbc6650cce 0x9d4227814f0812 0x31645528343032e 0xbd41d38b5b15d2)) (q (w 0x240441889670ce6 0x6320e2c6cb0076 0x25ac0e2803b1062 0x215c1218926831b) (w 0x24040ee88eb0006 0x6344b4896b0076 0x25ac001878c838b 0xb9601d82439202))) (q (q (w 0xb94064c0c912cd 0x25ac2de81c51272 0xb960c28586838b 0x1abc5d78d4d16a2) (w 0x3472176c6a90bee 0x3f408942f5855e 0x129a089cba51a36 0x17bc57982d70d5e)) (q (w 0x3221a8c71d030a 0x1c6c1a889650d6a 0x25ac0e2869b0b7a 0x69c50a85e88193) (w 0x1cac0e2869b0b46 0xd4606489390946 0x15bc07f857d0e95 0xa0c5578a7d0ada))))) (q (q (q (q (w 0x1a6c4188955168a 0x251c01d8901038a 0x143c50a85e281ff 0x128c39581c50d36) (w 0x3fa1b1c0c91272 0x234c01d89010402 0x35f40d380be81ff 0x7141b180ff018e)) (q (w 0x1ae44b5810b11d6 0x32449c84a30e56 0x249a05fc35112ca 0xec48080030e66) (w 0x2fe05f854f12d6 0x32605f866f0e1d 0x3fe2c48a4d0389 0x187c16284c30df1))) (q (q (w 0x25941df86c50582 0x259c59287110c16 0x14840d38b750b46 0x3242a780ff0bd2) (w 0x2fc33786d512d6 0x24042de88310e56 0x4ba01dc1c50076 0x6344b440bf98c2)) (q (w 0x12e437c403b8076 0x3fe169864c8193 0x76a0c6c43d0371 0x9820dcc2051a82) (w 0x160403641c5857e 0x2bac2cb85951a3a 0xd5401d89631062 0x11c2100c78d056e)))) (q (q (q (w 0x264a169c9a118ca 0x96409884ed08fa 0x18645488ab50ad6 0x2d3400c86551062) (w 0x1c5c161803b12c6 0x19f462f435192d6 0x15ac12c853286c7 0xd962c9870f0e22)) (q (w 0x9fa1e5c67d135d 0x80448a43df816e 0x259c309896b05ee 0xec40dd420186a2) (w 0x20c4169440389a2 0x25944b5803b12c6 0x249c5a680b10402 0x259c01d89630e0e))) (q (q (w 0x259417b891506a2 0x57c20142018402 0x1f4c1a2806702c6 0x1c6a169c25d0f46) (w 0x22438d412d825a 0x80412143518b2e 0x4b42ca82528487 0x245417f87008807)) (q (w 0x53c2018b4d0813 0x20c44b380190046 0x804480824316e6 0x6601d896312d6) (w 0x240400c82f50811 0x25ac12189670402 0x8e15a82608033 0x50201dc22f0079))))))) (q (q (q (q (q (q (w 0x344a100c3970756 0x2417742438de6 0x2650482b70106 0x7cc0da800d0cd5) (w 0xffc15a80c885df 0x10260a784ea8193 0x10a6019802f0c91 0xd2a04bc9f5012d)) (q (w 0x142c673434b8b1a 0x146c08285228863 0x113e42b894c889b 0xc3c47e80330e0e) (w 0x1176040823511ce 0x137c1de839d037d 0x620dfc50b0862 0x35b4023439d8e12))) (q (q (w 0x35b447f40478032 0xc5c04b8019008e 0x11744fa8077061e 0x25c2023c7090e0e) (w 0xc3c18b834b177e 0x1de1ce8707008e 0x2d04669844d16dd 0x11743938a1b179a)) (q (w 0xcc18180410c6e 0x1c3c298804700ee 0xca023c39d0066 0x11e0238707004a) (w 0x940238b250341 0x1de22e87070066 0xe7204bc4990459 0x241c4828b510b32)))) (q (q (q (w 0x11c383830f11fe 0x39c1bd41a180ee 0x2ea45d7811681cf 0x1c1c59280e70272) (w 0x1174181804100ee 0x2c9418940e7808e 0x640738959096a 0xc0c03b87070082)) (q (w 0xc5c38480470342 0x360409b80ca808f 0x7a03bc50b09ba 0x6203bc07708a2) (w 0x154c29f40e78e0a 0x2a5c05941178c2a 0x64382893e826f 0xc0c023808e8343))) (q (q (w 0xc5c09b408f8272 0x23e023808f14f2 0xcc187800311f5 0x11c059808f026f) (w 0x11c09b80b2811f 0x4e62ca8580826f 0x4aa1a5c7dd0851 0xd2c18b830f033a)) (q (w 0x25221a5c0470166 0x251402380b3143a 0x5c21dec08f005e 0xef418b819d061e) (w 0x11c0208033005e 0x4dc181808f0696 0xcc023813c805f 0xa3c2cc8150811f))))) (q (q (q (q (w 0x64017808f11fe 0x2f341818076811f 0x1ca401783f10632 0x11b405940778a22) (w 0x1dc09bc081008e 0x32c26b81be80ef 0x142c01783f1003e 0x252400fc3190606)) (q (w 0x1de040808f00ee 0x16f40238b290165 0x35ac020408180ee 0x6402380b30102) (w 0x27c1bd407780ee 0xfc4077851e8103 0x202047c0f9005e 0x1dc07c808f003e))) (q (q (w 0x49a00fc0770e0a 0x846b787050d2e 0xbc1f884dd09b2 0x8603b80f90632) (w 0x11c059851b0255 0x20603b80f9062e 0x20401085770255 0x3e418b80470166)) (q (w 0x204381402180ee 0x7e00f87270042 0x88402387230165 0xfc400f850b1436) (w 0x34f40734021805e 0x1041aa8b77120e 0x23fc02380b30606 0x2cc019883f0042)))) (q (q (q (w 0x9c446f4021808e 0x11c31280470042 0x844fa812a8043 0xc5c00f80470166) (w 0x156200fc30f026e 0x8626584cd01be 0xbe11e836b03f9 0x241a019c1a90ff5)) (q (w 0x2c9433288f117e2 0x254c64387828083 0x14ca023c983130e 0x14fa03bc5f30bea) (w 0x26c32640818286 0x1554481408f812a 0x5fc54d409b9216 0x15a04fc53b0a82))) (q (q (w 0x194202bc225062a 0x7c32940b3803e 0x3be00f852a8197 0x2a8a00fc01f0131) (w 0x1c1c47c40998c8e 0x49e2a6801881f3 0x2cb209bc5190939 0x18e41f0413d8d76)) (q (w 0x5c6015824682a3 0x40a0bfc02d0ab1 0xa41cf410380c2 0x51628c8144833b) (w 0x29ea0dfc46f0955 0x18411441fd8966 0x7e60fc8bb48443 0xea2112c33d06f9)))))) (q (q (q (q (q (w 0x413742299ae6 0x82600682088003 0xdd2013c0270a19 0x10fc2a2423d8dee) (w 0x1de37a8076848f 0x62137c5770031 0x15ec00c42718af2 0xc0e2d28018851f)) (q (w 0x62187c5a70031 0x14c421540198b52 0x76298801c862f 0x16ea18cc5310e15) (w 0x12bc658434b8a62 0xdd637a83e486d7 0xb8a0bac59102e9 0x1bdc04f42e38dea))) (q (q (w 0x61598000813f 0x8f2111c223053d 0x18c123423d856e 0x1de379807680c7) (w 0x254a123c10704fd 0x237214fc961180a 0x35c0bf437b9396 0xe7e23e871c86fb)) (q (w 0xca21d4ca0904a5 0x9d404b43bd8b1a 0xf4c0f682ee812f 0x7b62fb88891586) (w 0x17a202bc2ab00ad 0x1b22177c49b061e 0x69c2d1430f9aa6 0x105423d83ee87c3)))) (q (q (q (w 0x9c4147807887cb 0x5061c0814084e3 0xa3e00385a31919 0x19821c0c2610fad) (w 0x72c5468d8b17d2 0x24321f7c4b51ada 0x155402244158e0e 0x24411140458b1a)) (q (w 0x10ae28986bc8853 0x15a428b82550e21 0x1b4c3528a350ad6 0xa6a218c48f151e) (w 0x12bc073429b8d4a 0x17d412c8170889b 0x171a228c6090c22 0x94a22ec71b156e))) (q (q (w 0x1c6a236c7651666 0x11be4138b4d0d8e 0x116223dc6a50d8d 0x10ae28986290856) (w 0x158c1a3817b0f4d 0x156c07344598ace 0x9045d0818a88ff 0x1ac438e44959766)) (q (w 0x1aac210435b86b6 0xe72210c6690cca 0x761a48333003a 0x21ba199c17b0fc9) (w 0x14f224cc4d90742 0x29aa193c6f7064e 0x34f44ab449d830a 0x112c0df44ab93e6))))) (q (q (q (q (w 0x130e0e6860a837f 0x35b438d858d12ad 0x137e1d0861089af 0x115a0b8c1b302e1) (w 0x322005c00b0722 0x10242e641b399d6 0x2761e2809c89d3 0x8a275c1c90c19)) (q (w 0x3f409740238566 0x84c48d412f81aa 0x1aca109c90f123a 0x138c2eb40338066) (w 0x140e37a82af0572 0x28043da820f0195 0x15ca285c2e70df2 0x4245f7450d848a))) (q (q (w 0x12bc5f141098b42 0x146e25680a48a23 0x2fbc246839707bd 0xb321efc4ad1932) (w 0x1ecc4e1451f8046 0xeac2fc45218df2 0x14ae31489908a47 0x7ca0d9c4e70365)) (q (w 0x110c55841b7836e 0x1e4c1fe44e78882 0x3161ff8253018a 0x53c05683b30581) (w 0x1be21d9c253040a 0x2c8415b877908d6 0xff64978841123a 0x14ae1f18c8d0a55)))) (q (q (q (w 0x476295811d141d 0x14ac08e86c10c51 0x14ae18184fc823b 0x2572093c42d024d) (w 0x34bc390442d9ada 0x14ce2f8894c8a63 0x35b229ecd1d00d9 0x2c2a2a0c8ff0db2)) (q (w 0x4c22a2c4af0aba 0x15140bf454d8d8a 0xacc15a86c50c1a 0x73c25785f11732) (w 0x5fc3d9860c8ab3 0xfb40984573856a 0x15de54a86c517da 0x183a16fc2df07f5))) (q (q (w 0x198a2bcc6f90f66 0x20622bdc7831476 0x365c40c457d8fd2 0xa601680290056) (w 0x2407d8123003d 0x2a542a6401f974a 0x39623580e48057 0x87c14681250b99)) (q (w 0xafc15e83df0a4a 0x1be45bf82530b0e 0x12b45468c11180a 0x55c634421f8396) (w 0x19e42614157899a 0xb246d4428d8be2 0x1be415a817f099e 0x1b142f88a7307da)))))))) (q (q (q (q (q (q (q (w 0x12bc0ab402b8056 0x61e2b1818682af 0x270a164c7790b55 0x94a104c209038e) (w 0x2c453986f907ea 0xe2c32d446b8bde 0x132c29d81cb19b2 0x12bc501845f030e)) (q (w 0xa140ab41878b1a 0x12bc26583ab19d6 0x90c16841579802 0x27340154243833a) (w 0x43418842858a8a 0x25fa188c76b04a6 0x166405244c390de 0x1b8a266c8fd11fe))) (q (q (w 0x1f141308bd7020e 0x209c53985f30436 0x349c15781091556 0x16ac0c1847a820f) (w 0xd545758993174a 0x23fa0c1cca90ef2 0x2ac2292c8fd095a 0x29a413f83ab0a1a)) (q (w 0x14363d086f5057e 0x9f423481810065 0x10b469e8c0517de 0x10b64ae8599129e) (w 0x15364a6837318b1 0xee42d7800513b5 0x1be412982050436 0x158e0b38504800b)))) (q (q (q (w 0x9d412683250b09 0x2a944da8b990362 0x2bc43c1866318b2 0x3f404143258d3e) (w 0x197416d8581974a 0x16bc06d848285b7 0x237c65f88fa8b27 0x164c26745a59192)) (q (w 0x24746db81d68b27 0x169e1dc860883af 0x7a0fcc64103f1 0x2bac4c983550b12) (w 0xc4684401f89ca 0x15344a745a9927e 0x12b45a680a48a9b 0x16345478250814b))) (q (q (w 0x198c3c186711a56 0x23b44788aa50d3e 0x1514257800484a3 0xabc413859b0a22) (w 0x7245694005946e 0x175e00489928b77 0xe8a2ecc31f18b1 0x177a1efc76507be)) (q (w 0x30cc34e45e183c6 0x2db45ac85168bd3 0x123c1578a8f0da6 0x17de28c84168a2f) (w 0x53c06a81d105a1 0x2c342c940d58772 0xe122c9c6f916fe 0x107c2fc4385828e))))) (q (q (q (q (w 0x14ec50185ff0172 0x12bc5d380cd18d2 0x1aac0e589f30aa2 0x1c6a20fc58d0e36) (w 0x20122fcc5950d56 0xaa2fec407039e 0xc0447045ff961a 0xce432180bc8c2b)) (q (w 0x183458d82d1075e 0x189e0e785f1051a 0x17c45398577170d 0x233414089248aef) (w 0x804437462d921a 0x2ad41e5813109da 0x20645288a210e22 0x1494012890b1192))) (q (q (w 0x309448388fd11fe 0x9c407742019216 0xaa42ac8019034e 0x320437888f5000e) (w 0x1cac3378025027a 0x5fa09ec4a30c72 0x1be452882b3056a 0xd042bc88c704e3)) (q (w 0x2fc447a84070e22 0x4f617f813d0be2 0x945f886f514c9 0x4f44c188f10062) (w 0x371c4a9403185fe 0xc4473894d0a66 0x16a2018c2ff0402 0x1c441a1802b8056)))) (q (q (q (w 0x239a09ec0251ae6 0x2114100813d089e 0x23f2018c03105fe 0x85a100c90b0912) (w 0x101e47a83cb839e 0x101c24483cb11cd 0x69c0cc80190402 0x19bc5ba81490086)) (q (w 0x78410386bf052a 0x1bbc373836707ba 0x10e451c8cd714aa 0x1ad439586390946) (w 0x106402c40438b6e 0xf141e381fd0c6a 0x1694429854b0762 0x232447f88fb11be))) (q (q (w 0x81202cc84511fa 0x4c454689dd0da2 0x318c03d82ad039e 0x36417985fd00fe) (w 0x12c187407f908a 0x32b449a8c630c02 0x16403f88e7119e 0x1ad4021884505e6)) (q (w 0xc636580310b6e 0x29b412784610cd1 0xadc15d82b909da 0x29443888aab09e6) (w 0x23dc01281051442 0x23f446488ff0a4a 0x242c40c8c25120e 0xa2413483128087)))))) (q (q (q (q (q (w 0xdd41384059923e 0x38440983ed099e 0x234460188ca80ff 0x15b4098807f11b2) (w 0x15f41a083430c32 0x16602c80250e22 0x239c69182351245 0x14cc4a9867517e2)) (q (w 0x10c02c8149929a 0x42426680e68087 0x23f447f852511ee 0x184c01880431032) (w 0x23d40ee894280b3 0x3841578a65091a 0x66648f826911ba 0x2faa0fecd1901cd))) (q (q (w 0x232c510810900ee 0x3840fe407791a2 0x364631807703fb 0x10c35a81990afa) (w 0x16602c86130062 0x24440828d4701cd 0x10c02c88cf128a 0xe12018c0310c26)) (q (w 0x30945364043869a 0x46a02cc90b004a 0x1f0400883d9070e 0x1f4c31a8c8d1552) (w 0x2f9400983c508b6 0x16dc35a88df0b4a 0x23ec1d8885300b2 0x1b2c48588fd1192)))) (q (q (q (w 0x1d0c27286130b7a 0xdac1ce40118062 0x237407085771266 0x4c203bc8471306) (w 0x4f403b407f80fe 0x205c4a140778e86 0xc4cd411b91ba 0x1dc2db87070236)) (q (w 0x33cc4a640778e86 0x254c08dc5350006 0x16f400880771052 0xc0c4c840118062) (w 0x16424488fb00ef 0x53a09ec90b004a 0x331425881cd048a 0x18d43e081e107b2))) (q (q (w 0xf1422d87d30faa 0x237c2d28be50026 0x232440c84e50c26 0x23e20ccc8fb0762) (w 0x335c0f087070cba 0x23ec42981990c76 0x23dc09e86b51a1e 0x16f4365890b11fa)) (q (w 0x12a209ec0110062 0x2a543628b010ac6 0x12bc18189911286 0x237415780e10df2) (w 0x211c48f89830512 0x264401541998b7a 0x1c441a184890606 0xc40cc80250afa))))) (q (q (q (q (w 0x39a015c13d0022 0x343c46e80e106d6 0x73605d80e68333 0x4f40cc81fd1022) (w 0x1782015c0310056 0x18046288cc51a92 0x248c11a88e7195a 0x24d40018c6316d6)) (q (w 0x244415781491a1e 0xac41488cf12a6 0x460188011027a 0x6c40984b10bbd) (w 0xae1578d310df2 0x23ec018c54f0071 0x4448580590c32 0x13240b38abe80b3))) (q (q (w 0xacc07b860d0a0a 0x2fc45cc86770cf2 0x211c47a8bdb0ab2 0x2fac182891e81ef) (w 0xa2413485bd01ee 0x16400889611306 0xc6018861881ef 0x2c5c1b6413d8022)) (q (w 0xc540ccc025116a 0x3dc02c8011027a 0x15dc2ac8cd481ef 0x13fa09ec84711ea) (w 0x4444de81fd8606 0x18ec1828bb7123e 0x144c4c18289027a 0xc60188198827b)))) (q (q (q (w 0x7f40ccc57d0175 0x18ec1828bb70222 0x4f428981230062 0xc6008805901ee) (w 0x4402cc1230399 0x3de48588190062 0x1ad407382fb1471 0x139c12e8514827b)) (q (w 0x270c5fb80e31ae2 0x2f6c09e89431a9e 0x195436585b711ea 0x79c236413d908e) (w 0xee43a2804f0432 0x2f6c37c89db0906 0x774157884711ea 0x1ad4008812307e2))) (q (q (w 0xc407b813d123e 0x2eac12e8610839b 0x36c031819d03a2 0x1be426785f301c6) (w 0x250c6438ab119d6 0x4f448f82af039a 0x44091896104d2 0x39a031c0f70062)) (q (w 0x16206dc1230332 0x18c0188011105a 0xbd41ab88e080c7 0x6465468190827b) (w 0x2eac221825d0339 0x2b144e18a531a92 0x66647a8bdb1a9e 0x18ec5a38af70855))))))) (q (q (q (q (q (q (w 0x29cc0cc41cd8d6a 0x36a0f3c943190e 0xc40e681e70602 0x3dc00880630ed2) (w 0x4c40bf863e8023 0x318c06c860113b6 0x33ca018c1cf14e6 0x254c47e81490006)) (q (w 0x2702008c01100c7 0x2a34238868b135e 0x23fc2928c290a96 0x186a06dc90b1032) (w 0x9436c8609163a 0x291c48589050d5e 0x52623f84ca81ef 0x5241be80c102fd))) (q (q (w 0x1f040bb820901ee 0x294461e813108e2 0xfc4272881911be 0x1be448286af077e) (w 0x3064648a471216 0x186c2b7825907ed 0x2704388871d0e36 0x206401286d90c32)) (q (w 0x242c16b83bf148e 0x96c0b840f7920a 0x1c7a0a4c60d0582 0x17ec34e8179189a) (w 0x103402483c5144e 0x29440a483a1082e 0x1be435782d7077e 0x242c060820f0132)))) (q (q (q (w 0x143c2518905148e 0x3dc22688c905ba 0xfac07c40998602 0x4447b890511be) (w 0x1adc0d282b08183 0x7743378b750d36 0x526395810b0556 0x4448580f70182)) (q (w 0x4448280db0132 0x8140bb89728133 0x4c10687d30606 0x237c2d281c717ca) (w 0x23ec1d888190b7a 0x1b2c17f88c91216 0xec4160868904b6 0x30648588fb05ae))) (q (q (w 0x2cc3958ba317c9 0x241452388df14ba 0x140a0b8c8c911f6 0x5e655c86f914a2) (w 0x11c42b780df1601 0x83c0bc86f71a36 0x232406088f702e2 0x19bc4e1825b1032)) (q (w 0x242c4f283b10582 0x16448288fb148e 0x241406d809901ee 0x166008890b1032) (w 0x1d1c0288cb70269 0xfec011827f0efa 0x3441e98d630756 0x1be455782b3056a))))) (q (q (q (q (w 0x25f44b080e10bde 0x26642388dd04d2 0x4c41f685730df1 0x30663180d909a6) (w 0x1ec68b807f11ad 0x30437986f50bde 0x28f463180d914e6 0x14aa04cc09900ff)) (q (w 0x82c4c183c5050a 0x2afc12e868c81a3 0x289c06781b717e2 0x1fbc3c587c3163a) (w 0xad41d5802304fe 0x211c37c8a69099e 0x33e53985ef01c2 0x1abc0688655089a))) (q (q (w 0xb7428784e507e2 0x18a2068c97d0bde 0x128c19185ed0bb6 0x34446e40db8a1e) (w 0x1342068c07f0d96 0xd3c0ac841109c6 0x744130874500a2 0x12c416383ed039e)) (q (w 0x1be42638a731a62 0x247c07085ef055e 0x1fc42388dd12fa 0x16f404c80d107e2) (w 0x1461f880590022 0x211c47a8bdb05bd 0x274139407f8bde 0x2a34157807f041e)))) (q (q (q (w 0x16453986f907a6 0x17bc4b0826900a2 0x77203fc01112fa 0x23bc323805307ca) (w 0x30204cc5270946 0x28f401880990bde 0x29cc060409994e6 0x4404c807e813b)) (q (w 0x303a03fc05900a2 0x28dc1884099855e 0xfd41818ca5123e 0x26437c84af0966) (w 0x13940918a730d5e 0x2664be85ef108e 0x105c1ed85c50071 0x23bc323805304e6))) (q (q (w 0x1852029c5270946 0x7cc51383c504e6 0x5b4238878f146e 0x17bc1df82d70d5e) (w 0x318c06c803100a6 0x2640088a73147a 0x4402c805100fe 0x59c537804c80a3)) (q (w 0x1d143e9848b1992 0x1bdc2e783ed00ce 0x73c0e481d10a42 0x25f42f7804d9386) (w 0x1b2c4238943190e 0x318c0ce40538b7a 0x17d42f9848d10a6 0x24f41d8804d0de6)))))) (q (q (q (q (q (w 0x28f404e404d9072 0x144029804d0bde 0x1b2c2de801100b2 0x97c1da84ea8023) (w 0x13603581310f7e 0x46a028c4b70972 0x14e4a988290b7a 0x115c12f839109ed)) (q (w 0x63c69e813108e2 0x318c1df80030b32 0x23f202ccceb05ae 0x46008805380a6) (w 0x168438f81811669 0x318c06c857280ff 0xffa04cca730df2 0x210c4448d4d04f2))) (q (q (w 0x8144d082d281a3 0x343c48282d708e2 0x2064365817511fe 0x1c4c34580251406) (w 0x2a4c485856517fa 0x87a06fc90b1206 0x25d44b0871f0eca 0x1bdc37a80991b7a)) (q (w 0x260a070c82d055e 0xa404c89750bfe 0x23b207bc6f70dea 0x343c07b411b9526) (w 0x4406f86cb01c2 0x9c12a819c826b 0x38c2f98b7f0906 0x131c566880513b6)))) (q (q (q (w 0x2f6c5398a65059a 0x9e1c1897511ea 0x1ee2f9807b0485 0x318c53980c10bfa) (w 0x94018811a8183 0xfc401380c11a1e 0xc6008838301be 0x2a341ca810307ad)) (q (w 0x33ac37c80a50eca 0x258434c829f0396 0x2964ba8dbd04d2 0x7c129845917f9) (w 0x346c0e481d107ea 0x292c37c8a6f05ea 0x34a414488dd123e 0x25d40528d0f076e))) (q (q (w 0xe0c30980df07e2 0x29609a80310022 0xa8c25780e70c31 0x1ea060caab0df2) (w 0xaa03dc6f30bea 0x1864311864b098a 0x1be40608d0f1a52 0x29406c8c6300f6)) (q (w 0x37c09a83830062 0x33c46e402b8022 0x247c32a84e50602 0x1bdc15780f701c2) (w 0x4c2018c9750162 0x280c1f68c910ace 0x1be42bf859702ee 0x29cc16b803108d6))))) (q (q (q (q (w 0x211c4be89750bde 0x1bd437b80988063 0xe0c03d809c8133 0xc403dcc630132) (w 0xfc401580318d96 0x124a015c01101be 0x7dc05884710b2e 0x134006838f055e)) (q (w 0x85c62884830c1a 0x1b442e0829d009e 0x248c11a88e7195a 0x277c3a481310006) (w 0x318c0a7879b02b2 0x23f45b983791052 0x25241f886cb12a6 0x23da015c02b0022))) (q (q (w 0x94c46f8d1d0b6e 0x11c40a78419120a 0x270c2688bfd02c6 0x1bcc37b84b30962) (w 0x9434586890e26 0x2a4c1d88ab91406 0x206448188fb0aca 0x146c4b0404d9216)) (q (w 0x25d45a688471b7a 0x13c00f8cd4809f 0x79c17f891f169a 0x1344a1897517be) (w 0x13403d80110056 0x280a04cc0110056 0x1bdc2e7846b0ace 0x25d42f782d70a42)))) (q (q (q (w 0xec4014807b12fa 0xac02680990062 0x3e2008c0630022 0x23fc3b28a8d0526) (w 0x242c1928907023a 0x242433f88bd1032 0x2c0a015c90b0022 0x64410282550fa6)) (q (w 0x209c38881090eca 0x23dc03b88ff0063 0x15b42b788bd0056 0x20642de8a350ab6) (w 0x242c00889090cfe 0x1004196402b87e2 0x8bc47f8bef0dc6 0x32a40ea80b9016e))) (q (q (w 0x13b410784190eba 0x964228814f0262 0x2fdc38885f50be6 0x15bc3e78a6d1a12) (w 0x23ec1d88a350ada 0x2064484867f0056 0xae0088aa31216 0xc944c182ff0ba9)) (q (w 0x1ec008898704d2 0x2584083891e809b 0x13403d882d130e 0x13600883f10c26) (w 0x374c24482851305 0x16ba04cc077023a 0x55c10286f906ea 0xbd451b82af15d6))))))))) (q (q (q (q (q (q (q (q (w 0x261c48f80050e6a 0x27342a28511095e 0x1dc04c807b000b 0x2660158011009a) (w 0x29944ed80e300b5 0x2f6c0878bab027e 0xabc1db86f911ea 0x211c4c3891f11ba)) (q (w 0xa5c0c8405b87e2 0x27625687650a62 0x29603d8d8703cd 0x250c64382ff0331) (w 0x39a05bc07b14e6 0x2dc03d8047000a 0x1600880990056 0xecc0728bed0b0d))) (q (q (w 0x2b9c16b818508ce 0x1c744db871b0bde 0xbc44c3897d0d2a 0xac03d8047947a) (w 0x23e2002c011000a 0x16742a1402b873a 0x299421180998172 0x1600280528183)) (q (w 0x242c4818d351211 0x13402780a480a7 0x136008800500a6 0x9c223870701ed) (w 0x14c05b83f11a52 0x9e0268011000a 0x1be464380d500b5 0xfd45bf8b0d0b26)))) (q (q (q (w 0xabc5a6882704a6 0x34ac0268027123e 0x29cc4ba8987108e 0x9e008800500a6) (w 0x14026c07b00a5 0x9e03180270022 0x440028053008e 0x19240088005009a)) (q (w 0x2c22002c011004e 0x46129847b0b86 0x9e1578779104e 0x11e25186390dcd) (w 0x2a3453a827d0065 0x13625a8d3d1ada 0x1dec3b38a8701d1 0x3202029c14f02b2))) (q (q (w 0x1c1e2804b05c2 0xc0408a828f1192 0x23ec47f850707d2 0x16c02680e680b7) (w 0x19d435a804711f6 0x184c002866f004a 0x242439588df1216 0x18e153800680b7)) (q (w 0x1542d18151167a 0x18e428c80391bc2 0x1aac1b884ec80f7 0x13469e8d6d051a) (w 0x12c0d18052814b 0x242c2af83011192 0x23ec0b385bd1032 0x138c12c833a816f))))) (q (q (q (q (w 0x2f92067c1670c16 0x59c12c86050b6a 0xebc12a833a81ab 0x232406a861114be) (w 0x23ec05b80cf0602 0x1c442a7816700f6 0x13042de805b0e1e 0x242440c890b000a)) (q (w 0x1b0c485405b91be 0x2dc5ae839c816f 0x242c02d8903157a 0x11f46b6405b85fe) (w 0xfe444e40b7809a 0xa6430886d3043a 0x5c2af84ed04b2 0x1c440b3873508ea))) (q (q (w 0x39c06aca350cfe 0x3094260890b1032 0x19fc38885bd019e 0x206446f80d5146a) (w 0x36600284c11216 0x36406fc39d1579 0x206402d88df01aa 0xbfc00284c11216)) (q (w 0x14e025805280b7 0x3ac037870714ed 0x23ec3b3804d00a6 0x15542b0807b02b2) (w 0x13042a7870d0136 0x23dc40c890b0c26 0x1ba06cc90911be 0x38e23980e180a6)))) (q (q (q (w 0x134071833f01f1 0x16f4395804711f6 0x206448586130982 0x38e48486b50cde) (w 0x11cc072c58d1625 0x1c4c071812b1206 0x19d4345868901b2 0x20644858005004a)) (q (w 0x36646f805b11ee 0x136a070c0e109d9 0x1ad467888c901da 0x78452f81c10742) (w 0x77c30888f9120e 0x319414680a304aa 0x141c070824b04b2 0x1ec47d80a511fe))) (q (q (w 0x153c04d855f0ac2 0x364387871116ba 0x242c30980050982 0x237c02d88f71032) (w 0x1de429e40a39212 0x39c01240a586aa 0x3092070c90b01b3 0x13042de80cf01ce)) (q (w 0x1c443878819000a 0x38406f80e39216 0xf45d240a38146 0x1a4117834506aa) (w 0x1e443d287a10ae2 0x17d43bc80110ee6 0x19fc06786f50be2 0xc1c512406982ce)))))) (q (q (q (q (q (w 0x86c27687bb04b2 0x15a46958b4d0256 0x35441380690b7a 0x19fc38881671032) (w 0x28c4858a3511be 0x16c47b80050982 0x172c0af84728147 0x26c2c6871315d6)) (q (w 0x1ad42408aed1206 0x19bc01286890316 0x16c47b88191216 0x37e05182ab0c76) (w 0x197468e823303e9 0x13b43c582b706aa 0x6ac02140e9829e 0x90437780790936))) (q (q (w 0x2ad447c89070d6a 0x3a4125825918ca 0x157c2b0872b0e22 0x242c309870f0136) (w 0xf840ee40439032 0x37c021409b818e 0x83c02d88f70556 0x10e48480a30c76)) (q (w 0x15a40748c650055 0x1c440b380e31206 0x242c30980e10e1e 0x10c10788f71032) (w 0x2e32015c0a300b6 0x1ed417382eb0e32 0x1e4c1dc89df0846 0x17cc3bc80110436)))) (q (q (q (w 0x182c36786f30dea 0x19fc12c8255156a 0x3a451a855f104e 0x1c440b387350abe) (w 0x2892021ca350cfe 0x3a400882590f72 0x1a42188569169a 0x19fc3888167104e)) (q (w 0x83c0158043146a 0x206402d88f70146 0x184c00284c11216 0xae19985748023) (w 0x16e0b2816705a9 0xac3f1825d0a3d 0x1ec4a18d490aea 0x110c2a784c10b7a))) (q (q (w 0x195c22b406980b6 0x72c13d858d0bf2 0x2d3c4f986f7056a 0x25d449981f10b1a) (w 0xa422180690256 0x17da034cbdb130e 0x1be2051c6390946 0x12c01181f10c4e)) (q (w 0x12405189431a92 0x1e7c30685c10742 0x14540b681590be2 0x1772024c9870982) (w 0x1ad4023894317ca 0x19dc220843d1306 0x28e39588f50cde 0x1ec2518c17161d))))) (q (q (q (q (w 0x177206fc72b0c72 0x296c2ee40e181ba 0x38e07082d502be 0x12412b8a5f0bb9) (w 0x28c06f894301c6 0x28e47a89870cde 0x16344f981cb0199 0x1a4051812b12ea)) (q (w 0x1a601482dd17b6 0x1cea051c70711c5 0x3400085f514be 0x1b4414e821703ee) (w 0x1eec0518001839e 0x5b40ac878f0f3e 0x9434586890006 0x13040148069031e))) (q (q (w 0xb740088613000a 0x1b438385b8801b 0x184c02486771306 0x97451b82f511ea) (w 0x247c5198d6902c6 0x110c4ea845e80d3 0x7c42c686770882 0x28dc034812b12ea)) (q (w 0x184c5ed891f055e 0x166c22f40698052 0x78c386825308aa 0x410b8d69146e) (w 0x1e3c0a78675039e 0x1e7c14e81590f76 0x1a2c0c7868902da 0xc09e80a301c7)))) (q (q (q (w 0x340148069004a 0x4430980050982 0x211c02d802a801b 0x1c7413b822e8057) (w 0xd1c05c83210662 0x4c43cb87a904be 0x16e0b1884702da 0x2582034c3370b61)) (q (w 0x14ec4a185991a1e 0x28e21f8433075e 0x28c47a806900b5 0x17d42f98a6519de) (w 0x1bcc37a82890be2 0x23d45ed8b8f0c22 0x1a60068011130e 0x2e42cd84850e35))) (q (q (w 0x120c51b8a3304a6 0x2fc400086d10de6 0x1e3c098814f039e 0x5643dd816d0f3e) (w 0x15846b9855f18c6 0x1b7431440a38e1e 0x1c1c47840b98e56 0x35cc29a80a311c6)) (q (w 0x130438785550006 0x1400680690c26 0x264c499400d8022 0x1bc434d85a30296) (w 0xaac31d872b15da 0x20bc343896080d3 0x247c002831511ba 0x1452074c97505fe))))))) (q (q (q (q (q (q (w 0x7c42ab81d10df6 0x3a44a18bbb0b8e 0x1bac51b8aeb0902 0x18ec4238b4f0d36) (w 0x25d42c682af0556 0x19bc17f891f00d2 0x3ae0068011130e 0x1362076cc7d0099)) (q (w 0x258431586bd1ade 0x184c04d894301da 0x3de4c385bd0c76 0x86c116841d0cd1) (w 0x12d422a82db0f2a 0x182c37c8bc30392 0x92c34882891306 0x184c03480f7161e))) (q (q (w 0xabc4c38847041e 0xfba07bc2f5146e 0x3b44ee800b8016 0x27cc2c684b50b16) (w 0x3a6074898681db 0x50c30581c9022d 0x94c3bb848308ca 0x40e114817b0262)) (q (w 0xb3a083c6c504f5 0x155c2e4815f02ba 0x250c5dd81070206 0x224457b80b501d2) (w 0x16e434d80ed12c2 0x16344f98b4f15d6 0x184c00280f712ea 0xabc075863b108e)))) (q (q (q (w 0x247c00882f5146e 0x3a64c3800d05fe 0x19bc01286b515d9 0x72c01940eb8c76) (w 0x16646b689dd151a 0x1c1c49240ed896a 0x184c076895b01ef 0x9940ff80568207)) (q (w 0xd4c5768af702c2 0x18ec38d871f0d36 0x9ac00341078556 0x167427f825314b2) (w 0x141c08385890b36 0x26c0a7810307d2 0x1c442a7855f066a 0xaac39580eb0e1e))) (q (q (w 0x22b44974103800a 0x130401485350206 0x318c0c78003000a 0x19bc22e41038b7a) (w 0x255a083cb5d0aaa 0x1c64083853501da 0x92083c4d70956 0x333208bc66f092a)) (q (w 0x45c5ae81fb0a6a 0x130401481070d0e 0x18ec0818613000a 0x2ff412941078556) (w 0x24740e5814f146e 0xbfc2aa858d06f2 0x40c083884112e2 0x44631818f001a))))) (q (q (q (q (w 0x46427f400d81d2 0x2d1c57b8cdb0c52 0x18ec35e86b51766 0x40e2de853481d3) (w 0x237455f804b069d 0x28ca070c30101c2 0x38448f8d6902c6 0x95c0c6804881c3)) (q (w 0x5bc499404994be 0x35a45758007066a 0xbbc48f85890032 0x9bc0d68301175a) (w 0x9540ac41078e56 0x2b146778261075e 0x297c628804900e2 0x38408388dd06f6))) (q (q (w 0x23d45ed89431a92 0x126014826f00f6 0xdb2070c5350341 0x1c4430f83af01ce) (w 0x318c01485bd01c2 0x1ec02480d90e1e 0xa6002826f0982 0x126006839d0c49)) (q (w 0x122070c9ad09b5 0xa600680110052 0x14741b28a8d0891 0x1cbc502827d0392) (w 0x182c18482d08093 0x164464c80230092 0x318c30f813102b2 0x126388870f02ce)))) (q (q (q (w 0x12c52f82570b81 0x247c3ce830111ba 0x41e42382af0046 0x466095800d19a9) (w 0xb4208dc39d1331 0x182c1d086f5192e 0x1c3c2a7811b0c22 0x4408c800501b2)) (q (w 0xa6014812b001a 0x30e208cc315090d 0xb4413f808d0b3e 0x70c3c5878f1a92) (w 0x784038805703ea 0x83c30989610232 0x247c157863b108e 0x35bc07041199286))) (q (q (w 0x1af420984ff0d2e 0x464181850701d2 0x1a433782f5146e 0x18ec17f809b123e) (w 0x1a6002826f130e 0x94c2c389310b4d 0x35cc54689dd00da 0x1ad41a9816081c3)) (q (w 0x466489895b05ce 0xbd408dc39d1859 0x7840ff811901c2 0x10fc30881c300ae) (w 0x33c30f86f30dea 0x318c3888535066a 0x130438780031ae6 0xaac31d85bd0c26)))))) (q (q (q (q (q (w 0x49a02bc26f0136 0x104c2f1880b0942 0x141c07486bd03fa 0x3ac02b830307d2) (w 0x9bc31d82ff0e56 0x55202bc069000a 0x72404b409b8006 0x26c430786690d56)) (q (w 0x26c03440978be2 0x2bac66a405780ae 0x1a617f891f1b7a 0x1b1433b8a8b0261) (w 0x28240368009040a 0x335417a899306aa 0x2d3427288470c26 0x1a417f891f12ea))) (q (q (w 0x34014801100ae 0x282411982e881c3 0x1082075c3550cba 0x94c3c88793045a) (w 0x17e40e483a5075e 0x260c30586090d8a 0x184c07580e70512 0x1a1c4a182f5169a)) (q (w 0xbfc48f806901c2 0x83c002898712ea 0x44006802900ae 0x25c073896e80d3) (w 0xabc18a88d51356 0x10d421f82ff122e 0x245c4ab861f146e 0xbfc2be80050982)))) (q (q (q (w 0x364388870f18c6 0x112204bc0570006 0x232c38f81cb189a 0xe7449240e188ee) (w 0x165438d84690b1e 0x2d3417a832b040a 0xc5402f80e10233 0x15f4098820f07e2)) (q (w 0x364388834305fe 0x124487405f8006 0x4c402f81191226 0x1c441a1809706f2) (w 0x15f40018c6301b2 0xbfc02b80050982 0x25e1ce81fa80bf 0x120c37c8b4b0ea9))) (q (q (w 0x1a6c4488af7016a 0x4c410285950e36 0xabc5a682f50706 0x318c1bc8b730236) (w 0x139417f863b0982 0x1a1c08b8097000a 0x1431d82ab00be 0x44034809b00ae)) (q (w 0x3a2006c029001a 0x14bc29d40298a0e 0x183448f838b023a 0x1bd437b82af001e) (w 0x1a0434181f10056 0xae42383f10b7a 0x1e8c21987710731 0x2c3c125834700b6))))) (q (q (q (q (w 0x34c0b184db0a9e 0x17d42f983a114ca 0x2b1467786f30dea 0x1464260802b171e) (w 0x2f6c365810f000a 0x4447a8cb31306 0x73c14d4057801a 0x12445128b090da6)) (q (w 0x5643cf87d50f76 0x35cc2af816d029e 0x63c39a867f146a 0x130402b805b874e) (w 0x16f40068011000a 0x16245ec405787e2 0x1b6a02fcaa50fb6 0x37401588130c06))) (q (q (w 0xae42380ad1516 0x81401580eb0b61 0xabc4138a370436 0xc5446e82ff123e) (w 0x83c00886130982 0x17c4c1873500ae 0xfc402d8005001a 0x3400880050982)) (q (w 0x91c2c3402b8b7a 0x12740e58d4708f6 0x16646b68d3d19d6 0x18bc0434057896a) (w 0x32cc13d405f822a 0x1b2c00888f5088e 0x14dc1924069801a 0x21e4c18663154a)))) (q (q (q (w 0x15c18e82ff0b71 0x211c2cc8d3d1932 0xd541b0871e812f 0xbfc48f85b10137) (w 0x1404b89610c56 0x1a439a85bd0022 0x340158943010e 0x2b0404c8a6480d3)) (q (w 0x1bcc37a84830846 0x73c5f883a50da2 0x4c43e488f106da 0x15a04bc18f1ae6) (w 0x81202bc5991932 0x1bcc37a84830182 0x73c5f886d11a92 0x238204cc7c91ae6))) (q (q (w 0x179423d805f146e 0x23a436783e90a0e 0x25c02b80990446 0x14d40a781310f36) (w 0x28d402d8d730abe 0x1cd42de84c10cfe 0x15e1d3818f0006 0x17e342855f0e1d)) (q (w 0x4400280cb00ad 0x1a400686cb0056 0x15e17f891a8057 0x15c04bc2ff0829) (w 0x88c367847b146e 0x35cc29a814f0f36 0x16f400284c10cfe 0x441d3818f0006)))))))) (q (q (q (q (q (w 0x83c006806900be 0x2c2c5402b8056 0x2e4f9858d096a 0x2a034c6cb0ba9) (w 0x2a0448f8961143a 0x2e30983f105b2 0x2b417f8517123d 0x155c2a98177040a)) (q (w 0x2c4a18ac9147e 0x1a944c18069041e 0x1cd42c6869b177a 0x444238975169e) (w 0x2e015800d0d96 0x23b202dc01700b5 0x16c29a81310132 0xe9c33f8d73002e))) (q (q (w 0x16e39a805f031e 0x53c17f8027122d 0x15542b08835074e 0x2c02d8a3500be) (w 0x4400284c10056 0x614322400b801a 0x316413a8463093e 0x376c1488663154a)) (q (w 0x9e07386cb1306 0xdb2015c00d0016 0x18646b9861f087e 0x142608dd31bee) (w 0x16f407383a70d96 0xac005800d0022 0x123c2cb836e80b7 0x73c3688a251582)))) (q (q (q (w 0x2dcc1d382510af6 0x1ac3dd87d11a56 0x35cc5b9856902b2 0x13046e98bbf0c32) (w 0xe9c00586cb000a 0x16c008800d0056 0x16c00580e680b7 0x88c3bc809080b7)) (q (w 0x1b4c02b86a50d46 0x14d437a843b1612 0xe9c6fb80cf0c3e 0x374c1078a351ae6) (w 0x4400284c10d96 0x16c015800b001a 0x15e00580e70b7a 0x349c54686a50851))) (q (q (w 0x255c3798b090da6 0x17e33f80cf0b6a 0x604489851d09e1 0x11ec38f846f1446) (w 0x1b3c0e485bf0d36 0x1eec1118a250da6 0x5640a781310f3e 0x7e402f837902da)) (q (w 0x83c26083f10c82 0x19fc3888343074e 0x88c51b809080bf 0x1b4c48b86a50d46) (w 0x83c2da82ff1612 0x11ba034c3a70cfe 0x88c48786d30b7e 0x5b40a7879f05fe))))) (q (q (q (q (w 0x17c03483790862 0x35cc1d387110686 0x83c260867f146a 0x2c015805b00ae) (w 0x2e0028011001a 0xfa006c3390cbd 0x98c37785a3034e 0x1ec06f8b0f04ce)) (q (w 0x4628c86390946 0x2b2c0c283210b0d 0xb5c37f871b0e3a 0xae4be85ef0d5e) (w 0x211c00687ab0a29 0x110448586cb0b62 0x25f447a8bdb13c2 0xb9438d400d8caa))) (q (q (w 0x229417889e91596 0x1abc015800d130e 0x23d44858b8f05ae 0x36005897d0bde) (w 0x82c1c48107001d 0x2b4433b89e1108e 0x36a007c98312fa 0x3214015c4a301e2)) (q (w 0xc7c2c2403f81b6 0x20ec38889b10e3a 0x1040f481e50582 0x237c36c86950e36) (w 0x940058905120e 0x205429a88f08083 0x1040128b2517e2 0x2c2de80050982)))) (q (q (w 0xe6c13f4041801a 0x6a41298b610fa2 0x1bdc15f8a8d07fe 0x35f41d189ea80af) (w 0x12dc25c826f04fe 0xcfc388405b896a 0x358c02b84710c0e 0x16c37c83011192)) (w 0x1cac16b83bf1032 0xb7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,441056464156681828324802661202620747972649),(1,8389091381),(2,1736884),(3,13825851550),(4,33550864613542253822197784),(5,1892532),(6,12080971900),(7,4746653337153395011187634933669924),(8,77380144826435018461618344),(9,831929559864841930209755471897),(10,970578844264804520998457384985),(11,68727060832347),(12,123710024704090),(13,68726658080845),(14,57430876329223455153307804),(15,69823731192480328795480094),(16,227806659927640986616747671556),(17,1787965339506991108),(18,15704498285),(19,8322424922),(20,72846451641951274676166825),(21,5192893617573557370565846430818505),(23,72846562340409222574235817),(24,1393950400484537480377042216856495951830024196),(25,33854018603831621241389086),(26,4665206774905060600029083534082076),(27,2271867583673276902892168712273945),(28,1085491220020011161),(29,405663438806768332667537969678156092948503),(30,85232590976020240381853719),(31,633898146676455130863794561225),(32,128657961418920),(33,309519165739294830841865502724),(34,68725987041304),(35,77380144857966264375320777),(36,2535568622708985498274921554812932),(38,4132548110152641470537),(39,1008923972597358647),(40,16284807725999751753328797154757804036),(41,15952439860014648001406629650842722308),(42,11275534473),(43,1182079708142102164290695345302080229346656260),(44,2535556243610824090369728771670020),(45,99152949667562983657382317071339690251943819382334969840876691490),(46,23576857594774246886965257),(48,1677910021),(49,132504977023134),(53,1842014031989407748),(54,4132548110150694977566),(55,387342007238205464),(56,7248076835),(57,77380144857966262831644828),(58,2535568625127206018338608933863461),(59,1040455223410761818),(60,13691617436),(62,1008923976489877563),(63,56630687899679),(64,5719872268765808202900952330764306),(65,387342007238148120),(66,128658363621468),(67,128651182874715),(68,13503521126143666995231),(69,1013428127953944724),(70,222656339492894),(71,7969952816527339593890),(73,990910679572381799),(74,959373385405841557),(75,129203958136886),(77,118761684688951),(78,20771479584135307968520298217259368452),(79,85232664893609171287957532),(80,963870383198134326),(81,309518863729250415458344411177),(82,4132548110150493724722),(83,309511307094237499901119545348),(84,1085494518890553545),(85,8892344072205713907872),(87,68726658179163),(88,6913007695),(89,128108541313192),(91,117572168487612393789661214),(92,72846451614928577400111291),(93,562999986904825860),(94,10182981076687983411221),(95,8191327264446200619028),(98,79328026326271982433802633603734702107358569422897156),(99,8892344074404737130656),(100,2089330851720578241193169717018628),(101,131957033337000),(102,3579082716103880130606),(103,267424670710416444194231394308),(104,32342566095802375883341828),(106,37783101236991569137311748),(108,8389501018),(109,77380144844449417440977097),(111,72846488535439421960954024),(113,20771459333916679031508293304971501572),(114,68725987041309),(115,1925210),(118,504461439227617367),(119,5192893613644031880424195819307160),(121,968391031027835033),(123,129206978265146),(124,129204696334388),(127,8117540287063193460898),(129,8301597841952229203972),(132,47834460512287),(133,1085497267669508265),(134,10256777031044749778962),(136,72846340961481333786484887),(137,2089281327771703560157000169103364),(138,1013428677844066463),(143,69823399142073763710132376),(144,1013428127954231497),(149,123157383282747),(150,37782879903089780012072964),(151,247727118711201811),(152,1747438439814627332),(155,8301994212603360493704),(156,37783101264019214685290500),(157,72846377827951733141856409),(160,117571651902212187045191684),(162,1013427027637010588),(163,13825990843),(164,8892389113148984336509),(166,1035930181091246174),(167,1769956437951479812),(172,1783467236833591300),(180,463899901496205347),(181,4132421980222996709406),(182,1823999633479925764),(183,9445818436616130519200),(186,68725987008597),(187,270367),(189,1805985234970443780),(191,3136257265096450080786),(193,34155696584331832167120900),(195,4132548107403929542741),(196,8302025743849005645983),(197,72846488553457669969150128),(199,68725584076829),(200,309511307094237499901119528964),(201,220457316237342),(202,68725584134173),(203,18279075707227671459620105521820041220),(207,633898146676459634461542580398),(212,224855362748446),(215,22971841336692315527487492),(217,2089330854139020257301429160755204),(219,10846928737761728200743),(220,2271867583673276902892168645165080),(221,101553901355201108105560096),(222,963880279742406727),(223,8855410051111624179909),(226,14647012064539806285828),(229,770095),(233,10773132750418941878306),(235,8855446079357343678576),(236,8265096218102433816648),(237,277327585897616809435079098376),(238,1085498367181136041),(246,6693923111197559150058555239104547),(248,307042075775525143942646759428),(249,10846928735012546469922),(250,10847144907794660253730),(251,10847144912193109418018),(254,1013428677843796058),(257,50033483948105),(258,213860246470686),(261,128658296504390),(265,8855491114255045279798),(266,391847256133115929),(269,217708537167902),(272,264945465421637342525537853463),(274,37781809897340870790176772),(282,116560783286356),(283,8781713157803979694253),(284,71335294173754012357468323),(285,1058459173606678686),(286,65965109741414274247610344732266708996),(287,131956832206944),(288,8892389116999288594608),(290,46734747664413),(292,7896044216645155479575),(297,215509513912350),(303,1751936541212688388),(308,117661972267091),(310,60478978678855),(311,123709890928730),(319,1769950939722170372),(320,50033617985561),(321,60480052453443),(323,100067035119783),(324,15704490083),(325,127558852403371),(326,7181017129),(328,131957099823146),(329,37783101209966673307877380),(334,1369155862660497452),(336,8302039257396532437167),(338,2535566142596707211064550149554180),(352,7248601156),(356,29017540472028024417959982),(357,901257829432726516781994573860),(361,7869852257732455716899954622939188),(363,843823),(369,463918595073040435),(374,58830784774185),(376,131956831387759),(377,1245189),(378,3691421743),(382,1080992567657357396),(385,123710025162842),(395,927853687049044059),(396,15704997979),(397,8855491120851175522400),(403,3468402267055121195059),(404,4612122919274463789060),(407,126456387420262),(413,237712598388891330329757057028),(421,1004420378473513051),(424,13503521123394619449375),(429,6912663599),(433,68726657867821),(436,23576857594774246886965252),(437,109957270380564),(440,23576857671343687828996100),(441,954865387798429759),(443,14965760055),(444,8389402701),(448,1517749360589422596),(455,4631060530),(459,5503410211),(462,1531994),(463,213862192758814),(465,215509514051643),(468,215508440170526),(470,131956831903838),(477,1008923976758190138),(478,4612122918174885052420),(479,8389451853),(480,47834326327351),(481,1468225710895726663),(486,33551639295715910269239300),(489,56631426211919),(490,12027664488512367419458),(495,28412966877258715796824068),(500,1040455223410860239),(501,56628808704041),(505,8389533799),(510,4868238873581272390272384565362750),(512,1765463285496799278),(513,970582773679641202760467333124),(514,4612149913380276371460),(516,277323052425806766473933455364),(517,131956831862838),(519,72846082639502610794053768),(525,9445818464107209818285),(527,3948040130971182776324),(528,817073070873525210441589473322),(530,963872587053187123),(531,20771155060631400099155115982893334532),(534,72543445338165998938538075),(535,31133308234814211884261380),(546,50033618018359),(552,32643801340972504824741916),(554,1787979085415464964),(559,277330609097704149235897352222),(568,37782732243541308081405956),(570,563012081935671300),(571,1008923976489754678),(574,213862461562910),(577,213861655527428),(585,152462619176768968098183432978306431131652),(587,70126220865768382243831944),(588,990910679572381803),(594,1008921229322191048),(595,29017724957496355705962526),(607,120895902762751938202714130),(609,1080992560946446404),(618,68727060521005),(623,13221330980),(625,6577430605),(628,18611159567476680676047781245667737604),(630,22971841336692315527544836),(631,8117540287063461896354),(636,102266796671027),(637,8855274893637262729274),(640,571996308344734793358038712472),(645,48853997212729816275107371234250604590),(646,534944485780984108215359513478915573432324),(654,1751948089373245444),(657,210473383277854998450246139908),(660,255041945107354301976417812484),(662,8634085149369223168093),(666,4612167956369712259076),(670,33853834118354493860364318),(672,8634112172070189883444),(675,1008922877246545978),(676,8486511197883152646246),(677,68725315903517),(678,8855491114254105755732),(703,56628406009901),(704,387342007238148115),(706,235231277369251942769885536290),(707,2877975834164675854366),(721,132507192058014),(723,1769974031748055044),(725,3542180233401858375710),(729,128106796474565),(732,102266796212287),(733,7969952760442783154211),(736,11216124824165680447496),(745,118761684983879),(747,3173119236294224101400),(748,508965585859076139),(756,544466742632949346773701832364629350998046),(764,7181443151),(779,9445651802879423676575),(780,15704498268),(783,237712598388891330330898038788),(784,77380144857965714686615757),(785,8265096208206829166646),(788,123710025162926),(789,977398225450041430),(790,7896044233144138424378),(805,1053965472334954589),(814,3959873574),(817,7584178250),(829,1013428677709832349),(835,1085494518219448521),(839,8560329705424709935302),(841,16108069098),(843,15906717853),(846,23576045938032805247467550),(848,131949717741671),(855,6913015887),(859,132507192090782),(872,3154452516),(875,1080992565912174650),(876,1053968768722395188),(877,14647156197320001077252),(879,72846525401904322818277536),(880,68725181472797),(895,128658296504431),(906,242663753566461070070711025668),(918,1008908583326974046),(920,101855616247213211211022340),(921,12550381660),(923,155586130198558),(924,6912696367),(926,31133418937808199902249014),(927,68726054035529),(935,59380205166659),(942,3186987),(946,5839167567),(947,3252501),(952,3186971),(956,3691397151),(961,7584178244),(969,3219787),(989,3252549),(994,3252551),(996,3187019),(1013,47832715681817),(1030,391843406298685460),(1039,7584178218),(1042,188421),(1060,391858802078965798),(1062,569483248557709473859642834972),(1063,131957099823140),(1065,68725181620297),(1067,68726657818665),(1073,65289853509024612403929224),(1079,7248633924),(1085,3800452665382795665433),(1087,1080992565643952187),(1104,126452226678852),(1108,127006881046583),(1110,131953945608298),(1118,68726725189715),(1119,436900847008587801),(1120,1013430876733087897),(1122,1080966173539803194),(1184,1080992566852051016),(1225,7382458423),(1227,58830785093719),(1228,837761893560393765),(1231,204805),(1232,68725986779165),(1234,8486466154186136076370),(1241,1035950524204638402),(1243,126452159594566),(1247,7379454317792424280084),(1248,7248601124),(1249,53881774612516),(1255,8389410861),(1259,1040449725718405270),(1263,3252519),(1264,6912770084),(1265,843781),(1268,7584145470),(1273,6510305342),(1278,131956831895610),(1281,6510313503),(1282,6510272574),(1284,647230),(1285,1085495069049020623),(1289,1080987070099226717),(1292,6510207008),(1294,53332152901687),(1296,68725315903565),(1299,6912786470),(1300,963880279742406694),(1301,9445818464107210014893),(1302,7584145478),(1307,3691421727),(1310,1884165),(1315,126455917600820),(1325,328785314934104084),(1330,29140413915156),(1331,8855392020764558057530),(1332,53881774686285),(1334,59380205264969),(1347,158336117121052),(1348,423386198426705945),(1350,5839142943),(1353,68726725288021),(1354,7181344845),(1360,878301993499820183),(1361,131956831846452),(1362,7584178270),(1365,53881908928562),(1370,8389484580),(1372,50583239802953),(1373,423386199232012313),(1381,495452590436704297),(1390,423388398590812185),(1391,1080987070099832890),(1397,6308716599),(1406,1053968771004825724),(1407,1040453574143418569),(1415,123709890928812),(1417,68725987065885),(1418,14832083052),(1426,15705358435),(1434,463922444504735766),(1436,32989308706842),(1438,8892402627797768020144),(1439,6510043167),(1446,6510010399),(1447,7382769755),(1448,7181492318),(1449,58830785093723),(1454,68726725288027),(1456,6107619398),(1465,68725986730013),(1466,132507057873052),(1467,62129588101175),(1472,68727060832333),(1475,53881573171253),(1479,810740300225806434),(1484,7181320242),(1487,328789163828887577),(1490,3959873558),(1496,88859811120687052333850632),(1500,7896107285735126392890),(1504,8892393620598916128926),(1505,58829979541554),(1511,6308716575),(1514,1085491220087218353),(1517,98967321804837),(1519,53332421550153),(1523,7181156399),(1528,59380205002793),(1533,3579091728801565548576),(1534,6510313551),(1549,1071983719337238694),(1557,1071984270166769703),(1561,14757800630218742456355),(1566,68726389317673),(1569,463904850439495721),(1576,29139474259987),(1580,7584178238),(1585,8389042221),(1586,8389091373),(1591,85232590967013041462542359),(1594,100617393963032),(1597,91882531750321765860360232),(1602,8892398125847408255189),(1603,109959484973125),(1615,13624737989),(1619,62129588314185),(1620,7583785007),(1633,1008923978503028819),(1635,328785314464317460),(1638,123157852536928),(1640,1342130966160039973),(1643,1085496718383702182),(1644,6912958543),(1646,47833655304214),(1656,1071983719337189542),(1661,1013430876867567764),(1671,1085496718316462281),(1676,68725584338964),(1678,3691397167),(1680,68725584339004),(1683,7584014415),(1685,7584096335),(1688,53881774465043),(1694,6107619390),(1695,3800358079344857653273),(1700,4899495972),(1702,7181492286),(1706,6107414559),(1710,56630956449865),(1716,32989040255012),(1718,7382720599),(1721,884741),(1726,77380144799411771899814089),(1731,11342413878),(1756,1035951073959657567),(1758,123159664623711),(1771,963886880972759098),(1772,1080981572541087827),(1773,131957099823172),(1776,8892344074404938457247),(1778,1008908583193346172),(1784,1053942376751988790),(1787,131957099831356),(1791,1053968768857079932),(1795,128658296373316)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2421387 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x289c03f821103b5 0x71c02d88fb079e 0xb5c61e86cb0b7a 0x16e1f588f70d5e) (w 0x9bc02fc5891af9 0x103c1e28b61085e 0x146418088c900aa 0x237c1f588f71032)) (q (w 0xdc63a40698e56 0x1a447d83cf00fe 0x16f402d89e10742 0x23dc35782d70d96) (w 0x1447f88df07d6 0x291c55180410caa 0xde006800b120a 0x1e201fc72b007d))) (q (q (w 0x14c0a98b751456 0x23ec31083011192 0x1304395803f0166 0x237c40c85bd0016) (w 0x1428381150d6e 0x1041f588f7006e 0x237c61e83bf1546 0x3e4006800b120a)) (q (w 0x38c05140378082 0x23bc0e786d101ce 0x16202dc6cb0982 0x17bc25a86f9056a) (w 0x3dc51e80e700b3 0x16c2f786af0006 0x1c1c495405b947a 0x126c03140698006)))) (q (q (q (w 0x1cac35b86e70dd2 0x179c0c7826e80c7 0x5cc0d385ad08e2 0x1c5203dc50718c6) (w 0x54c19d81c9058a 0x2dd438789c10e22 0xfc05980630cde 0x1abc1df807b0d6e)) (q (w 0x1cac02d80690bde 0x318c51e85bd0982 0x27f201fc00b000a 0xdc01f80030e0e) (w 0x36005800d0082 0x277c6b681ed0191 0x13f201bc6af0436 0x1e4c01b89610c56))) (q (q (w 0xf142c481850802 0x260c105871b0e3a 0xde4be88470dfe 0x12d434d81dd1349) (w 0xfe4b085991ada 0x14640ee8de10d6d 0x2a2438c82148083 0x1a62bf868c80b7)) (q (w 0x724038860d0882 0x277c02d869d036e 0x6a410d81b90fe2 0x6f44a189b700fe) (w 0xfc13780411452 0xb5c10785bd0d96 0x19544be85ef0d5e 0x6140d9403f92c2))))) (q (q (q (q (w 0xbc451689e90e36 0x211c4b0803f130e 0x25f42f782d7006e 0x42a01fc5bd041e) (w 0x10639580db190a 0x1a3437c874f0045 0x6a410d87f108aa 0x7244be85ef108e)) (q (w 0x28dc6c3405b83a2 0x27c21b860880e3 0xebc27186f9170e 0x16c3bb845500ce) (w 0x72403881930436 0x19544be85ef108e 0x8c034405b8d96 0x211c0d4821b0fe2))) (q (q (w 0x18346a4844100e2 0x1abc16b805b1382 0x1b2c32a897d0bde 0x106020894301ce) (w 0xbc451685d30e35 0xfc2838041130e 0x25f42f782d7006e 0x3400285bd041e)) (q (w 0x270201bc00b1216 0x15fc22a81c90596 0x86c3f880230df2 0xfe2f788470352) (w 0x20e4482810312ed 0xdc00580050982 0x16429a895a8083 0x96430f86af0a82)))) (q (q (q (w 0x28f44e084e30e22 0x1426080410e1e 0x940058b250b7a 0x153c0494059806e) (w 0x16428380410e1e 0x10601b8025000a 0xabc02cc2ff1231 0x1be42dd845480b7)) (q (w 0x1b7a02dc83900b6 0x160c0d5834d0172 0x562033c50716ea 0x16e41c873f00b6) (w 0x180c0988c510905 0x4bc02c40698d12 0x4c43bf8483150e 0x1a4387855f02f6))) (q (q (w 0x1344ac850700b6 0x1b2c2de8149127a 0x63c63188390caa 0x34002831511ae) (w 0xdc00589050082 0x3552026c04101ce 0x1abc1df847106e2 0x65202dcc650bde)) (q (w 0x23da02dc05b067e 0x1c7c0cf835d005e 0x1cac0b9859d0d6e 0x2e405f402f8556) (w 0x1c4c19a816302be 0x11c2034c5070ac2 0x23240338069005e 0x23e46ae831511fe)))))) (q (q (q (q (q (w 0x17bc357814911f6 0x28dc04b402f80b6 0x16c017818f08e2 0x39c2f789cf0d5e) (w 0xdc0058005147a 0x360268041001a 0x14d4001832f13f9 0xbe26085bd147a)) (q (w 0xc4fe83f31159 0x13042de8a3d0a6a 0xdc0068aa3005e 0x3a006c00b000a) (w 0x278422081f10e0e 0x2f6c5c7812b1bca 0x1b2c00284c111ea 0x342f7890b108e))) (q (q (w 0x361a007c00b12fa 0x25f42f786f9055e 0xde25d803e805f 0x35344f981ef0075) (w 0x247c2dc865d174a 0x2343bb879705fe 0x25d44998b3f0326 0x15fc16b85ef0d5e)) (q (w 0xee4be802f0dee 0x2d4c01b8b4d1b0d 0xb5c2f786af12ea 0x3c017803b073a) (w 0x34005890b12fa 0x2a3401a400f8d96 0xd443868426806b 0x72c0288049156a)))) (q (q (q (w 0x12d4379816d0ff2 0x4c428e81c9059a 0x1bdc5898c6306f2 0xde463181cb006a) (w 0x25b46dc89591626 0xd4422f40359072 0xe742c680af0aaa 0x318c495814f0fea)) (q (w 0x1b2c001837916e6 0x34482896d1072 0x1c345fe40378016 0x35a4368835100ba) (w 0x215c00085c117e2 0x202000c6f3039e 0x72c35984650112 0x2d3c05784bd0aaa))) (q (q (w 0x1c34167403b8b1a 0x2ff450c8609024a 0x30c08684bf071e 0x1b4426835f05d6) (w 0x1dac37b86f30806 0x1eec00081f50f5a 0x30cc3c5879b02b2 0x1fd409887710076)) (q (w 0x2dcc0bd8003029e 0xfe631883906f2 0x2ad4210874f00e9 0xfc1a886751142) (w 0x1f243ae86f3045a 0x4c43b8803b1866 0x5ec001814f0fea 0x318c41c837916e6))))) (q (q (q (q (w 0xec17a80588077 0x1394365800111de 0x53c3fa879b0f16 0x318c5b981590f76) (w 0xd44b6883906f2 0x2c00686cb120a 0x3c01b80050982 0x23e438386d88003)) (q (w 0x10142cb8b3f0e36 0xd648185ef139e 0x26842b5873311f1 0x2c51e800f006a) (w 0xd600689030002 0x2784628838d04bd 0x24a201bc1cf02d2 0xc2608535199a))) (q (q (w 0x2cd4073895a8077 0x3342e685550812 0xfe5a8871f0d96 0xc046a484931199) (w 0x56401184f91332 0x1262aa873c8083 0x28f4365839d0081 0x289c1e484e88083)) (q (w 0x124020820f036e 0x277c36586f90046 0x165c0bb8b4d02b2 0xb5c01d8b73080a) (w 0x273c00183bf0d5e 0x340058a3d0bde 0xdc05e4023800a 0x238a01bc6f714ca)))) (q (q (q (w 0x14fa020c90d05fe 0x12625d85550846 0xb041c98bfb07a9 0x1c1c0f98025144e) (w 0xdc02080491866 0x5f401f84e50046 0x1c7c5a882310302 0x277c3e287970fa2)) (q (w 0x165c0bb8b4d0ece 0x5b4035817b0262 0xec5b9840502b2 0x13041df86af05ae) (w 0x2c51e800d000a 0xd400185ef139e 0xeb2000c00f0002 0x2dcc4fe84050b2e))) (q (q (w 0x28f411f800318c6 0xbc1aa85e8801f 0x1c746f289fd041e 0x64c2c88b4f0c3a) (w 0x3c350871b0b2e 0x8fc00284c11546 0x42f786af05ae 0xf0a002c00d0016)) (q (w 0xabc56586f918f6 0x1f1c002831d0b0e 0x165c10281a90f32 0x261c38d871d136e) (w 0x2a8c11f800f0d42 0x2c16b85ef0d5e 0x27f2002c00d0002 0x25e40018017073a))))))) (q (q (q (q (q (q (w 0x8fc551800512fa 0x6006800b0002 0x1adc02a813700e5 0x378401c89b30356) (w 0x14646be84a3018e 0x11e45ba88630e56 0x35f40d580550696 0x128c0638de10072)) (q (w 0x18440840038a32 0x36f45a88982800b 0x4b4194400b92fa 0x280c5fe899f0066) (w 0x1634022871b0396 0x331c46c400d8aaa 0x4440fe400f927e 0x250a00bc5130d1e))) (q (q (w 0x8e4be89611aba 0x128c2d6850f0bd5 0x185a017c1a70e56 0x141c05585e717aa) (w 0xd62d681a70e56 0x2846b689931249 0x268459f8404806f 0xee27d89288073)) (q (w 0x26da01fc5a1179d 0x2e040a7404184da 0x2442022cd2b04a6 0x642024c91302ea) (w 0xa0448e404d8a96 0x3552028c95d11b6 0xb0c000405986b2 0x18617b800080bb)))) (q (q (q (w 0x2033c5550779 0x39407340698616 0x2d34238856b0c32 0x24a42f789cf0d5e) (w 0x1ae4958821121a 0x2132036c15b1671 0x16340a640719a3a 0x1832039c05b12da)) (q (w 0x1ddc1c7803d19a2 0x64c00481130f2e 0x2cfc32e8ba5011a 0x27cc38e8a091a9a) (w 0x16e42f782b706b6 0x25f44998975123e 0x296c0dd4009908e 0x57c0b1830d119a))) (q (q (w 0x8142b587d30e26 0xde45a680b108e2 0x24a4365835b187a 0x27f4495890d11c6) (w 0x245a03ac001147a 0x319401c88ed07d6 0x34742ca836880f7 0xde44d08b3f056e)) (q (w 0x1ec4b68919029a 0x1a403a8a3d18ca 0x1d627280610012 0xe8407380251c0d) (w 0x1ee283826f09b2 0x1adc031802b0165 0x1cac176892d16ea 0x19ec4fe892b11c6))))) (q (q (q (q (w 0x2482015c0010a0e 0xbc466816b173e 0x33640f58c3d02e6 0x2434365830d05ae) (w 0x27f449588e30056 0x9fa015c00100f6 0x78c07e82531786 0x2e942cd8d1d0066)) (q (w 0x1bc15b89930cba 0x16c4778919029a 0x1ec015847500b2 0x1a451e807509ca) (w 0x16e4621402b80c2 0x24cc47a8061123e 0xae034802b12fa 0x1c4c1698a030409))) (q (q (w 0x1b2c16b8a930162 0x24ac49189290a8e 0x502019c05d13fa 0x187c1d58131117a) (w 0x1c3c38882c1067e 0x364037c5ef139e 0x9435b86ec80eb 0x35c010407b8cde)) (q (w 0x12bc2ad8d19072e 0x2063bc84a680ff 0xe448b872d056e 0x273c357803300e6) (w 0x13942f789e305ae 0x1c2039c0610056 0x2d341bc8bfd056e 0x252c63285651342)))) (q (q (q (w 0x1cc495896d1232 0x1ea038c0610056 0x128c01785eb06fe 0xbe181872b0a1e) (w 0x4a039c30d0001 0x1ee0e38d3f0702 0x233403d830b11c5 0x24841d889c300e6)) (q (w 0x42f785bd005e 0x34840d78d1880f7 0x15bc276408980ba 0x22403d870f0e22) (w 0x27f4491890d1a62 0x28f403880610056 0x1ee02e85ef139e 0x24441b982b70591))) (q (q (w 0x20c0f7865c8123 0x1cc400940839196 0x270c47081c71a7e 0x24e2f7890f0762) (w 0x5cc04983550b55 0x20c03480b300c6 0xfcc272802f00e6 0x1bc012866f05ae)) (q (w 0x16f451e83bf00b6 0xff41aa840a805f 0x1ec02d8091005e 0xefc51e82d70d5e) (w 0xac27285ef07e6 0xbe03885bd00c2 0x18e68e8a090101 0x24641aa82b7029a)))))) (q (q (q (q (q (w 0x1fc05d406f9256 0x24ac4a5806f18ca 0xac272802f1072 0xbe03885bd00c2) (w 0xd5415b806315d5 0xadc37c84af00c7 0x254c48f85ef0b7a 0x13944be89330012)) (q (w 0x2601780610056 0x255c4a48cc30099 0x39c01c896e8057 0x1f463289e30d4e) (w 0x2403585490012 0xb8c294402f80c2 0x21ec1e78cdd0e32 0x13649289211772))) (q (q (w 0x13740cd80d31019 0x9240268519018e 0x27f4492890d119a 0x13600088c10012) (w 0x132035c0631225 0xefc51e86af00ea 0x9bc2de80610bde 0x1fac46b404d805e)) (q (w 0x134495891912b2 0x24017826f1182 0x2332017c00100c2 0x2434186859915ba) (w 0xbc51e805b124a 0x136000800900c2 0x24ac48c844512b1 0x24017804d00df)))) (q (q (q (w 0xe4015402f80c2 0x273c51e80090066 0x29a015c2d70bde 0x24346eb89230212) (w 0x1b44884033924a 0x11c419f86e10e26 0x16f4019806b007e 0x273c16b86af0056)) (q (w 0x18400485ef147a 0x17c429e402b805e 0xd540ba8aab0306 0x25644a58109056e) (w 0xac41c892b1232 0xae01780610012 0x273c16b805b0065 0x18400485ef147a))) (q (q (w 0xac037802b005e 0x312015c0610012 0x2d8437c839707a2 0x2c4cb80e7096a) (w 0x17bc42389751b7a 0x24cc01f897d0e72 0x17c38d400b92c2 0x1cac07386ff15fa)) (q (w 0xe5c0e2402f84de 0xbc414180410df2 0xfc10d8847005e 0x2c499873912c2) (w 0xac4be85ef0d5e 0x153c001402f8012 0xbc418583270e56 0x34f46b686f90dfe))))) (q (q (q (q (w 0xbc01184b50b32 0x258449986af0016 0xac4be85ef0012 0x148c02b40038002) (w 0x2a34534873901a2 0xe5c2f783d3057e 0xc4a982690df2 0x244b08933108e)) (q (w 0xe015897d0bde 0x2615b83c10df1 0x23c2005c05d00cd 0xd542eb400f801e) (w 0x207405d89108047 0x16427281230046 0x207423a891c8047 0xdc41b1891a8057))) (q (q (w 0x13b2017c71d1326 0x233a019c05d139e 0x158401940398176 0xf1461588488083) (w 0x1c6c55d8a890d36 0x23341dd890d124a 0x232c50e88d0809b 0x53c1d4405791aa)) (q (w 0xde44d083551a3a 0x244c2128c65167e 0x2ec4470405b92ae 0x13d414e830b0252) (w 0x2864234878b0f36 0x26840e58493029e 0x11dc632807d06f2 0x1b2c1f88613122e)))) (q (q (q (w 0x18e4026805b00ae 0x184343830d05e6 0x16c3f580010006 0x1a1c179804d00ae) (w 0xc31c8061061a 0x2a4c467405f8002 0x40400f406791aa 0x151c3118ba500ce)) (q (w 0x19e0018619004a 0xc030830d1a1e 0x245a036c00100be 0x15c02d87eb0092) (w 0xbcc036804d0093 0x18e402f8061061a 0x42026c0010006 0x2442008c0010616))) (q (q (w 0x156c077892306ee 0x2dd438781ab0a9e 0x1ad407380470cde 0x11e054872b0022) (w 0x24b44718a210549 0x17e02e8923124a 0x1cac0d3801901dd 0x1c22984968033)) (q (w 0x1a5c15382a900f2 0x18e42d18bc1167a 0x4c423e803680db 0x642ad855f129a) (w 0x17c19e806d02e6 0x153c0b3806900aa 0x2a401286190e22 0x1cac008804705e6)))))))) (q (q (q (q (q (q (q (w 0xc0268061061a 0x11d44a740198002 0x1fac0228916806f 0x16c26a8ca9007e) (w 0xca022c2f300ae 0x24941bc8abb0de6 0x24a446683bb121a 0x1c3c3888167008a)) (q (w 0x1160eb82f30cfe 0x11e179804915bd 0x375c510854b0061 0x248c462890d124a) (w 0xc600c83f1125e 0x12646d87eb1239 0xa4c48887eb119d 0x1ac01f80491a4e))) (q (q (w 0x142404d802a8093 0xee00c80450076 0x2a8418b86c1046d 0x18a42d6867b028a) (w 0x2bfc4eb8121026e 0x136000851907c6 0xac23a88251749 0x11d40028ba480af)) (q (w 0x134028862d0056 0xc03480550076 0x39c03080730032 0x24a423a8970800b) (w 0x22a4015404d8016 0xc1f1800314ce 0x11d4018402b8032 0x11d4316405585e6)))) (q (q (q (w 0xac02a842c80b7 0x14179804d0b7a 0x184c32a806101ce 0x1603980190006) (w 0x142408f8b1501fd 0x1fac48d402b8002 0x130c3c188d912b6 0x9bc26c83a10dae)) (q (w 0x18401580450a32 0xc01280730032 0xae0028319000a 0x284c29685d9103d) (w 0x11630c8df715be 0x2e641cb82bf02fd 0x253c6ec897f0986 0x256c04e88f0809b))) (q (q (w 0xc7c0cb4055929a 0x15434f8aa518b2 0x19a02ac33d02ce 0xc202fc00300ee) (w 0x17c02385bd0092 0x1cc030801905e6 0x248a018c02b000a 0x156c30c4037806e)) (q (w 0xac1798031006e 0x1600c8073000a 0x1400c80e70d25 0x35cc02d80508057) (w 0xec387854f0a02 0x1433780190006 0x4030830d0056 0xbcc2ad80368063))))) (q (q (q (q (w 0x6418680310e1e 0x401580050cde 0x6615b80a4800b 0xadc0c1402b923a) (w 0x349c14989110063 0xee035803f0056 0x1292023c3b108a1 0xa4505818b0482)) (q (w 0x14a014c63b0556 0x64494404998ca 0x14e0018613122e 0x25422581890475) (w 0x335c31a8cf10b66 0x136464f866d050e 0x1ad428383e919f6 0x14c014c0010052))) (q (q (w 0x39c32a854f0aaa 0x16e00280030d96 0xc309800d00a5 0x23c1f384fc801b) (w 0xaa420d82390ba2 0x1cac2838029161e 0xcd400680010d6a 0x16c36586550e26)) (q (w 0x39c001800500c2 0xbdc045800c8053 0xa45ba869101ea 0x436580e70caa) (w 0x248c02488e6801b 0x156c2b0855f126a 0x2442014c05d000a 0xc30989230032)))) (q (q (q (w 0x14e55c89208093 0x184c00c8ab9121d 0x14c2ad84af0d96 0x195402484af0ab6) (w 0xc006800500c2 0x244a006c0e70d96 0x184c076862d0032 0x39c32a830d0006)) (q (w 0x184000800d0d96 0x184c015892e801b 0x195402b802b8006 0x354471404981ce) (w 0xac02e80571042 0x39c32a84c100c2 0x299a015c069001a 0x184073802b0092))) (q (q (w 0x19fc6b9400d801a 0xde41480368057 0x24b42f884e30065 0x35cc30c871102ce) (w 0x6448d4033804a 0x4c423e802e8093 0x138c59f85f9005f 0xcf40b385f1019e)) (q (w 0x35cc00186130092 0x1c3c029c00d004a 0x18402bc00d004a 0x9426087110066) (w 0x17e365805b801a 0x17c033c00d0631 0x4c4112839e80bf 0x33c27185f9167e)))))) (q (q (q (q (q (w 0x76432585f114da 0x1c4419e833f1ae6 0xc0c09d406d804a 0x5e2a7806d002e) (w 0x21400b83010045 0x243c1d88df0802f 0x1c44002806300a6 0x16f4030800d004a)) (q (w 0x139404286cb00da 0x14006805f0066 0xa401c40238006 0x21400b80230aaa) (w 0x946b9800300be 0x3400280690066 0x6c3b2802e802f 0x124035803f00ae))) (q (q (w 0x184c03685bd00c2 0x35cc00180850d96 0x94388833d067e 0x1400b800d0066) (w 0x2dc098401b80be 0x157c02c8935128a 0xcf400b801b0ab6 0x35cc0198711067e)) (q (w 0x140018613010a 0x17c365800d004a 0xc6c6548138802f 0x37dc030805710fe) (w 0x5c26080331ae6 0x37c200dc00d004a 0x10fc030805b0062 0x1c3c00d85bd0c3e)))) (q (q (q (w 0xcc19e80251ae6 0x130400b800d1bee 0xbdc109401b80ce 0x42de84e500c6) (w 0x250442980468047 0xa602e802505fa 0xa44c982f90425 0xea014c001041e)) (q (w 0x154030854d194e 0x184c0118029009a 0x35cc38781670006 0x37dc019833d004a) (w 0x6c00280450b7a 0xda002c017001a 0x1c3c00d80050ab6 0x160068025002e))) (q (q (w 0x2bac2c48aff1b79 0x37a006c061123e 0x24cc001800d0216 0x64c25f400d800a) (w 0x347443780fd071a 0x2e9446e8a091732 0x16e415b8019143a 0x2cfc030891f061a)) (q (w 0x24cc001861312ea 0x400284c10d96 0x463958010802f 0x27cc00dc0610b71) (w 0x19bc0088975002e 0x360028003001a 0x347432c87370079 0x264c00c8ba51412))))) (q (q (q (q (w 0x18448f85b9056e 0xc3098975167e 0x5e00286cb1266 0x18448f87eb00c5) (w 0x5c2de830d11ba 0x5e00080051266 0x18ac030809b123d 0x8e4f98d3d12c2)) (q (w 0x9fc5cf858103ed 0x89c115816b03a6 0x1e3c3e888dd0842 0x2340d4825301e6) (w 0xe841d783a50f02 0x21bc23e86ad0c16 0x281407389830512 0x184c4ba8dbd167e))) (q (q (w 0x1c7438f86cb108e 0xa6000805d1412 0xbfc2108221137d 0x1fac0d4891f0fa2) (w 0x138431580d3007e 0xe841d783a509b2 0x260c144886f0d5a 0xc3413780e711ba)) (q (w 0x8c00b80290b7a 0x250c00d871d1412 0x144998003001a 0x7c027400d8002) (w 0x25d459f8061123e 0x2f9c129401792a6 0x1d9401f850d0746 0x25841348aab057a)))) (q (q (q (w 0x39c03b89830512 0x254c42380170b7a 0x17c419386f8802f 0x16342a8818713e6) (w 0x258200dc4af12ea 0x1842dc80a91a7a 0x24cc00180170036 0x1400689530d96)) (q (w 0x36f41ef8a04802f 0x6e4ba884712c2 0x6c030801f123d 0x254c4a18975167e) (w 0x642f880088037 0x16f4030891f00c6 0x2636586130036 0x169c0a7825b1385))) (q (q (w 0x4c3e987d50906 0x237406b82ff11ea 0x321c4a186cb108e 0xdac5ef82030602) (w 0x250c64384af048a 0xadc5cc80188027 0x242578013123e 0x184c0068953002e)) (q (w 0x1436589330006 0x2401389868013 0x306c4b0400d800a 0x197469e869b03c2) (w 0x18448f85b91326 0x144998003001a 0x93c0328c6e801b 0xadc01e81b5045e))))))) (q (q (q (q (q (w 0x11540da83308027 0x1e5c009850b0a72 0x23410d87770f1e 0x1de4504869b0326) (w 0x2bac4c9865d174a 0x247c2dc82b716ee 0x211c0018ca900c2 0x244c3800d1266)) (q (w 0x161ce8003800a 0x2102004c7070005 0xd24000400d8056 0x5e02e84ec8027) (w 0x200cc67b0001 0x74000401b89de 0x7602e80428003 0x239c00fc05d01a9))) (q (q (w 0xb422080888047 0xc7438984cb04ba 0x1c3c257855b0006 0x2c47640278ab6) (w 0x18642af80408017 0xc18e8711147a 0x140048b25004a 0xae14680168053)) (q (w 0x2d742af800b12de 0x35cc30c8167073a 0x94001831d0e22 0x3a005c00900d2) (w 0x23644ad891b020a 0x296c49f400f80e6 0x126406988d911e2 0x5bc2a7819b19f6)))) (q (q (q (w 0xd41f480070e1e 0xc00980730a0e 0x443958069004a 0x2ad4007402d8052) (w 0x59c2af801704b2 0xc18e8d730c32 0x1382007c0250e22 0x96400780d309be)) (q (w 0x59c002855f002e 0x35cc03086190a9e 0x2c008802d0e22 0xc74004802500d2) (w 0xe72005c0030052 0xc007c235004e 0x253401588e6805b 0xb400280270abe))) (q (q (w 0x18643888d7302ce 0xc740058009004a 0x74470400b8006 0x1cc0068051003e) (w 0x7600580290c26 0x7e476801f12e1 0x6c003828b0001 0x32c0df80790312)) (q (w 0x140426c8019028e 0x92c00f850707d2 0x15542af800d002e 0x1c3c6fb854f0ac2) (w 0x1cc001831d00c2 0x94260800b0052 0x603480050012 0x1a400080610039))))) (q (q (q (q (w 0x3c000c4c1000a 0x8c4a7400f8006 0x2430c80050ab6 0x2c000800d001e) (w 0x45a789748003 0x1a40308dfe8017 0x1b6a006c0010012 0x86c1e6823d038e)) (q (w 0x22fc14686ad06ba 0x2c2c689f30bf2 0x1cc46e884712ea 0xa8467d400b8002) (w 0x296c07d80d309fe 0x1c0b7819b0266 0x4c283803507d2 0x1e025872b0006))) (q (q (w 0x250c003828112c1 0x18448f800b0022 0x1cc46e806911ea 0x400482891306) (w 0x21a003c005001a 0x1c4c380030e0e 0x12003c0050002 0xc18e8975083e)) (q (w 0x260c0038953108e 0x250a005c0010012 0x2a40bf814f002a 0xa0401089610aba) (w 0x237442382b90576 0x12bc2de86cb00e6 0x3e000800712a6 0xa340078061123d)))) (q (w 0x1a447a8b99152a 0x254c0058005095e 0x244c1800d000e 0x6c42c240058002) (w 0x2a9462c8275049a 0x213c6ed82910cc6 0x244c18005130e 0x8003063a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h50 h52 h58 h59 h61 h63 h64 h92 h96 h114 h125 h126 h188 h191
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u28 := (R u92 Z1375 92)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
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
  have good : Claims4 f s2421387 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R u1 Z6 1),(R u1 Z6 1)⟩,Z933,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u50 Z2547 50)⟩,⟨⟨(R u7 Z292 7),Z3971,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u71 Z1142 71),Z2011,(R u50 Z2765 50)⟩,⟨⟨Z480,Z4054,Z480,Z480⟩,(R u96 (R u92 Z1407 92) 96),(R (R Z2220 u105 105) u123 123),(R u92 Z3098 92)⟩,⟨⟨(R u7 Z703 7),Z4159,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 (R u92 Z1631 92) 96),Z2366,Z3488⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3911,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u92 Z992 92),(R Z1874 u5 5),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3992,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u96 Z1191 96),Z2051,(R u63 Z2811 63)⟩,⟨⟨Z522,Z4078,Z522,Z522⟩,Z1431,Z2264,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z760 u32 32),Z1693,(R u63 Z2401 63),Z3560⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3931,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1051 u69 69),(R u6 Z1924 6),Z2683⟩,⟨⟨(R u1 Z382 1),Z4010,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1237,Z2117,Z2845⟩,⟨⟨Z599,Z4109,Z599,Z599⟩,Z1499,(R (R Z2301 u61 61) u173 173),Z3327⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1744 u114 114),Z2439,Z3642⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3951,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1093 70),(R u7 Z1971 7),Z2713⟩,⟨⟨Z437,Z4033,Z437,Z437⟩,Z1334,(R (R Z2168 u105 105) u122 122),Z2902⟩,⟨⟨(R u6 Z648 6),(R Z4130 u126 126),(R u6 Z648 6),(R u6 Z648 6)⟩,(R u96 Z1561 96),Z2339,Z3390⟩,⟨Z898,Z1778,Z2479,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3899,(R u1 Z15 1),(R u1 Z15 1)⟩,Z942,Z1837,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z296 7),(R Z3976 u126 126),(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1150 71),Z2022,(R u50 Z2770 50)⟩,⟨⟨Z493,Z4059,Z493,Z493⟩,(R u92 Z1411 92),Z2251,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u71 Z717 71),(R Z4165 u126 126),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u1 Z1644 1),Z2382,Z3498⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3917,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1019,Z1881,Z2639⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3996,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u96 Z1204 96),Z2061,Z2819⟩,⟨⟨Z532,Z4082,Z532,Z532⟩,(R (R Z1450 u61 61) u157 157),Z2268,(R u96 Z3309 96)⟩,⟨Z778,(R u50 Z1699 50),Z2412,Z3603⟩⟩,⟨⟨⟨Z141,(R Z3936 u126 126),Z141,Z141⟩,(R Z1056 u69 69),(R u70 Z1940 70),Z2693⟩,⟨⟨(R Z391 u137 137),Z4016,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1277,Z2135,(R Z2858 u127 127)⟩,⟨⟨Z607,Z4115,Z607,Z607⟩,(R u96 Z1508 96),(R u125 Z2316 125),Z3353⟩,⟨(R u50 Z854 50),Z1749,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3661⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3957,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1105,(R u7 Z1977 7),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z446,Z4038,Z446,Z446⟩,(R (R (R Z1345 u28 28) u59 59) u155 155),Z2183,Z2907⟩,⟨⟨(R u70 Z661 70),Z4136,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1566 96),Z2343,Z3417⟩,⟨Z905,Z1789,Z2485,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3903,(R u65 Z21 65),(R u65 Z21 65)⟩,Z954,Z1848,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z302 71),Z3982,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1156 71),Z2033,Z2783⟩,⟨⟨Z504,Z4066,Z504,Z504⟩,(R u92 Z1415 92),Z2255,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 Z727 71),(R u1 Z1653 1),(R u63 Z2388 63),Z3517⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3921,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1028 u5 5),Z1905,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4000,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1223 57),(R u57 Z2072 57),(R u63 Z2824 63)⟩,⟨⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z4087,(R (R (R Z551 u28 28) u44 44) u140 140),(R (R (R Z551 u28 28) u44 44) u140 140)⟩,(R (R Z1454 u61 61) u157 157),Z2276,Z3318⟩,⟨(R u1 Z798 1),(R u50 Z1707 50),Z2421,Z3610⟩⟩,⟨⟨⟨Z164,Z3943,Z164,Z164⟩,(R u6 Z1067 6),(R u70 Z1949 70),(R Z2697 u114 114)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4022,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R (R Z1293 u28 28) u58 58) u154 154),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z628 u69 69),Z4120,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 Z1519 96),Z2330,Z3376⟩,⟨(R u50 Z863 50),Z1760,Z2463,Z3670⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3961,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1120 7),(R u71 Z1993 71),(R u50 Z2754 50)⟩,⟨⟨Z460,Z4043,Z460,Z460⟩,(R u92 Z1356 92),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2911⟩,⟨⟨(R u70 Z679 70),Z4143,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1617 96),Z2351,Z3441⟩,⟨Z916,Z1799,(R u57 (R u50 Z2493 50) 57),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3907,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z975 u28 28) u52 52) u148 148),Z1852,Z2613⟩,⟨⟨(R u71 Z310 71),Z3986,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1176,Z2043,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z513,Z4071,Z513,Z513⟩,(R u96 (R u92 Z1420 92) 96),Z2260,(R u63 Z3231 63)⟩,⟨Z735,(R u1 Z1659 1),(R u63 Z2394 63),Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3927,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1037,(R u6 Z1918 6),Z2679⟩,⟨⟨(R u1 Z373 1),Z4006,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1231 57),(R u57 Z2080 57),Z2836⟩,⟨⟨Z575,Z4104,Z575,Z575⟩,Z1487,Z2289,Z3322⟩,⟨(R u1 Z808 1),Z1724,(R Z2433 u127 127),Z3633⟩⟩,⟨⟨⟨Z190,Z3947,Z190,Z190⟩,(R u6 Z1074 6),(R u7 Z1962 7),Z2704⟩,⟨⟨Z428,Z4027,Z428,Z428⟩,(R u92 Z1309 92),(R (R Z2164 u105 105) u122 122),Z2891⟩,⟨⟨(R u6 Z641 6),Z4126,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u63 Z1550 63),Z2334,Z3384⟩,⟨(R Z894 u114 114),Z1772,Z2470,Z3696⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3967,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1127 7),(R u71 Z2002 71),(R u50 Z2760 50)⟩,⟨⟨Z469,Z4049,Z469,Z469⟩,(R u92 Z1403 92),Z2203,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨(R u7 Z695 7),Z4154,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1621 96),Z2357,Z3469⟩,⟨Z925,Z1812,(R u57 Z2502 57),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3895,(R u1 Z9 1),(R u1 Z9 1)⟩,Z935,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u50 Z2548 50)⟩,⟨⟨(R u7 Z293 7),Z3972,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u71 Z1144 71),Z2016,(R u50 Z2766 50)⟩,⟨⟨Z481,Z4055,Z481,Z481⟩,(R u96 (R u92 Z1408 92) 96),(R Z2221 u123 123),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u7 Z704 7),(R Z4160 u126 126),(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 (R u92 Z1632 92) 96),Z2368,Z3489⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3912,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u92 Z995 92),(R Z1875 u5 5),Z2626⟩,⟨⟨Z315,Z3993,Z315,Z315⟩,(R u96 Z1194 96),Z2054,(R u63 Z2814 63)⟩,⟨⟨Z527,Z4079,Z527,Z527⟩,Z1433,Z2265,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨(R Z763 u32 32),Z1695,Z2404,Z3598⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3932,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1053 u69 69),(R u6 Z1925 6),Z2690⟩,⟨⟨(R u1 Z383 1),(R Z4011 u126 126),(R u1 Z383 1),(R u1 Z383 1)⟩,Z1269,Z2122,(R Z2853 u127 127)⟩,⟨⟨(R Z601 u5 5),(R Z4111 u126 126),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1500,(R (R Z2302 u61 61) u173 173),Z3328⟩,⟨Z845,(R Z1745 u114 114),Z2444,Z3644⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3952,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u70 Z1099 70),(R u7 Z1973 7),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z440,Z4034,Z440,Z440⟩,Z1336,(R Z2169 u122 122),Z2903⟩,⟨⟨(R u6 Z650 6),Z4132,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1562 96),Z2340,Z3412⟩,⟨Z900,Z1780,Z2482,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3900,(R u1 Z16 1),(R u1 Z16 1)⟩,Z945,Z1839,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z297 7),Z3979,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1152 71),Z2023,(R u50 Z2771 50)⟩,⟨⟨Z495,(R Z4061 u126 126),Z495,Z495⟩,(R u96 (R u92 Z1412 92) 96),Z2252,(R (R (R u125 Z3155 125) u126 126) u127 127)⟩,⟨(R u71 Z721 71),(R u1 Z1647 1),Z2383,Z3500⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3918,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1022,(R Z1900 u69 69),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3997,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u96 Z1207 96),Z2063,(R u63 Z2820 63)⟩,⟨⟨Z538,Z4084,Z538,Z538⟩,(R (R Z1451 u61 61) u157 157),Z2273,(R u96 Z3310 96)⟩,⟨(R u96 Z781 96),(R u50 Z1701 50),Z2413,Z3606⟩⟩,⟨⟨⟨Z161,Z3939,Z161,Z161⟩,Z1057,(R u70 Z1944 70),(R Z2694 u114 114)⟩,⟨⟨(R u65 Z396 65),Z4017,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1286,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2859⟩,⟨⟨Z609,Z4117,Z609,Z609⟩,(R u96 Z1509 96),(R u125 Z2318 125),Z3372⟩,⟨Z856,Z1751,(R (R Z2459 u64 64) u176 176),Z3663⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3958,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1110,(R u7 Z1978 7),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z447,Z4039,Z447,Z447⟩,(R (R (R Z1346 u28 28) u59 59) u155 155),Z2185,Z2908⟩,⟨⟨(R u70 Z664 70),(R Z4138 u126 126),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1571,Z2345,Z3424⟩,⟨Z907,Z1794,Z2486,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3904,(R u65 Z22 65),(R u65 Z22 65)⟩,Z963,Z1849,Z2594⟩,⟨⟨(R u71 Z303 71),Z3983,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1158,Z2034,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z507,Z4067,Z507,Z507⟩,(R u92 Z1416 92),Z2256,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 Z729 71),(R u1 Z1655 1),Z2389,Z3519⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3922,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1031,(R u6 Z1912 6),(R Z2645 u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4003,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1225 57),(R u57 Z2074 57),Z2829⟩,⟨⟨(R (R (R Z552 u28 28) u44 44) u140 140),(R Z4088 u126 126),(R (R (R Z552 u28 28) u44 44) u140 140),(R (R (R Z552 u28 28) u44 44) u140 140)⟩,(R Z1475 u89 89),Z2280,Z3319⟩,⟨(R u1 Z800 1),(R u50 Z1710 50),(R Z2429 u127 127),Z3611⟩⟩,⟨⟨⟨Z187,Z3944,Z187,Z187⟩,(R u6 Z1069 6),(R u70 Z1950 70),(R Z2699 u114 114)⟩,⟨⟨Z421,Z4023,Z421,Z421⟩,(R (R Z1294 u58 58) u154 154),Z2154,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z633,(R Z4121 u126 126),Z633,Z633⟩,Z1534,Z2331,Z3378⟩,⟨Z866,Z1763,Z2464,Z3689⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3962,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1122 7),(R u71 Z1994 71),Z2755⟩,⟨⟨Z463,Z4044,Z463,Z463⟩,Z1365,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z2926 57)⟩,⟨⟨Z686,Z4144,Z686,Z686⟩,(R u96 (R u92 Z1618 92) 96),Z2353,Z3443⟩,⟨Z919,Z1800,(R u57 (R u50 Z2496 50) 57),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3908,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z976 u28 28) u52 52) u148 148),Z1860,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z311 71),Z3987,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1184 u32 32),Z2045,Z2806⟩,⟨⟨Z516,Z4072,Z516,Z516⟩,(R u92 Z1421 92),Z2261,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z739,(R Z1661 u161 161),(R u63 Z2396 63),Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3928,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1043,(R u6 Z1920 6),Z2680⟩,⟨⟨(R u1 Z376 1),Z4007,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1232 57),(R u57 Z2081 57),Z2838⟩,⟨⟨Z580,Z4105,Z580,Z580⟩,Z1488,(R (R Z2297 u61 61) u173 173),Z3323⟩,⟨(R u1 Z811 1),Z1730,(R Z2434 u127 127),Z3635⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3948,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1076 6),(R u7 Z1965 7),Z2706⟩,⟨⟨Z431,Z4028,Z431,Z431⟩,(R (R Z1320 u89 89) u122 122),(R Z2165 u105 105),Z2895⟩,⟨⟨(R u6 Z642 6),Z4127,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u63 Z1552 63),Z2335,Z3385⟩,⟨(R Z895 u114 114),Z1774,Z2471,Z3697⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3968,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1129 7),(R u71 Z2003 71),Z2761⟩,⟨⟨Z474,Z4051,Z474,Z474⟩,(R u92 Z1404 92),Z2214,Z3052⟩,⟨⟨(R u7 Z697 7),Z4155,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1623 96),Z2359,Z3470⟩,⟨Z928,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u57 Z2503 57),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3896,(R u1 Z10 1),(R u1 Z10 1)⟩,Z937,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u50 Z2551 50)⟩,⟨⟨(R u7 Z294 7),Z3973,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u71 Z1146 71),Z2017,Z2767⟩,⟨⟨Z484,Z4057,Z484,Z484⟩,(R u92 Z1409 92),(R (R Z2222 u105 105) u123 123),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u7 Z706 7),Z4162,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1637 96),(R Z2379 u126 126),Z3491⟩⟩,⟨⟨⟨Z35,Z3915,Z35,Z35⟩,Z1000,(R Z1876 u5 5),Z2627⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3994,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1196,Z2059,(R u63 Z2815 63)⟩,⟨⟨Z528,Z4080,Z528,Z528⟩,Z1439,Z2266,Z3307⟩,⟨(R u96 Z768 96),(R u50 Z1696 50),Z2409,Z3599⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3933,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1054 u69 69),(R u70 Z1935 70),Z2691⟩,⟨⟨(R u1 Z385 1),(R Z4012 u126 126),(R u1 Z385 1),(R u1 Z385 1)⟩,Z1274,Z2124,(R Z2854 u127 127)⟩,⟨⟨(R Z602 u5 5),Z4113,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1502 u32 32),(R u125 Z2305 125),Z3351⟩,⟨Z847,Z1746,Z2450,Z3645⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3955,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1102 70),(R u7 Z1974 7),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z442,Z4036,Z442,Z442⟩,Z1339,Z2170,Z2904⟩,⟨⟨(R u6 Z651 6),Z4134,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1563 96),Z2341,Z3413⟩,⟨Z902,Z1783,Z2483,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3901,(R u1 Z17 1),(R u1 Z17 1)⟩,Z950,Z1846,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3980,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1153 71),Z2025,Z2777⟩,⟨⟨Z496,Z4063,Z496,Z496⟩,(R u96 (R u92 Z1413 92) 96),Z2253,Z3178⟩,⟨(R u71 Z723 71),(R u1 Z1649 1),(R u63 Z2385 63),Z3501⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3919,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1025 u5 5),(R Z1901 u69 69),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3998,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1212,(R u57 Z2067 57),(R u63 Z2821 63)⟩,⟨⟨(R (R Z549 u44 44) u140 140),Z4085,(R (R Z549 u44 44) u140 140),(R (R Z549 u44 44) u140 140)⟩,(R (R Z1452 u61 61) u157 157),Z2274,(R (R Z3311 u126 126) u127 127)⟩,⟨(R u96 Z784 96),Z1704,Z2415,Z3608⟩⟩,⟨⟨⟨Z162,Z3940,Z162,Z162⟩,(R u6 Z1063 6),(R u70 Z1946 70),(R Z2695 u114 114)⟩,⟨⟨(R u65 Z399 65),Z4018,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R (R Z1291 u28 28) u58 58) u154 154),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z619,Z4118,Z619,Z619⟩,(R u96 Z1510 96),(R Z2324 u105 105),Z3373⟩,⟨(R u50 Z858 50),Z1752,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3666⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3959,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1116 7),(R u71 Z1988 71),(R Z2749 u113 113)⟩,⟨⟨Z451,Z4040,Z451,Z451⟩,(R (R (R Z1347 u28 28) u59 59) u155 155),Z2188,Z2909⟩,⟨⟨(R u70 Z667 70),Z4141,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1586 u127 127),Z2346,Z3425⟩,⟨Z911,Z1795,Z2487,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3905,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z972 u28 28) u148 148),Z1850,Z2606⟩,⟨⟨(R u71 Z308 71),Z3984,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1163,Z2035,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z510,Z4068,Z510,Z510⟩,(R u96 (R u92 Z1418 92) 96),Z2257,(R (R (R Z3182 u61 61) u64 64) u190 190)⟩,⟨(R u71 Z730 71),(R u1 Z1656 1),(R u63 Z2390 63),Z3521⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3923,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1032,(R u6 Z1914 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z368,Z4004,Z368,Z368⟩,(R u57 Z1226 57),(R u57 Z2076 57),Z2833⟩,⟨⟨(R (R (R Z553 u28 28) u44 44) u140 140),Z4102,(R (R (R Z553 u28 28) u44 44) u140 140),(R (R (R Z553 u28 28) u44 44) u140 140)⟩,Z1481,Z2283,Z3320⟩,⟨(R u1 Z804 1),Z1715,(R Z2431 u127 127),Z3613⟩⟩,⟨⟨⟨Z188,Z3945,Z188,Z188⟩,(R u6 Z1071 6),Z1952,Z2700⟩,⟨⟨Z424,Z4024,Z424,Z424⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),Z2158,Z2888⟩,⟨⟨(R u6 Z635 6),Z4123,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u63 Z1547 63),Z2332,Z3380⟩,⟨Z872,Z1768,Z2465,Z3690⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3963,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1124 7),(R u71 Z1997 71),(R u50 Z2758 50)⟩,⟨⟨Z466,(R Z4046 u126 126),Z466,Z466⟩,(R (R Z1374 u89 89) u123 123),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z691 7),(R Z4145 u126 126),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 (R u92 Z1619 92) 96),Z2355,Z3445⟩,⟨Z921,Z1803,(R u57 (R u50 Z2497 50) 57),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3909,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z977 u28 28) u52 52) u148 148),Z1866,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z312 71),Z3988,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1187 u32 32),Z2048,Z2807⟩,⟨⟨Z519,Z4073,Z519,Z519⟩,Z1428,Z2262,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z746,(R u65 Z1670 65),(R u63 Z2398 63),Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3929,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1045,(R u6 Z1921 6),Z2681⟩,⟨⟨(R u1 Z377 1),Z4008,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1234 57),(R u57 Z2083 57),Z2839⟩,⟨⟨Z590,Z4107,Z590,Z590⟩,Z1490,(R (R Z2299 u61 61) u173 173),Z3325⟩,⟨(R Z814 u145 145),(R Z1742 u114 114),Z2435,Z3639⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3949,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1077 6),(R u7 Z1967 7),Z2707⟩,⟨⟨Z433,(R Z4030 u126 126),Z433,Z433⟩,Z1322,(R (R Z2166 u105 105) u122 122),Z2896⟩,⟨⟨(R u6 Z644 6),Z4128,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u63 Z1553 63),Z2336,Z3386⟩,⟨(R Z896 u114 114),Z1775,Z2473,Z3703⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3969,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1130 7),(R u71 Z2004 71),Z2762⟩,⟨⟨Z477,Z4052,Z477,Z477⟩,(R u92 Z1405 92),(R (R Z2217 u105 105) u123 123),Z3095⟩,⟨⟨(R u7 Z700 7),(R Z4156 u126 126),(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 (R u92 Z1625 92) 96),Z2360,Z3471⟩,⟨Z929,(R (R Z1821 u44 44) u164 164),(R u57 Z2505 57),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3897,(R u1 Z11 1),(R u1 Z11 1)⟩,Z939,Z1828,(R u50 Z2560 50)⟩,⟨⟨(R u7 Z295 7),(R Z3975 u126 126),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1148 71),Z2019,Z2768⟩,⟨⟨Z490,Z4058,Z490,Z490⟩,(R u92 Z1410 92),Z2250,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u71 Z714 71),(R Z4163 u126 126),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1640,(R Z2381 u126 126),Z3495⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3916,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1013,Z1880,Z2630⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3995,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u96 Z1198 96),Z2060,(R u63 Z2817 63)⟩,⟨⟨Z529,Z4081,Z529,Z529⟩,Z1440,Z2267,(R u96 Z3308 96)⟩,⟨(R u96 Z775 96),Z1698,Z2410,Z3602⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3935 u126 126),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1055 u69 69),(R u70 Z1938 70),Z2692⟩,⟨⟨(R u1 Z386 1),Z4015,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1275,Z2126,(R Z2856 u127 127)⟩,⟨⟨(R Z604 u5 5),Z4114,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1505 u32 32),(R u125 Z2312 125),Z3352⟩,⟨(R u50 Z849 50),Z1748,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3651⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3956,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1103 70),(R u7 Z1976 7),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z443,Z4037,Z443,Z443⟩,(R (R (R Z1344 u28 28) u59 59) u155 155),Z2181,Z2906⟩,⟨⟨(R u6 Z653 6),Z4135,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1565 96),Z2342,Z3415⟩,⟨Z903,Z1786,Z2484,Z3749⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3902,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z951,Z1847,(R (R (R u50 Z2566 50) u58 58) u178 178)⟩,⟨⟨(R u71 Z301 71),Z3981,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1155 71),Z2028,Z2782⟩,⟨⟨Z500,Z4065,Z500,Z500⟩,(R u96 (R u92 Z1414 92) 96),Z2254,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 Z726 71),(R u1 Z1650 1),Z2387,Z3505⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3920,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1027 u5 5),(R Z1903 u69 69),(R Z2643 u113 113)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3999,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1220 57),(R u57 Z2070 57),(R u63 Z2823 63)⟩,⟨⟨(R (R (R Z550 u28 28) u44 44) u140 140),Z4086,(R (R (R Z550 u28 28) u44 44) u140 140),(R (R (R Z550 u28 28) u44 44) u140 140)⟩,(R (R Z1453 u61 61) u157 157),Z2275,Z3317⟩,⟨(R u1 Z795 1),(R u50 Z1705 50),Z2419,Z3609⟩⟩,⟨⟨⟨Z163,Z3941,Z163,Z163⟩,(R u6 Z1065 6),(R u70 Z1947 70),(R Z2696 u114 114)⟩,⟨⟨(R u65 Z405 65),Z4021,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R (R Z1292 u28 28) u58 58) u154 154),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z627 u69 69),Z4119,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1518 96),Z2329,Z3375⟩,⟨(R u50 Z860 50),Z1754,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3668⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3960,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1118 7),(R u71 Z1991 71),Z2753⟩,⟨⟨Z457,Z4042,Z457,Z457⟩,(R (R Z1348 u59 59) u155 155),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2910⟩,⟨⟨(R u70 Z677 70),Z4142,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 (R u92 Z1614 92) 96),Z2348,Z3427⟩,⟨Z913,Z1798,(R u57 (R u50 Z2490 50) 57),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3906,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z973 u28 28) u52 52) u148 148),Z1851,Z2607⟩,⟨⟨(R u71 Z309 71),Z3985,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1170,Z2038,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z512,Z4069,Z512,Z512⟩,(R u96 (R u92 Z1419 92) 96),Z2258,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨(R u71 Z732 71),(R u1 Z1658 1),(R u63 Z2392 63),Z3524⟩⟩,⟨⟨⟨Z88,Z3924,Z88,Z88⟩,Z1034,(R u6 Z1915 6),Z2678⟩,⟨⟨(R u1 Z370 1),Z4005,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1229 57),(R u57 Z2078 57),Z2835⟩,⟨⟨(R u92 Z556 92),Z4103,(R u92 Z556 92),(R u92 Z556 92)⟩,Z1486,Z2287,Z3321⟩,⟨(R u1 Z806 1),Z1721,(R Z2432 u127 127),Z3632⟩⟩,⟨⟨⟨Z189,Z3946,Z189,Z189⟩,(R u6 Z1073 6),Z1958,Z2703⟩,⟨⟨Z425,Z4026,Z425,Z425⟩,(R u92 Z1307 92),Z2161,Z2890⟩,⟨⟨(R u6 Z638 6),Z4124,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u63 Z1549 63),Z2333,Z3382⟩,⟨Z876,Z1769,Z2466,Z3691⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3964,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1126 7),(R u71 Z2000 71),(R u50 Z2759 50)⟩,⟨⟨Z468,Z4048,Z468,Z468⟩,(R u96 (R u92 Z1402 92) 96),(R (R Z2196 u59 59) u171 171),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z694 7),Z4153,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 (R u92 Z1620 92) 96),Z2356,Z3446⟩,⟨Z924,Z1806,(R u57 Z2499 57),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3910,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 Z986 92),Z1869,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z313 71),Z3991,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1189 u32 32),Z2049,(R u63 Z2808 63)⟩,⟨⟨Z521,(R Z4075 u126 126),Z521,Z521⟩,Z1430,Z2263,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z752,(R u65 Z1673 65),(R u63 Z2399 63),Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3930,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1048,(R u6 Z1923 6),Z2682⟩,⟨⟨(R u1 Z379 1),Z4009,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1235 57),Z2086,Z2844⟩,⟨⟨Z596,Z4108,Z596,Z596⟩,Z1491,(R (R Z2300 u61 61) u173 173),Z3326⟩,⟨(R u65 Z830 65),(R Z1743 u114 114),Z2437,Z3641⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3950,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1086 70),(R u7 Z1968 7),Z2712⟩,⟨⟨Z434,Z4032,Z434,Z434⟩,Z1333,(R (R Z2167 u105 105) u122 122),Z2899⟩,⟨⟨(R u6 Z647 6),Z4129,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1555 u32 32),Z2337,Z3388⟩,⟨(R Z897 u114 114),Z1777,Z2476,Z3742⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3970,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1139 71),Z2005,(R u50 Z2764 50)⟩,⟨⟨Z478,Z4053,Z478,Z478⟩,(R u96 (R u92 Z1406 92) 96),(R (R Z2219 u105 105) u123 123),(R u92 Z3096 92)⟩,⟨⟨(R u7 Z701 7),Z4158,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 (R u92 Z1630 92) 96),Z2362,Z3472⟩,⟨Z931,(R (R Z1822 u52 52) u164 164),(R u57 Z2506 57),Z3866⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
