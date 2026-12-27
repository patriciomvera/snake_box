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
private def s2174354 : Store4 := (node (node (node (node (node (lf 548871) (lf 32988906012708) (lf 15101304989) (lf 14228168788)) (node (lf 139273) (lf 1597507) (lf 130857454854310) (lf 868369)) (node (lf 6241394717) (lf 6241755211) (lf 9445818464106941382832) (lf 14227947604)) (node (lf 127005338427555) (lf 46734747664404) (lf 3178789) (lf 127005338427555))) (node (node (lf 172037) (lf 12282405033) (lf 105784551419033653416149022) (lf 10200743943)) (node (lf 1220629) (lf 5167980613) (lf 1117024664621220008) (lf 98967321215016)) (node (lf 6375596055) (lf 6376005711) (lf 15906611389) (lf 131956831289446)) (node (lf 10994736874783114616866) (lf 47834259308566) (lf 3277117) (lf 10994736874783114616866))) (node (node (lf 40134926082057) (lf 34638576115755) (lf 123709890961617) (lf 737287)) (node (lf 30238247673875) (lf 98530627489893313900199942) (lf 16175177901) (lf 12080332852)) (node (lf 2885984291) (lf 62128917192783) (lf 3187075) (lf 2885984291)) (node (lf 4228243499) (lf 119311441666201) (lf 3277139) (lf 4228243499))) (node (node (lf 253969) (lf 34638576148511) (lf 7181459491) (lf 12214255633)) (node (lf 17593863946260) (lf 128106595147973) (lf 132507192058063) (lf 14362001466)) (node (lf 774711505958748292) (lf 8855446076609772716176) (lf 3326221) (lf 774711505958748292)) (node (lf 132503030849709) (lf 423388948615282714) (lf 1187845) (lf 132503030849709)))) (node (node (node (lf 1204357) (lf 12685058197) (lf 1826911) (lf 1089626)) (node (lf 1187977) (lf 5033746499) (lf 130857387475110) (lf 16644186232)) (node (lf 10805813397) (lf 7315497029) (lf 679987) (lf 126458199326806)) (node (lf 22542605918217) (lf 121510330671253) (lf 3162407) (lf 22542605918217))) (node (node (lf 1220741) (lf 1499289) (lf 123160269340830) (lf 12080021511)) (node (lf 46732801122323) (lf 117111747322053) (lf 495455339820105802) (lf 116559507521576)) (node (lf 12819095703) (lf 7449731147) (lf 901182) (lf 12819095703)) (node (lf 4094009387) (lf 122060287959190) (lf 3227973) (lf 4094009387))) (node (node (lf 7379382255801213173892) (lf 279255615845777434) (lf 8302034753247350751392) (lf 15435874311)) (node (lf 47832447000599) (lf 127008023044291) (lf 7584211051) (lf 131953475846196)) (node (lf 3615787041520735256611) (lf 62128917192777) (lf 3252619) (lf 3615787041520735256611)) (node (lf 7449600047) (lf 136903762026697) (lf 3277151) (lf 7449600047))) (node (node (lf 9961593105864873607174) (lf 4228309039) (lf 7248560164) (lf 13422362641)) (node (lf 7969714099905612644488) (lf 7969930299079227113608) (lf 62129789829200) (lf 868410)) (node (lf 56627600613411) (lf 5704933395) (lf 3260687) (lf 56627600613411)) (node (lf 3691421747) (lf 53332555817045) (lf 10201636888) (lf 3691421747)))) (node (node (node (lf 1335431) (lf 30239992635415) (lf 6510338127) (lf 15436128358)) (node (lf 1204243) (lf 13356277955) (lf 136904835915977) (lf 10201022488)) (node (lf 8117414157133615939732) (lf 15906513101) (lf 16712016089) (lf 15435874394)) (node (lf 22542538801160) (lf 118761551593620) (lf 3162411) (lf 22542538801160))) (node (node (lf 73735) (lf 1482905) (lf 53332690051105) (lf 475143)) (node (lf 46732801187861) (lf 1630279) (lf 1941613) (lf 126455112319016)) (node (lf 53328528793625) (lf 14027448519) (lf 17249018081) (lf 53328528793625)) (node (lf 7315365933) (lf 123709622509781) (lf 3195211) (lf 7315365933))) (node (node (lf 630801) (lf 1423171021246398492) (lf 9445746396616225063072) (lf 16107044871)) (node (lf 84023517438318590189256710) (lf 44535120453701) (lf 7584210991) (lf 117659958689846)) (node (lf 29139809902627) (lf 132505178595529) (lf 3350935) (lf 29139809902627)) (node (lf 16040452263) (lf 123709622395033) (lf 3309935) (lf 16040452263))) (node (node (lf 1302663) (lf 12819292319) (lf 61029808365639) (lf 14362001425)) (node (lf 10404224882845128286226) (lf 58829979639883) (lf 132507192107217) (lf 13422510152)) (node (lf 56628540137507) (lf 6107586627) (lf 3195157) (lf 56628540137507)) (node (lf 3959873587) (lf 51133398294557) (lf 12080685108) (lf 3959873587)))) (node (node (node (lf 1597603) (lf 279253416822489110) (lf 6376087631) (lf 16107217008)) (node (lf 1812127763) (lf 4899512387) (lf 136905372803241) (lf 10201284632)) (node (lf 6375612447) (lf 8707854109071898132676) (lf 1941725) (lf 126458870415456)) (node (lf 58827831877675) (lf 52232641470535) (lf 3178801) (lf 58827831877675))) (node (node (lf 1122439) (lf 2039977) (lf 53332622835744) (lf 14227767303)) (node (lf 117110136348821) (lf 56630151028807) (lf 7315742765) (lf 12080070708)) (node (lf 15100813469) (lf 16040845519) (lf 2105569) (lf 15100813469)) (node (lf 3288719403) (lf 123709622509769) (lf 3178833) (lf 3288719403))) (node (node (lf 1679505) (lf 12685058221) (lf 811043) (lf 11274616849)) (node (lf 118209782145171) (lf 40136872591368) (lf 7449960495) (lf 12214681654)) (node (lf 3020234789) (lf 132506252353741) (lf 3195149) (lf 3020234789)) (node (lf 62125695688745) (lf 9150593986187708924056) (lf 3219847) (lf 62125695688745))) (node (node (lf 1695903) (lf 1548449) (lf 495452590436827174) (lf 15033171985)) (node (lf 2214830107) (lf 13826089154) (lf 9445818464107210014928) (lf 117661971955796)) (node (lf 88859811120685952419553286) (lf 46734814781461) (lf 3195163) (lf 88859811120685952419553286)) (node (lf 3959840787) (lf 123709890928845) (lf 1089594) (lf 3959840787))))) (node (node (node (node (lf 286739) (lf 32988906012692) (lf 14832804045) (lf 14362001413)) (node (lf 270353) (lf 4765294659) (lf 1071984270166769830) (lf 1187946)) (node (lf 4093878293) (lf 7315497035) (lf 9445818463007429755056) (lf 131955623329876)) (node (lf 127005875298467) (lf 50583239688212) (lf 3195173) (lf 127005875298467))) (node (node (lf 303109) (lf 12282405017) (lf 123710025162959) (lf 10201653272)) (node (lf 29138736029715) (lf 5704851525) (lf 61030211084363) (lf 100066832859176)) (node (lf 6375858207) (lf 7449747535) (lf 140753327849660) (lf 16107044970)) (node (lf 11544125602) (lf 51682885550102) (lf 3277119) (lf 11544125602))) (node (node (lf 79791760533807327459983364) (lf 34638576115739) (lf 123709890961569) (lf 1106010)) (node (lf 47830433718291) (lf 98531217785703672605851654) (lf 131957301805228) (lf 123157382692916)) (node (lf 3422855203) (lf 53331750395977) (lf 3195139) (lf 3422855203)) (node (lf 7449468971) (lf 123709622493385) (lf 3342675) (lf 7449468971))) (node (node (lf 385041) (lf 4228341815) (lf 6644342821) (lf 12215001142)) (node (lf 13745371906056) (lf 128107132035269) (lf 132507192058031) (lf 737338)) (node (lf 810742502202318980) (lf 5839167571) (lf 3162383) (lf 810742502202318980)) (node (lf 16174686383) (lf 423388948615217178) (lf 1089553) (lf 16174686383)))) (node (node (node (lf 1335429) (lf 103366241058964) (lf 53332690034775) (lf 15033171973)) (node (lf 1319057) (lf 5570617411) (lf 136905372803303) (lf 92369177608216)) (node (lf 14832378013) (lf 7315628109) (lf 6577340466) (lf 14362165334)) (node (lf 26940786647049) (lf 120960776315076) (lf 3211559) (lf 26940786647049))) (node (node (lf 1351813) (lf 2039991) (lf 123160269275294) (lf 12080701492)) (node (lf 29139004497941) (lf 7822338331541218279556) (lf 495455339820105770) (lf 117659019165736)) (node (lf 14966579351) (lf 6375989319) (lf 770110) (lf 14966579351)) (node (lf 3288703013) (lf 118761685827734) (lf 3293509) (lf 3288703013))) (node (node (lf 7379454313395251101828) (lf 1548349) (lf 9445746397716005191840) (lf 15436144742)) (node (lf 47832446984211) (lf 127008023109831) (lf 7584211047) (lf 12214288438)) (node (lf 11476967587) (lf 101553310987325458780586000) (lf 3293443) (lf 11476967587)) (node (lf 11879702695) (lf 119311307448473) (lf 3318163) (lf 11879702695))) (node (node (lf 1302673) (lf 4228309023) (lf 6577225764) (lf 13422960712)) (node (lf 50031738724379) (lf 8560226109437932765320) (lf 62129789829168) (lf 16107044922)) (node (lf 30239724216359) (lf 6107619411) (lf 3293455) (lf 30239724216359)) (node (lf 3959857203) (lf 53332555817037) (lf 11274616837) (lf 3959857203)))) (node (node (node (lf 1597575) (lf 34088551858214) (lf 6510338079) (lf 868357)) (node (lf 1543675923) (lf 13624713411) (lf 136904835915945) (lf 109961363914776)) (node (lf 1302559) (lf 14832738501) (lf 140754200363224) (lf 868442)) (node (lf 26391030841352) (lf 120960574849172) (lf 3195179) (lf 26391030841352))) (node (node (lf 188423) (lf 2039989) (lf 53332689952801) (lf 1105978)) (node (lf 83418980732527781374738436) (lf 47833655337027) (lf 7584194667) (lf 11275157544)) (node (lf 53328528777241) (lf 16040730831) (lf 2105593) (lf 53328528777241)) (node (lf 15906218155) (lf 119311441764553) (lf 3260747) (lf 15906218155))) (node (node (lf 237573) (lf 1548469) (lf 843875) (lf 16107233392)) (node (lf 84023517546408279781031942) (lf 40136939708425) (lf 7449960551) (lf 12214550582)) (node (lf 2751766563) (lf 132506252353743) (lf 3178761) (lf 2751766563)) (node (lf 16040583343) (lf 136904298930329) (lf 3342703) (lf 16040583343))) (node (node (lf 1433735) (lf 105015575691422) (lf 60480052543558) (lf 14362484822)) (node (lf 10404368998033204142098) (lf 58829979607107) (lf 132507192107185) (lf 123158724870216)) (node (lf 56628540203047) (lf 6107586579) (lf 3162391) (lf 56628540203047)) (node (lf 3691405347) (lf 53332555767885) (lf 12214255621) (lf 3691405347)))) (node (node (node (lf 873787397950718084) (lf 12282290327) (lf 6376087583) (lf 1187847)) (node (lf 5570224147) (lf 46734412128323) (lf 132506789159081) (lf 123155503644696)) (node (lf 2080595991) (lf 1695823) (lf 1941693) (lf 15033253984)) (node (lf 58827831894059) (lf 47834326425623) (lf 3211569) (lf 58827831894059))) (node (node (lf 1237127) (lf 2039961) (lf 53332488618016) (lf 14228185172)) (node (lf 6641530511650192507012) (lf 56630687899719) (lf 7584194637) (lf 109963242962996)) (node (lf 15100813465) (lf 8781650092566125297862) (lf 17249018081) (lf 15100813465)) (node (lf 3288719399) (lf 136904298930391) (lf 3244369) (lf 3288719399))) (node (node (lf 1417373) (lf 12685058205) (lf 7181492323) (lf 11275477032)) (node (lf 118209782210711) (lf 43985364631560) (lf 7449927759) (lf 131953610063926)) (node (lf 3557105701) (lf 132506252353737) (lf 3244301) (lf 3557105701)) (node (lf 62125695672361) (lf 52232909905995) (lf 1105925) (lf 62125695672361))) (node (node (lf 1695919) (lf 12685025441) (lf 128108608413863) (lf 15033573472)) (node (lf 1946378261) (lf 1679437) (lf 9445818464107210014896) (lf 14227816532)) (node (lf 88859811120685952352403462) (lf 51132995510293) (lf 3178785) (lf 88859811120685952352403462)) (node (lf 1482805) (lf 15101305045) (lf 13422362629) (lf 1482805))))) (node (node (node (node (lf 548899) (lf 29140413874196) (lf 14832803997) (lf 14362386518)) (node (lf 401425) (lf 5033730115) (lf 127558852591782) (lf 16107044881)) (node (lf 6241361941) (lf 5436448837) (lf 811091) (lf 14362034262)) (node (lf 127005875364007) (lf 121510599237781) (lf 3227941) (lf 127005875364007))) (node (node (lf 565253) (lf 16711606453) (lf 123710025162911) (lf 11274616839)) (node (lf 46730922074131) (lf 5704884293) (lf 61030076801099) (lf 11274764328)) (node (lf 10805829783) (lf 5302214727) (lf 7449862207) (lf 10805829783)) (node (lf 1417261) (lf 122609976533143) (lf 3350935) (lf 1417261))) (node (node (lf 79791760605864921497911300) (lf 279256166205636650) (lf 123709890896033) (lf 15033171975)) (node (lf 30238650343447) (lf 98531217821735768159698950) (lf 1957999) (lf 126455917625396)) (node (lf 2886000675) (lf 62127843418185) (lf 3219847) (lf 2886000675)) (node (lf 4228243495) (lf 136904298930389) (lf 3178845) (lf 4228243495))) (node (node (lf 647185) (lf 4228341807) (lf 7315431461) (lf 475153)) (node (lf 17593863946248) (lf 128107668971721) (lf 131957436039342) (lf 15033172026)) (node (lf 1368103) (lf 6107603027) (lf 3211535) (lf 1368103)) (node (lf 16174686381) (lf 423388398255423514) (lf 1187973) (lf 16174686381)))) (node (node (node (lf 1597573) (lf 1499191) (lf 6510338139) (lf 15033475168)) (node (lf 1450129) (lf 6644359235) (lf 132506789404873) (lf 98966247473176)) (node (lf 12684861589) (lf 13758980293) (lf 2039929) (lf 131955757547606)) (node (lf 216195324652584968) (lf 990910679573102740) (lf 3227943) (lf 216195324652584968))) (node (node (lf 1613957) (lf 16711606441) (lf 122609909481630) (lf 12214255623)) (node (lf 46731190542357) (lf 918844288368394372) (lf 486447590205374506) (lf 11275026472)) (node (lf 14966841503) (lf 7449731143) (lf 7382745150) (lf 14966841503)) (node (lf 7315267629) (lf 999917878962077846) (lf 3227975) (lf 7315267629))) (node (node (lf 237585) (lf 33539064504365) (lf 9445746397716005126304) (lf 868359)) (node (lf 47832447049751) (lf 8486430125394151096454) (lf 62129856897103) (lf 109963377180726)) (node (lf 93469629776035) (lf 101553901283135817486237712) (lf 3318163) (lf 93469629776035)) (node (lf 12819243183) (lf 136903762026649) (lf 3342687) (lf 12819243183))) (node (node (lf 1433745) (lf 11732412989545260630046) (lf 7248314404) (lf 14227767313)) (node (lf 50031738740763) (lf 8560262142083443769480) (lf 62129789599792) (lf 116561655005256)) (node (lf 56628003282983) (lf 5839151171) (lf 3326223) (lf 56628003282983)) (node (lf 3557187619) (lf 53332555816989) (lf 11275378728) (lf 3557187619)))) (node (node (node (lf 1335443) (lf 34088551858198) (lf 6376087639) (lf 1089642)) (node (lf 1812111379) (lf 1613893) (lf 128108608430249) (lf 116558433779736)) (node (lf 2214846487) (lf 15906480325) (lf 2105581) (lf 16107044954)) (node (lf 26391030824968) (lf 990910679573102740) (lf 3309867) (lf 26391030824968))) (node (node (lf 319495) (lf 12148088985) (lf 53332622934096) (lf 13422362631)) (node (lf 117108525703317) (lf 56629748359235) (lf 62129722712141) (lf 131952670539816)) (node (lf 10625473221738958618640) (lf 14966972619) (lf 17248952545) (lf 10625473221738958618640)) (node (lf 15906218149) (lf 136903762043093) (lf 3293515) (lf 15906218149))) (node (node (lf 9887797121271134814212) (lf 1548461) (lf 876643) (lf 10200743953)) (node (lf 118208171548823) (lf 43985364631620) (lf 61030076833839) (lf 123157516910646)) (node (lf 3557072931) (lf 123709085556937) (lf 3211529) (lf 3557072931)) (node (lf 8781505959783715651750) (lf 9150562459341049888920) (lf 3252619) (lf 8781505959783715651750))) (node (node (lf 1695879) (lf 1564849) (lf 60480052543526) (lf 737297)) (node (lf 10604470418) (lf 12175256455500821782594) (lf 132507057660081) (lf 13422641224)) (node (lf 88858040197222780681601030) (lf 102157552558725185994768402) (lf 3211543) (lf 88858040197222780681601030)) (node (lf 3691405331) (lf 53332555767837) (lf 12214902838) (lf 3691405331)))) (node (node (node (lf 1089541) (lf 104465886920854) (lf 6376054863) (lf 1105937)) (node (lf 3025491222364862709779) (lf 5704818755) (lf 136904835670185) (lf 10201415704)) (node (lf 4228112411) (lf 5436465227) (lf 1810621) (lf 131956428636256)) (node (lf 58827831861283) (lf 51682885648454) (lf 3244337) (lf 58827831861283))) (node (node (lf 1368199) (lf 34638710399019) (lf 141302345490653) (lf 14362001415)) (node (lf 7822122132367603810436) (lf 56630687883331) (lf 7584194605) (lf 116560312827956)) (node (lf 8264866511433774596240) (lf 1712209) (lf 17248952545) (lf 8264866511433774596240)) (node (lf 4228259887) (lf 123709622509721) (lf 3342673) (lf 4228259887))) (node (node (lf 1679517) (lf 1564735) (lf 6913024035) (lf 12080021521)) (node (lf 6715326495144419672198) (lf 43985364615176) (lf 7449927727) (lf 13422362682)) (node (lf 3557138469) (lf 8265082710607389065360) (lf 3260685) (lf 3557138469)) (node (lf 11215841098488869093392) (lf 52232909905947) (lf 1089543) (lf 11215841098488869093392))) (node (node (lf 927837191354318982) (lf 1450145) (lf 131407143297191) (lf 15435874321)) (node (lf 4093878299) (lf 5436448843) (lf 8892402629997261095088) (lf 123159530176596)) (node (lf 127005338443943) (lf 50583239802948) (lf 3211553) (lf 127005338443943)) (node (lf 29140480991253) (lf 123709890928797) (lf 13422862408) (lf 29140480991253))))) (node (node (node (node (lf 9518817198302440767492) (lf 32988905898004) (lf 1008927826794610844) (lf 737285)) (node (lf 663569) (lf 5570601027) (lf 1071984270166769830) (lf 16107315312)) (node (lf 6241624093) (lf 6241755205) (lf 811059) (lf 123159664394326)) (node (lf 1384489) (lf 119311307415701) (lf 3309861) (lf 1384489))) (node (node (lf 1122437) (lf 1499305) (lf 123160269340878) (lf 11275395112)) (node (lf 46731190509587) (lf 97926090784102505085681668) (lf 61030076801067) (lf 109962437656616)) (node (lf 14966595743) (lf 6375989323) (lf 901214) (lf 14966595743)) (node (lf 3020251173) (lf 122060287959238) (lf 3195205) (lf 3020251173))) (node (node (lf 6198790635083801870468) (lf 279256166205636634) (lf 9445746397716005191888) (lf 15033491552)) (node (lf 47830836387863) (lf 127008023060679) (lf 62129856929895) (lf 12080463924)) (node (lf 6644097059) (lf 62128917192781) (lf 3227907) (lf 6644097059)) (node (lf 7449468967) (lf 123709622493337) (lf 3162463) (lf 7449468967))) (node (node (lf 647175) (lf 4228341791) (lf 7248560196) (lf 1187898)) (node (lf 17593863929864) (lf 8560262142083443769540) (lf 1974385) (lf 15435874362)) (node (lf 30239321546787) (lf 5704933443) (lf 3244303) (lf 30239321546787)) (node (lf 16174686377) (lf 1810525) (lf 10200743941) (lf 16174686377)))) (node (node (node (lf 1204359) (lf 34638307680279) (lf 6510338135) (lf 15435874309)) (node (lf 1712273) (lf 3615931174303144902723) (lf 132506789404841) (lf 100065759117336)) (node (lf 14832345237) (lf 14027432133) (lf 17249018073) (lf 15033172058)) (node (lf 26391030841380) (lf 120960776315028) (lf 3309863) (lf 26391030841380))) (node (node (lf 1105927) (lf 1482921) (lf 1843297) (lf 12214919222)) (node (lf 46732801155093) (lf 954875284410613892) (lf 495454789460115498) (lf 123156577386536)) (node (lf 1318945) (lf 7449862223) (lf 17249018097) (lf 1318945)) (node (lf 7315234853) (lf 122060220711062) (lf 3342663) (lf 7315234853))) (node (node (lf 368657) (lf 33539064504349) (lf 9445746397715736690848) (lf 1106026)) (node (lf 84022336846697872777953286) (lf 1646665) (lf 7584211023) (lf 116560447045686)) (node (lf 1351717) (lf 101553901350691461298487312) (lf 3326211) (lf 1351717)) (node (lf 16040452267) (lf 136904298930377) (lf 3285391) (lf 16040452267))) (node (node (lf 1695889) (lf 12819292335) (lf 1892455) (lf 14228267092)) (node (lf 50031738707987) (lf 58829979623499) (lf 62129655382064) (lf 117661166649416)) (node (lf 56628540153895) (lf 5839151123) (lf 3178773) (lf 56628540153895)) (node (lf 3557187603) (lf 51133398294605) (lf 12080021509) (lf 3557187603)))) (node (node (node (lf 1597587) (lf 30239925518358) (lf 52232909938719) (lf 16107044869)) (node (lf 5570207763) (lf 42336097181763) (lf 136905372803273) (lf 117657945423896)) (node (lf 4228128799) (lf 15906611405) (lf 2105565) (lf 16643981402)) (node (lf 8560081976655523119240) (lf 1761367) (lf 3326251) (lf 8560081976655523119240))) (node (node (lf 581639) (lf 1384601) (lf 53332622934048) (lf 13422878792)) (node (lf 117110136316053) (lf 47834058006599) (lf 7315742797) (lf 100067638165556)) (node (lf 10625756950164884652048) (lf 14966972615) (lf 2105585) (lf 10625756950164884652048)) (node (lf 1433647) (lf 119311441764505) (lf 3342667) (lf 1433647))) (node (node (lf 1286289) (lf 1548445) (lf 811075) (lf 10201735192)) (node (lf 118209782161559) (lf 360328107062231048) (lf 7449960527) (lf 126456051843126)) (node (lf 29140078370853) (lf 132505178579145) (lf 3178765) (lf 29140078370853)) (node (lf 1450033) (lf 9150593986187843141784) (lf 3187075) (lf 1450033))) (node (node (lf 1433759) (lf 2105535) (lf 56631426072614) (lf 1187930)) (node (lf 1286173) (lf 12175328513094859710530) (lf 132506789224625) (lf 131954818023496)) (node (lf 88859811084653856798556166) (lf 1744981) (lf 3227927) (lf 88859811084653856798556166)) (node (lf 3959840803) (lf 12839352759550854397980) (lf 475141) (lf 3959840803)))) (node (node (node (lf 73733) (lf 1499317) (lf 6376054815) (lf 1187975)) (node (lf 10134659219) (lf 46734412161093) (lf 1080992019110232232) (lf 131951596797976)) (node (lf 4228112407) (lf 5436465223) (lf 17248919773) (lf 15435907174)) (node (lf 10994520702001000833058) (lf 51682885648406) (lf 3309873) (lf 10994520702001000833058))) (node (node (lf 1630343) (lf 34638710399003) (lf 123710025113761) (lf 14362402902)) (node (lf 1237015) (lf 56630687948871) (lf 16175177933) (lf 117659824472116)) (node (lf 2617548835) (lf 53331750412361) (lf 3162371) (lf 2617548835)) (node (lf 7449485359) (lf 136903762043081) (lf 3162451) (lf 7449485359))) (node (node (lf 918828892453732484) (lf 34638576148527) (lf 7181459523) (lf 12080783412)) (node (lf 1253401) (lf 114912455614661) (lf 110620845065368920025317422) (lf 14227767354)) (node (lf 88253503491431971867082756) (lf 8855378520966094717072) (lf 3293453) (lf 88253503491431971867082756)) (node (lf 11216124826914795126800) (lf 423388948615282762) (lf 139269) (lf 11216124826914795126800))) (node (node (lf 1187857) (lf 1153025970829394080) (lf 130857454854342) (lf 15436226662)) (node (lf 2214830101) (lf 5167996997) (lf 9445818464107209818288) (lf 126458065109076)) (node (lf 127005875314855) (lf 50583239802900) (lf 3277089) (lf 127005875314855)) (node (lf 33538661720085) (lf 15101305037) (lf 14227767301) (lf 33538661720085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1592392c56500d1 0x1c03485430bb2 0x5c60b881730e4f 0x14a2394c2c7074d) (w 0x175c2ab472b84c6 0x1c02a853f0e5b 0x1cc629f80068e5f 0x1562399c5410152)) (q (w 0x159439ac0550a8a 0x1ce62a180068e6f 0x85239dc16f0425 0xa54235473d8192) (w 0x1d0622a84ae8e7f 0x11ac050814f0415 0x12cc25547438702 0xed41d4474588aa))) (q (q (w 0x150c22b80068e8f 0xd9428547498a8a 0x1d3622984688e97 0xeaa3a7c2a308d5) (w 0xd941c047518766 0x1d562ea85ac8ea7 0xb1c24247578ace 0xe7419784728eb3)) (q (w 0xb1c3a8475b857e 0x8c01082048ea3 0x149a3afc1eb0ebb 0x16323b0c39d065a) (w 0x114c23547638baa 0x1d9e01280230ecb 0x14a23b4c2b908e5 0x95402f476b8996)))) (q (q (q (w 0x1dbe204852a8edb 0x1d4a3b8c40d0a55 0x144a3a9c0250042 0x133c29347738a76) (w 0x1dde207852a8eeb 0x14a23bcc5d90af1 0xea23bdc52b065e 0x134c23c477d8ede)) (q (w 0x1dfe16383ac88f3 0x149a3c0c4c100bd 0x104421c87838646 0x106426b852c8f0b) (w 0x1e26163847e8f0f 0x1e0216bc2d70bf5 0x12fc28145fb897e 0x1e2e26d85268f03))) (q (q (w 0x8123c6c4cb0a4d 0xa44166478f83d2 0x1e4e28483808f23 0x15b2307c7670c1d) (w 0x17342b6c0690aa2 0xecc15882d68b9b 0xe0c2ff83a9075e 0x7c20484330862)) (q (w 0x17da16bc0250042 0xec43be443184c6 0x171c21087530bfe 0x182c09b857b0a82) (w 0x14a4295832f05ae 0x39c02985df0862 0x8430180bf018a 0xc843c14053803e))))) (q (q (q (q (w 0x17cc10f85ee85af 0x843c7405380a6 0x1d7c2fb44318046 0x11ca029c0530867) (w 0x10cc2f745c78576 0x3242f9821f0867 0x173c2d1405380a6 0x9b6034826d0ad2)) (q (w 0x1dda2d1c1650901 0x138423f45df84c6 0x1df626285268ecf 0x1d3a3c1c2c70755) (w 0x4a413f478f8a0a 0x1040734129824a 0x1e5e27185008f2b 0xaaa3ccc313055d))) (q (q (w 0x100402f42ab8626 0x1d9a3cec3170f37 0x100422547678596 0x95c3b6479f8272) (w 0xa4c18682ae84af 0xc360ad82048527 0x172c2e8476d815e 0x174603484df0ad6)) (q (w 0x80a3d0c2a308cd 0x150439847a3815e 0x1e960e1819e8e63 0xd8c3d3c0af06fd) (w 0x1eae204844c8f53 0x5c23d6c55700a9 0x178403f80c1018a 0x8bc32f47af8c36)))) (q (q (q (w 0x1ece05f83ae8f63 0x11d23dac2270cc5 0x2ac10147b789a6 0x12ac18182f48f73) (w 0x67c1b98303895e 0x5d40f782630a16 0x164c2d8858d000e 0x159c2a285490a86)) (q (w 0x71409180690aca 0xad415c85270a52 0x5940cb849b0cd6 0x22403f847508e6) (w 0x61c30d85e1011a 0x197c0aa815d09a6 0x53c3418455045e 0x12be0f482148573))) (q (q (w 0x6ec03f859b03b9 0x80c083837e83bb 0xa9c0f780a706d2 0x15642d3800700aa) (w 0xb440ee85450a86 0x13a42758283060a 0x178403f847508e6 0x38a053c1870c36)) (q (w 0x1c02282a7014a 0x1ebc29f85550b56 0x198c2a085450a9a 0x16042c185870cae) (w 0x197c0af82350442 0xb4418f81ab014e 0x13ac09f8283060a 0x119c23a847309d2)))))) (q (q (q (q (q (w 0x61c30d85e100fe 0xae434384b3098e 0x1ec2053c68308aa 0x19cc064821703d2) (w 0x19bc1e383b10cae 0x12a43d284ac83bb 0x14fc2c88007050a 0x7d40af85810a82)) (q (w 0x16da0a1c14303e2 0x10342cb82f50aa2 0x67c14282ff0822 0x1cac0d381410382) (w 0x12ac25485270a52 0x13f428a85008443 0x23c0468221098a 0x886341846508aa))) (q (q (w 0xd8c11ac0c90741 0xbac32b86730562 0xa8c33583d10772 0x88433d81dd83ba) (w 0x65c0b2817f0cc6 0x23c0468089091e 0x53c053867f052a 0x65c0b281dc82ff)) (q (w 0x53c047808d0112 0x15342c741dd852a 0x1c0e2854b02ee 0x1784284836f042a) (w 0x1cb42c442218c36 0x6fc07f817700aa 0x13a407180e50356 0xe8416882d309de)))) (q (q (q (w 0x178403f813f0442 0x13ba110c0c90c36 0xe840a182d10356 0x88410b850903d2) (w 0xec432b86730192 0xa8414c866f078e 0x77424a866b0f42 0x61c22a861b0bc2)) (q (w 0x85a0a1c4650cfe 0x103c1cf41dd8a12 0x19cc33d81dd83ba 0xae639b80688443) (w 0xb4e2a2829d0e71 0x88406482370cad 0x8dc1eb42218ce6 0x8840b28197092a))) (q (q (w 0x19fc0a7808d0112 0x13a2110c1430a1a 0x131e23283490992 0x22424a82c705d5) (w 0x17642a14545811e 0x1514263866a8a87 0x19fc0a1867b0442 0x5fc34387b5052a)) (q (w 0x1a1a0a1c0a70d06 0x115424784670966 0x1154259846682ff 0x12c429b85028443) (w 0x1154233808f011a 0x1a0c110868702fe 0x29e053867f0286 0x29e05382390d11))))) (q (q (q (q (w 0x199c0a1c1f10a15 0x294056872e82ff 0x131e30d85e100fe 0xe0c1be84b706ce) (w 0x119a2a2c45508ce 0x152622a84b7054a 0x152e1b383690e5d 0x153610f80c10cc5)) (q (w 0x38a2a8c21f0cc5 0x4cc397454d8a9a 0xe4c05080e70a9a 0x153630d85e100fe) (w 0x15322acc16f08ed 0x148a2a6c2a10532 0x119c34384b10a6e 0xe1c1c2854d0442))) (q (q (w 0x1a0c22a82530416 0x19ec1d9866b0082 0x19cc32d865f0762 0x94c10543858cae) (w 0x53c0ad865f070f 0x19da2a6c0a70cb6 0x19da2c0c54507d2 0x1541fa837f06ca)) (q (w 0x1c29f85410aae 0x178403f8581053a 0x148a2c0c5490c36 0x1a1c1f385838a6a) (w 0xa8c25884b30a8a 0x19ec1dc866b0f42 0x82405e80910b02 0x15c2f2854d0142)))) (q (q (q (w 0x195c32f868308aa 0x54c33983850cde 0x29c32d815b02b2 0x56c32f8231029e) (w 0x198a104c0a70cb6 0x197a0bfc22302fe 0x196c0ad822384a6 0xa742634385814e)) (q (w 0x131e2a4854506fe 0x155c02a83f10ced 0x244003853f0a82 0x82c3a180bd053a) (w 0x5fc32b84c7070a 0x178403f80570bca 0x11541b1814f0c36 0x197c104866f0a92))) (q (q (w 0x196c0ac815302b6 0x198a048c683014e 0xf0c33d821f03ba 0x38c02081890cd6) (w 0x77617983e482ff 0x2840bf80c90aa1 0x196c048815b0cbe 0x53c1058209014e)) (q (w 0x29c32d815b0cbe 0x195c05b820a82ff 0x56c32f814f02fe 0x94c053865b0122) (w 0x29c32d815b0cbe 0x131420785268123 0x5fe2698472814f 0x149a104c45508d1))))))) (q (q (q (q (q (q (w 0x60c24243858992 0x131e1b1850a8307 0x140229fc36306fd 0x2342878511014e) (w 0xd8c1be40a7811e 0x144612582008a1f 0xe7a2a0c2a306f9 0x56c3b245458192)) (q (w 0x15460ad82068a9b 0x9fa290c52104fd 0x1ac10f855784e6 0x1606046808b00da) (w 0x195a28ec43d0a3a 0x161e1f382290f4e 0x142c34184a50a4d 0x161c33181e907be))) (q (q (w 0x10241f3851d0cbe 0x147633b866f06ca 0x19fa2c3c15b08d9 0xd2421a45898f1a) (w 0x163e0b784748b1b 0x119a2c8c75700d1 0x147c27e45978962 0x147e047808d0a02)) (q (w 0x16402b851d080d 0x169e0ad874c8a3b 0x16ae05082950721 0x1bc03583fb0855) (w 0xdac2a2451d8a3a 0x1cb605f82148b6f 0x13fa39bc2630a55 0x163434345218a42)))) (q (q (q (w 0xd341c282f68e73 0xf7c1ce82fd0512 0x17642eb85b10b72 0xb5c03485650ac6) (w 0x1fc21b84350262 0x149c0e4836b0c36 0xf5c1678777081a 0x19ec28686570ce6)) (q (w 0x97429b85208263 0x149c2958687098a 0x23404583e70b1a 0x19ac206834d811e) (w 0x19ec1f381310766 0x1a1c1c286828263 0xed433980a70816 0x29e33d81310d12))) (q (q (w 0x12c4048c09108d9 0xe7416884c509fe 0x23c04684350a4e 0xf9c1b5840b0a6e) (w 0xf2c33583e70e72 0x29c1db86730816 0x15c02c867b080e 0x129428540a78cee)) (q (w 0xbfc07882f70486 0x3c629f837d01f6 0x16c407883fb0cdd 0x1a42b285d90af2) (w 0xcb408f82890132 0x14ac1ce839f0392 0xf9c1ef83e10a4e 0x19dc1b5861b00fe))))) (q (q (q (q (w 0x159c03440f1814e 0x19dc20a80f08263 0xb46259820881e3 0x19bc33583650a81) (w 0x3c433983b10772 0x29e33b83e7014e 0x1a0a078c72d0751 0x19dc206852709a6)) (q (w 0xf5e33f83fb0cf6 0x19dc205877d0a3d 0x19aa28fc3fb0cf6 0x147c246834d869a) (w 0x19ec1eb86770816 0xb1c1a6451f87f6 0x147c2068673074e 0x29c33b851d07ae))) (q (q (w 0xb0a1a6c3fb0cf6 0x16b41ce83df0512 0x45c03485670baa 0x134426784370a56) (w 0x163430d807f0a4e 0x1ca4339836b081a 0x10342c6866b08de 0xd34343840d0b12)) (q (w 0x19dc05383fb0cf6 0x113a1a6c3e70a3a 0x29c1a684070a2e 0x23c045805700b2) (w 0xa8c16a40578a3a 0x29e151838280b3 0x1ca216ac0af0705 0x7ac100434d8766)))) (q (q (q (w 0xa4016839287af 0x145e2eb8562880f 0x147e22984550e3d 0x1b2a290c3b5071d) (w 0xd722b1c1eb03d2 0xc7c1ce43118622 0x159e1ff879a8acb 0x1016202840300bd)) (q (w 0x130e02e805b0985 0x15e60f88263048d 0x162629e835b0a01 0x149a2c6c36b0df5) (w 0x134c29345ad881a 0x1c02344c40d0cff 0x120437f47298966 0x6f40dd82128e5b))) (q (q (w 0x16a62ea85a8837b 0x11cc285828b0581 0x150c003473988a6 0x1d0e09c827e8a87) (w 0x157a3abc36b0739 0x80a2afc0550b96 0x104c2954105820a 0x84a3cdc26b0ecb)) (q (w 0x1a23d0c1c9038e 0xdac37c45178a2e 0xb1c1dc82e68f4b 0x13ec199850285cf) (w 0xa4e01682928667 0xab20b0c02b02c1 0xb415742ad805a 0x58e0158162855f)))))) (q (q (q (q (q (w 0x4f206ec03b01b9 0xe4024413d8116 0x11e01c80468093 0x2ea05ec0290179) (w 0x23c1af40bb8052 0xd76047835c86bf 0x12a1b0c08f06c1 0xfc166404b8072)) (q (w 0x1e660168798859b 0x1e42155c02d0555 0x23c1884791807e 0x11600f80448623) (w 0x10a1a7c087069d 0x21c1a54043803e 0xa9e01282a68697 0xb12161c0370585))) (q (q (w 0xdc16042c5806e 0x5ee01a817a8583 0x5d20bcc03502f1 0xd40bb4175806a) (w 0x33e01980ce82ef 0x57a069c03301a5 0x84059415f8046 0x4de04181368167)) (q (w 0x77a09ac0830269 0xcc06841df810a 0x1e7e29c879e81a3 0x160223cc45b08f1) (w 0xd40b8458184a6 0x1ec622a874a82e3 0x1a2a3c547000d 0x157402a40078a9e)))) (q (q (q (w 0x156e2ad80548a9f 0x1a202ac56100a9 0x15ac034455d8ad2 0x15862e1837480d3) (w 0xdd22b4c5bf06e9 0x175c2b943758b82 0x15a62eb85688ad7 0x164a2b8c5d90ae1)) (q (w 0x17642d845738bb2 0x15de2ea85768b27 0x151a2c2c5d50b09 0x173c2d945478baa) (w 0x153e2e7854e8b63 0x16d22aec5cf0ab9 0x172c03445b38b96 0x1e2d2800680d3))) (q (q (w 0x6a02ac5a500a9 0x1d400d403b8076 0x16962ed801a80eb 0x6a017c02f0035) (w 0xf400d40398072 0xfe01f801a807b 0x6a038c0710035 0x187400d407380e6)) (q (w 0x16fe30f801a8b6b 0x6a2e0c6430035 0x189c00d45c38c66 0x173e325801a8b97) (w 0x6a2eac6230035 0x18dc00d45d78c56 0x176e327801a8bb3 0x6a30ec6470035))))) (q (q (q (q (w 0x18ec00d461f8c5e 0x189e31f801a8c47 0x1f200dc6530035 0x4403e400f801e) (w 0x4e009807c8023 0x10a022c0310089 0x20402240438062 0x10e0408042808b)) (q (w 0x11a024c0270091 0x9c0254047804e 0x1f600e85a48097 0xe2017c5dd005d) (w 0x178c2da4039804e 0x16d62f285be8b4b 0x170a2dfc6090b81 0x17b42e545c18bf2))) (q (q (w 0x172e30885ce8b87 0x175a2e7c5e90ba9 0x17f42ec45d58be2 0x176630a85da8baf) (w 0x187a2edc60d0c39 0x180431145e58bea 0x181630286268c13 0x1d3200dc6190035)) (q (w 0xf4244461182b2 0x43c1c54615807e 0x22402546198722 0x10a403c84268097) (w 0x109e22a84668113 0x10a636d83850db1 0x116c3db461d8e6e 0xcd619a82f88c3f)))) (q (q (q (w 0x188e01f803b0755 0x1222313c48d08fd 0x7440a641818302 0x1040ca414d839e) (w 0xd1c1a082b8839f 0x18ae0f882128683 0x18be206840f0e09 0x18bc38784150e0d)) (q (w 0x1e141f982b88c5f 0xdac1cf4633886e 0x25418e87268c6f 0xf7c22b8459086a) (w 0xfa4285837f07c2 0x14ac1338265063b 0x18ee31285eb0cb2 0x15fc09a80f907c1))) (q (q (w 0x10d421b82d70aba 0x4d207cc36507d2 0xa941be463f8af6 0x1cc43d683f30c87) (w 0x116405880a9049a 0x142c10283d708ae 0x1c2d7464783d6 0x1e01b83250586)) (q (w 0x4d417b85b10afd 0x16c62bb8130864b 0x191a325c1eb0a15 0x190433a86ad02b6) (w 0x442df46478c0e 0x193e33b8013001e 0x194e04380830871 0x149c19685910585)))))))) (q (q (q (q (q (q (q (w 0x144a2c8c03704ca 0x76c39746778922 0x1ede11f83d683b7 0xf823ddc34905b5) (w 0x9341eb47b78f6e 0x1edc1f683eb0f5a 0x994293832d0a2e 0x1ede08f8653006e)) (q (w 0x1b1a3dec0ef0e5d 0x115428547bf88aa 0x1c3c1b5871b0f83 0x1edc1cf47c383d6) (w 0x14142958613073a 0x1154359815b08aa 0x1f0c31784550e26 0x1f161b5850a8f87))) (q (q (w 0x99415c47c783d6 0x1f2e12787c984ce 0x149c26b84b70972 0x11a410087cd8a56) (w 0x19d4356815b0e26 0x1f0c3e386070c82 0x151a3e1c62f03d6 0x90c09883e50512)) (q (w 0x14ac196811f04ca 0x7dc0fc839d073e 0xdac3df85ad0a16 0x17bc314865d0d82) (w 0x1f0e31787c30d86 0x11a439284b70e69 0x99422a84d70f8f 0x1c2c127824d04ce)))) (q (q (q (w 0x7ac100852b0a4e 0x19c431e86bf02b6 0x18bc3e186ab0c06 0x1f3e13182148f87) (w 0x1b323e8c3e906fd 0x3b439347d38456 0x187a3eac37306e2 0x55c10047d782de)) (q (w 0xd0c21a4157849a 0x5a439347d987d6 0xdc428547db82da 0x35c1d4445f88be) (w 0x8123eec3b701af 0xf8a2d5c46b0b56 0x92c11f852307ce 0x11a410084b10946))) (q (q (w 0x1f7e0f5845502b6 0x81404b829906e9 0x56c2ae850b08d6 0x190433a86f108aa) (w 0x99c13284d70fbe 0xddc1cb852b0a4e 0x56c2d5437583d6 0xecc0f584550fbf)) (q (w 0x15a43d6437586ea 0x12dc25c8287049e 0x11ac1008205012e 0x11540ad850b08d2) (w 0xdd420686070cea 0x25e0f58377072e 0xf5a1bac3b50a25 0x56c22a84690f9a))))) (q (q (q (q (w 0x25e04b87c28ad3 0x135c09882670a55 0x1f3620685ad09b2 0x5223f0c7370d45) (w 0xdcc2a38155033a 0x11540f5850b08be 0x13643b18179033b 0x1f8410685ad0f9a)) (q (w 0x18942f586590d12 0x25e04b86ad081a 0xa0c16241798d66 0x17ae20687128507) (w 0xf9c28283e10e25 0x814050838f0b56 0x4c42bb80d28d13 0x9fc097878501ca))) (q (q (w 0x28c0c881d7006a 0x1bd434e8041039e 0x1a241db83b30ca6 0x8041258205072e) (w 0x14141f0468982b6 0x2841c785ab07ce 0xc2439a47cd840a 0x1e2c3f0c46b0e4a)) (q (w 0x1f8e0ad84530b4e 0x99c132823f0d11 0x804295873704ba 0x5e42f5815b03d6) (w 0x151a04bc7c3012e 0x117c285817986e6 0x90c0ee85468bd7 0x7762f5850903f2)))) (q (q (q (w 0x77c11481cf0d19 0x11ac25b84b9054e 0x774002815308d2 0x4c403485a90b3e) (w 0x99c13286b709ae 0xe1429587370a4e 0x197431485ef06ee 0x1b1c20686a108aa)) (q (w 0x145a002c0970d82 0x1eb40e7819d0376 0x12dc34d86f30ab6 0x106420d83b70766) (w 0x11542b485ab08d2 0xf5c127824d0e36 0x1c3c361815b03d6 0x191430586790d5e))) (q (q (w 0x18ea002c7c3000a 0x1aa4356840d06ca 0xfa42a0409783d6 0xd9c1b48730833b) (w 0xfa41b287a683bb 0x17fc2b487008a83 0x1cd22b4c6390cda 0x15a404b45eb87d6)) (q (w 0xbfc05883248ad3 0x10dc0008067094a 0x142c1ef837d06fe 0xd941f4854101f2) (w 0x99c329852703d6 0x11aa000c52b04ca 0x814033c50506f2 0x7ac0ad8647064b)))))) (q (q (q (q (q (w 0x25c2b4800106f3 0x55e0f581568003 0x12961fa83f30e69 0x420683790df5) (w 0x1caa000c005012e 0xfbc32140978992 0x2a439887ad06f3 0x81422b84590162)) (q (w 0x7ac0ad850b02ae 0xd9433c860b0c8a 0x15a637e86af0e1e 0xc72000c0050002) (w 0x14ac07682650486 0xfa41b2840d07c2 0x17bc314865d0d82 0x1400086bd0d86))) (q (q (w 0x160ad83d68003 0x90e22a84d90f8d 0x114c2d384dd0fc1 0x12dc255431d82b6) (w 0xd1c274463b88aa 0x92c00246438976 0x1a2602081928c8f 0x1f0e009800f0079)) (q (w 0x80a093c12704fd 0x1f1e0f5824f0162 0x11a23f0c363073d 0x1f9e22a87e582b6) (w 0x1fa611d822b0d1d 0x11b23f5c4550e15 0x8ec34e47ed8546 0x1fc616b84348fdf)))) (q (q (q (w 0x15ec2be8517094a 0x1e842d880d08fe7 0xa6c1be45b1842a 0x2a41bf429b86ce) (w 0x129414d854706d2 0x145c09887250f5a 0x6fc0e3818e8537 0xa8c3c7837c838f)) (q (w 0x20404281948f1f 0xc401a81908feb 0x10c0ef818c8fef 0x9241a18347028a) (w 0x129409a80f30876 0x15ec2cc87ad0ef2 0xa6c28b87250aa6 0x14ac2098411038e))) (q (q (w 0x55c3e3875d0a52 0x7ac10280af0152 0x1fcc09a8632831b 0xb0c15183808537) (w 0x16bc2bb80cf0152 0x1e0a067c56d0262 0x7ac10243438782 0x150a2d7c15b015e)) (q (w 0x1c6a1b3c36706d2 0x1c6a319c71d0992 0x103c3f0478389a6 0x1d2622c87488fe7) (w 0x142c23581f705a5 0x12343c442d38e92 0x1b1c26486c88f13 0x1fc620887f08ff3))))) (q (q (q (q (w 0x1d823fdc32d0739 0x129c0d04761883a 0xb5c09a8438894f 0x1ffe0ab87348ffb) (w 0x10442be87fd0e49 0x1ff60ab87350e4a 0xe8e01b80330745 0x1ff613282670ff9)) (q (w 0x8400f805301c5 0x4d419f8438803f 0xe7a400c57d0e4a 0x1bb21b7c09306de) (w 0x10c42f948038082 0x195405f80e48863 0x201e00885c2900b 0x3ca404c34505b5))) (q (q (w 0x18fa079c11b0132 0x1fc421b851701fe 0x442ea40ff8ca6 0x46e32f800f0026) (w 0x1f3a31fc2290d6d 0xcb416d465f83e2 0x99439247cf85ae 0x14dc34f480b84ce)) (q (w 0x6360ad818c901b 0x203e04380830875 0x1cd2408c0a10619 0x14dc2be8651068e) (w 0xa6c21b8435026a 0x99c0ab87c70ebe 0xa6e329852b04ca 0x1ee21a3c1eb0619)))) (q (q (q (w 0x8123dcc1eb049e 0x24c186481382a2 0x98c39585b1042a 0x70c2528724902b) (w 0x70e12482470352 0x91e31682290c41 0x10e240bc7490a15 0x41221cc1350682)) (q (w 0xc1c2c34105849e 0x10ea40cc7350616 0x14dc09a87150682 0x202c2ae84a50afe) (w 0x55c3e3818d04ca 0x19d435686fb0b5e 0x104c20886070c82 0x19d43fe418d881a))) (q (q (w 0xfd41f986070c82 0xa6e295829b07d2 0x10e407f824f0405 0x133c2ae857f03d6) (w 0x14ac13282670a4e 0x18e433685ff01ff 0xfd41f685ea87eb 0x1c0c267880b02ae)) (q (w 0x19b431c86fb0a6e 0x14ac293829b0bfe 0xd041f584348537 0x133c3dc880b0e6a) (w 0x1bec29b81570e06 0x16bc2ff866d0c72 0x99413385270536 0x1e9c07c429b8a56))))))) (q (q (q (q (q (q (w 0x1ab4354836507d2 0x99414d86590c4a 0x40c6852b04ce 0x98c06b86d481f3) (w 0x3e607c856881af 0x203436d87dd0e19 0xa6e0ad8242831b 0x1a643ee88150da5)) (q (w 0x203c31786410d5a 0x104c206840903d6 0x4121fac40f0822 0x14dc0c6410583d6) (w 0x20441c7418d84c6 0x1ab434c83b70877 0xf9c20681eb0c5e 0x18aa1fac0f907ea))) (q (q (w 0x14dc37b44a582de 0x17ae29b86da8ad3 0x202c0ef80350325 0x18d20c9c7350b36) (w 0x1eee01b80310f76 0x28c2e2856b01a5 0x203c07380e507ee 0xfde04180510102)) (q (w 0x14dc39a86430e29 0x14941fb86411016 0x10341bb800104c6 0x1d7c20784110826) (w 0x19421fbc1570f72 0xa0c16e456b8a6e 0x1d54378804105b6 0xd043888131069a)))) (q (q (q (w 0x14dc38a84cb09a2 0x14a431786410cea 0x3e4000815707ee 0x1044209840d0812) (w 0xfd43dc875f081e 0x10e2141c40d0d5a 0x3fc2ae81050afe 0x133c295826504ce)) (q (w 0xe8c31e40ff8a4e 0xe8e29b870c820b 0xd0440588190869 0xd06329826504ce) (w 0x1eec082834d0c91 0x14ac26784cb0682 0x1ee43af81570a4e 0x115c238859087eb))) (q (q (w 0x7ac1b5850b073a 0x194c29582670a4e 0x10e629b871487ef 0x99c32887e30e41) (w 0x14dc3af852b04ca 0xb3c1fb83a3069a 0xe8e32987b902ae 0x1043e787d90325)) (q (w 0xfd421c83a30ad2 0x55c3af87b90ca6 0x14ac13285270002 0x18b43ee81048327) (w 0x194c07f41058c42 0x4143af815701ff 0x56c3db41058e6e 0xdac3af839d073e))))) (q (q (q (q (w 0x64c082818d0872 0xa0c29580f90002 0x142c146839c820b 0x636061854306da) (w 0xd40c9c15b0321 0x133c1a083a38062 0x1d7c0ab85270a56 0x1043e743418f72)) (q (w 0x1d4429b872087eb 0x10ac09583f50ad2 0x224293831b0f16 0x1f540a883d68113) (w 0xbf41ef83e3047e 0x202c39a83eb086a 0xd042b584390112 0x55c3af87b90ca6))) (q (q (w 0x17aa044c52b04ca 0x22439b880d0452 0x407c8283020a 0x1cdc12380fe85fb) (w 0x22417e81570ebe 0x3e41418001020a 0x1ad41c286b28113 0x4044853701ff)) (q (w 0x135c14d40898506 0x91e02082d8820b 0xa0e1f0830107c9 0x14dc38e83850e35) (w 0x202438e429b8002 0x1cd43aa8537058a 0x1914132880b0262 0x14a2162c6790c16)))) (q (q (q (w 0x1c6c22f82c5020a 0x1bcc02081570f72 0x19140f5846f069a 0x34a162c6790c16) (w 0x1043ca80e50146 0x15fc09b873901a7 0x4c42ae85770eaa 0x19140f582650a4a)) (q (w 0xbf63dc820d0cf2 0x191417e831d0a51 0x1ee40ab86790c16 0x106c20c82c50e32) (w 0xb16204870f082a 0x150c158829705b1 0x3040b38735075e 0x8541098725017e))) (q (q (w 0x1040ab87b90f42 0x19140f5834d0de6 0x1c6214bc6790c16 0x98c3958297094a) (w 0x106420d82c50daa 0xa5e204870f0c5e 0xb161a284b509d1 0xedc36a80d701e1)) (q (w 0xa5c34d862f0fba 0x224357829b0812 0x2260f5800101f2 0xab206bc2630e79) (w 0x1ffa078c29105c2 0xa3416140f98f72 0xa6e1b3850a852f 0xa9a161c36d0739)))))) (q (q (q (q (q (w 0xecc1c542e18b52 0xc06050839285fb 0x1b02161c2b30585 0xe14363431b881a) (w 0x14dc36486c30636 0x11d2000c0890002 0xdfa18dc45d02d2 0xda404980990386)) (q (w 0x24e0f882150b62 0x1d220e1c4d10a51 0x12ec10284690146 0xc7640587c902b6) (w 0x54428581470321 0x34c16d818d0736 0x3e409b834501ca 0x3e60f580410f72))) (q (q (w 0xdf20a3c4a108fd 0xd9439a829f07de 0x157439285c90842 0xa7e1b58714831b) (w 0x185c32881050e45 0x1ee40ab82670d0a 0x8a434f43418a4e 0x14ac13186db0682)) (q (w 0xd161fd843a8683 0xc721b3c1eb0786 0x1fd410280af0c72 0x7ac3ae815702b6) (w 0x149c26783670f72 0x1b3a18ec0010a56 0xe6e34a836d8452 0x2a43fb82d31015)))) (q (q (q (w 0x56c3fa820500ce 0x149c26783670736 0x7ac3ae852b0e6e 0xa9425d858686cf) (w 0x81439987ac87d7 0xfde0f581570f8e 0xd04000831d06cd 0xd0620a8714863b)) (q (w 0xd3414a854d0e41 0x77a1b3c3fb05fa 0x10ae0ca81910376 0xb4c2aa859b0086) (w 0x81405780670152 0x55c1b3870302b6 0x185c32882cf03d6 0xd9e20483410e1a))) (q (q (w 0xe3a21cc4c90a51 0x11c61e1845d87f6 0x28423882d10e01 0x11c60f5815b040a) (w 0x113e045808f089d 0x11640c8803507ed 0x1554285804308ae 0x81439a80af00ce)) (q (w 0x1f1c0ad83eb0fea 0x1d74167800108e2 0xc741b3815703d6 0x51c39040438002) (w 0xa7c1ce82b10576 0x51e29384c50dee 0x15ec2bb813701a5 0x1ee41fa85170262))))) (q (q (q (q (w 0x1b6c0a382290d3e 0x1cdc293826704ca 0x1a14328842f0a56 0x11641fb40d38dee) (w 0x1d3c1f7814788ae 0x1c5422e87030f1e 0x28434286170ca2 0xa7e0f5815b040a)) (q (w 0xec434f80af0e05 0x56c102829f077a 0x1bdc06983410e1a 0x147422840d383d6) (w 0xe5214fc08b011e 0xa4016860107f6 0xa7e14f844e805b 0x1a742bd857701f1))) (q (q (w 0x8a439285170262 0x1bd430e864d0d02 0x1cdc0f5875d085e 0x14ac1328267070a) (w 0x3e60008527099e 0x1fd218ec4150de1 0x1054389436782b6 0x19043e58004872b)) (q (w 0x113e151822087eb 0x132429482c507e9 0x10541b3831d072a 0x55c0f5875d083a) (w 0x70e13281c2858b 0x13b218ec7c70319 0x1c2a1cac087010a 0x814050838f0762)))) (q (q (q (w 0xfd60f583fb02b6 0x81403381470a15 0x18d4376815b07d6 0x161a0a3c1eb0eba) (w 0x93c39a84bb0542 0x1d7431c80050e4a 0xc741b3815703d6 0x10bc19787130836)) (q (w 0x70c0ab81eb0eba 0xc761fa83a306ce 0x1621f5c3f50e01 0x1f1c0c682d70656) (w 0x55c0f5875d085e 0xc74294826707d6 0xd9c0e183f5028e 0x8f43a240598746))) (q (q (w 0x36405d4147800a 0xec43cf845d0752 0x13240a38528831b 0xab202cc2c500b2) (w 0x4ec05d830f002e 0x112c223845d0716 0x51e1fd83b10f3e 0x34c000805901f1)) (q (w 0x1f0a021c0430002 0x1ab202cc4250846 0x63435140d3882a 0x1acc09d84c90e56) (w 0x3e629c83fb0896 0x1aca0c6c5b90695 0x1aa4162c3650f82 0x1aac1dc86ad01f2))))))))) (q (q (q (q (q (q (q (q (w 0x7ac07f840901a6 0x3e602180010d6a 0x1aa415182210d65 0x102406986ab028e) (w 0x14e407c86a701fe 0x10e02186b50002 0x1c7a069c22b0c39 0x3e629383850996)) (q (w 0x1c0207fc15b05a1 0x81405080af08ba 0x10a0a3c7ef02b6 0x117438140d381a6) (w 0x7ac10280a1015e 0xc760ad823b0d3e 0xc741dd83410e19 0xd0607f86d8863b))) (q (q (w 0x51a1f5c5cd0841 0x8ac1a0872b0992 0x3fc389414783d6 0x1db437c4341882a) (w 0xf141dd83410d2e 0x7ac18e814707a6 0xc7640b8724828f 0x14841c883f901e1)) (q (w 0x40a380d28683 0x25c35140d38086 0x34c35a822b0d66 0x69c0d040438086) (w 0x1cfc1c640d38282 0x63a0d0c505028f 0x166c0bdc17b03be 0x142c3a484590b16)))) (q (q (q (w 0x1f8c27383fb0342 0xd1c05080a303fe 0x98c13381eb0df6 0x28e126824f04ca) (w 0x2840ff81470e01 0xf8c28283e7068e 0x8fc26b832907ca 0xc2c1f141a18a4e)) (q (w 0x1f6c26f82ef095a 0xdc42a181510292 0x174c141850506e6 0x68440587c90ada) (w 0x99c27381eb0146 0x8fc126824f04ca 0x1c4a051c527047a 0x137a0a4c52709ae))) (q (q (w 0x174c29384e70fc6 0x93c29381050ada 0x524126826504ce 0x81405081468293) (w 0xf8c28283e702b6 0x150a0a3c32907ca 0xdcc1b880b31026 0x202c3e485710506)) (q (w 0x93c0f58149028e 0xe6c293823f049a 0x1142051c2630146 0xe3c084827f09ea) (w 0x14d41fd85230bf6 0x51e2ee861b0c72 0x92c0a3875d0145 0x4002825d03d6))))) (q (q (q (q (w 0x56c3e640a38086 0x19d400281eb047e 0xd12051c0a30cda 0x18ec3e4414783d6) (w 0x149437d87010832 0x5262ff86390cda 0x14127824d047a 0x28e00080a3028e)) (q (w 0xf820a3c09f0175 0x114c0bd415186ca 0x142c2c5859b08b2 0xe8c054806705a6) (w 0x7ac0ad875d040a 0x98c273824d02f7 0x11420d0c00504ca 0x68405141ff86b2))) (q (q (w 0xe4c38040a38086 0xe8c14a80a1020a 0x56c23682050fea 0x1d740ab82670a4e) (w 0xc02082c7b903d6 0x11b40a48205052a 0x7ac11e810502b6 0x41600287b902ae)) (q (w 0xe6c1e387e70d39 0x98c29184b1020a 0x7942b341058a6a 0x110c02b860104fe) (w 0x14d412e810507f6 0x98c273815702f6 0xdac3e0410584ca 0x5ee20c85268293)))) (q (q (q (w 0x405186470209 0xcdc3c840a38086 0x7ac3d141058756 0x8f620c878a8343) (w 0xee00880130075 0x85a11fc2a905f9 0x1c920e2c215038a 0xed41d3424d8246)) (q (w 0x11640f6850a8507 0x4400785da85a7 0x2bc1c042fd8cf6 0x96412d805e8603) (w 0xaf415f872684b3 0x5760ae820884b7 0x1cba104c3b1071d 0xe0215ec2a5053a))) (q (q (w 0x1e8429442bf88c6 0x10743ba434584d2 0x41c081853e868f 0x4ec1e880e8871b) (w 0x1d92013c029004e 0xac1c3439b84ce 0xa1417a40298052 0x98c0f8873c8057)) (q (w 0x1cdc20685be8747 0xf4e006800b0012 0x30439287490535 0x84c09f81210f42) (w 0x1cdc294877b042a 0x178c2ee801d040a 0x1754057826303e2 0xa4006800b0012)))))) (q (q (q (q (q (w 0x18341fd8406827f 0x2409f860907a6 0xb209fc00d0016 0x340058609078e) (w 0x8dc044402d8012 0x3401485d5005a 0x24a016c00b0012 0x1ddc1cd85290ef6)) (q (w 0x98c2f185dd003a 0x1e3c185846c8127 0x115c2fe83f70546 0x2fc0b3850b004e) (w 0x81410a821300ce 0x178c2ee801d02b6 0x24c306826303e2 0x17a401485d5005a))) (q (q (w 0x24005800d027e 0x9c11b85ec804f 0x17d42fc813f0bd2 0x9442a785a0804f) (w 0xe0408383070053 0x2bc2f1801d0f4e 0x9ac0628214805b 0x854090852a8127)) (q (w 0x135c28b410784d6 0x4fe0f4876c8243 0xfaa128c40b0a89 0xe7214dc52b0ef6) (w 0x120215bc41d056e 0x4bc3d5430b891e 0xd3e18f834e825f 0x7d60fa83690a15)))) (q (q (q (w 0x45e08b81190a55 0x14aa1b4c4b30bb1 0x10541cf43d3882a 0xfd6269852887c7) (w 0x56c18685070e9d 0xf8e1b583e287ef 0x144a203c76b0b95 0x6c4016440b879e)) (q (w 0x141c28481eb08d2 0x170c0ad8205040e 0x2c00480af044e 0x1702016c027001a) (w 0x34005800903d6 0x108622a85d8883b 0x142c004800b001a 0x77c07f85d88887))) (q (q (w 0x1040e781910376 0x156c2cd85a9054e 0x11ac18482870e6a 0x2ac221850508d2) (w 0x178c00e841d040a 0x89c2e1815b005a 0x340058009004e 0xb620a8384803b)) (q (w 0x89c2e181570b81 0x9c006800b0012 0xc8c1a54009803a 0x2410f85f08017) (w 0x8a42f44009804e 0xfda004c0270012 0xf3c33b400d815e 0x9e24b840a803b))))) (q (q (q (q (w 0x2ae0aa81ed0409 0x38c0808115026d 0x154c2bd804501ce 0xe043d4829d0e62) (w 0xbc03e82cf085e 0x7b40f780af06c6 0x118c2634045830e 0xd8c0228381040a)) (q (w 0x182405783b90c0a 0x1161e885cf0786 0x12142df841501f1 0x3e6004803d007e) (w 0x11a42a381b10ab5 0x81c28381ef071a 0x56c055829d040a 0xe0418383630702))) (q (q (w 0x2bc02285c306fe 0x173c01785a500fa 0xf0c304836307a2 0x1cba022c3b90c0a) (w 0x4560ac80ab82a6 0xbac1ad80f90035 0xee4302803f0072 0xc7c1d040f98012)) (q (w 0x16f42a3834b0186 0x2a09bc0550ab6 0x62c2a384eb0b76 0x40407080e70186) (w 0x30c397400b826e 0x62c07380e30202 0x5640a9800b09de 0x1314244400b88d2)))) (q (q (q (w 0xf401f84eb01c7 0x1084005403d8012 0x1f4217801b06d2 0xa941b1802f0b4a) (w 0x382005c37b053a 0x150c39a80c30202 0xe7c09780e08203 0xe7c08c80e0825f)) (q (w 0x137423a40e1818e 0x54c080872502da 0x169403e874d0c22 0x384229875b005e) (w 0x5b40e384748203 0x30c29a812e8233 0xf9c017807d0a86 0x4de29a84fe825f))) (q (q (w 0xc6c0c784c503ae 0x464392812f02d2 0x38408084b108ca 0x12342e584530eb6) (w 0xdec07c82e50016 0xd8c01785a5059e 0xee430283d10b9e 0xf0c304829d054a)) (q (w 0x63c0d687348017 0xe7a070c7db0e4a 0x38407cc0c7083e 0xbc2d2807d08ca) (w 0x29414e82a506c6 0x184405540e1815a 0x114c3ad80e10e9a 0xd8c01785a500fa))))))) (q (q (q (q (q (q (w 0x2b4052829d054a 0x38625c85d88157 0x4061ad848d05d5 0x11a422c81db0079) (w 0x1f42d2802f022a 0xe4080801b06d2 0x182414e82a5007e 0x2aa01ec0090786)) (q (w 0xf42e584530232 0xdfc05280ad022a 0xbc2d2807d0016 0x18141e885cf06c6) (w 0x182414e82a50772 0x3842ad400b8786 0x11ac23684590a8e 0xbc2d2807d022a))) (q (q (w 0x2ae1f785be807b 0x38629a83690035 0x96417c83550631 0x1d42da80e10a46) (w 0x119c00484b107ce 0x2b4055803d08ae 0x2c1c0850f014a 0x182402285d506c6)) (q (w 0x18141e885cf0786 0x94c291400b8772 0xf422b846701c2 0xe0417d80a5015a) (w 0xa543cc82af062a 0xd8c1e885cf0016 0xee430283c30c12 0x170a005c0450baa)))) (q (q (q (w 0xba4175800b0936 0xa5415185d706b6 0x2e004803f0072 0x92401ec14502ed) (w 0x2ae190824c808b 0x1cda070c1e90401 0x159c2ed8101881a 0x46600485b50a46)) (q (w 0x44405c87b10c11 0x4642fd85d90a32 0x16d42e080f503e2 0x9f400485bf00e2) (w 0x179429b825303ca 0x42c09e40f5843e 0x1cc2b385570217 0x3d429b825300e2))) (q (q (w 0x2410f82310b6a 0x466084827e8223 0x17ec0b082730416 0x1cc2da81110a46) (w 0x3d429b825300e2 0x446004821f045e 0x18241b2800b06f9 0xf9c13f813d07f6)) (q (w 0x16c260852304e6 0x16fc118821f0222 0x1c4039853701ea 0x149a005c00904a6) (w 0x1854203405b882a 0x179427285c104c6 0x6c0398075043e 0xab2005c0090016))))) (q (q (q (q (w 0x2402f40f5862a 0x446004825680bf 0x1e72097c0090bf5 0x242b341698012) (w 0x62e004840482db 0xfa0c7c0090c29 0x24311403f8012 0x1d60048074835b)) (q (w 0x1ca038c00900e1 0x243e140738012 0xee004803a838f 0x173a004c00900b1) (w 0x195c0088013001e 0xd6c29e845080b3 0x14dc0f3850283b7 0x3c00985e4840f))) (q (q (w 0x1202126c6630022 0x111a12bc48f02fa 0x2212cc35b0786 0x11fc1d3848509c6) (w 0x7843cb40098032 0x4ac21e8423049a 0xff43a8834d00be 0xb9c00483130f32)) (q (w 0x123416383b906b6 0x138c3c441e18cc6 0xd340958423049a 0x72c27e42738ea2) (w 0xcea0e5c4e3090e 0xeb213ec4e10846 0x9342128449024a 0xa4c18a81cb04fa)))) (q (q (q (w 0x7840048273055e 0x198c16383b905ce 0x5e2004c35b091a 0xcb42e8412586e2) (w 0x1fcc1b1811f073a 0x2f20bcc1c9081e 0x2f608782ab002e 0xe3a0e5c4b30951)) (q (w 0x12c427e40b7816e 0x32c107881683c3 0x9f630d85e104e7 0x88c3d180af0f25) (w 0x195c337866b0546 0x10b41de83b10772 0x22c226806b00de 0x15c291824b011e))) (q (q (w 0x30c0674223853e 0x47c392874904fa 0x149c29584d1099e 0x1fc2f08453051a) (w 0xd8c1ce839f0c36 0x1ac1cb842c819f 0x22c02b844d00de 0xa8c048408f811e)) (q (w 0xec41dc866f0cd6 0x12c414f808f0ce6 0x13a2047c5390446 0x1fea048c321065e) (w 0x9a42944223865e 0x2fc074427d89a2 0x47c1cf40e98142 0x9b2149c52b051b)))))) (q (q (q (q (q (w 0x2ea14ec61b00fe 0x14542c0429f802e 0xaae2298466854f 0x94c02b82770a45) (w 0x25c3414277854e 0x87c34386630cce 0x94c13b827f0a6e 0x196a045c08d0116)) (q (w 0x198c0f482370876 0x22c08d80570452 0x15e037806d00d6 0x84c134826b1001) (w 0x15bc2b8873102ce 0x814081836f0166 0x198c0ad81e901c2 0x178411b82290cb6))) (q (q (w 0x22c08d861b00fe 0x37c037806d00d6 0xf2c33582c306ee 0x15c1db8673081e) (w 0x5e202bc08f0cf6 0x142c2298455019e 0x186c03f87770a4e 0x1b4035808b0236)) (q (w 0x23c33d840f00de 0x7ac14e408d86c6 0x234107811f0392 0x1f843bb85270ec2) (w 0x23c33d840f06c6 0x1b4035808b0236 0x198a046c66f00de 0x1c92059c1e90452)))) (q (q (q (w 0x34409a81c50f0a 0x142c3a485750afa 0x81405880a900ce 0x1e6c11b865b02b6) (w 0x1fc2f082290cc6 0x37c047867b0c36 0x15c04680b30cde 0x1b4035808b0236)) (q (w 0x1cdc3da405780de 0x19e047867b0822 0x1de43b180f30089 0x10343d087250262) (w 0x1cdc39582150c56 0x1fc113866304c6 0xe6c0f581870c36 0x1ac045811b0f72))) (q (q (w 0x15c32b806f00da 0x23c33d866700ce 0x3cc0698248808b 0xa1c3bc857308d6) (w 0x1e8426987af0e4a 0x1cac10a862b081a 0x186c03f82630e6e 0x15c32b87b90736)) (q (w 0x142c047867b00ce 0x46c0f5804508a6 0x1bc036806b0116 0x199a022c7b50cce) (w 0x46c04780450112 0x1bc036806b0116 0x15e0f48216808b 0x2ea033c4110f15))))) (q (q (q (q (w 0x98c3154015802a 0x1b600881c680d7 0x3c0098011031d 0x4c2e5406f808a) (w 0x1fe0228011001e 0x2aa045c3b108b9 0x138c12b408d810e 0x2ae22d817e811f)) (q (w 0x72a003c289000d 0x7ec02140b388aa 0xde01b825a819f 0x28a011c0230229) (w 0x12e40ae40a3830e 0x2260fd808881a3 0x28a021c1870085 0x11403640a383f6))) (q (q (w 0x34e06d83a880db 0xea06dc1d100d9 0x1a9201dc045001e 0x7c435b40e182b6) (w 0xca42e841158d72 0x14ac29383df0392 0x5761dd83a6826b 0x1ae20bcc2b10155)) (q (w 0x7c410c417f8002 0x44429141c584c6 0x13e40f2835902da 0x140a0e3c04509f6) (w 0x12543ac41cb8936 0xfe41fe805e83a3 0xf0c1564217808a 0x37210cc38f0726)))) (q (q (q (w 0x96e1d48257813e 0x9a60228013100d 0x12202fc04500bd 0x1140234049808a) (w 0x4460228110808f 0x5a2097c045025d 0x1140b64169808a 0x62e022818a82db)) (q (w 0x3a009c0450025 0x114008400f808a 0x11617782b88023 0x1c2a0bdc4cf02f5) (w 0x2d402f42778966 0xa1e1b287d0816b 0x81a144c3630741 0x13640904207891e))) (q (q (w 0x64602081908243 0x174084835f0891 0xb641a782dc853b 0x3c0088604854f) (w 0x16142ad42af8026 0x1384271803a8587 0x1144211835e85b3 0xe4430c80ba85cb)) (q (w 0x3ae07587bc8177 0x114205bc3b7016d 0x7fa173c30f0626 0x98439241ff8a7a) (w 0x115423542e984be 0x1b841b186de85d7 0x1c0c1b1870c85f3 0xc4e22d84748613)))))))) (q (q (q (q (q (q (q (w 0x1baa18dc53709fd 0x6b2191c6e90442 0x1ae2194c013001e 0x1514348432d81c2) (w 0x179a17cc2f90dc2 0x79418d401f803e 0x1c8426987228677 0x132c264871e8697)) (q (w 0x134c395434b8696 0xd5613186d8869f 0x4521b4c2630d9d 0x98c39d41158ac6) (w 0xeac04f81ac86df 0x9fc118810a835b 0x10241a585268217 0xe3610186c886f7))) (q (q (w 0xe7637387370dad 0x132c36d87370dd5 0xe1437543cb873a 0x14ac21482630dd2) (w 0xbe617c86ca87ef 0x1be0378181031d 0x4620afc2c302bd 0xaec2ac410d821a)) (q (w 0x6060f8836e8233 0x1b1a0c7c3cb0a4d 0x1b22161c6e9019e 0xb321b7c6eb019e) (w 0x10241fb42cd866e 0x1af40ad86a88797 0x101e3be8488880b 0x1b1c380800d0d39)))) (q (q (q (w 0x1b3a205c6f50d66 0x9fa0b7c6a902de 0x16640ef441d888a 0xd2c29444218a2e) (w 0x1b9c26986e88853 0x10ee0f4850a885b 0x10f61ad83b9088d 0xcac1cc828b0581)) (q (w 0xae193802a8517 0xc620cac1530329 0x437242c186ae 0xc7e18f84728633) (w 0x152a134c00f04d1 0xcae1c1837d0162 0x20433882bb05b5 0x7ac3614383810e))) (q (q (w 0xc9428543998dca 0xbf600982fc864b 0x95626082550a45 0x49a221c3630d9d) (w 0x92c2914127825a 0x112609c844c888b 0x84623b82110a15 0xe0e33e83830cd1)) (q (w 0x1b7a231c4d30e01 0x5c06e436986d2 0x11c6151842688db 0x142a23ac4b30d8d) (w 0x3436e4477822a 0x122639586d4890f 0xcce281833306b9 0x1b2434f876d0d69))))) (q (q (q (q (w 0x129628f850a86bb 0x5ce26a81730625 0xaa05ec3890179 0x14dc12a402b85fe) (w 0xbfe260833a84ab 0x10a0e3c53d038d 0x43c14e404383f6 0x2160428420821f)) (q (w 0x222121c4d70485 0x2c41bf429d885e 0xcee1ab87808627 0x3c00980110bad) (w 0x140418884fa86af 0xe2611c80008623 0x1b6a099c133086d 0x1b22210c6d90966))) (q (q (w 0x1a0415c447588ea 0x1b4215cc6130c9a 0x36c23f44438886 0x132438040db890a) (w 0x12d607f86a6895b 0x1af4363844f0d75 0x12b438144bb8d92 0x1ad400686f6895b)) (q (w 0xce423f44cb8d3e 0x141411a44cf866e 0x120a11ac1190576 0x12cc27442bb82fa) (w 0xc1c18284348907 0x10d622786ee860f 0x50a15dc4950575 0x168c10944d188aa)))) (q (q (q (w 0x3c00885d889bf 0x132405944e58026 0x96629a82588167 0x1c12128c36b04a1) (w 0x142a275c36506c6 0x7a43a5446188c2 0x4ce1f6813289db 0xeaa1f6c3c50ee5)) (q (w 0x27c00b8747059a 0xab204fc3910176 0x3741c780170806 0x1e44141401784ae) (w 0xed400b80790256 0x2ec08287468177 0x5a04fc3b5013e 0x5e1d583a70256))) (q (q (w 0x2ee36a840d0da5 0x1be206ec4eb0b19 0x1ec206ec0dd09d6 0x35416c410583e2) (w 0xeaa141c3430f12 0xb3626780db0256 0xb661d2812b01b5 0xd0e09780b90115)) (q (w 0xca2275c3b90efd 0x102439b43298022 0x1c94139824c89df 0xf8c08f81c9044e) (w 0xbc3b083d30a4e 0x4c00785a500fa 0x16fc20a836b0022 0xbe0088013001e)))))) (q (q (q (q (q (w 0x1f60f3849b0b11 0x47e1ad849b05d9 0x1fc08f878d0035 0xee41d6840903a2) (w 0xfc01c803b00da 0x6e0088013001e 0xe60178329055d 0xd94180822f0235)) (q (w 0xec402c86090546 0x440078039077a 0x193c00d83570026 0x170200dc02f055e) (w 0x1034113824d0e6e 0xbf40098011001e 0x4400785bf0036 0x28c1fa401b8026))) (q (q (w 0x44005811b09ca 0x6c134800f0026 0x44009800f0b82 0xe6183837c805f) (w 0xbc03f803f00dd 0x131400780130022 0x14a405185c0805f 0x4c008800b0236)) (q (w 0xbc00d8269001e 0x40c0d880288017 0x1b62007c2050402 0xa8c3494011889e) (w 0xa618a838a8027 0x14aa017c05b0da1 0x18b201dc5270392 0xfe019803500ae)))) (q (q (q (w 0x1b4202bc0b900bd 0x1be202cc6e103e2 0x1a5c35586ef001a 0x112c1ad83d480df) (w 0x1384005407f889a 0x105439b40a389c6 0x1d4039800a8207 0xb1c1ec407180e2)) (q (w 0x36a039c3af0752 0x132434e4075899e 0xeac16c83a681b7 0xb2408dc3a70846) (w 0x6c629e8448823f 0x72626e82650a51 0x5de229845902ed 0x936266831f09d1))) (q (q (w 0x94c134c5390a45 0xabe1fd858284e7 0x1142009c0130d29 0xaa17ec13b07a2) (w 0x16542d980690836 0x1b3a015c327033e 0x1adc35187e90eda 0x1b7c00686908603)) (q (w 0x7ac350431583d6 0x151434e431f8d4a 0xca622a83278db2 0x11dc06e83578fd6) (w 0xefc31780dd0456 0x8cc29780270a26 0x1b7c24386a4804f 0x13443e943ad8d72))))) (q (q (q (q (w 0x1a8c00686ce877f 0x1bc35f43d18d6e 0xefc06b83d080df 0x102c1d6822b022a) (w 0x9c06e823300de 0x1a4c18a87c080df 0x102c037868d0d16 0x8e411980dd004e)) (q (w 0x1b041b286bc80df 0xeb61f4837c862b 0x1b0434c813f0df5 0x67435343bf8d5a) (w 0x67435d43d18d5e 0xf4409f819d8d86 0x1a6c00983ac87a3 0x1cb21d6c3bf07a2))) (q (q (w 0x18ac262846302ca 0x1bf436f840d0a5a 0xc041df83ad06d2 0x1bfa1d6c22b022a) (w 0x1424262846309be 0x8ac18083690a5a 0x14241b286fd081a 0x1a643b686fa8603)) (q (w 0x142418a83010d5a 0xeec0138239075a 0x9e297851300de 0x1b8c36981810e21) (w 0x8cc013406f8d5a 0xdac26840278476 0x1a640a4869c8303 0xcca06bc11501ae)))) (q (q (q (w 0xe4c0c5840303ca 0x81414a84b10142 0x56c0c5c46b08d2 0x45406b86ab0603) (w 0x35c070818a81af 0xc0435140d7822a 0x8ac08a83c901ae 0x9c1da83cd078a)) (q (w 0xd5a06bc52f0a26 0x18bc11580d70a0a 0x9c1da83cd078a 0x1a3206bc52f0a26) (w 0x1b0435f86b70b6e 0x18bc1e6822b01ae 0x144c01383b5078a 0x9e11c82330a5e))) (q (q (w 0x9c24581e90949 0x1a6411a871081af 0x3861b586f10d5a 0x1aac38487d70e15) (w 0x125c245849901c2 0xdac36940e1804e 0x7ec04f80e10da2 0x8ec01384970916)) (q (w 0x1b4c08c871081c3 0x14141b586f10d5a 0x122c119809e8233 0x27e11d8027092e) (w 0x46404f82330d7d 0x125c245849901c2 0x95c1c8409f804e 0xe9c1d580170256))))))) (q (q (q (q (q (w 0x27e115809e802f 0x38634a83650d31 0x46635683650d51 0x4ae37883650dd9) (w 0x62e38883650dfd 0x46411d819101c1 0x8ac0b784970256 0x9c24c848b0316)) (q (w 0x8cc20240e1813e 0x9c04f849901c2 0x122c24c806e813f 0x27c1b2822b004e) (w 0x27e0f1831a80df 0x114c08a806f0a15 0x1b1406b86d681c3 0x1bc013848b01c2))) (q (q (w 0x112013c22b0466 0xb94225404585e2 0x18cc24486e480df 0x3863c1871881af) (w 0x1d8208cc4550875 0x8ec34f412b86c6 0x824084806e82df 0x364038406f87fa)) (q (w 0x3661fd825880e3 0xe9a0c5c4530499 0x8d61af83310846 0x46e16383b90235) (w 0x93628285090649 0x9660f780a90409 0x45e2098117086d 0xb9620483a5080d)))) (q (q (q (w 0x49c13f81d30035 0x5a40d881390672 0x1f428184c1025e 0x6e0f3835b0936) (w 0x5a625e81590fd9 0xc060aa824d05a5 0x1ba418ac0ff0d49 0x1ae401386eb0472)) (q (w 0x14c400e431b8466 0xc9626d8768803b 0xe9a199c1e9020d 0x2a1abc3b10596) (w 0xa4a138c26f04e2 0x35403a4293883e 0x118203ac3ab074e 0xfe429040d583e6))) (q (q (w 0x108c212800a83e7 0xd461a8800a86bf 0x14f40f3835b0395 0x34e21280d28397) (w 0xdac20b80c7073d 0x1a6405786fa873f 0x11b41568390874b 0x5741d5842504ae)) (q (w 0xfec1c543918776 0x9e429143ad8776 0x2f407880f505ce 0xdd411d83ad0522) (w 0xeec1a040bd8776 0x6b205ec375017a 0x127a00ac29f002a 0xdd4116821b05ca))))) (q (q (q (q (w 0x2f40ae83bb0756 0xe4412b81f281e3 0x5741d5842501e2 0x14ec11d83bb017a) (w 0x3c606483e2817b 0xb0a0aec23b0995 0x574264834b0926 0xd2c248849303f6)) (q (w 0xfbc2ad415d895a 0x2942a3837d015a 0x5a41c0845708b2 0x1bd434e82a30a16) (w 0x184c34087130d66 0x8ec3e087230c9a 0x12b41a584910926 0x7c411286d882d3))) (q (q (w 0x1acc00687f90636 0xd2c24886f50926 0x132411286da835b 0x5743fc831b03e2) (w 0x6b434e415d82d2 0x12b40b4823b02ba 0x1c54264871282bb 0x8cc3ef87f882d3)) (q (w 0x132435a870d076a 0x1424282834b0926 0x5a41b284ad06d6 0x124c11982c2835b) (w 0x6b61a581ad03e7 0x1b6c38684150a89 0xfda0fdc22b017a 0x7ec319840d0456)))) (q (q (q (w 0x6b40ae81690922 0x7cc1a5415d8696 0x5ba0aec15d0992 0x57611d815d01b6) (w 0x18bc385836b064d 0x8ec0b483ed06ea 0x6b60ae85330456 0x12b20f9c415064d)) (q (w 0x1acc06d81ad027e 0x8e411d87f90db2 0x36e26482330456 0x5760ae853306e9) (w 0x8ec0f8823306b9 0x12b411586db0dd6 0x57611c80db02ba 0x1b6c0ae80f10e19))) (q (w 0x36c0b781690456 0x31c061872681b7 0x1b0402186e28187 0x7dc28540438d5a) (w 0xc788b2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123157383282747),(2,32989308690473),(3,30830375736082308503060484),(4,72846304040971588737613878),(5,13825851550),(6,382846104058011673),(7,269893900294846608703093866500),(8,819717260293251126),(9,954873082366435352),(10,65289927250953363277414549),(11,65289927318518355623067800),(13,9445818456958035263657),(14,136904701649097),(15,1245189),(17,188186834760201105790816354310),(19,2040049),(20,1067474072463122637),(21,15786103801519406409080031750452805638),(22,62129588363351),(23,963870383198134326),(27,2089303612203088261587729672962052),(28,3579091739247865643085),(29,770095),(30,10847144907794861588519),(31,12214247431),(33,131953476304986),(34,17780270328602092265278209970992627716),(35,11275534473),(36,13423018121),(37,13423149193),(41,1677910021),(42,15089778950057228369924),(43,959378882964062357),(44,117659958689843),(45,7382720599),(47,13691617436),(51,6913007695),(52,14942214005766452543494),(53,3959873574),(54,113261375971486),(55,5192891137763731926216213077229725),(56,968380584794800279),(57,614088083216772623535688581270),(58,8560329700476840362137),(62,1085498367181136041),(63,42540326499454122751438858546780045464),(66,33852800861986789043453958),(68,123156577083445),(69,123709488275604),(70,14462675240287337824262),(71,132506654728361),(72,62129655504975),(73,30239925461017),(75,62129588101175),(79,1085498367919390895),(81,132507192058014),(83,50583239729172),(85,7181492294),(89,7584178250),(90,959378882359926933),(91,990910129817165977),(93,123157516902454),(94,9187559536327413899464),(97,14456936645532034035208933836733857796),(99,5503410211),(103,131952670105653),(104,7181082669),(105,1013428677844066463),(106,58829375463459),(107,131956429209696),(108,1085491220154327241),(109,16712073327),(110,14363033683),(112,126458870489184),(113,127006881923183),(116,7969714099904672096277),(117,15121510078609214046209153087049875460),(120,50033617985561),(121,1270064574820999191),(122,130305551278274),(124,47834258989081),(127,62129588052009),(128,53332421337143),(129,50033618018359),(130,481935193612443703),(131,3691397151),(133,633893008114329787857198514334),(134,1153025970023932053),(135,594279229125663114352330514581),(136,1671357),(138,12215287859),(139,6510313503),(140,58829375463477),(141,1044962122244219081),(143,8560329705424709935299),(144,14352066847730554765318),(146,14647124667723489001476),(147,1153044112771252383),(148,1153024870512320663),(149,5839167567),(151,16175177884),(152,14610172612439680614406),(153,436900847008587801),(154,18611342128974990463307539328226426886),(155,8892402629996791333040),(158,1008894837821505688),(159,382836208453361689),(161,53881573171255),(163,810733705035440277),(164,58829979705394),(166,131403384914083),(168,423388948615307290),(171,32439150157865),(175,1541591888941272553707278082113540),(176,94569275629730),(177,98967590600869),(180,16107036762),(182,15101305004),(184,2089281327771555914135819929124868),(185,58830784749615),(186,10846928735012546469922),(187,1324112719359836199),(188,13355540583),(189,7584047183),(191,123157383282740),(192,481935193746661431),(193,1044962120432017571),(197,62129655570511),(198,14315105791298295660616),(199,131956831862878),(200,328785315336847385),(201,29139809910792),(202,26391030816776),(206,67707225406746684014870580),(208,382838957635182617),(216,8892344075504718577821),(222,30239925608495),(225,7583785007),(226,32439284318230),(227,1085498367919587553),(228,6912696367),(229,1085497267669508265),(231,328789163828871193),(232,1040449724912836774),(237,8892344074404938457248),(238,14351949740946371952644),(239,1369155862660497452),(240,8892402627796626964589),(249,6715299448253860995154),(250,53881774465043),(255,8892344074404938490016),(259,1085497268072218793),(260,1013430876867567764),(264,3800470677032324751383),(267,123709890928812),(268,8302025742198999892116),(272,7584178244),(273,61028734484559),(282,72543851184606650820034760),(286,6912958543),(287,990910129817362633),(289,2251612398473254804894584372510724),(291,328801260268757017),(294,46734814650404),(296,436899197472923673),(298,16175038637),(299,819742003801809045),(300,46732801245203),(301,67103352950425747769720981),(308,129757473374396),(310,193137688850243785514731831302),(312,13825990839),(313,129757473374389),(315,117655328366678),(318,7583752239),(321,1085494518219350169),(323,53332421550100),(324,47834460635158),(325,1468225710895726663),(326,423386199232077855),(329,5839142943),(331,12027736557651680100423),(333,237711691546853571082783424518),(334,92365486776373),(335,878300893853974677),(339,101553901350688712183808008),(341,7248601156),(342,112163609419970),(343,1085497267669606588),(347,47834259382345),(348,32039412254162035220398108),(349,8781690621113876734121),(350,1724175665335251888982071854546948),(351,445903097857089556),(352,72846488485888830205403332),(353,131953476305002),(354,756654770881970216),(358,8560329704325198307526),(360,7584178212),(361,5503361059),(362,414377899526103065),(363,663631),(364,8560329704325131124887),(368,14647093138680357363778),(371,9445746394416463519904),(372,118477608298068373619736582),(373,7181205540),(380,7896161326734450081850),(382,9445746396615688134809),(383,132507124760749),(384,5704687651),(385,817073675336435017756311044138),(387,53332622811205),(388,1080981572541087827),(389,1085498367583527078),(390,29140413915156),(392,633898146676441619514552549552),(393,414377900465627165),(394,756666866986336309),(396,123157383282784),(397,2039866),(398,1663350721258835474842090330963972),(399,98967321206824),(401,16106684474),(402,56631426146377),(403,6715299448254062321746),(404,6715299444405771624530),(405,15287846144530282596244116079808397316),(406,98967321264165),(409,3691421727),(410,14966939842),(413,9445818460806594502832),(417,8892398120349178962101),(418,3691397167),(419,7584014415),(421,16108011631),(422,1040453574143418569),(423,58830784782391),(424,1085482422651699358),(426,100062672183355),(427,8523409194030192042191),(431,123710025162926),(432,1080987069898653896),(435,3557105681),(436,116560447045695),(438,116558500888630),(439,131953476305008),(444,50033483989069),(445,16108011743),(449,126458200129553),(450,7584178270),(451,12148048020),(452,136904231518267),(454,8855247864890189561876),(458,7584202769),(460,123157382692915),(461,6510043167),(462,126456051843166),(463,50033617788953),(465,47832715681817),(466,954846689926488085),(485,16107954358),(489,6107619390),(491,32989308690468),(497,6107619350),(501,1947346557762028715567063146561542),(506,7181492286),(507,16107618398),(514,954862088324022309),(526,77379554485579865845629104),(528,131953610039350),(531,7248633924),(532,16108011582),(533,11216124824165680447496),(534,15435948090),(536,12214247429),(537,1474565),(538,7896107245602750513237),(540,7584178238),(541,53881573138485),(542,77380144799411771899830473),(545,963886880704323638),(546,140753327849533),(551,62129588314185),(558,123709555384468),(559,58829979541554),(568,59380809244745),(570,131953475821620),(571,100067638526034),(572,58830784872486),(577,62129789821008),(594,15435710514),(595,90069069184355891866329122),(598,131955623321684),(599,34088551882774),(602,7379454296350807097397),(605,1080980472224710708),(609,16108069021),(611,53881908928562),(616,58829375496247),(623,8781695141197050732594),(629,8523409194030191943830),(630,441402796966076469),(631,14965760055),(648,103907406004260),(651,14351918195407746891782),(655,1884259),(672,436899197338689561),(673,14499438098204019703812),(675,14647012050793696116740),(676,7181344845),(680,32988905938964),(685,14610163604140780027908),(687,14942204997467551956996),(688,123313754401981196552126482),(690,423386199232225359),(694,15089787958356128956422),(697,3219755),(700,32989308706842),(711,495452590436704297),(713,3219787),(715,15905603652),(723,59380540547113),(725,7969952760442783154212),(726,7382769755),(727,382838407476617241),(728,151099661696032835897648551077282467414022),(739,495452590436966473),(751,53332152901687),(775,1884165),(783,7181492262),(787,1085498367583789254),(789,34088820334630),(795,51683154124822),(799,98966314598452),(805,53881573171253),(807,113261375897690),(809,6510329873),(815,3959873558),(831,7181492318),(836,328789163828887577),(914,14462598659850004201478),(916,116555816738900),(917,7382458423),(920,14351864145614343290884),(923,6308716599),(925,463904850171019305),(926,391847256133091353),(928,60480320782378),(929,9445746380121671336093),(930,62129789820970),(932,1769969080590188548),(933,53882177364018),(935,53881774612516),(936,1040449725718405270),(937,6107602949),(938,3252551),(939,51683154124870),(945,3252519),(947,1085495069049020623),(949,7584145470),(951,1826878),(952,6510305342),(953,136904768757976),(956,3219739),(957,647230),(963,58829979639870),(964,1085498367583903945),(967,50583239729188),(968,1035941177416278213),(973,6510010399),(975,123709958062237),(978,963886874597425235),(979,414377900465627161),(982,14315015698961427202052),(985,122060220710935),(988,32439150026777),(991,12080406580),(992,7181320242),(994,53882177380402),(996,1582216135013560243774555336785924),(1003,58830784749609),(1004,436900847008981065),(1008,51682885672982),(1010,59380205002793),(1013,14362107990),(1014,59379332751396),(1016,6510313551),(1018,2751758353),(1020,131953475838004),(1025,7822320253360564019209),(1026,684630158635835400),(1029,14462598669197799194630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2174354,get4 s2174354 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2174354 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x19520aec3c303b5 0x20404180e70462 0x13141ca40e78142 0x32606480e482df) (w 0x1972073c0e7070d 0x1fd2073c0e706ce 0xb72073c0e7029e 0x6b604080870546)) (q (w 0x76e07382270cb1 0x3220fdc40f0ca5 0x76c33080810106 0x6c25f81108193) (w 0xd3c15c401b8396 0x184028804d009e 0x76c330806500c6 0x1f432c404d8cca))) (q (q (w 0x2fc275404f81ce 0x32407284090ce2 0x131411b86550a4e 0x19f40408083009e) (w 0x13e0738659009a 0x13433e84950901 0x1a140b780e70cb2 0x744338404f809e)) (q (w 0x19f4027867903f6 0x1360738659009a 0xe9c1db8805075d 0x6b416d866d0562) (w 0x19a40408083010e 0x194c2048671009a 0x38c1ca404f83f6 0xac4242848f0d0a)))) (q (q (q (w 0x204043838305b6 0x19a41cb80e70cb2 0x8dc32a4051809a 0xec41d580bf01ca) (w 0x196404181ad0cda 0x19c4027867901ce 0x20416d82b100a2 0x1360268669010e)) (q (w 0x1992027c3f903fd 0x5940ed866100d6 0xcc4280404d809a 0x9c38b40518622) (w 0x83c18e40618e2a 0x32c095852b0076 0x1d2031c04d0fc2 0x19624a82c70782))) (q (q (w 0xd401981c50c61 0xcc10f862c8067 0xb1c1dc82ec8067 0x89c0c9862480eb) (w 0x18a401f80350062 0x108c1ab40318066 0xd61f382728067 0x91412480fd01e5)) (q (w 0x9240d484a6807f 0x2642ca850b0af2 0xcbc2d880690136 0x98c32f8345020e) (w 0xc40f8872b0e6e 0x1cac3714069809a 0x149c2d680bb00fb 0x2ec39586e48103))))) (q (q (q (q (w 0x862040c5270102 0xa9a02bc21700ae 0x123408d40838b72 0x2660268170810f) (w 0x156a05dc04d0f59 0x13402a40c9809a 0x38e026855e80ab 0x396018804d0ad9)) (q (w 0x39e02680310a2d 0x3f6018804d0261 0x46e018804d0e49 0x151a095c0310e61) (w 0xc42a141318062 0xc402685b082df 0x13401887c882e3 0xc4026880a8327))) (q (q (w 0x6b601887488353 0x71602680310485 0xda0e8c03103b9 0xc40464037809a) (w 0xc40268022811b 0x49601881248047 0x4d6018804d0269 0x486018804d0241)) (q (w 0x3ae018804d01d5 0x76e026803105d1 0x77602680310655 0x7ee026803107d5) (w 0x57a042c0310109 0x134007415f809a 0xc402682bc801f 0xc4026802a83ff)))) (q (q (q (w 0xc4026826c8057 0x1340188044841f 0xc4026829a808b 0xc402680c2842f) (w 0xc60188062809b 0x57a031c0e70175 0xa8c3a78467035e 0x4ae09580ba8187)) (q (w 0xe820afc13101f9 0x12dc00741af8422 0x6d400c81608423 0x586073818c8033) (w 0x43e1d4810f028d 0xb020c6c5930235 0x6d620184bf0552 0x96a0c6c18d05ed))) (q (q (w 0x1d5407e4219866e 0x66c0cc80448437 0x8961a182ae808b 0x1d4424684e105b1) (w 0x9a2116c789069a 0x14240d742438222 0x3f43b18174835f 0x91607f86ac82eb)) (q (w 0x10a12dc21f0da5 0x18411c84e70466 0x92c2a840618a1a 0x5ce0b9803684d3) (w 0x79c247805108fd 0x2a4058812a80a3 0x9b62b9811a8163 0x1c7a14dc0550b79)))))) (q (q (q (q (q (w 0x1ac439086c501fe 0x9c06d85288553 0x1adc2d386a28573 0xae418d82630842) (w 0x7401382330552 0x8ac1e78773093a 0xbbc0cc812a803b 0x12a425581f705e6)) (q (w 0x3416241998a16 0x18401384bb03d6 0x8e425a400d8472 0x3437b86bb0dea) (w 0x4c110400d804e 0x9c006869d0d3e 0x1014234400d8476 0x1c0439484550472))) (q (q (w 0x9c18d800d0e06 0x1c3407f86aa801b 0x98c21040138e16 0x1a7207fc4670a5a) (w 0x3fc22a86d90746 0x9c06d8013082a 0x1afc1d186b68027 0xa5411c80130d1a)) (q (w 0xfec1e2822b0716 0x8ec013800d017a 0x7411980610636 0x4e14f80f4801b) (w 0x1e3a00ec7790235 0x2bc34e402782b6 0x59c03440618d8e 0x2d41c740af80d6)))) (q (q (q (w 0xfec1e3804f04aa 0xbfc0b640b58276 0x17c19a81b4817b 0x9541c78139053e) (w 0x14d41fd845101b2 0x85a02fc35b0786 0xe8c13181f10126 0xeaa06cc6990dc6)) (q (w 0x12340c1811f00e2 0x1c4a06dc3b9058e 0x1bea07fc4b108e2 0x90c1f386f1014e) (w 0xd6c378835901fe 0x18a053c3a50df6 0x7e40cc40638336 0x1fc4107411f8a16))) (q (q (w 0xec40374183822e 0x9bc13f405d80ba 0x2442b284e880df 0x8c434c41998446) (w 0x3640f883448337 0x109412b40d98dc6 0x6d61a687510412 0x21c37d874f0de1)) (q (w 0x1b8c1d18705044a 0xa8c04142178d32 0x1bec37881d10a92 0x1c140c48225010e) (w 0x181c26883a300d6 0x1b8c3eb8711085e 0x1c4410b81530e2a 0x1a6411786ad0fae))))) (q (q (q (q (w 0x115412987150462 0x20e10f86d30e26 0xbd40e085930119 0xe1416b8305050a) (w 0x88405984ab0872 0x12cc22a84c90906 0x1ab2041c7130106 0x10e4389408d845e)) (q (w 0x85e1a9871502a7 0xcf438984c90905 0x123c01386ac8447 0x1ab411b80a6804f) (w 0xf9c01387110e76 0x1bc407f81c70a46 0x1b040f4853906b6 0x1582013c6fb0106))) (q (q (w 0xa6402a80a78182 0x344257873d0542 0x115407b864b084e 0x1c4c34c84b1025e) (w 0x1bc41bb80b5055e 0x88c38a835b004e 0x20c36081e90c0e 0x3ec00e80f2804f)) (q (w 0x41c0e1877b095e 0xd6438a82030af2 0x1b8c013824b0222 0x85c13886d303d2) (w 0x7612e80830d82 0x6c2013c25d02a5 0x4dc05e812f0ede 0x97400e80270e2a)))) (q (q (q (w 0x364369401d84ea 0x9e2178227046e 0x1c4c04186c1048a 0x148c0d8812e80ab) (w 0x107206cc53d017a 0x14f40e3824309ee 0x13d43a140f386b2 0x14f406c80f3025e)) (q (w 0x113413d84fe81b3 0x4441ff8359097e 0x1ab206cc53d01b2 0x13fc0f38005800a) (w 0x4443718359097e 0x14f404186c10496 0x1ab207fc0550e2a 0x115413f81e70fca))) (q (q (w 0x12c409787130272 0x20c36080bd0a46 0x15438a853d003a 0x13d413f40bd81fe) (w 0x3fc05e80f3087e 0x15438a80d90a7a 0x30404c401d803a 0x77202ac65f0126)) (q (w 0x69415183010a92 0xf9c1fd816d0df6 0x81c00240bd8c0e 0x90c12583590dc6) (w 0x20c36080bd0a46 0xb52002c7130a7a 0x8dc37d86990546 0x20c36083e707f6))))))) (q (q (q (q (q (q (w 0xe940458704817b 0x8dc10185c70142 0x148c12586e303d6 0x131404186c1017a) (w 0x1c44229853d003a 0xf5c37140bd800a 0x56c29e85230496 0x20c36080bd0d5a)) (q (w 0xfec3a786fa81b3 0x2f4356815b01b2 0x1b04002871108a6 0x8a436940058106) (w 0x9343d3858f0d32 0x1b040ad801d098a 0x123438884530106 0x5b437d81e50a06))) (q (q (w 0xd6c29e83e707f6 0x1437881cb0d5a 0x1b8c0d086fa817b 0xbf4125869900be) (w 0xd6c29e80bd0a46 0x20c36080050de2 0x4b419c800a800b 0x4e413f844d03a6)) (q (w 0x12fc09781110802 0x17e27884f30a7a 0x10a002c01d000a 0x160028083004e) (w 0x1c440b282b108f1 0xcfc1a48084803b 0x1a2402081ab05b6 0x9840cd80278322)))) (q (q (q (w 0x5f435686e30c56 0x1c3c3788165036e 0x7842554043800a 0x6e419e87150a0e) (w 0xb6c0df81d9037a 0x1a24020802703ae 0x1438782310d32 0x1bc40b2825b0226)) (q (w 0x11ec021806d011a 0x74165847d058e 0x29a00ec2b104b6 0x136432f84d101ca) (w 0xa8c14c80810dc6 0x9e002820d072e 0x91c16d833f04b6 0xac411886990082))) (q (q (w 0x193c08980050e1e 0x10e378808d0596 0x10e02181790e21 0x10c16380ab0e21) (w 0x131403e40438562 0x68c0a5838680db 0x8c409e81b3021a 0x754085827f0a46)) (q (w 0x1b8a03bc25300ee 0x2060f18715012e 0x1b6002806d00ed 0x1b429b816900f9) (w 0x10c00e825b0102 0x2bc0138246803b 0x1bc4188848f0d5a 0x5a43888537058e))))) (q (q (q (q (w 0x1e6c294877b07ea 0x1ec158825b072e 0x73412e80050e1e 0x10c00e86e303a6) (w 0x13bc3d9865e803b 0x7612d86e3003a 0x1c1438785df0dc5 0x87c3698005003a)) (q (w 0x164c181401d8e26 0x1cac0ba8145056a 0x7241cd81870352 0x134c30f80ab07ea) (w 0x1c3c22d8001064a 0x86c1454027800a 0x19fc0e4839b00ce 0x134c22d850b08e6))) (q (q (w 0x7436086e303d6 0x10e38980050e1e 0x1b8c02180270e25 0xf401f4027803a) (w 0x46c07e87790ec6 0x1ac32f8345030e 0x7a4371808904c6 0x1438784110826)) (q (w 0x9e00e86c1004e 0xf611380010dc5 0x1400e80270da6 0x74002803c804f) (w 0x1b4c39b86e2800b 0x4c2002c027000a 0x141415f401d83de 0x1a40018170804f)))) (q (q (q (w 0x4aa001c77b03e2 0xa201ec2f305de 0x16b43614029862e 0x10e136819e807f) (w 0x12a2033c3650009 0xc6a022c4ab008a 0x36119800d0712 0xdf41bf80ad03fd)) (q (w 0x65c11b804880d3 0x1b600684a08093 0x1ca03bc00d00fd 0x100c11f400d801a) (w 0x2606d800880e7 0x7fa00dc5390035 0x14c0264025804a 0x8601080b0809b))) (q (q (w 0x6ba029c23506c1 0x7ac101407b8a0e 0x1fe394870280fb 0x142c0a881f701d5) (w 0x20417983de8103 0x20e09280c88103 0x122021c1c10085 0x1034002404983ce)) (q (w 0x23616683a68113 0xe0203cc0790431 0x48c146406180c2 0x2ae09280fc814f) (w 0x11a2057c30f00a5 0x94437040b182b2 0x60438640bd8d22 0x36637587230db6)))))) (q (q (q (q (q (w 0x1d0417982f102bd 0x1d1206dc1f90482 0x130c00940e58086 0x1b1c01686c88027) (w 0x1dac38440eb8d7e 0x7b400e40f387a6 0xa44278847e803b 0xe2c08480f508a2)) (q (w 0x3d609783fb08ba 0x1c04381802d0df1 0x24409180e481ff 0x2461c284390992) (w 0x137c0bb818700d9 0x1f82036c2130a16 0xde2066c41f019a 0x34404840e586ca))) (q (q (w 0x9dc386409185a6 0x8622b8020820f 0x88416b82a502c1 0x16c37c410989d2) (w 0x43622a87008217 0xe0423581fd0e95 0x1adc151845506ca 0x2436686cf0db2)) (q (w 0x2b6056829a8013 0x4961b283f10625 0x36a095c0d10175 0x31c296826504ce) (w 0x134c20a80db8a16 0x11ac0928024825b 0x1f040f681ef01a2 0x4de0ad836508aa)))) (q (q (q (w 0x4bc23380f70049 0x10c42f7413d8962 0x2fc06f800c828b 0x4aa001c65f0006) (w 0x12e405840df8a92 0x3540b940b188aa 0x1ee285807b03ea 0x941c081fd05d5)) (q (w 0xc040e8850b03de 0x37e06f80d108aa 0x63201cc3f30071 0xf7c01d823d050a) (w 0x45c09a803906fa 0xe61f4840d06ca 0x12e408f84d5006d 0xa8c07d80ed000e))) (q (q (w 0xf7c0fc87570102 0x3941be837f07c2 0x1e22a850b018e 0x1b6201bc45b00f5) (w 0x1ee0a281e901be 0x206374802d0dc1 0x25e2648097005d 0x25c36c81030e15)) (q (w 0x20600280d90102 0x5a04bc4270e45 0xe2c0da82ad0592 0xec41fd82730052) (w 0xd2c39586d88053 0xa406cc3230442 0x2dc13984b1012e 0x2041d8838b052a))))) (q (q (q (q (w 0xd34087402987f6 0x80a04bc0330762 0x1d4400985230496 0x28404b842504ae) (w 0x4541d8838b0116 0x4e364853907f6 0x14c16f82e30119 0x14e09d845105ce)) (q (w 0xec41c585390026 0x12c4222401387f6 0x1c84155838d011b 0xa5404580a10026) (w 0xfec08a83b10716 0xf2c04b40138a72 0x4c06c83b100a6 0xa5404585390052))) (q (q (w 0xfec04083b10716 0x1c8a014c21f0027 0x1bac0f580538f82 0x1c34364836b012f) (w 0xb0a05bc029000a 0x33e11380cf062a 0xa4009800501d6 0x51c10e4029816e)) (q (w 0x87c045853900ba 0x34c00581850452 0xce01982710762 0x1d4412184c3028d) (w 0x87c114803300e6 0x52019c08b07f6 0x1144211813b0f22 0xe2c02e80af088e)))) (q (q (q (w 0xdec1d440158762 0x90c2618229028e 0xcc10f801500e6 0xfec014808b0762) (w 0x1c2a009c0130a72 0x14ac20a86f9086a 0xa610f8080802b 0x1c8c36d83090231)) (q (w 0x105401886d88067 0x142c3f5802d014e 0x3fc1b2812500f6 0xcc0a28005002a) (w 0x5600980290976 0x1af435f84150061 0xc606583e2805b 0xce36481e900a5))) (q (q (w 0x4c029c6db0612 0x32c144405d8052 0x3f43aa8131052e 0x131c13e830108ae) (w 0x1c041a381e9019a 0x142c3e087eb0f7e 0x1154325809080e7 0x110c21086b700f7)) (q (w 0x7a403940818db2 0x1407f80eb06ca 0x11bc00981450102 0x17400a82cf0052) (w 0x2a40138258802b 0x1afc066802c804f 0x9c37c402d8d7a 0x142c08d81ad0062)))))))) (q (q (q (q (q (q (q (w 0x9e01681e90666 0x9a016c3650f49 0x9e016817b04fa 0x1194018c5110a45) (w 0x514013405d8962 0x1af2013c02d0066 0xce380807f00f6 0x50412081a70085)) (q (w 0x1d140cc80438526 0x1afc16887c10872 0x1ce36387f908ea 0x1ca03dc4b30121) (w 0x560148015019e 0x1ce35e83630d7d 0x5403fc0970d91 0x14009802d0052))) (q (q (w 0xa602e8468802b 0x8c434f80f9006d 0xc2438687210e46 0x42201bc7030db6) (w 0x1c2c083826b089e 0x42c079802f04fa 0xd2c307803700b6 0x54009842f000a)) (q (w 0x2040138004805f 0x87c009802f00a6 0xbe184807e804f 0x374325807b0dd1) (w 0x62c02140378a3e 0xb443e084390e8a 0x11d436286bf00e6 0x9c01780370d8e)))) (q (q (q (w 0x5600a80130696 0x141b284d10dd5 0x1b6c39180130e06 0x1c041b48438804f) (w 0x113c13e8108805f 0x1ba436584c90966 0x442648108806f 0x1b2008c6d90842)) (q (w 0x7c405f84c509d6 0x98c32f872b0ec6 0xdc0e180fd0022 0x10641fb8409085e) (w 0xd9400283f70836 0x140138015005e 0x70c00840438026 0x10a420d803704c6))) (q (q (w 0x10bc002802f031e 0x460098043004e 0x1c0c10f806700fd 0x7ea013c0110026) (w 0xc841ed812304ca 0x2cc21c83850dbe 0x1c0425680330906 0x69c120802a805f)) (q (w 0x1d143e081410382 0x8840598439070a 0x1b1a015c4c905a2 0xbc033802b019e) (w 0x9c2178397043e 0x4600880150026 0x3bc06080a50139 0x119a009c1f106ca))))) (q (q (q (q (w 0x5622a807d011a 0x441fb808901ad 0x98c2048002804f 0xe1cb87370e56) (w 0xb42015c227004d 0xac1618001065a 0x16b438d40118022 0x9c10f8010805f)) (q (w 0x44015836e8023 0x1a3a008c027043e 0x182013c6cf00d2 0xae22a86f50546) (w 0xce36c84ed0d8d 0xdf427683f10185 0x2406a85490ea6 0x1b32004c3650546))) (q (q (w 0xcc00486bb0876 0x61c00283650056 0x4411b801b044e 0x81c22083a88013) (w 0x14b4258805d0812 0x53c23581c508d2 0x1ac05f81650092 0x3443dc80930cbe)) (q (w 0x1b3c0f486df08aa 0x1af4380869506d2 0x89c29b80090bfe 0x4411b848f0036) (w 0x81c1ac82428013 0x241fd83b101ea 0x4424785370036 0x1b542a0868e8013)))) (q (q (q (w 0xd94015819d09da 0x2411b8227000a 0x1cdc20980028057 0xac37e86cf0dbe) (w 0x32001c009044e 0xd42006c129024e 0x3405185010576 0x194163833b0222)) (q (w 0x123c0f385370006 0xba001c0090022 0x18c124400d88aa 0x14b402283dd096e) (w 0x142c06887b90f0e 0x182c372869b04c6 0x16b436a402b8b5a 0xbc006803f0056))) (q (q (w 0x89c002800d822a 0x2c2628113046e 0x8b4047876700a2 0x14dc24780090006) (w 0xd9423b40038022 0x84c3c380548013 0x1a5436f811508be 0x1c041b486cf0dfe)) (q (w 0x147c002860f0012 0x1e42004c2270006 0xe2c113801700f2 0x241fd83b10116) (w 0xc008801b046e 0x1b54049800c8013 0x2e08a80e10d36 0xe7433f83550859)))))) (q (q (q (q (q (w 0x2c20685ad0ee2 0x89c00280090006 0xbec0aa80828007 0x2612581110402) (w 0xe11782370005 0x2e36c87370dd1 0x4541b584150f82 0x36113822f000a)) (q (w 0x1c1c36881010dc1 0x141138003001a 0xca408a87c4801b 0x10541b58227046e) (w 0xc2c3844017800a 0x24157809900be 0x1422f802d0f0e 0x197c04981650136))) (q (q (w 0x142c06887b900d6 0x1fac35f869704c6 0x180c368870b0dc2 0x8bc0018115002e) (w 0x89c008800d046e 0x1c1c1cc81488007 0x4741f240098e36 0x1dc4007820f0a12)) (q (w 0x136426b84a3096e 0xcb422a85270fca 0x10342fb86a50dd2 0x10aa006c003053a) (w 0x5e07180410b3e 0x12dc12786f30d36 0x2c41eb83b3076e 0x56c30585ab08d2)))) (q (q (q (w 0x3418c401b88aa 0x5fc0018005041a 0x1c6a006c21f0006 0x1abc36186fd026e) (w 0xc1c007402b8006 0x254179815e805f 0x5441ef811701aa 0xfa41b282870306)) (q (w 0x149c26b803b0ee2 0x8443f24033881a 0x1b3c08681e9080a 0xc01986bd0d52) (w 0xe43804033828a 0x400884e70066 0x6015800d0006 0xae20884d70a4d))) (q (q (w 0x1b92000c0010009 0x1abc361871b0036 0x6e00884e70006 0x1154175802f08d1) (w 0xa740058145065a 0x2e08a8003081a 0x5fc08a801b000a 0x600680010006)) (q (w 0x4004800b02fd 0x600680050006 0x24c0b581670155 0x98c268878700d6) (w 0x1c6c372869b03e2 0x2630586af0daa 0x64c25b830708cd 0xac3b880b10266))))) (q (q (q (q (w 0x1b64365868f08aa 0x2e20685f30d46 0x4cc36e87d90175 0x9ac3c480e70162) (w 0x1dc426284d9085a 0x1a4437085ad0056 0x6e20685f70dd2 0x1cdc00d83970179)) (q (w 0x1cdc352401b881a 0x24005840d0036 0x2140ca816e8013 0x2e130825f03b6) (w 0x5ac0b380c50155 0x7c40058213042a 0x22005c37106e6 0x3400180110462))) (q (q (w 0x1e1c00540018002 0x12004c2630162 0x742ce40018002 0xa640dd81df001e) (w 0x11a40c881cf0542 0x4dc0ad846b0dda 0x1a32005c0b108aa 0x5a006c695026e)) (q (w 0x11ac37687b90542 0x11540ad81370016 0x2b41c0400b8162 0x15241518041054e) (w 0x2c35e86bb06ca 0x322005c0b10866 0x7ac3dc845f05c2 0x11ac23486df096e)))) (q (q (q (w 0x2c422a815b026e 0x1c40a6809e801f 0xee421e83ab06be 0x36a00bc35b0a72) (w 0x115420a839f0242 0x1adc00b86be8037 0xa0414782b10036 0x9401e81630262)) (q (w 0xfc412a80c90176 0x7e409e806907ce 0xd942a487c1018e 0x10cc00786bd0d72) (w 0xb3c22a80030162 0x4217800b0002 0x1a72006c00d09ce 0x1c0436386e90b5e))) (q (q (w 0xc7c285400d801a 0x1acc354845506ca 0xdb2006c003001a 0x3e006863f026e) (w 0x3400782290db1 0x3c11486a2801f 0x1ae2006c003001a 0x1d2007c6bd020a)) (q (w 0x1bfc37c835b091a 0x1a543eb87c50016 0x10bc22a800f026e 0xc02384e70002) (w 0x1a72005c20d022a 0x2c38086c7027e 0x197c02580e88017 0xb41de8283040a))))))) (q (q (q (q (q (w 0x1f5c37f815b0f82 0xc00781370dbe 0x454000800b0276 0x84102400b841a) (w 0xc0432580e502ae 0x1b1c374815b06ca 0x83408a800b0e02 0x1154276400b801a)) (q (w 0x2c35986a10d52 0x11aa005c003001a 0x2c002400d8052 0x3e29c80308017) (w 0x1aea005c00b0021 0xac402686270566 0x136426b87570c6e 0x1b1406d81f7098a))) (q (q (w 0x17bc20a812d0f82 0x90c13c804e802f 0xfec1d885390a46 0xe2c14a85970037) (w 0x7600883fb0762 0x7435f836b002d 0x1a3435c86c7000a 0x1efc0008011016a)) (q (w 0xfec00740178016 0xadc042400f82b6 0x55c0dd870b073e 0x1a7437a81cf0322) (w 0x4bc09c815d0f82 0x139c1fd81eb001e 0x56c0028001016a 0x148c0508268801f)))) (q (q (q (w 0x11a414a84b10726 0x3c374845508d6 0x56c000853907f6 0xd7c27a806e801f) (w 0x146c09c879f08a2 0x14e41d8801b025e 0x3c008401b87f6 0x1414284800c801f)) (q (w 0xfec29c815b001e 0xc7c0a4400d8002 0x1400686ab0d66 0x3600b80030016) (w 0xc3435980150d49 0x2841c58115052a 0x3410483b10036 0x4429c83fb002e))) (q (q (w 0x2e001800b0002 0x564012821f0d9d 0x7c40fc846908ce 0x87c193400d8a0e) (w 0x31c00687c10e16 0x3dc2588005005a 0x4bc09c80770812 0x2c118853904e6)) (q (w 0xbe2007c0110002 0x1dc204800f043e 0x14e4139812f0272 0x400580110462) (w 0x1b6420a8006801f 0xb40f880590d9e 0x1f040f9870a800f 0x1e00f802d000e))))) (q (q (q (q (w 0x1b2c34880f10dc1 0x3c1f3821f000e 0x1e0058231000a 0x11540a1821f0d45) (w 0xb400186b30d4a 0x1e003800b000a 0x39400980230fd9 0x1a7436c84570dea)) (q (w 0x1f0428580870e02 0x14063800d094a 0x4bc07b84b10462 0x2c0088007043e) (w 0x624035400d8002 0x1c0434a86cf0012 0x14141b284690bfe 0x9cc258821f001a))) (q (q (w 0x4411884e7000a 0x9a006c0010016 0x7c3e084d103f2 0x1b640098068801f) (w 0x7c00787010d3a 0x1f5c37f400f818e 0x21c40140138d9e 0x1a5436780130012)) (q (w 0x3c1b285ff0e02 0xf9c0b6821f034a 0x8c42738005001a 0x40058011000e) (w 0x1a409e8034800f 0x87c36580d503ea 0x1a4422a83650162 0x1c37486df0bee)))) (q (q (w 0x2c0088231000a 0x41435140078002 0x1c35986a90d4a 0x2c0028003043e) (w 0x15c00c820a800b 0x95409784bf0172 0x94c00183fb055e 0x40058011000a)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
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
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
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
  have good : Claims4 f s2174354 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z1291 u28 28) u58 58) u154 154),(R u126 Z2371 126),Z3918⟩,⟨(R u7 (R u6 Z316 6) 7),Z1640,(R (R Z2642 u113 113) u123 123),(R Z4005 u117 117)⟩,⟨(R u6 Z648 6),(R u6 Z1914 6),Z2910,(R Z4118 u117 117)⟩,⟨Z937,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3488,Z937⟩⟩,⟨⟨(R u6 (R u1 Z40 1) 6),(R u92 Z1403 92),Z2404,Z3943⟩,⟨Z421,(R u50 Z1705 50),(R Z2699 u114 114),Z4032⟩,⟨(R u7 Z704 7),(R u7 Z1967 7),(R u126 Z3204 126),Z4154⟩,⟨(R Z1027 u5 5),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3602,(R Z1027 u5 5)⟩⟩,⟨⟨Z161,Z1439,Z2472,(R Z3961 u109 109)⟩,⟨Z477,Z1768,(R u126 Z2794 126),(R Z4054 u109 109)⟩,⟨(R u1 Z798 1),Z2019,Z3318,(R u1 Z798 1)⟩,⟨(R u7 Z1124 7),Z2258,Z3703,(R u7 Z1124 7)⟩⟩,⟨⟨(R u7 Z285 7),Z1546,(R u57 Z2506 57),Z3985⟩,⟨(R (R (R Z550 u28 28) u44 44) u140 140),Z1828,Z2838,(R Z4080 u93 93)⟩,⟨(R Z894 u114 114),Z2063,Z3380,(R Z894 u114 114)⟩,⟨Z1193,(R (R Z2299 u61 61) u173 173),Z3900,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u92 Z1307 92),Z2382,(R Z3922 u109 109)⟩,⟨(R u71 (R u70 Z342 70) 71),(R u1 Z1653 1),(R (R Z2646 u113 113) u123 123),Z4010⟩,⟨(R u70 Z670 70),(R u6 Z1924 6),(R u57 Z2928 57),Z4126⟩,⟨Z954,Z2161,Z3498,Z954⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u96 (R u92 Z1407 92) 96),(R (R Z2431 u109 109) u127 127),Z3947⟩,⟨Z431,Z1730,(R (R Z2721 u61 61) u181 181),Z4037⟩,⟨(R u71 Z729 71),(R u7 Z1974 7),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u71 Z729 71)⟩,⟨(R u6 Z1065 6),(R (R Z2219 u105 105) u123 123),Z3635,(R u6 Z1065 6)⟩⟩,⟨⟨Z189,(R (R Z1454 u61 61) u157 157),Z2483,Z3967⟩,⟨Z484,Z1786,(R u63 Z2808 63),Z4059⟩,⟨(R Z814 u145 145),Z2028,Z3322,(R Z814 u145 145)⟩,⟨(R u7 Z1130 7),Z2263,Z3754,(R u7 Z1130 7)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u63 Z1552 63),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3991⟩,⟨Z575,Z1847,(R (R (R Z2880 u52 52) u64 64) u184 184),(R (R Z4085 u93 93) u117 117)⟩,⟨Z902,(R u57 Z2074 57),Z3386,Z902⟩,⟨(R u57 Z1220 57),Z2330,Z3904,(R u57 Z1220 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1336,(R u63 Z2390 63),Z3928⟩,⟨Z368,(R u65 Z1670 65),Z2681,(R Z4018 u93 93)⟩,⟨Z682,(R u70 Z1947 70),(R u92 Z3098 92),(R Z4134 u109 109)⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),(R (R Z2167 u105 105) u122 122),Z3517,(R (R (R Z975 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u96 (R u92 Z1413 92) 96),Z2439,(R Z3951 u93 93)⟩,⟨Z440,Z1746,Z2753,Z4042⟩,⟨Z746,(R u71 Z1991 71),(R u126 Z3302 126),Z746⟩,⟨(R u6 Z1077 6),Z2250,Z3663,(R u6 Z1077 6)⟩⟩,⟨⟨(R u6 Z257 6),(R (R Z1505 u32 32) u62 62),Z2487,Z3971⟩,⟨Z496,Z1800,(R u63 Z2815 63),Z4067⟩,⟨Z847,Z2043,Z3328,Z847⟩,⟨(R u71 Z1155 71),Z2267,Z3824,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 Z308 71),(R u96 Z1566 96),Z2606,Z3995⟩,⟨(R Z601 u5 5),Z1866,Z2888,(R Z4104 u109 109)⟩,⟨Z913,(R u57 Z2081 57),Z3413,Z913⟩,⟨(R u57 Z1229 57),Z2336,Z3908,(R u57 Z1229 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1348 u59 59) u155 155),(R u63 Z2396 63),Z3932⟩,⟨(R u1 Z379 1),(R u50 Z1696 50),Z2691,(R Z4023 u109 109)⟩,⟨(R u7 Z695 7),Z1952,(R u126 (R u125 Z3192 125) 126),Z4141⟩,⟨Z1013,Z2181,Z3545,Z1013⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u96 (R u92 Z1419 92) 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3957⟩,⟨Z466,Z1752,(R u50 Z2760 50),(R Z4049 u93 93)⟩,⟨(R u96 Z781 96),(R u71 Z2004 71),(R u126 (R u96 Z3306 96) 126),(R u96 Z781 96)⟩,⟨(R u7 Z1113 7),Z2254,Z3689,(R u7 Z1113 7)⟩⟩,⟨⟨(R u70 Z273 70),(R u126 Z1525 126),(R u57 (R u50 Z2497 50) 57),Z3981⟩,⟨Z516,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u63 Z2821 63),(R Z4072 u117 117)⟩,⟨(R u50 Z858 50),Z2051,Z3373,(R u50 Z858 50)⟩,⟨Z1170,Z2275,Z3868,Z1170⟩⟩,⟨⟨(R u71 Z312 71),(R u96 (R u92 Z1625 92) 96),(R (R Z2620 u59 59) u179 179),Z3999⟩,⟨(R u6 Z635 6),(R (R (R Z1904 u69 69) u109 109) u117 117),Z2906,Z4113⟩,⟨Z923,Z2126,Z3443,Z923⟩,⟨(R u57 Z1235 57),Z2366,(R Z3912 u93 93),(R u57 Z1235 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z1292 u28 28) u58 58) u154 154),(R u126 Z2372 126),Z3919⟩,⟨(R u7 (R u6 Z317 6) 7),(R u1 Z1644 1),(R Z2643 u113 113),(R Z4006 u117 117)⟩,⟨(R u6 Z650 6),(R u6 Z1915 6),Z2911,Z4119⟩,⟨Z939,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3489,Z939⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),(R u92 Z1404 92),Z2413,Z3944⟩,⟨Z424,(R u50 Z1707 50),Z2703,Z4033⟩,⟨(R u7 Z706 7),(R u7 Z1968 7),(R u126 (R Z3210 u122 122) 126),(R Z4158 u117 117)⟩,⟨(R (R (R Z1055 u69 69) u93 93) u117 117),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3610,(R (R (R Z1055 u69 69) u93 93) u117 117)⟩⟩,⟨⟨Z163,Z1440,Z2474,(R Z3962 u109 109)⟩,⟨Z478,Z1769,(R (R Z2802 u114 114) u117 117),Z4055⟩,⟨(R u1 Z800 1),Z2022,Z3319,(R u1 Z800 1)⟩,⟨(R u7 Z1126 7),Z2260,Z3706,(R u7 Z1126 7)⟩⟩,⟨⟨(R u7 Z286 7),(R u63 Z1547 63),(R u50 Z2551 50),Z3986⟩,⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z1837,Z2839,(R (R Z4081 u93 93) u109 109)⟩,⟨(R Z897 u114 114),(R u57 Z2067 57),Z3382,(R Z897 u114 114)⟩,⟨(R u96 Z1198 96),(R (R Z2300 u61 61) u173 173),Z3901,(R u96 Z1198 96)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1320 u89 89) u122 122),Z2383,Z3923⟩,⟨(R u71 (R u70 Z343 70) 71),(R u1 Z1655 1),Z2678,Z4015⟩,⟨(R u70 Z674 70),(R u6 Z1925 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R Z4127 u117 117)⟩,⟨Z963,(R (R Z2164 u105 105) u122 122),Z3500,Z963⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u96 (R u92 Z1408 92) 96),(R (R Z2432 u109 109) u127 127),Z3948⟩,⟨Z433,Z1741,(R (R Z2722 u61 61) u181 181),Z4038⟩,⟨(R u71 Z730 71),(R u7 Z1976 7),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u71 Z730 71)⟩,⟨(R u6 Z1069 6),(R (R Z2220 u105 105) u123 123),Z3639,(R u6 Z1069 6)⟩⟩,⟨⟨Z190,Z1481,Z2484,Z3968⟩,⟨Z490,Z1789,(R u63 Z2811 63),(R Z4063 u93 93)⟩,⟨(R u65 Z824 65),Z2033,Z3325,(R u65 Z824 65)⟩,⟨(R u71 Z1142 71),Z2264,Z3756,(R u71 Z1142 71)⟩⟩,⟨⟨(R u71 Z301 71),(R u63 Z1553 63),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3992⟩,⟨Z590,Z1848,(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4086 u93 93)⟩,⟨Z903,(R u57 Z2076 57),Z3388,Z903⟩,⟨(R u57 Z1223 57),Z2331,Z3905,(R u57 Z1223 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1344 u28 28) u59 59) u155 155),(R u63 Z2392 63),(R Z3929 u117 117)⟩,⟨(R u1 Z370 1),(R u65 Z1673 65),Z2682,Z4020⟩,⟨Z686,(R u70 Z1949 70),(R (R Z3099 u122 122) u123 123),(R (R Z4135 u109 109) u117 117)⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),(R (R Z2168 u105 105) u122 122),Z3519,(R (R (R Z976 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u96 (R u92 Z1414 92) 96),Z2444,(R Z3952 u93 93)⟩,⟨Z443,Z1748,(R u50 Z2754 50),(R Z4043 u117 117)⟩,⟨Z752,(R u71 Z1994 71),(R u126 (R u96 Z3303 96) 126),Z752⟩,⟨(R u70 Z1093 70),Z2251,Z3666,(R u70 Z1093 70)⟩⟩,⟨⟨(R u6 Z258 6),(R u126 (R u96 Z1520 96) 126),(R u57 (R u50 Z2490 50) 57),Z3972⟩,⟨Z500,Z1803,(R u63 Z2817 63),(R Z4068 u109 109)⟩,⟨(R u50 Z849 50),Z2045,Z3351,(R u50 Z849 50)⟩,⟨(R u71 Z1156 71),Z2268,Z3825,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1586 u93 93) u127 127),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3996⟩,⟨(R Z602 u5 5),Z1869,Z2889,Z4105⟩,⟨Z916,(R u57 Z2083 57),Z3422,Z916⟩,⟨(R u57 Z1231 57),Z2340,Z3909,(R u57 Z1231 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u92 Z1356 92),(R u63 Z2398 63),Z3940⟩,⟨(R u1 Z383 1),Z1698,Z2692,Z4024⟩,⟨(R u7 Z697 7),Z1958,(R u126 (R u125 Z3193 125) 126),(R Z4142 u117 117)⟩,⟨Z1019,Z2185,Z3546,Z1019⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u96 (R u92 Z1420 92) 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3958⟩,⟨Z468,Z1754,(R u50 Z2765 50),Z4051⟩,⟨(R u96 Z784 96),Z2005,(R u96 Z3309 96),(R u96 Z784 96)⟩,⟨(R u7 Z1116 7),Z2255,Z3691,(R u7 Z1116 7)⟩⟩,⟨⟨(R u70 Z277 70),(R u126 Z1526 126),(R u57 Z2499 57),Z3982⟩,⟨Z519,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u63 Z2823 63),Z4073⟩,⟨(R u50 Z860 50),Z2054,Z3375,(R u50 Z860 50)⟩,⟨Z1176,Z2287,Z3896,Z1176⟩⟩,⟨⟨(R u71 Z313 71),(R u96 Z1627 96),Z2630,Z4000⟩,⟨(R u6 Z638 6),Z1905,Z2907,(R Z4114 u109 109)⟩,⟨Z924,Z2135,Z3469,Z924⟩,⟨Z1269,(R u126 Z2367 126),Z3915,Z1269⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z1293 u28 28) u58 58) u154 154),(R u126 Z2374 126),Z3920⟩,⟨(R u7 (R u6 Z318 6) 7),(R u1 Z1647 1),(R (R Z2644 u113 113) u123 123),Z4007⟩,⟨(R u6 Z651 6),(R u6 Z1918 6),(R u57 Z2926 57),(R Z4123 u109 109)⟩,⟨Z942,Z2156,Z3491,Z942⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u92 Z1405 92),Z2415,Z3945⟩,⟨Z425,(R u50 Z1710 50),Z2712,(R Z4034 u93 93)⟩,⟨(R u71 Z717 71),(R u7 Z1971 7),(R u63 Z3231 63),(R u71 Z717 71)⟩,⟨Z1057,Z2214,Z3613,Z1057⟩⟩,⟨⟨Z164,(R (R Z1450 u61 61) u157 157),Z2476,Z3963⟩,⟨Z480,Z1772,Z2806,Z4057⟩,⟨(R u1 Z804 1),Z2023,Z3320,(R u1 Z804 1)⟩,⟨(R u7 Z1127 7),Z2261,Z3742,(R u7 Z1127 7)⟩⟩,⟨⟨(R u7 Z287 7),(R u63 Z1549 63),(R u50 Z2560 50),(R Z3987 u93 93)⟩,⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z1842,(R (R Z2856 u117 117) u127 127),(R Z4082 u93 93)⟩,⟨Z898,(R u57 Z2070 57),Z3384,Z898⟩,⟨(R u96 Z1204 96),(R (R Z2302 u61 61) u173 173),Z3902,(R u96 Z1204 96)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1322,(R u63 Z2385 63),Z3924⟩,⟨(R u71 (R u70 Z344 70) 71),(R u1 Z1656 1),Z2679,Z4016⟩,⟨(R u70 Z676 70),(R u70 Z1938 70),Z3052,Z4128⟩,⟨(R (R Z972 u28 28) u148 148),(R Z2165 u105 105),Z3501,(R (R Z972 u28 28) u148 148)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u92 Z1410 92),(R (R Z2434 u109 109) u127 127),Z3949⟩,⟨Z434,(R Z1742 u114 114),(R (R Z2725 u61 61) u181 181),(R Z4039 u109 109)⟩,⟨(R u71 Z732 71),(R u7 Z1977 7),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u71 Z732 71)⟩,⟨(R u6 Z1073 6),(R Z2221 u123 123),Z3645,(R u6 Z1073 6)⟩⟩,⟨⟨(R u6 Z255 6),Z1486,Z2485,(R Z3969 u117 117)⟩,⟨Z493,Z1795,Z2812,Z4065⟩,⟨(R (R Z840 u89 89) u113 113),Z2034,Z3326,(R (R Z840 u89 89) u113 113)⟩,⟨(R u71 Z1144 71),Z2265,Z3757,(R u71 Z1144 71)⟩⟩,⟨⟨(R u71 Z302 71),(R Z1555 u32 32),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3993⟩,⟨Z596,Z1850,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4102⟩,⟨Z905,(R u57 Z2078 57),Z3390,Z905⟩,⟨(R u57 Z1225 57),Z2333,Z3906,(R u57 Z1225 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1345 u28 28) u59 59) u155 155),(R u63 Z2394 63),(R Z3930 u117 117)⟩,⟨(R u1 Z373 1),Z1693,Z2683,Z4021⟩,⟨(R u7 Z691 7),(R u70 Z1950 70),(R u126 (R u125 Z3186 125) 126),(R Z4136 u109 109)⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),(R Z2169 u122 122),Z3524,(R (R (R Z977 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u92 Z1415 92),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3955⟩,⟨Z460,Z1749,Z2756,Z4044⟩,⟨(R Z760 u32 32),(R u71 Z1999 71),(R u126 Z3304 126),(R Z760 u32 32)⟩,⟨(R u70 Z1102 70),Z2252,Z3668,(R u70 Z1102 70)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u126 (R u96 Z1522 96) 126),(R u57 (R u50 Z2493 50) 57),Z3979⟩,⟨Z507,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2819,Z4069⟩,⟨(R u50 Z854 50),Z2048,Z3352,(R u50 Z854 50)⟩,⟨Z1158,Z2273,Z3854,Z1158⟩⟩,⟨⟨(R u71 Z310 71),(R u96 (R u92 Z1618 92) 96),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3997 u109 109)⟩,⟨(R (R (R Z632 u69 69) u93 93) u109 109),(R Z1874 u5 5),Z2901,(R Z4108 u117 117)⟩,⟨Z919,Z2086,Z3424,Z919⟩,⟨(R u57 Z1232 57),Z2342,Z3910,(R u57 Z1232 57)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1374 u89 89) u123 123),(R u63 Z2399 63),Z3941⟩,⟨(R Z391 u137 137),(R u50 Z1701 50),Z2693,(R Z4027 u117 117)⟩,⟨(R u7 Z700 7),(R u7 Z1962 7),(R u126 (R u125 Z3194 125) 126),Z4143⟩,⟨Z1022,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3547,Z1022⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1430,Z2464,Z3959⟩,⟨Z469,Z1760,(R u50 Z2766 50),Z4052⟩,⟨Z787,Z2011,(R u96 Z3310 96),Z787⟩,⟨(R u7 Z1118 7),Z2256,Z3696,(R u7 Z1118 7)⟩⟩,⟨⟨(R u70 Z278 70),Z1534,(R u57 Z2503 57),Z3983⟩,⟨Z521,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u63 Z2824 63),(R Z4078 u93 93)⟩,⟨(R u50 Z863 50),Z2059,Z3376,(R u50 Z863 50)⟩,⟨(R Z1184 u32 32),Z2289,Z3897,(R Z1184 u32 32)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u96 (R u92 Z1630 92) 96),Z2639,Z4003⟩,⟨(R u6 Z641 6),(R u6 Z1909 6),Z2908,Z4115⟩,⟨Z931,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3470,Z931⟩,⟨Z1277,Z2368,Z3916,Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1295 u28 28) u58 58) u154 154),(R Z2377 u109 109),(R Z3921 u109 109)⟩,⟨(R u7 (R u6 Z319 6) 7),(R u1 Z1649 1),(R Z2645 u123 123),Z4008⟩,⟨(R u6 Z653 6),(R u6 Z1923 6),(R u57 Z2927 57),Z4124⟩,⟨Z951,Z2158,Z3495,Z951⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u96 (R u92 Z1406 92) 96),(R (R Z2429 u109 109) u127 127),Z3946⟩,⟨Z428,Z1715,Z2713,Z4036⟩,⟨(R u71 Z721 71),(R u7 Z1973 7),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u71 Z721 71)⟩,⟨(R u6 Z1063 6),(R (R Z2217 u105 105) u123 123),Z3633,(R u6 Z1063 6)⟩⟩,⟨⟨Z188,(R (R Z1451 u61 61) u157 157),Z2482,Z3964⟩,⟨Z481,Z1780,Z2807,(R Z4058 u117 117)⟩,⟨(R u1 Z808 1),Z2025,Z3321,(R u1 Z808 1)⟩,⟨(R u7 Z1129 7),Z2262,Z3750,(R u7 Z1129 7)⟩⟩,⟨⟨(R u7 Z294 7),(R u63 Z1550 63),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),(R Z3988 u93 93)⟩,⟨(R (R (R Z553 u28 28) u44 44) u140 140),Z1846,Z2859,(R Z4084 u93 93)⟩,⟨Z900,(R u57 Z2072 57),Z3385,Z900⟩,⟨(R u96 Z1207 96),Z2329,Z3903,(R u96 Z1207 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1334,(R u63 Z2388 63),Z3927⟩,⟨(R u71 (R u70 Z345 70) 71),(R Z1661 u161 161),Z2680,Z4017⟩,⟨(R u70 Z677 70),(R u70 Z1944 70),(R u92 Z3097 92),(R Z4132 u109 109)⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),(R (R Z2166 u105 105) u122 122),Z3505,(R (R (R Z973 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z88,(R u96 (R u92 Z1412 92) 96),Z2435,Z3950⟩,⟨Z437,(R Z1744 u114 114),(R (R Z2726 u61 61) u181 181),Z4040⟩,⟨Z739,(R u7 Z1978 7),(R u126 Z3301 126),Z739⟩,⟨(R u6 Z1076 6),(R (R Z2222 u105 105) u123 123),Z3651,(R u6 Z1076 6)⟩⟩,⟨⟨(R u6 Z256 6),Z1487,Z2486,(R Z3970 u117 117)⟩,⟨Z495,Z1799,(R u63 Z2814 63),Z4066⟩,⟨Z845,Z2035,Z3327,Z845⟩,⟨(R u71 Z1152 71),Z2266,Z3823,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 Z303 71),(R u96 Z1565 96),Z2594,Z3994⟩,⟨Z599,Z1860,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4103⟩,⟨Z907,(R u57 Z2080 57),Z3412,Z907⟩,⟨(R u57 Z1226 57),Z2334,Z3907,(R u57 Z1226 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1346 u28 28) u59 59) u155 155),Z2395,Z3931⟩,⟨(R u1 Z377 1),Z1694,Z2690,Z4022⟩,⟨(R u7 Z694 7),(R u70 Z1951 70),(R u126 (R u125 Z3187 125) 126),(R Z4137 u109 109)⟩,⟨Z1000,Z2170,Z3525,Z1000⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u96 (R u92 Z1418 92) 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3956⟩,⟨Z463,Z1751,(R u50 Z2759 50),Z4048⟩,⟨(R Z763 u32 32),(R u71 Z2002 71),(R u126 (R u96 Z3305 96) 126),(R Z763 u32 32)⟩,⟨Z1110,Z2253,Z3670,Z1110⟩⟩,⟨⟨(R u70 Z271 70),(R u126 (R u96 Z1523 96) 126),(R u57 (R u50 Z2496 50) 57),Z3980⟩,⟨Z510,(R (R Z1821 u44 44) u164 164),(R u63 Z2820 63),Z4071⟩,⟨Z856,Z2049,Z3372,Z856⟩,⟨Z1163,Z2274,Z3866,Z1163⟩⟩,⟨⟨(R u71 Z311 71),(R u96 (R u92 Z1620 92) 96),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3998 u109 109)⟩,⟨Z633,(R Z1875 u5 5),Z2904,Z4109⟩,⟨Z921,Z2117,Z3425,Z921⟩,⟨(R u57 Z1234 57),(R Z2354 u62 62),(R Z3911 u93 93),(R u57 Z1234 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u96 (R u92 Z1402 92) 96),(R u63 Z2401 63),Z3942⟩,⟨(R u65 Z396 65),Z1704,(R Z2696 u114 114),Z4028⟩,⟨(R u7 Z703 7),(R u7 Z1965 7),(R u126 Z3198 126),(R Z4153 u117 117)⟩,⟨(R Z1025 u5 5),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3550,(R Z1025 u5 5)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1431,Z2470,Z3960⟩,⟨Z474,Z1763,(R u126 Z2793 126),Z4053⟩,⟨(R u1 Z795 1),Z2016,Z3317,(R u1 Z795 1)⟩,⟨(R u7 Z1120 7),Z2257,Z3697,(R u7 Z1120 7)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1545,(R u57 Z2505 57),Z3984⟩,⟨Z527,Z1826,Z2829,(R Z4079 u93 93)⟩,⟨Z866,Z2060,Z3378,Z866⟩,⟨(R Z1187 u32 32),(R (R Z2297 u61 61) u173 173),Z3899,(R Z1187 u32 32)⟩⟩,⟨⟨Z315,(R u96 Z1637 96),(R (R Z2641 u113 113) u123 123),Z4004⟩,⟨(R u6 Z644 6),(R u6 Z1912 6),Z2909,Z4117⟩,⟨Z933,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3472,Z933⟩,⟨Z1286,(R u126 Z2369 126),Z3917,Z1286⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
