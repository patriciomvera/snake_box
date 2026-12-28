import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (lf 286739) (lf 66524279136281) (lf 9445746396616225063072) (lf 3359103)) (node (lf 86871620378770) (lf 13624713411) (lf 679987) (lf 136352864600136)) (node (lf 1008894837821505688) (lf 7315529805) (lf 3424531) (lf 1008894837821505688)) (node (lf 12684992683) (lf 22951903254) (lf 3260747) (lf 12684992683))) (node (node (lf 1679533) (lf 33539064504365) (lf 1612349146651181126) (lf 138548666662936)) (node (lf 972865490711117960) (lf 112163609419970) (lf 2072795) (lf 1835104)) (node (lf 3557138469) (lf 7449747535) (lf 3178785) (lf 3557138469)) (node (lf 11745452199) (lf 1558296054712647754) (lf 3391835) (lf 11745452199))) (node (node (lf 82814444134824463330082835) (lf 9298010295745849426076) (lf 136355079848104) (lf 116560312827956)) (node (lf 4093878293) (lf 113263121064130) (lf 25636487230) (lf 4093878293)) (node (lf 100617059377319) (lf 1513254010252525640) (lf 3391797) (lf 100617059377319)) (node (lf 3959840787) (lf 68725987057749) (lf 3359079) (lf 3959840787))) (node (node (lf 117110136283283) (lf 17248542897) (lf 138554371817644) (lf 138550679928886)) (node (lf 4228112411) (lf 8560262142083443753096) (lf 3514795) (lf 4228112411)) (node (lf 128104984289445) (lf 6107586627) (lf 3277119) (lf 128104984289445)) (node (lf 34638307680279) (lf 123710025195727) (lf 3375481) (lf 34638307680279)))) (node (node (node (lf 1597587) (lf 66524279021593) (lf 811043) (lf 3473791)) (node (lf 18143619768329) (lf 42336097181763) (lf 25233924152) (lf 126458065109076)) (node (lf 2886000675) (lf 14027432139) (lf 3277077) (lf 2886000675)) (node (lf 15906218149) (lf 136904298930389) (lf 3375445) (lf 15906218149))) (node (node (lf 148439304618014) (lf 68723570860061) (lf 130857454854342) (lf 109962437656616)) (node (lf 50031738707987) (lf 1630279) (lf 1794235) (lf 1884262)) (node (lf 99517413531813) (lf 14027448523) (lf 3227941) (lf 99517413531813)) (node (lf 1450033) (lf 999920078253801626) (lf 3342685) (lf 1450033))) (node (node (lf 1220629) (lf 4228341791) (lf 13355938164705535475786) (lf 1474612)) (node (lf 10537361557) (lf 1477224663142154248) (lf 17249018081) (lf 10537361557)) (node (lf 127005875364007) (lf 123709085573321) (lf 3522869) (lf 127005875364007)) (node (lf 29140480991253) (lf 68725718556749) (lf 3391851) (lf 29140480991253))) (node (node (lf 117110136348821) (lf 140750240579760) (lf 7449960495) (lf 123157785346106)) (node (lf 12819112095) (lf 113813212455107) (lf 3178765) (lf 12819112095)) (node (lf 1044928033423917192) (lf 51132995624981) (lf 3195205) (lf 1044928033423917192)) (node (lf 11437260579116744491030) (lf 123160269275294) (lf 3473785) (lf 11437260579116744491030)))) (node (node (node (lf 145138219417609) (lf 33539064487979) (lf 7315677221) (lf 100065759117336)) (node (lf 10330428900450345598984) (lf 46734412161093) (lf 141303956185305) (lf 138552693194836)) (node (lf 93469629776035) (lf 15906513101) (lf 3293463) (lf 93469629776035)) (node (lf 7449485359) (lf 136903762026649) (lf 3490133) (lf 7449485359))) (node (node (lf 13825851550) (lf 11658900734477227884572) (lf 130857387475110) (lf 126455112319016)) (node (lf 981871590655615122) (lf 6912811079) (lf 208915598770268) (lf 138554169589866)) (node (lf 30239321546787) (lf 16040714443) (lf 3408169) (lf 30239321546787)) (node (lf 11879686313) (lf 68725987057755) (lf 3440993) (lf 11879686313))) (node (node (lf 46732801122323) (lf 12819325111) (lf 8389501035) (lf 109963377180726)) (node (lf 12684861589) (lf 119310502125705) (lf 3195139) (lf 12684861589)) (node (lf 1384489) (lf 123159329734856) (lf 3506487) (lf 1384489)) (node (lf 11363464594523139899412) (lf 123709890978005) (lf 3482023) (lf 11363464594523139899412))) (node (node (lf 1677910035) (lf 1597507) (lf 131407411994831) (lf 136351925076026)) (node (lf 1318945) (lf 129206509461699) (lf 3293453) (lf 1318945)) (node (lf 10994736874783114616866) (lf 1531270608053633044) (lf 3375433) (lf 10994736874783114616866)) (node (lf 12282282134) (lf 193520556802080) (lf 3219847) (lf 12282282134)))) (node (node (node (lf 13423149193) (lf 11584834534455804051482) (lf 195719646969892) (lf 123155503644696)) (node (lf 720660063086346376) (lf 11953868503918762827842) (lf 16712007896) (lf 136354072559706)) (node (lf 3557072931) (lf 8707854109071898132676) (lf 3162395) (lf 3557072931)) (node (lf 7449600047) (lf 136903761928345) (lf 3424599) (lf 7449600047))) (node (node (lf 5570207763) (lf 12685058205) (lf 136904835670185) (lf 138549740404776)) (node (lf 4093878299) (lf 113812943986883) (lf 1153060608667254972) (lf 4093878299)) (node (lf 10847144912193109418018) (lf 8781650092566125297862) (lf 3457327) (lf 10847144912193109418018)) (node (lf 3557187619) (lf 51133398294557) (lf 3391845) (lf 3557187619))) (node (node (lf 46732801187861) (lf 12819292319) (lf 68726792478765) (lf 126456051843126)) (node (lf 2214846491) (lf 7969930299079227113608) (lf 3350935) (lf 2214846491)) (node (lf 10920724719606218145800) (lf 5704933395) (lf 3440955) (lf 10920724719606218145800)) (node (lf 12148048020) (lf 123709890928845) (lf 3473779) (lf 12148048020))) (node (node (lf 10256632915856673923090) (lf 5570617411) (lf 131407344681134) (lf 123158724870216)) (node (lf 10805829785) (lf 5167996997) (lf 3244303) (lf 10805829785)) (node (lf 7315234853) (lf 120960776315028) (lf 3490121) (lf 7315234853)) (node (lf 31339772813337) (lf 123709890896033) (lf 3441021) (lf 31339772813337))))) (node (node (node (node (lf 548899) (lf 31339638497305) (lf 843875) (lf 3383707)) (node (lf 100066162565266) (lf 13624729795) (lf 203416228479026) (lf 138551887888456)) (node (lf 2617548835) (lf 6241755205) (lf 3178773) (lf 2617548835)) (node (lf 11879686309) (lf 188021991850006) (lf 3342667) (lf 11879686309))) (node (node (lf 13691617436) (lf 33539064504349) (lf 1612349146651181094) (lf 98967321215016)) (node (lf 32437539397651) (lf 116561655931074) (lf 2072763) (lf 136354475212896)) (node (lf 10773132750418941878306) (lf 5302214727) (lf 3211553) (lf 10773132750418941878306)) (node (lf 12819226791) (lf 1558296054712647706) (lf 3440987) (lf 12819226791))) (node (node (lf 10134659219) (lf 1564735) (lf 1925227) (lf 119858847760436)) (node (lf 6241361941) (lf 126457663250626) (lf 141304224751841) (lf 6241361941)) (node (lf 127005338443943) (lf 1513262256791076940) (lf 3424565) (lf 127005338443943)) (node (lf 1482805) (lf 53332555767837) (lf 3408231) (lf 1482805))) (node (node (lf 99516339658901) (lf 17248526513) (lf 1957999) (lf 109963645616186)) (node (lf 4228112407) (lf 12175256455500821782594) (lf 3547567) (lf 4228112407)) (node (lf 128104447385737) (lf 6107586579) (lf 3309887) (lf 128104447385737)) (node (lf 11437260579666835947558) (lf 123710025195679) (lf 3408249) (lf 11437260579666835947558)))) (node (node (node (lf 1597603) (lf 11511308765289750265880) (lf 7181492323) (lf 3506559)) (node (lf 31338296188951) (lf 4899512387) (lf 25233924152) (lf 128657088397396)) (node (lf 11208532131) (lf 13758980293) (lf 3162391) (lf 11208532131)) (node (lf 15906349229) (lf 123709622493337) (lf 3391829) (lf 15906349229))) (node (node (lf 1433759) (lf 68723570810925) (lf 130857454854310) (lf 116559507521576)) (node (lf 10404224882845128286226) (lf 4899528771) (lf 138554170359994) (lf 138553901154406)) (node (lf 94569275629730) (lf 14027448519) (lf 3227943) (lf 94569275629730)) (node (lf 26941189365801) (lf 1810525) (lf 3318163) (lf 26941189365801))) (node (node (lf 15944596496403) (lf 4228309039) (lf 13355938164705535475754) (lf 136351522422836)) (node (lf 12684861595) (lf 1477224663142137864) (lf 141304157634784) (lf 12684861595)) (node (lf 819750800968704162) (lf 123709085556937) (lf 3359031) (lf 819750800968704162)) (node (lf 11363464596172608782372) (lf 68725718556701) (lf 3162479) (lf 11363464596172608782372))) (node (node (lf 810733705035423890) (lf 140750240579744) (lf 7449927759) (lf 126456320278586)) (node (lf 10671579287) (lf 120410416455883) (lf 3195149) (lf 10671579287)) (node (lf 1044931881915957384) (lf 46734814781461) (lf 3227973) (lf 1044931881915957384)) (node (lf 105015642742935) (lf 122610177917086) (lf 3506553) (lf 105015642742935)))) (node (node (node (lf 110512261243017) (lf 33539064487963) (lf 6644342821) (lf 102264782405656)) (node (lf 10330428900450345582600) (lf 5167980613) (lf 140754200363224) (lf 123159932829786)) (node (lf 1351717) (lf 14832738501) (lf 3408153) (lf 1351717)) (node (lf 4228243499) (lf 136904298930377) (lf 3539285) (lf 4228243499))) (node (node (lf 1543675923) (lf 12685107381) (lf 136904835915977) (lf 128654135607336)) (node (lf 1286173) (lf 6912794691) (lf 208915598770236) (lf 2031736)) (node (lf 56627600613411) (lf 14966972615) (lf 3457321) (lf 56627600613411)) (node (lf 97318457409704) (lf 53332555816989) (lf 3490145) (lf 97318457409704))) (node (node (lf 29139004497941) (lf 12819325103) (lf 7315742797) (lf 116560447045686)) (node (lf 14832345237) (lf 119311039013061) (lf 3219847) (lf 14832345237)) (node (lf 89462576903014139050622984) (lf 696403) (lf 3178809) (lf 89462576903014139050622984)) (node (lf 103915996881045) (lf 123709890977997) (lf 3359091) (lf 103915996881045))) (node (node (lf 2080579607) (lf 5033730115) (lf 131407411994799) (lf 138550948364346)) (node (lf 53328528793625) (lf 1053955576194228418) (lf 3326221) (lf 53328528793625)) (node (lf 7315234859) (lf 119311307415701) (lf 3408201) (lf 7315234859)) (node (lf 104465886920854) (lf 193520556703776) (lf 3375485) (lf 104465886920854)))) (node (node (node (lf 147339658756124) (lf 11584825526706189451290) (lf 195720318058532) (lf 128653061865496)) (node (lf 972865490711134356) (lf 112713432342723) (lf 140754200363224) (lf 138553095848026)) (node (lf 29140078370853) (lf 1695823) (lf 3195163) (lf 29140078370853)) (node (lf 91277957943850287122169894) (lf 1008925627771322520) (lf 3473751) (lf 91277957943850287122169894))) (node (node (lf 1812127763) (lf 16980091061) (lf 136355080093896) (lf 100067638165556)) (node (lf 2214830101) (lf 127007083520195) (lf 3129454) (lf 2214830101)) (node (lf 96218610196643) (lf 1712209) (lf 3178801) (lf 96218610196643)) (node (lf 3557187603) (lf 68725718605901) (lf 3424613) (lf 3557187603))) (node (node (lf 10182836931263069331474) (lf 105015911309471) (lf 8389501005) (lf 128655075131446)) (node (lf 2214846487) (lf 8560226109437932765320) (lf 3416479) (lf 2214846487)) (node (lf 10920724719606218129416) (lf 745555) (lf 3277117) (lf 10920724719606218129416)) (node (lf 103366241058964) (lf 123709890928797) (lf 3506547) (lf 103366241058964))) (node (node (lf 87421443301523) (lf 6644392003) (lf 131407076245678) (lf 126457259802696)) (node (lf 10805813401) (lf 6241755211) (lf 3260687) (lf 10805813401)) (node (lf 7315365933) (lf 118761551593620) (lf 3162443) (lf 7315365933)) (node (lf 66524279136309) (lf 141302345474209) (lf 3473789) (lf 66524279136309))))) (node (node (node (node (lf 141841429446674) (lf 66524279119913) (lf 876643) (lf 3408255)) (node (lf 1253401) (lf 111063963566275) (lf 2039929) (lf 119860995244116)) (node (lf 2885984291) (lf 7315497029) (lf 3195157) (lf 2885984291)) (node (lf 12685025453) (lf 22951804950) (lf 3211601) (lf 12685025453))) (node (node (lf 385055) (lf 68723570860085) (lf 1612345298024710182) (lf 100066832859176)) (node (lf 50031738724379) (lf 116561924366530) (lf 1925339) (lf 138553498501216)) (node (lf 99517145063587) (lf 7449731147) (lf 3277089) (lf 99517145063587)) (node (lf 16040452263) (lf 1558295504352788506) (lf 3490139) (lf 16040452263))) (node (node (lf 10403094675) (lf 4228341815) (lf 61030211084363) (lf 123157382692916)) (node (lf 6241624093) (lf 1646665) (lf 17249050873) (lf 6241624093)) (node (lf 127005875314855) (lf 114912858317001) (lf 3473717) (lf 127005875314855)) (node (lf 33538661834789) (lf 68725987057741) (lf 3424615) (lf 33538661834789))) (node (node (lf 117108525703317) (lf 17248526497) (lf 7449960551) (lf 116560715481146)) (node (lf 10805829787) (lf 12175328513094859710530) (lf 3383707) (lf 10805829787)) (node (lf 128104984289417) (lf 1744981) (lf 3350935) (lf 128104984289417)) (node (lf 11437260579666835947542) (lf 123160269373646) (lf 3424633) (lf 11437260579666835947542)))) (node (node (node (lf 13020446866) (lf 1531963) (lf 7181459523) (lf 92369177608216)) (node (lf 31338296188949) (lf 46734412128323) (lf 25233924152) (lf 1736788)) (node (lf 11476967587) (lf 14832738507) (lf 3211543) (lf 11476967587)) (node (lf 8707709976289488486564) (lf 136903762026697) (lf 3424597) (lf 8707709976289488486564))) (node (node (lf 1695903) (lf 68723570810909) (lf 1071984270166769830) (lf 119858042454056)) (node (lf 10404368998033204142098) (lf 5302198343) (lf 2072701) (lf 1917034)) (node (lf 98967590576290) (lf 16040730831) (lf 3309863) (lf 98967590576290)) (node (lf 167129056133164) (lf 53332555817045) (lf 3375457) (lf 167129056133164))) (node (node (lf 29138736029715) (lf 4228309023) (lf 1071986469458493610) (lf 138550545711156)) (node (lf 10805813397) (lf 128106595147973) (lf 3162371) (lf 10805813397)) (node (lf 1035923583082487970) (lf 123159329751244) (lf 3408183) (lf 1035923583082487970)) (node (lf 11363464596172608782356) (lf 105180088500219139439820828) (lf 3285391) (lf 11363464596172608782356))) (node (node (lf 954848893111279762) (lf 140750240481440) (lf 7449927727) (lf 128655343566906)) (node (lf 12819095703) (lf 120410282221763) (lf 3244301) (lf 12819095703)) (node (lf 1044931881915941000) (lf 1531274456545771588) (lf 3227975) (lf 1044931881915941000)) (node (lf 12752183462) (lf 1843297) (lf 3539321) (lf 12752183462)))) (node (node (node (lf 11275534473) (lf 34638576115739) (lf 195720318304324) (lf 109961363914776)) (node (lf 88520954929301) (lf 5704851525) (lf 17181909224) (lf 128657491050586)) (node (lf 29139809902627) (lf 15906480325) (lf 3424537) (lf 29139809902627)) (node (lf 4228243495) (lf 123709622395033) (lf 3359063) (lf 4228243495))) (node (node (lf 1812111379) (lf 12685107373) (lf 136904835915945) (lf 1376296)) (node (lf 2214830107) (lf 6912860231) (lf 208915598639164) (lf 2064508)) (node (lf 56628003282983) (lf 16040714439) (lf 3162411) (lf 56628003282983)) (node (lf 3691421747) (lf 51133398294605) (lf 3514795) (lf 3691421747))) (node (node (lf 46731190542357) (lf 12819325087) (lf 7315742765) (lf 119858981978166)) (node (lf 14832607389) (lf 128107132035269) (lf 3227907) (lf 14832607389)) (node (lf 10920724719606218145828) (lf 6107603027) (lf 3359035) (lf 10920724719606218145828)) (node (lf 12617949348) (lf 121510733455565) (lf 3391859) (lf 12617949348))) (node (node (lf 3691192343) (lf 6644342851) (lf 131407344877774) (lf 116561655005256)) (node (lf 53328528777241) (lf 1679437) (lf 3162383) (lf 53328528777241)) (node (lf 7315267629) (lf 121510330671253) (lf 3424585) (lf 7315267629)) (node (lf 104465886920854) (lf 123709890961569) (lf 3391869) (lf 104465886920854)))) (node (node (node (lf 1417373) (lf 855787295844155546) (lf 1892455) (lf 1245208)) (node (lf 972861642219094152) (lf 117111478853827) (lf 140754200363224) (lf 126458870415456)) (node (lf 3020234789) (lf 5436465227) (lf 3244315) (lf 3020234789)) (node (lf 11879702695) (lf 1794139) (lf 3490135) (lf 11879702695))) (node (node (lf 5570224147) (lf 16980091053) (lf 136355080093864) (lf 102266661453876)) (node (lf 4093911069) (lf 127007486189767) (lf 25636487230) (lf 4093911069)) (node (lf 100616656707747) (lf 53331750412361) (lf 3309873) (lf 100616656707747)) (node (lf 3959873587) (lf 68725718605853) (lf 3457381) (lf 3959873587))) (node (node (lf 10182981046451145187346) (lf 860289795624386718) (lf 8389500973) (lf 1490998)) (node (lf 4228128799) (lf 8560262138234951729288) (lf 3449251) (lf 4228128799)) (node (lf 97318121824421) (lf 680003) (lf 3309885) (lf 97318121824421)) (node (lf 103366241058964) (lf 139103322218701) (lf 3539315) (lf 103366241058964))) (node (node (lf 100615582834835) (lf 97322144410151951708749891) (lf 811091) (lf 128656283091016)) (node (lf 15100813469) (lf 7315497035) (lf 3293455) (lf 15100813469)) (node (lf 11879686315) (lf 120960574849172) (lf 3195211) (lf 11879686315)) (node (lf 31339772715033) (lf 8302034753247350751392) (lf 3506557) (lf 31339772715033))))) (node (node (node (node (lf 1335443) (lf 66524279119897) (lf 811075) (lf 3441023)) (node (lf 18143619768341) (lf 1613893) (lf 3080313) (lf 123159530176596)) (node (lf 6644080675) (lf 7315628109) (lf 3227925) (lf 6644080675)) (node (lf 12684992677) (lf 123709622493385) (lf 3342673) (lf 12684992677))) (node (node (lf 647199) (lf 68723570860077) (lf 131407277777063) (lf 102265856147496)) (node (lf 50031738740763) (lf 116561924391109) (lf 1925307) (lf 128658296356966)) (node (lf 99517413499043) (lf 7449731143) (lf 3293473) (lf 99517413499043)) (node (lf 16040583343) (lf 14967087323) (lf 3277149) (lf 16040583343))) (node (node (lf 10403111059) (lf 4228341807) (lf 59930565173291) (lf 128654940913716)) (node (lf 10805813403) (lf 1477220814650114056) (lf 17249050849) (lf 10805813403)) (node (lf 127005875298467) (lf 123709085573325) (lf 3506485) (lf 127005875298467)) (node (lf 33538661834773) (lf 68725987057693) (lf 3457383) (lf 33538661834773))) (node (node (lf 117110136316053) (lf 104466222547104) (lf 7449960527) (lf 119859250413626)) (node (lf 10805829783) (lf 12175328519692063703115) (lf 3211529) (lf 10805829783)) (node (lf 792726454291169416) (lf 51132995625029) (lf 3457347) (lf 792726454291169416)) (node (lf 11437233557518980268054) (lf 123160269373598) (lf 3449251) (lf 11437233557518980268054)))) (node (node (node (lf 40134926082057) (lf 34638710399003) (lf 7315677253) (lf 98966247473176)) (node (lf 10330428896601853558792) (lf 5704818755) (lf 25233924152) (lf 136353669906516)) (node (lf 11476983971) (lf 14027432133) (lf 3277079) (lf 11476983971)) (node (lf 4228259887) (lf 119311307448473) (lf 3473749) (lf 4228259887))) (node (node (lf 1695919) (lf 11658617006051033448476) (lf 127558852591782) (lf 123156577386536)) (node (lf 837756402579759250) (lf 56630151028807) (lf 68726792364093) (lf 136355146301546)) (node (lf 1368103) (lf 13893198023) (lf 3375401) (lf 1368103)) (node (lf 11879702697) (lf 53332555817037) (lf 3408225) (lf 11879702697))) (node (node (lf 46730922074131) (lf 11732412989545260630046) (lf 1941613) (lf 102266795671606)) (node (lf 12684894365) (lf 119311039013063) (lf 3187075) (lf 12684894365)) (node (lf 1035927981531652258) (lf 123159329751240) (lf 3424567) (lf 1035927981531652258)) (node (lf 11363446580124630417428) (lf 105181121517887267174711324) (lf 3309935) (lf 11363446580124630417428))) (node (node (lf 1237015) (lf 140750106263712) (lf 13503516619794991923246) (lf 1523770)) (node (lf 14966579351) (lf 120410416439491) (lf 3260685) (lf 14966579351)) (node (lf 58827831894059) (lf 1531274456545771540) (lf 3342663) (lf 58827831894059)) (node (lf 12752183446) (lf 193520556802128) (lf 3187075) (lf 12752183446)))) (node (node (node (lf 13423018121) (lf 11584834534455804051498) (lf 195720318304292) (lf 119856968712216)) (node (lf 119307817394325) (lf 5704884293) (lf 17181909208) (lf 1785946)) (node (lf 2751766563) (lf 15906611405) (lf 3490073) (lf 2751766563)) (node (lf 7449468967) (lf 136904298930329) (lf 3408215) (lf 7449468967))) (node (node (lf 3422724115) (lf 12685058221) (lf 128108608430249) (lf 136350717116456)) (node (lf 1946378261) (lf 12027736546106405347394) (lf 1711436585126035516) (lf 138555109113976)) (node (lf 56628540153895) (lf 16040845519) (lf 3309867) (lf 56628540153895)) (node (lf 3959857203) (lf 68725718605909) (lf 3375461) (lf 3959857203))) (node (node (lf 46732801155093) (lf 12819292335) (lf 68726792478797) (lf 123157516910646)) (node (lf 1302559) (lf 128107668906181) (lf 3326211) (lf 1302559)) (node (lf 10920724715757726105608) (lf 5704933443) (lf 3391803) (lf 10920724715757726105608)) (node (lf 12617949332) (lf 121510733455517) (lf 3424627) (lf 12617949332))) (node (node (lf 3691175955) (lf 5033746499) (lf 131407344877742) (lf 119860189937736)) (node (lf 1297054836638056472) (lf 5436448843) (lf 3211535) (lf 1297054836638056472)) (node (lf 4094009381) (lf 120960776315076) (lf 3457353) (lf 4094009381)) (node (lf 31339772813353) (lf 141302345474257) (lf 3416479) (lf 31339772813353)))) (node (node (node (lf 1679517) (lf 1548349) (lf 61029808365639) (lf 136349643374616)) (node (lf 972865490711134344) (lf 117111747322053) (lf 2072811) (lf 128657893703776)) (node (lf 3557105701) (lf 5436465223) (lf 3277083) (lf 3557105701)) (node (lf 12819243183) (lf 51133398278171) (lf 3359067) (lf 12819243183))) (node (node (lf 3422773267) (lf 16980091037) (lf 128108541313192) (lf 109963242962996)) (node (lf 6241394717) (lf 127007486173379) (lf 3129406) (lf 6241394717)) (node (lf 127004935774371) (lf 53331750395977) (lf 3375413) (lf 127004935774371)) (node (lf 3959840803) (lf 53332555767885) (lf 3506533) (lf 3959840803))) (node (node (lf 99516071190675) (lf 17248542909) (lf 138554371817676) (lf 136351656640566)) (node (lf 2080595991) (lf 8560262142083443769480) (lf 3482023) (lf 2080595991)) (node (lf 128104447402149) (lf 679955) (lf 3162431) (lf 128104447402149)) (node (lf 1499191) (lf 139103322218653) (lf 3252619) (lf 1499191))) (node (node (lf 100615985504407) (lf 13356277955) (lf 811059) (lf 1638472)) (node (lf 15100813465) (lf 6241787981) (lf 3326223) (lf 15100813465)) (node (lf 11611234469) (lf 22951903302) (lf 3244363) (lf 11611234469)) (node (lf 66524279136297) (lf 9445746397716005126304) (lf 3539325) (lf 66524279136297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x76235cc06706f5 0x180c2f046bb824a 0x1af624184890ba6 0x12c435fc4dd0bf1) (w 0x1b0e27b80288d83 0xa426885f109ed 0xbbc14246c5800a 0x1b2612284bc8d8f)) (q (w 0x1b2e27285e1090d 0x180c2a546cd8b2a 0x13342f784e88a97 0x12367c0050036) (w 0x134c27544cd899a 0x1b4e27b86d18036 0x165436ac4e50b11 0x1b6626f85bc8daf))) (q (q (w 0x1241b746db882a 0x1b7e2e885c68dbb 0x16e4370c5f70bc5 0x69e0d380308dc7) (w 0x112620284510891 0x120d3c335034d 0x134e26984d1080e 0x105a372c3550905)) (q (w 0xa5420c46e78806 0x170630185c08dd3 0x1bae0db82250395 0x1394376c601097d) (w 0x1b8637085408ddf 0x1bc0f846f1891a 0x1bbc2f046f3825e 0x15b237bc48f0deb)))) (q (q (q (w 0x181a2b6c4f90bbe 0x130437cc5990bce 0x1bf623e84188df7 0x1bfe26f85e9091d) (w 0x14ca2bcc4e10af1 0xc9c25d46ff8dfe 0x13942aa470186fe 0x1252381c2170aab)) (q (w 0x177c2954705898a 0x1c1e1d884b48a57 0x1802384c6e30919 0x1c362f0870b8c06) (w 0x162a387c6d90a89 0x16d42a347118bee 0x17442c745478b22 0x125a2dec3710b7a))) (q (q (w 0x13842c84713898a 0x1c56386848a8b23 0x122a38bc23d0045 0x138c2a447198bc6) (w 0x152637881ca89c7 0x7c237fc6ff02ad 0x14bc0ab471b828a 0x14be2fb85f482af)) (q (w 0x123c25a871d8bc6 0x1c8621a84948e3f 0xdc226fc4df0a65 0x8ec135453386a6) (w 0x146e2f8851a8e47 0x1462392c4390931 0x13742f245198bde 0x1ca614f83768e4f))))) (q (q (q (q (w 0x145e2f585b50a2d 0x12ea395c5f70b71 0x17dc2a0472d8e2a 0x13842f5848a8e5f) (w 0x1cc619084ba89c3 0x1b54300473387e6 0x1cd60d180308dab 0x16b2289c72f0a25)) (q (w 0x1ce625d87378e16 0x12f4300c6cb0c01 0x1cee0a2842a8d97 0x108239ec25103dd) (w 0x1afc2c6473f8806 0x1d0e35f85428e83 0x1ba237ac6f5090d 0x1d0c25a47458b7a))) (q (q (w 0x1d1e38585b68e87 0x73a3a4c46b0975 0x5740ea474b836a 0x162c2fb85ae8e9b) (w 0x7bc12184be8e9f 0xa426c84fe8ea3 0x13fe11981d489b3 0x14823a9c1af04cd)) (q (w 0x10823aac50b0bde 0x1d6620587578562 0x93c27d85cd0ac1 0x17042db45618052) (w 0x1d7630185948eb7 0x16623afc6d706fd 0x1be41bf45998bce 0x14c237cc2b1097e)))) (q (q (q (w 0x1c2c2f947618bee 0x1d9638885e28ec7 0x10c23b3c245097d 0x118c3654769825e) (w 0x15da365c2bf0862 0x90c37a45778ba2 0x1db62f184868ed7 0xdc42c5876f89b6)) (q (w 0x1dce37184868ee3 0x10a22a0c7610a81 0x8ec0eb4761857a 0x1dde07f809e8eeb) (w 0x1c5a3bcc3130549 0x5140b5423f847e 0x1dee08581d88e2f 0x1df6140830b0549))) (q (q (w 0x173a2bdc5ef0af5 0xa423784fd0b56 0x1dbe3b785f48b9f 0x10543bfc6c10b75) (w 0x7323c1c2950f03 0x16441b7478580ae 0x114425847878bd6 0x1e2e158837e8f13)) (q (w 0x1052266c4cf0999 0x15c1b744cf8b7a 0x179636085e48f1b 0x6a360c2070915) (w 0x1194211478f89d2 0x14ce02b85328f23 0xa23c9c0530399 0x17c426846d38da6)))))) (q (q (q (q (q (w 0x12cc10f81d489a3 0x1e5e0de84828f2b 0x12c23ccc4510965 0xaac163479b8782) (w 0xa4c20a479d8516 0x1afe35f85ba8f3f 0x10823d0c2430979 0x16dc20b47a388ca)) (q (w 0x1e9e20284168f4b 0x178c26d85b9082d 0x51c21845b98916 0x1dce3b984168f53) (w 0xdb23d5c35306dd 0xa541b647ad86a6 0x1386270859c8f5f 0x1d41c047b18702))) (q (q (w 0x1ed63ae85e08f67 0xfc23dbc11f039d 0x16562ca84e50b5a 0x12d23afc75f0f55) (w 0x1b5c1b647b9843e 0xd4c158829506fe 0x165c2fb85d48daf 0x13942e984828f77)) (q (w 0x16742da85508ba7 0x12363c3848c8aa3 0x1e1e305859106d9 0x181c3dec5e70b89) (w 0x153e2f3854e8f7f 0x15b401447c18c0e 0x136c2c587ae8adb 0x137430384ba8b17)))) (q (q (q (w 0x180425d44dd8b8a 0x139412186ec8b8b 0x1bb608f86e689cb 0x12223e1c2250e3d) (w 0x1d8c25d45e58bca 0x2823e3c4b10f8b 0x17d425847c980ce 0x89425a44db89b6)) (q (w 0x1d0e3a181ca8beb 0x16ca3e5c35b0f65 0x1f040f245b38b6a 0x1f0612281bd097e) (w 0x1f3625f824304cd 0x13ec2e6852501ed 0x171c21047cf8052 0x13e401445c78ba2))) (q (q (w 0x121c2c585e289f3 0x15462a881e48b17 0xdb239fc2b10e7d 0x166a3b2c4870eca) (w 0x1840eb459b8dbe 0x1f4e05e83f08fa3 0x18222bac5e70ae9 0x179c28a45c78b8e)) (q (w 0x16d430584ba8a2b 0x179c2dd47d58b3a 0x16362f3858c8b77 0x143a3ebc1b70395) (w 0xa403c84fb0b9a 0x172e2f785ca8a1f 0x13a600d846f09d2 0x1f6624187bb06fd))))) (q (q (q (q (w 0x1d6e210875b0829 0x19de34c838d0ced 0x72a3edc28105e5 0x1b6c2ec470f8e1e) (w 0x13d62f784f48db7 0x1e5e3cb87bb0f65 0x1eee20184050d4d 0x1c3e08f870f0dd9)) (q (w 0x1b6e14a86db0dc9 0x1b960db81b50c9d 0x199c3eec3550f5d 0x120a3efc6650cc6) (w 0x1fc0f745d58baa 0x34403647e184b2 0x7b23f1c1d903aa 0xc7c1bf47e584be))) (q (q (w 0xf7c01147e787e6 0x93425f43dd87ba 0xf1c3e984b4849b 0x1a2a1efc5f90b62) (w 0x5140f647d3893e 0x117c01084608fd3 0x108e201842288bf 0x126a230c35b0d09)) (q (w 0xe5404f47eb8872 0x12ea3f6c01301fe 0xe6424c47ef88ca 0x1fce1d884b08fe3) (w 0x2623fac2a90851 0x10e43f840998026 0x10e41cc849a8fe3 0x15a62f885688937)))) (q (q (q (w 0x122b5c5df0ad5 0xec434244d189a2 0x1fe61ad837e8fef 0x13c600d85ab09e1) (w 0x7323fdc0c30399 0x78a029c053045a 0x6a3fec199032e 0x12c4116822b078a)) (q (w 0x8b425a47ff8966 0x6a401c3c71003 0x17c4275845b08ba 0x13d627a8028900b) (w 0x1ffc22c84570035 0xa427b85f109d6 0x9aa22bc80308ce 0x17dc2e44459818e))) (q (q (w 0x13de2f3854289d7 0x27a2a1c0130141 0xc2c3ed45c98026 0x1d6e201875a8fb7) (w 0x1226ac4d50009 0x13bc00d400589ae 0x13b6276801a89af 0xa200dc4f30035)) (q (w 0x13f401444ef89f6 0x10628080408053 0x9f20cdc5390335 0x1764241427d8ace) (w 0x13ee2eb848289e7 0x120a27ec5db0905 0x17440cd44838bba 0x9f62e8827c8337))))))) (q (q (q (q (q (q (w 0x1692280c5b50b39 0x180c2cf45398b6a 0x155e2fb85568acf 0x17522cec5f70b41) (w 0x179c020459f8bee 0x13ee2f384fa8083 0x14d2285c5ef0a15 0x17bc2af45358bde)) (q (w 0x14162f885048abf 0x141a2bec5f10af9 0x177c29445078bbe 0x13562ef84d48a53) (w 0x135a2c0c5cd0b01 0x173427744d78b9a 0x14462d5851089df 0xa2293c5ab0a4d))) (q (q (w 0x159400240298b56 0x6e2b2801a800b 0x199a2b2c11d0dcd 0x12622d0c6690762) (w 0x16ae1c685a58866 0x4aa2d0c5a10961 0x16d60ec81d7030e 0x47c37545cd80c2)) (q (w 0x175600f80ae8ba3 0x190a2e6c0070b99 0x12cc11286450762 0x2022d0c5a10962) (w 0xb41f245d781de 0x114435643e587ce 0x1766202841487cf 0x1eec2edc4510829)))) (q (q (q (w 0x177e3b3865c8bbb 0x56a2f3c40b0f21 0x196a2f7c209001e 0x7fc30645f188a2) (w 0x82430845f78402 0xe122fbc5f70c4a 0x8e40eb460380ea 0xec434c461180d2)) (q (w 0x83c1d146e78d46 0x1cbc2ce81cb0f23 0x47c1d6848b0bc6 0x19541a98205036e) (w 0x194c32b86250c76 0x189232ac767097e 0x18ea3ffc62303f6 0x1ffe3ff81ff040a))) (q (q (w 0x195430387270912 0x1ccc1df86d28cab 0xd541c0473387e2 0xe02403c7330d26) (w 0x201c342880986b6 0x55409781f300de 0x9ac13480f10352 0x72c10f82230442)) (q (w 0x1d742f484df023e 0x91c12485eb0b66 0x6dc2f0870b097e 0x6a624585e30e5e) (w 0x21c361850500b5 0xe0419380bb006a 0xdfc1b783f10746 0x191432183ad06aa))))) (q (q (q (q (w 0x102436248078c82 0xdbc13980331017 0xe042cf832706da 0xd6c1bf83ad0742) (w 0x6a4317862b0c5a 0x9241238807036e 0x1c2c2d984bf0976 0x17ac388859d0eba)) (q (w 0x6a624585e30bc2 0x12fc0538247100d 0x1d7438585b30746 0x17842f587110b3a) (w 0xd5424385c50bc6 0x19043228643075a 0xc743624807840a 0x101c20483ef006a))) (q (q (w 0x16cc1b783a30742 0x17ac388859d0b3e 0x91c24383ad0bc6 0xd6c30084bf0492) (w 0x18ac311862d036e 0x6a60d488070c5e 0x66428dc51b0d85 0x201e06f80ab063a)) (q (w 0xfbc1f880bb006a 0xe8c1d08381097e 0x1d7438585b306de 0x17842f587110b3a) (w 0xd5424385c50bc6 0x19a43328667075a 0x101417241a98352 0x159c2e983a1080e)))) (q (q (q (w 0x8fc3eb82f50a7e 0x1b0c135857d043e 0xfbc1f8873101e2 0x12fc1238249036e) (w 0x16743c887d685eb 0xbd42d885af09ee 0x16342d142f5897e 0x2d405d83a306de)) (q (w 0x1cc4277852501ee 0xd541d683ef07e2 0xd419386c48f23 0xdfc20384090746) (w 0x166427d859d06de 0x1e442d885af0b1a 0x92412382f50406 0xeb408f84bf0976))) (q (q (w 0x3da17ac1b706aa 0x133405387918a42 0xfc401a80b700ae 0xdbc20384090746) (w 0x163427d859d0b66 0xbd430386050c16 0x192c1d68355036e 0x18dc34c86710d6e)) (q (w 0x6a417ac68f0d46 0x203611086ce8353 0x1952405c4071015 0x14440341a98352) (w 0xe0425f83ef00b2 0x16cc3d583a30742 0x1c442ce875d0e16 0x17142f185e10bd6)))))) (q (q (q (q (q (w 0x199c1d68355090e 0x6a433486650c7a 0x13542bf41a985ea 0x195614b836c85eb) (w 0x1014403c49f0d29 0x20462198494901f 0x1615b80050add 0x1604292456f8646)) (q (w 0xfc418e80f705ca 0xdfc3ae85ad07de 0x15c02880a70ade 0x101414a829700b2) (w 0xe8420184070812 0x167c1b687ab0746 0xd540db87110b3a 0x135c292431d875a))) (q (q (w 0x15c110858181ee 0x1eac3eb80a505ee 0x164427183a30742 0x13ec27e84830b46) (w 0x204e08f8355036e 0x1eac14a80510009 0x1024203840306da 0x2a417b880c800b)) (q (w 0xe8c1d087d7014a 0x16242c9856709c6 0x204c2038409000a 0x164e18f811f06aa) (w 0x2a407b875500f1 0x13ea3aac0db014a 0xe8c2d1858d000a 0x164c0fb82030eaa)))) (q (q (q (w 0xfbc1f8831f01b6 0x165c2d7837f0702 0xd540db83ad063a 0x101424f869e863b) (w 0x195a2c9c1b70b3e 0xe043b3806f03de 0x1a942c985970c0a 0x181218ec355063a)) (q (w 0x189232bc7670b3e 0xe043b3806f03de 0xd542cb88138c0a 0x18c44088628902b) (w 0x167c1b68403052a 0x18bc1d688150e22 0x6dc34b8355063a 0x143e123850e863b))) (q (q (w 0x1d9c03781ef0ca5 0xd6c2cb86050702 0xbf420d46298d0a 0xc8c2b782e50526) (w 0x18c620287d28527 0x1a141ad86290b3e 0xc760db831d0d22 0x1d9c03781ef0c75)) (q (w 0xd542cb86050702 0x10242b746298c82 0x11542b247d38806 0x15bc2bf84ed05ca) (w 0x1f4c2cf81bf09aa 0x13422b7c72b0646 0xc94361859f0812 0x12fc25d8247042a))))) (q (q (q (q (w 0x15bc1bf85010c16 0xa3c05380a50152 0xe8c1d08295052e 0x18a4388859d06da) (w 0x191432183ad06aa 0xc7618e86410c46 0x36c01d80b50155 0xb1414b8340816b)) (q (w 0x168c2c687df06da 0x161c28f80b50746 0x36c0cc84d909de 0xfc425f84bb063e) (w 0x18141bf838107de 0xd541d685970b5e 0x2d633286690cce 0x2ac0dc84d50a39))) (q (q (w 0xe043e980df0b3e 0x146c055451d86fe 0xfc406e83250332 0x182c2d684bf0976) (w 0x14428e85010eba 0xe84162828f00b2 0x1f7c1b687ab0746 0xd5405a87110b3a)) (q (w 0x199431e8667075a 0x6a60d4831d0cd2 0x1218ec5930d49 0xc741d683a10646) (w 0x166427d859d06fe 0xd4c30386050b1a 0x15ba002c4bf036e 0xa5c14780bb0066)))) (q (q (q (w 0xe041d083f1052a 0x16cc1b687ab06fe 0x182c2c685990b3a 0x12fc1d686070c0a) (w 0xd4c00286230c8a 0x181c40784fa800b 0x190c34d84bf036e 0x13ea002c353000a)) (q (w 0xd6c0db86070c62 0x1a143208691097e 0x14428e4005800a 0xe84162828f00b2) (w 0x1f7c3d687ab0746 0x181c388859d0b32 0xeb425f80b506aa 0x19a4332863d0cce))) (q (q (w 0xc760db859e816b 0x6a412180050169 0x2d603781ee800b 0x12ec193856d056d) (w 0x10cc24941a9848e 0x3dc10187d6856f 0x127c32d4493841e 0x2d605a83808a37)) (q (w 0x101428ec49f0d59 0x80c02e456d8d6a 0x8840e887d70066 0x6dc1d983af0f1e) (w 0xfc405284928adf 0x1424292856f0746 0x12ec19384ef09ea 0x13b2249c0e3048e)))))))) (q (q (q (q (q (q (q (w 0x124c1c045258a0e 0x140429c86050adf 0x167c3ec85ad0a7e 0xd942b685d309fa) (w 0x15b608f81b706b6 0x125a2bfc49f0c35 0x1ecc28d45938722 0x10140f785930afe)) (q (w 0x181c2cc838100de 0x1f5a28dc35b097e 0x168e1018071101a 0x13dc2cc86210702) (w 0x146c25f86070b26 0x47c1ad84070812 0x12fa28dc3af0766 0x146c314c59f0c0a))) (q (q (w 0xa4a28dc1b706b6 0xe8c1d080a905ea 0x16ec2cc859d06fe 0x100c1ad86070c0a) (w 0xa4e2028409080e 0x146c25f860709f6 0x6dc1ad811f0ada 0x146e24f863285eb)) (q (w 0x1404409456d880a 0x18e42b684fd0b3e 0xbd61ad81b705ea 0x191a318c0a90d9d) (w 0x19223e9c405093e 0x164c2bf42f585ea 0xebc1c085a3080a 0xa4c27b85990766)))) (q (q (q (w 0x90c1ad84bf0c0e 0x15b408f8409080e 0x90c1ad81b70c52 0x11a40b7819a8adb) (w 0x135427c84ed0356 0x1cc31f82ab055a 0x7c4307838d025e 0x127c2c98647092e)) (q (w 0xecc1d7816f80de 0xbdc052816e8337 0x66c1d083ef0746 0x6fc0de81c10c76) (w 0x16742d9837f0702 0x1824305859909f6 0x12fc3e986070c0a 0x90c1ad856d0c46))) (q (q (w 0x168c2c9862082df 0x102414983b3075e 0x166427d8381080e 0x47c25f860709ee) (w 0x5bc3268639036e 0xd6c35082f50486 0x21c1f8416f8d2e 0x1a7c202859e8337)) (q (w 0x814244849f0bc6 0x18bc34986a306b6 0x15bc1bf41ab836e 0x1cbc2ce875d0b66) (w 0x12242f185e10bd6 0x127c25f86af040a 0x47c202847d06ca 0xbd624f86ae8527))))) (q (q (q (q (w 0x814244870d0525 0x12fa149c40505ea 0x16cc1bf83810926 0x1cbc2ce875d0e16) (w 0xbd62f185e10bd6 0x201c20282930a35 0x1222149c1ab080a 0x15bc3ec42f7840a)) (q (w 0x14042e9853f0b5a 0x181425f84fd0a72 0x47c0db835b0b3e 0x121c31b450186ca) (w 0xd6c2e985e10a02 0x91c3694501836e 0x1154111851b8492 0x12fc25d846708a6))) (q (q (w 0x1c2c34a84170396 0x178424f872b0e5e 0x47c10282f70bc6 0xa4c280862d0d32) (w 0x13520d5c1b70356 0x85427c83a504ee 0x12fc19380e3048e 0x6fc0e0837f0702)) (q (w 0x16742cf875d0e16 0x121c2e285e30bc2 0x192c321835b0fa6 0x114c36841ab8356) (w 0xbd213bc4170d86 0x18e41ad82f7023e 0x1a6c352864d0d6e 0x141b2816f0356)))) (q (q (q (w 0x1ecc32e4005841a 0x6ae19a82c082df 0x792149c6050975 0xeb41b741e5848a) (w 0x15ec3c742c180ae 0x140609b85e685eb 0x56c0ac81030271 0x88408d81ca8207)) (q (w 0x15b619f83ee82b3 0x4cc362456f875e 0x92425f4133826a 0x122438687668af7) (w 0xd8e1b184d48aff 0x168e1aa83ad0f5d 0x18261ab83590999 0x73c23e836b0831))) (q (q (w 0x5660db815886d7 0xefc3684623840a 0xed432a43bf8786 0x16402884cd0f1e) (w 0x188c0e784070812 0x178c388872f0b3e 0xd540db811f0912 0x16a41e743b5840a)) (q (w 0xfc41f982ff0036 0x1425086b485ff 0xf3e08f841a800b 0x16a608f86f10fad) (w 0x9de202846904ed 0x18a60e680b70431 0x6dc11180590399 0x190e1a983808c7f)))))) (q (q (q (q (q (w 0x106a15bc399056d 0x1cc41f74695852a 0x148c27a83bf0e1b 0xa341b647af8a42) (w 0x65c0aa428d86ae 0x3dc39941918322 0xa541b841978f5e 0xd4c36683808e67)) (q (w 0x1e962e987a48d9b 0x1342287c2490a1d 0x134a1abc35706b2 0xa3426843598812) (w 0x154027828d8f1e 0x13c1ab848c809f 0x13e27a86c3077e 0x1c3427a828d0d85))) (q (q (w 0x73408a805100ab 0x8943eb863f02b2 0x16341238249036e 0x17cc38585f909ee) (w 0xf042fa85fd0b66 0x90405980f6851b 0x9b427a81850a42 0xfbc078832104d6)) (q (w 0x80c059c3f10976 0x17f438585b3051a 0x8341e085f50be6 0x91c1248243095a) (w 0x2b40b8821a851b 0x174c28c8535081a 0xda43c784ed09aa 0x734183811500a2)))) (q (q (q (w 0x12cc31187d70c7e 0x14bc39785570bea 0x6dc11285e30bc2 0x1a8c1028489040a) (w 0x91c124839d051a 0xf043b785f4851b 0xa3431786370643 0xefe27b85d0851b)) (q (w 0x12362fa840d8bf2 0x143c1c044d38782 0x47c0e8805106a6 0x166427b8245036e) (w 0x17f42d9870d0bf2 0x17d411285f30e16 0x143e26982030782 0x1c2c08c812100a9))) (q (q (w 0x1f5c31f81cd00a2 0x1561238249036e 0x1e340e8811906ad 0x1b0c2a9820b00ae) (w 0x12140db870d09ea 0x1c2c2d9850f00aa 0x17cc2fe858d09ee 0x8941e085f50bf2)) (q (w 0x15612382450492 0x1e3c27a83530e01 0x12cc1e483cb08ba 0x1d7438585ff0bea) (w 0x8942e8853f09c6 0x129434f420b8c5e 0x1e41c0450f8f32 0x101c02884d10a1a))))) (q (q (q (q (w 0x166427d81d10812 0x47c28785f909ee 0x80c1a981b7044a 0xa3402a862f0416) (w 0x141248245048e 0x82e08a835680ab 0x47c146c05903a1 0x17d437785f286af)) (q (w 0x16a22a9c3c10a1f 0x1c0c29f47af840a 0x1e3a381c15902e6 0xefc30347d388ba) (w 0x1542a986a08fbf 0x3741f84055800a 0x1cc407b83f28aa7 0x14642778521100f))) (q (q (w 0x203630385b10a3e 0x1b0a311c6f10c45 0x181c2d88523100e 0x201e22e86d08de3) (w 0x135c01a851f0159 0x203e0db8159039a 0x1cbc0ac86d10de1 0xe02408c48b0bc6)) (q (w 0x2b401dc35f0076 0x5cc29f821b0eba 0x203437886d102b2 0x15641238249036e) (w 0x204e08a86ce901b 0x203240ac7d702b2 0x8942598803073a 0x2042406c5f5078a)))) (q (q (q (w 0x12ea408c2470492 0x86c29b817108ae 0x564407811509e2 0x9240db82250fae) (w 0x17d41e28803048e 0x1aba40bc6070ab2 0x122c25d8457094a 0x17b430382470492)) (q (w 0x17b61ce881709c6 0xe601c80330701 0xefc2f6481980ba 0x17e440b45ed881a) (w 0x12cc40188069037 0x20762fa83c5044a 0x1b0a406c5f91019 0x20761238249103a))) (q (q (w 0x86a40fc4a50d15 0x2b40a984d50212 0xdfc038808906ba 0x14f40d6811f070a) (w 0x1e3c27884ed0a32 0x924112845d036e 0x1cc419383f3048e 0xf14401839d103a)) (q (w 0x1d7411284b30bea 0x14fc26f880d0976 0x17e4303881b0a8a 0x2261ce85590b62) (w 0xfca084c44702e1 0x1c3439883c50b02 0x2261df808882a7 0x17d425983c5100d))))))) (q (q (q (q (q (q (w 0x8942fc83df0de2 0xe121dfc2470492 0x1424193805d0066 0x74436884d70d86) (w 0x6dc019c11f08ba 0x166427b82470492 0x17d41e28803077e 0x1f9a223c2250966)) (q (w 0x142407b805d06be 0x1b4426b85230d86 0x80c08f845d03a2 0x3dc19e83f28ab3) (w 0x7422c0c5230d86 0x1b4440c880d8236 0x1a042c0881b8a0a 0x111c25d4681871e))) (q (q (w 0xf142ac85ad0e16 0x8942fa88030966 0x13dc1238249036e 0x111e10183bf0b32) (w 0x47c0e8804906f1 0x1a04102868f0ab3 0x2cc1d583c5078e 0x17cc2fe870b0b66)) (q (w 0xefc27b8599088e 0x90c0db8225095a 0x80c30f82470492 0x15404482050d1e) (w 0x74230fc005041a 0x115c40f4681823e 0x1e41c2481f8976 0xfcc3f3831f06be)))) (q (q (q (w 0x207c30585b30fcf 0x1bc436180f70b32 0x1174368850d0a46 0x17d440184b3078a) (w 0x9141238249044a 0x1b440a986c2903f 0x1e419383849043 0x174281850b09ea)) (q (w 0x208408d81d10072 0x12ec05983c5078e 0x13dc2cc870b0b66 0x207c2fc85f30bfa) (w 0x6dc11284ad041a 0x91412382490486 0x140e35f84b28073 0xe604482030071))) (q (q (w 0x166401987390b01 0x117436886f109ee 0x17d440184b3078a 0x91c12481b7044a) (w 0x1ce640c81d08067 0x20842c0811b0a0a 0x16cc05983c5078e 0x17f427b85990e16)) (q (w 0x185401985f90be6 0x83424b8391071a 0x90c0db8225095a 0x80c019c2470492) (w 0x14044861f0072 0x5e4410403980aa 0x200c25987d7078a 0x1cbc38585b30bea))))) (q (q (q (q (w 0x178c2f085eb0a5e 0x5c2044c2250916 0x115c056821b0232 0x1e3c25d851f0a6a) (w 0xf140bc804d09ae 0x200c25987d7039a 0x1cbc2ab870b0bea 0x122c2f185e10a5e)) (q (w 0x9240db82250112 0xf403c4089848e 0xc9c01ec38506fe 0x1bc436185990c3f) (w 0x200c40386f18a1a 0x1b0c07b87e69033 0x1ce2291c50d0a46 0x148c28286d102f2))) (q (q (w 0x182c27b85990b66 0xf1440c84bb0c0e 0x8942fa88030966 0xf7a282c76f036e) (w 0x15b2291c05309ee 0x16cc1f8456d878a 0xe431a47398bfa 0x1496292805c8073)) (q (w 0x12fa381c1b70e05 0x155431447df8fbe 0x200c2fc85f309ee 0xe0413c84d48aab) (w 0x74406f8115070a 0x142401d805d015a 0x1e3c26b84ed0a32 0x12cc10c83c508ba)))) (q (q (q (w 0x14bc2ab85f51006 0x181c30284f70b32 0x8943ef8203097e 0xd02056c39d036e) (w 0x1741f98091001e 0x141c01380df01b2 0x1552048c80f0b0a 0x13b206cc1b7044a)) (q (w 0x86401a86d10122 0x13dc2ab85b3039a 0x181c302860b0a2a 0x12cc1e28703097e) (w 0x3640db82250bea 0x74401a805c8123 0x3662768507023e 0x1401c80ad0c69))) (q (q (w 0x8942d4403980aa 0x5d42a0815a815b 0x169a08dc11b02b2 0x24a13cc3cd09ae) (w 0x2fc06180530a26 0x12cc183811b04f2 0x10340db82250bea 0xe3430c8679001e)) (q (w 0x2b435184970b26 0x164c30c40538d0e 0x14c10282030d46 0x1401c862f0d0e) (w 0xb2201cc055073a 0x1b0c029c33d055a 0xc9413d86c480ab 0x2fe1d8848c8127)))))) (q (q (q (q (q (w 0x143a13dc4d30d0a 0x2b434c42ad8762 0x2ec3c840bf817e 0x2ee38683f109ea) (w 0x3c08d86d100a9 0x164c30b84970cee 0x17d440183070762 0x138c2bb85ff0b42)) (q (w 0x2fc24285d10a8a 0x9ec1068249048e 0x1a8401c80050fbe 0xe84083809280ab) (w 0x24e1aa805109f6 0x18341f880871011 0x18dc049862b0b26 0x1f5c0e684bb0916))) (q (q (w 0x1c9c2b3870b0b66 0x17cc2fe84f70b32 0x17d412482470bf2 0x18bc31683b1055a) (w 0x6dc002822500aa 0xf043fb40558072 0x1c2c2d980b28127 0x2fe2fa85f30bfa)) (q (w 0x90c10684ad0126 0x2fa083c2470492 0x90c10684ad0dce 0x1401c82470492) (w 0x2fe02a82050406 0xca08dc5930c2d 0x1408380bf06ca 0xce02a82030072)))) (q (q (q (w 0x12ec19280a91015 0x159c38583a10746 0x17d42fc85f309f6 0x164c34383b706aa) (w 0xcc34986a30c32 0x6dc0028249048e 0x15410182050072 0x2fe3b185f48067)) (q (w 0x1a6408d80930a1d 0xedc05f4107855a 0x18642c98687097e 0xcc08386930d46) (w 0xe400282050406 0x1e34059403380aa 0x81c05940bf86aa 0x22c40440b38c5e))) (q (q (w 0x18dc2c9860d07e2 0x16cc05f862b0166 0x17f42c685990e16 0x92412385f90be6) (w 0xec415685f50486 0x154019862f0c5a 0xe41068005095a 0xc9440584fa800b)) (q (w 0xe8c1d080a9042a 0xce2fc85f30ace 0x89c01cc45d0965 0x89c18086d280ab) (w 0x12d425883ef0e1a 0x22e25f82470492 0x1592054c1bd03c9 0xc9c16440b388ba))))) (q (q (q (q (w 0x1432440bf8e62 0x92412386c2800b 0x12cc0b98216820f 0x814311411b844e) (w 0x122c370863e82e7 0x16cc0cb41e5840a 0x7940cbc2f70bd6 0x12fc123824902e6)) (q (w 0x79631a868d0d66 0x1cbc0e78115009d 0x1b040b985e30e22 0x13e02b8203036e) (w 0x85e2f1872f0f6d 0x15c10181b70d82 0x6dc111879284f7 0x17ac2d9870c879b))) (q (q (w 0x92435986c1009e 0x18d434684bf048e 0x5cc0cb404f83ca 0x1acc25f82470492) (w 0x88c3fd41978786 0x65e0cb868c83cb 0x65c346827b0d65 0x1a4a027c04f0c6a)) (q (w 0x1a1c31784a1076a 0x85e10b82f6832f 0x13c35281970d45 0x65e08f8276809f) (w 0x7320f2c1b703c9 0x6dc11181e50176 0x79625f82470492 0xdfc203841f0351)))) (q (q (q (w 0x12ec0db835b0b3e 0x1d742f184bf0492 0x146a0d4c6c10bc2 0x9de00780bf0ade) (w 0xdfc1c0811f0925 0x1cbc2ce875d0b66 0xd6c2f185e10bd6 0xd9425086970916)) (q (w 0x9ee10284bf009e 0xebc1f8870d0f9d 0x1cbc2d981e51022 0xbdc2f185eb0e4e) (w 0x81425f82470492 0x9ee13d863485ef 0x1ac40cbc467032d 0xf343958249094a))) (q (q (w 0x12fc25d82050e5e 0x18e436085e302e6 0x12ec13b84be875f 0xf341d7869b0352) (w 0x17ac39785770b66 0x1b040b985e30bd2 0x6a613d8639040a 0x1484285861f09e9)) (q (w 0x16cc0f282ff01ee 0x17842f5872f0eba 0x1d9c24581730bc6 0x12fc12382490976) (w 0x18e40d482f7040a 0x1acc027836504f6 0xe8c17d83a4809f 0x180402786a082e7))))))))) (q (q (q (q (q (q (q (q (w 0x17b43ef404f8d66 0x2b6056804e8353 0x2261ce8089097d 0x22431683b10f85) (w 0x22638a804f015a 0x91c12483650a09 0x180410381fb097e 0x18aa056c089009e)) (q (w 0x22410280ad0642 0x1ebc3174089809e 0x22602782250112 0x18dc0d486e70919) (w 0x166440d40ad8d46 0x6dc1df86f109ee 0x92425d8365044a 0xf1c1e284bf048e))) (q (q (w 0x2b40fb82030d46 0x6a6044804f0c6e 0x9240db80bb0d01 0x13dc2d984bf048e) (w 0x6a42fa85f90bfa 0x2b43518203044a 0x6a60448637009e 0x14bc3518365088d)) (q (w 0x18dc05681a90c0a 0x8620f2c089009e 0xf140f2811b01b2 0x14bc2ab85f51006) (w 0x6a4303860509ee 0x80c1b28225036e 0x18dc02780ad0d46 0xd6c01940d98112)))) (q (q (q (w 0xdbc10581068067 0x91c05d870d03a2 0x12fc35181b70492 0x17e427b858d044a) (w 0x17f42d985f30e16 0x1a3c35183c10bea 0x18dc056820301b2 0x1ad2027c04f0112)) (q (w 0x140278089898a 0x6dc110880c800b 0xf340ac86d0815b 0xe642d240d98406) (w 0x6a61a9837e8237 0x1d243878805020d 0x16ac11281b70d52 0x15dc05f881c83cb))) (q (q (w 0x82e2fc88170a8a 0x364144833f0595 0x454026810709a2 0x15d437581cd017e) (w 0x19fc007820b09ee 0x80c291822503ca 0xe7425d84bf036e 0x205205fc04f000a)) (q (w 0x14d4084859f06ba 0x91c407878f0436 0x45402683c50492 0x5642fa80910966) (w 0x14bc2ab86eb039a 0x2fc303860509ee 0x8940db82030a46 0x1361ce8365000a))))) (q (q (q (q (w 0x200c25983c50fa5 0xa62048c2250bea 0x1bb420c835d08b6 0x2442fc85bb09f6) (w 0x100c08384f50ad2 0x46c3548749023e 0x9241b281b7058a 0x12ca048c4bf048e)) (q (w 0xf7c2c0856d100e 0x2fe11285b10bf2 0x1bc14386fd0701 0x744024809d06f6) (w 0x16ec27b8599023e 0x24400c867f017e 0x91c1248225036e 0x24630e8391097e))) (q (q (w 0x6dc30e83910ab1 0x13dc29785f50756 0x13404886070c0a 0x1360278005044a) (w 0x17cc38580330975 0xab42fa8249048e 0x1402686970762 0x1361ae837e8067)) (q (w 0x11ac15785c70e91 0x2461e0868c809f 0x80c20680bf8bea 0x41e3e783f081b3) (w 0xd5c123824902a6 0x17e427b80910d1a 0x17cc38581b7044a 0x42605f85fd0b66)))) (q (q (q (w 0x42405680910175 0x17e427b82470492 0x17f42d985f30e16 0x1e12048c0d9017e) (w 0x14bc05f40ad8406 0xcc04884bf0c0a 0x163508635000a 0x1eba019c2ab0099)) (q (w 0x1ce42fa404d844a 0x1600286488123 0x2ee140830b0541 0x6b40ba82270965) (w 0x13e429d852b0206 0x66c32140bf89ea 0x16342cc85b30f56 0x1e3a06cc6070c16))) (q (q (w 0x40e2d883df0ada 0xf1c084c2290969 0x108423e837e822b 0x1ad20bac2b102a7) (w 0x10a20cdc005098e 0x128434b41cd8882 0x1472105c35b03cb 0xf340ac8249032e)) (q (w 0x814395872d040a 0x9de1028718832f 0x65e13b872f032d 0x8fc1ee834b0801) (w 0x3fc1ca826b047a 0x1bdc12181970c3a 0x65e35986b5040a 0x88e0db82230519)))))) (q (q (q (q (q (w 0x1200dc01b0b0d 0x1aa20cbc19b032e 0xdfc15482b1039a 0x12ec231867f0416) (w 0x12242f0870b0eba 0x66e35a86b3040a 0x66a0e6c6d909e5 0x125a0cbc635032e)) (q (w 0x8f6264819b8726 0x1a3411fc389092d 0x10142e985b70dd2 0x19fc0db820b023e) (w 0x132424f86ad047a 0x151c1b842778d6a 0xa26264849684f7 0x65e0cb82770009))) (q (q (w 0x5d63de859902e9 0xa4413a80711025 0x23c0e783cd02b2 0x145427b84fb06e2) (w 0x15c10181b70b1a 0x174a038c00f06a6 0xf441bc415986b2 0x5660ac86c284eb)) (q (w 0x18d213bc59109f9 0x1343594197832e 0xc9c05f404d832e 0xdfc1248247083e) (w 0x1d7425f87670976 0x174c2fc860709be 0x1c400785450a7e 0x19fc10180ad06a6)))) (q (q (q (w 0x8940db861d0d1a 0xa241cb83890726 0x2fe264859280e3 0x65c00280710099) (w 0x1c61a987b0809b 0xe8a026c04d0c69 0x6e42cf419786aa 0x8ac01c42498812)) (q (w 0x7360e684148073 0xa3620b847f0395 0xb02155c27f0585 0xad436242c186aa) (w 0x166c21242f78566 0xbfe03381d685f7 0x17ca090c1210f4d 0xa3c367430b8ba6))) (q (q (w 0x1cc0994321852e 0x1d3c1f84133884a 0xffc24883fc867f 0x73c23e827a86af) (w 0x9ee08f82950dd2 0xebe20384090999 0xdb21dac11f0b71 0x12c4388859f081e)) (q (w 0x1ff425e43bf8a5e 0x1dbc259424b8496 0x50412b81f28787 0x31406087aa83e7) (w 0xf362e985e0878f 0xf7626b855b045d 0x12d21ffc4050d79 0x9cc17144018ede))))) (q (q (q (q (w 0xb8e385876684e7 0x12c21c1c7b50705 0x116c1e7840d8606 0x103e19283a4879f) (w 0x10c220fc46709e9 0xf043d644258296 0x123621a8498888f 0x17d2249c0e70105)) (q (w 0xedc1b744d38782 0xedc25a44f386aa 0xd0e18f83428a0b 0x12fa0d1c1a30299) (w 0x1dac3f440dd81ba 0xa2c20384188a0f 0x142e23284bc8517 0x143e09781ed0486))) (q (q (w 0x47c13d847f0dd1 0x144e12c808084f7 0x1e2a28ac0730c85 0x16f413d451986b6) (w 0x3ac040427b852a 0x148e264823e8a43 0x73a13dc05704f5 0x1fa2295c1190372)) (q (w 0x1cc1c0453f84a2 0x7ec0da854880e7 0x151606681d68a83 0x151212ec4a304b9) (w 0x32c05745458476 0xf361e684868a8f 0x13841bf4549880a 0x78c231876889c3)))) (q (q (q (w 0x1b4a2aac2450d92 0xfbc1f8833d017a 0x157c3c740bd8ada 0x1566112822b049e) (w 0x167a2adc45b0f3d 0x13541ac80ab037e 0x13bc27c86c30a3e 0x38401a80b70332)) (q (w 0xe840cb84bf064a 0x31c05740ab8b3a 0x2de1d484a901ca 0x167a063c36106c5) (w 0x1d740a941978822 0xd7c09941538b82 0xe14235847d06ba 0x17043ae815306fe))) (q (q (w 0x7c40d181ee8267 0x193c280866c82a7 0xb7c15582e08347 0xd7603383788557) (w 0x12c21b0c12f085d 0x6c1a04363876e 0x135622d84b08683 0x1062277c451082d)) (q (w 0xfc227cc4870dc6 0x10c3f140f381e6 0x1c2c380451f83b2 0xa441b6455f8eba) (w 0xf2c25a42918792 0x136e26d85968acb 0x15a625f80e30701 0x7522b7c10b0255))))))) (q (q (q (q (q (q (w 0x105c2c0c21f0226 0x161e22884050f32 0xdfa2cdc2970ec9 0x136e1a983c109b6) (w 0x108a2d0c2330f99 0x169623684bd032a 0x169e024821f03ad 0x1f8a0f3c1b503cd)) (q (w 0xa322d4c0070216 0x150a146c72b0e5e 0xf0a2dcc38f00ce 0x43409545bd843e) (w 0x170611284b2821b 0x54a2e3c06703b1 0x17463f1851f000e 0x14822f6c3b107dd))) (q (q (w 0x1d840184521808e 0x102e20587a28bff 0x1321dac2050769 0x100c3c1460d8386) (w 0x1360a8804c8c2f 0x11da2acc22d0ab1 0x48223ac475005e 0x110c2ee412188aa)) (q (w 0x17760e1804c88ef 0xc22aac1bd0aa9 0x4c0b54619834a 0x188e009816c8c3f) (w 0x7b20d3c0ed034d 0xc241a646298282 0xedc34943298652 0x1052049c0930d0e)))) (q (q (q (w 0x11c057462b8806 0xd4c18584b0808f 0x18f40de863a8617 0x176e20285da8c5b) (w 0x173a317c14903d9 0x12ec1d08199064a 0xc963858567097e 0x1e2231dc4650eb5)) (q (w 0x4fc0b4463f8f8a 0x9140de81e8827f 0x9140de855083d3 0xad422e83408aa3) (w 0x12d41f782970182 0x1eb43d5837f0962 0x16342cc852f0b66 0xd4c30386050c16))) (q (q (w 0x1e3a1a0c3c10dae 0x84c1d145358a6a 0x3ac0234213896a 0x182e0048080808f) (w 0xf6e1ec83db0045 0xabe157833d0591 0x7c421781a70855 0xb2603181d6834f)) (q (w 0x62e0c5818903b9 0x8a19ec40509dd 0x72a277c3d707aa 0x5ec1ee467782f6) (w 0x1a8c1d686988d03 0x1a4e0ec87fe8d0b 0x13ac27d82110895 0x10ba108c6070c0a))))) (q (q (q (q (w 0x179a0d5c42b0356 0x1c12225c46509ba 0x4f400644dd8866 0x10e41c684988d33) (w 0x8e411b80228d47 0xd4c1c184868473 0x107e234841e8707 0xde235ec19d0365)) (q (w 0x6ca370c38b07b6 0x3c37f46e78306 0x145c04746eb8412 0x23e104800f091e) (w 0x1f8c036801d0255 0xb1c1a182ca8a2f 0x34e069806c858f 0xba419c830f0509))) (q (q (w 0xba629484ec8597 0xd0e23984710061 0x95e12c82570061 0x7d2239c1a70fd1) (w 0x6bc0b3452984b2 0x1bc61d583768ddb 0x772052c0a50c61 0x7042e946318252)) (q (w 0x4fe092813e8dfb 0xb2601182390591 0xa6c16d83090509 0x7c01082408613) (w 0x1bfe3a384148483 0x1ab42028701897e 0x181c2dd841a8e07 0xac433f470f897e)))) (q (q (q (w 0x112c35647158d52 0x1c5431d444b8d52 0x18ee1f386a90d5a 0x176c35b47198d6a) (w 0x1ce624387318d5e 0x1eec35a83e70e01 0x1d3e1a986648e03 0x1a323adc23903a9)) (q (w 0xf9c20a476186a6 0x2ba3b1c72b0d6a 0x1433747698192 0x16da3b7c5230ed7) (w 0x13432546ef8dde 0x192e1f386b4809b 0xa9a0c6c1270319 0x17523c1c2d5061e))) (q (q (w 0x175615182a70012 0x178a3c2c3e70965 0x1d8e35984870ec6 0x1cc23b4c0450ed1) (w 0x12fc30387270912 0x10d421246ef8dde 0x16ec3938738884b 0xde2398c4bf0c0e)) (q (w 0x1c6239cc3a90ed2 0xf840184791886a 0x192c14387028f27 0x184a381c4a10486) (w 0x102a3cfc74f0f66 0x13431b47a38f7e 0xd4419c404d8ce2 0x19ac0d1862686a3)))))) (q (q (q (q (q (w 0x1aac28086388347 0x1c0a280c6b10cc2 0x12c435a4637894a 0x1eec3c047038a5e) (w 0x1c0a3c0c6b50c96 0x1c0e359876d0c96 0x184a3d3c23903ad 0x183432047af80ea)) (q (w 0xd4c34847b18cca 0x1aa423286ac8f6b 0x1f0e01687da8f6f 0x19323e6c3d10ef1) (w 0x39439c47d3823e 0x1762072c3a907fa 0x19b22f8c65b0be2 0x17c42aa85db8bb6))) (q (q (w 0x19cc2aa86608fbf 0x1cac385854b0fbe 0x121c2fb85e30bc2 0x197c12287308aab) (w 0x1f7e2aa87318ce2 0x1ac433084650d91 0x2723f3c6730d56 0x124e05085cd0926)) (q (w 0x176e2f882450bb5 0x1fde33982450cc1 0x176a314c6290061 0x12243fb85e30e56) (w 0xd743ff46ef8dde 0x17623fdc6ef0bee 0xe2c2fb47fd8e8e 0x1fee39886ef0ff6)))) (q (q (q (w 0x18b2402c2450ca5 0x89410d462d8dca 0x8c0c6800c8dcb 0x63603480610472) (w 0x1c218877b0019 0x10f422082cd0b6a 0x19bc30085de900f 0x51c405c6b30c03)) (q (w 0x20361668431001a 0x10c02f81ef0fbd 0x10f41438807101a 0x1e4a403c441059a) (w 0x1554026479387c6 0xff402380ff03de 0xb5c21e82870752 0x1df422082d5059a))) (q (q (w 0x1343ff86ee8aab 0xf8c1f080310292 0x10c4403876b0aaa 0x1104166843d050e) (w 0x136152801f0ef2 0x19c435784050421 0x14bc3c28353090e 0x12ec30386050e4e)) (q (w 0x118c32586b50d1a 0x1ea4006404d809a 0x2043e183a88423 0x84421381f5008e) (w 0xd7403480610fbe 0x1bba023c28706f2 0x3410881270d26 0x76a0fac5cd0d66))))) (q (q (q (q (w 0x16d409381110302 0xdd427781f5084e 0xb5c21e8287008e 0x11e0268441059a) (w 0x1f7c108842703d9 0xe9c1bc835d00c2 0xb5c21e8287008e 0x11e0268441059a)) (q (w 0x7bc0a541118ed6 0x3fc03580070086 0xff43ed80fd005e 0x1ae16a82d701ca) (w 0xf8401881490ff5 0x1104143806b07c6 0x7b43fd406b887a 0x4443e6827500d6))) (q (q (w 0x110416b8287008e 0x1c0a023c637009a 0x1bfc25d404d8756 0x192c143806b8f6e) (w 0xa8c21b80e58f76 0x44638585de81fb 0x121c39841498bc2 0x176a0a4c66f0292)) (q (w 0x1fa40a4414b8e8e 0x76e143843b0303 0x7bc0f680430d31 0x1c0433782450cba) (w 0x76c16b843706f2 0x75207ec0fd050e 0x1eec03541db8252 0x11c02680fc80d7)))) (q (q (q (w 0xac23d40478c6e 0x19743b3866e809b 0x11e252804681fb 0x193a0fac0430019) (w 0x6f42cf42118f3e 0x48e174812284eb 0x1902023c4a1008d 0x19d2152c665044a)) (q (w 0x1f62166c6890f16 0xb541fe42e9837a 0x32c22c42d585ae 0x8640c981708197) (w 0x3ac1d441718436 0xf0433240eb81de 0x191a077c6730cd2 0x19220c9c66d0c1a))) (q (q (w 0x1a2a10cc66f0c1a 0x86e358869f088e 0xe9e28087bf0fcd 0x1a82213c07f0061) (w 0xa2222cc6b50782 0x52c07e447b872e 0xb5c144414b8e02 0x155602382a30a03)) (q (w 0x7b409784a50895 0x17c436481a28bb7 0x17cc2dd87bd0e16 0x4442db41a38bf2) (w 0x68c25880ef082a 0x192c3dd83a70f6e 0x155414385db094a 0xa8c21984390c6e)))))))) (q (q (q (q (q (q (q (w 0x1ff40c94111808e 0x148c088419381fa 0x60c0c641a3808e 0x1a401181d502fe) (w 0xa7c11c82d706f2 0x49c006418d8222 0x6341ba84ef03ba 0x11c21c82390b9a)) (q (w 0x10e43b58111053e 0x1c62093c1a3008e 0x49e1438127094a 0x106a0c6c0eb0101) (w 0x16ec29787850b02 0x1ad407e86070c0a 0x1841ae818d03de 0xa8e1bc84a50c96))) (q (q (w 0x14bc20d81130f29 0x1fdc30386050b76 0x1294325870f01fa 0x764089856f03da) (w 0x10d414382a306e6 0x2ec15083130042 0x51c0fa40bb8866 0x64a151c1ef03da)) (q (w 0x129415181938c96 0xac08042a386f2 0xe44134826b0366 0x2ec12082a30922) (w 0xa8400f80210626 0x68c0938433086a 0x11c31b82870222 0x169436940478942)))) (q (q (q (w 0x178c388821a8177 0x1acc3b18487080a 0x49e29787848223 0x1f8a0d1c3c10d15) (w 0x8cc17f4241872e 0x11e25480468547 0x18e216bc4590d19 0x1edc25d43a78fa6)) (q (w 0x15561a9878a88b3 0x202a2c0c5d703dd 0x52221ec43d0c52 0xf8c018843d0c5e) (w 0x10f6252828707c2 0xa1c21d81810881 0x44614e81108303 0xa1c252843d0302))) (q (q (w 0x128425480470c6e 0x5260f781488877 0x17541bc838b031a 0x10f614384a10ed2) (w 0xa1c21e80eb0291 0x128425284a90012 0x2dc16a82810752 0x1ac20a4c0090502)) (q (w 0x12a40c042d5880a 0x52408884a1094a 0xa1c21d84a50942 0x1602088c0470c6e) (w 0x109407241498b26 0x1a7a072c27f0016 0xcdc23c41818346 0x6341ae82188347))))) (q (q (q (q (w 0x10940a481ef0922 0xa743c881a3087e 0xa040058009050e 0x176410d414984fe) (w 0x12cc2fc85bb0b1a 0x8409581d5043e 0x1ad432582a70432 0x5340f6418d850e)) (q (w 0x3940c68433029b 0x10d431d40e58016 0x52435a80e50872 0x52614387930346) (w 0xac017852307d1 0x904144418d8292 0x10fc095862f0326 0x10d403541938042))) (q (q (w 0x192c14382a70326 0x52400580090a02 0x52c35a406b831a 0xac03583e88297) (w 0x44431b8149005e 0x1ae2548047094a 0x2bc39c84910195 0x7bc21240af8752)) (q (w 0xac07584790197 0x2be21f80af005a 0x5263b4854703ad 0xa1c14e8791015d) (w 0x2c254800904fe 0x1e0c1ab40af8502 0x32c21f40b7816e 0x10d40f7814a8197)))) (q (q (q (w 0xac07584790196 0x32e14385d5005a 0x1dac0a4802b01c9 0x32c21c843308ea) (w 0xea425480af016e 0x44425284a100d6 0x24005828104fe 0x112a023c637008e)) (q (w 0x18d4354865d026e 0x2be21982a680d7 0xa1c25283ab0f01 0x1c0a05bc4a1008e) (w 0x128402383ab094a 0x12a42da82188197 0x2bc15083750016 0x2dc0658433086a))) (q (q (w 0x6b2023c0470626 0xdda05bc4f50a76 0x1f400640cb87a2 0x19bc364865c81cb) (w 0x44612b81ee81d7 0x179a0a4c11f0679 0x52e2e186050a1e 0x636395852f0b0d)) (q (w 0x31419182f504e5 0x1e64224830302ee 0x16ec31f833d08ee 0x1814275852f0c0e) (w 0x116c20a41938976 0xf1c25a41a3852e 0x5fc086421b8796 0x32e1c380ca821b)))))) (q (q (q (q (q (w 0x15920bfc3c509a9 0x10343154241845a 0x9ce297872b08b6 0x105213fc3d30631) (w 0x11b42114281860e 0x6540aa4135826a 0x63e0c884bd031e 0x146a084c3cb0211)) (q (w 0x1afc3cd4191822a 0xa8622d81a3052f 0xa5e059845d052d 0xa9e23582b50841) (w 0xb1a0a5c18d0295 0x4627385850022 0xad632382250cd9 0xdc20c8c0550321))) (q (q (w 0x11f414842f58392 0x64c3d143578ab6 0x64e33e84650976 0x167a0e4c1c90ee1) (w 0xdae395872f06d6 0x174a1e2c3530ca5 0x1bf426643c7836e 0x4a43ad43cb8c12)) (q (w 0xe3c1ae43d38046 0x33406781d687d3 0x33e2528458819b 0x1acc24385e10e16) (w 0x4ee09d86ec881b 0x13ba0edc1db0045 0x6140b3418b8316 0xc741494167830e)))) (q (q (q (w 0x2840b181dc830b 0x1a2439f867482c7 0x6060c086b0830f 0x19720eec1b104cd) (w 0xa0213ac76104ea 0xcc417942818606 0xc2e1e0830a8527 0x1992210c4650cf9)) (q (w 0x1dec2da4423900a 0x1d5c0c685c2884b 0x10f6085800c8877 0x75402481130e89) (w 0x14ca224c29503ae 0x125a232c1b704ee 0xe44249446b872e 0x52c356447580ce))) (q (q (w 0x19fc14a863a8297 0x7d42da44778d1a 0xf441c483768927 0x12940a586b487a3) (w 0xac12c814c8297 0x52c252806a829b 0x1edc21d81928297 0x1eec1ce86ad0d6a)) (q (w 0x10340a58439094a 0xb6016804c8297 0x1ad2026c14b0431 0x13421c84a508ee) (w 0x1edc3ac404d881a 0x17042fc87bd0cfe 0x129432586ad0c92 0x64e35a814b0cde))))) (q (q (q (q (w 0x10ee02384a508bd 0x64c21c876b0196 0x1aa4206804d0296 0x32e13b836c809b) (w 0x75a026c4a10099 0x1b20a5c4810dba 0x33a022c0450192 0x1aa435a868d0682)) (q (w 0x80c13d40c98d42 0x13241cb849c819f 0x9ee26484948327 0x75a1a0c0c9009a) (w 0x5bc30e447780be 0x12841a0416f8ec2 0x127601a81708683 0x115a26ac1b70dc9))) (q (q (w 0xd54055445788d2 0x167c3dc814a8157 0x3220a5c7110a5e 0x6740a740c98942) (w 0x195a0cec16d02d2 0x3d41f844e7837a 0x13ae1a9875e81eb 0xf0425f86d50f55)) (q (w 0x9de13b878c8a03 0xfce1f987370fdd 0xb7c16e830f0699 0x12cc2288180869b) (w 0x5040b5450f896a 0x14ee19482848a67 0xc621a0c4a90681 0x108433d454785da)))) (q (q (q (w 0x159621c861e8843 0xcd62158335085d 0xcbe198832f0851 0x160621786190851) (w 0x10bc21481a508f1 0x10be34a867c834b 0x161635881810f8d 0x1b1a2d2c4c50e41)) (q (w 0xcf421745cd857e 0x18d4067867e885f 0x1a343b080cf8c3a 0xc5405745d58c92) (w 0xccc19b8428815f 0xcce0c084ea862b 0x11a19bc5170b69 0x1602057c341015e))) (q (q (w 0x11ca28bc32f0506 0x11c24c4473828a 0x19c0c583910d72 0x10a20c5c39106ba) (w 0x3e413345818506 0x19341da86388baf 0x17c615d82848bb7 0x1a7434385550cf1)) (q (w 0xba6174865e8aab 0x1f3a30fc4050f2d 0x19ba043c0db010e 0xc7c04340db84ea) (w 0x6a432183ef07e2 0x1d742d983df0f56 0x17842f587270e22 0x1dc2043c3c10bc6))))))) (q (q (q (q (q (q (w 0x1dc1c041a9852a 0x36c3b64275899a 0x7ec32440db8f76 0x49c2f1431f8cba) (w 0x4bc21641278912 0xdc06086ce899b 0x13b406382788c53 0xa040e2822d0b3e)) (q (w 0x14bc20287890f32 0x1cac19e81190242 0xc2615d8308838b 0x18de03d80f90131) (w 0x2616180090105 0x20c092813d02d1 0x2231dc00d0587 0x260a7802f0056))) (q (q (w 0x18c611c86310045 0xb7c16e80fb061e 0x99a320c0130a86 0xac0d7816b0e6a) (w 0x7ac0a74647805e 0x7ae323816b04ce 0x193604983ad0d35 0x193e34686cd0d65)) (q (w 0x194e0378399071e 0xb6a32bc8090d2d 0x6bc0b5465f868a 0x77401141438286) (w 0xb7c16e830f0472 0x342a182bb00c6 0x194c03d80ed01f2 0x1ee21b8013027e)))) (q (q (q (w 0x17c196873b0105 0xc415e864105be 0x4c21b814300f6 0x6c40f5407b8ca6) (w 0x7d414d82390046 0x20c0d7853283d7 0x7ac16e82b90062 0x18c04a82c303ea)) (q (w 0x1ec329801300be 0x4940a080088107 0x4c0d7862302d6 0x26329864100f6) (w 0x4a4011829f0c9d 0xb84003807d033a 0xc415c832b0c76 0x190407d87250012))) (q (q (w 0x1bc00980830a86 0x193a004c07b0ca6 0x3e42dc806f0e4a 0x752004c0090ca6) (w 0x20e092807b8476 0x2561a9864d06dd 0x7ae34683830d65 0xdec1f483130f4d)) (q (w 0xb8632982c380ce 0x2421c806f0c9d 0x3ec2a1400985c2 0x14ec16c42e180c6) (w 0x8ec3bb81db0536 0x17c1708083001a 0x76e0098009013a 0x36c1a982e90ce1))))) (q (q (q (q (w 0x131424f87bb0d1a 0xaa411d84a304d2 0xc40f981af0576 0x20c00680f90572) (w 0x4c04e805f00ce 0x1aca174c0090b92 0xc3e24f80db81b6 0xba439a82530aca)) (q (w 0xc40f981af0576 0x342e480f90572 0x27402f80670106 0x76e0ed80090026) (w 0x4ee092813b0061 0x2541f880930d21 0x178c2f587110b66 0x1a1419f809485d3))) (q (q (w 0xba4243432b8d1e 0x1ddc174c6a10656 0x4c04e80670092 0x76c00485c901e2) (w 0x6c4311432b8e4a 0xd14011832d8252 0x4c21b82bd05be 0x19c06442df85c2)) (q (w 0x240098777013a 0xcca16fc32b05be 0x1a8434686a907e6 0x6840118311089a) (w 0x5ac19d81290c32 0x3c402482ab033a 0xc40f981af0552 0x4ec00682bb0506)))) (q (q (q (w 0x19c0ed82df01f2 0x27402f877705c2 0x67600485c90026 0x6740d0c43905d1) (w 0x1ddc00682bb0192 0x76c07880670092 0x172407c82df0276 0x24009809d00be)) (q (w 0x6760d0834c8277 0x4c21b81430061 0xb7c00485c901f2 0x684064819c8343) (w 0x3c40ed82df0276 0x1ddc2e4804900ce 0x2760048013013a 0x262064c2590bad))) (q (q (w 0x18e004806301f6 0x3260ae80c9029d 0x178c38882d706dd 0x1a343598353090e) (w 0x2741c78399072a 0xc415c865e8277 0x24c1f8414f8536 0x1a6c1d683f0833b)) (q (w 0x17ac2d9819d0d22 0x103435086b3090e 0xe541c7809901e2 0x124004809d0732) (w 0x17c00640998276 0xb3c19481d7050a 0x4ee11d839505a6 0x10f432380c9029d)))))) (q (q (w 0x8ec04e805f012e 0x494009816b0132 0x18c31181290046 0x36a064c0990eea) (w 0x574294849f0946 0x20c006814f03aa 0x6bc011877500be 0x2400980c90362)) (w 0x18c04e838f0732 0x41c0990476 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,123157383282747),(4,905323042246434967),(8,970644126259063710973891510296),(13,185272809914396),(20,222656339492894),(22,16040902815),(25,22951829571),(28,208915598319661),(29,22951452691),(30,12618824985600273399832),(32,127242468005662085500534803),(34,116558635663509),(35,129758010237125),(38,128108541468858),(39,56631426146377),(41,1477234009393668104),(42,208915598368813),(49,905323042246467737),(53,128658296979624),(56,66526158192662),(57,188021991530521),(61,16980025508),(65,8560325188628593844377),(67,1697925785505669166),(68,17249017980),(69,945901050953964750971962089500),(71,4464440851152175808532),(72,4612122918172737576992),(73,1008926177526521949),(74,841875397305817554864799653908),(76,9298194951576975909017),(78,972888032578707609),(82,27505866598602031528951835),(84,1396148323836420118),(85,1032557449275371911914776444949),(86,93090424327064095132295193),(87,1121524415018467525),(89,1603350193733214249),(90,188029240533074),(91,351307712057147422),(93,945894392675266641073564532764),(94,7139717694815054989658788267917342),(95,136904298897561),(99,218259165700130),(101,3615976216347537866802),(102,12148023453),(103,7379454317789807525941),(105,995412076083191954),(108,1724931989771558937),(110,25635856415),(114,873798943896707223),(117,210019204644974),(119,9298167936026860560442),(121,1585320401322631193),(122,1585320401322614809),(126,25637109942),(129,15497012487297430003756),(131,871539107502585583910743408664),(132,1711436583582261277),(134,11476992165),(136,13825925270),(138,1711436584387567645),(141,136904701452441),(144,195720250826797),(145,22971509232241996432949276),(147,1053911040402096184),(153,1860043275650801689),(154,196819493969961),(157,76472564918916120432623769),(159,8560329681232299581576),(161,1044962118888398984),(164,1603350194001715241),(165,126037194979183609986588754),(166,1035928530884771999),(169,1035928530884771990),(171,15200369340858342080520),(172,124824616492546812467724306),(177,576945347238037414245242708116),(179,851275448671584392),(183,188030716919960),(184,6369414459848786694579663816376346),(185,1558295504352813082),(186,231454580465737),(191,208915598680141),(192,9298212978621948969053),(194,495449840583925813),(195,13208904701251989389396),(197,1121516718034165913),(198,229260322119787),(199,14094645568593279131684),(200,114852564986300248894201915),(201,136904768757913),(203,1878060973500547109),(205,140754200305865),(209,1603350193397997645),(210,1053969871657353414),(211,1044962119962255526),(212,544982289659535380),(213,1044962120566325414),(226,15385147566257502584885),(228,36573142359167619555549221),(230,486442641329258546),(238,855787294904623264),(242,2072666),(243,11437233557519181594646),(244,1396148323769171990),(245,136353669496854),(249,100617059377302),(250,106663500767381),(261,2072659),(264,12618527811805132292154),(265,940939006552386073973334958131),(267,4464364296557258154004),(268,12483723432),(269,1711554783766814749),(273,11363577187812560371741),(284,13691756725),(286,16711950537),(287,140754200305877),(288,1711436583582212125),(292,229253677752355),(293,14094708618988599263279),(294,25636036639),(299,13825990839),(302,1139515721300426910),(313,229256563843149),(314,14353107165502998241314),(315,29622077164319029198209049),(316,29017651170518961221894172),(317,16712007905),(318,128451984265228652957433923),(319,71334925378498971968291012),(320,195719647174733),(324,16711950552),(325,195717969240100),(326,15385070979222629425188),(328,12544348966810664149065),(329,1076488967493869762),(331,4612149942521025634345),(336,563003836001329229),(337,117110539198617),(338,7822257255747976593469),(339,196819494387791),(342,4612122917623183138869),(343,12101528036446701166600),(346,8633913994991197044797),(347,1153058409308299417),(352,12544222869319833788441),(353,972894630990749849),(355,101561870344128554710106120),(356,112162334146713),(357,8781650092016235233475),(358,12618608890893283524690),(362,138554169589859),(363,138553499222109),(369,27716444215),(378,102761830983068566870712357),(379,3800349060048760324114),(381,1544791303614152742),(383,117110606307481),(388,8560329694428586860680),(389,4612172461069723934770),(391,9335169520462686798006),(394,127558852796623),(398,1878054926186668085),(399,100067638714425),(400,3136257265096450080786),(402,124825502044371834347601950),(406,8560194573243746951321),(407,127558852665547),(410,127558852665510),(411,7822234731155253559442),(414,195721459228708),(416,136904634491092),(417,131407411994782),(424,589327166737026156099416948934),(427,13135613073079688339529),(428,26374594578),(430,990910679572979865),(432,127558852591655),(433,1711436585126027349),(437,126034132639500296744484900),(467,1135006073419169829),(471,26106159122),(474,544994935116832809),(479,15385147558010427162674),(481,68727597793340),(482,116560447037494),(483,1860040527677186101),(485,124835942883499305475727394),(486,66527030820914),(487,14021128846211247677481),(488,1121520016971964612),(489,112162334122140),(493,123709890928812),(494,2804179850670448672796),(495,230905831235613),(498,15034212570),(499,15704498285),(511,544994384287301682),(512,68727597662268),(517,196819762864198),(519,12765646848598930481178),(527,213862461562910),(528,1053968770064572488),(529,954865387798429759),(530,99517077971092),(531,927842140230459543),(535,107603031922717144818294820),(541,138554103259333),(542,106663836426386),(547,1531292599292960836),(548,6936790977129120153673),(549,15705358374),(555,114852565049366588005195806),(556,25637503206),(559,16913375466),(560,119860995194963),(562,29621818896383502203658265),(565,140754200305817),(569,127558852468905),(570,75263491403740715653734536),(571,103366240968851),(573,16711950489),(577,237501088940082),(582,136904701575337),(585,873797844787806359),(589,1153058407294771353),(590,52178243255081260601996605983754985491),(614,1071984270166769703),(615,3984938119419493122068),(616,216058464321554),(617,14020088499304699224117),(618,11585118260682169860122),(619,220457182003228),(620,224855362748446),(621,563009333559468102),(622,139104932913353),(623,3481897),(624,66525956980792),(625,3547445),(626,3383487),(627,53881573171255),(628,274854729019061322292947943452),(629,50583239704596),(630,217708402933788),(631,121510733455532),(632,222656205258780),(633,1531292598890307604),(634,213860246470686),(635,3449141),(636,66527030706212),(637,231453774987314),(638,235302065684530),(639,12550840484),(640,563003285440020500),(641,196271215050812),(642,1711436583985127484),(643,127005875314809),(645,210013902397502),(647,114857251076368393546211388),(648,3318039),(649,860288144343490706),(650,188022192857113),(651,1044962120767660190),(652,188023401308233),(653,2878034383708946268188),(654,2072682),(655,954862637811957911),(656,10403119255),(657,16711950549),(658,25390246315180194898550802),(659,3318049),(661,1387139475112747028),(663,3416445),(666,164382088986652),(668,3514715),(671,127006143865001),(672,544968543952085028),(673,7969898756287098986644),(674,139100368937117),(675,71334740911058234872725699),(676,66527634800690),(677,3383607),(679,3449143),(680,1544767111539646486),(681,1585320401322893343),(682,12618608897491159548000),(683,3416379),(684,309507981736482249234144673822),(685,1603350193397932105),(687,27716632655),(688,2877975834164675854366),(691,3383643),(692,210029672808479),(693,3252549),(694,1585335794821341257),(695,94569275646117),(698,3449161),(699,3481929),(700,3514697),(701,25636069407),(702,3219787),(703,66524413362231),(704,1071984270166810819),(706,76170960720871006223040618),(707,1711563583618261099),(709,544986138151632969),(710,3449173),(712,3514709),(713,140754200207513),(714,188572754477088),(716,3449175),(717,544986138151632973),(718,3416411),(719,229254751731762),(720,1720477874140872864),(721,1531277205727518793),(722,139104932913321),(723,12147204117),(724,954862638013374616),(725,136904701550793),(729,3514721),(730,99517077930132),(733,3449189),(734,103912238424172),(736,1711436585125765173),(738,991342),(739,117110136406169),(740,7969898756287098986646),(741,3187055),(742,1040451924338966723),(743,4095654622004349616158),(744,69521056871586679282237592),(745,227055728476210),(746,954873084246294680),(748,195720318378052),(749,76168968220261088685293666),(750,3959857193),(751,25637077051),(754,563016481123303480),(755,196819762864166),(758,1585335794821455952),(759,89464975092337560468619289),(760,1040442578087477443),(762,1711436584052023349),(763,819747501359702073),(767,8781695141206379839646),(768,12483739769),(769,188021186420761),(772,213860716535842),(773,107212988154007),(774,11274772533),(776,14295670941),(779,4612172463818167459913),(783,481930244065255449),(788,22972025817643301749407765),(789,195720318345284),(790,102266796671027),(791,127006345191599),(792,918833841128571028),(795,7416352313389708640403),(799,68726859587676),(801,22951927830),(805,16913350765),(810,1531274456545771597),(811,22953017366),(827,93091309752765234681323556),(832,4021732515179359797276),(849,136903493492905),(861,99517145047188),(862,97318323159207),(864,206716306628633),(865,215509513912350),(866,2877989338365145890834),(868,210014103363639),(869,8523328114390203310142),(871,2804202360970796040210),(872,216059135492124),(873,2878034374362090684444),(875,56631023542345),(876,3481957),(877,3984938122718229372978),(879,3481959),(880,1013427025690697876),(881,3088741),(883,97318457376933),(884,1603335349118509092),(885,4464440851153048338457),(888,118761551593565),(889,12281241623),(890,991294),(891,8120680504),(892,56630352355390),(893,23019241534),(898,16980582632),(899,1711436584387829820),(900,23958855736),(901,3383679),(902,1720568578212331599),(904,3416405),(905,16980582616),(906,15436677191),(907,8560329682332281020552),(909,127005875314838),(910,3121529),(911,563016480049299512),(912,140754200354985),(913,1153060605579927712),(914,136903694819497),(915,3449209),(916,990910679573176521),(917,3416421),(918,8121073720),(919,3416373),(921,1531270608053674004),(926,12550856854),(927,196819964190793),(928,3121493),(929,37782326334113491792052260),(932,25636429903),(933,11363446581224343371796),(934,846776247627620519),(935,116560715472954),(936,25637085334),(937,855787295038840992),(938,27505239355246035083657239),(941,13691691172),(942,3383639),(944,1736787),(946,544986138151632964),(947,25636069431),(949,123157786034344),(951,1121513417687335080),(952,544982289659494420),(953,66527702040612),(954,16980025492),(959,196271215050844),(962,208922913775676),(963,1724929240522702916),(964,208915598762076),(965,188023401234505),(967,213310356422684),(971,441397847418920985),(974,180324806451208),(976,25637150830),(978,486442641329111076),(981,186923151433748),(982,186923151433796),(983,837753097467387927),(984,954865387664900180),(985,188021991727129),(986,138552693194835),(987,15705358447),(989,15705358435),(990,3449191),(992,32439351566358),(994,3121262),(995,68726859595868),(996,7969952806079697199240),(997,188022595706905),(999,2877899259225504448536),(1000,117110606307475),(1002,2809966),(1003,11363464597822077575204),(1006,1531274456948449353),(1008,12282224793),(1010,141299929243814),(1012,127006345191593),(1013,1153058408301666473),(1014,1013420428419604630),(1015,25636462695),(1016,136902687924377),(1017,1711436585126076507),(1018,130857454854215),(1019,1135009372893577279),(1020,22951977030),(1024,1711436584051974173),(1025,1711436584387518493),(1028,22951976982),(1040,63477776516424547395729029021087006744)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2458785 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3260ea815f03e1 0x7540b0825d04cd 0xc3a06dc0970476 0x7540b0826704aa) (w 0x25c11d80c901b6 0x99c129830e8193 0x25c06481af03e6 0x26404187750476)) (q (w 0x2741c783990012 0x20c21b832c8107 0xaec14d82da812f 0x4ec3ba805f001a) (w 0x4c21b813f013a 0x18c04b80230106 0x20c21b83088133 0x18c04b80230026))) (q (q (w 0x4c21b813f001a 0x25e23b80638106 0x1e142f9870b01d5 0x1c6c23184710d6a) (w 0x18dc01880990012 0x10dc0a1806300be 0x8cc10f80130106 0x17c31b85ff012e)) (q (w 0x4c21b814300c6 0x6c409640098106 0xbca031c16b02d2 0x168c3464083865e) (w 0x25e1cc83910cfe 0x2d204cc4a30cdd 0x165c1ad84bf0486 0x161c04440b58c0a)))) (q (q (q (w 0x25c24b852f0e56 0x11ca04bc0b50e22 0x19c21240b5886a 0x7b403786430d1a) (w 0x25c28e40c983de 0xd640d182e481b7 0x37c03c850d0afa 0x13ac321803b0646)) (q (w 0x163c36c85890eba 0x159c1d083a30f56 0x343d582710b12 0x124033805f0d1a) (w 0x77c042835b0b6a 0x36c35a83b1012e 0x90c3ae80c88077 0x17e3d585010b12))) (q (q (w 0x14140f684e50be5 0x75c0ec821f087a 0xec4346805f0092 0x17e00580070d6a) (w 0x19c0ec843d0fc9 0x2c02f82ff0b26 0xee06d803b000e 0x171c24c815f0fc9)) (q (w 0x17e17f85930722 0x1a3436b80b50d51 0xec3f8867f00be 0xee06d86b50762) (w 0x1aa436b87f10cfd 0xeb4348405f875a 0x1e6049869b0d4a 0x1182049c3b301e9))))) (q (q (q (q (w 0xa54341409786a6 0x36e27983710193 0x6aa06fc4a50a1d 0x10c19b400b8016) (w 0x69c0f640f58b6a 0xdc1df412d828e 0x4ee1d7859e806f 0x142401b805b038e)) (q (w 0x304182878f09ae 0x1414258836d02f6 0xde297871106aa 0x16e26483930fd5) (w 0x3d2055c0ab0975 0x53e0f681ef028e 0x166402980330d89 0xeb436b40338aea))) (q (q (w 0x5763ea880880a7 0x19fc30e849b0c69 0x12ec0cc84be82d3 0x72c060852482d7) (w 0x67608c80010a56 0x2f20d0c35b09cd 0x1a401140bd82d6 0x6ae1bb8379053e)) (q (w 0x1fa20d7c61107a5 0x80430e41b184ae 0x10c28941c78cba 0x10ac19a84788397) (w 0x7ce0b0826e83b7 0x12f20c4c1890255 0x402100c46d048e 0x1d0427940cd819a)))) (q (q (q (w 0x254166424786c6 0x16642c680970aaa 0x956253845884a7 0x141212ec7dd0cfd) (w 0x163429780db0b4e 0x198a141c5b10b5e 0xa1630a84a30f2e 0x57c13481cb03e1)) (q (w 0x8ec3ba81d502c2 0x124433c8651072e 0xe043db86fa8397 0x7c4121806f093e) (w 0x10d41a0809703da 0x61c39981ca8537 0x1304303858d0f7a 0x764024849f0f6e))) (q (q (w 0x7bc0f8824302be 0x77c1a0809707da 0xa6a0c3c4350712 0xe5c0c3851f02be) (w 0xa14328415f8712 0x8ec2244187812e 0x1a343dd80970397 0xe241a08397030e)) (q (w 0x10d40af849f0f76 0x61e189837a82bf 0x108a0ecc4c308d5 0x1eca142c243029e) (w 0xa6e03a81fd0aa2 0xaae11d84c70971 0x2c215cc6bd03d9 0x12a43f0873d00fa)))))) (q (q (q (q (q (w 0xae400e817d043a 0x166401e407d84ce 0xa407b832707be 0x93c2b185110a4e) (w 0x12ec25f816b01ba 0x20243aa83a28053 0x17e42f985990ace 0xd6c1d880910bea)) (q (w 0x1c8c07380cc807b 0xaa4266409183de 0x3de1d680ca8163 0x187a0bec0c709d9) (w 0x48405b424f86b6 0xac417d878a8243 0xb360db84fc8573 0x1a82167c2450559))) (q (q (w 0xac28b42d383b2 0xa4e19884790526 0x20e14985810105 0xa4e32e81bd0cdd) (w 0x188433087b50f2d 0x8443c282d505b7 0x181c30285990a5e 0x97c3f4821181fa)) (q (w 0x10d424a84a9043e 0x3f216fc4a10682 0x16640b742e18c0e 0x1c6c25482e102df) (w 0xd0416f81d70086 0xb7e17680828087 0xb861a0843504f5 0x11cc0eb821f0421)))) (q (q (q (w 0x10d425484a105d3 0x32022c0450682 0xb7c00f806d0d76 0x7e1a084350106) (w 0x1141d480d305d1 0x12841a084350952 0x3200fc043003e 0xe6c16882bb027e)) (q (w 0xb8400f8315034a 0xd0421a848d0086 0x3bc3a78276803f 0x1912021c6130c7a) (w 0xa9402182250616 0x18b4108864b080a 0x11639083408087 0x19ca021c0430569))) (q (q (w 0x84402182d505b6 0xd0425484a1016a 0x7e02284c9003e 0xa4c346830b0d41) (w 0x10c20286ac8087 0x12a405a86b50c96 0x10d40c983410942 0x123200fc01f0682)) (q (w 0x2c03140438722 0x1ab422b84ba8017 0x14bc303824d008b 0x1eba031c54d0a9e) (w 0x78c0f382450952 0x1a8432e81b500c6 0x7e430e40638712 0x1ad432480630cba))))) (q (q (q (q (w 0x5c005812f0942 0x123421a838d0086 0x10d40058145003e 0x10c246838d002e) (w 0x9843f4400b803e 0x1d340ed40638e2e 0xd3c2a3406d84c6 0x1a41b980230b9a)) (q (w 0x340eb806989de 0x106a041c7d10252 0xdf414386b50a06 0x13bc041821f03a6) (w 0x1b40b681130252 0x4fc325845f0286 0xe2400b800b092a 0x10d4021848d071a))) (q (q (w 0x1162005c01f0942 0xe2424c406d8e16 0x1edc39f86a88107 0x116433f86070f7a) (w 0x2c24c838d01a7 0x10e406940ef803e 0x1262005c00b01de 0x2c21f40ef8722)) (q (w 0x50e252800a827f 0x1ab20b6c4a30431 0x6960a48193894e 0x2520e9c4a90cdd) (w 0x1a841d88711006e 0x25634686970d6a 0x1e920edc1490c69 0x1a5a0f1c1b5023e)))) (q (q (q (w 0x1ab4250840501ee 0x127c33781bd01ef 0xe5c14a86a10946 0x1a3426e87130cfe) (w 0x41a0dec5930ec2 0x16bc1ef824d02d6 0x1c442c6870b0abe 0x1a8416b84470b12)) (q (w 0xa5423d86b50d1a 0x1d840de82b70cfe 0x197404285930d1a 0x6f6390816c820f) (w 0xb4c0de803b03c9 0x22c33741bd820e 0x16bc2fc83df0952 0x1c442c686970e16))) (q (q (w 0xb5c223803b0b12 0xa5424b83970d42 0xadc33f85930d1a 0x8460de86b5020e) (w 0x15b425a85530ab1 0x16bc2fc84bf02d6 0x1624388858d0e16 0x1a82130c3c1088e)) (q (w 0x844324826108d6 0x19fc14a81bd0d6a 0x77c2c982b70d1a 0x46c33f4107820e) (w 0x1a843468447052a 0x41c26286b50992 0x172c013846e837b 0x12ec0b5878f1042))))))) (q (q (q (q (q (q (w 0x181c1ef81490072 0x1664395852f0b62 0x1bc41f842118b2e 0x1cac0d24261850e) (w 0x10c31a81c30432 0x13dc2fc8044834b 0x7dc02481cf094e 0x37401480a1036a)) (q (w 0x16bc302826101e2 0x8643508085034a 0x6435a860d0386 0x10c31a811f0b56) (w 0x12a432b40298722 0xdda022c09f00de 0xeac1d886970876 0x156204fc6a10d6a))) (q (q (w 0x11f4204878f04ea 0x200c25a84bf02d6 0xa2c20c83cf0072 0x16ec2cc852f0e16) (w 0x47c2d885af0b5a 0x8440788044834b 0x1074042856d07e2 0x13a425d40458d42)) (q (w 0x5241e780391006 0x14bc3858025004e 0x16bc2d681a50b76 0xa404f80450b62) (w 0x18d424c86a1083a 0x6435a81c30432 0xe4402185ab0cfe 0x131426481bd004b)))) (q (q (q (w 0xec23a4027820e 0x10c0c580190d2e 0xb5a014c6490236 0x41c14a87ad098a) (w 0xa4346811b0cfe 0xd72022c0270d42 0x640de87c907f6 0x46c0228397091a)) (q (w 0x9e08380270c92 0x41a022c4c9020d 0x38c3e7409f898a 0x12fc0b5855f07e2) (w 0x190c38583df0782 0x1a343b080890eba 0x16242c68107010a 0x1a8401387110b5e))) (q (q (w 0x27c0124027808a 0x11435080270052 0x1a8402f868c804b 0x9e012805b0d46) (w 0x2cc0d180a70da5 0x4d415383a30446 0x170c29c84e30b6e 0xc7416684830ba6)) (q (w 0xd6c08f8403036e 0x8d435e4029876e 0x94403e81ed04da 0x3fc34680290cde) (w 0x1ad435484c9017e 0xe6401386350e26 0x129c2254029804a 0x1dac12881ed025e))))) (q (q (q (q (w 0x9401381c30052 0xa2401d86a0804f 0x9e1cc80270c92 0x684014c4a70cdd) (w 0x94354840300d6 0x192404e80270cba 0x1d2405b403b8732 0x18140aa824d026a)) (q (w 0x11609b85310b86 0xdac1e7819d02f9 0x1cac297872f0b3e 0x1d0c115822d008a) (w 0x1fc431a81f7023e 0x9c32e81b50806 0xec04280250d52 0x1ad426486a10762))) (q (q (w 0x19dc022405f898a 0x120c2cf81e309c6 0x7dc201811f06b6 0xec0da805f02d2) (w 0x1aa404280270cba 0x1daa013c2c5004a 0x62c29186a30952 0x9401386970682)) (q (w 0x1a5c01e866e804f 0x1ad406984a5094e 0x1a840138025010a 0xec43e3403b8a46) (w 0x192c3db8697007b 0xa2022c6b5027e 0x2fc3508649059e 0x1ae252869680bf)))) (q (q (q (w 0x2fc350804500be 0xec35a8027004a 0x61c1ae403b8c92 0xe4401d80670c62) (w 0xee0138025087e 0x64a022c3910e25 0x19bc297805f8f12 0x90c25f82ad0c0a)) (q (w 0x1a840b182670c92 0xf6c06a81650d2e 0xde405083ab07ae 0xec00e806501f6) (w 0x11435a80ef087e 0x761c88027004a 0xd54042803706dd 0x1a5c34686b5076e))) (q (q (w 0x1c44012801d0682 0x1962cb85188077 0x9c33f86a90076 0x9400e83410d2e) (w 0x14c350403b8e26 0xd0434b803b072e 0x9c33f801d0d1a 0x5aa00ec0250d52)) (q (w 0x962f080870e16 0x1052013c19f0dcd 0xee23e84b106ce 0x14e1d2817305c9) (w 0x26203ec1b70131 0x11143b94087842a 0x12fc2e28087074a 0x754089848108fe)))))) (q (q (q (q (q (w 0x192411d849f0d5a 0x178c2ce86b300fa 0x121c0f285e10e16 0xe541fe407d8d66) (w 0xd4c2af408781fe 0x2761a984e08113 0x9e137802704d5 0x20204fc01d0c39)) (q (w 0x1840064007800e 0x18620182b8801b 0x20623e848106d5 0xde388803709e5) (w 0x2ea050c0dd07e1 0xa042cd40a784e6 0x46404082488167 0x2de1cc87128103))) (q (q (w 0x146205dc4a50ccd 0x2ec33640bf8b2a 0x34e20284488177 0x7b40f880ed000d) (w 0x1f2206ec14701ab 0x164c17f801904ca 0x3b62d580430722 0x3c6243871d0481)) (q (w 0x63a01bc3b7006d 0xef440040fb823e 0x11e02383d0820f 0x115a039c35b00e5) (w 0x4662fc8607049a 0x1a5c04f82c10c91 0x23c37986ea8237 0xaa41b081e8811f)))) (q (q (q (w 0x424e413780ea 0x9c0ea400180ba 0x5040b3405d8476 0x4fe12b803103ba) (w 0x12c40bd80f30179 0x16c42fc8607096a 0x1ad43bf833c817b 0x19220a0c64b0d5a)) (q (w 0x105c0a4811303aa 0x10cc3db4163880a 0x3cc04986d282cb 0x16ec08e85b30ab6) (w 0x1fcc05e81410bfa 0x2f632586a10762 0x50614483890d19 0x5020b3c5d9052a))) (q (q (w 0x1b642fd84b1076e 0x18d434b80bd02ce 0x11a4233809f0cfe 0x192c21a8165080a) (w 0x2f635686b50f6e 0x1e7425980550c51 0x16442bc85fb0522 0x7342df86d9037e)) (q (w 0x1d8414a84cf0bb2 0x6420a0c4050d1a 0x16cc2fd84bf0ada 0x16dc2df86d90e16) (w 0x704051804082cf 0xcc037835f0096 0x15ec07e87510a36 0x17e42f9870b097e))))) (q (q (q (q (w 0x156c08b811d0b0e 0x11c3508167067a 0x117c10682190282 0x11a435a84050c96) (w 0x18d400780bd08ce 0x59433f87b7086a 0x13fa019c6ad013e 0x52419e86490226)) (q (w 0x2f401981d28083 0x17412c80cc8067 0xeb412e40478122 0x10d400e80ce8097) (w 0x24634687b70866 0x32c16383b90035 0x15cc22a845301ee 0x167c36d800f052a))) (q (q (w 0x27c34b86350cfe 0x10d401984a1080a 0x1ab434687b70866 0x10cc0e5867e8037) (w 0x244324847f0f6e 0x6e346801b0066 0x262048c20b0065 0x10d431a865d0536)) (q (w 0x2663db80330122 0x16dc0ad80730241 0xc741e385310b2e 0x47c10184a30cde) (w 0x164c04c80470c92 0x10142338469098a 0x18d4291800f0d5a 0x1a5c048801b086a)))) (q (q (q (w 0x10cc33f80330942 0x1c1400dc09f0f6e 0x79c05883848067 0x7e403a854f0b32) (w 0x76a039c4630232 0x6c231842d028a 0x862048c6ad0f6e 0x1bc34b873d0016)) (q (w 0x24415483850ff2 0x1cc32e85bb0b32 0x1ab404186a10c92 0x2e00d87b7013e) (w 0x19bc039c4a90d2d 0x3cc2bd83b10123 0x16c42fc860708ae 0x1a8435686490016))) (q (q (w 0x2e04f801b0106 0x64430580d70ac1 0x7bc03180dd0926 0x1ab4233846903be) (w 0x17e400e8017092a 0x16ac33f85b10ada 0x12fc12186a10016 0x6c3db80830c0e)) (q (w 0x1a5c32587f28133 0x181c04c80fd0952 0x20c35084ad0bf2 0x1fd430140998036) (w 0x27c3db801b08c6 0x8dc03484aa8147 0x16d40b1800d0082 0x12b4356845f0c96)))))))) (q (q (q (q (q (q (q (w 0x18c31a85bb0932 0x3742d58017092a 0x2642cc80a30cba 0x2c3db801b0106) (w 0x1324350400b803a 0x1a3415484db002f 0x12b4325801b092a 0x1edc23184290016)) (q (w 0xcc35a400b8036 0x1514080401b8016 0x8ec134826f01d2 0xac1f54033898a) (w 0x1c2494041805e 0x75412f849680c7 0x54c2d4810b071a 0x182c031406983e2))) (q (q (w 0x3d2031c25900d2 0xa6c32e40698b52 0x602041c6350c3a 0x14bc32584b1031a) (w 0x6c25d86050d6a 0x13ac14240998e0a 0x12403c84a7097e 0xaa42d485b5094a)) (q (w 0x12ec23184290856 0x28e24c83990e0a 0xaa4252809706fd 0x5bc30340b18852) (w 0x32e12b814e817b 0x16640588471017a 0xe6404c80a30c0e 0x129c07e40a38932)))) (q (q (q (w 0x1ecc2cc86070163 0x1a40f740cf8cba 0x25c067806303da 0xe6405183410c3a) (w 0x1b9a031c0990932 0x1740ea80cd0056 0x131405b80330476 0x4d43a486d28057)) (q (w 0x170c30280f30126 0x100c150814b0b5e 0x1a5c354829706aa 0x1e435a8635013e) (w 0xd04015868d0d42 0xae11e80630866 0x1612031c4a50035 0x1a600d864b0c7e))) (q (q (w 0x1e6317842703dd 0x1024049c1bf0ba5 0x28e1de871e8133 0x170405bc4a507cd) (w 0x88c29a40cf8a5e 0x101c20880a502e2 0x8940db831d0492 0x116c22e85570e5e)) (q (w 0x25c1db84b708a2 0x1a5c29782250d1a 0x27c056863481af 0x6dc1128495086a) (w 0x35c1a0872f0992 0x12b406f40ad8d1a 0x2b406b852f044a 0x1a84383806a815b))))) (q (q (q (q (w 0x35e29782250f0a 0x2b606b85230159 0xe7c063810509a9 0x17042ab81b7032e) (w 0x35e2978225096a 0x41b480510275 0x13c43c785090a6e 0xf9c01c844309ae)) (q (w 0x12d410383070186 0x155c29786b30b82 0x8940e887d7015a 0x13b2000c72f036e) (w 0x12d418383bd01ae 0x14bc2e08179044a 0x33c34b40018002 0xf6c39440018002))) (q (q (w 0x1fe434b40c38046 0x35e1a18430819f 0xdda06fc0ff0f91 0xd5414140e9853a) (w 0x171c09486e081e7 0x10dc0d340f780ce 0x1952080c1450fd2 0x141433341058792)) (q (w 0x56208bc6650ce6 0x22425f816b03c2 0x1d7432180770e16 0xe8c10784be80ef) (w 0x37e1c580de8113 0xb0a08cc29f06f5 0x2431a411d871e 0x14bc05b84b08243)))) (q (q (q (w 0x24263805c816f 0x8dc370412981fe 0x197209ac06705fe 0x486090813b83fe) (w 0x12242f082e30cdd 0x197409084a90283 0x2a440486668293 0x19ca054c75d0a96)) (q (w 0x1c2c3b3866709e6 0x52c21184be8297 0x2a4037809b0092 0x178438585e30e22) (w 0x1c2c12680768137 0x12242f080970d1a 0x52432e812100ef 0x1da054c23905fe))) (q (q (w 0x52432e812107b2 0x1c2c2d040778152 0x4d424485e10136 0x1dc04380410366) (w 0x4a405480210696 0x2407f83950292 0xb22020c65d0242 0x1de1c780670232)) (q (w 0x9a410f8233022d 0x132c2bf84bf0486 0x128c0a0409b890a 0x1784297870b0136) (w 0x25204dc4890bc6 0x12240a085e30946 0x1974090808500ee 0x60c27f40778082)))))) (q (q (q (q (q (w 0x8dc17f81410136 0x10432e812100ee 0xac427540418292 0x2560fe863480ef) (w 0x9e204dc3e70961 0x95c3a940a9818a 0x2941d14117805e 0x4660068378814b)) (q (w 0x486006814d0c15 0x13140198161008d 0x12d2019c70500f6 0x1fc2e440478b4e) (w 0x1224371841a80ff 0x4d610282168253 0x1b3a0a4c3ab0135 0x19ca02cc05100b2))) (q (q (w 0xa6420c414b894e 0xbc41658350829b 0x7e252801e82b3 0x1eb41b7828f0155) (w 0x165c2cc87110c0e 0x1ad4261819a8157 0x5860ec85d482b7 0x1c843dd84650c91)) (q (w 0x127c261829502c2 0x19fc250869706aa 0x19bc34681d90c3a 0x20a0b0c4c3047e) (w 0x20e33781d902be 0x3741fa81890555 0x1ec0af843f00ba 0x9ec14481d90986)))) (q (q (q (w 0xa2413d80970106 0x56c25081610a46 0x17635a84a30d6a 0x2a041c3650179) (w 0x1fc404184bb0162 0xd9425680688107 0x1daa034c6a10782 0xd94034802b094e)) (q (w 0x2dc30240698106 0x19bc2ef86a10782 0x1f1404d40838952 0x163402540b18036) (w 0x93419240b78c0e 0x110c025865d0b12 0xd541e080b70162 0x1f74328404b883a))) (q (q (w 0x1a5c034804a816f 0x1082025c6a10106 0x12ec1e084a70fba 0x2f635087670cde) (w 0x2f42c685f900bd 0x1a841e087670cde 0x139c0da822e80bf 0x13c4201855d09f6)) (q (w 0x2e40bd87dd0cf6 0x12d41d083a305fa 0x1634297859d0962 0xf0402f86070c0a) (w 0x1b0a02fc6a106aa 0x12fc0b583a301c2 0x117438585670da2 0x16341ef804f08b6))))) (q (q (q (q (w 0x2dc20186170b12 0x12c02f86510cb2 0xf04041869706aa 0x1aa2025c0690d42) (w 0x13e1e0867f0dae 0x7bc03780ab0c85 0x12c1e084bf0486 0xd941a080970d2e)) (q (w 0x1fc430e80d90d42 0x13e35083c1009e 0x1814129852f008d 0x1a8425683c10c0e) (w 0x55a023c3650682 0x4cc097808d0226 0x2fc03b85d1001e 0x27c31a871503da))) (q (q (w 0x90c33f86a9003a 0x13c0158047097e 0xd941e083410d2e 0x7ba023c04b0d42) (w 0x12fc06e824301ea 0xcec07985ec809f 0xf9417882bf0672 0x51c25280e50d2e)) (q (w 0x2c0f781ed00f2 0x12fc25d824308c6 0x11c02586a1009e 0x13e1b284ad0056) (w 0x87c0eb80490f55 0x18142c6852f096a 0x1a841e0804f0c0e 0x11e0258047016a)))) (q (q (q (w 0x11c05a84a70431 0x6c0ae404f8096 0x1a5c39e806f009e 0x11c05a82190952) (w 0x163408d404b8096 0x17e2698028809f 0x2c402f804f0bf1 0xd941a083c10c92)) (q (w 0x11e35080470096 0x2c2025c7250055 0x12a434b83b7094e 0x13c02d8218809f) (w 0xd9402383930096 0x13e02782188097 0x16342fc85f50051 0x15c12380db07ce))) (q (q (w 0x18743248355076e 0xd94256801f0d2e 0x7e027804b003a 0x34a014c7a1029d) (w 0xa432d8651078a 0x181c3c286c9043e 0x1c84025847b0bf2 0x7c02384c90682)) (q (w 0xa61b284a90cde 0x32c175834704fd 0x12cc2f9870b01d6 0x44c0ea821f0472) (w 0x117c01485bb085e 0x11ec02584ad07ce 0xd04390827b015e 0x12a400f80470992))))))) (q (q (q (q (q (q (w 0x2e252800b06ca 0x19fc14a87870975 0xa61db8365012e 0x2ac2c485150649) (w 0xa54224836d0806 0x141410f861d0cfe 0xa5433f404f876e 0x13c2fc858d0f5a)) (q (w 0xedc014801b0886 0xd940058697012e 0x11c00f804b08f6 0x7e01c878e8017) (w 0x16cc2f0870b0141 0x148410e40298bd6 0x22c1808680808f 0xf7c1f784b1096a))) (q (q (w 0x12e2d885f90c0e 0x1582027c39b0e25 0x17ac2d980290e1a 0x15e06083dc8053) (w 0x29a02dc0f900fd 0x94243405f8e92 0x463688010804b 0x99c06680e70221)) (q (w 0x6d4125406984ae 0x1fe074811880ef 0x1dc2041c055014d 0x1a32045c47d0826) (w 0x25e35a808d8016 0x1132050c3b10161 0x1a82053c317061a 0x1cc25386b50142)))) (q (q (q (w 0x1ad4005868d0a46 0x7cc01340a18946 0x2ae050876a804f 0x2be2da812102a5) (w 0x19fa058c1430d2d 0x2543e040b78d46 0x284337861d00ea 0x1a5a03ac0b70cba)) (q (w 0xbfc0c5821f0e0e 0xfb405084390ed6 0x19fc07780450d6a 0x91425f86050a5e) (w 0x284337865d00ea 0xd6c1d880a4808b 0x126203ac0a10cde 0xe3405085ab009a))) (q (q (w 0x6c05381aa809b 0x1bc003815d005a 0x754010825f03de 0x354085810f0eb6) (w 0x16ac24b8005015e 0xe34050866f0d46 0x741f6804d0d2e 0x125a003c0450cfe)) (q (w 0x19e200bc38d002e 0x1e00380170a46 0x25a002c05d0009 0xac00bc4390e0a) (w 0x25c25680048057 0x5c01580a10cde 0x192002c67f000e 0x28433786490002))))) (q (q (q (q (w 0x1ad434b86a9000a 0x1eec1ad8184800f 0x6c34b80a10cde 0x1e003849f0c92) (w 0x116432480ad0c09 0x128435a80a10cde 0x1e00384a5000e 0x430781370c05)) (q (w 0x181c302854f0b32 0x1c050866f0ece 0xae050876e802f 0x169432e80170d69) (w 0xac0218435016a 0xae04b8017800e 0xac00385a50155 0x1c39087b08057))) (q (q (w 0x17400b800b0992 0x172003c0a10056 0xb140274017811a 0x1a3400586b5000a) (w 0x12005c01d002e 0x148c01940178df2 0x1200ec0070016 0x19740f6812f00c2)) (q (w 0x19bc00b8243048a 0x167410940178142 0xae050866f0a5e 0x18d400b835b0161) (w 0x5d403180ce802f 0xb600282b10b32 0x40c34b82270e0d 0x15ec0b584f5094a)))) (q (q (q (w 0xabc016860708b2 0x19bc09985f30ae2 0x5c04f800f0142 0xac438286b5083a) (w 0x2c29186a1000a 0x107400b8151087e 0x3e3548005058a 0x1814356818d0d69)) (q (w 0x1284003801b0976 0x742554017894a 0x2c050800f01da 0x1ab200dc017000e) (w 0x1a5c337809f049e 0x6c32e80a1002e 0x127c01e86b48037 0x7600b86970036))) (q (q (w 0xac2cf840900e9 0x117422d86050b3a 0x3413884bb06b6 0x3b406e80b50b6a) (w 0x1ad41d88007001e 0x1a5c005801b093e 0x148c350801d002e 0x148c350401d8016)) (q (w 0x564088402b8016 0x1fe440482a900de 0x3400b83e50d2e 0x6c05a85230b6a) (w 0xb1400e846301ba 0x2c00780ed000a 0x2243834005800e 0x1664297859d0c0e)))))) (q (q (q (q (q (w 0x19bc1ad80050b2e 0x1ad401583b10142 0x5c34b801b093e 0x1a5c3e5809e800b) (w 0x12fc3038599002e 0x1974050866f048a 0x1e2208005800a 0x1aca005c0050d6d)) (q (w 0x140f5400f800a 0x16002807c802f 0x2a00dc25700f1 0xe1c061401d890e) (w 0x2e2ed800a8057 0x1a5a016c1fb00ed 0xf8434b403385d6 0x10e1f18696807b))) (q (q (w 0x1a5a022c3d50d2d 0xe74255404d85de 0x1760dc819c809f 0xf2a030c41f0979) (w 0x81431a40638126 0x1d618f800e80cb 0x106c20481770245 0xa742f84077882a)) (q (w 0x1f638485d880f3 0xc2044c13d01a9 0xbd437440438086 0x23639587110b3e) (w 0x14a049c28f0d89 0xbdc361803f0afa 0x16404581ce807f 0x16603e86ac80a7)))) (q (q (q (w 0x6dc24f85490d59 0x19241ad84a30cde 0x1edc2e2407d83ca 0x25625186008117) (w 0x66419380e30b9d 0x1cb437b809d00e2 0x50432e40718d1a 0x2762838094812f)) (q (w 0x7d2036c06d0bc1 0x6c40a282430d96 0x22e04587e90e36 0x1b0424f809d00d9) (w 0x1b60b6861d0c92 0x1dd4092849f0115 0x1b604a806d00f6 0x127c356820b07fd))) (q (q (w 0x1403686350412 0x1d841e6406d8c3a 0x127c17f86ad080a 0x1b4002807d0476) (w 0xdc2f14005801e 0xb407d862480db 0x1b60368486805b 0x6ec19081c909f1)) (q (w 0x68c3c78609079a 0x14bc01c872b01e2 0x20403dc4870bc6 0x7203ec48f0bc6) (w 0x1aac201808d0bc6 0x143da86830192 0x2341d7801e803b 0x178c1e480510a5e))))) (q (q (q (q (w 0x121c078858b0352 0x7e33d8353052a 0x178c03d83530491 0x7400f8403090e) (w 0x142c0ca82f6803b 0x14a00fc40b0bce 0x11f42048407020a 0x14bc01c807d08fe)) (q (w 0x122c2f187110e5e 0x14e00286b480a3 0x1ee324805180a2 0x178c02980010cdd) (w 0x1d4032853f090e 0x45a03dc64900f6 0xc409f802301a2 0xa1c16c83490696))) (q (q (w 0xd4c00b87710552 0x4c2a1806f0092 0xe5407f805b0fda 0x1d403282070c3a) (w 0x4e32480510c92 0x4c03d801d0c91 0x9435040138d1a 0x3c346801300a6)) (q (w 0x5e03583e68027 0x7625f816b0051 0x532011c4a70c4d 0xc02e84090bde) (w 0x63c0d681550272 0x15ac0118003823e 0x13c4276852d0a7a 0xf9c22e845b0002)))) (q (q (q (w 0x137c3858053020e 0x1784395852f0e5e 0xd9424485e30bd2 0x77c324841d0026) (w 0x12bc0638324804b 0x5542a0824d0262 0x1cbc395811f0006 0x178438585e909be)) (q (w 0x13b42b5852d08a2 0x116c278853d035a 0x12242f1852f020e 0x4016802308ba) (w 0x1c2c2a5805307ce 0x178c2f485e109be 0x4c1b28489004a 0x8c2011c649083a))) (q (q (w 0x304278855d0bba 0x14110814a804b 0xc0c17c83a08053 0x18e40148024805b) (w 0x1674146802d000a 0x11fc16a85e3026a 0x2c244812908fa 0x8c3248639074e)) (q (w 0x103c396400b800a 0x9343a586c3006a 0xc0c7847d075e 0x1674397811f076a) (w 0x178438585e909be 0x14f4296878f0da2 0xe4276856b09e2 0x178c39583bb0a5e))))))))) (q (q (q (q (q (q (w 0xe2f283bd0912 0xc31384a70c65 0x178c1d88001038a 0x10741b284890bca) (w 0x192400980230016 0x15a40b585ce8007 0x1c2c1ad84bb0abe 0x8e20e800b8eba)) (q (w 0x8a012c1930cdd 0x17840098365038a 0x1b0a014c3ed0bc6 0x5ac368824d0e1a) (w 0x14fc1d8817f0cba 0xc014866f0d42 0x16cc2f0870b0002 0x14bc01c81070bd6))) (q (q (w 0x122402986490bc6 0xa603586ac8007 0x12242f180010121 0xe001864900a6) (w 0x160c26882e704f9 0xbdc26c86c30ff2 0xb624081c10ad2 0x1d24139851b097d)) (q (w 0x28a018c52f00aa 0x1c2c2f180310452 0x105a018c4890bc2 0xd622e84b302ee) (w 0x178c0e280010049 0x17843858254804b 0x178c000866f0912 0xc32486b50912)))) (q (q (q (w 0x143394003800a 0x14600286388073 0x1aaa02dc00508bd 0x14330405d800a) (w 0x1be00286b080cb 0xb5a03dc0050fed 0x14027407d800a 0x1743f7806e800b)) (q (w 0x1c2c1d8801c809f 0x15ec02f401d8bc2 0x24202fc52f022a 0x178c0298001003a) (w 0x19240ef86a1090e 0x403a80028003 0x121c1b280248003 0x192400083ed0026))) (q (q (w 0x1f2c32e400180a6 0xd2404340038c3a 0x40074013807a 0x17a00ec1c30003) (w 0x634353869f006a 0x1eec000852f0e56 0x1fbc05d402580d6 0x12a037c0250cd6)) (q (w 0xec031404b8762 0x8a4054828f0f1e 0x17842f284b30c56 0x1cac201852f006a) (w 0xc400b84890bc6 0x141402b84f2802f 0x9cc00b4031803a 0x1b7c2f0870b00be))))) (q (q (q (q (w 0x1cac20180350bd2 0x19bc24485e30a5e 0x63403586a6802f 0xee00084890bc6) (w 0x178c2f0818d0015 0x5c01d80010912 0x41c3807e802f 0x264159803e8077)) (q (w 0x1ac1ad87f9079a 0x1d74201804f0fde 0x1c2c2bd805d0402 0x167438587490072) (w 0x17424485e10bc6 0x24c0164017802e 0x15a40598201003e 0x100c36f82a70382))) (q (q (w 0x74025401f8132 0x7401a83dc805b 0x40c6866c806b 0xfe036868c8073) (w 0x1a3201ac3bd0069 0x60c034404b806e 0x4b42da404f8256 0x15bc06b812680af)) (q (w 0xbfc2e3821f046e 0x6c15e87e10012 0x12c035405f8002 0x12e04284890bc6) (w 0x17941d5801300f9 0x5c00d805f07ce 0x1a32009c0010082 0xf9c00985e5076e)))) (q (q (q (w 0x5c020805f0096 0xb435040138002 0xaec16e404b8e4e 0xec2da800d06ea) (w 0x18e0008387025a 0xb641fb83f9004d 0xdd411b875b0576 0x16d41ed83d9001a)) (q (w 0xe1c03180dd0076 0x54244806b0096 0x5600080170202 0x110c00b841d00e1) (w 0xa013c013002a 0x1224001c5e10eba 0x1ac013801300c7 0xd140228318804f))) (q (q (w 0x6c40d78033053e 0x13402740338002 0xeac03c81d50076 0x49c2f2800d043e) (w 0x4c06e80330b6a 0x4013801707ce 0x160138005012e 0xc82009c07d0135)) (q (w 0x1641ff80990382 0x89c34687610d5a 0x26c3c280c50072 0x178c29785e107ce) (w 0x9c00280338916 0x14035805a800b 0x1a3402f8014804f 0x9c22785e5076e)))))) (q (q (q (q (q (w 0x1600b800500b6 0x140208063004d 0xa5403b40058002 0x1ac2218022802b) (w 0x8e00b84890bc2 0x19f430d808f0c65 0x75c0898049067a 0x417f800103aa)) (q (w 0x12fc07e82430fd2 0x8c093821f002e 0x178438585e30e56 0x52002c0050912) (w 0xf9c346867f06ae 0xca00ac151003a 0x182002c023000a 0x14a00bc78f0a36))) (q (q (w 0x1d240414005800a 0x1784385806e803b 0x8e2f185e90dbe 0x1bd2013c03d0085) (w 0x7c1e6403380f6 0xe607b8000803f 0x19201dc06b0291 0x14a01ec05103fe)) (q (w 0x94029402d805a 0x178438585e90dbe 0x121c39385e3005a 0x96283866f0d42) (w 0x178c035852f0025 0x1802009c4870096 0x14640054025804a 0x17843ae844300d6)))) (q (q (q (w 0x1784385867f08b2 0x1844010802b090e 0x2e00081af004a 0x14bc2bd801d0d51) (w 0x1c442f0821b0e16 0x17a436f85e30a5e 0x100c00f401d890e 0x1d741a9801d00ba)) (q (w 0x17a42f0872b0e16 0x7634684870bc6 0x2e283866f0016 0x940028039038d) (w 0x543c2401f8016 0x1a3401b810900d6 0x14bc3378711010a 0x2424385e30e56))) (q (q (w 0x42004c001003e 0xa541ab80550212 0x14bc395867f0d1a 0x178c38885e90aee) (w 0x240194011890e 0x1400581c70016 0x2e08e80008013 0x56243804b0045)) (q (w 0x5407e80570001 0x1784385800700ce 0x4004800b090e 0x37c000400780a6) (w 0x240058019000e 0x18741048634800f 0x2400280070017 0x4e0298013000f))))) (q (q (q (q (w 0x56003801d0cdd 0xd24013803b07f9 0x6601780ff072a 0x1542b480170051) (w 0x19fc3b0810906ae 0x1c2c297872b0cde 0x178c38885e10eba 0x643468007090e)) (q (w 0x14bc00a801b0636 0x1c00984870bc6 0x14c0428007007e 0x10409d8010802b) (w 0x21400a866f007a 0xfb40048007000a 0x1400580010026 0x1e03980058012))) (q (q (w 0xc2004c4a70009 0x1a005c7110a5e 0x141518085007e 0x2008c0530002) (w 0x75c00040138466 0x5e0ea8000802b 0x2a000c00d0001 0x1d942f1817b060a)) (q (w 0x1410684870802 0xedc2588355076e 0x2e24385e30a5e 0x14bc04d83bb0069) (w 0x121c1e185e30e56 0x1eec1f38005041a 0x1ca006c0070012 0x18a005c68d0016)))) (q (q (w 0x5200cc0110bee 0x96c30580010b7a 0x1438d87e90112 0xc24340018022) (w 0xf9c00080070022 0x11a000c00d0012 0x5c128873d021a 0x6400880050026)) (w 0x1400580070002 0xf00a6 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h43 h44 h47 h50 h52 h56 h58 h59 h61 h63 h64 h92 h107 h114 h120 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u96 := (R (R (R Z4098 u32 32) u56 56) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1385,Z2487,Z3880⟩,⟨(R (R Z522 u67 67) u107 107),(R u65 Z1673 65),(R u57 Z2928 57),Z4110⟩,⟨(R Z787 u72 72),(R u6 Z1921 6),Z3405,(R Z787 u72 72)⟩,⟨(R u70 Z1091 70),(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59),Z3666,(R u70 Z1091 70)⟩⟩,⟨⟨(R u70 Z279 70),Z1486,(R (R Z2615 u52 52) u59 59),Z4030⟩,⟨(R Z579 u92 92),(R (R Z1742 u66 66) u114 114),(R u125 (R u121 Z3137 121) 125),(R (R Z4143 u56 56) u120 120)⟩,⟨(R u50 Z863 50),(R u7 Z1968 7),Z3469,(R u50 Z863 50)⟩,⟨(R u71 Z1148 71),(R (R Z2297 u47 47) u61 61),Z3735,(R u71 Z1148 71)⟩⟩,⟨⟨Z391,Z1532,(R (R Z2699 u114 114) u120 120),Z4052⟩,⟨(R u6 Z650 6),(R (R Z1794 u67 67) u107 107),(R u63 (R (R (R Z3237 u47 47) u59 59) u61 61) 63),(R u6 Z650 6)⟩,⟨Z929,(R (R Z2034 u8 8) u56 56),Z3564,Z929⟩,⟨(R u57 Z1235 57),Z2341,Z3784,(R u57 Z1235 57)⟩⟩,⟨⟨Z457,(R u96 Z1622 96),(R (R Z2801 u114 114) u120 120),Z4075⟩,⟨(R u7 Z700 7),Z1851,Z3337,(R u7 Z700 7)⟩,⟨Z990,(R u57 Z2081 57),Z3610,Z990⟩,⟨Z1334,Z2410,Z3858,Z1334⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1395,(R u57 (R u50 Z2497 50) 57),Z3884⟩,⟨Z532,Z1694,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4117⟩,⟨(R u1 Z804 1),(R u70 Z1935 70),Z3417,(R u1 Z804 1)⟩,⟨(R u70 Z1102 70),Z2261,Z3707,(R u70 Z1102 70)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1491,(R (R Z2641 u113 113) u123 123),Z4036⟩,⟨Z599,Z1746,(R u125 (R u121 Z3150 121) 125),(R (R Z4154 u56 56) u120 120)⟩,⟨Z882,(R u71 Z1988 71),Z3491,Z882⟩,⟨Z1163,(R Z2324 u105 105),Z3749,Z1163⟩⟩,⟨⟨Z421,(R u63 Z1550 63),(R Z2721 u61 61),(R (R Z4059 u56 56) u120 120)⟩,⟨(R u70 Z664 70),(R (R Z1824 u44 44) u52 52),(R u96 Z3309 96),(R u70 Z664 70)⟩,⟨Z942,Z2042,Z3570,Z942⟩,⟨Z1277,Z2346,Z3803,Z1277⟩⟩,⟨⟨Z466,(R u96 (R Z1635 u92 92) 96),(R u63 Z2821 63),Z4082⟩,⟨(R u71 Z720 71),Z1879,Z3372,(R u71 Z720 71)⟩,⟨(R Z1001 u92 92),Z2124,Z3633,(R Z1001 u92 92)⟩,⟨(R Z1348 u59 59),(R (R Z2433 u107 107) u127 127),Z3862,(R Z1348 u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1433,(R u50 Z2548 50),Z4017⟩,⟨(R Z552 u44 44),Z1704,Z3095,Z4121⟩,⟨(R (R Z840 u89 89) u113 113),(R u70 Z1947 70),Z3428,(R (R Z840 u89 89) u113 113)⟩,⟨(R u7 Z1120 7),Z2265,Z3713,(R u7 Z1120 7)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1505 u32 32),(R (R Z2646 u113 113) u123 123),Z4042⟩,⟨(R Z628 u69 69),(R u43 Z1754 43),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4160⟩,⟨Z900,(R u71 Z2000 71),Z3509,Z900⟩,⟨(R u96 Z1200 96),Z2332,Z3760,(R u96 Z1200 96)⟩⟩,⟨⟨Z431,(R u96 Z1561 96),(R u50 Z2758 50),Z4065⟩,⟨(R u70 Z676 70),Z1834,Z3319,(R u70 Z676 70)⟩,⟨Z951,(R (R Z2063 u72 72) u120 120),Z3578,Z951⟩,⟨(R Z1294 u58 58),Z2356,Z3830,(R Z1294 u58 58)⟩⟩,⟨⟨(R u43 Z478 43),Z1640,Z2844,Z4087⟩,⟨Z739,Z1890,Z3378,Z739⟩,⟨(R Z1027 u5 5),(R (R Z2141 u44 44) u58 58),Z3652,(R Z1027 u5 5)⟩,⟨(R (R (R Z1372 u89 89) u92 92) u123 123),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3868,(R (R (R Z1372 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R Z1451 u61 61),(R (R (R u50 Z2565 50) u52 52) u58 58),Z4024⟩,⟨(R Z574 u92 92),(R Z1715 u2 2),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4137⟩,⟨(R u50 Z854 50),Z1952,Z3441,(R u50 Z854 50)⟩,⟨(R u7 Z1130 7),Z2269,Z3719,(R u7 Z1130 7)⟩⟩,⟨⟨(R u1 Z377 1),(R u96 Z1519 96),Z2693,Z4046⟩,⟨(R u6 Z641 6),Z1773,(R Z3210 u122 122),(R u6 Z641 6)⟩,⟨(R Z924 u3 3),Z2005,Z3540,(R Z924 u3 3)⟩,⟨(R u57 Z1225 57),Z2336,Z3776,(R u57 Z1225 57)⟩⟩,⟨⟨Z440,(R u96 Z1566 96),Z2762,Z4071⟩,⟨(R u7 Z688 7),Z1847,Z3328,(R u7 Z688 7)⟩,⟨(R Z976 u52 52),(R u57 Z2074 57),Z3593,(R Z976 u52 52)⟩,⟨(R (R (R Z1319 u89 89) u92 92) u122 122),Z2366,Z3839,(R (R (R Z1319 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R Z495 u3 3),(R u1 Z1655 1),(R (R Z2856 u120 120) u127 127),Z4105⟩,⟨(R u96 Z771 96),(R u6 Z1912 6),Z3385,(R u96 Z771 96)⟩,⟨(R u6 Z1076 6),(R (R Z2166 u105 105) u122 122),Z3658,(R u6 Z1076 6)⟩,⟨Z1378,Z2476,Z3876,Z1378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1389,(R u57 (R u50 Z2490 50) 57),Z3881⟩,⟨(R (R Z526 u67 67) u107 107),(R u65 Z1679 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4111⟩,⟨(R u1 Z795 1),(R u6 Z1923 6),Z3412,(R u1 Z795 1)⟩,⟨(R u70 Z1095 70),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3670,(R u70 Z1095 70)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1487,(R (R Z2616 u52 52) u59 59),Z4032⟩,⟨Z586,(R (R Z1743 u66 66) u114 114),(R u125 (R u121 Z3138 121) 125),Z4144⟩,⟨(R Z866 u2 2),(R u7 Z1971 7),Z3470,(R Z866 u2 2)⟩,⟨(R u71 Z1153 71),(R (R Z2299 u47 47) u61 61),Z3737,(R u71 Z1153 71)⟩⟩,⟨⟨(R u65 Z396 65),Z1534,Z2700,Z4054⟩,⟨(R u6 Z651 6),(R (R Z1798 u67 67) u107 107),Z3302,(R u6 Z651 6)⟩,⟨Z931,(R (R Z2035 u8 8) u56 56),Z3566,Z931⟩,⟨Z1269,Z2342,Z3786,Z1269⟩⟩,⟨⟨Z459,(R u96 Z1628 96),Z2806,Z4078⟩,⟨(R u7 Z703 7),(R Z1874 u5 5),Z3339,(R u7 Z703 7)⟩,⟨Z993,(R u57 Z2083 57),Z3611,Z993⟩,⟨(R Z1344 u59 59),Z2412,Z3859,(R Z1344 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1400 u32 32),(R u57 Z2499 57),Z3885⟩,⟨Z533,(R u50 Z1696 50),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4118⟩,⟨(R u65 Z821 65),(R u70 Z1938 70),Z3422,(R u65 Z821 65)⟩,⟨(R u70 Z1103 70),Z2262,Z3708,(R u70 Z1103 70)⟩⟩,⟨⟨(R u71 Z311 71),Z1499,(R (R Z2642 u113 113) u123 123),Z4037⟩,⟨(R Z601 u5 5),(R u43 Z1748 43),(R (R u125 Z3155 125) u127 127),Z4156⟩,⟨(R (R Z894 u66 66) u114 114),(R u71 Z1991 71),Z3501,(R (R Z894 u66 66) u114 114)⟩,⟨Z1164,Z2329,Z3756,Z1164⟩⟩,⟨⟨Z422,(R u63 Z1552 63),(R Z2722 u61 61),Z4060⟩,⟨(R u70 Z667 70),(R (R Z1825 u44 44) u52 52),(R (R Z3311 u120 120) u127 127),(R u70 Z667 70)⟩,⟨(R Z945 u67 67),Z2048,Z3572,(R Z945 u67 67)⟩,⟨(R Z1291 u58 58),Z2348,Z3818,(R Z1291 u58 58)⟩⟩,⟨⟨(R Z468 u66 66),(R u96 (R Z1636 u92 92) 96),(R u63 Z2823 63),Z4084⟩,⟨(R u71 Z723 71),Z1880,Z3373,(R u71 Z723 71)⟩,⟨(R Z1002 u92 92),Z2126,Z3635,(R Z1002 u92 92)⟩,⟨Z1365,(R (R Z2434 u107 107) u127 127),Z3863,Z1365⟩⟩⟩,⟨⟨⟨Z187,Z1434,(R u50 Z2551 50),Z4018⟩,⟨(R Z553 u44 44),(R u50 Z1705 50),(R (R Z3099 u122 122) u123 123),Z4132⟩,⟨Z845,(R u70 Z1949 70),Z3433,Z845⟩,⟨(R u7 Z1124 7),Z2266,Z3715,(R u7 Z1124 7)⟩⟩,⟨⟨(R u1 Z370 1),(R u96 Z1508 96),Z2681,Z4043⟩,⟨Z633,(R u43 Z1760 43),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R Z4162 u56 56) u120 120)⟩,⟨Z902,(R u71 Z2002 71),Z3512,Z902⟩,⟨(R (R Z1212 u72 72) u120 120),Z2333,Z3762,(R (R Z1212 u72 72) u120 120)⟩⟩,⟨⟨Z433,(R u96 Z1562 96),(R u50 Z2759 50),Z4066⟩,⟨(R u70 Z677 70),Z1836,Z3320,(R u70 Z677 70)⟩,⟨Z972,(R u57 (R u43 Z2067 43) 57),Z3581,Z972⟩,⟨Z1312,Z2357,Z3833,Z1312⟩⟩,⟨⟨(R u43 Z481 43),(R u1 Z1647 1),Z2845,Z4088⟩,⟨Z746,(R Z1901 u69 69),Z3380,Z746⟩,⟨(R u6 Z1067 6),Z2158,Z3653,(R u6 Z1067 6)⟩,⟨(R (R Z1373 u92 92) u123 123),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3873,(R (R Z1373 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z1453 u61 61),(R (R (R u50 Z2567 50) u52 52) u58 58),Z4027⟩,⟨(R Z576 u92 92),Z1720,(R (R Z3103 u92 92) u123 123),Z4138⟩,⟨Z856,Z1958,Z3443,Z856⟩,⟨Z1132,(R Z2271 u107 107),Z3721,Z1132⟩⟩,⟨⟨(R u1 Z379 1),(R u96 Z1520 96),(R (R Z2694 u114 114) u120 120),Z4048⟩,⟨(R u6 Z644 6),Z1775,(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64),(R u6 Z644 6)⟩,⟨Z925,Z2011,Z3545,Z925⟩,⟨(R u57 Z1226 57),Z2337,Z3778,(R u57 Z1226 57)⟩⟩,⟨⟨(R Z442 u2 2),Z1572,(R u50 Z2770 50),Z4072⟩,⟨(R u7 Z691 7),Z1848,Z3331,(R u7 Z691 7)⟩,⟨(R Z977 u52 52),(R u57 (R u43 Z2076 43) 57),Z3602,(R Z977 u52 52)⟩,⟨(R (R Z1320 u89 89) u122 122),Z2368,Z3840,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨Z501,(R u1 Z1659 1),(R (R Z2857 u120 120) u127 127),Z4107⟩,⟨(R u96 Z777 96),(R u6 Z1914 6),Z3386,(R u96 Z777 96)⟩,⟨(R u6 Z1077 6),(R (R Z2167 u105 105) u122 122),Z3661,(R u6 Z1077 6)⟩,⟨Z1379,Z2477,Z3877,Z1379⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1390,(R u57 (R u50 Z2493 50) 57),Z3882⟩,⟨Z527,(R (R Z1687 u105 105) u113 113),Z3052,Z4114⟩,⟨(R u1 Z798 1),(R u6 Z1924 6),Z3413,(R u1 Z798 1)⟩,⟨(R u70 Z1097 70),(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),Z3690,(R u70 Z1097 70)⟩⟩,⟨⟨(R u7 Z295 7),Z1488,(R (R Z2618 u52 52) u59 59),Z4033⟩,⟨Z590,(R (R Z1744 u66 66) u114 114),(R u125 (R u121 Z3148 121) 125),Z4145⟩,⟨Z873,(R u7 Z1974 7),Z3472,Z873⟩,⟨(R u71 Z1155 71),(R (R Z2302 u47 47) u61 61),Z3739,(R u71 Z1155 71)⟩⟩,⟨⟨(R u65 Z399 65),(R u63 Z1547 63),Z2703,Z4055⟩,⟨(R u6 Z653 6),Z1799,(R u96 Z3303 96),(R u6 Z653 6)⟩,⟨Z933,Z2038,Z3568,Z933⟩,⟨Z1274,Z2343,Z3787,Z1274⟩⟩,⟨⟨Z460,(R u96 Z1629 96),(R u63 Z2817 63),Z4079⟩,⟨(R u71 Z714 71),(R Z1875 u5 5),Z3341,(R u71 Z714 71)⟩,⟨Z996,Z2117,Z3613,Z996⟩,⟨(R Z1345 u59 59),(R (R Z2429 u107 107) u127 127),Z3860,(R Z1345 u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1428,(R u57 Z2505 57),Z4015⟩,⟨Z539,Z1698,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R (R Z4119 u56 56) u120 120)⟩,⟨(R u65 Z824 65),(R u70 Z1940 70),Z3424,(R u65 Z824 65)⟩,⟨Z1105,Z2263,Z3710,Z1105⟩⟩,⟨⟨(R u71 Z312 71),Z1500,(R Z2643 u113 113),Z4039⟩,⟨(R Z602 u5 5),(R u43 Z1751 43),Z3158,(R (R Z4158 u56 56) u120 120)⟩,⟨(R (R Z896 u66 66) u114 114),(R u71 Z1994 71),Z3505,(R (R Z896 u66 66) u114 114)⟩,⟨(R (R (R Z1187 u8 8) u32 32) u56 56),Z2330,Z3758,(R (R (R Z1187 u8 8) u32 32) u56 56)⟩⟩,⟨⟨Z424,(R u63 Z1553 63),(R Z2749 u113 113),Z4061⟩,⟨(R u70 Z670 70),Z1828,Z3317,(R u70 Z670 70)⟩,⟨(R Z947 u67 67),(R (R Z2061 u72 72) u120 120),Z3574,(R Z947 u67 67)⟩,⟨(R Z1292 u58 58),Z2351,Z3823,(R Z1292 u58 58)⟩⟩,⟨⟨(R Z469 u66 66),(R u96 (R Z1638 u92 92) 96),(R u63 Z2824 63),Z4085⟩,⟨(R u71 Z729 71),Z1883,Z3375,(R u71 Z729 71)⟩,⟨(R Z1003 u92 92),(R (R Z2138 u44 44) u58 58),Z3645,(R Z1003 u92 92)⟩,⟨(R (R (R Z1370 u89 89) u92 92) u123 123),Z2435,Z3864,(R (R (R Z1370 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1440,(R (R (R u50 Z2562 50) u52 52) u58 58),Z4020⟩,⟨Z554,(R u50 Z1707 50),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4135⟩,⟨Z847,(R u70 Z1950 70),Z3434,Z847⟩,⟨(R u7 Z1127 7),Z2267,Z3716,(R u7 Z1127 7)⟩⟩,⟨⟨(R u1 Z373 1),(R u96 Z1509 96),Z2682,(R (R Z4044 u56 56) u120 120)⟩,⟨(R u6 Z635 6),(R u43 Z1763 43),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R Z4163 u56 56) u120 120)⟩,⟨Z905,(R u71 Z2003 71),Z3517,Z905⟩,⟨(R u57 Z1220 57),Z2334,Z3763,(R u57 Z1220 57)⟩⟩,⟨⟨Z434,(R u96 Z1563 96),(R u50 Z2760 50),Z4068⟩,⟨(R u70 Z679 70),Z1837,Z3321,(R u70 Z679 70)⟩,⟨(R Z973 u52 52),(R u57 Z2070 57),Z3589,(R Z973 u52 52)⟩,⟨(R (R (R Z1317 u89 89) u92 92) u122 122),Z2360,Z3835,(R (R (R Z1317 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u43 Z484 43),(R u1 Z1650 1),(R (R Z2853 u120 120) u127 127),Z4102⟩,⟨Z752,Z1905,Z3382,Z752⟩,⟨(R u6 Z1073 6),Z2161,Z3654,(R u6 Z1073 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2474,Z3874,(R (R Z1374 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z1475 u89 89),Z2594,(R (R Z4028 u56 56) u120 120)⟩,⟨(R Z577 u92 92),Z1721,(R (R Z3104 u92 92) u122 122),Z4141⟩,⟨(R u50 Z858 50),(R u7 Z1962 7),Z3445,(R u50 Z858 50)⟩,⟨(R u71 Z1142 71),Z2276,Z3722,(R u71 Z1142 71)⟩⟩,⟨⟨(R u1 Z383 1),(R u96 Z1522 96),(R (R Z2695 u114 114) u120 120),Z4049⟩,⟨(R u6 Z647 6),Z1778,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u6 Z647 6)⟩,⟨Z926,Z2016,Z3550,Z926⟩,⟨(R u57 Z1229 57),Z2339,Z3780,(R u57 Z1229 57)⟩⟩,⟨⟨(R Z443 u2 2),(R Z1586 u127 127),(R u50 Z2771 50),(R (R Z4073 u56 56) u120 120)⟩,⟨(R u7 Z694 7),Z1849,Z3333,(R u7 Z694 7)⟩,⟨Z978,(R u57 (R u43 Z2078 43) 57),Z3603,Z978⟩,⟨(R (R Z1321 u92 92) u122 122),Z2369,Z3841,(R (R Z1321 u92 92) u122 122)⟩⟩,⟨⟨Z503,Z1661,(R u57 Z2926 57),Z4108⟩,⟨(R u96 Z781 96),(R u6 Z1915 6),Z3388,(R u96 Z781 96)⟩,⟨(R u70 Z1086 70),(R (R Z2168 u105 105) u122 122),Z3663,(R u70 Z1086 70)⟩,⟨Z1383,Z2483,Z3878,Z1383⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1391,(R u57 (R u50 Z2496 50) 57),Z3883⟩,⟨Z528,Z1693,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4115⟩,⟨(R u1 Z802 1),(R u6 Z1925 6),Z3415,(R u1 Z802 1)⟩,⟨(R u70 Z1100 70),Z2260,Z3696,(R u70 Z1100 70)⟩⟩,⟨⟨(R u7 Z296 7),Z1490,Z2627,Z4034⟩,⟨Z596,(R (R Z1745 u66 66) u114 114),(R u125 (R u121 Z3149 121) 125),Z4153⟩,⟨Z876,(R u7 Z1977 7),Z3473,Z876⟩,⟨(R u71 Z1156 71),(R u125 Z2305 125),Z3746,(R u71 Z1156 71)⟩⟩,⟨⟨(R u65 Z405 65),(R u63 Z1549 63),Z2707,Z4058⟩,⟨(R u70 Z661 70),(R (R Z1823 u44 44) u52 52),(R u96 Z3306 96),(R u70 Z661 70)⟩,⟨Z939,Z2039,Z3569,Z939⟩,⟨Z1275,Z2345,Z3789,Z1275⟩⟩,⟨⟨Z463,(R u96 (R Z1634 u92 92) 96),(R u63 Z2820 63),Z4081⟩,⟨(R u71 Z717 71),(R Z1876 u5 5),Z3352,(R u71 Z717 71)⟩,⟨(R Z998 u92 92),Z2122,Z3627,(R Z998 u92 92)⟩,⟨(R Z1346 u59 59),(R (R Z2431 u107 107) u127 127),Z3861,(R Z1346 u59 59)⟩⟩⟩,⟨⟨⟨Z161,Z1431,(R u50 Z2547 50),Z4016⟩,⟨(R Z551 u44 44),(R u50 Z1701 50),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4120⟩,⟨(R u65 Z830 65),(R u70 Z1944 70),Z3427,(R u65 Z830 65)⟩,⟨(R u7 Z1118 7),Z2264,Z3712,(R u7 Z1118 7)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1502 u32 32),(R (R Z2644 u113 113) u123 123),Z4040⟩,⟨(R Z627 u69 69),Z1752,Z3178,Z4159⟩,⟨Z898,(R u71 Z1997 71),Z3508,Z898⟩,⟨(R u96 Z1194 96),Z2331,Z3759,(R u96 Z1194 96)⟩⟩,⟨⟨Z425,(R Z1555 u32 32),Z2753,Z4063⟩,⟨(R u70 Z673 70),Z1830,Z3318,(R u70 Z673 70)⟩,⟨(R Z950 u67 67),(R (R Z2062 u72 72) u120 120),Z3575,(R Z950 u67 67)⟩,⟨(R Z1293 u58 58),Z2354,Z3824,(R Z1293 u58 58)⟩⟩,⟨⟨Z474,(R u96 (R Z1639 u92 92) 96),(R Z2829 u56 56),(R (R Z4086 u56 56) u120 120)⟩,⟨(R u71 Z730 71),Z1889,Z3376,(R u71 Z730 71)⟩,⟨Z1019,(R (R Z2140 u44 44) u58 58),Z3651,Z1019⟩,⟨(R (R (R Z1371 u89 89) u92 92) u123 123),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3866,(R (R (R Z1371 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z1450 u61 61),(R (R (R u50 Z2563 50) u52 52) u58 58),Z4023⟩,⟨Z566,(R u50 Z1710 50),(R (R (R Z3101 u92 92) u122 122) u123 123),(R (R Z4136 u56 56) u120 120)⟩,⟨(R u50 Z849 50),(R u70 Z1951 70),Z3437,(R u50 Z849 50)⟩,⟨(R u7 Z1129 7),Z2268,Z3718,(R u7 Z1129 7)⟩⟩,⟨⟨(R u1 Z376 1),(R u96 Z1518 96),Z2683,Z4045⟩,⟨(R u6 Z638 6),(R Z1769 u3 3),(R (R Z3183 u58 58) u61 61),Z4165⟩,⟨Z907,(R u71 Z2004 71),Z3524,Z907⟩,⟨(R u57 Z1223 57),Z2335,Z3775,(R u57 Z1223 57)⟩⟩,⟨⟨Z437,(R u96 Z1565 96),Z2761,Z4069⟩,⟨Z686,Z1839,Z3327,Z686⟩,⟨(R Z975 u52 52),(R u57 Z2072 57),Z3591,(R Z975 u52 52)⟩,⟨(R (R (R Z1318 u89 89) u92 92) u122 122),Z2362,Z3837,(R (R (R Z1318 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u43 Z490 43),(R u1 Z1653 1),(R (R Z2854 u120 120) u127 127),Z4104⟩,⟨(R (R Z760 u8 8) u32 32),(R u6 Z1909 6),Z3384,(R (R Z760 u8 8) u32 32)⟩,⟨(R u6 Z1074 6),(R (R Z2164 u105 105) u122 122),Z3656,(R u6 Z1074 6)⟩,⟨Z1377,Z2475,Z3875,Z1377⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1481,Z2606,Z4029⟩,⟨(R Z578 u92 92),Z1730,(R u125 (R u121 Z3136 121) 125),Z4142⟩,⟨(R u50 Z860 50),(R u7 Z1965 7),Z3446,(R u50 Z860 50)⟩,⟨(R u71 Z1144 71),Z2283,Z3733,(R u71 Z1144 71)⟩⟩,⟨⟨(R u1 Z385 1),(R u96 Z1523 96),(R (R Z2696 u114 114) u120 120),Z4051⟩,⟨(R u6 Z648 6),Z1784,(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64),(R u6 Z648 6)⟩,⟨Z928,Z2022,Z3563,Z928⟩,⟨(R u57 Z1234 57),Z2340,Z3782,(R u57 Z1234 57)⟩⟩,⟨⟨Z450,(R u96 Z1617 96),(R (R Z2800 u114 114) u120 120),Z4074⟩,⟨(R u7 Z697 7),Z1850,Z3335,(R u7 Z697 7)⟩,⟨Z981,(R u57 (R u43 Z2080 43) 57),Z3606,Z981⟩,⟨Z1322,Z2371,Z3854,Z1322⟩⟩,⟨⟨Z506,(R u65 Z1670 65),(R u57 Z2927 57),(R (R Z4109 u56 56) u120 120)⟩,⟨(R u96 Z784 96),(R u6 Z1920 6),Z3390,(R u96 Z784 96)⟩,⟨(R u70 Z1089 70),(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z3665,(R u70 Z1089 70)⟩,⟨Z1384,Z2485,Z3879,Z1384⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
