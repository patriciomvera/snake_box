import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2105252 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3539301) (lf 286725) (lf 286725)) (lf 127005875314855) (lf 128107132035209) (lf 1957999)) (node (node (lf 1433735) (lf 1835141) (lf 1433735) (lf 1433735)) (lf 12819226791) (lf 14430150867) (lf 3080313)) (node (node (lf 84022336846697872777953286) (lf 15435874321) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 833265998702641304) (lf 6241869851) (lf 3383707)) (node (node (lf 12684861595) (lf 128655343566906) (lf 12684861595) (lf 12684861595)) (lf 4228259873) (lf 196819964190790) (lf 3522869))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (lf 128105521160359) (lf 1679437) (lf 132507192090831)) (node (node (lf 1543675923) (lf 11274616839) (lf 1543675923) (lf 1543675923)) (lf 12282405043) (lf 972894631594852500) (lf 876603)) (node (node (lf 13745439023113) (lf 119856968712216) (lf 13745439023113) (lf 13745439023113)) (lf 855787295844221098) (lf 69825364451415) (lf 3358995)) (node (node (lf 12819112095) (lf 126458065109076) (lf 12819112095) (lf 12819112095)) (lf 46734412161093) (lf 1044962122311188646) (lf 3522881))) (node (node (node (lf 7379382255801213173892) (lf 3359103) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1417261) (lf 5436465223) (lf 9372026984762097385646)) (node (node (lf 46731190509587) (lf 1835015) (lf 46731190509587) (lf 46731190509587)) (lf 846777897163571364) (lf 8191327264458147414166) (lf 141304358887615)) (node (node (lf 7969714099905612644488) (lf 131952670539816) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12685107373) (lf 122610245099727) (lf 3244315)) (node (node (lf 1008894837821472912) (lf 136354072559706) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 56630151012419) (lf 1117020816129196200) (lf 3195211))) (node (node (node (lf 1679493) (lf 11275378728) (lf 1679493) (lf 1679493)) (lf 15906218149) (lf 16040845519) (lf 132507057856721)) (node (node (lf 117110136316053) (lf 12080021521) (lf 117110136316053) (lf 117110136316053)) (lf 105015642742935) (lf 136904298930389) (lf 17248952545)) (node (node (lf 120407194820755) (lf 109963377180726) (lf 120407194820755) (lf 120407194820755)) (lf 69823216672815) (lf 1153045214564909264) (lf 3375401)) (node (node (lf 94569275629700) (lf 139654620758136) (lf 94569275629700) (lf 94569275629700)) (lf 1477224663142154308) (lf 1071986469458690218) (lf 3490135)))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (lf 1035927981531652230) (lf 8560262138234951729288) (lf 69826572574823)) (node (node (lf 1695919) (lf 15704563818) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 14430134419) (lf 141303956185273)) (node (node (lf 100615985504407) (lf 16107044881) (lf 100615985504407) (lf 100615985504407)) (lf 1116994424494424216) (lf 120410684874907) (lf 3178765)) (node (node (lf 846764701413228692) (lf 116561655005256) (lf 846764701413228692) (lf 846764701413228692)) (lf 175926021685280) (lf 1612349146650951718) (lf 3473719))) (node (node (node (lf 581639) (lf 3408249) (lf 581639) (lf 581639)) (lf 8560081976655523119240) (lf 7315529805) (lf 132507192058031)) (node (node (lf 10403094675) (lf 12214255623) (lf 10403094675) (lf 10403094675)) (lf 12282388627) (lf 118761551593620) (lf 2097388)) (node (node (lf 1261021641035644936) (lf 131951596797976) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 855786745484361882) (lf 69825364418591) (lf 3227925)) (node (node (lf 14966579355) (lf 139652204838996) (lf 14966579355) (lf 14966579355)) (lf 97926090784102505085681668) (lf 132506789404873) (lf 3293509))) (node (node (node (lf 630801) (lf 3539327) (lf 630801) (lf 630801)) (lf 4094042157) (lf 6375989319) (lf 62129856946225)) (node (node (lf 46732801155093) (lf 15704342535) (lf 46732801155093) (lf 46732801155093)) (lf 846777897163456660) (lf 999917328870719638) (lf 140754603065534)) (node (node (lf 1269787) (lf 102266661453876) (lf 1269787) (lf 1269787)) (lf 851282596235411612) (lf 140202699612319) (lf 3244321)) (node (node (lf 1306066984232058915) (lf 16107962480) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 98531217785703672605851654) (lf 13355938164705535279146) (lf 3211601))) (node (node (node (lf 918828892453732484) (lf 12214902838) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228259887) (lf 62127843418185) (lf 8892402629997261095088)) (node (node (lf 7822230220957683957892) (lf 12482723857) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 855785096552431766) (lf 136903762026649) (lf 3187075)) (node (node (lf 981871590655615122) (lf 15033876534) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911309471) (lf 9445746397715736690848) (lf 3506473)) (node (lf 56627600613411) (lf 114912455614661) (lf 1941613) (lf 3244381)))) (node (node (node (node (lf 73733) (lf 3342701) (lf 73733) (lf 73733)) (lf 26940786647049) (lf 12175328519692063703115) (lf 69826572574767)) (node (node (lf 270353) (lf 16644087928) (lf 270353) (lf 270353)) (lf 7583703085) (lf 51132995510293) (lf 140754200363192)) (node (node (lf 118208171532435) (lf 17046683665) (lf 118208171532435) (lf 118208171532435)) (lf 105016045559979) (lf 120410617757850) (lf 3293453)) (node (node (lf 4228128799) (lf 126457259802696) (lf 4228128799) (lf 4228128799)) (lf 4765294659) (lf 131407277777095) (lf 3391803))) (node (node (node (lf 1630343) (lf 3506553) (lf 1630343) (lf 1630343)) (lf 1400875) (lf 100344827939109294114947140) (lf 131407411994831)) (node (node (lf 12013723795) (lf 13422362631) (lf 12013723795) (lf 12013723795)) (lf 33538661720085) (lf 188022797295638) (lf 1933500)) (node (node (lf 101715094462613) (lf 100066832859176) (lf 101715094462613) (lf 101715094462613)) (lf 4094124061) (lf 123710025195727) (lf 3277079)) (node (node (lf 1318945) (lf 128657222615126) (lf 1318945) (lf 1318945)) (lf 116561924366468) (lf 128108608430249) (lf 3227975))) (node (node (node (lf 630813) (lf 1106053) (lf 630813) (lf 630813)) (lf 7315365933) (lf 14027448519) (lf 1657386792661942320)) (node (node (lf 86321931657363) (lf 16643981319) (lf 86321931657363) (lf 86321931657363)) (lf 170427993604118) (lf 119311441764505) (lf 17249067257)) (node (node (lf 10404224882845128286226) (lf 119858847760436) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4228341791) (lf 9371954918371161129118) (lf 3195173)) (node (node (lf 29140078338083) (lf 131956831289446) (lf 29140078338083) (lf 29140078338083)) (lf 127008023109831) (lf 130307900334283) (lf 3375445))) (node (node (node (lf 385055) (lf 13422862408) (lf 385055) (lf 385055)) (lf 7449600047) (lf 132505178595529) (lf 1859795)) (node (node (lf 47830433718291) (lf 14227767313) (lf 47830433718291) (lf 47830433718291)) (lf 136901614297269) (lf 136903761928345) (lf 3293443)) (node (node (lf 2214830101) (lf 136351656640566) (lf 2214830101) (lf 2214830101)) (lf 140200551833775) (lf 7315431461) (lf 3309867)) (node (lf 56628003266595) (lf 128107668906183) (lf 7584194605) (lf 3318163)))) (node (node (node (node (lf 1122437) (lf 3342703) (lf 1122437) (lf 1122437)) (lf 1333091880732491784) (lf 129207314800843) (lf 69826438291503)) (node (node (lf 1319057) (lf 1105937) (lf 1319057) (lf 1319057)) (lf 132503030849705) (lf 1531274456545656852) (lf 1040491)) (node (node (lf 7895918115861830975622) (lf 100065759117336) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103916399583387) (lf 1567303803656110108) (lf 3244303)) (node (node (lf 6375596055) (lf 139651399532616) (lf 6375596055) (lf 6375596055)) (lf 4899512387) (lf 131407143297191) (lf 3375425))) (node (node (node (lf 79791760533807327459983364) (lf 3195259) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129205167055019) (lf 15906513101) (lf 140203773452495)) (node (node (lf 7748434236364146507923) (lf 14362001415) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1387141674136010772) (lf 122610110881991) (lf 8523735103)) (node (node (lf 119307280490633) (lf 119858042454056) (lf 119307280490633) (lf 119307280490633)) (lf 11658617006051033448476) (lf 140202833862871) (lf 3473689)) (node (node (lf 123705863954585) (lf 15034171482) (lf 123705863954585) (lf 123705863954585)) (lf 47834058006599) (lf 136904835670185) (lf 3408201))) (node (node (node (lf 1417361) (lf 1187973) (lf 1417361) (lf 1417361)) (lf 15906218155) (lf 14966972619) (lf 132507192107217)) (node (node (lf 117108525670547) (lf 10200743953) (lf 117108525670547) (lf 117108525670547)) (lf 105015777091751) (lf 136903762043081) (lf 141304358969569)) (node (node (lf 102814874558611) (lf 131953475846196) (lf 102814874558611) (lf 102814874558611)) (lf 8523341879) (lf 123710025179297) (lf 3211559)) (node (node (lf 3557105701) (lf 136355146301546) (lf 3557105701) (lf 3557105701)) (lf 1646665) (lf 131407411962027) (lf 3359063))) (node (node (node (lf 1302673) (lf 14362386518) (lf 1302673) (lf 1302673)) (lf 16040468655) (lf 8855378520966094717072) (lf 2039929)) (node (node (lf 30238650327059) (lf 14630469649) (lf 30238650327059) (lf 30238650327059)) (lf 101716973658265) (lf 9150593986187843141784) (lf 3449251)) (node (node (lf 6241361941) (lf 117660227125306) (lf 6241361941) (lf 6241361941)) (lf 1144019321196298398) (lf 195720318058532) (lf 3391797)) (node (lf 88859811084653856798556166) (lf 128107668906181) (lf 15906726061) (lf 3391845))))) (node (node (node (node (node (lf 286739) (lf 3359079) (lf 286739) (lf 286739)) (lf 127005875364007) (lf 8560262142083443769540) (lf 62129856929895)) (node (node (lf 1695879) (lf 15435874309) (lf 1695879) (lf 1695879)) (lf 16040452263) (lf 14698586323) (lf 3080313)) (node (node (lf 84023517438318590189256710) (lf 15436226662) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1116994424628740264) (lf 12765570287955624935450) (lf 3178761)) (node (node (lf 10805813397) (lf 131953878499386) (lf 10805813397) (lf 10805813397)) (lf 4094042145) (lf 196819964190758) (lf 3359031))) (node (node (node (lf 73735) (lf 3482023) (lf 73735) (lf 73735)) (lf 128104984289445) (lf 7315497035) (lf 132507192090799)) (node (node (lf 1812111379) (lf 11275395112) (lf 1812111379) (lf 1812111379)) (lf 12550840499) (lf 118761551708308) (lf 745531)) (node (node (lf 18143619768329) (lf 15033630744) (lf 18143619768329) (lf 18143619768329)) (lf 855787295844221082) (lf 52232909938719) (lf 3391763)) (node (node (lf 14966595743) (lf 128657088397396) (lf 14966595743) (lf 14966595743)) (lf 5167980613) (lf 1071984270166769830) (lf 3547567))) (node (node (node (lf 7379454313395251101828) (lf 3383707) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288703019) (lf 6376005711) (lf 9372022478413690945710)) (node (node (lf 46732801122323) (lf 1835143) (lf 46732801122323) (lf 46732801122323)) (lf 846777897163571348) (lf 999917878962176150) (lf 141304358756543)) (node (node (lf 7969822186296669536392) (lf 136350717116456) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12685107357) (lf 140202699612375) (lf 3277083)) (node (node (lf 1008894837687255184) (lf 139652607492186) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 56630687883331) (lf 1117024664621220008) (lf 3244363))) (node (node (node (lf 1417373) (lf 12080021509) (lf 1417373) (lf 1417373)) (lf 15906349229) (lf 8781650092566125297862) (lf 141303419347153)) (node (node (lf 117110136348821) (lf 12080783412) (lf 117110136348821) (lf 117110136348821)) (lf 855785096552530086) (lf 123709622493337) (lf 141303956250849)) (node (node (lf 120409073901723) (lf 116560447045686) (lf 120409073901723) (lf 120409073901723)) (lf 69823216672799) (lf 1013431976446263456) (lf 3408169)) (node (lf 98967590576260) (lf 1477220814650114056) (lf 1071986469458493610) (lf 3539287)))) (node (node (node (node (lf 1204359) (lf 3506535) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 8560262142083443769480) (lf 62129856897103)) (node (node (lf 927837191354318982) (lf 16107044869) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719401) (lf 14698569875) (lf 141303956054201)) (node (node (lf 118208171548823) (lf 16107315312) (lf 118208171548823) (lf 118208171548823)) (lf 1531963) (lf 122060489244874) (lf 3195149)) (node (node (lf 1302559) (lf 117661166649416) (lf 1302559) (lf 1302559)) (lf 1441185969645944864) (lf 131407277777123) (lf 3506487))) (node (node (node (lf 1122439) (lf 3424633) (lf 1122439) (lf 1122439)) (lf 8560118005452542083208) (lf 6241755205) (lf 140203907735759)) (node (node (lf 12013707411) (lf 12214919222) (lf 12013707411) (lf 12013707411)) (lf 12550824083) (lf 1761367) (lf 17181802684)) (node (node (lf 1261025489527685128) (lf 136349643374616) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1548349) (lf 12913148743045081579550) (lf 3162391)) (node (node (lf 12819095703) (lf 119861129461846) (lf 12819095703) (lf 12819095703)) (lf 117111747322053) (lf 132506789404841) (lf 3342661))) (node (node (node (lf 237573) (lf 57349) (lf 237573) (lf 237573)) (lf 7315267629) (lf 7449731143) (lf 62129722499121)) (node (node (lf 46732801187861) (lf 15704580202) (lf 46732801187861) (lf 46732801187861)) (lf 1499191) (lf 123709622509781) (lf 140754602934462)) (node (node (lf 50029725442067) (lf 109963242962996) (lf 50029725442067) (lf 50029725442067)) (lf 1564735) (lf 140202699579599) (lf 3277089)) (node (node (lf 1351717) (lf 16644833400) (lf 1351717) (lf 1351717)) (lf 118211393167559) (lf 131407546245347) (lf 3244369))) (node (node (node (lf 253969) (lf 12482723845) (lf 253969) (lf 253969)) (lf 7449485359) (lf 12396576851988690042896) (lf 9445818464107209818288)) (node (node (lf 7822230220957885309060) (lf 12483436602) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 855784546461073558) (lf 136904298930377) (lf 3195139)) (node (node (lf 981886983952629915) (lf 126456051843126) (lf 981886983952629915) (lf 981886983952629915)) (lf 140200551866551) (lf 1153045214162190496) (lf 3522857)) (node (lf 30239724216359) (lf 119310502125765) (lf 7584194667) (lf 3277149)))) (node (node (node (node (lf 172037) (lf 3162479) (lf 172037) (lf 172037)) (lf 1333091880732508196) (lf 12175328519692063694914) (lf 69826438324327)) (node (node (lf 401425) (lf 17046683653) (lf 401425) (lf 401425)) (lf 7583703081) (lf 186923151433796) (lf 140754200232120)) (node (node (lf 118209782145171) (lf 17046839422) (lf 118209782145171) (lf 118209782145171)) (lf 105016045559963) (lf 999919527894007962) (lf 3326221)) (node (node (lf 6375612447) (lf 128656283091016) (lf 6375612447) (lf 6375612447)) (lf 1450199766641705027) (lf 131407277777063) (lf 3277117))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (lf 10994736874783114616866) (lf 13758980293) (lf 131407411994799)) (node (node (lf 14161207443) (lf 13422878792) (lf 14161207443) (lf 14161207443)) (lf 169328817643556) (lf 188022327394326) (lf 17181802684)) (node (node (lf 101715631349911) (lf 102265856147496) (lf 101715631349911) (lf 101715631349911)) (lf 33539064504349) (lf 140202833862875) (lf 3375385)) (node (node (lf 2214846489) (lf 131955757547606) (lf 2214846489) (lf 2214846489)) (lf 1630279) (lf 136905372803273) (lf 3293511))) (node (node (node (lf 630829) (lf 139269) (lf 630829) (lf 630829)) (lf 11879686315) (lf 14966989007) (lf 1657386792527724592)) (node (node (lf 99516071190675) (lf 16644104312) (lf 99516071190675) (lf 99516071190675)) (lf 1396149973036613654) (lf 123709622509769) (lf 17249067249)) (node (node (lf 10404368998033204142098) (lf 15033860148) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8523341883) (lf 9371954918370892693662) (lf 3227941)) (node (node (lf 3557072931) (lf 136354877866086) (lf 3557072931) (lf 3557072931)) (lf 963883583378350214) (lf 130307900334251) (lf 3391829))) (node (node (node (lf 647199) (lf 14227767301) (lf 647199) (lf 647199)) (lf 11879702699) (lf 123709085556937) (lf 1859763)) (node (node (lf 30238650343447) (lf 14228267092) (lf 30238650343447) (lf 30238650343447)) (lf 101717107875993) (lf 8265118743802991411352) (lf 3318163)) (node (node (lf 4093911069) (lf 139650191573046) (lf 4093911069) (lf 4093911069)) (lf 140200551833759) (lf 23891640388) (lf 3178801)) (node (lf 56628540137507) (lf 119310502125705) (lf 13429734148749316948012) (lf 3342687)))) (node (node (node (node (lf 1220741) (lf 3375473) (lf 1220741) (lf 1220741)) (lf 101716168335525) (lf 119860593524939) (lf 110621361574202983892762670)) (node (node (lf 1450129) (lf 1187975) (lf 1450129) (lf 1450129)) (lf 797232803100295312) (lf 119311307530389) (lf 1040475)) (node (node (lf 7896026205551422750854) (lf 102264782405656) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015911276715) (lf 1567303803656044572) (lf 3260687)) (node (node (lf 6375858207) (lf 117661971955796) (lf 6375858207) (lf 6375858207)) (lf 46734412128323) (lf 1071984270166999238) (lf 3408193))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 102266259734699) (lf 15906480325) (lf 140203773452463)) (node (node (lf 1220629) (lf 14362402902) (lf 1220629) (lf 1220629)) (lf 103916265447603) (lf 122610110881943) (lf 8523604031)) (node (node (lf 119309428007061) (lf 15033761832) (lf 119309428007061) (lf 119309428007061)) (lf 103916399665325) (lf 123710025162911) (lf 3490073)) (node (node (lf 123705863938201) (lf 126458467762266) (lf 123705863938201) (lf 123705863938201)) (lf 56630151028807) (lf 1117024664621465800) (lf 3457353))) (node (node (node (lf 1679505) (lf 10200743941) (lf 1679505) (lf 1679505)) (lf 11879686309) (lf 16040714443) (lf 132507192107185)) (node (node (lf 117110136283283) (lf 10201735192) (lf 117110136283283) (lf 117110136283283)) (lf 105015777091735) (lf 119311441666201) (lf 141304358904033)) (node (node (lf 120407060603027) (lf 136351522422836) (lf 120407060603027) (lf 120407060603027)) (lf 8523341871) (lf 141302345490641) (lf 3227943)) (node (node (lf 3557138469) (lf 139653681234026) (lf 3557138469) (lf 3557138469)) (lf 44535120453701) (lf 131407411765419) (lf 3408215))) (node (node (node (lf 1433745) (lf 14630469637) (lf 1433745) (lf 1433745)) (lf 11745452199) (lf 8855446076609906966672) (lf 3080313)) (node (node (lf 47830836371475) (lf 14630920282) (lf 47830836371475) (lf 47830836371475)) (lf 136901614280873) (lf 9150593986187708924056) (lf 3482023)) (node (node (lf 6241624093) (lf 119859250413626) (lf 6241624093) (lf 6241624093)) (lf 1144019321196232862) (lf 195720318058532) (lf 3424565)) (node (lf 88859811120685952352403462) (lf 119310502109321) (lf 16175177933) (lf 3424613))))) (node (node (node (node (node (lf 548899) (lf 3408231) (lf 548899) (lf 548899)) (lf 819750800968704134) (lf 7969930299079227113608) (lf 69826572574827)) (node (node (lf 1433759) (lf 15436128358) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 14295916691) (lf 3080313)) (node (node (lf 100615582834835) (lf 15704342545) (lf 100615582834835) (lf 100615582834835)) (lf 1116994424628740248) (lf 122610245066955) (lf 3211529)) (node (node (lf 12684894365) (lf 136351925076026) (lf 12684894365) (lf 12684894365)) (lf 1441185969645944864) (lf 1612349146650951718) (lf 3408183))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (lf 128105521225897) (lf 5436448837) (lf 140203907735783)) (node (node (lf 1234000593027235859) (lf 12080021511) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12148170899) (lf 972894631594852500) (lf 1702429935492874298)) (node (node (lf 18143619751945) (lf 126454038577176) (lf 18143619751945) (lf 18143619751945)) (lf 855787295844155546) (lf 69825364451407) (lf 3522835)) (node (node (lf 10671579287) (lf 131955623329876) (lf 10671579287) (lf 10671579287)) (lf 5704851525) (lf 1071983720075411622) (lf 3490115))) (node (node (node (lf 237585) (lf 3441023) (lf 237585) (lf 237585)) (lf 3020251173) (lf 7449747535) (lf 1974385)) (node (node (lf 29139004497941) (lf 15435874311) (lf 29139004497941) (lf 29139004497941)) (lf 828761849185206420) (lf 972895731106496662) (lf 140203773386943)) (node (node (lf 7969822190145161576584) (lf 139649252048936) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12685058221) (lf 122610245099679) (lf 3178785)) (node (node (lf 2617548835) (lf 15436873830) (lf 2617548835) (lf 2617548835)) (lf 56630687948871) (lf 1925227) (lf 3457357))) (node (node (node (lf 1679517) (lf 12080685108) (lf 1679517) (lf 1679517)) (lf 1433647) (lf 1712209) (lf 9445818464107210014928)) (node (node (lf 6641530511650192507012) (lf 12214255633) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 855785096552530070) (lf 136903762026697) (lf 1157564758855909600)) (node (node (lf 120409073868947) (lf 117659958689846) (lf 120409073868947) (lf 120409073868947)) (lf 96114251522628260181950494) (lf 1153045214564909216) (lf 3424553)) (node (lf 1368103) (lf 1477224663142154248) (lf 1062978719843958954) (lf 3391835)))) (node (node (node (node (lf 9798992004) (lf 3539303) (lf 9798992004) (lf 9798992004)) (lf 26940786663461) (lf 8560262142083443753096) (lf 62129856897071)) (node (node (lf 1187857) (lf 16107217008) (lf 1187857) (lf 1187857)) (lf 7583703087) (lf 981902380739747986) (lf 136904835801273)) (node (node (lf 118209782161559) (lf 16643981329) (lf 118209782161559) (lf 118209782161559)) (lf 11584834534455803985946) (lf 122060489244826) (lf 3244301)) (node (node (lf 2214846491) (lf 119860189937736) (lf 2214846491) (lf 2214846491)) (lf 175926021586976) (lf 128108608643271) (lf 3522871))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (lf 8560118009301034123400) (lf 7315497029) (lf 140203907735727)) (node (node (lf 14161191059) (lf 12482723847) (lf 14161191059) (lf 14161191059)) (lf 837769598330101906) (lf 52232641372183) (lf 2097340)) (node (node (lf 1261025489527668744) (lf 139648178307096) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 4094124085) (lf 12913288357382577569822) (lf 3211543)) (node (node (lf 14966579351) (lf 15034138710) (lf 14966579351) (lf 14966579351)) (lf 112163609419908) (lf 136904835915977) (lf 3162439))) (node (node (node (lf 368645) (lf 1105925) (lf 368645) (lf 368645)) (lf 4094009381) (lf 7449862223) (lf 1657386792662171728)) (node (node (lf 83417800140907063963435012) (lf 16107044871) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 170428463505446) (lf 119311441764553) (lf 1153061708313116862)) (node (node (lf 50031738724379) (lf 116560312827956) (lf 50031738724379) (lf 50031738724379)) (lf 4228341815) (lf 140202699579551) (lf 3359011)) (node (node (lf 29139809902627) (lf 17047486590) (lf 29139809902627) (lf 29139809902627)) (lf 127007486189767) (lf 131407546245323) (lf 3260753))) (node (node (node (lf 385041) (lf 12483338298) (lf 385041) (lf 385041)) (lf 4228243495) (lf 12396716465226540220432) (lf 9445818464106941382832)) (node (node (lf 1237015) (lf 13422362641) (lf 1237015) (lf 1237015)) (lf 101717107974313) (lf 123709622395033) (lf 3219847)) (node (node (lf 1286173) (lf 128655075131446) (lf 1286173) (lf 1286173)) (lf 140200551866543) (lf 15772475619) (lf 3162411)) (node (lf 56628003282983) (lf 128106595147973) (lf 7315742797) (lf 3342685)))) (node (node (node (node (lf 303109) (lf 3211631) (lf 303109) (lf 303109)) (lf 1333088032240467976) (lf 129206509478091) (lf 61030076833871)) (node (node (lf 663569) (lf 17046741118) (lf 663569) (lf 663569)) (lf 91882494582086001678942224) (lf 186923151433748) (lf 136904768684216)) (node (node (lf 118209782210711) (lf 92369177608216) (lf 118209782210711) (lf 118209782210711)) (lf 103916399648939) (lf 51133398294605) (lf 3162383)) (node (node (lf 6375596059) (lf 131954818023496) (lf 6375596059) (lf 6375596059)) (lf 1613893) (lf 131407143526567) (lf 3309887))) (node (node (node (lf 40134926082057) (lf 3162491) (lf 40134926082057) (lf 40134926082057)) (lf 129204361732267) (lf 15906480331) (lf 140203773485263)) (node (node (lf 12013756563) (lf 14227767303) (lf 12013756563) (lf 12013756563)) (lf 169328817643540) (lf 1540282755446259734) (lf 2089087)) (node (node (lf 101715631349909) (lf 116559507521576) (lf 101715631349909) (lf 101715631349909)) (lf 4094074925) (lf 123710025195679) (lf 3408153)) (node (node (lf 2214830105) (lf 136353804124246) (lf 2214830105) (lf 2214830105)) (lf 47833655337027) (lf 136905372803241) (lf 3342663))) (node (node (node (lf 9887797121271134814212) (lf 1187845) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11611234469) (lf 16040730831) (lf 132507192107241)) (node (node (lf 117108257235091) (lf 17046683655) (lf 117108257235091) (lf 117108257235091)) (lf 105015777091763) (lf 136904298930391) (lf 17249067233)) (node (node (lf 102815008792731) (lf 126455917625396) (lf 102815008792731) (lf 102815008792731)) (lf 4228309039) (lf 9371950412022486253726) (lf 3309861)) (node (node (lf 29140078370853) (lf 139653412798566) (lf 29140078370853) (lf 29140078370853)) (lf 1035941177416278150) (lf 130307900137643) (lf 3473749))) (node (node (node (lf 647215) (lf 14228168788) (lf 647215) (lf 647215)) (lf 11879702695) (lf 132506252353737) (lf 1728691)) (node (node (lf 47830836387863) (lf 14362001425) (lf 47830836387863) (lf 47830836387863)) (lf 136901614297257) (lf 9150593986187843240088) (lf 3350935)) (node (node (lf 6241394717) (lf 109963645616186) (lf 6241394717) (lf 6241394717)) (lf 860289795624386718) (lf 23891640356) (lf 3211569)) (node (lf 56628540203047) (lf 128106595147913) (lf 16175177963) (lf 3514795)))) (node (node (node (node (lf 1351813) (lf 3408241) (lf 1351813) (lf 1351813)) (lf 128104447402149) (lf 128656686547147) (lf 132507192090855)) (node (node (lf 1712273) (lf 10200743943) (lf 1712273) (lf 1712273)) (lf 1080961229026328720) (lf 119311307415701) (lf 1040443)) (node (node (lf 1253401) (lf 109961363914776) (lf 1253401) (lf 1253401)) (lf 105015911211163) (lf 1826911) (lf 3293455)) (node (node (lf 10805829787) (lf 119860995244116) (lf 10805829787) (lf 10805829787)) (lf 5167947843) (lf 1071984270166999206) (lf 3440961))) (node (node (node (lf 110512261243017) (lf 3342715) (lf 110512261243017) (lf 110512261243017)) (lf 128654538801323) (lf 1062963875027697860) (lf 8855513644349823500462)) (node (node (lf 29138736029715) (lf 14630469639) (lf 29138736029715) (lf 29138736029715)) (lf 103915996995733) (lf 122609976631447) (lf 1720444884026638398)) (node (node (lf 119309428072601) (lf 126455112319016) (lf 119309428072601) (lf 119309428072601)) (lf 103916399665309) (lf 140202833862863) (lf 3522841)) (node (node (lf 725166411895472272) (lf 128657491050586) (lf 725166411895472272) (lf 725166411895472272)) (lf 56630687899719) (lf 1117024664621465768) (lf 3490121))) (node (node (node (lf 1286277) (lf 10201636888) (lf 1286277) (lf 1286277)) (lf 12685025453) (lf 14966972615) (lf 141303419363561)) (node (node (lf 99516339658901) (lf 11274616849) (lf 99516339658901) (lf 99516339658901)) (lf 105015642841255) (lf 136903762043033) (lf 17249018097)) (node (node (lf 120409073885339) (lf 139650057355316) (lf 120409073885339) (lf 120409073885339)) (lf 8523341855) (lf 141302345490593) (lf 3309863)) (node (node (lf 88253503491431971867082756) (lf 136355548954736) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 40136939708425) (lf 129207851638955) (lf 3424599))) (node (node (node (lf 1695889) (lf 14630821978) (lf 1695889) (lf 1695889)) (lf 12819226795) (lf 8855446076609906933904) (lf 3080313)) (node (node (lf 47832446984211) (lf 1835025) (lf 47832446984211) (lf 47832446984211)) (lf 136901614280857) (lf 1794139) (lf 3514795)) (node (node (lf 10805813403) (lf 15033909306) (lf 10805813403) (lf 10805813403)) (lf 1144019320927797406) (lf 1892455) (lf 3473717)) (node (lf 100617059377319) (lf 128106595131529) (lf 16175177901) (lf 3457381))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424615) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1035923583082487942) (lf 8560226109437932765320) (lf 62129856929871)) (node (node (lf 1695903) (lf 15704342533) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 14698602707) (lf 141303956185305)) (node (node (lf 118207768879251) (lf 15704662122) (lf 118207768879251) (lf 118207768879251)) (lf 1116994424628641944) (lf 122610245001371) (lf 3227913)) (node (node (lf 12684861589) (lf 139650460008506) (lf 12684861589) (lf 12684861589)) (lf 175926021685296) (lf 196819494158374) (lf 3424567))) (node (node (node (lf 319495) (lf 3375481) (lf 319495) (lf 319495)) (lf 6789194545579406164104) (lf 6241787981) (lf 132507192058063)) (node (node (lf 10134659219) (lf 12080701492) (lf 10134659219) (lf 10134659219)) (lf 12550856883) (lf 117112082825364) (lf 17248919741)) (node (node (lf 1261025489527685140) (lf 128653061865496) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 846779546229620890) (lf 69825364418639) (lf 3195157)) (node (node (lf 12819095707) (lf 136353669906516) (lf 12819095707) (lf 12819095707)) (lf 5704884293) (lf 136905372803303) (lf 3195205))) (node (node (node (lf 368657) (lf 3473791) (lf 368657) (lf 368657)) (lf 3288703013) (lf 5302214727) (lf 62129856946257)) (node (node (lf 46731190542357) (lf 15436144742) (lf 46731190542357) (lf 46731190542357)) (lf 846776247694688404) (lf 999917878962077846) (lf 140754603065566)) (node (node (lf 7969822190145161560200) (lf 100067638165556) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12685058205) (lf 140202699612367) (lf 3211553)) (node (node (lf 2885984291) (lf 15705309290) (lf 2885984291) (lf 2885984291)) (lf 98530627489893313900199942) (lf 61030211084363) (lf 3178833))) (node (node (node (lf 1679533) (lf 12214255621) (lf 1679533) (lf 1679533)) (lf 3288719399) (lf 62127843434569) (lf 9445818464107210014896)) (node (node (lf 7822122132367603810436) (lf 12215001142) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 828762948696850582) (lf 119311307448473) (lf 3162371)) (node (node (lf 837756402579759250) (lf 119858981978166) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911309487) (lf 1153045214564843680) (lf 3457321)) (node (lf 30239321546787) (lf 1477224663142137864) (lf 1071985919098699946) (lf 3195229)))) (node (node (node (node (lf 1089541) (lf 3359083) (lf 1089541) (lf 1089541)) (lf 26940786663433) (lf 1663051) (lf 69826572574799)) (node (node (lf 139273) (lf 16643981317) (lf 139273) (lf 139273)) (lf 3288703017) (lf 1744981) (lf 140754200363224)) (node (node (lf 100615985488019) (lf 16644186232) (lf 100615985488019) (lf 100615985488019)) (lf 105016045559987) (lf 122060489179290) (lf 3260685)) (node (node (lf 2214846487) (lf 15034024008) (lf 2214846487) (lf 2214846487)) (lf 175925887369248) (lf 128108608643239) (lf 3359035))) (node (node (node (lf 1368199) (lf 3473785) (lf 1368199) (lf 1368199)) (lf 8560118009301034107016) (lf 7315628109) (lf 140203773485287)) (node (node (lf 10403111059) (lf 12483354682) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 188022797295686) (lf 17181802684)) (node (node (lf 88520954929301) (lf 98967321215016) (lf 88520954929301) (lf 88520954929301)) (lf 4094124077) (lf 123710025195735) (lf 3227927)) (node (node (lf 14966841503) (lf 126458199326806) (lf 14966841503) (lf 14966841503)) (lf 116561655931012) (lf 136904835915945) (lf 3211591))) (node (node (node (lf 368669) (lf 1089543) (lf 368669) (lf 368669)) (lf 7315234853) (lf 14027448523) (lf 1657386792662171696)) (node (node (lf 83418980732527781374738436) (lf 16107233392) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 170428463505430) (lf 136903762043093) (lf 140203706269886)) (node (node (lf 50031738707987) (lf 117659824472116) (lf 50031738707987) (lf 50031738707987)) (lf 4228341807) (lf 8265145767599913156766) (lf 3178789)) (node (node (lf 2751766563) (lf 128658296356966) (lf 2751766563) (lf 2751766563)) (lf 127008023060679) (lf 131407546245291) (lf 3342673))) (node (node (node (lf 647185) (lf 13422362629) (lf 647185) (lf 647185)) (lf 7449468967) (lf 123709085573321) (lf 9445818463007429755056)) (node (node (lf 30238247673875) (lf 13422960712) (lf 30238247673875) (lf 30238247673875)) (lf 101717107974297) (lf 136904298930329) (lf 3227907)) (node (node (lf 2214830107) (lf 131953610063926) (lf 2214830107) (lf 2214830107)) (lf 140200551866527) (lf 15705358563) (lf 3244331)) (node (lf 56628540153895) (lf 128107132035271) (lf 7584194637) (lf 3162463)))) (node (node (node (node (lf 565253) (lf 3285391) (lf 565253) (lf 565253)) (lf 1333091880732508168) (lf 129207314784459) (lf 69826438291535)) (node (node (lf 1187977) (lf 1187847) (lf 1187977) (lf 1187977)) (lf 97318524526761) (lf 186922681532436) (lf 1153058409375531192)) (node (node (lf 6715326495144419672198) (lf 98966247473176) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103916399648923) (lf 51133398294557) (lf 3211535)) (node (node (lf 4228112407) (lf 136352864600136) (lf 4228112407) (lf 4228112407)) (lf 46734143692867) (lf 127008828350631) (lf 3350935))) (node (node (node (lf 79790579942186610048679940) (lf 3187075) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129205167038635) (lf 14027432133) (lf 140203773485231)) (node (node (lf 14161240211) (lf 14228185172) (lf 14161240211) (lf 14161240211)) (lf 169328347742228) (lf 122610110882003) (lf 8523735135)) (node (node (lf 101715094446217) (lf 117659019165736) (lf 101715094446217) (lf 101715094446217)) (lf 4094074909) (lf 123710025162959) (lf 3424537)) (node (node (lf 10625473221738958618640) (lf 139652339056726) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 56629748359235) (lf 132506789159081) (lf 3375433))) (node (node (node (lf 1286289) (lf 1089553) (lf 1286289) (lf 1286289)) (lf 12684992683) (lf 13893198023) (lf 141303419363565)) (node (node (lf 99516339626131) (lf 17046757502) (lf 99516339626131) (lf 99516339626131)) (lf 101717107957927) (lf 123709622509721) (lf 141304358969585)) (node (node (lf 120407194837147) (lf 128654940913716) (lf 120407194837147) (lf 120407194837147)) (lf 4228309023) (lf 141302345490649) (lf 3162407)) (node (node (lf 3020234789) (lf 131957099724906) (lf 3020234789) (lf 3020234789)) (lf 1035945575865442438) (lf 131407411962059) (lf 3490133))) (node (node (node (lf 9961593105864873607174) (lf 14362001413) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819243183) (lf 8265082710607389065360) (lf 15168323762)) (node (node (lf 47832447000599) (lf 14362484822) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297241) (lf 9150562459341049888920) (lf 3416479)) (node (node (lf 4093878293) (lf 116560715481146) (lf 4093878293) (lf 4093878293)) (lf 1144019321196298414) (lf 23891312676) (lf 3375413)) (node (lf 88858040197222780681601030) (lf 128107132035269) (lf 15906726093) (lf 3375461)))) (node (node (node (node (lf 1613957) (lf 3441009) (lf 1613957) (lf 1613957)) (lf 101716168335497) (lf 128657491869899) (lf 140203907735787)) (node (node (lf 1204243) (lf 10201653272) (lf 1204243) (lf 1204243)) (lf 1080961228892078224) (lf 118761551708356) (lf 876635)) (node (node (lf 18143619768341) (lf 116558433779736) (lf 18143619768341) (lf 18143619768341)) (lf 102816351084699) (lf 52232909938767) (lf 3326223)) (node (node (lf 10805829783) (lf 15034122324) (lf 10805829783) (lf 10805829783)) (lf 5704818755) (lf 8781695141208057757862) (lf 3473729))) (node (node (node (lf 6198790635083801870468) (lf 3416479) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128655344107691) (lf 1695823) (lf 9372026984762365821102)) (node (node (lf 46730922074131) (lf 14630838362) (lf 46730922074131) (lf 46730922074131)) (lf 103916265447573) (lf 999917878962176198) (lf 141304358887647)) (node (node (lf 6789122479188201341064) (lf 128654135607336) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12685107381) (lf 140202833862815) (lf 3162395)) (node (node (lf 1008894837821505680) (lf 131956025983066) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 47834057990211) (lf 1080992019110232232) (lf 3539273))) (node (node (node (lf 1417349) (lf 11274616837) (lf 1417349) (lf 1417349)) (lf 12684992677) (lf 16040714439) (lf 141303419347177)) (node (node (lf 117108525703317) (lf 11275477032) (lf 117108525703317) (lf 117108525703317)) (lf 105015642841239) (lf 123709622493385) (lf 17249018081)) (node (node (lf 102815008776339) (lf 102266795671606) (lf 102815008776339) (lf 102815008776339)) (lf 69823216705591) (lf 141302345441489) (lf 3326247)) (node (node (lf 99517413531813) (lf 139654083887216) (lf 99517413531813) (lf 99517413531813)) (lf 44535120437257) (lf 1071986469458690250) (lf 3473751))) (node (node (node (lf 1302663) (lf 1835013) (lf 1302663) (lf 1302663)) (lf 16040452267) (lf 8855446076609772716176) (lf 3080313)) (node (node (lf 47832447049751) (lf 1835153) (lf 47832447049751) (lf 47832447049751)) (lf 136901614182553) (lf 6376104027) (lf 3547567)) (node (node (lf 10537361557) (lf 126456320278586) (lf 10537361557) (lf 10537361557)) (lf 4228358193) (lf 61029808136231) (lf 3506485)) (node (lf 127005338443943) (lf 128107668971721) (lf 1080994218401956012) (lf 3506533))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x324f1c10d0989 0xbcc0a249e58912 0x27a6351897c93cf 0xb1a4f5c71700ed) (w 0x74c4a9833f01a6 0x1bac00381c90396 0x9c403b87170dda 0x230443f82cd0b06)) (q (w 0x1c5a0e4c09f11fa 0x1c03b86eb1076 0x27be0f981f513db 0x248c351897d0392) (w 0x12bc07b80ff0786 0x1e0c3ec88030962 0x19ec41387010e9a 0x27c47e88c110fe))) (q (q (w 0x1d361e784be8393 0x27c620c85470a15 0x27ce2fc85f700d1 0x16024fac1650019) (w 0x10d420e49f79006 0x27ee1d984ae93f3 0x27f646188810019 0x209c33d49ff82ca)) (q (w 0x1f64501c7011403 0x1b22503c4af140b 0x1b443634a098da2 0x283642187829417) (w 0x1a041668a0f904e 0x284e41b87089423 0x1c50ac0550dce 0x28663738006942f)))) (q (q (q (w 0x271450dc6030b05 0x18042c189c4943b 0x287e2f285e30ada 0x288602a86ed0e15) (w 0x1dc0658a238e2e 0x129c3058357133e 0x27144b48583059a 0x22c13281ff03fa)) (q (w 0x79450f84150866 0x230c47e88c110fe 0x287e05d842111fe 0x6dc385883b0e8d) (w 0xd5c0b880c900aa 0xe1c1c7899f12d2 0xa1c14484a705d6 0x1054219808b0c6e))) (q (q (w 0x23fc46188fd10fe 0x22a512c0bb0842 0x178c513c6370c6a 0x5a40578a1f144a) (w 0x27cc34d89cd1186 0x23fc4dc869f138e 0x105c0344a1f9102 0x220434d89b90682)) (q (w 0x287c49d4a2591fe 0xacc15a81d903b6 0x1e0c40187790f3a 0x20ac38086f70df2) (w 0x272c33e88271052 0x1aa436986d11392 0x1a6c4e68169016e 0x57c0064a1f9372))))) (q (q (q (q (w 0xcfc0348953143e 0xc4c0c083170682 0x23fc46188810656 0x28a636886ac943f) (w 0x27f40ac89f30d61 0x287a515c8ff1102 0x60447f888113e6 0x10d40344a1f9456)) (q (w 0x28ae2f085e704c6 0x230c44089f5143d 0xc9c33a851093eb 0x287e2f289f30686) (w 0x32512c3431449 0x28be1938a2d8556 0x1a6c4dc8a1f144a 0x27d447f88c31102))) (q (q (w 0xd0c1a08068943f 0x28ce1a189f29463 0x22041b78a2d0651 0x287c4e689f51186) (w 0x17844408a32946b 0x287c4e68a35144e 0x220451788c311fe 0x28c250fc9f51186)) (q (w 0xdbc1b6808b082a 0x230c4408a25139a 0x19cc193832911fe 0x178a517c9f5143e) (w 0x22041b78a271466 0xc9c19488ff1186 0x28bc4fa8a1f0ce6 0x1a6c28889b89463)))) (q (q (q (w 0x19c45178a31139a 0x324fac9f5143e 0x26e42888a1f8916 0xc6446188810d36) (w 0x76c50a4a2f93ea 0x7d44f54a15800e 0x1bac4b48a318dda 0x27c059800705d6)) (q (w 0xf141e181c5001a 0x160c2c082b303ca 0x1c0437b88030ef2 0x272c33d88271052) (w 0x23f4460887f0da2 0x220446189e5135a 0x27de38089f6946b 0x125251bc7010fa1))) (q (q (w 0x28d43544a398186 0x289c317818b138a 0x230c33885df0c02 0x26b2513c95311fe) (w 0x6b4045854b0962 0x1b3c05c851d01da 0x220433b85d9001a 0xad405d88ff1186)) (q (w 0x1c0437b87d90ef2 0xcac33e88271052 0x15b433b4a359396 0x19dc2ec86c89477) (w 0xad22ecca350da2 0x20a406186f70ef2 0x254c51385d8946b 0x23fc440833f1466)))))) (q (q (q (q (q (w 0xc6418a832b0472 0x28bc4e689f50622 0x15242a3808a8bb3 0x28be25789ac944f) (w 0x230c4408a2d0645 0x1b0c3564a3d8bb2 0x26e434d89cd147a 0x19da51ec5d90a22)) (q (w 0xc6c51fc6b10ba6 0x1ac42e786ce8637 0x26e434d89cd0636 0x27d42ec8a3d0a26) (w 0xc7c2ec8a3e8637 0x1ac218dc9f50636 0xc7e4fa85d90b9e 0x230c18d80b70019))) (q (q (w 0xa4450b45cf9102 0x194c07e81c5074e 0xb3c16685730aea 0x1be43c187f9103e) (w 0x20a441587010dee 0x272c232867b104e 0x21fc36186d108c6 0x28f61a588fd1182)) (q (w 0x16943758a311389 0x3fc0f281c5000e 0xb3c166857501fa 0x1c0437b87830ff2) (w 0x272c34088271052 0x26b447e88c110fe 0x125451b87d89463 0x248c07b80c90962)))) (q (q (q (w 0x263c16384f112a6 0x15cc2ba83a50396 0x248c278898e946f 0xb3c25780f7077a) (w 0x1fdc38087830fb2 0x166c34789c5146e 0x28fe0f782cc946f 0x16b42dc89c51276)) (q (w 0x290e1d284929483 0x263a522c0f7059d 0x1e0c3ea8a431482 0x1fdc3fe87010df6) (w 0x291e16389529483 0x15d449d81e103b2 0x220451b8a410b72 0x290637d87fc946f))) (q (q (w 0x1a041cf882f0ae6 0x117451b89cb1462 0x10fc4d686c70a3a 0xac45234a31933e) (w 0x12542ba83890396 0x1be43e987f90f3a 0x19ec414882b0dee 0x1b440c489cb0362)) (q (w 0x28c64cf85e91462 0x1fe451e839f0ae5 0x20a44e286f7079a 0x1b444e5867b0392) (w 0x26b451884ff0d5a 0x5b42f4869b139a 0x7264cf843f0696 0x12bc36183b308c5))))) (q (q (q (q (w 0x1f5452184ff0d5a 0x1ff438086fb0fb2 0x11fc1d285730fee 0x12144cf81c9131e) (w 0x22c4b4800d015a 0x173c191836f06d6 0x27cc2fb85f51392 0x273418f85df0bd2)) (q (w 0x287c4d689b90d36 0xc6c338867513ca 0x23fc46188810bb2 0x27d411c82370462) (w 0x289436489cc8393 0x176c2ea86af0622 0x143218dc9f50392 0x6bc286431f82ca))) (q (q (w 0x175435844638646 0x1da2e7c9f50392 0x6dc1df838906aa 0x1cac3a380070202) (w 0x1ba437686e70e2a 0x76c02a87090e16 0xacc06580c903a6 0x1e7425884af056a)) (q (w 0x1bdc37c87d90ef2 0x209c414882b0e02 0x1b4428e89cb0cf6 0x230443f831b0d9e) (w 0xc4419585db11fa 0x3404f833f12a6 0x1054045818b0842 0x22042e7834300d2)))) (q (q (q (w 0x27d411c81c9046e 0x118a18dc8ff1186 0x3404581650556 0x28944dc8419143e) (w 0x23fc46188810d36 0x173e0e489f50472 0x342ecc4850ced 0x230c44086b1062a)) (q (w 0x27d40e485dd0baa 0xdbc2a686ce944b 0x3405886769463 0x22c22b84590992) (w 0x230c44089e51462 0x176c2ee823911fe 0x2c418d89ac8163 0x173c4e689f50392))) (q (q (w 0x2022058ca25133e 0xc6e3c481c99046 0x27ba2e7c2cd0b06 0x20a22edc0ff01fa) (w 0x27d63fc89e5907e 0x18ac512c6d30d8d 0x28de1ca85769463 0x28f61b7836d0115)) (q (w 0x26e433a89ff0a19 0x291e05889c70d3e 0xc8c13f81630115 0x23fc4618a470642) (w 0x2c44e3869f1372 0x1a7c4ff89b8948f 0x1722524c0b1138e 0x209c38085eb101e))))))) (q (q (q (q (q (q (w 0x143c118840f0cfe 0x1a7c4dc8a490652 0x272c36989c90c02 0x1a644e686cb0da2) (w 0x1432207c0b1138e 0x1aa22e4c675062e 0x1724207480f886a 0x271c34f89b9148e)) (q (w 0x287c285440f8162 0x230c440840f08b6 0x2c44e3869f1372 0x291e18986ac881f) (w 0x1b0451e845b0a1e 0x26e447f88c3081e 0x271c34c89cd0d3e 0x27fc194440f8162))) (q (q (w 0x230c47f8a2704fe 0x103c34f89b90d8a 0x2c44e38699139a 0x292e42187609493) (w 0x160c526c2131006 0x293e14981ef03b2 0x292433a83170a21 0xd0403486a9086a)) (q (w 0x103c35f86ad0686 0x1a7c4dc88ff1102 0x2c44e38699139a 0x26e42a389f8862f) (w 0x271c34c89cd0d3e 0x2e4006440f8162 0x2ec25880ed145a 0xcac19f8953056a)))) (q (q (q (w 0x1474288840f0d62 0x1de441387010fb2 0x272c33d88290dee 0x1b243688543135a) (w 0xc5c4618a2706da 0x220447f869f1372 0x2c44e38699139a 0x1a7c4dc8881143e)) (q (w 0x27fc05889c71186 0x2c44e3869f1372 0x220450f850c862f 0xc5c34f89b91186) (w 0x26e44ff80b1138e 0x2c605889c70d3e 0xc5e21a825900d1 0x22a207c6d70d8d))) (q (q (w 0x72c16349ff850a 0x125c2bb8a1f8176 0x22a513c7d30ff2 0x27fa516c63b08be) (w 0x133c26149ff88be 0x13bc3494a498902 0xe942bb4a518db2 0x2956421880294a7)) (q (w 0x11041f34a578eee 0xbc41734a5987c6 0x4452c4a5b8542 0x27943bc4a59802e) (w 0x19b252ec68113cb 0x13342624a5f8c4a 0xf142574a618902 0x20943d84a638a3e))))) (q (q (q (q (w 0x12bc22685808f63 0x20bc3424a65878a 0x29a63dd8a678df6 0x15da535c6fd0f79) (w 0x299c3b34a6d8ff2 0x29be1e78a6094cf 0x29c600a8013056d 0x218a3c7c7010f1d)) (q (w 0x20943ad4a7194e2 0x1dc0fd87190eb7 0x642980011096 0x29b20fdc823105d) (w 0x1a04414884b8dee 0x29b600b801510a7 0x1322539c3bb0b01 0x20b440f4a758a86))) (q (q (w 0x27d43404a779056 0x160452a882693eb 0x29ee421884094f3 0x29043be4a7d904e) (w 0x2a0617d869494ff 0x1dfa541c83f0fa5 0xadc542c7d70fea 0x1ff441187d4950f)) (q (w 0x1bf43eb4a89892e 0xa8417682e69517 0x20fc3bc82b6951b 0x2a463408829151f) (w 0x2a4e2a6862d0115 0x1bdc54ac8290cfd 0x1e0254cc7d3152f 0x297415947818dfe)))) (q (q (q (w 0x2a76241850c9537 0x1e0a54fc6010b39 0x15142644aa19406 0x7ee0fd87669547) (w 0x120426585390985 0x133c24084c4954b 0x1c043b08214954f 0x212c3b147618f06)) (q (w 0x5c00984969097 0x1a3c1f783d49553 0x14e42b484c708a2 0x1a4a1f7c4d50db2) (w 0x29ec3bb4aab899e 0x2abe31286c8955b 0x2ac62a084190a25 0xb92559c6fb0ecd))) (q (q (w 0x160a55ac2a105e2 0x220a55bc82f0392 0xf8c42f83bd0402 0x1bdc3b187b9042a) (w 0x21cc43784970fa6 0xbc434984e109d6 0x54009801114b6 0xc8a55cc6df002e)) (q (w 0x20ac33e4abb867e 0x1e7255ec79d0df2 0x210255fc82b105a 0x20dc39f48419406) (w 0x2b0637c882a8e7f 0x1e663c188430f31 0x131a561c3ab093d 0x16cc3474ac5879e)))))) (q (q (q (q (q (w 0x2b263fa873a958f 0x17f40344acb9062 0x2b3641f87f88bfb 0x1de2567c52f0985) (w 0x2b4e3cd8ad1907e 0x160256ac2f10d25 0x169c3474ad78766 0x2b6e140808a95b3)) (q (w 0x2a4e3648a930d95 0x152c56ec6390d8d 0xa4c425821895bf 0xbd42d9885f1116) (w 0x5400886930d1e 0x8042ce484b802e 0x2b8e304858295c3 0xef4572c6090b01))) (q (q (w 0x17f62fd85fc95cf 0x2ba600b80150aed 0x1d92575ca8914a5 0x1bfc3b54765905a) (w 0x1c0440185868ed7 0x5941944aed9402 0x16440d083ee95df 0x1a3c36586c713fe)) (q (w 0x21544268539098e 0x164636f887e87df 0x21ec567c487159d 0x13541f788930d36) (w 0x3b443b859110fe 0xa2c1de800087df 0x29641f182150432 0x212c17a886f10be)))) (q (q (q (w 0x219c00b80150d26 0x1ce437d87bb0ece 0x60088013025a 0x1ce637d87fd15d1) (w 0x4c1c182b90efa 0x11942b54383802a 0x1da437e87bd07ce 0x21bc42f83830432)) (q (w 0x44349884b05ea 0x2b544318017002a 0x219c000887f0362 0xe0e2f485788003) (w 0x296c0f28ab910fd 0x21cc270887e8ecf 0x1dfc37e87d71552 0x5400982b70002))) (q (q (w 0x219c3b388630b22 0x3b41f780f701ea 0x1dc37a871e8003 0x1fba2c8c7f307df) (w 0x17ec03446f5906e 0x1d9e1de85808e3f 0x1c7e1a383450e3d 0x60008a6d111d)) (q (w 0x8623b4ca550fed 0x210c3ec47bd8526 0x2aa439c87d48faf 0x1f7641687dc8e73) (w 0x103a3f7c8430fed 0x137434a484b8c3e 0x1c043ec84ae90bf 0x1ce639c887290cf))))) (q (q (q (q (w 0x166a52cc1e505cd 0xbf43494a6d8ada 0x2bc60f282cc9573 0xf8a579c2a31475) (w 0x208c3dd4a6994d2 0x2bde54c849695eb 0x22ea57cc3cd0b35 0x2bee01680310992)) (q (w 0x26b257ec6290cd9 0x262a57fc4d909d6 0x2bfe57f898f09aa 0x8b2580c80f0835) (w 0x10cc1d84b038402 0x2c1e53f8574960b 0xad2558c4871561 0x19bc4854b098192))) (q (q (w 0x2c361de84ae9617 0x15ca50cc6e91431 0x27d42b94b0f9512 0x2c4e1d285729623) (w 0x244a58ac0c90929 0x7645294b178d32 0x2c6e28e85669633 0x23aa58ec70900a9)) (q (w 0x8041754b1f8d42 0x2c8e2f58b129643 0x27404d86d314bd 0x1b24369890a94bf) (w 0x15d2592c6010c06 0xcb41594b278bd2 0x2cae17a82089653 0x1c044138681121e)))) (q (q (q (w 0x7941d985851006 0x8a4203822f0c02 0x1ec44d85b70cda 0x15f404e809b012e) (w 0x1bec3c482d0965b 0x1614473880901ee 0xef430081e505ea 0x236c3368229045e)) (q (w 0x133c27485b511ee 0x161604e809b012e 0x23407780f313dd 0x23fa597c89710aa) (w 0x2cce47b8b318996 0x2cde2c08b35877a 0x2ce6364836b163d 0xb3c26885db11ed))) (q (q (w 0x215404682af060a 0x1ab259dc8e7112e 0x2cec4718b3d867e 0x1ec03c834b06ea) (w 0x184c59289129677 0x18543008b391676 0xe2230ac6131226 0x2cd42c34b25865a)) (q (w 0xe6459b8615166b 0x209c38088030f06 0x23cc2c2890f0d02 0xe5459688ef074a) (w 0x2cd230ac9070396 0x200c30a822703ca 0x25c34088270e02 0x23cc2c2890f0136)))))))) (q (q (q (q (q (q (q (w 0xe5459688ef074a 0x280c40145858396 0x1fe42c285728c2b 0x280e06484968b0b) (w 0x23ea596c0c50569 0x17a43544b358d3e 0x244a2c2c585166f 0x241c2c286990da6)) (q (w 0xd5c07f82ce8b0b 0x1dc0fb83c71673 0x23438b87590f5e 0x125238bc267112e) (w 0x3043d7c2b502f6 0x1e9c00380550752 0x1c5c37686eb0e16 0xe4421283db0882))) (q (q (w 0x160c2c0864d0c9e 0x1be43c18803103e 0x19ec413882b0e02 0x1de444b8855011a) (w 0x8ba385c20b0fa6 0x226c2dc82291656 0x1c5e04d809700f6 0x23cc3d3c4e111fd)) (q (w 0x23bc59dc3a51657 0x4a238bc57d0e2e 0x1c01d83a9017e 0x2cbc37387050f52) (w 0x239c37486ed0de6 0x1d3c3a8875511b6 0x238c0ee82f905da 0x110412382270e16)))) (q (q (q (w 0x7141c8842507b6 0x1604326864f03ca 0x200c40f873b0b06 0x20c438086f90dfa) (w 0x243c33d88271056 0x25c04685730e2e 0x72c44b88550136 0x17ac301820b0ff2)) (q (w 0x161648385851216 0x236c47b80f705a1 0x1bb647984e30996 0x1bce1268247071d) (w 0x241c385ca5f162d 0x1ea607b84b28e2f 0x101c46d88f70766 0xe9447784ed09a6))) (q (q (w 0x16ac38b46ed8dda 0x1bb2597c5851206 0x26c04b822903ca 0x1bb61ca81cb013a) (w 0x7e402a8a130ead 0x4ac123826b02e2 0xf74329864d0252 0x2340e284b307b6)) (q (w 0xb4407b889710aa 0x132c46d88f701ee 0x2c4c1d188f309c6 0x1fe437685b111de) (w 0x1e0c2b889030416 0x207c41387010fb2 0x1bf439d882b0df2 0x1da376c67b1062))))) (q (q (q (q (w 0x20ec3754a139446 0x1bb637688fe8dd7 0x15406283370569 0x1c37386e90e12) (w 0x225c42a808d01e2 0x6d406281269447 0xf761ee8128967f 0x1c05e8b418966)) (q (w 0x15438486e90dce 0x2cc447b8a23167e 0x1c0437e87d90e76 0x20c40e981db11e6) (w 0x2c4c1d18399104e 0x23bc34288e311b6 0x89c2d882ed05e6 0x1bb447382010452))) (q (q (w 0x2342b88b2f1216 0x225c42a809b012e 0x240c3fc87790396 0x17ac48546ed8b0a) (w 0x15ca3bcc5ab0ae6 0x1c2c4854a238bd6 0x241c3fc87791446 0x1bb62c289030dda)) (q (w 0x133c47783a511e5 0x17fc354470b89b2 0x8bc34587170ef3 0x240c376890f0b5e) (w 0x25c02d80590b0a 0x1aa22c2c1cb0136 0xa8c58f46ed8da2 0x2c7e19f8b1e965f)))) (q (q (q (w 0x1b743544b438582 0x2d1e2d38a5e968b 0x285a5a1cb2f1685 0x215404680bf018e) (w 0x2c7c1634b49912e 0x23bc27588fe9697 0x2c2a59dcb3b169b 0x27404d85e90bd6)) (q (w 0x125c05d82c49617 0x2d144854b4f965e 0x241c2b985e90bd6 0x1e0c421873296a3) (w 0x1fe459d8b508e67 0xb2415280e69677 0x2d4602b88590582 0x2d4e1c782110259))) (q (q (w 0x23bc5aac3a5092d 0x15ca5abc8ff09a6 0x2d6e2f68b59874e 0xb145aec2a50019) (w 0x2d5c44d88590176 0x76447181cb11e6 0x161446f87d31662 0x1a0450782ce9663)) (q (w 0x23bc58988f296af 0x161a5afc4db09a2 0x17a43584b6183de 0x2d9659782c696c7) (w 0x2d9e16382a1060d 0xdec183859305d5 0x14e415d833f0b82 0x2d9c585866b0976)))))) (q (q (q (q (q (w 0x17ac48586e10ace 0x134c4778b130bd2 0x26c04c807b00f2 0x238c47f8907013a) (w 0x23dc5988b3311e6 0x161446f81cb03b2 0x1aca2c9c7f91676 0x17a42f5890b0dc2)) (q (w 0x23fc26988ef1626 0x238c4838593057e 0x23dc5988b3311e6 0x1fe42c288df03b2) (w 0x17a458f86b08b27 0x241c47b859316be 0x237c0ec88e30ff2 0x4ec5a545938b0a))) (q (q (w 0x1540da8b528d67 0x1c37386e90e12 0x2154046839f0922 0x2cc60e781d7112e) (w 0x2c7e0ec8b1f11c5 0x2cce483858511be 0x124c24a839f1691 0x144447d4b4996b6)) (q (w 0x1ba438480550a2e 0x2a4003841d0dce 0x39c1cf809f015a 0x2d2459982c7144e) (w 0x15c42c86b311b6 0x2154046807d00b6 0x2d6c59781cb112e 0x76447187f911e6)))) (q (q (q (w 0x161446f81d7039e 0x2cc2359c9070fa6 0x1be437e879d0e76 0x27c340882b1062) (w 0x125427688db01ce 0xe9405d832b11de 0x1acc5a782c50582 0x23cc5ad8b2f11fe)) (q (w 0x72c483805710b2 0x76447187f90fa6 0x2cec487858511be 0x20ae37086a88d67) (w 0x3dc513c34d059d 0x2cc626f88fe965f 0x4a4599c03511de 0x237c59986b29693))) (q (q (w 0xed41f14b338b0a 0xe8c2b94b4b8732 0x1c2402a85ed169f 0x2d2c00386e70dd2) (w 0x6d447f84df11de 0x2d240788b33025a 0x225c42a808d0176 0x73c0eb87f9120e)) (q (w 0x20bc37d87bb0d66 0x1a0441886fd0e76 0x243c2c9858511be 0x72c4838b651676) (w 0x161446f81d911c6 0x236c0708b648b27 0x238c0e589070b26 0x161446f86b303b2))))) (q (q (q (q (w 0x17b610683868b27 0x161446f8b1f0b25 0x164e54b8585920e 0x26c04b82f5045d) (w 0x242c50d89028d67 0x8bc0f285b50b5e 0x1b9e04d8097044e 0x244c36585431669)) (q (w 0x3dc1a5835911ee 0x236c0f282d1059a 0xbd417f822911ce 0x26c04b81d911be) (w 0x1ba6346868b0396 0x2ec384c33f058d 0x1eee26a88fe8e77 0x2d3254bc593121e))) (q (q (w 0x3dc39d8129006a 0x72c1518a9711ee 0x239c17d88df0e6a 0x238c17e88db05e2) (w 0x161437b87850dd2 0x1cee2c9890f120e 0xb3c07b87bb11ed 0x236c39d88eb069a)) (q (w 0x238c17882fd11ce 0x1bdc3c289070dd2 0x1ba62c9890f0b0a 0x237c0ec8b4311c5) (w 0x164c48786e90dce 0x72c2c286f7100a 0x1fec2ba4585920e 0x190c33645938df2)))) (q (q (q (w 0x1b9e20e85108c87 0x3ac072849b0152 0x1a7c47588fb067e 0x16c02b88590d42) (w 0x1e82374c90700fa 0x47437446f98dfe 0x1bfe2b786768dd3 0x1cee58983a51511)) (q (w 0x1aaa3d0c6d30d51 0x242c58b8a978da6 0x1ba448385e90bd6 0x2cce2c28574963f) (w 0x2cd637b87f90ae9 0x241a59dc67f1052 0x2cec4874b43962e 0x1ba42c28b431452))) (q (q (w 0xbec34846e9963e 0x2c7e19586b09453 0x242c5a4c7a1162d 0x1fe42ba85e90bd6) (w 0x2d2e33d88290dee 0x2d2a5a9c4e9121e 0x2d2e48789070b0a 0x2baa5adc9f514a5)) (q (w 0x2d2c27888ef074a 0x1ba446d8b5311e6 0x1ba62c289070176 0x1b1a575c6dd1615) (w 0x160428e8b0b8c02 0x1b5c3ec8803095e 0x122c0b34b4b877a 0x2d7e3eb877696a7))))))) (q (q (q (q (q (q (w 0x26c04b82f51605 0x16c02c877896cb 0x2d2c48147798d0e 0x1de42d985a711de) (w 0x2caa3bcc7f70e02 0x242c2d988ef14a6 0x241c3bc85750bd6 0x14cc2b347798b0a)) (q (w 0x241c3bc8b169657 0x2d2e149864e8ef3 0x2bae2f58aeb1215 0x13945b3c3b1080d) (w 0x16041d983bd11de 0x297c33689030c02 0x25c02d88590dae 0x200c5a1809d0136))) (q (q (w 0x2bac2ba87f70e02 0x1de648385850ef2 0x187c52fc5f50cd5 0xdd2575c09d0136) (w 0x1ec03c833f15aa 0x12c45af82b496d3 0x12c25afc0f70192 0x12c2380c7010fb2)) (q (w 0x3dc25847d9940a 0x2dae54282b4940b 0x29045894b6d892a 0x19fc2f58b6f905e) (w 0x2dce54c849496e3 0xd3437e878b059d 0x209a37ec7e101ee 0xa4c10b4b758fae)))) (q (q (q (w 0x2de60ec857696ef 0x2dee01a81d90f79 0x16c42c83d716cd 0x27404b807d1136) (w 0x32417888e296cf 0x1f843fa878a96fb 0x219e1d9886696ff 0x177a5c0c1f30b05)) (q (w 0x3245b94b838ada 0xacc53f8a52970b 0x20b44034b8783b2 0x1e1e4168786900f) (w 0xada5c4c1ef0b05 0x17a42b94b8b8192 0x1bdc3e98a42971b 0x1f4e34e88ea8def))) (q (q (w 0x26c36e85a70cd9 0x137455c4b8f813a 0x1fbe3f787829723 0x202437d87890599) (w 0x2e4e0ec85748df7 0xb125cac3950949 0x18043644b97860e 0xb342c18b998696)) (q (w 0x1b223c1c7831006 0x17a435548038696 0x292c3c14b9b8656 0x180c2c04a4b8426) (w 0x2e7e0ec82b2973b 0x15d25d0c2a30645 0xe542b94ba38bd6 0x2e9e20288ee974b))))) (q (q (q (q (w 0x15da5d4c4810e99 0x244a5d5c3950396 0x20242c04bad8d36 0x2ebe25787df1046) (w 0x29e433d4bb1877a 0x1da5d9c3bd14f3 0x176c16647198e32 0xcac3554bb5859e)) (q (w 0x19ec37b8828976f 0xd645bf82ce8def 0x2e8a5dcc0f7140a 0x124a5ddc9070b0a) (w 0x120425f4a999532 0x2efe36f8568977b 0x852410c8231041 0x236a5e0c1ef006a))) (q (q (w 0xcfc1ba4bc38282 0x2f1e0e487de978b 0x2f2636986250d8d 0x1b1a5e5c3a507c1) (w 0x2d40b34bcd8c5e 0x2f461ac8912979f 0x1814481856d120d 0x17741944bd38c12)) (q (w 0x1e363d1878c97ab 0x144a5d4c4cd1751 0x1e6416745dd8bba 0x20b439b4bd78712) (w 0x1fee41687fa8e6f 0x2d725ecc2a70ced 0x2e9a5aec8591136 0x27404b83b3077a)))) (q (q (q (w 0x2f6e1498652974f 0x12ba5eec5f10ae9 0xdac1754bdf978e 0x1c6c40b873097c3) (w 0xaca5f1c0770202 0x2f9e0ea8be5866a 0x1c7a409c8371025 0x253a5f4c94d10ea)) (q (w 0x256a38fc8790e3e 0x61c1a384a3099e 0x7c2534beb8902 0x2fac2fe8bed8036) (w 0x1ab45f4871f0902 0x61c2fe471f8f42 0x1da42b94be98036 0x13944c647698b02))) (q (q (w 0xef43b44beb9382 0x2fbe53f82b28ed3 0x274c34784e50759 0x1a7c4c94bf1803e) (w 0x139434f89d897e7 0x1c525f5cbeb17e6 0x1a7c4e04715906e 0x2fac3478bf393b2)) (q (w 0x1b4c1ca8bf10ed2 0x1e842fd86550bd2 0x2fae30086250c3e 0x25ea5f8c69f138d) (w 0xd0c5f889bd0d42 0x138444084e10bfa 0x2fa45f584a917e6 0x14425f5c61f0f42)))))) (q (q (q (q (q (w 0x7c20e85fd0302 0x2fa42fd8483094e 0x187c3158beb0f42 0x2fc620e850e97d7) (w 0x17f41a186a112ed 0x2fce4d188750f42 0x13225f5c61f17d6 0x187c5f94bf587aa)) (q (w 0x2fde0d584c897e7 0x13342a683d50d96 0x234c0454bf980fe 0x12045fc84a297f7) (w 0x2fe646989b50116 0x2fbe0ec8bef1725 0x25e430f86a11361 0x133c43c85fd0686))) (q (q (w 0x2fa45fc86550d1e 0x1b4c5f58bf30f42 0x2fae312862b0c5a 0x8a448c81e50f05) (w 0x217448a804105ea 0xacc06481cb113e 0x210c411877d056a 0x2e1c2b987f70ffa)) (q (w 0x17a41958aff074a 0x1954348868f0cb6 0x1b2a32dc6d30f42 0x2fce1b989198a9a) (w 0x24660458a3d1231 0x19b42da8bef11bd 0x2fe604e809b0dae 0x32440087810569)))) (q (q (q (w 0x161447988db0af2 0x1a3c26784dd0e16 0xcfc4718bf90caa 0xcac3d085e915d6) (w 0x239a5fcc6d70d5a 0xbec17888df1782 0x1d8c3be82b311c6 0x1fe43fe883f1046)) (q (w 0x161446d88ef0af2 0x1a3c26e84d90e16 0x189432a89030d22 0xb9a2bcc5e90dae) (w 0x1a3425d82a1040e 0x1e444d8b6906ea 0x16d41a486ad00f6 0x1b1c3648b8f0cda))) (q (q (w 0x1ab41958bf90af2 0x26c04e8aeb0f42 0x15e636b805700b2 0x128a3fec6610d51) (w 0x24fa5b4c481099e 0x2fbc5c7c9390d3e 0x9dc33585e90bea 0x22da5e0c32b06ea)) (q (w 0x22cc4518b87154e 0xdc4045802d0062 0x16cc2da87fd1782 0x152c2a685430656) (w 0x1b5c2bc86c90d8e 0x230e461808a954f 0x2f06157830106e2 0x199c33685fb08ed))))) (q (q (q (q (w 0xbd41ba827708ef 0x1a3c26e84d91782 0x152c2a68aa70d22 0x1b5c36386c90a72) (w 0x19643544aa78af2 0x189432d89c49783 0x137426a867917d6 0x12ac3d086550d1e)) (q (w 0x196e36b8579154e 0x12925f5c4d9158d 0x1ab25fcc01b003e 0x196e36b8beb0cb6) (w 0x2ff645f869f1195 0xa6614c862d0cd9 0x28c2336c6a31339 0x2ff448c4bff8a96))) (q (q (w 0x30061b686c89233 0x196c48c8c038c5a 0x196e5ff86d70af2 0x2a9c1888b010bc5) (w 0x17d430f8a970d92 0x2b6a48ccbff0dae 0x12e42d18aa7805e 0x2b642d386c90a9a)) (q (w 0x15e436b86251792 0x246432d4adb97fe 0x22c0d58bf48cb7 0x1b2c3638afb0c5a) (w 0x12ac32d8543090e 0x2ffc36b8beb0af2 0x69c286465b95b6 0x2bec316808b1233)))) (q (q (q (w 0x150c24386cb0d8e 0x2ffc2bc86d70956 0x7bc37d858095f7 0x222434f887c8df7) (w 0x1a4418083470bfa 0x1b5c3d086ad0caa 0x19bc1a2829a9603 0x212c5804bf5952e)) (q (w 0x2ffc045854d0d8e 0x2c062bc86d715f6 0x2c022e7c1ef0b9d 0xf5426384dd06e6) (w 0x2b6c0d586d717d6 0x2ffc2bc808b0a9a 0x255c35089489603 0x2c042da869105f6))) (q (q (w 0x1b5c4258a3d0cb6 0x2ffc2bc808b0a9a 0x15cc1d2898c9603 0x1fdc38f8c058d3e) (w 0x19e425587831086 0x19ac2f48afb0cb6 0x2ffc5f584770ffa 0x1b5c2bc86c70a72)) (q (w 0x7bc58082770c5a 0x1e0e2fa8b8e8e3f 0x1c7c5c7c6a31379 0x1ff433585f50f06) (w 0x9dc363853908ee 0x2ffc57d8b010c5a 0x1e0e36b857917d6 0x1e0c4c0871f1265))))))))) (q (q (q (q (q (q (q (q (w 0x11dc3fe866b0bea 0x18b413b86c70a72 0x2fac5ff8a3d1602 0x259a38fc6d70af2) (w 0x17d438f896d0d3e 0x14e423b87fd0cd6 0x18b413b83710d8e 0x2fac5ff8afb1602)) (q (w 0x1ab238fc6d70af2 0x25542fe8783868e 0x196c56d871f110a 0x2fac23b87fd0cd6) (w 0x15e4363853917fe 0x2c0413b862d0dae 0x1b1c29c84770b6a 0x15e4580862d04ee))) (q (q (w 0x2a4c5ff86d717d6 0x11de5ff85790dae 0x301238fc5b51451 0x133c5fa88b70bd2) (w 0x2f040408afb0d1e 0x201441f87f90af2 0x187c46581ef0b06 0x22ac5f5871f1146)) (q (w 0xbc32d88a714b6 0x2b6c23b88c7005a 0x15e636b86c90c02 0x22bc3fcc34d0599) (w 0x15e432a8a97067e 0x160c40488230f12 0x228c0f786c90c02 0x296c45586d70e3e)))) (q (q (q (w 0xb4017865b114e 0x15e656d8477118e 0x2f1454b85f517f9 0x2044538a5b0af2) (w 0x11dc016802f00fe 0x39a23bc65b15f6 0x15e616282c1030e 0xd2232dc1af06f5)) (q (w 0x12ba38fc06500ce 0x2141bb47fd8882 0x6bc524437786f2 0x203c03443798356) (w 0x202628582630302 0x28f624186ad153a 0x2a4e03280630bfd 0x15d254bc20105c5))) (q (q (w 0x20dc3d64adb841a 0x2de05b86fe8f5b 0xca419081811455 0x1c0638088269457) (w 0x19da57dc51d0961 0x150c3674b01890e 0x2fae34f89a29783 0xc825fac5b90d29)) (q (w 0x136434b4bfd8546 0x9ec1944bff8b72 0x301e30086ce980b 0x4fa604c23d0641) (w 0x13c434b4c0b807a 0x17ac4d14c0d8b72 0x9a413382cc981f 0x1bae37580069823))))) (q (q (q (q (w 0x12d2609c52f097d 0x2dfe07b82d116fe 0x1c4260ac521095d 0xb32388c0550fe2) (w 0xb3260bc27104de 0x14e43654c198afe 0x307612c823c9837 0xc8238ac71500ed)) (q (w 0x1a644d14c1f846e 0x308e0d483229843 0x14423bdc82d0ef5 0xf40a3482d8baa) (w 0xf3c2698402984b 0x309e24384be8807 0x177a614c56d0b49 0x30ae20c856d0c62))) (q (q (w 0x1692616c5f50d55 0x10642854c2f87a2 0x30ce07b8b569863 0xa7261ac2a7152d) (w 0x7c582425384a6 0x30de219841c960b 0x78a0f0c01d03c1 0x7c1d64c39803a)) (q (w 0xec600f83b0875b 0x822103c02f040d 0x2640df4209805e 0xa7604d829c837f) (w 0x46a075c01b01d5 0xbc102411b805a 0x4660168118840b 0x27fa08bc02d022d)))) (q (q (q (w 0xac02049ff8062 0x70e04c81c28083 0x70201fc02b007d 0x2640de41c18132) (w 0xa7e04d829e837b 0x3a214dc09b0535 0x6c07340e98036 0x39600d80e481cf)) (q (w 0x11ea23cc09d08f1 0x27423f447b813a 0x10e015804288ff 0xf521d7c01f075d) (w 0xc41e943d58062 0xf5e01883d687a7 0x2d9223ec09d08f9 0x1b4c5754b658b5e))) (q (q (w 0x94e04d825295d7 0x3320f1c25503c5 0x4401d40cd8026 0x11b604a846c8077) (w 0xe201bc011006d 0x25423540398022 0xea600b83a888d7 0xf1a1e4c0290791)) (q (w 0x9c0fb43c78052 0x7e601381f883ef 0x772080c0250201 0x4c06741dd802a) (w 0x6de04881b6819f 0x40a14ac0930529 0xc45164103804a 0x2aee1518aba945b)))))) (q (q (q (q (q (w 0x1d9a606c2ff1819 0x2d405b4c3b8c06 0x27be01389ee816f 0x1a2edc0250bb5) (w 0x1bc400346ef8dde 0x1bc63878054800f 0x152386c70d00a9 0x1c6c03b40558e26)) (q (w 0x1de38e80768e1f 0x292389c7210149 0x1c8c052471b8e4a 0xe4e3d28392814b) (w 0x1a92218c7c50861 0x20d4352471d907a 0x1a9641c86a48e43 0x1f82218c8230861))) (q (q (w 0x1fd41c947238fea 0x1c963d1873c8727 0x1c4a38dc7a30e35 0x20fc3c847139086) (w 0x1e4641f87e48e7b 0x1caa052c83f0149 0x20dc3ab472b906e 0x1db641b876c8eaf)) (q (w 0x1c9a390c8370e41 0x20ec3a847279076 0x1e8e41d87c08ea3 0x1a923d2c83b0fcd) (w 0x209438346a59076 0x1ca641287288e0f 0x1d4a397c8250e5d 0x20943774753904a)))) (q (q (q (w 0x1f0640b87cc8ddf 0x1c3a378c8170de1 0x1fc43d9470f902e 0x1e3f880068f67) (w 0x1d7a03bc7f100ed 0x1e5c02a475f8f2e 0xb6016800c80ab 0x32041c0830019)) (q (w 0x840064797909a 0xae015800c8043 0x32017c02f0019 0x1fc00640318062) (w 0x206040800c80ff 0x323e2c8990019 0x22fc00647cd9136 0x1f96457800c8fc3))) (q (q (w 0x323f3c8a30019 0x227c00647f1918e 0x205e453800c8feb 0x32411c8b30019) (w 0x235c00648259196 0x20de469800c906b 0x3241cc8ab0019 0x22ec006483b916e)) (q (w 0x36467800c907b 0x22a005c00b0115 0x8c01d408b90a2 0xde01180368077) (w 0xea01cc0230071 0x23c01b403b811e 0xe60478038806f 0xfa020c0190081))))) (q (q (q (q (w 0x64021403f8032 0x94e13982528087 0x1e5a0f1c01d03c5 0x213c0104273801e) (w 0xae00c802a8043 0x1f323cbc8570f89 0x216404547c590b2 0x1f3643e87e08117)) (q (w 0x1f9a3f0c86d0fc9 0x22143f847e590c2 0x1fc642e87f48fcf 0x208a3fac865102d) (w 0x2224412481790e2 0x209644a88349047 0x20e241ac891106d 0x21d441d483790d2))) (q (q (w 0x20ee43c883c9073 0xe1a006c88d0019 0x7bc16687998f32 0xd341c3483d869a) (w 0x210e1d6849e907f 0x782426c483082e 0x214616282c304be 0xbc2d2487d81b6)) (q (w 0x6c16448998062 0x1940b3489b803a 0x21f6152887c913f 0x1762451c11305c9) (w 0x3dc4b345d9854a 0x2415648a79242 0x10e04b80429157 0x462457c1ad0235)))) (q (q (q (w 0x197c2ef48b3835a 0x1fc2a948b78cba 0x6c16248bb8106 0x2142a948bf803a) (w 0x59a463c4610c82 0x11741eb48cb8352 0xc401684c4919f 0x235e0d4816891a7)) (q (w 0x30f6229845d0815 0x25ea61fc2350bc5 0x2e7a620c69d0d36 0x10ec3544c43865a) (w 0x311e35189c2988b 0xa4c41e4c498d3a 0x23ec00587cc907b 0x312e2d6868e91f7))) (q (q (w 0x1c32626c42f1639 0x53c50b4c4f8e52 0x314617b8692829f 0x19cc1724c5389d2) (w 0x315e149838698ab 0x219e33f8867104d 0xb9262cc2930ca1 0xcb415a4c5b821a)) (q (w 0x7b40f489ec98bb 0x318608684c298bf 0x318e48088c51425 0x2042632c4cf0d1d) (w 0x166a633c5f300aa 0x10ec1d64c698c3a 0x128c25384e518d7 0x2a44654c6d8906))))))) (q (q (q (q (q (q (w 0x61c034880f0a22 0x120c5f68a3d18da 0x28f635686a904c6 0x1432636c459186d) (w 0x202635686a91012 0x2a6a637c1d90af5 0xd41f34c7183b2 0x31d6005802e98e7)) (q (w 0xccc63bc0cb0569 0x31ee26c8c4a98f3 0x124a63ec3a50af5 0x30c5b9439b8736) (w 0x9ac137821298ff 0x23c04982189903 0x32161e88c749907 0x321e26d83cf0989))) (q (q (w 0x310a644c34d12e5 0x322e33f882915a2 0x1c1c0f480390429 0x2c743868a19191b) (w 0x2732647c0cb0186 0xe6c3754c918d3a 0xe941f14c93963a 0x325e19586ac992b)) (q (w 0x256264cc0c70259 0x255264dc9570c0a 0x284a64ec9590c12 0x1a744ae4c9f874e) (w 0x1c5464989ea9943 0x328e22584ae9927 0x50a652c56d0b39 0x40944ca7821a)))) (q (q (q (w 0x12c2000c0130022 0x2c3f24ca98142 0x65c0c8812a9957 0x238c00587f4995b) (w 0x32c61d083e6995f 0x2cb2659c1ef1421 0xf9447643338666 0x5fc05480e4965b)) (q (w 0x32de0ec8214996b 0x169265cc023004e 0x1c3c3a54cbb8406 0x32fe0d48510997b) (w 0xf8a660ccb50a21 0x3b45ab4cc3806a 0x122c154867696af 0x331e0658494998b))) (q (q (w 0xeb265fccbf0a15 0xcb462b4cc987da 0x33363eb87b69997 0x6da667c4330a21) (w 0x120c2514cbd997a 0x1204266849e99a3 0x33561da84ae99a7 0x1c32666cccd07c1)) (q (w 0xef41f04cd78e0e 0x336e65a84a699b3 0x85a66ec4330759 0x1d32135c26b04de) (w 0x1454249474d89a6 0xe9c2f78c6e99bf 0x11ac02a87ce99c3 0xa401284b299c7))))) (q (q (q (q (w 0x339e24084a299cb 0x33a604c809d0ad5 0x6c00f84a910e9 0x33b60ec8c8299d7) (w 0x33be04c809d0acd 0x33c604a80930ca1 0x11aa679c4650ad1 0x7645d14cf58f8e)) (q (w 0x16462c8852a9747 0x11e267bc2630691 0x114c21b868f07ee 0x1b7c254856b0aca) (w 0x33ee146838699f3 0x4a2218c4690861 0x9141194cfd8192 0x279415a4245838e))) (q (q (w 0x33fe06489e58cfe 0x392680c6e10d59 0xf9c4764d03814e 0x127a682c095011e) (w 0x11741ea4d07872a 0x7c2544d09898a 0x18742ce4d0b8036 0x343e05e82b49a1b)) (q (w 0x344610082f50455 0xb42689c3b50965 0x27aa68ac2cf04da 0x45a68bc4490336) (w 0x18e43674d19834a 0x15b46344d1b8a96 0xb9c1b9811898d3 0x12ac2c381e505c6)))) (q (q (q (w 0x28560e98a149a3b 0x25f2461c8ff1185 0x2c44f44d1f8162 0x34861b5832093d3) (w 0x33e60c2818719f1 0x15842b581a30379 0x33e403484391a47 0x33e635486ad04c6)) (q (w 0x334465a884d0a21 0x2b3440e484d8906 0x3072693cb4b1a4b 0x2e865d0832704fa) (w 0x19f260ec19d0ac5 0xca2694c64d14ee 0x2512695c32304ae 0x9641934d2d83b2))) (q (q (w 0x34c623a856a9a5f 0x102a699c3bd0f51 0x2dac24b4d3588ea 0x10ec0344b6b8192) (w 0x34de35483410686 0x276a69cca3d0d5a 0xd1c0344d3b8d3e 0xf144f64d3d868a)) (q (w 0x16cc2064d3f8786 0x4ac1c082d29a83 0x2acc392878d042e 0xd43d487df0fc6) (w 0xe060f780f7077a 0x1c962598bc70b0d 0x15d26a1c32b058d 0x132c6734d4583b6)))))) (q (q (q (q (q (w 0x6ac0d0813e99cf 0x282c365828506ea 0x68e0d181be9a8f 0x351c26e88af027e) (w 0x6c00c800914a2 0x1b2a6a3c6d10d26 0x6f42ac8d498342 0x1a8444441c38386)) (q (w 0xef4442862f1a97 0xb3c3c587230f52 0x13ac43c887101ee 0x1a4c505888109aa) (w 0x21a4436834d0da2 0x1e2c3918a049a9b 0x22026a7c0f7059e 0x354e41d8d518a72))) (q (q (w 0xd346a6851d1a9e 0x353643688690012 0x355633a84cf17f1 0x21946abc2a30fc1) (w 0x351c6a687f09ab3 0x17400488ab0576 0x356e15383489a8f 0x21b26aec4590a21)) (q (w 0x35861538d5f8d3a 0x285a6b1c2a31abd 0x359e1d38d65873e 0x28e40ed81d30196) (w 0x35ae34e88949ad3 0x1aac31586350bfd 0x1841b7830f0116 0x1b2c505828500be)))) (q (q (q (w 0x1a8c3e64d6d8da2 0x35c631786c89adf 0x1f326b9c8230696 0x17d42ef4d758d36) (w 0x35e6351886c9aef 0x35b46bdc69b1129 0x1b7c35682bb055a 0x356a6bec0091102)) (q (w 0x356e15d805f00ba 0xab46be85c90f99 0x1b7c35682bb1ab6 0xe1a6bec0091102) (w 0x76414985930f3a 0xbfc5f787e48b27 0x35f428e8b5f10ba 0xaec3fa8d5b10d2))) (q (q (w 0x2fb443a88790012 0xcac35485e90cea 0x35f644086df0d5a 0x1f346bfc5211129) (w 0xab428e85c91ada 0x21d400482af16be 0xb2c195867517da 0x21b46a68d6a9adb)) (q (w 0xb2c6b688650546 0x32439d4d4d8d5a 0x20dc15087f51adb 0x13ac3f888711a9a) (w 0x17a46be869309de 0x1b7c5f686a910ea 0x220443c86750012 0x20fe149883e9a9b))))) (q (q (q (q (w 0x329e00d8019194d 0x21a414981ef0425 0xadc064885d05ee 0x355443a876b0f02) (w 0xa4c1094d7d9a9a 0x1df40f78ab31b03 0xcac6ad82b310d2 0x20045c985e90d56)) (q (w 0x1f9c00681d91afa 0x16b42d986930fca 0x246a684d90b72 0x1e0464b82b29ab7) (w 0x1f940ec8b191002 0x35346aa88750012 0x1a4a6becd5b10e2 0x361626e8d8385fe))) (q (q (w 0x1e046c3cc970569 0x2cdc2b94d899002 0x1fc40648d891b17 0xe940048d7d1b0a) (w 0x21c46a68d5510ea 0x2de43f24d559ab6 0x22025bcc0090b6a 0x35543478d5b89aa)) (q (w 0x2e343584d559a9a 0x362615a832b1afb 0x8ac11782750539 0x363602f8019003a) (w 0x35546c7c6df1101 0x36466c7868e9aab 0x355443282bb0d59 0x35346ad8d910d12)))) (q (q (q (w 0x351c6af88949a9b 0xa846a6889b0546 0x352a44dcd5510ca 0x22543648d478c3e) (w 0xa8c436834b06be 0x20d26a5c2a110d2 0x30ce004889b1866 0x3536316862b0115)) (q (w 0x4fc2acc5590345 0x22bc619885d0286 0x17400d80190012 0x21e46a582a110d2) (w 0x22bc6a386c6915f 0x1f92457c2a310da 0xf541f8822b0df6 0x6ac26184c90766))) (q (q (w 0x18ac3f382090116 0x1b1c30086250c5a 0x19d400c801d0d96 0x352c15088690012) (w 0x2af41c446fb915e 0x22bc6a886fa9867 0x22be25888788df7 0x1bee37d8d631129)) (q (w 0x50c0d880ed17ad 0x2f5e00d8019028e 0x3b46a3c1b1027d 0x283437c82cf0712) (w 0xd6433f88271066 0x226c41a801b0032 0x358441b4d4b8012 0x33fc42e8d4b1aab)))))))) (q (q (q (q (q (q (q (w 0x352e004889b106a 0x329c1a58bd710d1 0x1f5c57d4bd79836 0x19fc16f88270d96) (w 0x6fc5eb88790236 0x51c0a1819f01da 0x20d402e801b0032 0x1b2a57dc0091136)) (q (w 0x6c41c4834b0ab2 0xb7c16788688ab3 0x12c428e86cb0696 0x1be42ac813f01da) (w 0x209c4198a0d0fae 0x17400d80190cfe 0x2bec004889b106a 0x42c6a686c685bf))) (q (q (w 0x35240df44bb8976 0x135c25d813f0346 0x6457d82df1076 0x352c44a805d0036) (w 0x68e00486fb0fea 0x20d40d18cff0fe1 0x2437d87f51136 0xb7e29e8a308347)) (q (w 0x221225dc1d91675 0x1a6444a4559879e 0x68e64b81a28df7 0x226c57dc67b1069) (w 0xcac5cf4bd78012 0x152434f87cc994f 0x68c25388389a93 0x7c00d86750012)))) (q (q (q (w 0x6c33a84a68347 0x124415b4d4b803e 0x35260048d489a9b 0xb3c43c80fd1a7d) (w 0x21a42648b8103ea 0x1b2c1a582d50356 0x160c2c083b31a92 0x20bc41381c9141a)) (q (w 0x22c444818b0cfa 0x18b4315861f0fce 0x215c427800f0c4a 0x2444d88350cea) (w 0x20ea6a4c6010346 0x3b428e84ad0992 0x19d41ac82cf0d7a 0xecc5068a7b0012))) (q (q (w 0x18742c087e69ac3 0x22226c8c6010012 0x35846c88d938d32 0x1a743f082a710d2) (w 0x180441788270392 0x19f40048d49112a 0x3526004889b106a 0x21a46c8c3590599)) (q (w 0xc1216bc1e505ae 0x6c00c81411ac6 0x365607682cb1136 0xa241c3832b1859) (w 0x208c0f788610452 0x741ac8699059a 0x1f9c41986f90032 0x209c50682d70b3a))))) (q (q (q (q (w 0x352433981a317ae 0xb5e0048d550012 0x218467f82f310b9 0x352c1968c4310ea) (w 0xa8415387f510da 0x30b6004889b106a 0x11941f0857f1ac1 0xe942b985e90cd6)) (q (w 0x16ac43a88710fce 0xc0c6a582250b6e 0x35240d180091136 0xd641668d6310d2) (w 0x2b3416b8c2d10d2 0x20bc57a882915a2 0x68c5eb8827141a 0x7d40f98d3e844b))) (q (q (w 0x12bc1d985a50fce 0x3c43c80fd01fe 0x243398857109e 0xb3c3eb86c70a3a) (w 0xd2c50682cd03ca 0x225436482d510d2 0x35440d18d49044a 0x352411288950d8e)) (q (w 0x17820d1cbd7104e 0xa9c3f042258472 0x2f9216ac83706a6 0x1b8444042d783b6) (w 0x6644f541a38346 0x135c2614be59442 0x352641d885d185b 0x1e346a8c83317ad)))) (q (q (q (w 0x130c2ae81409aab 0x3bc41d885d09ae 0x6400480ed01fa 0xb3a6b0c6750036) (w 0x22041ac8d611aaa 0x355436a88949aab 0x306c28e88ae9aab 0x30c6c34d618d96)) (q (w 0xd7c3f082a30fea 0x352c43a8d61112a 0x1f5c4148ad11102 0x209c50682cf0696) (w 0x22046aa8bd70012 0x14e46bd87cc86bf 0x220426b84c3159e 0x20ec07680090cea))) (q (q (w 0x3bc42e800901fa 0x28d443a435f86be 0x226c41a84e30d0a 0x1fd4153886d065a) (w 0x241af88370542 0xad43c08d50946b 0x28d425288750186 0x19d400f801b065a)) (q (w 0xa843fa82a710da 0x1296004835f106e 0xa9c4368ad118b9 0x20dc15087f5017a) (w 0x2425287f106be 0x2444d8835152a 0x305c327435f9102 0xcd46ac44a5851a)))))) (q (q (q (q (q (w 0x220251ac009065e 0x2e0469f4a958daa 0x12c425787e701fe 0x14e404588790c76) (w 0x215c427800f0a7e 0x180428e800906be 0x193c608888108c2 0x68c00686c90c02)) (q (w 0x283441781c91042 0x245eb88270fae 0x3dc6a94d51952a 0x14f44404d538012) (w 0xbe4455836d0116 0x6bc1658d5310ba 0xa4c4308227059e 0x79414481a3001a))) (q (q (w 0x209c506834b059a 0x6400e800917ae 0x1d146a981b69157 0x11140c781730e2a) (w 0x193c329838d070e 0xd2c16788ab094a 0x208450686f91aa2 0x2f5c41788271066)) (q (w 0x68c0068857109e 0xc5411d48ab8012 0x17a454a86a8862b 0xe7c4f648ab9156) (w 0x15cc307818f038a 0xb3435e83890aea 0xcac1ac84a5059e 0x17a45f686ad10ea)))) (q (q (q (w 0x215c427800f0d52 0x20a4566835f0cea 0x1be4506882f1042 0x29ec45588951066) (w 0x68c0068bd7104e 0x21e24f6c0090a3a 0x51c56787f11772 0x155c3e680ed1b2a)) (q (w 0x1b9434d82cf0aba 0x68c00d801906b2 0x226c5eb8827141a 0x22ac44a851d0012) (w 0x2a5436548ab93da 0xd2c1ac889513db 0x28d41c34a959156 0x1be40d1800d0522))) (q (q (w 0x2a540048bd71066 0x3fc0798d48946b 0x352607686750012 0x1252616c6751859) (w 0x12526a8c17b02ee 0x35441c4817502e2 0x109421384929aa7 0x1c5422187fc9aab)) (q (w 0x3c6a98d55163a 0x20a45418857109e 0x28d441986f90fae 0x22046a48d4b10ea) (w 0x209c5068a95059e 0x12626acc8ab17ae 0xe24096817b07be 0x27ac51081b5018e))))) (q (q (q (q (w 0x1fc4438846908ce 0x20ec2618c2d09a6 0x215c427800f1ab2 0x2a0c0d1800d0cea) (w 0x1be44188ac91052 0x21d451a80ed1066 0xb3c4408d491a96 0x2f5c4138a0d152a)) (q (w 0x2c7a233c8ab0012 0x12941c384998bd2 0x68c0068467051a 0x20cc37c882f1042) (w 0x2f5c4138a0d152a 0x305c32844678012 0x1b543554c2d851a 0x183c2f4832b112a))) (q (q (w 0x343288653070e 0x1be441788210346 0x2a540048bd71066 0x1b1a6acc4671102) (w 0x183c44a8d618daa 0x240d1800d0c02 0xa8c5c287f49ac7 0x14943f081030a36)) (q (w 0xd7c35e869d0a4e 0x35246a5887514f6 0x209c5068a95059e 0x2444d883517ae) (w 0xd7e45588811ac6 0x1aac18782bb0559 0xd7c44a86d50d96 0x89c6b18d290bd2)))) (q (q (q (w 0x3564144829310c2 0x2c7439887eb0e2a 0x64007801d0de2 0x7941658857109e) (w 0x22046a48a35059a 0x30b44558a95059e 0x20844138a0d08ce 0x226c41a8bd7105e)) (q (w 0xab600481a3001a 0x240d185ef0019 0x21d44148acd16b2 0xe1a0d1cbd71a96) (w 0xab20b9c38d02e6 0x352c43a81a31aa6 0x20cc37c88291506 0x1af20d1cbd7152a))) (q (q (w 0x35aa156c60f0a4e 0xaee153886d0daa 0x17415d83490d59 0x20dc15382a100be) (w 0x31720d1c0090346 0x43445742bb8192 0x68c440430f81da 0xd7e55b867c8347)) (q (w 0xec094446783de 0x1842e6841c8a4b 0x1cc607f84b08d57 0xf2244dc3c50b01) (w 0x138467548ab8f62 0x2fe2457c0091072 0x138c6754a358902 0x12c254ac0091072))))))) (q (q (q (q (q (w 0x1bc43c94ab78bb6 0x2f5e24184a68f27 0x35d45fcc01f0036 0x31760048d74985b) (w 0x6423a84d30819 0x2dd42594d49803e 0x109c1f04d4b8cfe 0x3cc1674d598746)) (q (w 0x754510436386c6 0x358e10285a483ab 0x1cce094873305a1 0x21c26a4c5b31a91) (w 0x1a3c18085b916aa 0x2a2c08e86df0d26 0x21d406482af0efe 0x1ab26c3c4d5146a))) (q (q (w 0xad26cac32b0dbe 0x21d40648d951b0e 0x2d026c3c4d5146a 0x1ddc3bf87d71592) (w 0x2d060648b6b056a 0x13ac09381b10ac9 0x14743bf88171592 0x36545af82b51682)) (q (w 0x3dc36f88af0192 0x21a40048d8710f2 0x361e2678a349683 0x235c045827f0651) (w 0x2d065a088809b2f 0xdbc6ccc4550115 0x70c365856706da 0x1b5435686c70692)))) (q (q (q (w 0x123c02f805d19d6 0x220408e82af19d7 0x367628e8d7b1b37 0x366c29c8d4f10f1) (w 0x21a46ce869b112a 0x1a7c4444d4f9102 0x235c04583290472 0x68c02e853d0a7e)) (q (w 0x33ac27e88810012 0xd2c440811d055e 0x2254004834d0fc2 0x353e4348d4f06b2) (w 0x353c6cdcbf90f99 0x2e1443a4d4f8012 0x245a088351a9e 0x7143758d169a9f))) (q (q (w 0xb442598d13140a 0x343c15982cf1a2a 0x209c5688a0d0fae 0x19fc43880f71052) (w 0x342c67384df10f2 0x3c0048cff1072 0x344e42b884f0036 0x71424b842b1ac9)) (q (w 0x339c43a80c9056e 0xb3407b80ef1076 0x2a0c5688a0d059e 0xd6433e8829104e) (w 0x3c35686d5112a 0xcac42b884f0036 0x353c6898337066a 0x21a45a088351102))))) (q (q (q (q (w 0x32544384b418012 0x2b3c26484d30766 0x12042504d138a5e 0x128600f801b0996) (w 0x46a68bc5af0d29 0x240a18147033e 0x2a526a7c01b0032 0x35965a0885d091e)) (q (w 0x6ac1a683230fc1 0x3b408d81a5059e 0x21a425581a30012 0x367e36a86ac9b3b) (w 0x36864348359112a 0xab44f58b591441 0x1b84358800d0bd2 0x3c0048da38d5a))) (q (q (w 0x22546d08857109e 0xcd407f8c111b3e 0xe241678d53071a 0x359443a88691b42) (w 0x11543554da18362 0x1aa428585610d9a 0x1b2222ac6d50a66 0x1aae29e808b04fe)) (q (w 0x9fc04586350479 0x5a419486ab0d9a 0xd6444a86d508aa 0x368419583890696) (w 0x68c02f805d0012 0x21740dc81b110d2 0xd3459244559682 0x1aac22a87e08d57)))) (w 0x115643480090362 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18790686725),(3,14942159955973048942596),(5,927837191354343568),(6,16107323504),(16,1196039),(21,1196169),(22,10134634628),(23,11208376452),(24,13355860100),(27,145138219417609),(28,145140366901257),(29,145140367032329),(31,92369178460297),(32,109961364504713),(33,13423149193),(42,15089778950057228369924),(59,14942214005766452543494),(63,10671505540),(64,11745247364),(65,13892731012),(69,113261375897733),(82,1878015339741216787),(88,1835195),(91,128658296758419),(102,10182836931263069331474),(103,10182981046451145187346),(114,810733705035423890),(115,954848893111279762),(116,954862087519248530),(117,954862087519273109),(128,10256632915856673923090),(129,10256777031044749778962),(139,819742003801809042),(140,963857191877664914),(141,963870386419851410),(167,123875410563966681466545386598760192196612),(185,175926021586973),(209,1466501),(219,1297054836638056472),(222,88521290514584),(223,123156108132508),(224,123156108132504),(225,9445881502952087322776),(228,3481959),(234,973043842424421113765810012164),(238,10773132750418941878306),(240,11544101029),(241,12080996517),(251,10846928735012546469922),(252,10847144907794660253730),(253,3088681),(258,100067236446375),(259,126455515512999),(260,126456052433063),(274,8781713157805590405295),(290,1342130966160039973),(297,16107577515),(309,1333126515751460872),(313,1196037),(330,11216124826914795126824),(332,77380661380308926557708457),(333,97318457409704),(334,131953275027628),(335,131953275011240),(342,14093884491595019575358),(349,1387155418434150425),(362,806224606171488310),(363,20669964333),(367,140203907621071),(391,12618397189271916159070),(394,851278747542061227),(395,8744671015681398014084),(397,2941239),(399,999919527893885075),(409,1387141124380139545),(431,66527836299302),(433,1396185707164459033),(443,139650796044470),(444,1121514519010992287),(448,3800421132487614603289),(449,195728975101988),(457,1932084926770348099),(461,1531274456545730627),(468,11953868503918762827842),(470,13691846853),(471,14228717765),(472,14228750533),(483,12027664488512367419458),(484,12027736546106405347394),(489,117661570236615),(490,126457663258823),(491,126458200178887),(494,84627500917452312196333588),(503,15089787958356128956422),(513,70126220946838673564442820),(519,1148554810352320734),(536,1052283189531888440361586597956),(554,34897321586757840043443991123498370884187179376693),(561,66196437103191451556372634),(563,544996034964021289),(565,1513254010252525640),(566,1513271052884099148),(571,140204444623063),(572,1080978823360118984),(573,1080987069898670284),(574,1080987069898670280),(575,1080987069898653896),(588,892989),(592,123709488275589),(594,13578199816264370020399),(605,66527701671977),(658,84634547578176125953818644),(684,968384434159001702),(700,524942193923226595085950009476),(706,128657424261157),(712,235235811468354868127023104006),(713,4169450583507002105897),(740,999919526484598963),(743,495452588020785193),(748,124259109609619),(749,2089303614319446410256819423412228),(750,71032767724088456044175514),(758,11806195463339110621221),(766,1085497812794343556),(778,2941049),(801,42540448193914465113535449317458182318),(813,1144036913717919918),(822,119860995194939),(850,1769983929903431738),(853,1441184320042999840),(857,9187523484437563342993),(883,8634062630277011308698),(884,128657424294033),(885,14499438098204019703812),(886,17114800364),(887,14647012050793696116740),(888,14794631044877875544068),(889,175924880646176),(890,3187039),(891,66526628192329),(892,3547457),(893,17046741099),(894,1544782504903761945),(895,128658297209010),(896,207264250781718),(899,3252489),(900,842272648067317908),(901,1121515618656460869),(902,14610163604140780027908),(903,14794640053176776130566),(904,14942204997467551956996),(905,1860000941231734803),(906,14351918195407746891782),(907,1085496168627888273),(908,14610172612439680614406),(909,1950072933779144723),(910,1837537924313989178),(911,112712626946228),(912,1751969531393949754),(913,3514711),(914,463918595072901142),(915,3219733),(916,3252501),(917,3186967),(919,3252503),(920,1540282755446136863),(921,2029312998639262662664),(923,3449113),(924,1736709),(925,59379332751380),(926,3416379),(927,3186971),(934,8523409194030192017609),(936,3219749),(937,3252517),(939,3186983),(941,3252519),(943,3350823),(944,1400642026651025416),(946,3449129),(947,1612349146651091017),(948,4058770141606545268804),(949,3547433),(950,3186987),(956,9187564044874977255511),(957,3449141),(960,3547445),(961,17181352093),(963,3449143),(966,3547447),(967,3383611),(968,3416411),(969,11695578040494670872580),(971,1196049),(972,170978219360304),(976,17114734828),(977,3219787),(978,3219805),(979,136903762026641),(980,1540278906014588953),(982,3187015),(983,12545173125540526399508),(984,3252551),(985,3318087),(989,136903762043025),(990,1333127614860394504),(992,3285329),(994,1196177),(998,14630928474),(1001,12483436671),(1003,3383639),(1004,66526762426390),(1006,3449175),(1008,12483444794),(1010,11275485224),(1011,15436234854),(1015,2924855),(1016,10201743384),(1018,12080791604),(1020,170428262178854),(1021,3449189),(1022,1540282755446349903),(1025,140754603065407),(1027,3449191),(1028,9445732885267183960196),(1031,17181548747),(1033,3187055),(1035,13422968904),(1040,3481969),(1041,15704670314),(1042,17046847614),(1045,16175169761),(1046,8744815157261377036442),(1050,16644194424),(1051,12215009334),(1052,14228275284),(1053,14362493014),(1054,4169428064409286533161),(1055,11806425146921314607145),(1056,3137657),(1057,972894631594918088),(1061,1148554810352296158),(1062,71032472549158379721228440),(1064,828761849185239188),(1065,8120729636),(1071,1121523864993988761),(1075,109409527906391),(1086,959367887847751827),(1100,1071983720074985604),(1101,1612349146651091023),(1103,923340188796805266),(1105,7932955736791659724947),(1107,8043600154838470156311),(1109,14647174204573161676866),(1111,136904298242132),(1113,1004420374849577106),(1115,9482711950605160300746),(1117,9371954918370892202116),(1119,101167217918085),(1121,123159128162462),(1123,76775645059171102991573206),(1125,1004404981955256466),(1127,126458804224199),(1129,972895731106070660),(1131,1004422574141300882),(1149,981897980142665818),(1164,999919527893917855),(1265,7969961829224420925593),(1266,66524480446484),(1267,65288746528717261354745992),(1268,1835099),(1269,14462598659850004201478),(1270,140202632265861),(1271,2089281327771555914135819929124868),(1272,1148547112294301903),(1273,1067482314773233796),(1274,2924665),(1275,227056533954630),(1276,130307833053387),(1277,188029843783767),(1278,1835154),(1279,1076469725167599760),(1280,3375225),(1281,1531270607113986073),(1282,1540282755446136857),(1283,66526762426438),(1284,140204444598462),(1285,140204444598494),(1286,3383607),(1287,3088695),(1288,66524614680614),(1289,1582216129875072045039775274549252),(1290,1541626553982344917482255098626052),(1291,1541626551262151142884897198227460),(1292,14351864145614343290884),(1293,1612350796187099174),(1294,13208904707843220660262),(1295,846776247693647893),(1296,14499483139698522718212),(1297,195720653922372),(1298,140203907727582),(1299,170428262178838),(1300,1153058409375244457),(1301,4827795385798881102874204657811588),(1302,9408915964909761839248),(1303,1540354232225087558),(1304,140203907596495),(1305,8744815140767158894724),(1306,118761685950597),(1307,23892369444),(1308,1531274456545533971),(1309,129208120131762),(1310,9445854482457324634256),(1311,1396172513494884393),(1312,3481957),(1313,186923151433801),(1314,1396163717401862169),(1315,140750307680411),(1316,1121518367436087446),(1317,633902372935392136912942972964),(1318,1616818657256849444),(1319,4169459613245909671977),(1320,1148554809278136473),(1321,195718774595620),(1322,3383655),(1323,2941237),(1324,828762948696719399),(1325,1121496924677259414),(1326,2531449),(1327,9445818464107142709424),(1328,968391031363518614),(1329,1540287703517159503),(1330,1612476689999913039),(1331,2433145),(1332,544975691784421384),(1333,3514697),(1334,1071985919501590726),(1335,1040449725718405270),(1336,20671004677),(1337,1612349146651025481),(1338,9408825884121859932310),(1339,3088753),(1340,66527836299334),(1341,3383679),(1342,3137913),(1343,2924853),(1344,1121523865061073065),(1345,3416405),(1346,2793781),(1347,187470289600532),(1348,196268530368532),(1349,3514709),(1350,824258248953872534),(1351,229251731456020),(1352,66524010545172),(1353,131957302050973),(1354,123705326870612),(1355,8523251547150365376681),(1356,66526628192324),(1357,66524480446500),(1358,122060489269402),(1359,1044962122310926447),(1360,2547833),(1361,8080642293666678038678),(1362,1148541614467752086),(1363,927846537807249552),(1364,22817710085),(1365,1153058408234655928),(1366,3137845),(1367,1153061708514517182),(1368,1058466323385409690),(1369,3481897),(1370,1121500773102297238),(1371,56826586140753354088908871572736049156),(1372,1153058408301502617),(1373,104466155479194),(1374,2629753),(1375,3088705),(1376,3449209),(1377,972894631594926281),(1378,8523395679932774949014),(1379,1153058409979510985),(1380,3514649),(1381,3088665),(1382,3416421),(1383,1013430327178879126),(1384,3416373),(1385,2629941),(1386,1153058408301519029),(1387,196825936937063),(1388,1153058409979633880),(1389,1603340844260466727),(1390,1153061707843354831),(1391,1153061707843297487),(1392,8781695141208057634985),(1393,1612358493171146790),(1394,1612358493171146822),(1395,13208440776058034905161),(1396,2916357),(1397,140203907702929),(1398,66527366266918),(1399,8080529691030267969683),(1400,170435509993527),(1401,1058472920119468213),(1402,3481929),(1403,66526158290964),(1404,8781695141208057831625),(1405,25234964626),(1406,77380144830941916288123055),(1407,136903760986184),(1408,124259512541362),(1409,70126220762173494508462216),(1410,14228742341),(1411,20737523748),(1412,1387155418501259289),(1413,140754602934383),(1414,1540287703718486089),(1415,59379332710420),(1416,8121057348),(1417,195720318197833),(1418,1531274456545533977),(1419,17046839403),(1420,1603328201487458345),(1421,1153045213624926303),(1422,14315015698961427202052),(1423,1933373),(1424,8523251546600273944726),(1425,1603343596932210761),(1427,23892697124),(1428,169328750534692),(1429,9445881507354026573984),(1430,12101964876264102830088),(1431,1396163717200535577),(1432,119311307448465),(1433,1603410124768157804),(1434,27985281060),(1435,2097261),(1436,170430141227039),(1437,8121057316),(1438,17181401269),(1439,1261037034668236822),(1440,100064484040729),(1441,17047568529),(1442,16712081644),(1443,1148554810352263313),(1444,132506990026859),(1445,1657386792662171689),(1446,136903761469512),(1447,195720318132297),(1448,64080005244108909296418961),(1449,8080624266071344644251),(1450,186922681573396),(1451,83021248577591),(1452,195720318197837),(1453,66526158331940),(1454,12148170897),(1455,28412966877251568434323481),(1456,1612345296145539113),(1457,1540205),(1458,1121523313090568337),(1459,8560325195777500061841),(1460,136903627808916),(1461,382843355748802585),(1462,414377898989232148),(1463,207265190289481),(1464,544997684500144201),(1465,66526628192276),(1466,3088727),(1467,1333127614860410888),(1468,107603585509746316132515893),(1469,10920981438529678942233),(1470,75262458390556390765830165),(1471,3468379737511575207961),(1472,1612349146650828835),(1473,1071986469458731210),(1474,544986138151395353),(1475,382846104527872041),(1476,1612349146650828841),(1477,1387155418031357977),(1478,23892697156),(1479,128657491050555),(1480,1153058408234393753),(1481,195720317935657),(1482,972894631594459205),(1483,614073272288864169763928211604),(1484,140754602025023),(1485,17180762173),(1486,1612350796187099206),(1487,169328817643561),(1488,71637488735172821102510234),(1489,1603343596931948585),(1490,23892369516),(1491,7969876225090996854855),(1492,1040453574143418569),(1493,23892369573),(1494,17046839387),(1495,495452590168531014),(1496,495452590168531017),(1497,544996034964283465),(1498,51509674140279809521464314398301536260),(1499,17181802557),(1500,572008835561480217),(1501,1603410124768157809),(1502,999917878962200774),(1503,9187491980683802968224),(1504,1148548761561784510),(1505,65287897892914880188579864),(1506,7047507516554327998622),(1507,2941271),(1508,140203907670238),(1509,1477227412391010374),(1510,1153061708111864030),(1511,837767947586076827),(1512,139647708028983),(1513,1022396838529867887),(1514,71032767638504118662086810),(1515,120410819035284),(1516,124258908332215),(1517,1657386792527724585),(1518,195720653414436),(1519,197368646131782),(1520,9408681751339450286230),(1521,1582161660512826952449269436645382),(1522,15786164666075751062768738668069830660),(1523,169328347815977),(1524,1085497815008977040),(1525,128657088274516),(1526,14295908485),(1527,59377654865961),(1528,8634076146023695745178),(1529,1153061706769293471),(1530,1121515067961442473),(1531,8191322758108935610527),(1532,14698586245),(1533,9150512897751291920504),(1534,855787295844245674),(1535,9445854480257496055977),(1536,1153061708312830127),(1537,1153061708514156719),(1538,7010605019008228188314),(1539,140202632265839),(1540,70729171056983362579579052),(1541,60755311598650549368701076),(1542,1153058407294771353),(1543,1053958868621434964),(1544,170427993694255),(1545,8302021240249378291910),(1546,1540300897656692806),(1547,170431751839791),(1548,11437481281888174194743),(1549,1153061707440644286),(1550,8302034751047790223515),(1551,8670825501939333480621),(1552,128657088569428),(1553,8228103644170304241823),(1554,65289410679062857581273236),(1555,999919528296767686),(1556,1071985919434211494),(1557,1062978720179642575),(1558,117107787341951),(1559,8781690634858913194150),(1560,1058467972921311439),(1561,66524614721568),(1562,8523251548799699968169),(1563,128656686538949),(1564,12081004709),(1565,13208377722364716834889),(1566,8560293671679284551816),(1567,8781713157803979694253),(1568,14631256191),(1569,169328750534697),(1570,17181548741),(1571,139652607492155),(1572,17047437371),(1573,1153058409308422345),(1574,117269826311686055109197828),(1575,10219838514597906743300),(1576,1153058408301519001),(1577,1153058408100192409),(1578,1022421581367271574),(1579,1441214007326769193),(1580,1657386792661942313),(1581,7932955736791659724953),(1582,14630822015),(1583,17115392637100354808231985657279463428),(1584,8191327264458147291289),(1585,4665206772184756009858194104090628),(1586,1153058409375523029),(1587,277331515939561721611654660100),(1588,1085496718383702214),(1589,15906439365),(1590,128657827389637),(1591,1603340845535633449),(1592,66524480446505),(1593,12101424440460393652249),(1594,7600842276523323031684),(1595,1387155418501259293),(1596,1387155418434150429),(1597,1153058409308414153),(1598,1603340846676647972),(1599,544986138151395347),(1600,1333126515751460900),(1601,162730472669201),(1602,571993285255237832812925157508),(1603,8523364151435908554902),(1604,1144014369366466619),(1605,66524413337641),(1606,983013855503596981728575774744),(1607,1814551801900633665442832065577921373622439878768470310916),(1608,17047486523),(1609,31057935743269785079670584613980085083178251894788),(1610,1477227411921223688),(1611,2097213),(1612,10330559504839807803400),(1613,8855491096657959706676),(1614,8855473082259450224692),(1615,14124629654013445671652665942165471236),(1616,139650056806452),(1617,1540292101764997199),(1618,1071985919501590694),(1619,169337474687017),(1620,1540282755445858323),(1621,7600842277073078845480),(1622,1261042532360593416),(1623,927840490963058740),(1624,12101446962307425443848),(1625,544992183921860649),(1626,98966449619093),(1627,1333094629511577608),(1628,162731278016519),(1629,8781690634857772146863),(1630,193132549993065123368197554182),(1631,120410617757855),(1632,8080619771269286658197),(1633,12101392913613734617113),(1634,124259512279187),(1635,1531274456545533981),(1636,128106796474565),(1637,11806425148020826218537),(1638,1544778657552711748),(1639,986403780873986202),(1640,120411020501140),(1641,118211795820740),(1642,1540282755446284355),(1643,9777116656828877504516),(1644,12101528030949210136644),(1645,7859258839086237180056),(1646,13624737989),(1647,1531273906789916740),(1648,13134590733973505613865),(1649,200569863221943472370722406404),(1650,22951944199),(1651,123709488275604),(1652,140752589619345),(1653,77077323035182006531195013),(1654,162731278016529),(1655,140752589668497),(1656,202317723713553),(1657,9445746397715736297553),(1658,1747441190875791432),(1659,1067457028019355804),(1660,5192913425218242932512943575793796),(1661,1441214007326769199),(1662,10330559516384411435016),(1663,544982288182976537),(1664,16175079612),(1665,810733705035440277),(1666,180333329285137),(1667,118761551708229),(1668,69521462848593783112138902),(1669,14497259653),(1670,8892389116999288766630),(1671,1387141674135920659),(1672,75264192600692997936677000),(1673,6653187489212047989869439496134664),(1674,170427993677846),(1675,1121523315305283753),(1676,819740354534367378),(1677,1148544913002586302),(1678,59488125281441165869396300599466319942),(1679,1835066),(1680,9408686257138436554922),(1681,9445746394416664510616),(1682,3023205),(1683,1607847196761096233),(1684,544997684701659216),(1685,855786745484386458),(1686,1144006672784990245),(1687,8744603470484557111450),(1688,9445818456959042003104),(1689,12618036865012607672345),(1690,72846340934460285912662152),(1691,9445620278782281777284),(1692,77380439920290404142022788),(1693,139653681234011),(1694,918838239980290180),(1695,17115575191167699038926681480905146372),(1696,75264524574546076341141640),(1697,815249400095998013),(1698,195720317935661),(1699,6789090952341407989793),(1700,9187564039927041171589),(1701,66526292525078),(1702,11363613230904304377892),(1703,7969957311330068406405),(1704,186922681475101),(1705,1531399800871174173),(1706,186922681638989),(1707,99517815996474),(1708,1477231810236194886),(1709,136903762043013),(1710,1004423127521419418),(1711,12483338367),(1712,140203706294494),(1713,71939609680754869359984808),(1714,1013427026361622581),(1715,1724175665335251888982071854546948),(1716,56494056013013123156515318840518819844),(1717,17046741051),(1718,486435493899575321),(1719,14630928443),(1720,1153061708111863998),(1721,9445881510647661674559),(1722,14630928511),(1723,1085498367852429514),(1724,12483338331),(1725,17046741083),(1726,23892295748),(1727,1143987429251440727),(1728,1333127614860410916),(1729,1153058408301404313),(1730,1153058408234295449),(1731,136903627808901),(1732,1603450796698411028),(1733,23892852804),(1734,1080991466267156613),(1735,17249017989),(1736,170432825581606),(1737,15704563839),(1738,16711950397),(1739,325346999428875057924069363126393675858053),(1740,1076475221584887941),(1741,117107787341914),(1742,11437828102495560310871),(1743,17114603708),(1745,19185005345374052332902406442052615200872971292803682673934340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2105252,get4 s2105252 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2105252 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7143ad8d3f03f1 0xad415987190186 0x12cc0c5832b0892 0x367468a82d10962) (w 0x11540a080ed0236 0x29ec50687d70df2 0x20cc5668a8315a2 0x2433f8829104e)) (q (w 0x213c00d8019001e 0x12ac5a0885d10ae 0x82c6b2887510d2 0x2c965ba8b0c88ab) (w 0xc0c00484551069 0x2d0442e84ab1a9e 0x325c1c44303855e 0xb3c07681410362))) (q (q (w 0x209c4198a0d0df2 0x217400d80190cfe 0x115636a88691682 0xd2c6cec6d50d95) (w 0x368a22ac53308aa 0xe3419583351822 0x3fc0a081b10712 0x1be41678d5301da)) (q (w 0x2b345418a7b141a 0x19fc41488271066 0x123422a889506b2 0x6c00c800f0606) (w 0x2d0442e8857109e 0x2441a88690956 0x32c2181cd6510ea 0x12ba22aca211aaa)))) (q (q (q (w 0x36862938cb18772 0xf8c21381d5006d 0xe5c1da849307c2 0x11520eac857001e) (w 0x1bac0e681d1006e 0x215c427800f03aa 0x2bd415a82b30186 0x1a04414882f15a2)) (q (w 0xed636d86c683ab 0xe8424b82b10aed 0x3c0ea83351442 0x20a45418acd10ae) (w 0xcdc63b41d58d02 0xcd40e882b288ab 0xe841cb870d0dd6 0x12cc22180fd07c2))) (q (q (w 0x1c1c38a83b9095e 0x213c00781d50e06 0x20bc57a887110ae 0x2b4422a88270fae) (w 0xc0c27686811052 0x2441a8b4110ba 0x7464348d6510ea 0xee425784431795)) (q (w 0x215c42781d113d6 0x1f5c4178af510e2 0xc0c2768681104e 0x2441a8b4110ba) (w 0x7520e8cd6510ea 0x6dc3a387490e0e 0x7441aa8c11071a 0x283437c84551672))))) (q (q (q (q (w 0x20a4413883315a2 0xc0c27688710d02 0x2d0442e8009106a 0x7466b2887510d2) (w 0x2e7a0eac23d064d 0xc0e6ca878515a2 0x221456c85930019 0x17a418182cd03de)) (q (w 0xbfc3f28d950d52 0x217425584ef1a9e 0x21a41ac80091682 0x2efa181c1d10dbe) (w 0x312c04584790372 0x173c4428ad90c72 0x1b1c3658601050a 0xe5e27786d900c2))) (q (q (w 0xe8611c836d0651 0x1a7c35188230fc2 0x14cc46b808b0f9a 0x174004853d0a7e) (w 0xd2c1cb45cf8346 0x173e36c85cf0d96 0x14f429f85331b2d 0xd3436586c90fc2)) (q (w 0x68c02e80090696 0x173c44a474990d2 0x353c17f87e50606 0x74400484ab09de) (w 0x7464348b4110ba 0x294417f83970fc9 0x2d5c0a143038012 0x20ec26b801b0032)))) (q (q (q (w 0x2d0442e800903a2 0x6e44ff439790d2 0x6c00c8141098e 0x15a22e7c4d710b2) (w 0x173c099810b1b32 0xa141818835072e 0x1b5436386cb0e92 0x20ec26b88690a72)) (q (w 0x2d0442e800903a2 0xc0e142837c8267 0x2b3c0998c5d1129 0x240e8883b09ae) (w 0x35d21cbcb4110ba 0x74441d85cf890e 0x1d2609988950012 0x2244347858d0ced))) (q (q (w 0x1f9242cc1a30cfe 0x2434982ff16c2 0xecc42c87e715f6 0x7244198749097e) (w 0x3b416787890f1a 0x74441d84d7072e 0xd645a0885d0012 0xe5e4348133112a)) (q (w 0xb3c07685cf0985 0x20d433e8827141a 0x20ec26b83970dbe 0x2d0442e800903a2) (w 0x21a4099889506b2 0xe5c2978d74872f 0x74441d8133112a 0xca2099c8810012)))))) (q (q (q (q (q (w 0xcd415a41d18472 0x173e1958322872f 0x168a38dc0c30e35 0x91c1c3474983fe) (w 0x235e19a82b310b3 0x22345a0c6e315b1 0xe1c0f78293110a 0xb1c17d832b0fca)) (q (w 0x6c004801d058a 0x4cc43288690346 0x245678d6e96af 0x20ec440833f10da) (w 0x6c40a087f101ee 0x74163832b0712 0x68c00d80190012 0xb3c076813310ca))) (q (q (w 0x1b7456c4bbf90d2 0xb1c19f8d7898bb 0x21940d1801b003a 0x2b3c3e6813318ef) (w 0x1fc407b883b1102 0x2400e82c505fa 0x4cc43281a30036 0x2bec43482cf01da)) (q (w 0x245df879d1582 0x1a3c2d98816977f 0x1f9c6c38879077a 0x124a6a7c00915b2) (w 0xe9c2b98d65885e 0x160c22589eb1442 0x215c427800f0b0e 0x35bc6a788389adf)))) (q (q (q (w 0x1b8c56c87e70b0e 0x6d4446888116ae 0xa2c149828f0366 0x1f943f88389070e) (w 0xb1c17d82fd0656 0x20cc33e8891058a 0x2b3454181c90f3a 0x1e143c487870f1a)) (q (w 0x6c004801d177e 0x2d5e09988650346 0x2d5c1a687090fc1 0x68c00d8009003a) (w 0x2d5e099886510d2 0xb4a5dfc53d0115 0x1c226a7c7f101ee 0x365e0d1801b003a))) (q (q (w 0x2c6a6ccc34b155d 0x12c42328b1b8362 0x2b243918c730256 0xd43c4878b15ea) (w 0x21d443883a5059e 0x366444084e109d6 0x21a423b887901ee 0xbec3f28b570d16)) (q (w 0x7416282fd0fe2 0x4cc43281a30036 0xe044384c738012 0x2d5c434888109d6) (w 0xbf43f882fb0fca 0x68c00d801d058a 0x31cc3f3813310ca 0x11dc41d4c738012))))) (q (q (q (q (w 0x357a639c00918e6 0x6c00e82c7067e 0x4cc6afc8650346 0x368e2f48b129b33) (w 0x31ce6398d991129 0x21a407b8799059d 0xbf43f882c70656 0x1f94639800d0526)) (q (w 0x6c00e82c505f6 0x2409988650346 0xbf46ad883a85fb 0x1f8217ec00916ae) (w 0xbf43ccc34d1b2e 0x4cc43288690012 0x4cc3cc886485fb 0xf9a3ccc00910d2))) (q (q (w 0x21c41d28b130c96 0x20ec26584d310ea 0xbe43f880f70246 0xe1c1c4829310c2) (w 0x2bd450686f9059e 0x20bc4138833159a 0xb1c342832b1052 0x68c00d801d058a)) (q (w 0x21a45ab813310ca 0x2417e88350f32 0x746a1464b9102 0x31ce43281a30036) (w 0x1bdc41a4d438266 0x217237bc00905fa 0x2d5c0da888109c6 0x366627188809ab7)))) (q (q (q (w 0x99c14a820b060e 0xb1432582fd16ae 0x6c00e813310ca 0x356c51087750346) (w 0xb326adc857001e 0x19fc4138a0d0f32 0x21a400482fd106a 0x1bdc6ad88389b4b)) (q (w 0x20cc37c8389070e 0x350c6d287990cfe 0x1bde00482fd106a 0xbe43f88123059d) (w 0xf9c1078861058a 0x369437b83a30852 0x21940d1801b003a 0x28344178af50266))) (q (q (w 0xe1c1258389104e 0x19fc41986f91a86 0x21a400482fd106a 0x11042364da78f32) (w 0x83c1d283e707c6 0x99c6ad829510ea 0x1dd44178af50c96 0xe240ba8a210f92)) (q (w 0x1be46a183870496 0xbf441a867f1066 0x10bc00787990012 0x283416688571b4e) (w 0x1e64434867f104e 0x11b600482fd106a 0xa5443a820d18f9 0x5d451087751ab6))))))) (q (q (q (q (q (q (w 0x192c42b800f0dee 0x99c1c48829159a 0x350c1c3846d1b4a 0x20d433f88330df2) (w 0x1bde3cc800905fa 0x20a456682470ae9 0x19fc41986f9070e 0x20d46a1846d0f32)) (q (w 0x1bda3bac00905fa 0x2b342368775169e 0xbf441a867f1052 0x16dc114446d8012) (w 0x2e5a37bc019003a 0x68c00d801d09ce 0xbf45ab813310ca 0x1bdc56d87e48eeb))) (q (q (w 0x192c4468da503ca 0xe1c1448829159a 0x19fc41986f91a86 0x205c3cc82fd106a) (w 0x354a3e4c00908da 0x1be44148a830f32 0xbf441a867f1066 0x136c41d4adb8012)) (q (w 0xb3c07780fd10ba 0x1e64434800916ae 0x2e5e2698880969f 0x31346494d5b96ae) (w 0x12cc22481e70e2a 0x3dc0d98a0505a6 0x21a442b884f001e 0x13b44404c4d8f32)))) (q (q (q (w 0x21d456d8c4d10ba 0x2a0c3f287750516 0x1f2412587d71052 0x209c5068b4f070e) (w 0x11b440b8d5b10f2 0x20cc37c8d430712 0xbf441a8b570cfe 0x353a3bac7990012)) (q (w 0x1bdc11781e505f2 0x356c43c87750b6e 0xe1c144846d102e 0x20cc50686f91a86) (w 0x6400e867f104e 0x1e64434813310ca 0xbf441a864b111a 0x99c1c341338012))) (q (q (w 0x11b60e282b285fb 0x2ca2136c26d05f9 0xdac436832d0bda 0xbac086830885fb) (w 0x17b609981a305c6 0x7942f6834b05f9 0x243f286790266 0x20cc37c882915a2)) (q (w 0x81c17542fd855e 0x22c16f88808c97 0x1bde099837106e6 0x22023bac4b310f1) (w 0xa041034799915e 0x15a60de85688f93 0x21a61b883730115 0x2b3a457c36b0d9d))))) (q (q (q (q (w 0x1b2a56dc10d09ae 0xa725a7c6cf0cba 0xb144324b5784ee 0x2a5c5ab8226989b) (w 0xf443ba4d438402 0xb9c2d280ed0766 0xe2a3bac1330346 0x641a582e11a8e)) (q (w 0x13121c5c1330036 0xb926a3c10d09ae 0x34426a7c1330346 0x6400e8d118b5e) (w 0x68c45f4d5b8266 0x21e41de8724917f 0xb8c076810d03ca 0x369609981a305ca))) (q (q (w 0x50c0cf8a95037d 0x17400d8019028e 0x1b2a0cfcd99091e 0xdac3f04d998da6) (w 0x33ac1b88bbe9b4f 0x4cc34d889506e6 0x2efe0048bf90f9a 0x12c4675cceb1afd)) (q (w 0xb9407688b31aff 0x68c5fc87cd177e 0x1f5c440819f0266 0x22fc43c867f104e) (w 0x22042508009106a 0x138436c8692833f 0x67e0cf88811b53 0x240cf8c2d1129)))) (q (q (q (w 0x34745728894833f 0x21846ad87e7077a 0x2acc5bc800d16f6 0x1f443ea8a551482) (w 0x21e406483a5092e 0x13ac26a87f110e2 0x1b7c349869109de 0x2445f87f51102)) (q (w 0x67c43a81330346 0x6400e8d428fa3 0x295609981a300be 0xe2442e81b11815) (w 0xdac436832d19fe 0x7941708ae3112a 0x741a58b57044e 0x4cc02f801b0032))) (q (q (w 0x20cc37c882f0392 0x243228a550fce 0x22c2a588b285c3 0x1b3c28e81ad061e) (w 0x160c5718601112a 0x4cc00481e503fa 0x16ec1708d4f05c6 0x4cc0d18a550fce)) (q (w 0x20bc0e4819f10ea 0x20d434288270fae 0xb8632280090fa2 0xd9c04586310ee9) (w 0x7942b682e306d2 0x310c10988230fc2 0x16f40ec82931746 0x68c32282e10fca)))))) (q (q (q (q (q (w 0x20a45688acd0266 0x209c3eb882f1566 0x243e888350d0a 0x2f9c0648c8e85c3) (w 0x215c427800f056e 0xe9c187c39f03b2 0x205c2d487e70aee 0x1dd600481d91632)) (q (w 0xf8a52aca83092d 0x1c1450c8037076e 0x213c0078a21163a 0x1c0c01b4b7990ae) (w 0x10bc1cd83e71432 0x3240658b790852 0x93c0e98a550186 0x1f9c1d2857314a6))) (q (q (w 0x21842db85ab10e2 0x3c170888d0eea 0x2b340cf8875109e 0x2acc4148ad11506) (w 0x20d4342882f15ea 0x6c62680090fa2 0x22a170c01d0346 0x1484258439b8212)) (q (w 0x1dd641588808e07 0x7943f383b315d9 0x11d41158201080e 0x2c4c25d881710c2) (w 0x6400e87750bd2 0x2b341708133003e 0x1f4441a867f1052 0x1fd4440819f10ea)))) (q (q (q (w 0x33623bac0091b2e 0x119423a8871074a 0x2bb40768a5896f3 0x296609981a30966) (w 0xac442e838b1b49 0xa245298a550192 0x8ac100822f0fce 0x2b3437c8b1910c2)) (q (w 0xe9434288291066 0x21d40998019003a 0x243e88835033e 0xd9c045438b85c2) (w 0x29625bdc13306d2 0x21e43f3867f16ea 0x101c1d983cb079a 0x20d400f801908e2))) (q (q (w 0x11c617080090fa2 0xe1a434c8690265 0x218437c822f0512 0xd2c33f8c711066) (w 0x1f4441a8019003a 0x22fc3fa832d05c2 0x21725bac86d0012 0x218406481fd0736)) (q (w 0x20a45688c43056a 0x2dd434282e505c6 0x68c1c5881708e2 0x20d40cf88750266) (w 0x22fc3fa832d0fa2 0x67e3ba886d0012 0xf341728b7b16e9 0x2b94259888501da))))) (q (q (q (q (w 0x1f5c09981a30766 0x1a1441781c9104e 0x1f4441a819f001a 0x29b4442439b8012) (w 0x17ac30086091046 0x101c232865318b2 0xa4c00f80190012 0x2b942ac883a88e3)) (q (w 0x72423883b30736 0x1f94342882f1042 0xb840cf800d1b1a 0xe6e00487d1106a) (w 0x1f9c17181e515d9 0xecc1e583cf10d2 0x11c609981a30012 0x11c42accb970811))) (q (q (w 0x8ea238c01f0032 0x113c36785e306d6 0x4cc02f808908a6 0x11ec2af86c888a7) (w 0x1804411845310d2 0x194c62c85e90bd6 0x184203840908ca 0x34149801f0032)) (q (w 0xf3443444538012 0x2964076888505ca 0x21e422983b30966 0x68c1cd889508e2) (w 0x208441387d70266 0x36343f28685105e 0x1f4441a82e1033e 0xe2c626419f8012)))) (q (q (q (w 0x6c00e819f10e2 0xe642bb419f8346 0x3d40788d3e85c3 0xe6608a82ea8717) (w 0x68c04281150c95 0x3014103439b8266 0x114e2be81a30bda 0x21d406485cf0571)) (q (w 0x114c17b8d870fe2 0x4cc0d182af03b2 0x114e00487e5033e 0x1a144488d8f0d51) (w 0x1fd42298ad11052 0xe6c0b485e91b2e 0x11c6004805d0afa 0x1f942298a7f1725))) (q (q (w 0x365c43244538012 0xe6c0b4847108a6 0xe6e004857d00ba 0x4cc1cd836b1af5) (w 0x22021cdc0090f9a 0x16f2229ca350996 0x11c6202840908ea 0x243e6839b1af1)) (q (w 0x173e1968c728737 0xecc16d8c070b01 0x4cc2a184bf0986 0x7246b582db890e) (w 0x205c26c819f0efa 0x173c6c38875170e 0x20a434288910012 0x17b64368c4315a2)))))))) (q (q (q (q (q (q (q (w 0x344c08a81670a19 0x22042698871006a 0x121c02e854305b6 0x21d441781c915ea) (w 0xbbc3f8867b08a6 0x17b443282f1106a 0x67c09987e50736 0x21b434e88950012)) (q (w 0xdac2a189ec85b7 0x114e1cd82db0266 0xc3a2f6c1d9151d 0x15dc58c830f885a) (w 0x22346a488168c97 0x20140948ae5006a 0x3b41d985ed0e6a 0x21d426184bf0192))) (q (q (w 0x1fd41848d8709aa 0x1cd600487f10fca 0x2b6c39a8d9705b5 0x114c44a88810a5e) (w 0x67c099839b090e 0x645bc8d4085b7 0x21c2b4439b803e 0x101434483d7119e)) (q (w 0x17400f8019081a 0x22542998a0a88a7 0x119432886010c12 0xe6c006829308a6) (w 0xc2416d88790afa 0x17b440e87b9033e 0x1f943fa87f10192 0xe94661439b8012)))) (q (q (q (w 0x13ac1cd4569877a 0x17b43dc8569102e 0x67c3fa83090192 0x1fc416d88790fca) (w 0x64238439b8012 0x171c2084471803e 0xe4c3d185730846 0x7b462f89eb073e)) (q (w 0x2bb42c080f501e2 0x215c427800f0966 0x29944148acd1062 0x20bc0e488270fae) (w 0x21e400487e50cf6 0x3c1c5439385b6 0x146a1c5c857109e 0x125c09383a7036a))) (q (q (w 0x34fc3d280bf092a 0x215c427800f13d6 0x10460f681e90716 0x66c095820f0719) (w 0xe2c25884110366 0x20a454181ed03d2 0x20cc37c88311592 0x72441387d714ca)) (q (w 0x243f2867b105e 0x7a61c982db10f2 0xe2436785cf1b4d 0x6cc294819b112a) (w 0x104628e81330012 0xa2c1088c9f0aed 0x215c427800f051e 0x9c40e78d3e8847))))) (q (q (q (q (w 0x2fc211838d0426 0x3c093812b018e 0x243f28857109e 0x84a05fc2db10f2) (w 0x22322b4c28f03ae 0x18643068895076a 0x104405f81b51ade 0x2a0c56684b10a3a)) (q (w 0x1be44188ac91052 0x209c3eb8a651066 0x7242c186010726 0x7a42b482db10f2) (w 0x20bc55984fd0fe2 0xe6c17888350cf6 0x243f2819f0266 0x223429983b48823))) (q (q (w 0x180430c860d112a 0x2de4370866a876b 0x17a41448293111a 0xe2c0e785750426) (w 0x160c3008411076a 0x2bd40e4839303d2 0x20a44178acd1566 0xe6c17888350cf6)) (q (w 0x1f940cf81330fe2 0xb6c43c84fd0012 0x2b44559864a83d3 0x764414882f159a) (w 0x20d43fa867b0976 0x21d40f482f705de 0x1f940cf813317da 0x2b44187438b8012)))) (q (q (q (w 0x764414857714a6 0x20d43fa867b0976 0x67c09982f705de 0x12c2187c0090fca) (w 0x48421183938a46 0x31e06382150426 0x2232090c0f50725 0x22542bf8c590f42)) (q (w 0x1f1c38184b308d6 0x7b462f871501e2 0x208442b884f001e 0x1f9441781c914ca) (w 0x209c3eb81210012 0xe4e16d88790cf6 0x12544f585171441 0x160c2b480c71902))) (q (q (w 0x1f5c53281210726 0x20bc4138a830392 0x213c007867b1052 0x1fc416d887910ae) (w 0x15d42f48a53061e 0x1f942bb839f074e 0x3c425940c78012 0x84c3288c5f0afe)) (q (w 0x20741498a650242 0x17b400687db100a 0x114c064846508ea 0x224417884eb0fea) (w 0x294c1cf8817018e 0x215c427800f0aee 0x1f942be819f0266 0xc3c3f882db10f2)))))) (q (q (q (q (q (w 0x76463b40c78012 0x31e00487e5018e 0x1fd43f880c90bd9 0x1a1444882f105ee) (w 0x243b18ab3105e 0xae21c9c19f0266 0x1fc40ec80c91b2a 0x224417882f70fea)) (q (w 0x29043c0882f0d0a 0x4cc1c980c71002 0x31e00487e5033e 0x1f340638bed1071) (w 0x31e44080090716 0x137c2c180bf10e9 0x205c0958471041e 0x15f41d983bd095a))) (q (q (w 0x2b245598829159a 0x209c3eb8a651062 0xb6c43c882f0392 0x66c1c788810fca) (w 0xc24163832b0712 0x6c00e819f023a 0x19ec41986f90346 0xbaa05fc009106a)) (q (w 0x2bb425981e501da 0x4cc1c4834b017e 0x209c3eb82db10f2 0x20d433d88330df2) (w 0xc24163832b0012 0x6c00e819f023a 0xe742bb40bf8346 0xe1c147820d1442)))) (q (q (q (w 0x27ac1758c5f0696 0x7940f680ed01e2 0x213c0078aed0966 0x2b3409981a310ae) (w 0x299441986f91052 0x20bc0e488270fae 0x1f9416d88790cf6 0x7a4246420f8012)) (q (w 0x205c23884df10ea 0x83c1d983bd0717 0xcac05f81b3036a 0x7408e8309058e) (w 0x15f40cf81a30036 0x20d406382db10f2 0x2a5205fc8810012 0x2acc4148acd061e))) (q (q (w 0x2441a867b105e 0xecc1c5420f9102 0x1fc405f84af161a 0x209c3eb8881041e) (w 0x15f400488350cf6 0x2fe06382db10f2 0x123c24681e91101 0x2fc17b80c705b6)) (q (w 0x1e640048133033e 0x147467540bf817e 0x137c4388d9b161a 0xbcc2508d0b10f2) (w 0x19ec41387d705da 0x67c05f82f5106a 0x1322063c0090266 0x31c44041e987aa))))) (q (q (q (q (w 0x1c140788524818f 0x3c58e8a211432 0x27aa107c857109e 0xe3c07a86eb04d2) (w 0x354c59f81b51a1e 0xadc0e9820f066e 0x125c1d383a5073e 0x215c427800f14ca)) (q (w 0x20bc0e48a830416 0x20c456488270fae 0x3241cb88330df2 0xbcc3f880c710ea) (w 0x20d433d882915a2 0x2fc17687f505ea 0x9a60048133033e 0x225429c836b1b39))) (q (q (w 0x1fac440851b0d36 0x215c00783a70de2 0x20ec5b98a550266 0xcb43f0845504d2) (w 0x2b44064839719fe 0x31c43a867b1052 0xbd441a82f30fe2 0x67c05f82ed0fea)) (q (w 0x1562007c0090266 0x83c2d8883b079e 0xe9c1d2839f102e 0xadc22a81d314aa) (w 0x7c00c800915a2 0x2bea05fc8610192 0x24099819f05ea 0x20c456480be818f)))) (q (q (q (w 0x221443080c71052 0x79465240bf801e 0x194410988230c02 0x221400482931746) (w 0x2232107c1d9001e 0x1034232820f18ba 0x20743b1801f0032 0xadc3be8a41151e)) (q (w 0x241d288170b5a 0xabc08e820b0612 0x7640078885033e 0x1aa2134c0c9017e) (w 0x2904134868b164e 0x82c18482b70efa 0x7640cf82af023a 0x2c62134c0c9017e))) (q (q (w 0x125a16dc3a51512 0x76454380c904d2 0x3205fc0c9017e 0x10342328475041e) (w 0x220440b84eb0b5a 0x31c3f2830905b6 0x29044108ab31052 0x2fc1cb877d15a2)) (q (w 0x67c00f80190012 0xabc08e800f110a 0x76454840bf8192 0x83e32c8566818f) (w 0x19c4459859d0d52 0xbac37084a719ce 0xe1c0d8834b1102 0x16ac1148289071e))))))) (q (q (q (q (q (q (w 0x6400e83090402 0x67c0d1801f0036 0xabc099800f110a 0x2405f8839023a) (w 0x6605f87990f3a 0x220435486d50df5 0x17c03080190bfe 0x1b842ff40199112)) (q (w 0x17c03086b10d5a 0x6600c832b1102 0x35fa00dc1a50231 0x19fc41388810fae) (w 0x3b40048bf90f9a 0x17d430e85de803b 0x1e64448401f911a 0x21e415788b3003a))) (q (q (w 0x4742b686770902 0x20e40d1800f110a 0xc2200ec009017e 0x67c09982010f32) (w 0x2fc157800f110a 0x2efc440405f823a 0x68c00e805f05d6 0x20e408e82af0266)) (q (w 0x6600c8009017e 0x64560879915f5 0x1b2200cc009017e 0x2b34589401d8daa) (w 0x2fe36986c880bf 0x3c44286250dee 0xc3e222846a84d3 0xa4c5a58b99070d)))) (q (q (q (w 0x208413486d5001a 0x1a1441986f9105e 0xbc441a82ed0fca 0x365c43685cf0012) (w 0x4cc00c88651102 0x365c4368d6b033e 0x357a1c5c01910ca 0x35cc1c343938032)) (q (w 0x1b5400682930bd6 0xe2c1c9889504d2 0x365c43685cf1102 0x1f9434288330df2) (w 0x219417882ed106a 0x22140cf80090032 0x12d200cc133001e 0x1b3c1d980ed0a3a))) (q (q (w 0x18bc2d282eb10f2 0x208c0f282fd0ada 0x68c1498ba30426 0x2acc566800f110a) (w 0xdac41387d7105e 0x20a45688b290fc2 0x76417b88350d0a 0xbbc3fa82f30fca)) (q (w 0x4cc0cf801910ba 0x1b4c55742698012 0xdac134888d05fb 0x2ca43f0800f110a) (w 0x20d4342882915a2 0xbcc3f281d905ee 0x6442e82ef0fea 0x9a60048133033e))))) (q (q (q (q (w 0x2b441778ca70fe9 0xbcc3f286851052 0x6442e82f7106a 0xe2e0048133033e) (w 0x7941098293003d 0x21c084841b05d6 0x1841c5832302d2 0x20bc55981a300ba)) (q (w 0x1f8400788850ada 0x1a144148ad11652 0x1f940ec82f7106a 0x217417787f505e6) (w 0x24099819f0032 0xc8c1958a9a803f 0x2ca43f081a302c6 0x2b4417787f503b2))) (q (q (w 0xbcc3f286851052 0x240cf82f7106a 0x176099801910ba 0x1862b686330449) (w 0x30ac030805d0115 0x221400f8b930bd2 0x2ca43f08acd001e 0x20d4342882915a2)) (q (w 0xbcc3f281d905ee 0x6442e82ef0fea 0x7e0048133033e 0xf3422b8d770b85) (w 0x2dec31885a50b3a 0x22142b6801f05b2 0x2b4459487e1001e 0xbdc41a86851052)))) (q (q (q (w 0x1fd417987e503b2 0x67c00c885d05de 0x22546c980090266 0x32416d400984d2) (w 0x662758c4a801f 0xada00fc0f7024d 0x1404389405d83a6 0x1fac377851b01e2)) (q (w 0x35440ed86f10e1a 0xe7c1d38cff056e 0x2b4402e8a83092e 0x73c50b408b8192) (w 0x1104259410983ae 0x1f3c377846b01e2 0xc3a099c0550e1a 0x844377864f0f96))) (q (q (w 0x5d4093812d01e2 0x3c450b41338266 0x844096812902ea 0x75c0e781330ca6) (w 0x2c6c09341338aea 0x64c093419f8962 0x12c20d1c0f50962 0x167a0ebc4b30892)) (q (w 0x2852108c56d0c3a 0x1aa2112c3a7073e 0xd7435e42698daa 0x1a6441142db8a52) (w 0xb1c17681e08717 0x2aec41b817f05d2 0xbc016834b06b2 0xe4e004833f0546)))))) (q (q (q (q (q (w 0x57419385d50a1d 0x1af434d851d0f9a 0xe2c2fc89f30726 0x1a743f082a3067e) (w 0x13ca1c9c0090f8a 0x1b7c4fe439b8b72 0x27cc1a386ad076b 0x1f821e6c0090f8a)) (q (w 0x1b544fe44118d46 0x182444c87e68847 0x29ec1c944538c02 0x1f9a1c9c825104e) (w 0xe4c30086091852 0xbc01888250cfa 0xf3441a85f5001a 0x108c35643938012))) (q (q (w 0x243e289f3068e 0x15b431785a4879b 0xe4e1e683928847 0x8ea1e6c00908a5) (w 0x1a6c412445384aa 0xb561ac82d488e3 0x59a250cd751049 0x14342e485258302)) (q (w 0x20ac4fe45598cea 0xaf415a87f48aff 0x1af22cfc32b0176 0xf3416a859f155a) (w 0x9a42ab882519a2 0x1fc2ac851d13fa 0x1ac42bf800d0ce6 0x167a16ac0090d52)))) (q (q (q (w 0x19d4251855994ba 0x171e12e829c8b3f 0x106a18ac2570629 0x288c41145cf8866) (w 0x20a456685cf0bca 0x156425383950cf6 0x19d43398083106a 0xc5416a857f001a)) (q (w 0xc5600480810d62 0x1f3418a86d108e1 0x39216ac6a905aa 0x129c27382bd857a) (w 0x17fc54983ab093e 0x1f9218ac2630cea 0x129c63883f90452 0x30e42e381870b3e))) (q (q (w 0xc541c989f30fea 0x1f14356832b04c6 0x19d401780810056 0x11c6004864505aa) (w 0x2c422acc4df13f9 0x156424f857f872a 0x156633a82d50bd2 0x142a2cfc4e701c9)) (q (w 0x208c34f87cd13f2 0x173e00486750106 0x13e428686d50941 0x61c06f817f0d5a) (w 0x19d401884c90cf2 0x129c24f8009005a 0x173c4f985f7075a 0x19d416a87c50ab2))))) (q (q (q (q (w 0x156c41a84a18012 0x20c331847b0dbe 0x20d223dc00905aa 0x2904417867b076a) (w 0x17a40c386ad0ae6 0x19d424f83950946 0x355c07243b585aa 0x6fc41281450d3a)) (q (w 0xac36886df0d12 0x1566004807f005a 0x20d42e7c9f51445 0x1ab423d840b0ab2) (w 0x27cc00683151046 0x10ec1d683b50bfa 0x1f14251849f072a 0xb5433a80310056))) (q (q (w 0x155c4fe43b58012 0x20d41da84a18942 0x129c0c382bc8ab3 0x27f42718c6b057b) (w 0x192e1da82d50cea 0xc5232cc5590d5a 0x129c5f4818713e6 0x1564356865907f2)) (q (w 0xed416a86750f8a 0xaf435643158012 0x1394274868718d6 0xed416a8675062a) (w 0xc5630a8c3a857b 0xed432584a10d59 0x20d427089fc8943 0x11ea250c3b50942)))) (q (q (q (w 0x2b345d284070872 0xac238867b1052 0x139441a82d50bd2 0xc415e83b50942) (w 0x198c35644718012 0x2e94253840717d2 0x3433d8829159a 0x1284272883508e2)) (q (w 0xb542f483b5057a 0x19d4018802b0f8a 0x35a424a42bd8012 0x215411282b885ab) (w 0x15d21dac897011a 0xcac35785e9044a 0x2a0c5688497076a 0x2e144148517159a))) (q (q (w 0x225c04688550d02 0x2caa1dac0f10192 0x23ea238c09d0132 0x324238819f076a) (w 0x1e403e84ed11b6 0x209c3eb809d00f6 0x67e67488311592 0x27ca1dac0091465)) (q (w 0x2403444718012 0xc5e004831680d3 0x15e223dc0090bf9 0x2451544a18012) (w 0x15e600488988ab3 0x234a018c0090061 0x2401745fd8012 0x20e0048082805f))))))))) (q (q (q (q (q (q (q (q (w 0x1fa016c0090059 0x2445d407f8012 0x20600480808c97 0x321232cc00918e9) (w 0x2440446638012 0x1bde0048cf88cd7 0x34da37dc0091a79 0x2469c47358012)) (q (w 0x1dd61488a128013 0x25c114868d044d 0x36a447f47998136 0x2b342b983a511e6) (w 0x12823d1c583100a 0x1e8a3d2c2c5015a 0x12323d1c5e90c02 0x2b424d8505096e))) (q (q (w 0x23ca056c5e70cee 0x2ec3e280db0e76 0x1e45e282a1058a 0xd22246c5e900f6) (w 0x126e02c805706d6 0x1ec364848d0412 0x16bc2dc88ef0d1a 0x1e8c34386ad043a)) (q (w 0x240c2dc88ef0d1a 0x26ba246c1e50b5e 0x20f44a444b7947e 0x24bc4aa894712b2) (w 0x1e8e30189568a0b 0x1fc23dcc18701c9 0x22ca3e8c8db0016 0x357454e40b38166)))) (q (q (q (w 0x542bd47f18906 0x6b408b4809802e 0x20da427cba914de 0x167242bc8e70016) (w 0x137c2b0485d83fe 0x1e0c238486188ea 0x1aa41a1847a8f07 0x133c24f48658d5a)) (q (w 0x15140b0850c90d3 0x1204434486d8916 0x19f453b864e90d3 0x16bc54048718526) (w 0x21e6155883690eb 0x1a240cc3ef1031 0xb9219dc33b067a 0x2ff2440c2e70f92))) (q (q (w 0xbd43484885867e 0x2c1c62148898b6a 0x1d740fb488d83b2 0xb6c1e2835b00ee) (w 0x2b8c572820b0d7a 0x242c2de851d0c12 0x26404686e10ac6 0x7242be8897013a)) (q (w 0x7144138a7b105e 0x23bc1ca840b0aee 0xecc1de8ba706b2 0x18245718ae50d7a) (w 0x1b842b1890b0a3a 0x2b3404e8099012e 0x29ec41781c91052 0x224633d8679104e))))) (q (q (q (q (w 0x23ea44ac0e10945 0x224467448998d36 0x158c47f489191fe 0x27404c851d1167) (w 0x25c433840a9177 0x238a433c8bb013a 0x1f142bb81d90bb2 0x15b42d888df072a)) (q (w 0x10141d88699120e 0x27404b805b13f6 0x20a456689031176 0x219c33d88270fae) (w 0x22ec3ec45d99122 0x514053811a90cf 0x3245e1411b828e 0x26404b84970176))) (q (q (w 0x22fe18c86b09123 0x1a6c47d84831085 0x1ec03c807d00b6 0x23ac0e587089087) (w 0x239c150869d14a6 0x238c0a088db01ee 0xe9424b88910176 0x22460768099012e)) (q (w 0x2a0c448884311e5 0x23bc33d8829159a 0x36822ecc8670bb2 0x184435e48438fae) (w 0x2bc42ce436186c2 0x23dc29c8cee90cf 0x15cc56687da9123 0x23bc1de83a5095e)))) (q (q (q (w 0x13ac44888f3119f 0x33a447f48d389c2 0x27ce3eb8b0c93db 0x14424fccd250ae5) (w 0x2f542884a1582ca 0x1a6c1a588fb02ca 0x1ec03c807d0d7a 0x285e3e286730ce2)) (q (w 0x27b4515c6df11fd 0x1a7450b88ea93db 0x285e5e98699120e 0x13940754a339226) (w 0x2d5447940eb89e2 0xabc07588ef0176 0x2a2c4f687a700ae 0xeb425340578ffe))) (q (q (w 0x280a075c67109ca 0x23cc1d287ff1516 0x16c4f6805701d6 0x2d0c2ff86ec80af) (w 0x13bc47f47a78ada 0x2d344f6805711b6 0x2cdc5c9405793da 0x2d9c2dc868711be)) (q (w 0x23ea51ac9ed09ca 0x1acc288848d175a 0x13a42538209196a 0xe9446f88f30f32) (w 0x17a42e885731726 0x19c403d807900fa 0x1641578c3913da 0x123451586a8891b)))))) (q (q (q (q (q (w 0x16c51a88ef075a 0x1a1c117448d80ae 0x76446f86a90d16 0x1c2c2b985770bd2) (w 0x2eec2b6848d1872 0x25c02c82af00ae 0x27b202bc9ed0136 0x16c3d3448d8f76)) (q (w 0x1f4a359c64500b2 0x28ac356870b867e 0xe6a3ccc05711c6 0x2a409f888101d6) (w 0x153c3488511015e 0x14741ba88d305e2 0x1e644898a0b0d92 0x17442e5833f0726))) (q (q (w 0x1aa435685e90bfe 0x16403e805b1456 0x26404b807b00f2 0x19144f686730ce2) (w 0x240c246805711c6 0x169c38b40578d66 0x3ae02b890b0ada 0x1f436e84770c85)) (q (w 0x242c04e809b00f6 0x19ba075c0eb00ae 0x27404d85cb0dba 0x19a21cdc0571216) (w 0x3ac1cdc39b0bea 0x15c485809d0136 0x23dc1cd877881d7 0x27b404e809b01d6)))) (q (q (q (w 0x1aa2075c0571216 0x3ac4f686870caa 0x26c52f80571216 0x3ac4f68687013a) (w 0x2c5a075c0571216 0x241c02b890b08ee 0x27b4075877911ee 0x13e202bc0571216)) (q (w 0x2c9433d40eb81aa 0x136c08381e88737 0x594193448d8ce2 0xd5c0d983888b97) (w 0x44c46d88e713de 0x27c0468855020e 0x19a6519890a8c87 0x16ec359c5f51055))) (q (q (w 0x15b402b88ff09be 0x19c4253849f0dd2 0x8a418482e68e2f 0x161c3d481e511ce) (w 0x132c47788f7077a 0x19cc04d809709be 0x30e406a88db014e 0x72402c87c501b6)) (q (w 0x19ec41387d7105e 0x129c374856d1206 0x15c4878671093e 0xeb2374c8ff0e2e) (w 0x1c5e02d86e91662 0xb923bcc5e91621 0x36223ccc2eb0442 0x19f44148acd15a2))))) (q (q (q (q (w 0x2ec3e280db195e 0x1ba41ca87170946 0x19c403d807900fa 0xe1a374c057121e) (w 0x17a432486b10656 0x68c3ba83868e2f 0x34c16088db0656 0x125c215822511c6)) (q (w 0x23442a80bb092a 0x23cc6a98673112e 0x238a0d1c09f0dd2 0x68c2b98225058a) (w 0x354c04f87170aea 0xb94306834b0f8a 0x16dc10e82211216 0x7942c182070412))) (q (q (w 0x225c046807b10aa 0x2a0c566857d0ce6 0x1be44188ac91052 0x209c3eb8a651066) (w 0x23cc33d882f0392 0x68e02b890f0dd2 0xbe45e28d9f09e9 0x15c03d807905da)) (q (w 0x5ec15a47a78dd2 0xb5616a82250922 0x23cc44b808d10aa 0x1e9c1be47bb8dd2) (w 0x1ec03c822705da 0x4223d3c09b012e 0x238c3d388df1aa6 0x23442a834b0f76)))) (q (q (q (w 0x23cc1cf83a7112e 0x1f1404f81cb0dd2 0x14a44f782d08f4f 0x14742b386d51226) (w 0x236c27a8a0501ee 0x23442a822705f2 0x27404d8099012e 0x209c3eb8a65141a)) (q (w 0x23dc33d882f0392 0x26e02b890f0dd2 0x4245758bd11aa5 0x215404d88df0b7a) (w 0x2a0c2be8897011a 0x19ec41986f91052 0x15c48786e911e6 0x16143e2809f0396))) (q (q (w 0x26c16a8cae8137 0x27c3d382eb11ce 0x15d41d3839f0f8a 0x1e442a807d0ae6) (w 0x19cc44b808d00f6 0x20a45688a83159a 0x23cc33d88330df2 0x26e02b890f0dd2)) (q (w 0x32446d84ed11fd 0x20a45418571092e 0x243c37488f30cf6 0x92c1c3410980ae) (w 0x243c0848a9a85ab 0x17a4358832b00ae 0xbe4069813e8213 0x1b543e285bd09ea))))))) (q (q (q (q (q (q (w 0x1a742f989130c8a 0x215402a88110d42 0x15f404c8097011a 0xcfc47586a900ae) (w 0x23cc1d385e90d62 0xbac47347a78dd2 0x1eee339834b069a 0x20a45418d530f4d)) (q (w 0x23ac3dd83870496 0x19ec41986f9067e 0x15c48786e911e6 0x26c2f486b10656) (w 0x160c0e281dc8f4f 0x20442f987170526 0x1c3402a85c50ea6 0x124c429842f0b0a))) (q (q (w 0x354c1c3824b0f4e 0x238c19f88eb0f76 0x17a4358832b0212 0x23442a81a30136) (w 0x20bc0e488291506 0x23dc33d88330df2 0x15c48786e911e6 0x244c36a85668137)) (q (w 0x27404c870311fe 0x1432084c4b10a3a 0x4243e288fb015e 0x26c07684b10a3a) (w 0x1ec03c8407080a 0xec4338809d012e 0x19ec41387d700b6 0x15c48786e911ee)))) (q (q (q (w 0x26e03e857d07ae 0x35640bc826f17c9 0x125c2c085870966 0xef4586824f0926) (w 0x23bc5298b13074a 0x7243eb8a650136 0x209c5668a8315ea 0x23dc33d8829105e)) (q (w 0x23cc44b808d10aa 0x26e02b890f0dd2 0x26c45d84d311fd 0x27404c88b28213) (w 0x242c5e989128347 0x17ce35486e104d2 0x1f427d848d0f89 0x26c2be86e900ae))) (q (q (w 0xedc1dd8642891b 0x17cc3e285810b06 0xf5426484bf091a 0x2c4c2f486b10656) (w 0x72437c810911de 0x20a44178833159a 0x23cc338807d0cf6 0x15c487857d0dd2)) (q (w 0x1282084c51d0136 0x285a1ddc2c5014e 0x1b84489890b1082 0x68c47f8ce90a72) (w 0x42404d8057121e 0x9a437086688347 0x23bc58985e90d52 0x2b34084809b09a6))))) (q (q (q (q (w 0x19ec4138a7b1052 0x243c37488f30346 0x2cea04dc8ff00ae 0x20ac48541098bd6) (w 0x15b448385e90bd6 0x243c59d809b1206 0x240c2b6858500ae 0x10120d1c8ff0136)) (q (w 0x27404b840d0b1a 0x240c02d86e90762 0x241a0d1c1a30136 0x26c481856d16e2) (w 0x1ba447981a311de 0x2d22206c057121e 0x20a456685730bd2 0x241c206890b0d0a))) (q (q (w 0x243c04d89030ada 0x68c47783a500ae 0x226202bc6e911e6 0x176404dc8f70a5e) (w 0x1ec03c807d0ac6 0x23ea0d1c09d0132 0x23ac153869b1602 0x1ec03c807d06a6)) (q (w 0x1c5c589440d80ae 0x23bc479840d0d7a 0x20a456684d30996 0x20cc37c882714f6) (w 0x236a206c1a30cf6 0x13b41c682170246 0x80446f85c30526 0xecc2cd85a503ca)))) (q (q (q (w 0x182425784b11206 0x242c02b86bd0c02 0xcfc5b1448d8cf2 0x237c18488710943) (w 0x7942c189030402 0xa9c33c82eb05ca 0xd4c475834b0d72 0x20bc0e484b101da)) (q (w 0x23dc33d88270fae 0x1cbc65481008bb3 0x12c41d28719092e 0x138c47788f31086) (w 0xd742ec811d09da 0x103447b848d06b6 0x2a0c44b808d0596 0x29ec4178ab31052))) (q (q (w 0x20cc37c88270fae 0x103648581a30cf6 0x2d6c4f581c50dd5 0x23cc07f80fd19aa) (w 0x13b427188f711de 0x225c046885509ae 0xecc32383e0891b 0x23cc26483a51626)) (q (w 0x134c265848711de 0x123446d80f711ee 0xb3c6c888fb01da 0xd8435e869b0c1e) (w 0x1f5c20688e706b2 0x2b3457a8a7b141a 0x19ec414882f104e 0x1e403e81a30aae)))))) (q (q (q (q (q (w 0x29120d1c90b00f6 0x68c489440d941a 0x354c1468cbc8347 0x225c04683870712) (w 0x166c11085c2891b 0x2df447342218b4a 0x1f5c5458a05092e 0x2ad22ecc7f70ffe)) (q (w 0x324471833f06f6 0x281424b80ed11ce 0x1ffc3eb8a8b0962 0x15cc03d80790fee) (w 0x159c28e86ad074a 0x1aa42f4809d0132 0x13bc46d84eb11de 0x138447984d511ee))) (q (q (w 0x35b465745f399d2 0x17a403d807900fa 0x2142321c8f311de 0x2d9415084970176) (w 0x1ffc2ec8bc51516 0xe942ff85731ae2 0x1ec03c805900b6 0x2d1c47988f70bd2)) (q (w 0x240a2ecc8ef0c86 0x17cc35685d911a6 0x138427584ef11b6 0x159c28e8ce909aa) (w 0x1aa42f4809d0132 0x19dc17687a48bb3 0x2bac15084070b7a 0x72c2c288e70766)))) (q (q (q (w 0x15d450284af072a 0x2b343eb88e30ae6 0x1a044148827033e 0x15c04b88db09ee) (w 0x1aa42f4851d19d2 0x27404c85670a72 0x23cc2ec890f1122 0x25c27688ce812f)) (q (w 0x159c28e8ce911e6 0x1aa42f4809d0132 0x23ba04bc9031122 0x33a404b84df0736) (w 0x27404c85670a3a 0x176448789031122 0x67e149838e812f 0x13de1a582cd11cd))) (q (q (w 0x8ec0f080ad0589 0xdac16c82dd0402 0x30a40f284f70936 0x1ec02c8d710c5e) (w 0x12bc1d98b3300ae 0x209c5668a0d0fae 0x25c28e86811052 0x243c35485e919d2)) (q (w 0x27404c85670bb2 0x17c47740599122 0x164356405f9052 0x1c1401d812c80b3) (w 0x8940ec86eb02ea 0x125c15c805d073e 0x236c07880c9162a 0x23442a88ef09da))))) (q (q (q (q (w 0x20a45688a83112e 0x2b3458988311592 0xcac35485e91052 0x33a43eb84b10d5a) (w 0x27404c85670a3a 0x25e2ec890f0cfe 0x1c3428c83950861 0x215405d80c5094e)) (q (w 0xad43f488f3011a 0x242c3e188430826 0x76c2e285f50dde 0x225c42a858503a6) (w 0x343c3eb8cd50bd2 0x20bc5668ad10aea 0x236c47786811052 0x23cc27184df0906))) (q (q (w 0x14746748a01012e 0x13f448986a90bd2 0x12ac2aa86ad0656 0x159c02c807d00f2) (w 0x1764487809d0132 0x2b638588e2812f 0x1643568913012e 0x1ec03c807d0136)) (q (w 0x244c04e80990ace 0x17a45b7405980b2 0x2d7416340978cf6 0x17c33d409b91c6) (w 0x32404d405f921e 0xd64522409b8176 0x22e0458cae818b 0x237c06288e705da)))) (q (q (q (w 0x12541d3839f0266 0x21540e5809b092e 0x20845418897011a 0x209c3eb8a0d105e) (w 0x20a456688311592 0x13b446d83d90cf6 0x1f42f486a700be 0x242c489807900f6)) (q (w 0x1b840d1851d0ac6 0x243c04c809d0daa 0x17a459d80590dbe 0x3c602c86df121e) (w 0x26c5a8808b0929 0x23442a85750396 0x2b345418827112e 0x236c247867b1052))) (q (q (w 0x17a4353805f09da 0x158c03c807b00fa 0x1b5437081a30a3a 0x1b7c4878099013a) (w 0x236a02fc0f100b2 0xcfc657832b19fe 0x17c358869d11d6 0x1ec03c86d51226)) (q (w 0x16436f890f00fa 0x47435d848c8117 0x17c358832b0116 0x20a454185270a52) (w 0x242c33d88330df2 0x1b5437081a31226 0x17e02c86df121e 0x129c65a8b5d0ced)))))))) (q (w 0x2a7426f8483075a 0x23ec02f88f309c6 0x1e403e805b0a42 0x158c489805700f6) (w 0x1b5437081a30a3a 0x27402c86df121e 0x578132 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18790686725),(3,14942159955973048942596),(4,9445854482457324724368),(5,927837191354343568),(6,16107323504),(7,382846104058011673),(12,1153058409308496073),(13,963855542610223250),(14,140203706294462),(15,10330568524683647590420),(16,1196039),(21,1196169),(22,1237138),(23,1368210),(24,1630354),(27,145138219417609),(28,145140366901257),(29,145140367032329),(31,92369178460297),(32,109961364504713),(33,13423149193),(42,15089778950057228369924),(43,15100682327),(44,17181712529),(46,169328347734036),(48,1062978720179380399),(52,112161730035856),(59,14942214005766452543494),(63,1302674),(64,1433746),(65,1695890),(75,130300248760393),(82,1878015339741216787),(86,103913580650548),(88,1835195),(89,1004420378809008279),(91,128658296758419),(95,140203907727550),(98,1396185709312139289),(99,66524010586132),(102,10182836931263069331474),(103,10182981046451145187346),(114,810733705035423890),(115,954848893111279762),(116,954862087519248530),(117,614085967338297851005363200147),(128,10256632915856673923090),(129,10256777031044749778962),(132,66528037658660),(139,819742003801809042),(140,963857191877664914),(141,534854781291855223646099546248),(144,1540281106178498585),(167,123875410563966681466545386598760192196612),(185,175926021586973),(207,1441214007192395808),(209,77682855937216984285913182),(219,1297054836638056472),(222,88521290514584),(223,123156108132508),(224,123156108132504),(225,9445881502952087322776),(228,3481959),(232,8670825501388973662362),(234,70729097265498520043225242),(235,188022327468054),(238,10773132750418941878306),(240,11544101029),(241,12080996517),(244,69521425950599287018160278),(251,10846928735012546469922),(252,10847144907794660253730),(253,3088681),(258,100067236446375),(259,126455515512999),(260,126456052433063),(263,77380144862470413355827360),(264,8892389116999288537254),(272,614090803816416128958354473145),(274,1724175668055445663579429754945540),(290,1342130966160039973),(297,16107577515),(308,17114693857),(309,1333126515751460872),(310,175925887361063),(313,1196037),(330,11216124826914795126824),(332,77380661380308926557708457),(333,97318457409704),(334,131953275027628),(335,131953275011240),(342,14093884491595019575358),(349,1387155418434150425),(350,14295654546),(362,1441211808303513645),(363,20669964333),(365,1720444884026581023),(367,140203907621071),(368,195717969240100),(382,140203907670206),(385,1144045709810909342),(391,1513270503128268872),(394,4464621031426389368905),(395,1067464723593920656),(397,2941239),(399,999919527893885075),(409,1387141124380139545),(413,918838240383246480),(431,66527836299302),(432,14093884491595489140783),(433,1396185707164459033),(443,139650796044470),(444,1121514519010992287),(448,3800421132487614603289),(449,195728975101988),(453,15704670335),(457,130307899957394),(459,169328347815956),(460,7932955736241568268447),(461,544992186069606473),(464,9408897926320587399322),(468,11953868503918762827842),(470,13691846853),(471,14228717765),(472,14228750533),(474,1067482316988178576),(477,64079857656643871470452887),(483,12027664488512367419458),(484,12027736546106405347394),(486,1017893788658311279),(489,117661570236615),(490,126457663258823),(491,126458200178887),(494,84627500917452312196333588),(503,15089787958356128956422),(513,70126220946838673564442820),(518,1860034479021023257),(519,1148554810352320734),(520,12483444827),(529,1148547113099509926),(553,102266259726501),(554,169330495365149),(561,66196437103191451556372634),(563,544996034964021289),(565,1513254010252525640),(566,1387141674136035363),(568,130307899752592),(571,140204444623063),(572,1080978823360118984),(573,132507057225872),(574,1080987069898670280),(575,1080987069898653896),(588,892989),(592,12550840429),(594,13578199816264370020399),(603,93700237486225270851952681),(605,66527701671977),(642,594280738954618922648581144628),(658,851282594758877330),(684,589330491430527478378198810768),(692,162730741145638),(700,130857387704466),(703,13221437548),(712,235235811468354868127023104006),(713,4169450583507002105897),(719,65592084932391524614971538),(739,131954080358574),(740,999919526484598963),(741,8080520683831013228691),(743,66528037658692),(749,2089303614319446410256819423412228),(750,71032767724088456044175514),(758,229251731496980),(766,118761685926034),(778,2941049),(805,1144037465621446802),(812,927837191958413456),(813,1144036913717919918),(817,69823399079008524513296528),(821,1153043565096091792),(822,119860995194939),(850,1769983929903431738),(853,1441184320042999840),(857,16175161569),(883,8634062630277011308698),(885,14499438098204019703812),(886,17114800364),(887,14647012050793696116740),(888,14794631044877875544068),(889,175924880646176),(890,3187039),(891,633900564601836295472771432592),(892,3547457),(893,112162871091344),(894,1544782504903761945),(895,128658297209010),(896,207264250781718),(897,1540300897656692758),(899,3252489),(900,842272648067317908),(902,14610163604140780027908),(903,14794640053176776130566),(904,14942204997467551956996),(905,1860000941231734803),(906,14351918195407746891782),(907,1441214010615504958),(908,14610172612439680614406),(909,15975263202939601338387),(910,1837537924313989178),(911,112712626946228),(912,1751969531393949754),(913,3514711),(914,463918595072901142),(915,3219733),(916,3252501),(917,3186967),(919,3252503),(920,1540282755446136863),(921,2029312998639262662664),(922,1153029819187290256),(923,3449113),(924,1736709),(925,59379332751380),(926,3416379),(927,3186971),(932,8781695141206178521257),(934,8523409194030192017609),(936,3219749),(937,3252517),(939,3186983),(941,3252519),(943,3350823),(944,1400642026651025416),(946,3449129),(947,1612349146651091017),(948,4058770141606545268804),(949,3547433),(950,3186987),(954,18776927656592718544963001768453652484),(956,15905792068),(957,3449141),(960,3547445),(961,1153051812506804368),(963,3449143),(966,3547447),(967,3383611),(968,3416411),(969,11695578040494670872580),(971,1196049),(972,8597038522895112151190),(976,17114734828),(977,8633886936558853742644),(980,1540278906014588953),(982,3187015),(983,12545173125540526399508),(984,3252551),(985,3318087),(988,851279295821291666),(990,1333127614860394504),(992,3285329),(996,126456656363687),(998,14630928474),(1000,927837191354384408),(1003,3383639),(1004,66526762426390),(1006,3449175),(1008,12483444794),(1010,11275485224),(1011,15436234854),(1015,2924855),(1016,120410819125402),(1018,12080791604),(1020,170428262178854),(1021,3449189),(1022,1540282755446349903),(1025,140754603065407),(1027,3449191),(1028,23891640325),(1031,17181548747),(1033,3187055),(1035,13422968904),(1036,13540261456164526620678),(1040,3481969),(1041,15704670314),(1042,17046847614),(1045,16175169761),(1046,8744815157261377036442),(1050,16644194424),(1051,12215009334),(1052,14228275284),(1053,14362493014),(1054,4169428064409286533161),(1055,11806425146921314607145),(1057,1860056470931497033),(1061,1148554810352296158),(1062,71032472549158379721228440),(1063,69823399142073763710042258),(1064,828761849185239188),(1065,8120729636),(1067,927841590474686518),(1068,1441185969645920293),(1070,8781695141208057569449),(1071,1121523864993988761),(1072,9445818456959444754633),(1074,140753663123600),(1075,93700532715274969096372279),(1076,136903627808964),(1078,120410952949907),(1080,544997684701659177),(1082,1121523315305259177),(1084,102816552476726),(1086,959367887847751827),(1088,8486331036855090610326),(1090,104466155479210),(1092,1153058409979240617),(1094,59377587757097),(1098,972894631594729625),(1100,981897980142665855),(1101,1612349146651091023),(1103,923340188796805266),(1105,7932955736791659724947),(1107,8043600154838470156311),(1109,14647174204573161676866),(1111,1148548761762881719),(1115,9482711950605160300746),(1119,129754922836123),(1121,123159128162462),(1123,76775645059171102991573206),(1125,1004404981955256466),(1131,1441321209710420013),(1149,981897980142665818),(1164,999919527893917855),(1265,7969961829224420925593),(1266,66524480446484),(1267,65288746528717261354745992),(1268,1835099),(1269,14462598659850004201478),(1271,2089281327771555914135819929124868),(1272,1148547112294301903),(1273,1860043277261791305),(1274,2924665),(1275,227056533954630),(1276,24764055620),(1277,188029843783767),(1278,1835154),(1279,1076469725167599760),(1280,3375225),(1281,1531270607113986073),(1282,1540282755446136857),(1283,66526762426438),(1284,140204444598462),(1285,140204444598494),(1286,3383607),(1287,3088695),(1288,66524614680614),(1289,1582216129875072045039775274549252),(1290,986403780672577683),(1292,14351864145614343290884),(1293,1612350796187099174),(1294,13208904707843220660262),(1295,846776247693647893),(1296,14499483139698522718212),(1297,195720653922372),(1298,140203907727582),(1299,170428262178838),(1300,1153058409375244457),(1302,9408915964909761839248),(1303,1540354232225087558),(1304,140203907596495),(1307,23892369444),(1308,1531274456545533971),(1309,129208120131762),(1310,9445854482457324634256),(1311,1396172513494884393),(1312,3481957),(1313,186923151433801),(1314,1396163717401862169),(1315,140750307680411),(1316,1121518367436087446),(1317,633902372935392136912942972964),(1318,1616818657256849444),(1319,4169459613245909671977),(1320,1148554809278136473),(1321,195718774595620),(1323,2941237),(1325,1121496924677259414),(1328,968391031363518614),(1329,1540287703517159503),(1330,1612476689999913039),(1331,2433145),(1332,544975691784421384),(1333,3514697),(1335,1040449725718405270),(1336,20671004677),(1337,1612349146651025481),(1338,9408825884121859932310),(1339,3088753),(1340,66527836299334),(1341,3383679),(1342,3137913),(1344,1121523865061073065),(1345,3416405),(1346,2793781),(1349,3514709),(1350,824258248953872534),(1353,131957302050973),(1355,8523251547150365376681),(1356,66526628192324),(1358,122060489269402),(1359,1044962122310926447),(1360,2547833),(1361,8080642293666678038678),(1362,1148541614467752086),(1363,927846537807249552),(1364,22817710085),(1365,1153058408234655928),(1367,1153061708514517182),(1368,1058466323385409690),(1369,3481897),(1370,1121500773102297238),(1371,56826586140753354088908871572736049156),(1372,1153058408301502617),(1373,104466155479194),(1374,2629753),(1375,3088705),(1376,3449209),(1377,972894631594926281),(1378,8523395679932774949014),(1379,1153058409979510985),(1380,3514649),(1381,3088665),(1382,3416421),(1383,1013430327178879126),(1384,3416373),(1385,2629941),(1386,1153058408301519029),(1387,196825936937063),(1388,1153058409979633880),(1390,1153061707843354831),(1391,1153061707843297487),(1392,8781695141208057634985),(1393,1612358493171146790),(1394,1612358493171146822),(1395,13208440776058034905161),(1396,2916357),(1398,66527366266918),(1399,8080529691030267969683),(1401,1058472920119468213),(1402,3481929),(1403,66526158290964),(1404,8781695141208057831625),(1406,77380144830941916288123055),(1407,136903760986184),(1408,124259512541362),(1409,70126220762173494508462216),(1410,14228742341),(1412,1387155418501259289),(1413,140754602934383),(1414,1540287703718486089),(1415,59379332710420),(1416,8121057348),(1417,195720318197833),(1418,1531274456545533977),(1422,14315015698961427202052),(1423,1933373),(1424,8523251546600273944726),(1425,1603343596932210761),(1428,169328750534692),(1430,12101964876264102830088),(1431,1396163717200535577),(1434,27985281060),(1436,170430141227039),(1437,8121057316),(1438,17181401269),(1439,1261037034668236822),(1440,1121528813870391512),(1442,16712081644),(1445,1657386792662171689),(1447,1148550411768807614),(1449,8080624266071344644251),(1450,186922681573396),(1451,131954214576300),(1452,195720318197837),(1453,66526158331940),(1455,28412966877251568434323481),(1456,1612345296145539113),(1460,136903627808916),(1461,382843355748802585),(1462,414377898989232148),(1464,544997684500144201),(1465,66526628192276),(1467,1333127614860410888),(1471,3468379737511575207961),(1472,1612349146650828835),(1473,1071986469458731210),(1474,544986138151395353),(1475,382846104527872041),(1476,1612349146650828841),(1477,1387155418031357977),(1478,23892697156),(1479,128657491050555),(1480,1153058408234393753),(1482,972894631594459205),(1484,140754602025023),(1485,17180762173),(1486,1612350796187099206),(1487,169328817643561),(1488,71637488735172821102510234),(1489,1603343596931948585),(1490,23892369516),(1492,1040453574143418569),(1493,23892369573),(1495,495452590168531014),(1496,495452590168531017),(1497,544996034964283465),(1498,51509674140279809521464314398301536260),(1499,17181802557),(1500,572008835561480217),(1502,999917878962200774),(1504,1148548761561784510),(1507,2941271),(1508,140203907670238),(1509,1477227412391010374),(1510,1153061708111864030),(1511,837767947586076827),(1514,71032767638504118662086810),(1515,120410819035284),(1516,124258908332215),(1517,1657386792527724585),(1518,195720653414436),(1519,197368646131782),(1520,9408681751339450286230),(1521,1582161660512826952449269436645382),(1524,1085497815008977040),(1525,128657088274516),(1527,59377654865961),(1528,8634076146023695745178),(1529,1153061706769293471),(1530,1121515067961442473),(1531,8191322758108935610527),(1533,9150512897751291920504),(1535,9445854480257496055977),(1536,1153061708312830127),(1537,1153061708514156719),(1540,70729171056983362579579052),(1542,1153058407294771353),(1543,1053958868621434964),(1544,170427993694255),(1545,8302021240249378291910),(1546,1540300897656692806),(1547,170431751839791),(1548,11437481281888174194743),(1549,1153061707440644286),(1550,8302034751047790223515),(1551,8670825501939333480621),(1552,128657088569428),(1553,8228103644170304241823),(1554,65289410679062857581273236),(1555,999919528296767686),(1556,1071985919434211494),(1557,1062978720179642575),(1559,8781690634858913194150),(1560,1058467972921311439),(1561,66524614721568),(1562,8523251548799699968169),(1563,128656686538949),(1564,12081004709),(1565,13208377722364716834889),(1566,8560293671679284551816),(1567,8781713157803979694253),(1568,14631256191),(1569,169328750534697),(1570,17181548741),(1571,139652607492155),(1572,17047437371),(1575,10219838514597906743300),(1576,1153058408301519001),(1577,1153058408100192409),(1578,1022421581367271574),(1579,1441214007326769193),(1580,1657386792661942313),(1581,7932955736791659724953),(1583,17115392637100354808231985657279463428),(1584,8191327264458147291289),(1585,4665206772184756009858194104090628),(1586,1153058409375523029),(1587,277331515939561721611654660100),(1588,1085496718383702214),(1589,15906439365),(1590,128657827389637),(1591,1603340845535633449),(1592,66524480446505),(1596,1387155418434150429),(1597,1153058409308414153),(1598,1603340846676647972),(1599,544986138151395347),(1600,1333126515751460900),(1601,162730472669201),(1603,8523364151435908554902),(1604,1144014369366466619),(1605,66524413337641),(1606,983013855503596981728575774744),(1608,17047486523),(1609,31057935743269785079670584613980085083178251894788),(1610,1477227411921223688),(1611,2097213),(1612,10330559504839807803400),(1613,8855491096657959706676),(1614,8855473082259450224692),(1615,14124629654013445671652665942165471236),(1616,139650056806452),(1617,1540292101764997199),(1620,1540282755445858323),(1621,7600842277073078845480),(1622,1261042532360593416),(1623,927840490963058740),(1624,1540282755446333513),(1625,544992183921860649),(1626,98966449619093),(1627,1333094629511577608),(1628,162731278016519),(1629,8781690634857772146863),(1630,193132549993065123368197554182),(1631,120410617757855),(1632,8080619771269286658197),(1634,124259512279187),(1635,1531274456545533981),(1636,128106796474565),(1637,11806425148020826218537),(1638,1544778657552711748),(1639,986403780873986202),(1640,120411020501140),(1641,118211795820740),(1642,1540282755446284355),(1643,9777116656828877504516),(1645,7859258839086237180056),(1646,13624737989),(1647,1531273906789916740),(1648,13134590733973505613865),(1649,200569863221943472370722406404),(1650,22951944199),(1651,123709488275604),(1654,162731278016529),(1656,202317723713553),(1657,9445746397715736297553),(1658,1747441190875791432),(1659,1067457028019355804),(1661,1441214007326769199),(1662,10330559516384411435016),(1663,544982288182976537),(1664,16175079612),(1665,810733705035440277),(1666,180333329285137),(1667,118761551708229),(1668,69521462848593783112138902),(1670,8892389116999288766630),(1671,1387141674135920659),(1672,9187518980837935972488),(1674,170427993677846),(1675,1121523315305283753),(1676,819740354534367378),(1677,1148544913002586302),(1679,1835066),(1680,9408686257138436554922),(1681,9445746394416664510616),(1683,1607847196761096233),(1684,544997684701659216),(1685,855786745484386458),(1686,1144006672784990245),(1687,8744603470484557111450),(1688,9445818456959042003104),(1689,12618036865012607672345),(1690,72846340934460285912662152),(1693,139653681234011),(1695,17115575191167699038926681480905146372),(1698,195720317935661),(1699,8302003222551192854681),(1701,66526292525078),(1702,11363613230904304377892),(1705,1531399800871174173),(1706,186922681638989),(1712,140203706294494),(1713,71939609680754869359984808),(1714,1531283802394566724),(1715,1724175665335251888982071854546948),(1720,1153061708111863998),(1726,23892295748),(1728,1333127614860410916),(1729,1153058408301404313),(1730,1153058408234295449),(1733,23892852804),(1736,170432825581606),(1740,140203907596478),(1743,17114603708),(1745,195728975241289),(1748,1148554809278374072)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2105252 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac41958cff0159 0x23bc26588f31b46 0x1a044148acd09a6 0x15c47b84d711b6) (w 0x2740d1851d0ac6 0x243c36a89130132 0x15e02c86e10dbe 0x166221844d0c99)) (q (w 0xc7a02dc0350f79 0x1134651405f8916 0x3d429484b080f3 0xfbc3f9852c80f7) (w 0x22e52d837c80fb 0x1aa2046c28d0ee9 0x122433b40998bea 0x20343c68d908137))) (q (q (w 0x2c7204ec1ef0b06 0x15c47f40ad8be2 0x3c60ec885280af 0x19da07ac3a71531) (w 0x1d8416841338542 0xae60e58b3a8347 0xb662d686d10d1d 0x15d216ec8190c35)) (q (w 0x1b44348431f838a 0x10c63c582d08827 0x29d2246c2a30ced 0x384163449b890e) (w 0x146627384a289ef 0xce2296cad70809 0xcfc35843398f26 0x17660f28a9e8b0b)))) (q (q (q (w 0x17ce12682490425 0x190e5b480a71491 0xeee15083bb1101 0xa8408682ef05cd) (w 0x1ba602b8aa68cd3 0x1c2e02b800b0af1 0x1c2a00dc0af0035 0x2c3f3476195f2)) (q (w 0x15b4411477580ae 0x1e960578d188f27 0x8ea3d3c45707a9 0xa9c69047bb84f6) (w 0x1f0e4418c628f7b 0x317a3e2c6031761 0xa469f47d3804e 0x89600a82248fd3))) (q (q (w 0xbaa3f9c2a91145 0x2c42b802f005a 0x19623ffc0570a9a 0x454261465980ae) (w 0x206614186589023 0xec2420c1ab13fd 0x1026204840b086e 0x1b22205c2850c79)) (q (w 0x18d436348558c6e 0x215244bc54b1123 0x2b4c665485586e2 0x8c42f348a39886) (w 0x22ee01e81429167 0x2552467c1fd05c5 0xb23d1c9590f46 0x1b1a469c0570016))))) (q (q (q (q (w 0x210602b86cb1082 0xdd246dc0af02cd 0x76449948df8356 0x239e1d2876891c7) (w 0x12fa475c69d1291 0x11e42b048ef89aa 0x23de07b891691e7 0x1b1a47fc69912ad)) (q (w 0x129438a49038c56 0x7cc0ee44a5963a 0xdc4657490783de 0x29945da490b86e6) (w 0x244e3518948921f 0xc9a4f6c69f12ad 0x1a6c4ae4a1782ba 0x24660d789189457))) (q (q (w 0x2572519c1830379 0x69446d4a358d32 0x159c269847891b7 0x18ec3674a558aca) (w 0x297615587f494b3 0x143252fc11305d5 0x15c20b806902ae 0x29b622b841a82af)) (q (w 0xef461d8bc70969 0x15c3c186a894eb 0x260c35189be94ff 0x2a2613e823a950f) (w 0x2994547c34d1769 0x2a2654485e29523 0x2a5602b800b0fc1 0x17942ef827f0475)))) (q (q (q (w 0x26d4522892a9537 0xe4a54fc68112e2 0x1af2553c0570016 0x137c1d64aad86b2) (w 0x12ca569c4a3094e 0xdfc1594ad7999a 0x1dac3c082cd0426 0x15dc3fb8801141a)) (q (w 0x308a3fbc1ef03b2 0x9fc3674adb835e 0x45a575c36d0642 0x121c2854af1814e) (w 0x195c1074af988b6 0x1a420b850e841f 0x15c1a183410626 0x132426d811695f7))) (q (q (w 0x11c42f04b07897e 0xdc46554b1780ae 0x1b243638adf035e 0x15c19d4b1980ae) (w 0x131c24481168677 0x1b1c1b789ff097e 0x45e02b85391836 0x2c6e5ce831b059d)) (q (w 0xbaa592c35913bd 0x2fea593c6c91032 0x2cae02b85470a92 0x5a2598c2f318b5) (w 0x2bac13f83290302 0x1b3c25f845f11a6 0x14e42658113022a 0x2bae24082a7154a)))))) (q (q (q (q (q (w 0x178a599c25f1871 0xc42d14b378bea 0x2d0e02b86590016 0x76c2ba82510565) (w 0xed602b83b4968f 0x1a2238c05708e1 0x15c4ff406980ae 0x10602b804093ff)) (q (w 0xc5a01fc057007d 0x15c516431780ae 0x11ee02b847a945b 0x15625a4c05717d1) (w 0x15c005455980ae 0x198e02b86628017 0x19aa51ec0571479 0x15c37b466b80ae))) (q (q (w 0x1bee02b86fa8def 0x2239ac0570e69 0x15c432400980ae 0x15e02b878290cb) (w 0x2a28cc0d50a31 0x255a3c1c6210c46 0x93442c4a35946a 0x94612882d490b3)) (q (w 0x219216ac6e110c9 0x121441d4b4d8da6 0xd040344b518902 0x38c1634b5d8686) (w 0x18ec3644b638cea 0x2d9e0d8838896cb 0x1aa45b7c5fb0df5 0x1a7c4bd4b758d5a)))) (q (q (q (w 0x1b5460d4b798d42 0x2df61a08c1e96f7 0x1f9a5c9c4cf1779 0x105c0344b978916) (w 0x2a745d3c50b02ba 0x2e9c2864bad8906 0x2ec610082e6974f 0x300c364862b11a5)) (q (w 0x2efe11d85e29777 0x234a0abc53502ad 0xb8a5e1c6390c76 0x128a5e2c20306e2) (w 0x16c42d14bc789c6 0x1a14565812897a3 0x11e42b14acb806a 0x233a5e9c0650306))) (q (q (w 0xa72467c2a105da 0x2f96116822b04b6 0x1c2c2c686710991 0xbb45d84be79686) (w 0x2c41d4be98542 0xf4400580309077 0xa841768a9697db 0x1324244807e97f3)) (q (w 0x2fee2a681150b32 0x234a3a9c7530e19 0x13225fec6330c62 0x3262602c1130912) (w 0xa3c10c4c07836a 0x2c412428f90b2 0x307e089802c9817 0xb21ccc3730731))))) (q (q (q (q (w 0x2a611c2eb14be 0x2f0a616cc050a96 0x43c1754bc3822a 0x1534616410f86e6) (w 0x14f46b04c2d980a 0x31362ab849e9897 0xbaa62ec1fd05d1 0x18b405f4c5f83fa)) (q (w 0x3455e8cca98c7 0x242c54a800b0fca 0xd2c1b5837106e6 0x2f9a55ecadf0d96) (w 0xdcc3608083005a 0xbc1754be786e2 0xc42648c738cea 0x2f9e5f386cf1786))) (q (q (w 0xaa4367859914bd 0xdcc5f64599980a 0x1666602859906e2 0x2f9c36386251579) (w 0x2b345d145998b32 0x3441186851052 0x18943178caf0fca 0x16642a5854d0c76)) (q (w 0x242c6458a94957b 0x1b2458c836b06e2 0x16642a5854d157a 0x2c1b88b269217) (w 0x153448581130552 0x297a485c5990a96 0x297e154800b0406 0x169255ec2031845)))) (q (q (q (w 0x80c55e86730062 0x297e2a6854b14be 0x297c3ff86730e15 0x152c48586c30d7e) (w 0x349a2ccc5990a9a 0xc223ffcba30bd6 0x1b4c5ba490b820a 0x2c66016849a957b)) (q (w 0x53a5d1c3cf17a1 0x1e541b2414d829a 0xf4408588d2829f 0xb221b2c4bf0986) (w 0x134444a42c983be 0x19cc162479596a2 0x2f9e31786ce97a3 0x2fb625380bb13c9))) (q (q (w 0x120c3f88c370a21 0x1c261518708980b 0x302a611c4370ad5 0xdf263ac53b0a6e) (w 0xcec50b4c778502 0x20e467f87d08677 0x27be4f782cc942f 0x182430287930fcd)) (q (w 0xd0c03443cd879a 0x322e18986b0990b 0x2a7e3c28829153d 0x1ac2647cc8b0a1d) (w 0x288c4d84c9996ba 0xbe40734ca39366 0x1442652c2c1058e 0x1b943544ca79916))))))) (q (q (q (q (q (q (w 0x276c3e289d49957 0x273a3e2c99913be 0x33364ea8cc38d32 0x25123e2c7c5136d) (w 0x33664ae89e101e2 0x143a674c69913b1 0x2c344d84ceb8a8e 0x5140c180e899df)) (q (w 0x30ec4a541838286 0x30ee4aa894f12ae 0x59a67cc3f90945 0x69c2874d0b82fe) (w 0x1b0c3544d13835e 0x178268ec50f1a33 0x246a690c28504fa 0x34964c2897719fe))) (q (q (w 0x349e648867d1309 0x277a69bc69913ad 0x329a69cc9db0b9e 0x34e44f04d3d8ce2) (w 0x25c45dc892a9a7f 0x69c54e4bb9936a 0x12e41e94d41835e 0x29d607b8a748973)) (q (w 0x154a6a1cc8b1809 0x122c0404d49898a 0x342e0548d0a9a9f 0x288e4ed8a2313bd) (w 0x35464c386a113b5 0x354434e86991301 0x355e0c088da9aa3 0x353c2858d191aa1)))) (q (q (q (w 0x227c1d84d59960a 0x122c041489f8016 0x35762a3850b1ab7 0x344c6ae889f1a39) (w 0x34766ac8d51160a 0x34745828d4f194d 0x3566005838a994f 0x192a6afc5af1ac5)) (q (w 0x358e28881650bfa 0x358c243848b0c95 0x358e58283af07f2 0x33be4c98cef139d) (w 0x1aa436186e11ac5 0x35a668e8b05191e 0x1b942988d591a7d 0x323c35486c31a26))) (q (q (w 0x2c1465383951ad2 0x1b7c6b14ca79a3a 0x323c35486c3194e 0xb0a647cb051a3a) (w 0x173c4c14ca785f2 0x46268ec981130a 0x238c4a44d3f815e 0xb1615082c491c7)) (q (w 0x337428586c31aa1 0x1aa46858cd107f2 0x323c6a08483180a 0x35a60418c369ac7) (w 0x323e6478d431ac5 0x246a6a1c08906e9 0x26926b1c979140a 0x26244d0891f14ea))))) (q (q (q (q (w 0x29d64d1899b12c6 0x24da000c00110b5 0x257225bc965096e 0x1a744f0485b9936) (w 0x18fc3854937930a 0x12fc26e87a49937 0x122c50a4d6b8992 0x35b60058459142b)) (q (w 0x35a602f8d690a15 0x2a221c5c38b1049 0x2a6a61fc285187e 0xec43388d6f80ce) (w 0x35ce582889f0a22 0x11841d880671511 0x30fc6b98d5b0a16 0x25726bacb051a26))) (q (q (w 0xad44a44d7793ca 0x19f44148ad10d3a 0xcac6bcc9371aee 0x128c06d80bb0d62) (w 0x1b7c6914d7b8906 0x298468c85531af6 0x342c05380d9153a 0xfb41fb85190946)) (q (w 0x30fc66e808107f2 0x35d46a084830112 0x342c67c4d19991e 0x120c285850d19ba) (w 0x2a5434e8c0a99f3 0x33e4361837a9af7 0x35d46a08d190d52 0x30c40054d19991e)))) (q (q (q (w 0xc742884c318916 0xc762ef85e30ce2 0x34f42f283110d61 0xc4668c8c8f160a) (w 0xd0c1898ccf00d1 0xc4424186b10682 0xaa404143119a32 0x246c2068826991f)) (q (w 0x3244693897912be 0x346617782c4999f 0x2562693c2850d8d 0xbb41624c3b9876) (w 0x350634e89a89a7b 0x309a6bac1ab11a5 0xaac2fe4c278a86 0xeb26c3c6771aff))) (q (q (w 0x8dc2f24d898b6e 0xd9c15381d49b1b 0x274430989d683ab 0x182430289ce93a3) (w 0x21c61b49d193a2 0x59a6c7c50b19f2 0x33742854d938016 0x365e3f985fc9b2b)) (q (w 0x2c016865905d5 0x367634e89849b37 0x36862858d8f1609 0x368e33b858f05d5) (w 0xbb469e821d05d1 0x342a10ecda30b82 0x30146688da38352 0x369e01682e49b4b)))))) (q (q (q (q (q (w 0xbac17182ef0165 0x1e846a84dab8cea 0x25e4586897e9b5b 0x236c1754daf92ea) (w 0x35cc2f1851104f6 0xd346594db1960a 0x36d668582c69b67 0x143467c80a900fd)) (q (w 0x36e63dd82ea9b6f 0x33742e0861d1705 0x142c6d185108b83 0xb8c485802c9b77) (w 0x27442b490b85d6 0x36fe0b0807e9b7b 0x370626280a70bf9 0x352205fc61f017d))) (q (q (w 0x2efc46580af0112 0x19c2858511197e 0x35261d88b0500ca 0x333c6e1c35912bd) (w 0x81c1758cd91922 0x192c04281ad01aa 0x2c5c3398dc10aa6 0x61c1a4841904ae)) (q (w 0x334437d8dbb1b6e 0x19743708d490756 0x2fc1ca80990d62 0x16a41f683f90622) (w 0x22da2e0cdad0b82 0x19c42418099160a 0x20a439e830c916f 0x27844b9867b069a)))) (q (q (q (w 0x1a744be4ccf930e 0x178c1188ccf19b3 0x1c7c3c1821d0aae 0x2f3c66880990656) (w 0x1ac40a488cb015e 0x36542888dbb197e 0x16dc0328433075e 0x2fc45b85c11b12)) (q (w 0x128a05fc3111b5a 0x8766c78c051b46 0x16920efc1df0581 0x34fa2e0c63b03fe) (w 0x7f417182eb05e6 0x2c146b747839b36 0x1eea45bc56d0762 0x2ff42f085a5046a))) (q (q (w 0x12fc537854511a6 0x1c2a667c56d1856 0x1afc21185e104f6 0x15b46158d710a92) (w 0x6a46c94d3f97ce 0x177c28880650c66 0x15b466e83ad1b2a 0x1fa6a4c5b11856)) (q (w 0x36dc2514d6f8552 0x178c044823a9b1f 0x236c26288c70aa6 0x1940338511197e) (w 0x25fa463c3b1160a 0x1a744c14d9b8d3a 0x37166cd86091b5b 0x2c142b1819d19f1))))) (q (q (q (q (w 0x142c28683f907ee 0x17926e3c5331b2a 0x27626e4c5df04fe 0x163c33b4dcb8d42) (w 0x2f3c14f823f050e 0x19403385b10c76 0xa7e1d883af113e 0xbe4143822317a1)) (q (w 0x7fc033871f047e 0x364c1d685c30cee 0xfe427c86bf179e 0x1ac466886a90302) (w 0x30dc2888dbb053e 0x2fc18885470a86 0x2fc65541ff9b42 0x1a8449341ff83fe))) (q (q (w 0x144405b81668447 0x36941d88b0500ca 0x2fc0ff85bb07f2 0x14cc6a841ff9b42) (w 0x7fe6d081ff047f 0xfb46678d3f0aa5 0x35242e18cf907f2 0x2fc1888c2b116e)) (q (w 0xd34186429f83fe 0x1cf44b48d630b1f 0x19ec41387d71052 0xcac0df81411396) (w 0x178c6d886b10462 0x151c2a18d730c6e 0x236c28e88c70292 0x142c2888dbb179e)))) (q (q (q (w 0x227e1d88b0500ca 0x1fd2463c0a70059 0x23dc4a74bd193ca 0x28344b482b505a2) (w 0x794414882715a2 0x146400582870d0a 0x2b4454f48f797a2 0x20d428c834d056a)) (q (w 0x23dc4c2895b12e2 0x2c5c33988c70f32 0x150c35f825d04ae 0x61c37283490fe2) (w 0xcac37d80bb1a16 0xeac66886a919f2 0xff41f6889f0d62 0xa7c2dd85bd07f2))) (q (q (w 0xa7e0ff80bf0622 0x24b21f6cd6312bd 0x1a744db8973140a 0x1fc650087d707da) (w 0x5043f88bb913c1 0x14bc35487830aba 0x2f3c46d851d0a62 0x142c2888dbb0b7a)) (q (w 0x22dc03283f907fa 0xc441d883af160a 0x7fc14f8dc7017e 0x105c37d8d788fe3) (w 0x155c66880bb1b76 0x1ac43548cf90656 0x7fc14f8dc70fe2 0x33442a48db683ff)))))))) (q (q (q (q (q (q (q (w 0x32fc5828cdd07f2 0x3074286429f83fe 0x1aa414f86e50a6a 0x32fc66e83f907ee) (w 0x88a0ffc0bf03fe 0x1e641f68969140a 0x328c25880ed0282 0x20a44138acd0fae)) (q (w 0x2612111c5bd0cf6 0x369c08d429f9b96 0xa7c11180e7057e 0x1afc0df871f0af2) (w 0x19c405f8311072a 0x1ac435484870cea 0x14741d783fd07f2 0xec403281670a1e))) (q (q (w 0x7fc2418b050916 0x59c287823f1aa2 0x2c1424583b100ca 0x19c454d81ff0906) (w 0x120c1d88067160a 0x7fc245807f03fe 0x2bdc0bc8a98817f 0x88e1a6896e83ff)) (q (w 0x252211fc75303b9 0x32457b43ed9a4a 0x1fc650e89c68ea7 0x227e4b08b0d12d5) (w 0x25e44b2834d096d 0x1944125864c896f 0x24ec0cf89c88497 0x25f42c78968833f)))) (q (q (q (w 0x22de65480cc8b1f 0x25f446dc6a1138d 0x26bc502892491ef 0x14346ab84c6924b) (w 0xb024b2c52f090e 0x128a500c2a105da 0x6742b34a1d81be 0x2ee60c48068953f)) (q (w 0x2a7e29a8a9f0a1d 0x2f460d681a50a1d 0x261a551c4871545 0x2bc0164c1d9912) (w 0x196446982e89857 0x121c297850a9913 0x333e0f787f89947 0x19d42888cbf179d))) (q (q (w 0x24f46218954979f 0x349637680be927b 0x25b44e7883d127d 0x35260438d0a9a7f) (w 0x120c6dd8c05186e 0x358e10182e29aaf 0x128a6b9c6090139 0x25f26bcc4831b76)) (q (w 0x2a6c6a84da19922 0x36ec4284a9b8ce2 0x34941d785b91536 0x2f3c1a286a90d12) (w 0x1ac41a386fb0866 0x1bec2198d79017e 0x2fc35486870d62 0x35bc0d6888090a3))))) (q (q (q (q (w 0x257a54dcd970aa6 0x2f3e499897f0fee 0x116454d85051922 0x16e42d68dbb1b1e) (w 0xec41d6848319a2 0x1b7c19588510e3e 0x1ac434386890dba 0xe5405f8d250d52)) (q (w 0x372432040bf8622 0x143a428c0830bbe 0x2d2a54dc1630a6a 0x161405f4d258c06) (w 0x26c434c89b69adf 0x365e18c850e9b1f 0x25ba6d3c35912d5 0x1fc64d4b25964a))) (q (q (w 0x1ffa64dc0810106 0x343f288230c02 0x20d463887f49b63 0x1ac41958c718fca) (w 0xebc2458d6f0b62 0x173c4114db78906 0xe546e3c835001a 0x365a6e7c48b1b9b)) (q (w 0x177c2f288510d7e 0x2c1424586711b9e 0x1ac43548db70906 0x3c43f24851817e) (w 0x2c2078c8350fea 0x214605f885105aa 0x21426cbc5ad075d 0x1fdc4b946ed8dda)))) (q (q (q (w 0x25b26dbc94512ba 0x1a644ab893f0fee 0x33361728ccd1b6e 0x3a40df81470232) (w 0x3a45e88ccc81d3 0x1bb435486890dbe 0x121c33a8311072a 0x1945828d970916)) (q (w 0xebc2dc83fd07f2 0x120c1d88d6f10a2 0xbac3fb885681d3 0x20c03f8b970fca) (w 0x37243fa802f005a 0xebc58285b901d2 0x120c24588511b2e 0xc441ca86710cea))) (q (q (w 0x1a6441240e99ade 0x2c1450a8dc68233 0x16920dfc0bf072a 0x37321d8c45d08c2) (w 0x2fc0df8c0502ca 0x28541ca80f0837f 0x6fc2d485ab19ba 0x19da0dfc0bf1ade)) (q (w 0xd0435846ed8556 0x3a405f8ba70fef 0xe5437680f090a3 0xebc15e867681e3) (w 0x35bc37680f10b62 0x6fc2b680e9017e 0x6fe1ac896c81e3 0x35a46368a151b99)))))) (q (q (q (q (q (w 0x46405f80e90f42 0x35a46368a151046 0x21445cbc0e9017e 0x5941d08d6c90a3) (w 0x17925e8c5490556 0x365e2888ccd8632 0x365e6cb843316b9 0x2f56339850717a9)) (q (w 0x365c5ea8a1518e1 0x21440748d6f0656 0x1ac418880bf172e 0x178c32e86a898e3) (w 0x362421985110632 0x2e5c07486b118e2 0x1afc354465d817e 0xc642f1864118e3))) (q (q (w 0x285428880810106 0x19743588d9717aa 0x3a405f831110a2 0x249a074cb9701e2) (w 0x3c64b689b116be 0x1aa4188c6df0161 0x25c205fc0e9017e 0x17042e140e986b2)) (q (w 0x9ec13f85a48633 0x19762928db48b87 0x255c4d1800f124d 0x24a2428c993127e) (w 0x26944d9896f16be 0x260434c8986972f 0x36261a98c1c9adf 0x127c25380e109f1)))) (q (q (q (w 0x7a646981e89b2f 0x21e26dac7a70991 0x2c41a4879854e 0x159c1ff85649b6f) (w 0x129c2cf849e87ff 0xa0c320459f8906 0x172e15585ca9b8f 0x240a6e4c699138d)) (q (w 0x32cc3f24dcd8a8e 0x373e42b8775106a 0x27826b6cd6d00bd 0x175419340e981d2) (w 0x17565d3850f0cea 0x14326e8c1b51425 0x38c2534dd382b6 0x336c54e4dd58906))) (q (q (w 0x13241f884c29baf 0x416082802c9bb3 0x121c29784d30981 0x21c29a8bf08983) (w 0x35be34e8d6e9bb7 0x2f5a6eec69d12ed 0x184c4c04ddf81b6 0x139c65a461392fe)) (q (w 0xcdc1c44de197ae 0x379607684c69bc7 0x2fa6f3c25503c1 0x127a6f4c395171a) (w 0x10f26f5c48309be 0x9c2c34ded882e 0x8dc03445878052 0x37c621785729bdf))))) (q (q (q (q (w 0x347a6f9c0ed024d 0x37d63598d1f8d3a 0xc8c190815d1bdd 0x37de37d86b09bdf) (w 0x32166f78b7d1909 0x1f926fcc4410b01 0x24c1c64dfb8016 0xe410c4dfd8122)) (q (w 0x226e30b889a8073 0x37fe2a282390015 0xcee151833b00d1 0xf9a700c1850acd) (w 0x20c20e4037806e 0x381623681f69c07 0x112e22584451795 0xda703c32d070d))) (q (q (w 0xb546e440378e0a 0x120c24f47059bea 0x37d43828d509c13 0x37d62b786ec8e0b) (w 0x2d240c08c0517ad 0x1ab404c86a908f6 0x142c5a9850e9693 0x382e13e832296a7)) (q (w 0x19863308e0108f5 0x3806356865f0d61 0x383638282d51399 0x38346a886b31399) (w 0x139c44a47058e0a 0x38363f6851a912b 0x11cc6f64e0f80aa 0x29fc37d86a71c23)))) (q (q (q (w 0x11c405f8e138d62 0x14c429a8aa69c2b 0x321419d85d504fa 0xd1c03182a302ba) (w 0xe4a70bc0651bee 0x37dc1a382c701ae 0xa941c940d780ca 0xae40328df701ae)) (q (w 0x1946fb80d78bd2 0x386638285bb1c2a 0x329665281651741 0x2cec0e58d6f0546) (w 0x35be35885e91526 0x38646b7833f1aa1 0x37a26b7c7050b7a 0x16ec6b78deb13ea))) (q (q (w 0xcea6b7cd1f0e0a 0x367219dc15d105a 0x29fc3728e151c2e 0x33a46b787050b76) (w 0x116c320482d9ade 0x94c14b8b170bca 0x185457145e58bf2 0x35be23886b08c2b)) (q (w 0x26941d38e0f0929 0x5740c480bb01be 0x5b4445890909fa 0x15cc0ed8dad0376) (w 0x35bc35885e90aea 0x19f44148acd1506 0xcb44f24e1592b2 0xa9c1b38dee9c2f))))))) (q (q (q (q (q (q (w 0x46e0a2811b11a6 0x5163048de90a59 0x2ce42b9842b0f85 0xadc0ed82ad092a) (w 0x26846d389af06c2 0x28340a2896b12aa 0x2a0c56881c914f6 0x20a44178827159a)) (q (w 0x156c08d82f30cfa 0x14d405d80df0d5a 0x62428e852f0a62 0x13b401e815d0baa) (w 0x6ec031816d00ca 0x11940a2411b8bd2 0x2b3441081c90c9a 0x19ec3048829105e))) (q (q (w 0x13b42de803d0a5b 0x366c2adc7050b76 0x1ac42f4811b1b4f 0x16ec2de8e151ade) (w 0xb3a08dc82d0e0a 0x1b943564e1586b2 0x46e382811b1c33 0x386e7088b5d1b59)) (q (w 0x386c70ec3b51b59 0x387e20b8b5c9c37 0x386c3728e1d0d51 0x19f44148acd1bd2) (w 0x386e08d87050b76 0xf0c1ac85db059d 0x1a744bc895f1136 0xecc113896505e6)))) (q (q (q (w 0x33c45718ae503ca 0x20840e48a0d15d2 0x20a44178827159a 0x19ec304825d04be) (w 0x1a7470a895e84bb 0x97e33e8827141a 0x51c0a082f301da 0x9741a481bb030e)) (q (w 0x2fc7088b5d1b36 0x46c2de803d105a 0x1c142dd84ed1c36 0x17a41da8da6828f) (w 0x51e70d811b028e 0x336212ec7051956 0x46c0a3825d076a 0x3440408db68237))) (q (q (w 0x17540c485310a6a 0x17e46ce81bb02ba 0x46c70c86b108e2 0x2d746ce41478e0a) (w 0x176e05f8e1104bb 0x176e2ed83b51b39 0x1b946ce83b50d51 0x16ec08d81470bb6)) (q (w 0x156c69b411b8e0a 0x330c2f487050236 0x11520a3c11b0d62 0x51c6e445db95a2) (w 0x2d744c041478236 0x7240a2869d08e6 0x19fc414882f159a 0x34dc01e855b0bd6))))) (q (q (q (q (w 0x13b40a385bd0236 0x46c66187050b76 0x51e273849e828b 0x33a40a2811b1b91) (w 0x1a741f6411b8236 0x156e11b85ca828b 0x1ac41958b5d0289 0x32aa0a2ccab1bd6)) (q (w 0x46c05f81451c22 0x51638285bb105a 0x30824b2c699124d 0x1ac4195896519fe) (w 0x5146558deb11fe 0x20b438285bb017e 0x110467149658236 0x2b941d382471b4f))) (q (q (w 0x7242b9864f0c9a 0x20a44178acd1042 0x14b270dc67b1676 0x253426f8deb07fa) (w 0x218c47083d91c36 0xff64ac8c9d12a6 0x89402a8e0d1471 0x76c4d2852d874e)) (q (w 0x37a42ba85731bd6 0x19f44148acd1506 0x13f4484888b119a 0x76c2128da69c1b) (w 0x15cc678864d15ca 0x20840e48ae90aea 0x1824414882f159a 0x383470dc67b1b4f)))) (q (q (q (w 0x11c40b683fd07b2 0x16ec41689650bd2 0xed470c4e0d8e0a 0x1c144b28dad1c33) (w 0x5b41fe8e1b1c1a 0x20b44b285e908e2 0xff638285bb07b2 0x7dc1e383571769)) (q (w 0x1f1c3ab87ad0e2a 0x99c220846b0722 0x161c5728ae303a6 0x15d42b9864f0c9a) (w 0x2834022804b00a2 0x369c56688210392 0x82c414882f104e 0x23fc69b867b13a2))) (q (q (w 0x20b44b285e907fa 0x1c142de85bb07b2 0x15cc0ed852c8097 0x20a45418acd1676) (w 0x3643f343fd8cfa 0xff44d084df19a2 0x231448085e909fa 0x11c40b689551106)) (q (w 0x1a7470c897e8a5b 0x25942dd882d0a5a 0x12c661804b0e0a 0x384412e86b08097) (w 0x12c38285bb017e 0x14bc5d38d9c84bb 0xe5c707452d890e 0x3245418ad1162a)))))) (q (q (q (q (q (w 0x2c7444d871492cb 0x2b8c32782670522 0x1f6c402881d00f6 0x2c3c1d3860912ca) (w 0x223c27e89a70192 0x17a4495890d11a2 0x25964da847102da 0x137c66880d91069)) (q (w 0x11c42fc852d12ca 0x256c08d85bb04ba 0x274c38289dd105a 0x8942b9411b8096) (w 0xed4356425d8aea 0x5143728d9d0a5b 0x33a402587050236 0x384464c404b8096))) (q (q (w 0x11cc202411b817e 0x10d46dd8bd6828b 0x1aa419f86fb0876 0x6da416c4830d5a) (w 0x146c54c4965831e 0x17bc3f6c0550fda 0x35dc061825d044a 0xcb45948c79168e)) (q (w 0x244427e811b130e 0x37ac4d488d51126 0x19fc4148ad1159a 0x2fc7088df712ba) (w 0x35c238411b93be 0x16ec02589e10236 0xcb438e40d78e0a 0xe9c061805513ca)))) (q (q (q (w 0x15cc6f589a904ba 0x20a40ed8acd1bd2 0x35c4ae867f1676 0x46c2f4847102da) (w 0x24442dd84fd0b8a 0x1c144f088d51126 0x16146a840d78096 0x7dc59c83c68237)) (q (w 0x1f1c3ab87ad0e2a 0xa3438ec44108d6 0x724506864f173a 0x74c1d3839f1042) (w 0xd7c694882f104e 0x257433f8b3b0b9e 0x2fc6f589a90236 0x17ac46a891107b2))) (q (q (w 0x329208dc9db0c06 0xcfc1518b3b0396 0x2a4c4ef89db0bd6 0x173a5a3c9e11aa2) (w 0x27845a38deb072a 0x1c725a3c9db13be 0x193c5ce828d0722 0x109441081c9141a)) (q (w 0x34a4417882703a6 0x19fc59d85cf06be 0x180c08d8b4712ba 0x82c06b89db0bd6) (w 0x24442dd83d90b7a 0x1c144ef89e111aa 0x89206bc04b13aa 0x35c4e6411b8186))))) (q (q (q (q (w 0x7c42c1404b8096 0x7c62b8849681af 0x99c3274705856e 0x724410860d0b06) (w 0x1c76005883884cf 0xe7c4874b4786de 0x32962a186c6921f 0x172a661c7a10095)) (q (w 0x177633881650bba 0x1b1a674c6d30095 0x342c5eb461f8c3e 0x330e2fa8cc29aef) (w 0x15da6d3cdd91b69 0x369c2894dad8922 0x369e2a181ab034e 0x7a26f4c3710d91))) (q (q (w 0x37345a7862d1b4e 0x369e2438543194a 0x195636386550f41 0x205a6f5c04b19d2) (w 0x1dd4005883b0ece 0x36ba706c6010c5a 0x2dbc7004daf8d42 0x36bc6774b6f8f42)) (q (w 0x330c6d38deb0a3a 0x33a433d88270fae 0x18b46ba4cef8096 0x32946ec8dcd169e) (w 0x310c49f4d75890e 0x2dbc4be86a112ae 0x16dc33d882915a2 0x2dbe0258cc319de)))) (q (q (q (w 0x33a45b785330ca9 0x2c2c3b34b6f8096 0x150c6ba8da69617 0x373470686c69987) (w 0x20bc0e48b4f06de 0x33a46618b6f0cf6 0x7fc7074cef8096 0x37340058dce9aeb)) (q (w 0xd2c1b6836b06de 0x33bc2db804b169e 0x2c25a7cb6f19d2 0x2dbc5a78ce98a66) (w 0x2eec5934b4f8096 0x36da5b7c2a706d6 0x1b4c30f4bbb9b9a 0x261404c8dca8c3f))) (q (q (w 0x33be5a7804b0da6 0x1b2c1b6836f1775 0xdb46314bbb8da6 0x2d3c6778bbb1656) (w 0x35dc54e4b2b8096 0x2f5c0d38d0a969f 0x66403e4a9d953a 0x6740be8d929777)) (q (w 0x333c18d8b6082fb 0xc6e0328b52833b 0x309a677ccf9169d 0x55c2854c278796) (w 0x342e3a381b699f3 0x25d44bc83151301 0x18f218ac97f1306 0x33ba6bbc087010a))))))))) (q (q (q (q (q (q (q (q (w 0x369e241850d1b7e 0xdcc1b889f11185 0x25a26d7c04b0d9e 0x3b41a58dcb859e) (w 0x214a6e7cdd91782 0x25344a78947121e 0x37f45948955114a 0x266c5488962921f)) (q (w 0xe9c1ce89a1116a 0x1dcc14a85ef0ae6 0x8cc3b8876d0e22 0x27941868171038e) (w 0x37f4703832d0712 0x29c4487895310b2 0xd2c132850d0292 0x71c48c8374838f))) (q (q (w 0x72439e8acd0d9e 0x209c3eb8a0d105e 0x17144be88330df2 0x16ec6e7882915a2) (w 0x28340258da71656 0x56c1c941c7904e 0x142c20b8df708e2 0x82c6d781c70a1a)) (q (w 0xa561a68856838f 0x8ea0e3c1c70cf5 0x8ee35885e104ae 0x52428488b30619) (w 0x27940d880bb0312 0x254c338832d0712 0x20a441986f90e7a 0x10ac6f845098cf6)))) (q (q (q (w 0x8ee690823a8ee7 0x8ec23886a70a11 0x8ee1a5867112fa 0x14266fb84170bbd) (w 0x1b1c367823b0726 0x12c0e386710916 0x8ee6f08e08838f 0x1ac405a807f0a49)) (q (w 0x142c2eb85cd0cee 0x230a2ebc1c70a1a 0x18dc2eb848b00fe 0x71e02581c70c6a) (w 0x143c2ebc5cd04d1 0x358431a863702fa 0x16ec0e386d507fe 0x2a520becb2b0096))) (q (q (w 0x16f20e3ccaf1652 0x1b3a0becb2b02fa 0x21c6a148b386e2 0x2a4654986b0921f) (w 0x23da6a1c6a112f9 0x102c3654da782fa 0x143a6d7c50b08b6 0x1b546d74dcf88b6)) (q (w 0x373c2054daf9ac2 0x122c35686cb0a4a 0x1b546b08d771b5e 0x26c452289269b5f) (w 0x3766350893e9b9f 0x12c0be8daf1b4d 0x35844e5417d9656 0x46a595c17d0096))))) (q (q (q (q (w 0x369e24a811b8196 0x20d26f0c6a11309 0x18d46db850d02c2 0x5f4595804b0c6e) (w 0x2cae6df850c82c3 0x5f40b0848b1069 0x383a0b0c17d053e 0x120c335417d82f2)) (q (w 0x12fc3d3850a853f 0x124c0be84968cd7 0xcb45c3417d9506 0x19ae243866a970f) (w 0x27526dfc4ef18a1 0x2ec1624d9b9b36 0x2d4a6f5c1cb058b 0x194033841719f2))) (q (q (w 0x17c42f7817c99f3 0xe943b38769100a 0x26a41d2899882fb 0x120c270849e8ed3) (w 0x274430189da9be3 0x1b1c487840a9c0f 0x1b745ba4e118d96 0x24ec6b989689c33)) (q (w 0x17ac5a54e1b939a 0x2d4e6898b529c3b 0x336453f86df1399 0x35440b08a7f0dbe) (w 0x10e454f831a9c43 0x1ab435486fb086a 0x13c4628431b8dbe 0x263c0be89ac953f)))) (q (q (q (w 0x11e243fc87f11fa 0x143c2b3841907fe 0xd242ff8181030a 0x1aa433082630e3e) (w 0x38846d086df0d5a 0x113c2b343ff82c2 0x6040c28bf10a1e 0x1aa45498b52889f)) (q (w 0x102c22d86d10d96 0x282c70c8a7f16a7 0xffc0b086d10d96 0xffc368865498a3) (w 0x18d4461465582c2 0x38663658373050a 0x2d4a710c5eb12ad 0x1b4432a86cb1c32))) (q (q (w 0x38661ff81611416 0x143a52bca570565 0x1b4450586a90b9a 0x388e1ba81a70b9b) (w 0x38443658a0b050a 0xffc32a86d11c32 0x6042e6465582c2 0x98c33083491b5e)) (q (w 0x314432a86ad04d2 0x5860b083ff0da2 0x39a1ffc2ff0d29 0x144a073c0a902fe) (w 0x7a40d381ab1b6a 0x1a3a0f4c48709b2 0x243c36746558db2 0x314617f86908cc3)))))) (q (q (q (q (q (w 0x383a34bc2ff0d2d 0x18b40f44db58856 0x7a636386cb1b9a 0x23da70cc3a512e9) (w 0x1a844114e258c3e 0xdcc713c00b152a 0x68410787a09c53 0x373471483751c4a)) (q (w 0x1b4436582850c3e 0x1b44708820f9416 0x282c36582851c46 0x83c5a947a18da2) (w 0x83e36886cb1416 0x1ab400585250b99 0x1e841b9820f0c6a 0x282c36886cb050a))) (q (q (w 0x2622e6cd51041f 0x2d4e2e687a18dba 0x98c38f844f0691 0x113e18d86ad0d52) (w 0xd22708c4350bfd 0x384670886b10302 0x2732492c92512d5 0x11e2107ccd9041e)) (q (w 0x143c2b384eb0832 0x11c40c081850d1e 0xc6c35686a90e3e 0x2d4c2e6820f0dbe) (w 0x7d42c1418182c2 0xd6c30c86bc841f 0x173630589ea8637 0x1866306826d0b05)))) (q (q (q (w 0x272a06bc60d01ad 0x24c1c7496b8302 0x35c50c4b538122 0x35e5108b1d13d6) (w 0x2972059c4bd0165 0x14e463a44bd8546 0x12e622e84b894bb 0x362263ac5331ac1)) (q (w 0x80c3314cd98616 0x362624185108cc7 0x14623cac4ab0f29 0x2f4402f4519890a) (w 0x381e2be8e0697a3 0x2e82575c36b15d5 0x18ec52f4ba18546 0x36966d28e0894bf))) (q (q (w 0x1a237bc4e10ded 0x87424f433b8676 0x129640484a4843b 0xb3c07f80fd13dd) (w 0x348421a8a6c93df 0x1694385827d0bce 0x1b240d78a6d8dd2 0x1b1c299856d0a7a)) (q (w 0x388e31786d91a43 0x29b2712c6e116e9 0x35c456f86c70a9a 0x29b63178ca50ada) (w 0x381a087c2a9021d 0xdc452f4adf8c8a 0x1bde36f86f694bf 0x351210ec4830439))))) (q (q (q (q (w 0x122c5954ca58be2 0x6e42b24835906a 0x20d46db41b989da 0x278463a86370c6a) (w 0x6046f089d91b3a 0x16d4628483592d6 0x1a84078496b8dba 0x1b5c19688890132)) (q (w 0x17a44468dd89113 0x2224628c6a90132 0x27cc3bb48898dae 0x222628e888893e7) (w 0x22244b586d718a1 0x25f46488835133e 0xcb45af89689113 0x21544934c519246))) (q (q (w 0x21544614d458fa2 0x1b4462886a1138e 0x151c4cf851d135a 0x264a628c8350a92) (w 0x1c5c2b94d9d8d42 0x1f6c3f18acd0df2 0x21fc1a683a5161a 0x21fe6068969131e)) (q (w 0x17ac36486371a7d 0x24c4451888d0696 0x24ea451c32d10ae 0x272443f88a3107a) (w 0x205a41ec32d0da2 0x21546ce487f8016 0xdc446148a390fe 0xef45d786010d92)))) (q (q (q (w 0x20f43688a9f1146 0x152462889ad09fa 0x22244cf851d0a8e 0x27aa41ecc91106a) (w 0x25f2352c0ff0d4a 0x1a744db483d907a 0x20f641e89c49113 0x34c2451cb091259)) (q (w 0x17d46a84a9f89d6 0x34c636f86a918a3 0x251469fc5b90d1d 0x13ac2f4869d111a) (w 0x27cc451488d8dbe 0x13bc444869d1332 0x350444684790ad6 0x1c7c1a481851a62))) (q (q (w 0x1ab4131832b055e 0x14c428e86df0d52 0x222641a883d0a66 0x329444d82db193d) (w 0x1fec4038a7b0ae6 0x1824326881f1036 0x2a7c2b5898308ca 0x23a443588ad09d6)) (q (w 0x206e2f486df130e 0x25dc2fa861311cd 0x2b9c4c146138bd2 0x2c343ef81c90c26) (w 0x5b40c2881b12ea 0x1aa435682630692 0x261c4bb82af0dbe 0x22244bc8a9504ca))))))) (q (q (q (q (q (q (w 0x14cc29885350a3a 0x14cc6cd8835107a 0x622309c835107a 0x184c4e5415b82b6) (w 0x20f61798c5c9037 0x20d440d8533126d 0x1bf4502481b8c26 0x254c53f88da8dfb)) (q (w 0x25f440d8c910da2 0x9d4104481b9396 0x3282104c22f0456 0x354213ac1810a66) (w 0x60429986df14fe 0x252213ac275106b 0xaca13ac275106a 0x1b7443248358236))) (q (q (w 0x22361b68b469113 0xffe27885b907fd 0x20415581650741 0x9401387248743) (w 0x2c440d44f18052 0xd644f747258cf2 0x236e67688dc9147 0x1b2a4f7c6991361)) (q (w 0x2a7e2a489f386de 0xe32573c3c30b01 0x25125a3c355051a 0x34ac11e4c5d8526) (w 0x215c43c8be09923 0x20925f0c65911a6 0x5742ea4c9f942a 0x16142fb833a8bab)))) (q (q (q (w 0x1fc016808a8677 0x156c5be802f0102 0x22e151833f0676 0x272219dc9d10d79) (w 0x2732650c9c51c36 0x121c6bf4d2b9b92 0x131455883d49a63 0x16e42fe810702ca)) (q (w 0xbfc26e84870d2a 0xb401782e69a83 0x366e37482e69aff 0x59408983691562) (w 0xa9c17a8d7f0fe6 0x10646e3822c9b3b 0x17e46c685e5162e 0x8240f18c3900c6))) (q (q (w 0x1a1c34584d90082 0x367424386771a62 0x2043438be48bcb 0x37b26c6c5fd005e) (w 0x89a6e3cb5d0d4e 0x78c129854518ee 0x371c2e585dd0646 0x36340b28ab108fa)) (q (w 0x31de3398d9d090e 0x172c0d6823911a5 0xf546e384c5097e 0x17f40b28ab108fa) (w 0x1041d78c770d16 0xebe39285e5090e 0x11f65ae84171429 0xc8c11c854506f9))))) (q (q (q (q (w 0x59423e85cb0bba 0x19cc1d784d90bfa 0x1c946ce84870bca 0x179629686a8875f) (w 0x136469f43af875e 0x1c946a083ae98ef 0x121c5ec8ca0875f 0x1a2c1738dbc9943)) (q (w 0xb4040807f079a 0x1f9441287e70106 0x19cc00685fd005e 0xc9c6ff85dc879b) (w 0xf340b2847d1562 0x32842f284870ce6 0x8b21d7c725075e 0x22c1d743cd84f2))) (q (q (w 0x144a045c725090e 0x1a640df43af8f4a 0x1cca19dc33b0bbb 0x38844ac47338192) (w 0x1ac421e8b5c8fcf 0x22e0458d2a904b 0x25b44b787ff1261 0x27449f4ab1928e)) (q (w 0x27445588699139e 0x2ac668f89cc813b 0x2f92045c08b1b41 0x1ba455a4be58cb2) (w 0x2c8c4e34ab594b6 0x217a650c9c9131e 0x370c35e485f85fe 0x254a6a0cdc50d3a)))) (q (q (q (w 0x25f44cf89230576 0x130c3d383ae8577 0x4b21d7c487097e 0x35ac2894d8d8192) (w 0x4544694513890e 0x199413c829a9ad7 0x222404542798cde 0x199670583268537)) (q (w 0x3542045c7a10115 0x24ea045c08b0536 0xa6e4be8969199e 0x316a337c37b1911) (w 0x1e8608682f71b36 0x13225fac4d917e9 0x284a644c031005a 0x221e44388c9120a))) (q (q (w 0x102c4ff845b0a25 0x17943658a9f06d6 0x6042a186d11416 0x102e392808b0a86) (w 0x1b5c66181e90d1d 0x1c9404585430816 0x7a636888408117 0x158454d84ef0379)) (q (w 0x2d7421c880f0ace 0x1b7c35686a90686 0xe2a289c08b0817 0x1b7c2f2438b8916) (w 0x2142420c08b0e4b 0x144418987830d32 0x22c29a85310716 0xcfc28e87c5054e)))))) (q (q (q (q (q (w 0x1aa46df8b5d086a 0x144c04586df0d5a 0x16fc34743139082 0x24721c5c4ef1b06) (w 0x2c8c4c5896116be 0x201c61d80f1172e 0xcea078ca750ff6 0xcfc1c580f1108a)) (q (w 0x22c36f86ad0656 0x147442087c50626 0xa8c33240f18a26 0x9d630982748627) (w 0x3c6045867901e2 0x32ba19dc05f0101 0x37ec43f871d001e 0xb54045400f8fa2))) (q (q (w 0x22c33c827501e2 0x144e1558aee81e3 0x348a309c6df1b7d 0x1ab41a18b5d08e6) (w 0x184c3e2c4eb0dbe 0x2512420c08b01e2 0x17a404e895d17de 0x1aa42f28c0d0656)) (q (w 0x22c07886df0d5a 0x3c404587c51082 0x27436f8b3c813b 0x1b8c563409d8116) (w 0x22c07884eb013a 0x276045867904ea 0x14bc078c40b0301 0x3c204ec08b013a)))) (q (q (q (w 0x22e04e808b0a66 0x2762d088190b35 0x3c64e485eb138d 0x2e9c2e485f90d61) (w 0x333428741818cee 0x32142fb84170d62 0x268a0c0c1810cea 0xc42d042758c0a)) (q (w 0x122c37645c9805e 0x1f16142863e8ddb 0x27437489ff0b39 0x255c591894a8b3b) (w 0x2692420c959129a 0x2914496427584ea 0x2c2428c9b712e6 0x2f641024a758816))) (q (q (w 0x11842cd85af1ab6 0x22c04483b108ba 0x324419443b194ea 0x22c3768c9a9537) (w 0x154c3438d30958f 0x172456387250bca 0x22c33b86ed14ea 0x2bbe25789b2958f)) (q (w 0x1bb41d8807f158d 0x326c392864a8763 0x1bb453a83b1090e 0x2a6a1d8c8890116) (w 0x192e042807f0556 0x13ac376c6df0d1d 0x46608c8792958f 0x2d743c9c80f1429))))) (q (q (q (q (w 0x59400586650dbe 0x22c1d886730232 0x34aa08cca750a62 0x46404583b10ada) (w 0x58c0d7864a8233 0x29d41d8856d0232 0x14cc20541198116 0x18e450543b18232)) (q (w 0x2962205c08b0232 0x102c461464b86da 0xec404581190c96 0x230c1b68b648817) (w 0x151c1d8808b0da2 0x2d921d8c1190816 0x2d0a205c36d0da2 0x1b4454f4a758c4a))) (q (q (w 0x25ba1d8c1190762 0x15b431f496f859a 0xbc04085c90b46 0x1b7c22745c98062) (w 0x2d7e1e9809c889f 0x29d242ec63310b9 0x151c56e4a758b4e 0x30362728d3e972f)) (q (w 0x129a289c5131479 0x20b435680090f72 0xa1428987b98906 0x24704451384fe) (w 0x144c648c4e9105b 0x1b241b68a3c8a27 0x31ac05f45138a26 0x24f649e897e9937)))) (q (q (q (w 0x1524648800b0f71 0x144c5a4863d0d8e 0x32462748d828a27 0x144e2898547053d) (w 0x144c661c5e51479 0x8d414b82868a27 0x2f9440c83cc846b 0xa5e14a8a94850f)) (q (w 0xaa1e6c00b0019 0x120c6eb4ccd8016 0x144e3688512999f 0x2a6a629c6d118a5) (w 0xa9c1728bc50036 0x1a1c51e4bc586d6 0xdc45b24d2b8826 0x151c34388c31ab7))) (q (q (w 0x34ac70446878a92 0x34ae2898c53178a 0x1a4404e86c318a9 0x357400d868707a6) (w 0x3344602850b197e 0x36a46958cdd1aae 0x120c2898c53178a 0x333c2a488c28d0f)) (q (w 0x38243458b971ab6 0xbc417b85131be2 0x28540408be0978b 0xb2c6ca85470a92) (w 0x356a629ccdd0906 0x36246bc8d930d16 0x151c2a483ad00ca 0x2f1466e8c531b2a)))))))) (q (q (q (q (q (q (q (w 0x1a1e34385130906 0x15b43178cc50af1 0x104a343c5130d0e 0x32209c5130b5e) (w 0x32bc30088230ffe 0x2a7c363805f1bf6 0x1b44289864b172e 0x1ffc43e89fc8fff)) (q (w 0x103a209c4131b52 0x103e28984130c4a 0x230a209c4b90b45 0x102c25cc5490a8e) (w 0x102e2078da90a26 0x102e20586d11479 0x2d0a207c6390cc1 0x18ec25c46619802))) (q (q (w 0x37c4345868d0cc2 0x1a362a485470a26 0x1fd63648db10fe9 0x1a36205868d1c11) (w 0x3824205868b053d 0xa04209468d8d1a 0x1b1c364854906ea 0x102c3458a3c8827)) (q (w 0x22346ce090d1a 0x1ffe346840b0d16 0x1a3c35f802f0b45 0x263448008805f) (w 0x151c1e98a15005d 0x243ff851319ba 0x120c6ca840b0d1a 0x18ec209402f8d1a)))) (q (q (q (w 0x35e4032868b1b26 0x151c2a483ad180a 0xbc66e86870a26 0x3654205868d0012) (w 0x2d7a004c68d0906 0x15e2017c5470a92 0x28ec317856d0556 0x104e289840b8906)) (q (w 0x1c2c25380ab0101 0x18bc2b685470a92 0x2428984831476 0x166c1408d5e8d17) (w 0x2f9c20783d30846 0x1782207c62f0ada 0x1c2c1e985c318d6 0x103c2a385490d16))) (q (q (w 0x242b6862f0826 0x2e4a004c5130d0e 0x242a18a4903d2 0x139416c85128013) (w 0x2045a140098012 0xa1c3fa41e98d7e 0x4e40f486610d8a 0x152424184a701aa)) (q (w 0x13e42418d970a8e 0x13e409d80090a66 0x14cc0048e0917ae 0x1894369866083d3) (w 0x7a62a3854903d2 0x2d0c6578be51b61 0x58c09d81390106 0x2f5c02f8d9709f2))))) (q (q (q (q (w 0x242418e090a1a 0x203a09cc1e90c96 0x17c041841d0daa 0x7a409c84830a16) (w 0x2d0c02f80828273 0x4e431286cf06de 0x2d0a09cc1e90c96 0x31ac50a808118e2)) (q (w 0x4e42a3854918da 0x4e624181391b2a 0x380c36784351915 0x17c15e86770b16) (w 0x4e4241850b0a1a 0x1524385413999d2 0x102c09c41e98a8e 0x2040758bd68273))) (q (q (w 0x4e40048c9b043a 0x17ac69440eb8a66 0x152407588c2843b 0x25a2075c5330a8e) (w 0x88c4b742878ff2 0x209c50682868447 0xe544e58d1d0d0a 0x3540f2820317ae)) (q (w 0x3ac31d80810b46 0x369427c854707a6 0x3ae00485330272 0x3ae07585330971) (w 0x3ac16cc6d31691 0xa7e36a829e81d7 0x384404380670839 0x33742868bc9169e)))) (q (q (q (w 0x33746cb84830a16 0x3ac09c84830a16 0x3ae075829f0012 0x241e983190139) (w 0x3ac2b6862f03d2 0x178204ec5470a92 0x1ba413d8d710cbe 0x18bc2b683d30846)) (q (w 0x15240f4809d005e 0x3ac317856d0a8e 0x365454e8be6805f 0x3ac09c8483005e) (w 0x17e02f8c88805f 0x27601785430906 0x69443680311545 0x2742858cdd169e))) (q (q (w 0xbc2a184830a1a 0x19dc6fa82bc805f 0x1ab204ec02f0906 0x15bc04e40eb8e6a) (w 0xcb45f6409d805e 0x20bc0e48c3b0273 0x365c4e5867b062a 0xbc004848303d3)) (q (w 0xc5604e85330a86 0x2dc2928a911195 0xc665498cf6816f 0xbc18a80b71809) (w 0x1b9a05bc09d0a92 0x2da18ac54702ba 0xcec5a740b785b2 0x2dc2858c37010a)))))) (q (q (q (q (q (w 0x1b2a19dc0890906 0x33740f4440b86da 0x2dc285802f013a 0x2d3a04ec0090906) (w 0x1e9422d88af19ba 0x132426881a511a6 0x1e9c286809d0cd6 0xbc24180b70a16)) (q (w 0x272a04ec2d90676 0xa7c04e41a58012 0x22fc288409d816e 0x32145ea85f70bc6) (w 0xe846b682bd0cee 0x1afc36185490906 0x27141cd89ac816f 0x14742a18533131e))) (q (q (w 0x2429989cb005e 0x120c6ca8b4e805f 0x2eb42fc87f683d3 0x27604e802f0677) (w 0xbc2418b2b03d1 0x8ec288402f813a 0x27624183ab086a 0x27420e8a150101)) (q (w 0x20204ec547005e 0xdb404e8abb02ca 0x2b4415a8952813b 0x2f5c05d867d1052) (w 0x1ac41958b5d0756 0x27604e802f0b0a 0x120c2cf80650629 0x15242a3800b005e)))) (q (q (q (w 0x28143e841e9872a 0x1f5c2b981e9112a 0x19ec4148827159a 0x2f8400688230bd6) (w 0x120c04e800b1076 0x151c2a1851d005e 0xb1a04ec8f70a92 0x2744e541e98572)) (q (w 0x35a411d409d8012 0x27401784830a1a 0x377c21a8e028477 0x8ec24185850a16) (w 0x1de42c2409d813a 0x69411d809d072a 0x120c0a38cce813b 0x27604e88f6828f))) (q (q (w 0x2740d2c533053d 0x2de05b85e4813b 0x272c4be813912a5 0x37542388df68273) (w 0x2dc6dd84170272 0x274004848317ae 0x4e61b88c5e816f 0x51e05b8147005d)) (q (w 0x59e04283a102cd 0x2d3a11dc1631185 0x377c0b3823b00fe 0x27c428681471baa) (w 0x2de05b809d0906 0x7644988b2f1229 0x2b4450682b3096e 0x51e33d8829104e))))) (q (q (q (q (w 0x33441f583f90b35 0x120c2b68a3b0156 0x51c5e74167805e 0xcac59982090a0a) (w 0x272c58885e90d62 0x17bc6274147860a 0xc32067c929019e 0xec0958cad031a)) (q (w 0x1db438a8707048a 0x17bc3058b1d0e1a 0x33c4e4823b849e 0x33e1278001056a) (w 0x1bac2f78ae71365 0x160c0fb87591442 0x93c4a981d3019e 0x2b445668b110aee))) (q (q (w 0x447e88290e7a 0x7242c388311592 0x27144be867b105e 0x1a4358816d0656) (w 0x3b428882350ba2 0x82c09c878303fa 0x17141ec8483091e 0x99404f83ab072a)) (q (w 0xdc415482cb0742 0x59c2a18519198a 0x151c2a4800b0c6e 0xbc05b809d13fa) (w 0x245411d8940819f 0x2c442bb895303b2 0x23f4414873d159a 0x19ec4188ac90002)))) (q (q (q (w 0x7641998914846b 0x25f42bb823512a6 0xcac49e85870b06 0x6c28885d10d62) (w 0x242c17281e501da 0x2b440e480cf0612 0x19ec414882f159a 0xe542e283d90906)) (q (w 0xbc28c83a104ca 0x27405b863702ce 0xdc415480090a86 0x33142a385490016) (w 0x6e00489cb13fa 0xad4067c0bb19a1 0xcac0a3895307f6 0x17a456886b1017e))) (q (q (w 0xe5433e8b111052 0x14640b3801b1396 0x150c05b802f0012 0x152400586370742) (w 0x6e04e854713fa 0x13341fd88b3028d 0x30c451d8cd10c6e 0x146467780b50152)) (q (w 0x120c2868b2b17a2 0x2dc1ca809d0012 0x2600d89fd005e 0x14640e0815b08e1) (w 0x36c0178df70df6 0x2742a489fd0037 0x2401780b70756 0x120c595801a8153))))))) (q (q (q (q (q (w 0xeac00480a913fa 0x69404e802f016e 0x6e46d88e08013 0x22017c36f0d9d) (w 0x4ac46c400985b2 0x2a6650899e813b 0x27144c78b0d1359 0x1ab418c86a8816b)) (q (w 0x51e5898994816f 0x23da0adc5b10e91 0x244cf41678162 0x706143897c834b) (w 0x8d649988e31b01 0x1fe44a38c431261 0x2acc4148ad1046a 0xa944138a0d105e))) (q (q (w 0x353c0f286770af2 0xecc2118cbb0b82 0x18dc1d0851d095e 0x59c41387d70ada) (w 0x88a11ac543135a 0xecc2118cbb03ca 0x1f5c11a898315de 0xe8428e8827141a)) (q (w 0x59c2b685430c6e 0x262111c9cb0cf6 0x59c11182358da6 0x142466283928447) (w 0xf14352423b8c6e 0x25e44af84af0962 0x28ba143c8ad12fe 0xa7e33d88270fae)))) (q (q (q (w 0x150c0b383a11036 0x2a3a16cc0090a3a 0x27144b483c50786 0x2a0c55483158052) (w 0x23f41438a0d1052 0x206c33d88270fae 0x9940b385c50742 0x1ad4004851d0a86)) (q (w 0xb642a189ad09fa 0x59c1d0897c850f 0x67c0c78be285b3 0x279467f883d1952) (w 0x254c1e2832d0576 0x20a45688265138a 0xb2c47e88330df2 0x1f5c25880ed0052))) (q (q (w 0xe840cfc67b104e 0xa7c4d683710012 0x14741d085431036 0x59c143823b0012) (w 0x8ee0d2822305b2 0xa7e2a1851d145d 0xbbc27a803f0811 0xb9405a897d033e)) (q (w 0x209c3eb84b101da 0x4e42de86730cf6 0x151c1eb84b101da 0xa1c1b8829f0a3a) (w 0x19ec41387d70ce6 0x69411d83a11036 0x59c00485430446 0x59c11a8543135a))))) (q (q (q (q (w 0x108c2d683d2807f 0x151c2a182810b3a 0x24045856d0a92 0x2d43688d70816b) (w 0x59c01f80090116 0x2d60128be2807f 0x12e209cc5b1080d 0x2a346fd403f807e)) (q (w 0xa4c01c419f995e 0x88e6e98b168073 0x122c6a189c70ada 0x9f431d864b0102) (w 0x288211ac03f14b2 0xcbc1c3423b865e 0xa1e6fe808d1442 0xcbc1c382430619))) (q (q (w 0xf0c1e28ab68487 0x28345738a8e853f 0x1a1441788270392 0xb663168a248577) (w 0x2eea18cc03f0d9d 0xc542578d4b14ca 0x7244e288fd12fa 0x2a0c5548a0d105e)) (q (w 0x209c3eb8ce51052 0x18dc45983158cf6 0xfc35a84fd02ce 0x24058881b04ca) (w 0xcce0d282350956 0x25a21cdc75103b9 0x88a1d0c97d069a 0x88e31b86cf04fa)))) (q (q (w 0x26b21fcc5d10a15 0x37dc18243338666 0xf5426d83f3045a 0xb3c076849b0986) (w 0x121c0b089690536 0x19ec4138a0d138a 0xfe461f8417007e 0x9dc24380810446)) (w 0xccc5e0834b0502 0x59c31b88b3046a 0x272c01f80890162 0x447)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18791727109),(3,14942159955973048942596),(4,17114554581),(5,113261375897747),(6,16107323504),(7,524948843716219763045260574872),(12,1153058409308496073),(13,162739801882641),(14,140203706294462),(15,10330568524683647590420),(16,1196039),(21,1196169),(22,1237138),(23,1148548761762881695),(24,1630354),(27,118486831746674119514849304),(28,89470251041299820634734616),(29,145140367032329),(31,140202766754011),(32,13423018121),(33,13423149193),(37,1144050660432199899),(42,15089778950057228369924),(43,140753395081397),(44,1657386792527847503),(45,10920981438528873594905),(46,169328347734036),(47,999919528229617851),(48,1062978720179380399),(52,13691617436),(59,14942214005766452543494),(60,188023938146383),(61,1540300897387798553),(62,311989605208896916046913601542),(63,1302674),(64,1433746),(65,1695890),(69,136904634491092),(70,2292105426830165765949484571869188),(75,130300248760393),(76,17181843691),(77,124259243802771),(78,10330861246014371799048),(82,1878015339741216787),(84,13135162773049664241864),(86,117269973957713831009583108),(88,1835195),(89,122609707712663),(90,193134968324319696343904960528),(91,1153053461707178164),(95,129758010237125),(98,1396185709312139289),(99,66524010586132),(102,10182836931263069331474),(103,120411020501013),(107,32702359267591966461027046038783956510260336836612),(114,810733705035423890),(115,116558635663509),(116,1144050657008746559),(117,17181483195),(120,131957100642413),(122,66526628192333),(128,10256632915856673923090),(129,10256777031044749778962),(130,12282175639),(132,66528037658660),(135,1148518521434792083),(139,633902377437122862257100210328),(140,1144051209248342203),(141,25692219556204164505796614),(144,1540281106178498585),(153,124258908299445),(156,69823140833611887920095368),(162,68010047270111171422224520),(163,13135162754350449524821),(166,15121510078609214046209153087049875460),(167,122106156644342787438133278),(171,71032693923596414051778719),(173,8781690621113876734121),(176,1049465171914481850),(179,1917152),(185,175926021586973),(190,2292184663154442202436387895115780),(192,8670987650219764072635),(193,534854176828936405283429826696),(206,463909248486006825),(207,510086610962038664603734802472),(209,2029326516585909895176),(210,140202766721108),(219,1297054836638056472),(220,9445746397714729656473),(222,88521290514584),(223,1053942376886517823),(224,1396239042270904358),(225,9445881502952087322776),(227,93094889006653313203290148),(228,3481959),(232,8670825501388973662362),(234,70729207950471510334210202),(235,188022327468054),(238,10773132750418941878306),(239,6936804533563976687785),(240,11544101029),(241,12080996517),(244,6936791021113813442668),(248,1531283802394238996),(251,10846928735012546469922),(252,10847144907794660253730),(253,3088681),(255,66526158290973),(258,100067236446375),(259,126455515512999),(260,70126183868684796863742088),(263,1612349146650828847),(264,8892389116999288537254),(270,544997684701651024),(272,614090803816416128958354473145),(273,1148554259455500463),(274,210470662604424519479910858758),(285,118779765956988535008526340),(287,1541591888941272553707278082113540),(289,11807330371545927622682),(290,1342130966160039973),(293,1657386792661942317),(296,175929175818285),(297,16107577515),(302,881445952104505549421138804742),(303,837769594772856854),(307,1914091971288031279),(308,17114693857),(309,1333126515751460872),(310,175925887361063),(313,1196037),(314,8855491114250145751124),(316,77380144848956864553386152),(323,534977052211652088029986547066041373081604),(327,11807249306751695396872),(330,7600878309168632029243),(331,7600896327966262542399),(332,77380661380308926557708457),(334,131953275027628),(335,6936839128509930887525012957429764),(342,14093884491595019575358),(348,11073953900),(349,20106804756345199368739488912499589124),(350,14295654546),(354,828762948898160661),(356,6936804533563641110676),(362,16175079611),(363,20669964333),(364,140203907596463),(365,1720444884026581023),(366,2555858464789129534723152861593606),(367,140203907621071),(368,195717969240100),(382,140203907670206),(385,1144045709810909342),(391,1513270503128268872),(392,17249018043),(393,846779546430988442),(394,38219848599136254708237836670852571182),(395,130305752391836),(396,1148548761897361598),(397,1720444883556876335),(398,71939794188739549316243643),(399,195720317820963),(412,188185324230183448801647394820),(413,1058467972921335995),(431,66527836299302),(432,14093884491595489140783),(433,1396185707164459033),(434,69823657410009292986499225),(443,139650796044470),(444,1121514519010992287),(448,3800421132487614603289),(449,195728975101988),(453,77380440014875344045146265),(457,130307899957394),(459,169328347815956),(460,9408807852129016660127),(461,14499375053308271304738),(464,123157786050623),(468,11953868503918762827842),(470,13691846853),(471,569519521534910338388012220568),(472,136903896236219),(474,130307900022971),(477,569516497928940579173858312344),(483,12027664488512367419458),(484,12027736546106405347394),(486,1080977171944816752),(489,117661570236615),(490,126457663258823),(491,126458200178887),(494,84627500917452312196333588),(502,74961223073362758620119098),(503,15089787958356128956422),(510,2454438984294304889964857158320132),(511,136902687924377),(513,70126220946838673564442820),(517,1153061707239088303),(518,1860034479021023257),(520,12483444827),(529,1148547113099509926),(536,235299179642902),(549,1477241706377764937),(551,9187532514730119487674),(553,102266259726501),(554,169330495365149),(561,66196437103191451556372634),(563,544996034964021289),(565,1513254010252525640),(566,1387141674136035363),(568,15906726044),(571,140204444623063),(572,1080978823360118984),(573,16175177884),(574,1058466321640415379),(575,1080987069898653896),(582,124258908332213),(588,892989),(589,1148538315932745878),(592,12550840429),(594,33618507613225018087701479953745158160681485336582),(605,66527701671977),(606,12550823988),(608,8302021239698682855574),(632,6912925703),(635,7859159751647963676825),(644,8781713157805590667445),(658,851282594758877330),(662,140753395081403),(684,71939757254703061325463722),(685,8670956106328527184019),(692,162730741145638),(700,130857387704466),(703,13221437548),(706,15839223989),(707,24025817095),(711,94908941818863002369474586),(712,235235811468354868127023104006),(713,4169450583507002105897),(716,631419243434550894427630411830),(739,131954080358574),(740,9372026980913873797266),(741,986391685037899923),(742,970579147049783329211019296774),(743,66528037658692),(746,586854611204513370178277703837),(747,1148549312391422155),(748,1044962122310475815),(749,229253879078941),(750,128655075303487),(754,17181794491),(758,229251731496980),(761,1333099027826548774),(766,118761685926034),(777,136904298651801),(778,572023680713678886),(780,13209309970786117189679),(783,140203907703006),(801,1121518367436087443),(805,1148544913472184495),(810,1148554809748234456),(812,113261375971486),(813,1144036913717919918),(814,56221729135165843711418514),(817,8523364145387386757278),(818,846779546229661850),(820,968374537346662553),(822,119860995194939),(823,76774390441858018972123294),(843,9445854489604351402137),(853,1441184320042999840),(857,16175161569),(884,113262516822174),(885,14499438098204019703812),(886,136904768757976),(887,14647012050793696116740),(888,14794631044877875544068),(889,175924880646176),(890,3187039),(891,1121528263711826072),(892,3547457),(893,13691756725),(894,423386197688508441),(895,128658297209010),(896,207264250781718),(897,1540300897656692758),(898,12545173138736813613076),(899,3252489),(900,102816485245076),(901,8781690634858308944030),(902,14610163604140780027908),(903,14794640053176776130566),(904,14942204997467551956996),(905,1860000941231734803),(906,14351918195407746891782),(907,1441214010615504958),(908,14610172612439680614406),(909,15975263202939601338387),(910,954876382378442836),(911,112712626946228),(912,1751969531393949754),(913,3514711),(914,136904970084539),(915,3219733),(916,3252501),(917,3186967),(919,3252503),(920,1540282755446136863),(921,25691703047370650662649864),(922,140750710350011),(923,3449113),(924,1736709),(925,59379332751380),(926,3416379),(927,3186971),(934,8523409194030192017609),(936,3219749),(937,544982288719847449),(939,3186983),(941,3252519),(943,3350823),(944,71939646596776409353797790),(946,3449129),(947,1612349146651091017),(948,1144030867007455301),(949,3547433),(950,3186987),(953,23891517517),(954,1035941175671111782),(956,15905792068),(957,3449141),(960,3547445),(963,3449143),(966,3547447),(967,3383611),(968,3416411),(969,1153041914888937619),(970,118211795656857),(971,1196049),(972,8597038522895112151190),(976,75263565298804501731590297),(977,8855491124149307170868),(980,1540278906014588953),(982,3187015),(983,12545173125540526399508),(984,3252551),(985,3318087),(988,9445854482457324355730),(989,102266125508775),(990,1148521271623344298),(992,3285329),(993,569483248557709473859642834972),(994,9372026984762365821119),(996,126456656363687),(998,14630928474),(1000,927837191354384408),(1001,2089281327771039405301756061679620),(1003,3383639),(1004,66526762426390),(1006,3449175),(1008,12483444794),(1010,11275485224),(1011,1080992565509857332),(1012,2089303612203088261587729672962052),(1014,2454394416941401367926138858504196),(1015,2924855),(1016,13208922725547714158630),(1017,968378385838825619),(1020,170428262178854),(1021,3449189),(1022,1540282755446349903),(1025,140754603065407),(1027,3449191),(1028,23891640325),(1031,17181548747),(1032,8191327264458147291295),(1033,3187055),(1035,13422968904),(1036,131405465313438),(1040,3481969),(1041,15704670314),(1042,1062963874826322107),(1045,16175169761),(1046,1153058408503115989),(1050,762596756419381987495850934278),(1051,12215009334),(1052,14228275284),(1053,963883581633183830),(1055,11806425146921314607145),(1056,107603253436816251594113076),(1057,1860056470931497033),(1061,1148554810352296158),(1062,71032472549158379721228440),(1063,69823399142073763710042258),(1064,93701122929993591508942910),(1065,8120729636),(1066,1153061708111470767),(1067,927841590474686518),(1068,175926021562405),(1069,9372026982009962094644),(1070,8671014676765800259753),(1071,1121523864993865881),(1072,9445818456959444754633),(1074,17181843643),(1075,93700532715274969096372279),(1076,136903627808964),(1080,544997684701659177),(1082,1121523315305259177),(1084,12550823990),(1087,927851486079336520),(1088,8486331036855090610326),(1090,104466155479210),(1091,579387977797812130688010534940),(1092,16712081595),(1094,9408794353975390855252),(1096,1153061708111790287),(1099,1153061708111732943),(1100,981897980142665855),(1101,1612358492499927119),(1103,103371643980144688172294198),(1105,6287861445035046257876057496616964),(1107,8043600154838470156311),(1109,14647174204573161676866),(1111,1148548761762881719),(1115,846834406221133245058214199317),(1117,65289410679062857111486612),(1121,123159128162462),(1123,1237141),(1127,855784546662473897),(1129,113261375897751),(1131,1441321209710420013),(1135,860289795624386711),(1139,4058770141606545367113),(1141,102266662019124),(1143,9187491980683735875782),(1145,633897843965326329546490347720),(1147,15705309370),(1149,981897980142665818),(1151,128654941085748),(1153,1153061708514443471),(1155,88255385108873683681992741),(1159,113812272791734),(1161,102266661724212),(1164,120410617667743),(1170,103371644043195086847918174),(1179,139654621249656),(1202,1297054836503805975),(1205,136905372278937),(1256,1080992568865448047),(1265,7969961829224420925593),(1266,66524480446484),(1267,65288746528717261354745992),(1268,1835099),(1269,14462598659850004201478),(1270,128654940790836),(1271,128657222787158),(1272,1148547112294301903),(1273,1153061707239088287),(1274,2924665),(1275,227056533954630),(1276,24764055620),(1277,188029843783767),(1278,1835154),(1279,131404995747998),(1280,846777347407683748),(1281,1531270607113986073),(1282,1540282755446136857),(1283,66526762426438),(1284,140204444598462),(1285,140204444598494),(1286,3383607),(1287,3088695),(1288,66524614680614),(1289,1582216129875072045039775274549252),(1291,4300380919864442715541152859652149),(1292,14351864145614343290884),(1293,1612350796187099174),(1294,972894631594533017),(1295,846776247693647893),(1296,14499483139698522718212),(1297,13135225826743652696132),(1299,170428262178838),(1300,1153058409375244457),(1301,139650057068596),(1302,1148549312122773662),(1304,140203907596495),(1305,88521290481813),(1306,139653681676340),(1307,23892369444),(1308,1531274456545533971),(1309,129208120131762),(1310,1153058408503091386),(1311,1396172513494884393),(1312,3481957),(1313,186923151433801),(1314,1396163717401862169),(1315,140750307680411),(1316,1121518367436087446),(1317,633902372935392136912942972964),(1318,1616818657256849444),(1319,4169459613245909671977),(1320,1148554809278136473),(1321,195718774595620),(1322,633897843965326328996734533792),(1323,197366364151844),(1324,1148544913472209071),(1325,1121496924677259414),(1326,1013432526134689918),(1327,9408879931715770310831),(1328,968391031363518614),(1329,1540287703517159503),(1330,1612476689999913039),(1331,2433145),(1332,544975691784421384),(1333,3514697),(1334,1153061708111864023),(1335,1040449725718405270),(1336,20671004677),(1337,1612349146651025481),(1338,77078208564475834859372702),(1339,3088753),(1340,66527836299334),(1341,3383679),(1342,3137913),(1343,17181794485),(1344,1121523865061073065),(1345,3416405),(1346,2793781),(1347,131956026589296),(1348,71939794188730202729169068),(1349,3514709),(1351,51509674140279809521450803599419424772),(1353,131957302050973),(1354,927843789497942074),(1355,8523251547150365376681),(1356,66526628192324),(1357,8633932013241554550938),(1359,1153061707037761695),(1360,2547833),(1361,986406529182982294),(1362,1148541614467752086),(1363,8744815150112605323422),(1364,22817710085),(1365,1153058408234655928),(1366,1720444884026638391),(1367,1153061708514517182),(1368,2080992),(1369,3481897),(1370,9187406390848056967318),(1372,1153058408301502617),(1373,104466155479194),(1374,17114734773),(1375,3088705),(1376,3449209),(1377,972894631594926281),(1378,8523395679932774949014),(1379,136904768757961),(1380,3514649),(1381,4464440851152175808532),(1382,3416421),(1383,1013430327178879126),(1384,3416373),(1385,1013427028241252500),(1386,1153058408301519029),(1387,3210093796932524212246),(1388,1153058409979633880),(1389,1004406083547447455),(1390,1153061707843354831),(1391,1144042955796766823),(1392,8781695141208057634985),(1393,1612358493171146790),(1394,1612358493171146822),(1395,1612349146651091011),(1396,2916357),(1397,77077323017168709748220087),(1398,66527366266918),(1400,819742003801809045),(1401,1058472920119468213),(1402,3481929),(1403,66526158290964),(1404,1076482371430834383),(1405,8670969634170108092603),(1406,77380144830941916288123055),(1407,136903760986184),(1408,124259512541362),(1409,70126220762173494508462216),(1410,14228742341),(1411,549710364954050971720331018386),(1412,1387155418501259289),(1413,108208306737015008109715529),(1414,1540287703718486089),(1415,59379332710420),(1416,8121057348),(1417,195720318197833),(1418,1531274456545533977),(1419,1071985919098437788),(1420,1148538315932745874),(1421,34156102471254296716828694),(1422,14315015698961427202052),(1423,1933373),(1424,8523251546600273944726),(1425,1603343596932210761),(1426,1144046258962169919),(1427,633902376736029476273035395222),(1428,169328750534692),(1430,12101964876264102830088),(1431,1396163717200535577),(1432,7932955736241568293017),(1433,12685050021),(1434,27985281060),(1435,1085498367852232874),(1436,170430141227039),(1437,8121057316),(1438,17181401269),(1439,1261037034668236822),(1440,1121528813870391512),(1442,16712081644),(1443,1441214006856900640),(1444,140753663385813),(1445,1657386792662171689),(1446,17114734779),(1447,8191340774156578275486),(1448,14295916630),(1449,21475328017),(1450,186922681573396),(1451,131954214576300),(1452,195720318197837),(1453,66526158331940),(1454,13691756731),(1456,1612345296145539113),(1457,7859263338287885222045),(1458,1153061707843092655),(1459,175932665479228),(1460,136903627808916),(1461,382843355748802585),(1462,414377898989232148),(1463,77380661380294631497326750),(1464,544997684500144201),(1465,66526628192276),(1466,17181843637),(1467,1333127614860410888),(1468,14631256171),(1469,140202833797310),(1470,1058450378587521197),(1471,3468379737511575207961),(1472,1612349146650828835),(1473,1071986469458731210),(1474,544986138151395353),(1475,382846104460763177),(1476,1612349146650828841),(1477,1387155418031357977),(1478,23892697156),(1479,128657491050555),(1480,1153058408234393753),(1481,1121518367436087494),(1482,972894631594459205),(1483,1153061707843330255),(1484,140754602025023),(1485,17180762173),(1486,1612350796187099206),(1487,169328817643561),(1488,8744810636617776013466),(1489,8781690628810659405990),(1490,23892369516),(1491,8670969634171383144620),(1492,1040453574143418569),(1493,23892369573),(1495,495452590168531014),(1496,8523224525002509721750),(1497,544996034964283465),(1498,51509674140279809521464314398301536260),(1499,17181802557),(1500,7527118353372181381268),(1502,999917878962200774),(1503,71939794188730202393526444),(1504,1148548761561784510),(1505,9408915964910835785879),(1507,1013427028240834708),(1508,140203907670238),(1509,1477227412391010374),(1510,1153061708111864030),(1513,594279229125663114352330514581),(1515,120410819035284),(1516,124258908332215),(1517,1657386792527724585),(1518,195720653414436),(1519,197368646131782),(1520,9408767321931125080118),(1523,1148547113099706558),(1524,1040432131384615062),(1525,128657088274516),(1526,7859258839082276978741),(1527,59377654865961),(1528,8634076146023695745178),(1529,1153061706769293471),(1530,1121514518205628585),(1531,8191322758108935610527),(1532,1040435979809628329),(1533,77077839584549566758051999),(1534,1076489519061254295),(1535,9445854480257496055977),(1537,1153061708514156719),(1539,1261054626854281224),(1540,70729171056983362579579052),(1541,1144027566728003710),(1542,1153058408100339881),(1543,1053958868621434964),(1544,170427993694255),(1545,8302021240249378291910),(1546,1540300897656692806),(1547,170431751839791),(1548,11437481281888174194743),(1549,1153061707440644286),(1550,1144016572148334655),(1551,14429905047),(1552,128657088569428),(1553,9445746394416463519904),(1554,65289410679062857581273236),(1555,9408825884671951364297),(1556,1071985919434211494),(1557,1269911),(1558,9408807860375689478291),(1559,8781690634858913194150),(1561,66524614721568),(1562,8523251548799699968169),(1563,128656686538949),(1564,12081004709),(1566,8560293671679284551816),(1567,8707921659766834151599),(1568,14631256191),(1569,169328750534697),(1570,17181548741),(1571,139652607492155),(1572,17047437371),(1573,140203706294479),(1574,9482639886412710297796),(1576,139654151905466),(1578,1022421581367271574),(1579,1441214007326769193),(1580,1657386792661942313),(1581,7932955736791659724953),(1582,1144006672785481777),(1583,7010587004609718722710),(1584,8191327264458147291289),(1585,140203907334319),(1586,1153058409375523029),(1587,277331515939561721611654660100),(1588,1085496718383702214),(1589,15906439365),(1590,128657827389637),(1591,1603340845535633449),(1593,950363987261964434),(1594,140203706294491),(1595,1153058408234557609),(1596,1387155418434150429),(1597,1153058409308414153),(1598,1603340846676647972),(1599,544986138151395347),(1600,1333126515751460900),(1601,162730472669201),(1603,8523364151435908554902),(1604,122060220809362),(1606,983013855503596981728575774744),(1607,13893034163),(1608,1153058408100077721),(1609,31057935743269785079670584613980085083178251894788),(1610,1477227411921223688),(1611,2097213),(1612,15839363259),(1614,8855473082259450224692),(1615,1144034715432870014),(1617,123709756727498),(1618,195720653479981),(1619,6936791021115222990996),(1620,1540282755445858323),(1621,1144050660902011104),(1623,927840490963058740),(1624,1540282755446333513),(1625,544992183921860649),(1626,98966449619093),(1627,1333094629511577608),(1628,162731278016519),(1630,193132549993065123368197554182),(1631,120410617757855),(1632,8080619771269286658197),(1633,1153058409576882389),(1634,124259512279187),(1635,1531274456545533981),(1636,128106796474565),(1637,11806425148020826218537),(1638,113261375897737),(1640,120411020501140),(1641,118211795820740),(1642,1540282755446284355),(1643,9777116656828877504516),(1644,139650191056955),(1645,7859258839086237180056),(1646,13624737989),(1647,1531273906789916740),(1648,13134590733973505613865),(1649,200569863221943472370722406404),(1650,22951944199),(1651,123709488275604),(1653,1148538315395907738),(1654,162731278016529),(1656,202317723713553),(1657,9445746397715736297553),(1658,1747441190875791432),(1660,71032693937112161206247610),(1661,1441214007326769199),(1662,10330559516384411435016),(1663,544982288182976537),(1664,16175079612),(1665,810733705035440277),(1666,180333329285137),(1667,118761551708229),(1668,69521462848593783112138902),(1669,1765429197884588056),(1670,8892389116999288766630),(1671,1387141674135920659),(1672,9187518980837935972488),(1673,120410080796831),(1674,170427993677846),(1675,1121523315305283753),(1676,824258248618221716),(1677,1148544913002586302),(1679,1835135),(1680,9445881514501926084833),(1681,9445746394416664510616),(1682,13577312604388932247593),(1683,1153061707239121071),(1684,544997684701659216),(1686,1144006672784990245),(1687,8744603470484557111450),(1688,986407080079876275),(1689,12618036865012607672345),(1690,72846340934460285912662152),(1691,131957099847792),(1692,9372026982006338297924),(1693,139653681234011),(1694,824258248953856148),(1695,1153058408301666473),(1696,115461271246282647860666462),(1698,633902376735997937330003197976),(1699,8302003222551192854681),(1700,113811936993429),(1701,66526292525078),(1702,11363613230904304377892),(1704,17047568570),(1705,1531399800871174173),(1706,186922681638989),(1708,1053955574180593791),(1710,140202431078602),(1712,140203706294494),(1713,8523251547150365376687),(1714,1531283802394566724),(1715,1724175665335251888982071854546948),(1717,968387181864665239),(1718,986391134409572499),(1719,15772123292),(1720,1153061708111863998),(1721,572019281995685929),(1722,2454401846093126432161393725800452),(1723,1080995317913796767),(1724,986407079945781434),(1725,1144027567533441182),(1726,23892295748),(1727,101167352135826),(1728,1333127614860410916),(1729,1153058408301404313),(1730,1153058408234295449),(1731,1017932277471658171),(1733,23892852804),(1734,10330559516384881221640),(1735,139653681954902),(1736,170432825581606),(1739,614085967227612881314211463349),(1740,140203907596478),(1743,17114603708),(1745,122608030015637),(1747,841827035144166993446876348422),(1749,67405510600343111440179366),(1750,1603332600339136533),(1751,631421964218832996069359182010),(1753,544992183720534057),(1754,28110846030745961454764036),(1755,1117005968963780728),(1756,57430839444746905639542934),(1757,986403780672569493),(1760,972895731106496661),(1761,837769594772381754),(1765,1396239042001485846),(1766,1153061708514418895),(1767,93700385060214147364929591),(1768,12961514535936590303655315639092953092),(1770,986405429537317021),(1773,8634089656822443270298),(1774,116560715833428),(1777,1441185969176051741),(1778,999917878962077719),(1779,11476992165),(1780,1153061708312797359),(1781,828762948897120277),(1783,71032472495102539003814066),(1784,1121520016971964612),(1785,1261090910939324436),(1786,1053968770736283795),(1787,15839363253),(1788,1612349146651041871),(1789,927837192025522216),(1790,21475344401),(1792,16175145148),(1794,762659922461388436947371098151),(1796,120411020501188),(1798,7261734060373932767107531320918174),(1799,28110846062271158846357508),(1801,71335294340408090969014453),(1802,170432825581590),(1803,66524413337620),(1804,900822185760301114),(1806,1657386792662163497),(1807,1058466322579955899),(1809,1148554809949610209),(1810,16175079605),(1811,1053955574986031262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2105252 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88c045863b1415 0x265a111c03f0012 0x119409c4235874a 0x21c469483951bf6) (w 0x208c00685eb0b9e 0x18046db8a2d199a 0xe9457b41398c72 0xcce05d87088537)) (q (w 0x2cea1f9c36f0799 0x352c45c43f990b2 0x75a1fdc029004a 0x101e38a8a1901fa) (w 0x22e2204c10103ad 0x103e01480250966 0x193c3268d550119 0x1d52209ccf11552))) (q (q (w 0xd54166441d8f66 0x95411e44b783ea 0x25f45948952847b 0x101c07e8d1484ab) (w 0x101e3868b1d0dde 0x88c46184191ab9 0xbe01f802f02ce 0x122c5d3847d0ab5)) (q (w 0xfc11188c300fe 0xbe0b3802f0c6a 0xe8418a81f50599 0x125c1978db4862b) (w 0x24ec05d883f092a 0xfc41fa85b10282 0x79449185a507a6 0x25f44e481c1165e)))) (q (q (q (w 0x20cc37c8827141a 0x19fc4148a831552 0x15b401f861f09fa 0x37f44148a831aa6) (w 0x219c33f88330df2 0x15b433f8827141a 0x68446f834b12d2 0xc64111802f06ea)) (q (w 0x27120e0c167034a 0x19ec4138a0d062a 0x13f435a802f062b 0x6960d281c112d2) (w 0x26842c083c50575 0x23c445a897712c6 0x724317860110e6 0x706004867b105e))) (q (q (w 0x1ad427e831512d1 0x694317802f0382 0xdcc38541a582ce 0x7065f3862f0ada) (w 0x88c36783731185 0x7044e242bb807e 0x27f218ac03f0446 0x230c2c181e5021e)) (q (w 0x72415d8601062a 0x88c0d2867b105e 0xc32087c9ad02ce 0x197467541a5865a) (w 0x21c2f38cc508a6 0x27c215dc4190c6a 0x243c64782bb0ce2 0x1fb215dc6350d9e))))) (q (q (q (q (w 0x31e41fe85ef0ae2 0x272412a895303b6 0xaec30f84fd11fa 0x2aa4568803f0446) (w 0x25f433d88291506 0x43c004899f07f6 0x83a017c167005e 0x20d4249410f8c1a)) (q (w 0x272a0b3ca8315a2 0xfc02f402f805e 0x322202fc02f090e 0x2e9c11b83410b96) (w 0x2c644420f890e 0x25a41d082ce84ab 0x17e02f88f68577 0x121c12a891917cd))) (q (q (w 0xfc111802f00be 0xecc53c89c4862b 0xbc5e086010633 0x283415d432f862a) (w 0x2a8c076867d104e 0x88c1078255065e 0x17c01f802f090e 0x45418c849a80bf)) (q (w 0x1804243825500be 0x88c01783151782 0x121c12a8919007e 0x17e01f8223005e) (w 0x19f44138a0d1b95 0x126c0768d1b0696 0x83e017805f07a2 0xf441078c2d1631)))) (q (q (q (w 0x83e02f802f0446 0x2401f8a310151 0x17c33d8829159a 0x2a426d8c268153) (w 0xeba054c05f005e 0x2c1a15dc00909f6 0x2a415d83cb1bea 0x21c0178487007e)) (q (w 0x2f02054c20f00be 0x88c0548af906ea 0x17c017803f010e 0x22bc22d850a8153) (w 0x2a402f802f090e 0x121c4f888f7007e 0xe62017c05f005e 0xbc4e5405f97f6))) (q (q (w 0x282c31788f6805f 0xbc1d8803f0116 0x16bc514402f8012 0x2a63168de8807f) (w 0x102a107c6d5005d 0x88e107802f0a66 0x31d416c863b1b5d 0x1b1a15dc02f0a66)) (q (w 0x88c15d42d98c76 0xaee6938c1a8447 0x14cc63a82850d95 0x32f41c64315805e) (w 0xff218cc29303d6 0x2dc440b432f88aa 0xfcc6b681391046 0x88c0048a9f111a)))))) (q (q (q (q (q (w 0x2f245cb86cb18ea 0x376a09cc02f0a66 0x1b2c0d38d13101e 0x2fc21d0c02f0a66) (w 0x1ab4292850f101e 0x14cc5cb81390016 0x4e61d0802f0446 0x31d422d8a4719d5)) (q (w 0xebe01785330d96 0xf141e18a0d1769 0x8433d8a79104e 0x20ec5f0879704e6) (w 0x88c6b683af0eea 0x1b2c1a58c750c02 0x4e41d0802f0a66 0x36bc16f8e2687a7))) (q (q (w 0xbc299813907a6 0x234a09cc3a10446 0x4e424d8ca308b6 0x31d436583a113fe) (w 0x83c111802f0a66 0xf4e00588228273 0xe821f8c36b0d95 0x4e41118db7041e)) (q (w 0x14cc1d78dae8447 0x83c3228b97005e 0x373411143a18446 0x4e410783a113ba) (w 0x10b42178a988273 0x2f9c1b881c08447 0x35541118d288383 0x234c32c819e8447)))) (q (q (q (w 0x14b457d86ae833f 0x31d42eb8d128743 0xbcc11743af805e 0xe1c0e58dfb0512) (w 0x1be46a281c718ae 0x20a44198cff15a2 0xdd4666867f065a 0xebc54a871d195e)) (q (w 0x1b2c1a583a102c2 0x31d453f83150c5e 0x171401785330012 0xc5436583af079a) (w 0x83c01785330c3e 0x14cc10788910272 0x36da0b0c139005e 0x1b1c3658637075e))) (q (q (w 0x83c01785330272 0x18d463a416182c2 0x4e6017813902c2 0x22c1d88e23089d) (w 0xbc09c85330012 0x1a0c53e8aac8013 0x4e625d893e805f 0x5860c8818f059d)) (q (w 0x1ac20e3c6e110c1 0x125a107c6ad0cae 0x1b7c354422f844a 0x7bc5268b88862b) (w 0xe863f889c886eb 0xebe2a780090aa5 0x37421f9c4971351 0xa2e1c383890516))))) (q (q (q (q (w 0x277a1facdeb092d 0x16bc34843fd8d36 0x113e4f489b88817 0xc7c123820d047d) (w 0xf1a106c5750c9e 0xaac15e423f8722 0x360c5cf8944848f 0x17bc05643918dbe)) (q (w 0x118410f8ba2815b 0x4446688551187a 0x213c5378ba9014e 0x446240849e814f) (w 0x87e2da86dd18c9 0x2e4a229caf10945 0x114c04381ad07aa 0x292222dc4cf0902))) (q (q (w 0xbd422d847d9a12 0x31943498c910b5e 0x126e2678481181a 0x11f6267848108f9) (w 0xeb225cccc119a1 0x128c08980e500ca 0x16e42d7847d08b6 0x35fa266c481099e)) (q (w 0x77c03444d18542 0x11f408984d083bf 0x126c2dc86890b5e 0x16e423e845b099a) (w 0x261a089c8690b5e 0x12042fe44cd988e 0x13d662084cc89a3 0x141634c869b1379)))) (q (q (q (w 0x17f2287c1bf059d 0x133c2408b6901aa 0x116c23e41138226 0x114e0d6845288b7) (w 0xdf2289c8c716d1 0x34c45ae8def0cca 0x260c572897e8a33 0x350442288070d3a)) (q (w 0x31b428c8525939a 0x334425c8545196a 0x1b7c36884cf0902 0x146628e845b0756) (w 0x116c53083b30a49 0xc8a292ca490a3a 0xeac2928b5d048e 0x14642a881a906f2))) (q (q (w 0x1b4452486df0766 0x144c22d8a610796 0x1a5417a849b043e 0x44c42f84cf1502) (w 0x19c61c424790d2 0x114c25f4379875a 0x19da229c481098a 0x21414e82290b2e)) (q (w 0x39432180ab0aa2 0xf441d6806500ce 0x337425c837908a6 0x87c240886916d2) (w 0x91c05380411502 0x133c34a82f50dbe 0x44c42f849b0da2 0xf540438af0814f))))))) (q (q (q (q (q (q (w 0x14e42b040e588fa 0x87e1ac89668227 0x370a114c8a71355 0x3542123cc1d19b2) (w 0x69c181429d98d2 0x25ea1bcc3270642 0xcc411d44538d3a 0x116e2708cd08477)) (q (w 0x11f647c80091221 0x89a25ccc1f17d1 0x2b120f1c1e304a6 0xecc263425389a6) (w 0x1af4076851d14f2 0x2c5a289c359059e 0x297228cc063046e 0x9a2292c8fb0d36))) (q (q (w 0x302a131cd9f04c6 0x764525452d8d36 0x34d2299c1ef0526 0x14b447d45438b66) (w 0x151e34f83d28a5b 0x2c6bf82a70cdd 0x152452888c28a93 0x104447d454f85ee)) (q (w 0x2436b855196de 0x13ac2a145538016 0x156e43f85439186 0xc40158543001d) (w 0x153c469865914b6 0x2c2a9854905ea 0x134626784d0801f 0x150e36e8b491131)))) (q (q (q (w 0xf4a2a4c00f1816 0x2436b8b6f16f2 0x13441d785491096 0x15422a4c00b001e) (w 0xbaa2a7c00b0012 0x234c32c837b057a 0x1b8c2a782d50016 0x20ea007c00f0a92)) (q (w 0x2e1c41c454988ee 0x3894657454f8016 0x37ec16a87e10a9e 0xa722a7c8c30016) (w 0xc4004808b0232 0xa7644c81198016 0xb544b584f30d1d 0xf6425586a30fc2))) (q (q (w 0x23ec14e8c0b0a92 0x1b74005854f0232 0x169c045852c8233 0x22243f0429d8232) (w 0x11dc41d83bd033a 0x16d46fd800f10ae 0x2c08c85a70eea 0x200c1674119853a)) (q (w 0x1f8c0e4878d1c1a 0xf643d480f70fbe 0x2d840ec8a56833b 0x6743e88c911bf6) (w 0x1ab45ba832b195e 0x13443ba883b077a 0x215c0058a750dae 0x462007c119001e))))) (q (q (q (q (w 0x156c0078c0b0a86 0x3e00580310056 0x2c2fe84870a59 0x46429c88c28233) (w 0x2c01888d3098e 0x46426a88c28233 0x108c2a388fa8233 0x2c01886590012)) (q (w 0xa762118546833b 0x7bc21844778cb2 0x19440d88cf28863 0x1b1c1a58601071a) (w 0x1e1c410879d0d96 0x12c428e82d10f12 0x230c36c84310e46 0x3408c883b0526))) (q (q (w 0x1dd40f7800b001e 0x7641094431833a 0x13460f787891566 0xdd2279cbdf0b11) (w 0x147427987e9039a 0xd5436486cb0c02 0x32bc26882cd0696 0x3f407f87d11572)) (q (w 0x9cc0f7843101ee 0xa4c46186d90f2e 0x6743ba81191076 0x676005800f001a) (w 0x6740e6cbe10821 0x67600488fb0016 0x1e343b38b99059d 0x12cc3ef87e30392)))) (q (q (q (w 0x21fc3ba80f7077a 0xbd42dc85af10ae 0x46441d86930d1e 0x10c61de8b1a86eb) (w 0x1f4417f8c910305 0xac46982af06ea 0xbec34941838016 0x6743f28183195e)) (q (w 0x60e46186d90016 0x7242b986470ecd 0x2b5c3ed87df159a 0x1dd41de83a50f52) (w 0x2c007800d007e 0x234c55a885701ee 0x1dd2007c1191076 0x3c6fd8381053a))) (q (q (w 0x19646578ab510ae 0x23ec36c803111a6 0x20e408c883b0012 0x13bc3e8800b09c2) (w 0x230c0c184eb10fe 0x2dac5cd8b0e801f 0x20e4064887f074a 0x13ac3e8800f0016)) (q (w 0x1b640c184e109de 0x1c943f0400f9186 0x2c34c869d07a6 0x3e0078c0b1186) (w 0x466007867b1b6d 0x131a0c1c5ab0421 0x234c26984c10a4a 0xbaa0cec00b0062)))))) (q (q (q (q (q (w 0xd2c1ac883710f2 0x2c6bd86bd0423 0xa7635a88d30cb2 0xc432c81831ab1) (w 0x2c2e441838016 0x6043e643758d6a 0xa743f0851d0d36 0x18042c5863f0d3a)) (q (w 0xb2c1be83750016 0x15b42bc41818d6a 0x6046ac83758016 0x4644138a7b0306) (w 0x12b40fa85908303 0x66453c85830892 0x182414e82cf0d36 0x36dc00587970042))) (q (q (w 0x1f820c1c359001e 0x1306005869d05aa 0x6043ba8183079a 0x29ec41781c91186) (w 0x60608c8827141a 0x20e20c1c4c11185 0x1ac424185e9065e 0x1f341758afb17b2)) (q (w 0x147434d819f10f2 0x1a7414e856d0fc2 0x1964300863f0c82 0x1e5c139802111a6) (w 0x3c6db86b50416 0x209c53d882915a2 0x60c0c088370232 0x17e42ea44c18016)))) (q (q (q (w 0x147457d86b108e2 0x30a43ba8609053a 0xdec00580310cb2 0x31cc5d3437b8d6a) (w 0x1f3443c837b16fa 0x1a7428e869b0fc2 0x30a43ba8609053a 0x1964260869907a6)) (q (w 0x209c53d803111a6 0x340c088370232 0x30220c0c00b0306 0x2a6c0b48063067a) (w 0x60e0058caf097a 0xbac17982bd142d 0x196414a832d05d2 0x3c6db834b11a6))) (q (q (w 0x1b5446142958016 0x1f8434f83d30bca 0x2c00488fb052a 0x161214ac1811816) (w 0x32bc00581830726 0x60c0cf82968307 0x302c004820b052a 0x230a0c1c34b0302)) (q (w 0x60460582959b3e 0x230a15ec32b052f 0x29e219ec83b033a 0x235c6498449089a) (w 0x4fc0f982f9195e 0x47c21187d10eea 0xb3c60883d30142 0x234c32c869f059a))))) (q (q (q (q (w 0x1e5c01582730042 0x2a0c05d800b0062 0x209c506882915a2 0x23ec5b981710362) (w 0x64c0c08c0b0012 0x1be40c183870712 0x3c6db867f1066 0x2d9c09f42bd857a)) (q (w 0x2ec41982f30df2 0x33fc5b9867f0fa2 0x2f843f0819f065a 0xac46982bd106e) (w 0x36dc0c1820b0016 0x4fe0c08c0b001e 0xb3446b81f31acd 0x32c5688a0d0df2))) (q (q (w 0x20a441388331532 0x1dd433f8b7318fe 0x196434f83d30846 0xc43cb82730042) (w 0x2447d81830016 0x3c6db81811816 0x1f44502833c857b 0xe9443f833f194e)) (q (w 0x209c54187d70926 0x2dcc33f80bb1052 0x32bc0078db7027e 0x23ea09fc2bd097a) (w 0x60460580090d46 0x4fe005813f0fc2 0x2dcc33f81671051 0x2f843f0819f065a)))) (q (q (q (w 0x1e5c010813f106e 0x3c6db820b0016 0x73209fc1811816 0x302c00488fb0016) (w 0xe0c357419f8302 0x25941c4832b0562 0x230c36a80c90922 0x209c50682cf159a)) (q (w 0x1be446b8a210e8e 0x19fc4148ad11066 0x60c0078db7033e 0x2c13987970a2a) (w 0x2447d813f0a2e 0x20ea0e6c1811816 0xe9407e887f033a 0x73415b8497044a))) (q (q (w 0x2c3cb8021059e 0x4fc46185170306 0x604605800911f6 0x28344148ad11506) (w 0x36dc0cf867f104e 0x29fc2a34021801e 0x230c36a8021195e 0x604605800911f6)) (q (w 0x23ec5a684108043 0x604605800b0012 0xa5c19f8410827f 0x302c00488fb195e) (w 0x230a0cec00b0302 0xac469814109c6 0x6c400580211072 0x12cc3f48774833f)))))))) (q (q (q (q (q (q (q (w 0x2a9405b883b0846 0xb2c4618be10daa 0xc14687811f0366 0xa340e9819f0fa2) (w 0xe2415982270176 0x2ccc2e382b5070e 0x9cc46986590656 0x60c01887970056)) (q (w 0x20a456880211072 0x20cc37c88270fae 0xabc09f800d0cf6 0x2c0ce800f1b6e) (w 0x302c14a81811816 0x9a446140218302 0xac55385468057 0x84a015c00911f6))) (q (q (w 0x2f840f782cd06fe 0x1a8c5598a0d0fc2 0x764159882f104e 0x37ec0158caf0d02) (w 0x36dc00488fb0042 0x20a4568800b001e 0xae0078db70d02 0x209c50681ef1b21)) (q (w 0x37ec0158c0b0d0a 0x2de0078db70042 0x34320837b05d5 0x20dc2be88d30cb2) (w 0x209c53d869907a6 0x21e40078db70d0a 0x1f3405b869d0fc2 0x2c0158c0b0d36)))) (q (q (q (w 0x1abc1a08278827f 0x4fc2fa86e108ea 0x1f84010869907a6 0x1a6c3e6804b0d3a) (w 0xac007800b1816 0x12e43f88c30afa 0x12c58686b70ecd 0x209c3eb882f0392)) (q (w 0x36dc0158c0b0d0a 0x8dc5dc404b801e 0x2d74193813d0276 0x161420b85070612) (w 0x18241e685f5063a 0x17f428e86bd0c02 0x121c175888104aa 0x1f8443c804b1076))) (q (q (w 0xf4c34d869d0f9a 0x15f446986590d32 0x302c342882714f6 0x3c6db80210056) (w 0x12e00580b7106e 0x12c01586b91815 0x209c53d829c816f 0x36dc0158c0b0d0a)) (q (w 0x12c35d80b7001e 0x1f82015c02b1816 0x1dd2025c3530422 0x356405bc02b06ea) (w 0x17bc2f88d74827b 0x3434d8a431696 0xe9409e86010c3a 0x1dd4005879704e6))))) (q (q (q (q (w 0x20844148a830056 0x37ec6ac8119105e 0x4f60078db70042 0x1f8428e833b0f99) (w 0x2c34e829d0d36 0x356408c882714f6 0x4fc3008c28827f 0xc409e8839027f)) (q (w 0xac3ba800b0cb2 0xc409f413d9ab2 0xac3ba800b0cb2 0x18042bc413f9ab2) (w 0xac3ba8d590ada 0x94467141818016 0x345a58c590446 0x354c29380b70c3a))) (q (q (w 0x147446182531076 0x4fc41c8181053a 0x1e5c139813d10fe 0x20bc41088291506) (w 0x20cc37c882714f6 0x36dc0108dfb0232 0xac3ba804b001e 0x3564005865911a6)) (q (w 0xac23b8774801b 0x2447d800b0062 0xaea005c00d1816 0x1b7c68f400f8a72) (w 0x1ab436886df139a 0x18244df4021867e 0x2a015c6bd0d36 0x225c5bd804b86e6)))) (q (q (q (w 0xc0434940b790aa 0x13ac69f811d055e 0x1a8c4c641198dbe 0xc042d7808b027b) (w 0x25845978aff0d26 0x283408e848f16aa 0x2cbc57f86ec827f 0x2d544ba8961027e)) (q (w 0x1ddc50680c9055e 0x1794584877f1516 0x46436f86ad0656 0x2c29e88908233) (w 0x9c16888a8827f 0x3845e34181804a 0x6761778c5a8307 0x26aa0cfca890d9d))) (q (q (w 0x1a7435189b70012 0x40403983c8839b 0x3432039c4b1095e 0x189c00542118ada) (w 0x120427c42238c52 0x2a12ac4a9094e 0x1fe03f80830102 0x2064de8109137d)) (q (w 0x1fa041c1af17ed 0x20c37442738916 0x2a041c0310b4a 0x9840f042798c66) (w 0x36606c807e852b 0x26f214bc69b1259 0x1a7c4eb429d8d32 0x153400542bb937e)))))) (q (q (q (q (q (w 0xdbc1b6800a857b 0xcee5158950863b 0x26a0eac1d50645 0x17c4106409b8556) (w 0x2b1c4e6420d994a 0xd9c0e8433d8b72 0xdd60d7800a83a3 0x106a1bdc48900fd)) (q (w 0xe0e2f085e7086a 0xc9a1c9c631185d 0xe7451043c98546 0x37e432643cd8dd6) (w 0x32346b343d38c16 0x55c65f44118e1a 0x1884311800a82af 0x6b60d6800a8847))) (q (q (w 0x2a155c2ab00fd 0x11841d744358a7e 0x1b4436586c91aee 0x10d629e8434889b) (w 0x37606e82ef0585 0x2a152c2a500fd 0x11de44b885517e6 0x3322244c06511e5)) (q (w 0x22b403b448b9846 0x2e3c4c044bd91d2 0x6bc36344c196f2 0x34ec4e144d18d92) (w 0x10d46cc44f38a0a 0x24260450798c6 0x21945a285f50a2b 0x1b744328c510dba)))) (q (q (q (w 0x2e403f4525968a 0x14b61a9897a8173 0xb7c28380a90095 0x141e28a8d5085bf) (w 0x1bda28ac6a31375 0x6ac26345438a4a 0x5560aa8adb0646 0x2a0d5cb231319)) (q (w 0x240a191c6350c6e 0x12240de45478a96 0x6842b241bd8aca 0x1b1a0dec1bd0343) (w 0x2bc0b444898a72 0x9fc3de83290686 0x11846bb863d164e 0xa9c1b583f10d92))) (q (q (w 0x16e456380b0815f 0x17ac4d588e7131a 0x26ec15d856f0136 0x10c20b4c4c10d3e) (w 0x26ac226898d0696 0x126c2a18c0d0452 0xaec0b4899d1922 0x26ec27986d1015e)) (q (w 0x24e20b4c4c10d3e 0x26ec4a88169149e 0x130401082bb0d3e 0xfc62428df482d3) (w 0x13cc3688533127d 0x844ab85250576 0x10d405844318982 0x1b2424dc36d089b))))) (q (q (q (q (w 0x130427986d11416 0x2c605884c08a67 0x2b1a1c5c3ff0715 0x17a447389930b72) (w 0x14cc30080b1062a 0x10c42b7809b1362 0x1a7c4e7896d1346 0x1b441f88525015e)) (q (w 0x5a204dc4c109e6 0x26f44dd89670c06 0x13cc36880af0576 0x1fc04d85250982) (w 0x2c61b7800a8137 0x5a63658add05b2 0x13cc368809b0936 0xbfc20542bb8982))) (q (q (w 0xaec5b2844c85b3 0x13cc368809b02d2 0x1e4c3dc409b8982 0x20b435684e916ba) (w 0x246a883110762 0xbd468b409b8136 0x2c0c12d8c3882d3 0xbd45fa80411a22)) (q (w 0xd644ae42bb8b5e 0x27fc15480828623 0xf4463081af0f42 0xc2041c4dd13c6) (w 0x19cc3d040318fe6 0xf4401881af0106 0xbdc26e8c6113c6 0x41c262403186f6)))) (q (q (q (w 0xb2041c07f0b1a 0x37c254402d820e 0xbde0708d18820f 0x217400586310ec1) (w 0x1b2431b843487e3 0x4fa1ffc6d90d96 0x1b641ff836f06da 0x21541b9813e86df)) (q (w 0x2c3407b891c827f 0xdce492889f0962 0x1cc2188c311128d 0xf44f3440b8a46) (w 0x27e04f807e8863 0x1fa154c2a900fd 0x2ac03f444d890a 0x5960b2807e8157))) (q (q (w 0x1fa069c0d300fd 0x34403f40d581aa 0x57e0af807e81a3 0x1fa0acc15900fd) (w 0x18bc5c1407f81b6 0x676150819c81b7 0x2baa0e8c2a703a1 0x1c9404d44858012)) (q (w 0x37615080dc8937 0x1662299c37b1b81 0x2464f45498596 0xdce25583728a9b) (w 0x832057c009015d 0x161c06b420d80a6 0x153e26b8c6081af 0x11e422885371779))))))) (q (q (q (q (q (q (w 0x15cc0e983cc88a3 0x10d436543cd8aea 0x11e636a813f10aa 0x104439587ad00e5) (w 0x15dc2f880ad073e 0x33840ec84bb16b6 0x14ec085825280e7 0x104623483e68217)) (q (w 0x154610082a905d5 0x359c1d380f90949 0xe5418f8dd512ee 0x15cc70a8d9110b2) (w 0x2b344108a0d0df2 0x20a441788271066 0x11c40b6867d1676 0x180430785090bd2))) (q (q (w 0x91c6a08aad0ada 0x23a44568e251306 0x1ad46a882cb10d6 0x7e2284c97d1882) (w 0x364438b831f0976 0x20cc5668a0d0df2 0xd6433e8829104e 0x378c1e645538c12)) (q (w 0x12f438b80f9031e 0x22b42a987590eba 0x183c1ac886b11d2 0x2b3465288330df2) (w 0xd8412f867d1052 0x14244a482cb1306 0x354435983590d7a 0x1ab212fc97d0d6a)))) (q (q (q (w 0x38245a781870aae 0x2b342b9839517ae 0x11c40ab867d1052 0x55e24185e90bf2) (w 0x279420b8df71291 0x33e225ec0bb1b76 0x120c56984a30aae 0xcac3548483097a)) (q (w 0x31044be81570d62 0x55e34e86b51aa2 0x1cc4ba84311265 0x32a40648a431236) (w 0x3b42f787051c1e 0x25e44af87d9065e 0x1574297855704be 0x22b434d8c410a3a))) (q (q (w 0x2acc541886b11d2 0x209c3eb8a7b105e 0x2b4422a8acd194a 0x1b844c1867d1052) (w 0x2c7c0b340738d3a 0xcbc2f787051c1e 0x21ac47488ad0d36 0x11545668ca51506)) (q (w 0x260c33e882915a2 0x26146fb89490dc2 0x144a218c69d062a 0x10c44bb44bd8c12) (w 0x2b3c62045098d3a 0x3104243850d1856 0x246c1d287528a27 0x144c26984d712ea))))) (q (q (q (q (w 0x32c3d745138d3a 0x3d63b980f48aa7 0x9cc0398cf90861 0xcac59d85e90d5e) (w 0x31fc54c8167044a 0x154c47488ad092a 0x354456889871506 0x10c633f88290012)) (q (w 0x383c0ed8d4d10a5 0x23a44bd80f50862 0x2b442a98acd10d6 0x156e33f88291506) (w 0x1f6407e847912bd 0x1a6c27f822f130e 0x22b42ad8553056e 0x20a45688a8311d2))) (q (q (w 0x1f0418744ff8cf6 0xa443f586530c9e 0xa46707851b0be2 0xa440b684711c25) (w 0x260c4c38c410d36 0x23a453f8e250daa 0x2522148c97510d6 0xe94248829109fe)) (q (w 0x19ec4178821072a 0x1a6c1348986861f 0x15cc2f4824f1c1e 0xc3c0ff857709ff) (w 0x23a433d8829159a 0x1de4354430f90d6 0x261c03985128ab7 0x27e2039c55b0daa)))) (q (q (q (w 0x2c146fb82910bd2 0x121c2978ca319f2 0x29fc36a89871882 0x25e424780731292) (w 0x2b3427f4073861e 0x2d6c33d81ff1052 0x1ce43588e900e6 0x261a27fc9f50ee5)) (q (w 0x2524004852f0a26 0x225c0dc8a948a27 0x261c36a8539001e 0x257a007c5131882) (w 0x29436a80b701de 0x383c34d8501130e 0x2e2c0bd824d045e 0x2524007891b07da))) (q (q (w 0x2a0c56888210522 0x25d433d8829105e 0x25e41ca83a50922 0x123c27f830f00e6) (w 0x19e443588e9115a 0x1aa40c38470801f 0x1d1a039cce70d5a 0xe2407e81b7079a)) (q (w 0x1be459c8a45059e 0x20cc0ed8acd141a 0x19f459d8829104e 0x2de43588e9115a) (w 0x246c2a1811912ed 0x2dc4c28e230716 0x29fc4a485931266 0x257c356832b1306)))))) (q (q (q (q (q (w 0x3be4bc80b788f2 0x1b1c36485390696 0x9a42f4847102da 0x29544bc417b8132) (w 0x243c0bd80b70d8a 0x246a05bc34b06ee 0x25dc045811905b2 0x31042c9845b1266)) (q (w 0x2dc1ff8987048e 0xcac0c381851292 0x17a436f86ad14fe 0x5b42fa89830bee) (w 0xcbc4bb40b788e2 0x23a4456869b02ae 0x19f44148ad110d6 0x34a4300817a8233))) (q (q (w 0xf4c59c84a5084a 0x35c460d897f12f2 0x25240ed8119130e 0x5b447488ad14fe) (w 0x7244108b3b08e2 0x15cc4138a0d105e 0x260c33e8829159a 0x2dc4c2895f0bea)) (q (w 0xe9c25241198bd2 0x21644bb819900b2 0x91c0ab825f1c2a 0x257c47488ad130e) (w 0x29ec41788211676 0x20cc37c8827141a 0x19f44148acd0ae6 0x3c6d3417b9306)))) (q (q (q (w 0x15cc54188e9115a 0x29fc4a48829159a 0x5b40bd86d51676 0x17d433e85e908e2) (w 0x3ba0dcc0b7130a 0xd2c0dc897700e6 0x26140bd86d50232 0x5b42fa85e9016e)) (q (w 0x287c5b9407388e2 0x252437d82a11676 0x55c4bb800f0862 0x261c62085f70bd2) (w 0x2daa05bc07308f2 0xcac4a480191c32 0x29fc48d89770116 0x1b7c3098a3d0d5a))) (q (q (w 0x261c62080b7130a 0x1aa4039c07308f2 0xabc38f8508816f 0x10f4239897481df) (w 0x3c54c8395074a 0x25246fb841712ee 0x2dc0ab86b101de 0x31040398315130a)) (q (w 0x261c0398268801f 0xa62007c507001e 0x3c4be40738b6e 0x3be09f83fe816f) (w 0x4661e784871825 0xbaa09fc43708a1 0x12e415d417b8cc6 0x6636f80188373))))) (q (q (q (q (w 0xda117c61714e5 0x10bc21383cd18de 0x76c2bd403780a6 0x1312126cb1d015a) (w 0x1312016c37b005a 0x14ec005425f86f6 0x10d436342918a6e 0xaf214cc6db1806)) (q (w 0x7640d142bb8a96 0xaf629d88108347 0x13b406981050285 0x2c436542d9807a) (w 0xcbe34e80b6861f 0xf3627585b90ca9 0xfb649080c91339 0x24821ffc36f0135))) (q (q (w 0x13bc00486a3165e 0x1f8c3c683ff016e 0xf843238572884f 0xf861d283bd0ece) (w 0x724213896312c2 0x1f6c3ef8acd15ea 0x4f2213c4e109d6 0xdcc28e88051616)) (q (w 0x13bc2758a87084e 0xffc05b80090db2 0x2674300817c827b 0x1a8c36388f9131a) (w 0x147409e8acd15d2 0x2a1c36c842706e6 0x13ac27083ff016e 0x2428a800909de)))) (q (q (q (w 0x4f629283ff016e 0x1b6409e80ef0135 0xffc05b84d5039a 0x4f6711809a81df) (w 0xdbc00740ef81de 0x2a1b7c09b0d46 0xdce62584d11bd2 0x1b24363836d0869)) (q (w 0x109e36c837287ff 0x228416787ef04b9 0x10be497893111ba 0x245f7836f12a1) (w 0x19b4076809f085e 0xfdc20084a90282 0x5b40dd81870ad6 0x9a419585e908e2))) (q (q (w 0xffc05b80090d5a 0x2824180834b0caa 0x3bc34983cd084e 0x16fa04fc09b0db2) (w 0x3bc32a813d0a4a 0x243c0de43cd813e 0x1bf449041bd8d9a 0x7360e680090d46)) (q (w 0x240e6836f12cd 0x6f428e8539016e 0xffc1e685b50716 0x3bc32a8427027a) (w 0x26a04fc09f0db2 0x27e04f86d914fe 0x4f621a86370135 0x68400586350135))))))))) (q (q (q (q (q (q (q (q (w 0x3bc36c86cb050a 0x27e04f813d013e 0x361a077c60d0b99 0x4fc434413d8ada) (w 0x135467381350ad6 0x17a418a413f8dbe 0x1e0464b83908343 0x26a40d08c7d1002)) (q (w 0x26644ae894503b2 0x135436f8d85013e 0x68424d832e8343 0x135436f8693027e) (w 0x20e3388082827f 0x4fc26a86df1571 0x16340558676827f 0x3194240813f01ca))) (q (q (w 0x28cc24588688157 0x4fc5b480ab057a 0x2ae26a8c650902 0x28cc2b58c2308a1) (w 0x4fc26a886919ce 0x120405588ef0a76 0xaac1bc40ab8dbe 0x2e9c28c82370682)) (q (w 0x291428e894f090e 0x209c53d8a0d0d7a 0x25444a4856d0cfa 0x245c34d869d146a) (w 0x1ad41888cb312aa 0x2fc19d40e5928e 0x1a4c2df865f0dae 0x253c26781110d2a)))) (q (q (q (w 0x255448b894b0702 0x2fe4a3892f0602 0x25646b986d112b9 0x139434a86930b66) (w 0x251c4aa8301017e 0x27c51540bf925e 0x2fc045895112a6 0x1a542758952817f)) (q (w 0x27c4a941118b5a 0x25441d8832e8343 0x123c0d0895d0d36 0x254442688fe837b) (w 0x25744a9869b09c2 0x6f44a681a10222 0x23aa05fc301017e 0x244ae856d1b0e))) (q (q (w 0x253c0048a35090e 0x2451a411192a2 0x8ec14541a192a2 0x1114212894913d6) (w 0xecc1f283e30556 0xd8c14781e50b4a 0x283437c8d91182e 0x209c4198ab315ea)) (q (w 0x229401a8685105e 0xd630088e110c6 0xd44a584d312a5 0x4440d0856d1602) (w 0x25740728311122e 0x24bc4a389510012 0xd64a780bf12b6 0x245c00480c512b9))))) (q (q (q (q (w 0x254401a8aa1128e 0x256a01ac0bf12b6 0xd2072c0bf1542 0x29b44f641119456) (w 0xd408889530daa 0x68621a830e8223 0x1b541ff86390c76 0x25245158953037b)) (q (w 0x251c088894f165e 0xd60728035122e 0x1e8a072c467128d 0x2522088c2d50bca) (w 0x255436a81111b66 0x25544a380e512a6 0x24bc05f895b006a 0x3941888cb281cb))) (q (q (w 0x2fc4ad803512aa 0x2b8201ac947125e 0x16c458140bf8b62 0x4460b1846281cb) (w 0x143428884590015 0x12a2088c1110cca 0x2b7c4ea416387d2 0x2a0c1fa8576839b)) (q (w 0x18144de428b959a 0xd9c005428f937e 0x22a180c32106d2 0x1c94007430f905a) (w 0xc5604d809f1892 0x1c94275830f0999 0x6636f80190136 0x69212bc2570bc5)))) (q (q (q (w 0x2594120816f0466 0x61c3a287710692 0x6c40a08a19000e 0x7ac1c280ed01fa) (w 0x91c4db8a2703ce 0x184c277813f12e6 0xb8402d8213125a 0x2acc506878f0f36)) (q (w 0x1df43bb8ad11482 0x257414981d91886 0x1ab453f80b70656 0x224c46a86df0e4a) (w 0x644cc89450086 0x1e322809b0b8a 0x2734003852513bd 0x144470f8110800f))) (q (q (w 0xaf200cc27302ca 0x80c00584d706f6 0xe2021c10d05d6 0x7645ee870d0e0e) (w 0x16e24184f28073 0x2ec5eb811b1351 0x2b442798c97056a 0x173c59d8829072a)) (q (w 0x171448888d50cfa 0x2cf44ae41118bd6 0x1b944f089df0222 0x276c37285e48223) (w 0x176c41441118222 0x23541128d8a827f 0x31e45948acd1222 0x278433f882915a2)))))) (q (q (q (q (q (w 0x2b4415a80c3130e 0xcb44f0867f1052 0xe545c64141930e 0x2ec6248bd71956) (w 0x20a45668ad1056a 0xcb40a089a90cfa 0x261c37289e112ba 0x29fc28341418222)) (q (w 0x50408886e502df 0x19ec53b86528223 0x19a43e48c5a8283 0x2bd468241a58542) (w 0x134c08c41e7905e 0x33742a68d788233 0xc544e68df109c2 0x1c9426641eb939a))) (q (q (w 0x7ac04589cd0136 0x8ce36f8690844b 0x1c11285af139a 0xcb424d8986844b) (w 0xbfc4ae892d16d6 0x1c3b4822505f6 0xcf40f589a9139a 0x2ff41734007800e)) (q (w 0x24220f5c56d0b4a 0x2c4c47685a90282 0x23c40f88093012a 0x2b2409688d901c2) (w 0x20a44188acd1506 0x82c00d80910d02 0x89605d8c83011e 0xb8633e8abf16a5)))) (q (q (q (w 0xc86163830f8656 0x320c0e58225054a 0x20bc559820b0036 0x1a7400342258cfa) (w 0xcf636f88fc8677 0x894486836394fe 0x23a439288fc86df 0x6c3b18ad11886)) (q (w 0x2434105836f11c2 0x299c6764225844a 0x794108436f921a 0x19f44178ab3042e) (w 0x24341128093011e 0x176410b42118a4a 0x20bc4108ab319e2 0x15b4049808f0cfa))) (q (q (w 0x8961088909044a 0x207c5a984990ca5 0x6c55987650f3e 0x24241058093012a) (w 0x89448683630422 0x19f40fd8c828423 0x8961958b5283f7 0x37f41ac869f08f9)) (q (w 0x89416082ef11ca 0x2b2437c812d11b2 0x24433d88311066 0x1ac1088887011e) (w 0x1bc024806d008a 0x89619080bb008e 0x844112809b1219 0xc86108809a844b))))) (q (q (q (q (w 0x8941b1c8e106de 0x8940e581fa844b 0x141a0fdc321121a 0xd8c0fd82110546) (w 0x84634d891083f7 0x23a20f7c1ef11c9 0x82c00d80210d3a 0x1824678881f0eca)) (q (w 0x7ec3e185251212 0x11c03780450092 0x27c488806b00da 0x27c47e401b91fa) (w 0x6c1b740219222 0xbbc09688d8844b 0x2b2416382c10176 0x19f417088310656))) (q (q (w 0x6c486808f0122 0x238464181cb0542 0x6c533890c85c3 0x85c17081ee8037) (w 0x24c04782250036 0x11402481fb0f86 0x1ac036804700de 0x276076809c8037)) (q (w 0x23b433d83a503cd 0xb6446e41e791e2 0x11e448241ef8036 0x7bc0f341fb9222) (w 0x79a0c1c18303cf 0x2cb20c1c183089a 0x169457083b30b62 0x241448082010ada)))) (q (q (q (w 0x23c04a86050c12 0x33c4300801b11ba 0xb0a0f3c82115ea 0x2b2409680bb061e) (w 0x23c04886851062 0xa8400d88dd05da 0xdec25f41ef91b2 0x60c47e42178796)) (q (w 0x6c46e82ed03de 0x7be35088868307 0x23f40f38a1b03f5 0x79433f882f0392) (w 0x6c46e82010f86 0x11c03780450092 0x23f20f3c06b00da 0x2d4c19688e905aa))) (q (q (w 0x238433f88330df2 0x79c48441fb8306 0xbcc04e41e783f6 0x23c04882e305d6) (w 0xa9c0f3801b11ba 0xe34196834b11d2 0x20cc56486f916a6 0x60c470867f1062)) (q (w 0x1a204ec0930122 0x2d746cf418382b2 0x1a0c55f8dfc83cf 0x194430083fe83f7) (w 0x23a448888210daa 0x19f41a68359105e 0x2394049809503f6 0x25648488fd013a))))))) (q (q (q (q (q (q (w 0xa64601862b0341 0x2640f741a18db6 0x11402381a111d2 0x1bc036806b0092) (w 0x7ea022c0950dc2 0x2394022891106b2 0x34a2022c8fd013a 0x8448640478c06)) (q (w 0x36344784049808a 0x1e1c06288f5014e 0xd641c6879d0e6e 0xbd447088d911ca) (w 0x23c04882fb05fe 0x2374022890d0126 0x23f2024c0490036 0x243402485af0466))) (q (q (w 0x6e00d88dd008a 0x22c47c809f0421 0x23f4022890d0036 0x243434d80208037) (w 0xcf46614021808a 0x8447c801b0136 0x284a00dc045121a 0x8600d80110046)) (q (w 0x6c0088cd70075 0x11615d83648023 0x2aba024c0670f75 0x1ae2d48afd04ee) (w 0x2bb2036ccb71141 0x1be46880270052 0x22b2045c09f1181 0x1b7c460408f8d3a)))) (q (q (q (w 0x24e33d88d08123 0x22b204ac09100dd 0x2a415d409d8d46 0x29e01282d0813f) (w 0x2e441788aab0775 0x1e3401380a68153 0x22d452988b083df 0x2a455584d90396)) (q (w 0x7bc45482f115aa 0x25427888b90afa 0x161c4028acd101a 0x22d2054c06f114a) (w 0x22c40f7caab192a 0x22940548c7705f6 0x1bc04a80230052 0x202c53584f11172))) (q (q (w 0xa40f740a98b0e 0x22e403780950046 0xbd40c041ef89e2 0x2ffc0f788b083f7) (w 0x25427888b903f6 0x1e344058a6b00de 0x2a40368587101a 0x8c2c3880d0ed6)) (q (w 0x16bc34b406d804e 0x1bc0d188a080df 0x13745c888a9114a 0x9c01180250062) (w 0xc603688c50122 0x319445487331169 0xfc2d781b9114a 0x2440138023004a))))) (q (q (q (q (w 0xc444e806d118a 0x2b6405588c08063 0x23140488c7b099e 0x13545a0403f80da) (w 0x1dac5bb88c1119a 0x22d41d283e30f7e 0x22c401888a1007e 0x8c014809118f6)) (q (w 0xc603688c5004e 0xf8c3db87d719c9 0x22d40118029074a 0x233201fc0311172) (w 0x2ddc450406f8a4a 0x230427081690123 0x9c0118b7f1152 0x1bc01f806d118a))) (q (q (w 0x9425a87df1566 0x25601480311172 0x8c27088750121 0xfc03688c5004e) (w 0x32d4286406f80de 0xf8c3df876b00de 0x37c4241845b072a 0x147429088bd1182)) (q (w 0x8c014811d012a 0x235401f80311172 0x1a6c45e40318116 0x13a436f882d00df) (w 0x2354018889d007e 0x2302018c8c10116 0xc445885ad158e 0x2342018c06d118a)))) (q (q (q (w 0x12ac01fc03107f6 0xf3c26d802c8117 0x2461bd874c805b 0x24445883a514d1) (w 0x231401180290a72 0x22d401888d100da 0x60204ac08b1172 0x2302054c681141e)) (q (w 0xa464a4095812a 0x283405340ab8046 0x1ba053c027104e 0x307c1bd84c90a82) (w 0xd9c1b4800b07a2 0x4a20b4c06d118a 0x5a40ce889d0666 0x2b2404a88d5004a))) (q (q (w 0x2acc10a81cb1062 0x22a40118027105e 0x25446a808f014e 0x8c0128cfc814f) (w 0x29c65c88a482d3 0x234433e882f1566 0xc446883fb0062 0x24e0188092814f)) (q (w 0x22c20c0c35905a5 0x1f5c207802d0156 0x2314417882715ea 0xb604988b500da) (w 0x283401380250301 0x25446a867f104e 0x1f12049c03111a2 0x2e8c0f585370446)))))) (q (q (q (q (q (w 0x2ac45883cf0122 0xa845f48bf9022a 0x24c454820105da 0x2b242078169114a) (w 0x209c4188af50fae 0x227433f88c1105e 0x25405388a1005a 0x234403688c5116a)) (q (w 0x307c537402d8062 0x24e03688c5005a 0x16842b686991191 0x1b446285b10402) (w 0x6c40b18562812b 0x4a4095851d0176 0x137c3eb8ac9096a 0x19fc46088271062))) (q (q (w 0xa45d882f3113a 0x23440168023004a 0x1b446282a90062 0x22f2053c0931172) (w 0x2b2460a8129019e 0x137c41388310fae 0x9401488c10cfe 0xc4468802d0046)) (q (w 0x41444e40ab9172 0x24c04a80a70156 0x158c09784a88127 0x1194460851d09c6) (w 0xf8c1f284b5072a 0x20bc4138af50fae 0xa408688b90cf6 0xc44688023004a)))) (q (q (q (w 0x339c01f4095805a 0x20c456481290176 0x25444e86851182 0x22c40168023004a) (w 0x25601888d10126 0x22f2053cce70059 0x29c45c8c1517ae 0xf8c09483950176)) (q (w 0x8c01280291182 0x1f5c4178af5005a 0x19f44188ac9104e 0xc446880931162) (w 0x2ec4153808e8127 0x254049889d05e6 0xbda047c06d118a 0x32e410a88a50396))) (q (q (w 0x8c33e882f1566 0xb401888d1004e 0x46403740279142 0xf8a036c06d118a) (w 0x2ec4178af5172a 0x1b44588acb0d0a 0x23042658027113a 0x228404588b916a2)) (q (w 0x8c0128029011e 0x8e016803111a2 0x22f401684850139 0x230401188d50012) (w 0xc446880a9007e 0x9635189868047 0x214a013ca7f0a09 0xe4c13c4029872a))))) (q (q (q (q (w 0x16c42b683f0805b 0xfe1bd848c8063 0x2c72036c01b0fa5 0x6c510406f8036) (w 0x23e00d870c8117 0x1c4202ac01b00a9 0x6c37840938036 0x8c00d8076812b)) (q (w 0x8c00d870e80ef 0x8c00d83ee813b 0x6c0118714814f 0x8c00d87188153) (w 0x8c00d89ea8157 0x4160118a18819f 0x1fa208cc0230ddd 0x8c6d3412b8036))) (q (q (w 0x6c19c412f8036 0x6c01184a482c7 0x8c00d814c82d3 0x6c0118590829b) (w 0x6c0118a8e8303 0x6c011825c8347 0x7ae00d8e0e8373 0x46e00d80230235)) (q (w 0x2320bec01b02f9 0x228a046c0230036 0x6c63341ef8036 0x35e00d80d683f7) (w 0x104a05ac01b0169 0x8c0b342118046 0x8c18c41678036 0x6c03e42158036)))) (q (q (q (w 0x8c143407d8046 0x8c00d84068447 0x8ce00d829e844b 0x976011801b1acd) (w 0x9e600d802305b9 0x8ea056c01b0159 0x6c106423b8036 0x8c00d80ee841b)) (q (w 0x93600d824c81df 0x8e011801b006d 0x15da00dc01b0071 0x21ec0be4037920e) (w 0x5f6082806e8073 0x2632143c69b000d 0x160214cc9bb161a 0x2c214fcb810256))) (q (q (w 0x35845bd86370c6a 0x27841af89d48163 0x2c1b48a9a85a7 0x165410342d9854e) (w 0x315436782eb05da 0xeac66941338266 0xb8627384a885bb 0x44a171c0a919e9)) (q (w 0xdc402541138996 0xbc650e84708097 0xb2217ac07f0945 0x95c54442c985f2) (w 0xaa460f888084af 0x2ac3ad81f685ef 0x22404283ae85f7 0xc3e18a89b885ff)))))))) (q (q (q (q (q (q (w 0x309218ac60f019d 0x96c116431985e6 0x173c4e4422b8456 0x96e004844e845b) (w 0xc865e586471625 0x5f606180cb02f9 0x1f3a102c27b0409 0x5cc02ac46b00aa)) (q (w 0xce62b68bd88667 0x28ea19ec3a719bd 0x297c15d436386f6 0xdbe05082ce86cb) (w 0xde64ab80c9124d 0x342a128c25107f1 0x6441c743818116 0x5841c44191870e))) (q (q (w 0x1be44138a0d06ae 0x12c36543859066 0x2c15d89f28717 0x15a1c8c5471806) (w 0x2d9421a40578daa 0x1de03b814e8727 0xbd200cc2ab0031 0x364034414f889a)) (q (w 0x113424f84a30756 0x12cc07b892281b3 0x2d4433f88270fae 0xebe1bd84c885eb) (w 0x3fc167819b0fb1 0xc3c33d89c08763 0x1643fe8d288777 0x1f5c417882100f2)))) (q (q (q (w 0xec40b44059904e 0x3664518804a879b 0x1b8404c850687c7 0x11e428340999372) (w 0x26fc185809887cb 0x259c27383188133 0x28405e8a271242 0xe8c4ce8119131a)) (q (w 0x2b42b983a7073a 0x1dc43b7876d0126 0x15ca049c0bb10f6 0x46404a80ad073a) (w 0x54c3a087430e7e 0x914186818d0146 0xcb443d81d30126 0xa3435081b102e2))) (q (q (w 0xe241c38ccb1272 0x1cf4566809911ae 0x20cc37c8827141a 0x2b44594832d056a) (w 0x26e2049c3bb1052 0xd344b3850708f2 0xc2c049852d1386 0x2660e282fa8127)) (q (w 0x2bc365863b0869 0x28636a847907fe 0x80431981ad05d5 0x30ac62f40a388c2) (w 0x13cc051864103a2 0x28e32282a708c2 0xa0c0e88c2b05d5 0x30ac19440af854e))))) (q (q (q (q (w 0x160c44d8098817b 0x30d44d589bb0c12 0x24e41f682f31662 0xb3204cc2a70596) (w 0xd5c0674153863e 0x6b607e812a831b 0x60a122c2910a9d 0x8dc0af800b082a)) (q (w 0xa141ba415f8472 0xcac5cf89508307 0x24e40d48adb1576 0xa9c05780a3001a) (w 0x2b4453d8aad12ce 0x14741dd8829104e 0x141427a84610c02 0x1afc37089bf1386))) (q (q (w 0x211456083ba801b 0x1ad416a84f48147 0x13d42f28504815f 0x25ea006c00d0d6a) (w 0x68a11bc9510126 0x209c22083c3141a 0x259c3418a79043a 0x21ec0498951119e)) (q (w 0x27042f588711272 0x1f5c11941a3861e 0x259c413835f14f2 0x68c4bd80a10776) (w 0xc3c4e089ab10f6 0x18dc4dd89bd137e 0x14e421a862d0c76 0x180428e800d1386)))) (q (q (q (w 0x58a006c4610306 0x17cc2b984bb084a 0x11c45ed8c5702da 0x8042ef89390bd2) (w 0x26ec614856d03ca 0x1be434c802b137a 0x2b344108ab314f6 0x20a441788271066)) (q (w 0x27044e1887b0cfa 0x3428e8645061e 0xb544df41838616 0xdf422c845d0306) (w 0xd2c21a88fb0cb6 0xd9c2294183835e 0x68c16a83768347 0x2aa0d7c1831386))) (q (q (w 0x17a40a981191962 0x254208cccd50cce 0x2b44621821d9c4a 0xa62141c97b1052) (w 0x46414189390b56 0x1f5c51380ff01fa 0x20a44138acd141a 0x147443d83d90d02)) (q (w 0x259c13b82650696 0x26ac1b6897b06e2 0x60c0d786c30a72 0x46618789c1001a) (w 0x1ac49c8cb31375 0x4644c6847500e6 0x6bc361837112ce 0x60c1a5830f1382)))))) (q (q (q (q (w 0x24c0b7895080d7 0x60c361836d12f6 0x26ec2b6838280e7 0x466556802b051e) (w 0x270c0d189670146 0x22413e806b00e6 0x3428e834b0306 0x46411c828e80d7)) (q (w 0xeec4138a7b155a 0x14dc148800d0a3a 0x1ce29c89c306b2 0x79410186151375) (w 0xa72051c30f1382 0x28c17580bd0472 0x1ac0398967054e 0x26fc29c89c30522))) (q (q (w 0x1ce29c89c308a6 0x1b8429c80271385 0xb544bd402780e6 0x9c4a880a38126) (w 0x354490402780e6 0x259c10f84a3081a 0x26ac2f28bd90aae 0x1a744bd856d004e)) (q (w 0x7143248b3a80e7 0x8540db81f9071a 0x2746c8875b0e96 0x3fc1568d530156) (w 0x87c1b08aad081a 0x26743ec833912ce 0x1a644bd89bd00e6 0x29ec50686f90d3a)))) (w 0x20a441388331506 0x9c4d5851d0776 0x26fc2be830f1382 0xe7)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,18791727109),(3,17047691390),(4,2089179),(5,13825851550),(6,1076484020966735962),(7,15101018170),(8,2804229382568962916361),(12,15772377275),(13,59156649685468858364303382586671169540),(14,140203706294462),(15,10330568524683647590420),(16,23576857594774246886965257),(17,484616590729698311493694998928920223563780),(18,139650460008539),(19,1013432526336352346),(20,13221437476),(21,115461271192207011437330494),(22,72241988732144509844242590),(23,572023680512278583),(24,1058472919515340958),(26,819754099503464500),(27,881501563356358177856818610215),(28,539776013341577529591786545225),(29,145140367032329),(31,124259243876533),(32,13423018121),(33,571996308160226807578705150105),(34,77077544369090394806665369),(35,4464621031976413749328),(36,112712425496743),(37,140201558532279),(42,24483625881584896529629188),(43,1148548212879794357),(44,13909390029261569187919),(45,139653681946835),(46,169328347734036),(47,77077839584549566758142111),(48,1062978720179380399),(52,13691617436),(53,1013432526336155738),(54,255039224581425708654999519236),(55,1747438439814627332),(57,594281042625104532533482086490),(59,38084041293694983679098910),(60,188023938146383),(61,1540300897387798553),(62,4649007398022665322526),(63,14295670933),(64,8855491117548277809188),(65,8597223194671640666265),(69,1769956437951479812),(70,34155032438489284604035076),(71,1783467236833591300),(72,1040455223880638665),(73,119852807708725),(74,1805985234970443780),(75,130300248760393),(76,2194696760853720691219214364174173074938232061757678141461),(77,2040042),(79,9445881516150388089015),(80,9408920465210250584247),(81,1085491219884884021),(82,1878015339741216787),(83,224855362748446),(84,213860246470686),(85,217708537167902),(86,1747458785141817348),(87,132506252427391),(88,9408897947214261444795),(89,122609707712663),(90,23576045938027306682605586),(91,1523770),(92,945853788618670228),(95,8781690634857973473449),(98,1396185709312139289),(99,66524010586132),(102,10182836931263069331474),(103,215509513912350),(104,10537345173),(105,12147957909),(106,14295441557),(107,487303126865505672410533518177031822655492),(108,118761551634604),(109,1148547663124029642),(110,846777347407585433),(114,69822882502625414641688712),(115,116558635663509),(116,1144050657008746559),(117,17181483195),(119,1765473183786131486),(120,131957100642413),(122,195721190613069),(128,10256632915856673923090),(129,10256777031044749778962),(130,1751936541212688388),(131,972894630655008921),(132,66528037658660),(133,8523409190180961378457),(135,1612350795918270511),(136,1144050660901912702),(137,9445881507353758179536),(139,633902377437122862257100210328),(141,382843905034723349),(144,1540281106178498585),(149,255041944849009797557095907332),(151,12544200348022088310821),(153,5172564157784234783722895148695702),(156,8633832897761170505781),(158,8671010164919097770171),(159,207263646523421),(160,544997684567212080),(162,68010047270111171422224520),(163,13135162754350449524821),(166,225328059175747842285173432324),(167,14497259701),(169,13135477955743474704419),(170,534855084039845997809774092445),(171,117110471647353),(172,12550643867),(173,8781690621113876734121),(175,1058457525413044379),(176,170427993563167),(177,22971841336692315527544836),(178,14698373275),(179,15384998935372755279893),(180,500954801041260631199203132893817993412636),(185,175926021586973),(189,571993285255309899204398399638),(190,210472778704296257388619669508),(192,3505286745255513014302),(198,1765453939111026734),(200,175925887369247),(206,968378385771700377),(207,631421359829732681397136998572),(208,140203907621051),(210,69521167556555821550993561),(213,107602441626900188975808597),(214,2089303612203420357026451801956356),(219,1297054836638056472),(220,13134568215973757943826),(222,140203236532411),(223,1053942376886517823),(224,9408897950512796254391),(225,9445881502952087322776),(227,1085491220154327241),(228,3481959),(230,9371999958209550753903),(232,1058448729051619482),(234,70729097265501269090730138),(235,188022327468054),(238,10773132750418941878306),(239,61662153604879651886669980),(240,11544101029),(241,72542338389438828110987400),(243,140202833707195),(244,6936791021113813442668),(245,3431499763460834820100),(247,767561211552129670150885924868),(248,1531283802394238996),(251,10846928735012546469922),(252,10847144907794660253730),(253,33853944816841030470172676),(255,66526158290973),(258,100067035119783),(259,126455515512999),(260,70126183868684796863742088),(262,911231467481445165681302798340),(263,16175194300),(264,7464768567526741948844504399462428),(267,999917878962151625),(270,1085491219884884020),(271,981884782848458815),(272,614090803816416128958354473145),(273,65304815943805186527097967171147628548),(274,465557787297438305860943553842007054188548),(276,8043744286523381202967),(277,8560118007651766681736),(278,1080987063992279108),(279,1612358492499861577),(281,846782120179434922793580683268),(282,1117002666804420677),(283,119859251150938),(285,1769956439092584452),(286,128654538793125),(287,12027664488512367419461),(289,11807330371545927622682),(290,8302003222550186147993),(291,139650460467263),(293,1657386792661942317),(294,960749069052707266935260413956),(296,175929981124653),(297,8523409194030191943830),(298,74961665916828715658182804),(299,71939794188730202729193658),(301,2089184),(302,25692219515670119061798916),(303,118761685827734),(305,17114603693),(307,1914091971288031279),(308,17114693857),(309,1333126515751460872),(310,175925887361063),(313,1794259),(314,8855491114250145751124),(316,38085258972482823352860702),(323,17047691355),(325,15385413320422663561284),(327,8855491117548680634458),(328,123710025162926),(330,15906177189),(331,139648178020376),(333,66526158331924),(334,128657491222618),(335,7261375016048990631702390764617732),(338,1482931),(340,1499315),(341,1532083),(342,14093884491595019575358),(348,11073953900),(349,140202699579566),(350,8302007728900404600991),(354,828762948898160661),(356,6936791018366443921556),(361,9372063008604333916198),(362,16175079611),(363,20669964333),(364,8634004070835928023194),(365,1720444884026581023),(366,118211795853513),(367,1153061708514468023),(368,959377234703098004),(369,2988723862498156331038),(376,8744815155612311240857),(378,67707705161737726432165943),(379,1035946124144730280),(381,23576045938032805247467550),(382,140203907670206),(383,123160269340847),(384,7600905337914900496554),(385,1144045709810909342),(391,16711893082),(392,1144014372990345268),(393,846779546430988442),(394,14462819373070820950046),(395,130305752391836),(396,65289410674559257953902740),(397,1720444883556876335),(398,140201558532283),(399,195720317820963),(400,107606499518782136507768902),(401,140203773485214),(407,1523839),(409,6490571643031756479145388080988164),(412,1058472920119468215),(413,17047691323),(414,186923084324941),(431,66527836299302),(433,129208120172722),(434,1148544913539522743),(439,1396149973036474387),(441,1153061708313141431),(444,8633886957998994792469),(445,1761491),(448,22971214034791723016847364),(450,207261968818207),(453,1153061707239243959),(456,1153061708514386107),(457,9445881510652964233406),(459,169328347815956),(460,9408807852129016660127),(461,14499375053308271304738),(464,13208949749344905199654),(468,11953868503918762827842),(470,13691846853),(471,122060220711062),(472,1396182410777255967),(474,130307900022971),(477,25234718810),(483,12027664488512367419458),(484,846779546430947482),(486,4103821730130169362449169020462431054751694876),(489,13578415989046484197455),(490,126457663258823),(491,126458200178887),(494,84627500917452312196333588),(496,886472674627851054566368518217),(497,140203907596471),(498,140202833559735),(502,8043735262827290992661),(505,12544930000984536023060),(508,1441218408460304429),(510,139654083772507),(513,70126220946838673564442820),(516,846835010425752607643494711314),(517,1540281106178695199),(520,12101573061447455899656),(526,2679077),(529,132507192090782),(549,1477241706377764937),(550,1745107),(552,594279228904297685717083586760),(554,169330495365149),(565,1513254010252525640),(566,1387141674136035363),(568,15906726044),(571,1153061708111732919),(572,140203504967863),(573,16175177884),(575,1080987069898653896),(580,1153061708313141463),(592,12550840429),(603,170431214968879),(605,66527701671977),(606,7748648056709221968883638703284279),(608,15705260218),(633,17047568602),(634,17047437498),(635,7859159751647963676825),(643,1917114),(647,93700384916085215393669142),(652,1071985919098577069),(662,981886981871714367),(665,118761685827733),(676,77077544364569200979935353),(679,8302034750498168823961),(680,1040435979809530006),(681,1531393203801333789),(684,71939757254703061325463722),(692,162730741145638),(703,13221437548),(706,15839223989),(711,94908941818863002369474586),(750,128655075303487),(754,17181794491),(758,229251731496980),(780,13209309970786117189679),(805,1148544913472184495),(818,846779546229661850),(820,968374537346662553),(853,1441184320042999840),(857,16175161569),(889,175924880646176),(890,3187039),(892,3547457),(893,13691756725),(895,128658297209010),(896,207264250781718),(897,1540300897656692758),(899,3252489),(900,102816485245076),(905,1860000941231734803),(907,1441214010615504958),(909,15975263202939601338387),(911,112712626946228),(912,1751969531393949754),(913,3514711),(915,3219733),(916,3252501),(917,3186967),(919,3252503),(922,140750710350011),(924,1736709),(925,59379332751380),(926,3416379),(927,3186971),(936,3219749),(937,544982288719847449),(939,3186983),(943,3350823),(947,1612349146651091017),(948,1144030867007455301),(957,3449141),(960,3547445),(963,3449143),(968,3416411),(970,118211795656857),(972,8597038522895112151190),(982,3187015),(984,3252551),(1003,3383639),(1004,66526762426390),(1006,3449175),(1011,1080992565509857332),(1020,170428262178854),(1021,3449189),(1027,3449191),(1028,23891640325),(1031,17181548747),(1033,3187055),(1036,131405465313438),(1040,3481969),(1042,1062963874826322107),(1045,16175169761),(1056,107603253436816251594113076),(1057,1860056470931497033),(1064,93701122929993591508942910),(1068,175926021562405),(1069,9372026982009962094644),(1080,544997684701659177),(1090,104466155479210),(1101,1612358492499927119),(1109,14647174204573161676866),(1111,1148548761762881719),(1115,846834406221133245058214199317),(1117,65289410679062857111486612),(1123,1237141),(1127,855784546662473897),(1131,1441321209710420013),(1139,4058770141606545367113),(1155,88255385108873683681992741),(1161,102266661724212),(1179,139654621249656),(1202,1297054836503805975),(1256,1080992568865448047),(1266,66524480446484),(1270,128654940790836),(1271,128657222787158),(1275,227056533954630),(1277,188029843783767),(1279,131404995747998),(1280,846777347407683748),(1281,1531270607113986073),(1283,66526762426438),(1286,3383607),(1288,66524614680614),(1297,13135225826743652696132),(1299,170428262178838),(1305,88521290481813),(1306,139653681676340),(1307,23892369444),(1308,1531274456545533971),(1309,129208120131762),(1311,1396172513494884393),(1312,3481957),(1313,186923151433801),(1314,1396163717401862169),(1324,1148544913472209071),(1329,1540287703517159503),(1330,1612476689999913039),(1336,20671004677),(1340,66527836299334),(1341,3383679),(1343,17181794485),(1345,3416405),(1346,2793781),(1353,131957302050973),(1355,8523251547150365376681),(1356,66526628192324),(1357,8633932013241554550938),(1364,22817710085),(1368,2080992),(1369,3481897),(1373,104466155479194),(1374,17114734773),(1377,972894631594926281),(1380,3514649),(1382,3416421),(1384,3416373),(1385,1013427028241252500),(1389,1004406083547447455),(1390,1153061707843354831),(1393,1612358493171146790),(1394,1612358493171146822),(1395,1612349146651091011),(1396,2916357),(1401,1058472920119468213),(1402,3481929),(1403,66526158290964),(1416,8121057348),(1417,195720318197833),(1418,1531274456545533977),(1419,1071985919098437788),(1423,1933373),(1424,8523251546600273944726),(1425,1603343596932210761),(1426,1144046258962169919),(1427,633902376736029476273035395222),(1431,1396163717200535577),(1433,12685050021),(1434,27985281060),(1435,1085498367852232874),(1436,170430141227039),(1437,8121057316),(1439,1261037034668236822),(1443,1441214006856900640),(1445,1657386792662171689),(1448,14295916630),(1451,131954214576300),(1452,195720318197837),(1453,66526158331940),(1454,13691756731),(1457,7859263338287885222045),(1462,414377898989232148),(1465,66526628192276),(1469,140202833797310),(1470,1058450378587521197),(1472,1612349146650828835),(1474,544986138151395353),(1476,1612349146650828841),(1477,1387155418031357977),(1486,1612350796187099206),(1488,8744810636617776013466),(1490,23892369516),(1493,23892369573),(1495,495452590168531014),(1497,544996034964283465),(1499,17181802557),(1503,71939794188730202393526444),(1505,9408915964910835785879),(1507,1013427028240834708),(1509,1477227412391010374),(1510,1153061708111864030),(1513,594279229125663114352330514581),(1516,124258908332215),(1517,1657386792527724585),(1524,1040432131384615062),(1525,128657088274516),(1526,7859258839082276978741),(1532,1040435979809628329),(1539,1261054626854281224),(1543,1053958868621434964),(1546,1540300897656692806),(1547,170431751839791),(1548,11437481281888174194743),(1551,14429905047),(1552,128657088569428),(1556,1071985919434211494),(1557,1269911),(1561,66524614721568),(1563,128656686538949),(1567,8707921659766834151599),(1568,14631256191),(1569,169328750534697),(1570,17181548741),(1574,9482639886412710297796),(1579,1441214007326769193),(1580,1657386792661942313),(1582,1144006672785481777),(1589,15906439365),(1590,128657827389637),(1596,1387155418434150429),(1599,544986138151395347),(1600,1333126515751460900),(1603,8523364151435908554902),(1611,2097213),(1612,15839363259),(1614,8855473082259450224692),(1618,195720653479981),(1619,6936791021115222990996),(1620,1540282755445858323),(1626,98966449619093),(1635,1531274456545533981),(1641,118211795820740),(1645,7859258839086237180056),(1646,13624737989),(1648,13134590733973505613865),(1651,123709488275604),(1661,1441214007326769199),(1664,16175079612),(1665,810733705035440277),(1667,118761551708229),(1671,1387141674135920659),(1677,1148544913002586302),(1679,1835135),(1680,9445881514501926084833),(1681,9445746394416664510616),(1682,13577312604388932247593),(1684,544997684701659216),(1686,1144006672784990245),(1687,8744603470484557111450),(1689,12618036865012607672345),(1691,131957099847792),(1692,9372026982006338297924),(1693,139653681234011),(1694,824258248953856148),(1699,8302003222551192854681),(1700,113811936993429),(1705,1531399800871174173),(1706,186922681638989),(1712,140203706294494),(1713,8523251547150365376687),(1714,1531283802394566724),(1717,968387181864665239),(1719,15772123292),(1723,1080995317913796767),(1726,23892295748),(1728,1333127614860410916),(1735,139653681954902),(1736,170432825581606),(1739,614085967227612881314211463349),(1743,17114603708),(1745,122608030015637),(1749,67405510600343111440179366),(1750,1603332600339136533),(1756,57430839444746905639542934),(1767,93700385060214147364929591),(1774,116560715833428),(1778,999917878962077719),(1779,11476992165),(1785,1261090910939324436),(1787,15839363253),(1792,16175145148),(1794,762659922461388436947371098151),(1803,66524413337620),(1806,1657386792662163497),(1810,16175079605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2105252 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbbc55d80e70e11 0x2740ec8950813b 0x81410982e50396 0xecc07685a503ca) (w 0x15642268a070fb2 0x1a7434c897b137a 0xa4c33e882f1566 0x26ac006851d1272)) (q (w 0x1ac18789c1004e 0x259a05ec6750ce2 0x16943cc81e51b22 0xecc0768a0d0b36) (w 0x19fc50387d9104e 0x19d405e830f1382 0x3428e80730ce2 0x26fc01389ab00d6))) (q (q (w 0x31045be80d880e7 0x137c1548699137a 0xbb44a840bd80d6 0x1b40e289391716) (w 0xb2c43d80b50256 0x11aa036c3c50786 0x2dcc24b8c590856 0x1b40018ca905f6)) (q (w 0x29c0f287cf05d2 0x3b42c1831b05b6 0x72453d87d7078a 0x1c045418ad11042) (w 0x20a4417882713ee 0x1ac05e899d0cf6 0x26fc3048bb3131a 0x26ec01389ab0a3a)))) (q (q (q (w 0xb2c18789c100e6 0x26ec304802f12ce 0x147418789c100e6 0x3400e4003937e) (w 0xc4e1800d80d6 0x7636d82de8007 0x344e180af0005 0x3654983488007)) (q (w 0x9e4ce8003038d 0xe2a035ca451241 0x28ea036c6d515ba 0x98c2794073889a) (w 0xeac226849e816b 0x2d626f80b50bfe 0x2d42fc84df01b1 0x37dc1a08236816b))) (q (q (w 0x36403380631ade 0x13ca05ec4df016a 0x9c05a80bd04d2 0x12b44d54027933a) (w 0xbc53c82cf097a 0x283453d821f0c12 0x27044b3867d104e 0x2bc4df40b5861e)) (q (w 0x47c0b88380815f 0xe2415a83850842 0x20a4568832b16ba 0x283416788330df2) (w 0xeb425440bd904e 0x46603284e301be 0x131c4dd83d117a5 0x8a426584bd19ce))))) (q (q (q (q (w 0x3b405e8d6f0232 0x24c65282cf12f6 0xb2c013800310f6 0x28344148acd0c8a) (w 0x29ec34c89bd133a 0xd64057867d104e 0x2482057c30f1382 0x28340138119018a)) (q (w 0xc3c4e0867d104e 0x25440718ce71356 0x310205ec99d015e 0x254405e84710b0a) (w 0x2be34c89bd015e 0x26ac265853319cd 0x182457287670766 0x7244ce82d5137e))) (q (q (w 0x9c4c6867d105e 0x1a744bd830f1382 0x13cc1538072804f 0x1ad44ce80271376) (w 0x1a744bd80af12ce 0x1ce19f8506804f 0x15e1348d9f00ae 0x70a057c0271386)) (q (w 0x10e42b0856709c6 0x24c4bd81e70686 0xc1348d9f0daa 0x25444ce80271386) (w 0x28c4df4027815e 0x1ba051c9bf043a 0xe5c24b842b08aa 0x76c0f540af892a)))) (q (q (q (w 0x7aa05eca990aee 0x7ea08fc491072e 0x4bc0b38b3b066a 0x3d405e811f092a) (w 0x2b4422a8a83159a 0x5be36589c28257 0x2a40ec8099015d 0x123c43d8059166a)) (q (w 0x2b4441781c91506 0x28c4d5867f1052 0x26618789c1004e 0x7fc0658571056d) (w 0x47c0b38494815f 0x108404c80af017a 0x14b419f8b5d12a2 0x21ec10f835b06ba))) (q (q (w 0x2b445418acd0696 0xc3c4e0867f1052 0x5bc3568c97004e 0x11aa0b7c34b0006) (w 0x2a46aa87c70072 0x2a0c30480591a52 0x28c4d5867f1052 0x17a4013830f1382)) (q (w 0xa540bf87088073 0x24e45a5828f1ade 0x17a401c89bb17f2 0x191419f8abb0d62) (w 0x19fc41788210696 0x87c18789c10146 0x270c296835d06b6 0x50201cc16f0daa)))))) (q (q (q (q (q (w 0xd2c04c417f9aaa 0x14b41ae835b043e 0x25440b786d51386 0x31fc20440998072) (w 0x7ac39680cf162a 0x32942f780af0116 0x2a0c566887b0132 0x209c3eb882915a2)) (q (w 0x270405189ab0cfe 0xd6c1ac8027061e 0x5bc36a89c306ba 0x12c201cc03912a2) (w 0x26ea04cc1970336 0x1b54040829f179a 0xac415680791386 0xe341c48b47011a))) (q (q (w 0x7ac3a38495036e 0x1914001887b0116 0x1f5c53d882f0392 0x291459c8a831aa6) (w 0x209c50682cf01fa 0x20cc37c803911ae 0x26ac33f882915a2 0x9c18789c10146)) (q (w 0x2b342f781b88103 0x3f441986f91aa6 0x209c5068039059e 0x19fc4148a830102) (w 0xc3c4e080a31356 0x2b3407a4081804e 0x2704013867f1052 0x14a4046416f861e)))) (q (q (q (w 0x6c4076838d0962 0xbcc18c803d0286 0x1c842768939055a 0xfb4084898d0036) (w 0x2c5409783a50176 0x1bc0f58a99092a 0x24c247887b194a 0x29ec4178ab3159a)) (q (w 0x1be46a988270fae 0x19fc4148a831066 0x9c01c80a31356 0x2044b3830f1382) (w 0x161427a408182de 0x2044a882690287 0xbe403589668307 0x2834040895105da))) (q (q (w 0x26ac33d8039104e 0x152035c30f1382 0x65e2ba8b1310b2 0x2084566887b17b6) (w 0x20a45418d53105e 0x16441986f90072 0x28c33d81830bd2 0xc3c4e080271356)) (q (w 0x125416289668337 0x72c42c81eb079a 0x66c49c806b0aea 0xe443d8d5300b2) (w 0x2a0c566808112a2 0x283441788211052 0x19ec41986f9104e 0x270401389ab0146))))) (q (q (q (q (w 0x5bc0c185e9061e 0xc3c04b89c08073 0x29fc36a8143004e 0x20a45668b23137a) (w 0x28c18789c10cf6 0xc048898d004e 0x3cc093406b8072 0x12842ba40818366)) (q (w 0xe6c06740978396 0x12842ba83d302a6 0x20455d834b04a2 0xbe4087892101ce) (w 0x280416080bb12ce 0x2b2437c80970e12 0x2b3441081c9141a 0x20bc41388311066))) (q (q (w 0xa8c19f83bb1052 0x27040518027091e 0x26ec10582af061e 0x29fc260406b80d6) (w 0x25ec34e89c30daa 0x3492035c06b024f 0x1b44de89bb0bd6 0x20bc410800308f2)) (q (w 0x1ac49c80a30cfa 0x2d2a036c30f1382 0x20bc41086090942 0xc3c4e080a30cfa) (w 0x24e403684f51386 0xdec579414380d6 0x26f41478e1c82a7 0x19140a189bb02a6)))) (q (q (q (w 0x19f441788210072 0x270c18789c10146 0x1ac49c806d09ea 0x50e0a9803880db) (w 0x270c0b7c33f1b3d 0x49a0a1c143053a 0x87c51f416f82de 0x50c4dd816f1386)) (q (w 0x28340368967024e 0x1ac49c867d104e 0x7aa035c30f1382 0x2bdc54c80c30046) (w 0x2634011c3a50ea6 0xe4001887b0122 0x20bc57a8829159a 0x9c03589510cfa))) (q (q (w 0x602036c30f1382 0x134c0cc898d045e 0x26ec05a84b70056 0x235c22a82cf00da) (w 0x12ac32282cb06b2 0x7244148ad10072 0x209c5068a7b105e 0x254433e88330df2)) (q (w 0x2704051802700d6 0x8a015c9c3061e 0x2bd44148acd194a 0x21ec011c67d105e) (w 0x2634051806b12a2 0x1b6013830f1382 0x1b405ac13f0cf9 0x2544013830f1382))))))) (q (q (q (q (q (q (w 0x2d4013406d80d6 0xc3c4e0806b12a2 0x4fe1bd854e824f 0x50e269837b0985) (w 0x158c0f584650495 0x24845c287530856 0xc43d8609027e 0x254433e882f1042)) (q (w 0x2704051802700d6 0x270c0158967061e 0x49c01c806d09a6 0x1d4c215811e82df) (w 0x94c0868921170a 0x2b4401c800310f6 0x1ac4a8867d1052 0x259c18789c1004e))) (q (q (w 0x49e093806d0056 0x6c449083ed1be5 0x26ec0b7813f0286 0xac4b3806d024e) (w 0x2b2401c848f0006 0x1ac4a8867d1062 0xae18789c1004e 0x25ec322836b0141)) (q (w 0x28c03589510126 0x134c0d5406d8056 0x2c436a89bd022e 0x20a45668003023a) (w 0xac01c80270cfa 0x2704051809312f6 0x9e0358951061e 0xd2c4ff8de5059d)))) (q (q (q (w 0x2c45bd8d611aee 0x259c013892109ae 0x2834322800300da 0xac01c867d104e) (w 0x1ac4a8809312f6 0x1b618789c10146 0x248426b837b0089 0x1b43258039004e)) (q (w 0x24c4bd802b0006 0x2c82013c06b12a2 0x22bc1b585491786 0xac0368027054e) (w 0x1ac4a8809312f6 0xc3c4e080030072 0x72c5b140039372 0x3740ef40279676))) (q (q (w 0x972015c2a10df6 0x141a01cc5750de6 0x11619f86fb0bee 0x31c15981770159) (w 0x2782035c1d90976 0xa1c0014007800e 0x174c0ac832680db 0x21c04282d88127)) (q (w 0x6600c806c8147 0x6600c86d10bc9 0x26a036c6730125 0x1a8c05b40198032) (w 0x2400180190127 0x6600c80b70676 0x177a04dc0090005 0xa7a058c5e102be))))) (q (q (q (q (w 0x30405240c7821e 0x2b401b814b0752 0x1d3c235864d0496 0x29c05487ab0f9e) (w 0x31c0d683c50786 0xde56681f503e6 0x16ea052c56d07a9 0x644e940a78032)) (q (w 0x31e00c892a8183 0x269a06ec01912b5 0x6427d41178032 0x49e00c89b4823b) (w 0x265a09fc01909f1 0x644ee41438032 0x56600c89708297 0x27620afc0190609))) (q (q (w 0x64372416f8032 0x60e00c888e82ef 0x250a0cdc0191395 0x6418441a38032) (w 0x6b600c83068357 0x24da0d7c0190441 0x646cb41b18032 0x3a600c80e8838f)) (q (w 0x4420edc0190469 0x6412a41118032 0x6600c82d283bf 0xb9a0f3c69902dd) (w 0x7f4154810d05e6 0x4361bd854f0522 0x3941158b57152d 0xa072c2010552)))) (q (q (q (w 0x16c407241f58a16 0x1a7c00140e5807a 0x1b541b940098012 0x806153830083fb) (w 0x282016c56d0059 0xbbc01540a18342 0x80e00b825c8057 0x5f20d2c2ef0349)) (q (w 0x12c59340138026 0x81669c800682fb 0x2db2109c45108fd 0x134106416782ce) (w 0x8362418002809b 0xa10ac4870005 0x105c001421d84e6 0x8862a08002843f))) (q (q (w 0xa114c4190005 0x14c4001422b8a5e 0x8d629a8002845f 0xa11bc5450005) (w 0x594001415d82ba 0x92e286800282cb 0x5aa001c5110005 0x13f420f416b89fa)) (q (w 0x97627e841a84ab 0x282132c4fd0aa9 0x13c02640a186d6 0x78c5ae8200809b) (w 0xf4202847308de 0xa040ce404f89da 0x85c00541e38cd2 0x1942100c4d30522)))))) (q (q (q (q (q (w 0x26a10bc64f0852 0x27c1f1427393da 0x1794139409f8da6 0x9ce04d89130daa) (w 0x9de31786d51a41 0x1b2a139c27312a5 0x10546fb427d8726 0x36aa141c0db0503)) (q (w 0x12c0e0825d0092 0x26c33b83630506 0x18bc2f080db0542 0x2c455d40498ada) (w 0x18bc2b6804906d6 0x2a024c2730bd2 0x346c3678a5900be 0x303c4d2405f86ca))) (q (q (w 0x12417e80f08163 0x70636a827c81b7 0x9f60b785eb0295 0xeba06dc1c101b5) (w 0x12c1b283d1183e 0x36c1b585068383 0x34c16440498092 0x47412b819f034a)) (q (w 0x132426183cb08ae 0x1b3c02588af183e 0x19c414085de81b7 0xaec367804b01b6) (w 0xbb410340db88f2 0x1b041cc811505ca 0x11dc15080db0646 0x5ac031819e81b7)))) (q (q (q (w 0x12c1b586c108ae 0x2e409984c9034e 0x36c240807f183e 0xaec150809b08ee) (w 0x36c13480f081b7 0x27c02482730bd2 0x1ac415f80b881b7 0x178c12e806502d6)) (q (w 0xbdc175827b110a 0x26c31b837b183e 0x233c04280890542 0x7241d0408586e2) (w 0x79413e8685105e 0xbac05986fe81e3 0xdc415086cf01e2 0x17a4042826903c6))) (q (q (w 0x9fc44285068167 0x36c1b880850166 0x12404f85e904e6 0x26004816e8093) (w 0x21619f82a309ed 0x2b0a04fc699000d 0xad406e40b389ce 0x3c60f3800681b7)) (q (w 0x31b461b8d490495 0x7d46d18002823b 0x67e0d4816a8267 0x69611b82210015) (w 0x69e06481f11715 0xb0c16382ed1bcd 0xcfc4428abb01ce 0xf24332823c83c7))))) (q (q (q (q (w 0x5bc004809e83e3 0x17e0e0805e813f 0x7aa0e0c32d016d 0x17a4415417982f2) (w 0x8860b2824a840f 0x8f66b18d6b05c9 0x7d212bc15d0005 0x97610e8229045e)) (q (w 0x3460ae80d10311 0x1a20c4c3b90969 0xc5213dc5df043e 0x373c4b6427d8c22) (w 0x2fb451a42818d32 0x1140ab80eb0bca 0x5dc35686a90656 0x1faa022c20d0d6a))) (q (q (w 0xc5c1924283812a 0x1a6c02242858006 0x128c0c386b0808b 0x271a0c3c5ff00d2) (w 0xd540c6422d845a 0x161415a87e6831b 0x1ac4195869d1302 0x19f44148ad10bd2)) (q (w 0x7d2103c207013e 0x128c25385570866 0x10cc6264287841a 0xa1c65a80030496) (w 0x6d4046428f841a 0xa764f280068533 0x12a41d58b5d0049 0x834195829d0176)))) (q (q (q (w 0x20a45668d7d053b 0xa7e26f80070cfa 0x622154c69f0419 0x113433b41898a4e) (w 0xeac17042b38542 0xafe23d81768577 0x129a162c423166d 0xb3663582c980fe)) (q (w 0xb4e2ab8cdd03e9 0x1a6c10684a3094e 0x53a16cc6d5000e 0x87c09942df8996) (w 0x1bec34d820d05c3 0xb640718d6f067e 0x29fc0cd86d5000e 0x1a6c10642e7813e))) (q (q (w 0xbae26f814e85d3 0x77a0cdc19b05ce 0x5dc35641df98d6 0xbde34d800685cf) (w 0xafa15dc0e10575 0x129c24f80e30996 0x1ac42f4857f0902 0x1ac215fc19b0d5a)) (q (w 0x71a17ec49f18d6 0xc062f4819b0afe 0x66c01382bf0d62 0x1ab40bb847b0bd2) (w 0x177414040278d62 0xa063428827141a 0x3842718c6b0951 0x504303808c860b)))))))) (q (q (q (q (q (q (q (w 0x2040da83df1a52 0x1c2405d801f0252 0x2b2451381cb130e 0x3dc1d18109141a) (w 0x276c4db88271062 0x224c4cc89df040a 0xa043428973125a 0x1ac471285e9060a)) (q (w 0x7e01382bf0336 0x15d40e5807f058d 0x66c3428829159a 0x7c35885e90542) (w 0x9e21b8212803f 0x8b417a80f707b9 0x2b244c789691246 0x2065a886851062))) (q (q (w 0x2ec0408ba5038d 0x20a456685e903be 0xae404240818d0a 0x2af46cf819b0102) (w 0x20600f86b10bd2 0x27145ce83db008d 0x11e4e3898f1392 0x1ac404084810599)) (q (w 0x11e023822c8103 0xc02040c0810a0d 0x17c0234085889a 0x1a1441781c9010a) (w 0x1ac42f480810542 0x66c00f8abd1b3e 0x11342bf84a6803f 0x35bc07185e90336)))) (q (q (q (w 0x7e00f80818d62 0x34ea042c2a103d1 0x21c05241298d36 0x21e0cf816b0992) (w 0x7a052c69b0049 0x47424f414185d6 0x44208ec20d0266 0x11ec3584045808a)) (q (w 0x38e071814105ce 0x92a088c69b1399 0xb9a0a0c00318da 0x168c37f416b85d6) (w 0xb1c16181ad0436 0x128c25383eb054a 0x38042f48085089a 0x5ac0cd86b1041e))) (q (q (w 0x12a2042c01f01c6 0x384273819b0052 0x7c15284f70396 0x367c12d401f810a) (w 0x311200fc081003e 0xa610684a7050e 0x2064c38b2f136d 0x216106811d0945)) (q (w 0xa2070c073003d 0xcfc106821f0266 0x2044b940298df6 0x283434d8081925a) (w 0x66c16f8685104e 0x7c0708029067e 0x20a439e858e81c7 0x52416282310cfe))))) (q (q (q (q (w 0x87c0fa80030352 0xcfc195819b041a 0x29fc0bb801f0df6 0x38c08880e301c2) (w 0x38c12d805701c7 0xcfc014850681c7 0xee428f84ae8053 0x1f5c34d8999136e)) (q (w 0xa6208ec685104e 0x5ae1c383890366 0xcfc0528029003d 0x1140cd4029803e) (w 0xb8425140458052 0x4fc088820d010a 0xa400f86fb067e 0xb1461f8db8810b))) (q (q (w 0x7d460f8237034a 0x141c24085fb043e 0x38c1508045010a 0x7c19f86fb068a) (w 0x307c04380b8808b 0xd1c19f807f0cee 0x1cc03fc4810542 0x7c0718085008a)) (q (w 0x4cc10f8506808b 0xeac19f820d094e 0x11600f86fb008a 0xa602280290221) (w 0x20646d588c7094d 0x14f429f804b02fa 0x44c69181c30ace 0x9a40fe843b0872)))) (q (q (q (w 0xa8437d83470daa 0x11409f814e808b 0x12e00f80e30052 0xeac16486710565) (w 0x7c37d80e30096 0x20bc0e480468097 0x12403f805f0cfe 0x2af4022804b05ba)) (q (w 0x38c15080290136 0x7c37d819b055e 0x11634d8d388053 0x11e01484e3029d) (w 0xbfc0d48423177d 0x83410f81f50006 0x29fc0bb80a50bee 0x11c1a2833f01c2))) (q (q (w 0x7c37d80290f2a 0x96c1828268808f 0x1bec01482bb008e 0x22c0c6401f803e) (w 0x1ae4303846912e6 0xdfc19b864f0ca6 0x2142014c311164a 0x208401480478d32)) (q (w 0x20244138a0d105e 0xa633e8829159a 0x25b44ed80f70a1d 0x28340238049924e) (w 0x128a023c67d104e 0xa1465a8bed05a6 0xa4023834b0622 0x90454985e9041a)))))) (q (q (q (q (q (w 0x2834024828f0bfe 0x2662014c67d104e 0xa44b0891d018a 0x363c33e8827141a) (w 0x8ac65a824a8053 0x26c2024c20d19ce 0x91c0408699008e 0x1ab43588029008f)) (q (w 0x19f44138a0d0092 0x336c0014029803e 0x2d74147880f0e6a 0xa4023804b841a) (w 0x12433e8827141a 0x31341254029803e 0x83412b815d19ba 0x17e0ab8080808f))) (q (q (w 0x28343568d6f008e 0x7c024867f104e 0x12c02f40298052 0x19fc4138a0d0052) (w 0x2792014c01f0092 0x4a401440738656 0x21670b898680ff 0x5a413c84691a51)) (q (w 0x34cc090811d06aa 0x25cc4db8851194a 0x2574496899913be 0x20bc4108829159a) (w 0x19fc41387d7141a 0x1ac40b685e90d36 0x1fc2e280291ade 0x10840374087803e)))) (q (q (q (w 0xd545ae80a9167e 0x3294090811d01ee 0x25cc4db808110a2 0x1a6c4ae892d13be) (w 0x20a45668029010e 0x441387d7141a 0x7c33f88311592 0xa624082fc8003)) (q (w 0x29c10489e50069 0xeb4599871f027a 0x7c0af80290656 0x120424f80bb0082) (w 0x1fc0008ce70996 0x2ec19680da8003 0x1ab402382d9016e 0xa600f80dd1ade))) (q (q (w 0x5ac09283a30821 0xa41958389056a 0x3740a581430306 0x62434c816f003e) (w 0x2b4457a87230f3a 0x1e243c587870d36 0x49c52280f70f0a 0xa60ac80c70286)) (q (w 0xa401ac69b0091 0x7c00080e9000e 0x1acc16a85068003 0x502000c0010053) (w 0x83424f84a3196a 0x137c00f81290083 0xaac332407f8002 0x2c02f804b010f))))) (q (q (q (q (w 0xc1258229046a 0x7c10684a3196a 0x283403f800109be 0x35bc03180d88007) (w 0x17c1a080d880bf 0x209c34d800280bf 0x17c04040038cfa 0x19f44138a0d0006)) (q (w 0xe03f800109be 0xaac0c38d2f0d61 0xe54022406396ba 0x2144ae404599a6) (w 0x17c040c69b00ff 0x339c02480bb008a 0x426f801f0006 0x17c0e082b48007))) (q (q (w 0x5bc10684a30176 0x1e1456886990d36 0x37406384df018a 0x11401a8126808b) (w 0x7c0018159000e 0x61468040038002 0x1b8423a8d230ad6 0x600084df0006)) (q (w 0xe5434c82070ae5 0x8345e3849f0176 0xe00084e30d36 0x276c10282a91a0d) (w 0x20a45668003006b 0xe00084e30cfa 0x2d7434d80d5050d 0x11608c85e51ade)))) (q (q (q (w 0x216001800102ae 0x279405d844d0945 0x138c08c8d6f0656 0x400f808512ba) (w 0x11419740038006 0xc000800703ce 0x3545e340038052 0x2161748001008b)) (q (w 0x29605982f11931 0x2ec06f80731add 0xe540834073978e 0x1cc14e829f1ade) (w 0x7c042895d006a 0xd6001800109c6 0x294197407381e2 0x1c001800109c6))) (q (q (w 0x1cc01a800705d2 0x6ec23d86a8806b 0xd437084750ad6 0x600084e30006) (w 0x17fc21d844d17d9 0x7c139826904c6 0xe0008d9f0656 0xed401ac6a3001d)) (q (w 0x9a46cf809b0006 0xed404940038002 0x367c04d80030012 0x6014800104d2) (w 0x9641938cb515a5 0x752001c2a700d2 0x19c21d84a7196a 0xa5a001c2a70006))))))) (q (q (q (q (q (q (w 0xd2c033c3fd02d6 0x1ce044843f1536 0x28c519856704ca 0x108421c84a7196a) (w 0x12c3538b5d01d6 0xa9c00f80030656 0x276a042ca930002 0x202404240898552)) (q (w 0x1cc12a40858bd2 0x7c65a849d104a 0x1ac45ae84210656 0x2b3434d8a2280e7) (w 0xe5403984a68127 0x157c0258093002e 0x16c04286a90d62 0x20a45668001054e))) (q (q (w 0x7c33d88330df2 0x16c68340178a0e 0x20a400b80410126 0x35ba00bc01f0cf6) (w 0x1062f2804b008e 0xed4153806d0ced 0x11e00b800108e2 0x48430c807700cd)) (q (w 0x26dc49689d5023a 0x1f5c41781c913be 0x2ba441986f9104e 0x1a6c33d8829159a) (w 0x1ac41958b5d0842 0x41658339008e 0x7c00b80410616 0x55c03f4047889a)))) (q (q (q (w 0x19e023801f00b7 0x19e03380bb15a5 0x5e00b8d6f00ca 0x11c00b871f00cd) (w 0x55c0124017803e 0x11c00b8025841a 0xa00bc44d008a 0x12c02086b11526)) (q (w 0xcbc02280070d36 0x7c00b80070002 0xe00b800705d2 0xeac02f8cb500c5) (w 0x137c25180d5093e 0x5c05d805a802f 0xc26f84a3003e 0xc00f80170362))) (q (q (w 0x1a6c02f80888083 0x104106800309be 0x11617980e48007 0xbdc00180250081) (w 0x15ba001c041041a 0x14cc1b381d102f6 0x158c03282911a06 0x5c5ec8027075a)) (q (w 0x120424f82bd054e 0x5e6738cb50996 0x2ec17b801f0101 0xaf451980170092) (w 0xc67384cb0902 0x339a00bc01f0002 0xa4001801701aa 0x9a423c800c8007))))) (q (q (q (q (w 0x746cf80a104c6 0x600f80010006 0x96c00089cd1a3e 0xcdc05640018002) (w 0x361a78cfa8007 0x268a00bc21d0441 0x2ec34c89930e76 0x15d43b481cb0e12)) (q (w 0x17a44148acd0ae6 0x433d833f0d62 0x7e0738ba0803b 0x8a012c7691a71) (w 0x264c4eb89a308aa 0x9434d869914e2 0x20a45688acd1082 0x3c400e80f10cf6))) (q (q (w 0x1ec063401d8002 0x9e0ce81e2804b 0xa6115821503e9 0x148c020c18f0fb1) (w 0x7600e8506808f 0x87c0ae8b5d1add 0x12610a80290496 0x16e34d804b8456)) (q (w 0x17e0ff824f03d5 0x290c07a8b5b028e 0x269444583a50d36 0x20a45668a83132a) (w 0x342031c0010cfe 0x18458b83b50376 0x314005891f0472 0x15b400b8235045e)))) (q (q (q (w 0x18044cd869b1bba 0x19650686091342 0x209c032805b1bb9 0xd9c2ac40658d06) (w 0x8d4117800b0472 0x9ea033c2a7002e 0xfe4045406d88e2 0x1a6c0334073815a)) (q (w 0x18244d0856d12c6 0x1960328ddd0c02 0x1ce46a980ad1625 0x1fe056857280f7) (w 0x1ca03dc0a900f5 0x1ec4378d5301ea 0x1844307827d0152 0x1be44148a83159a))) (q (q (w 0x1f62039c67b1066 0x2c4a03dc52901fe 0x124c07a8b5b00be 0x17e34d83a50e72) (w 0x17c4c5807b12c1 0x20a45418acd00e6 0x2642039c0010cf6 0x2b3402f80670ada)) (q (w 0x19ec34d88291506 0x1ee34e800e80bf 0x1cc304860100be 0x74031800100ca) (w 0x11ac046865280bf 0x19245894065815a 0x20602d807a80e7 0x5a02fc01d00be)))))) (q (q (q (q (q (w 0x377435e869b0a3a 0x433d882714f6 0x12628e8048810b 0x146c2f880150505) (w 0x290c5898b5b03fe 0x194200ac0f5074a 0x2342f8805580aa 0xb6c6a980898422)) (q (w 0x54437898b055a 0x29ec37c869b01ea 0x20cc5668a831042 0x19ec414882f104e) (w 0x1a6c024800e8127 0x209c53d869d0d7a 0x17c04280930cf6 0xb92007c01d00c6))) (q (q (w 0x1c0c1d980ed035e 0xa9c2b68067182a 0x266c4bb89631342 0x18c411a800a8093) (w 0x268402fc0170c66 0x37743b3869b0092 0x12600089891336 0x2a4033c0ad0421)) (q (w 0xe9442181ff010b 0x28e34d80148127 0x59411a81d10015 0x258434d801704ba) (w 0x2a0c05140a58146 0x292051c829159a 0x2964148a83159a 0x25e4435809312e9)))) (q (q (q (w 0x1f5c35c8049014a 0x209c54188210392 0xd2c33d8829105e 0xd641ad835306ba) (w 0x6ac08a8b208093 0x18c411e800b0086 0x57403440438c66 0x854014824b043e)) (q (w 0x16c02440298456 0x25d4051867a8093 0x74000804912ee 0x3e007835300c6) (w 0xd0c0ae83130015 0x1b411a822f12ba 0x146444980170046 0x305c13c40238ada))) (q (q (w 0x15f401180498816 0x209c3eb8a0d0b8a 0x20bc57a844b0c02 0x191c5e540638cf6) (w 0x24e4ea8b11077a 0x2bd44db81ff00c6 0x18e4d4867b105e 0x93460b88130c35)) (q (w 0xa44ae833d016a 0x15f42b68519007e 0x44d488930b8a 0xc82014c9730c02) (w 0x18c01489d51832 0x20a45418acd12e6 0x2bd42258827141a 0x44d4867b105e))))) (q (q (q (q (w 0x1c9c12688b68053 0x205440981210a46 0xa52031c61b04f2 0x161438482c305da) (w 0xe32051c2a7067e 0x25746528a030702 0x18c038828d0146 0x17142be8023067a)) (q (w 0x209c3eb8acd1126 0x112c30088330df2 0x26dc014882f15ea 0x1da41f980bb03fe) (w 0x26a433d88291506 0x26dc04989990002 0x266433d882f15ea 0x18e00087691352))) (q (q (w 0x1cc5ad82b1070d 0x2b3414d815312ba 0x19ec41986f91052 0x82039c0011352) (w 0x24b40b9838d0366 0xf9c1d9837b1a8e 0x17bc32486470642 0x2754588860d0be2)) (q (w 0x2b34014806300e6 0x1da441986f91052 0x19ec4178af50896 0x864cc80011352) (w 0x7fc04c80a900fd 0x9c44d48893136e 0x78c3a9895c8053 0x25cc1538d47125a)))) (q (q (q (w 0xecc0ff808b031a 0x2c442f885ef0642 0x841a5802906f6 0x20a456688930896) (w 0x209c3eb882f15ea 0x1da44d489990cf6 0x17c01140218002 0x58c1588b5a8047)) (q (w 0x23410883870be2 0x20bc410811d0816 0x20cc37c88270fae 0x19ec4148a83067a) (w 0x30cc02381b680c7 0x2543a58b5b0562 0x28c4ae8ca51406 0x8c19e806312e6))) (q (q (w 0x7fc3b380bb13aa 0x2b3444989b707e6 0x20bc0e488291506 0x1da44d489990cf6) (w 0x18e010830b0002 0x40c5ad82b10709 0xb3c12687530e56 0x25cc1b7803f12ba)) (q (w 0x28344148acd1126 0xa6c255867b104e 0x1ce00089a903fe 0x24b45ad810d1a59) (w 0x1cc0a9895d0ea6 0x2a0c2b6804b067a 0x44d4867b1052 0x4c384895c80e7))))))))) (q (q (q (q (q (q (q (q (w 0x72c0e2829b0176 0x17c42f78b5b076e 0x275458885810b06 0x266433d882f0392) (w 0x1cc031407f93be 0x18e00087691332 0x1ce1aa811d0109 0x2d6c0db82b1071d)) (q (w 0x47404a808d0e96 0x28c4ae8ca51406 0x8c19e807312e6 0xfcc0ff80990176) (w 0x2a0c5668893136e 0x1f5c41788211052 0x19ec41986f9104e 0x43b489a91332))) (q (q (w 0x7e2011c0630042 0x2d6c16881c503b2 0x30c39587570206 0xd5c4ae824d0ea6) (w 0x224c4b9803f06aa 0x209c5068829159a 0x7fc14d84ab0cf6 0x24b201fc0011352)) (q (w 0x1d4c11c837b048a 0x54c021895d0ab2 0x12c19e803f054e 0x15b4031834b0046) (w 0x74010807f0afa 0x266433d88291506 0x3c3b489a913be 0x2b3400a40218002)))) (q (q (q (w 0x1a8c33d88291506 0x44d489df1332 0x3e0078021130e 0x2c1a1815d010d) (w 0x8d4117851900da 0x562b6801700be 0x7ac5b640218d36 0x8403d40238026)) (q (w 0xfe0078007003a 0x2a0c2498179092d 0x239c40285f10bde 0x304304869b0ece) (w 0x52c0038183007e 0x45c0a1812703b6 0x7201fc001001e 0xfc00780070102))) (q (q (w 0xa8c0698ca6801f 0x7c434d8164803b 0x400e801f0e12 0x19200ec33f0546) (w 0x21c449a403f8f8e 0x35540cb404384ea 0xab449f8bdb1aa6 0x208453d86f90d32)) (q (w 0x209c4198acd1506 0x10c33d8829105e 0x34dc00e89ef0e72 0x21c2021c5e90002) (w 0x2c940df89310c0a 0x22146f382c1013a 0x74021834b06b2 0x42f4833f0546))))) (q (q (q (q (w 0x101428e89fa803b 0x25145ed84650ac6 0x4ec09b839505f2 0xb042b9801f026a) (w 0x2b3441087d70e12 0x20a441788270396 0x277c4db867b0212 0xa8c007801d13b6)) (q (w 0x3c400085e9067e 0x164171401d8b0a 0x15cc0f5812e8087 0x1a6c07a85531676) (w 0x2b345418ad1194a 0x9d442d867b1052 0x3554021405f8e72 0x193c32682db051a))) (q (q (w 0x209c541882114f6 0x308433d8829105e 0x27bc69b83d900be 0x17e04c8d528087) (w 0x2b4434f8455023d 0xe9c08d882916e6 0x257469c867d1676 0x10c44989db1352)) (q (w 0xdfc236404381e2 0x7ac58f816680c7 0x17c42f780af0d36 0x2a0c5548ad10bd2) (w 0x34dc04f867f1052 0x3c02187e70162 0x277a032c01d0002 0x10c03289db0bd6)))) (q (q (q (w 0x760078001003a 0x782013c2a3004d 0x11cc21d84030b62 0x1614549826100d2) (w 0x4c41bd8c868087 0x10c38482c1003e 0x7e19f82a30b0a 0x8fc23587b10f95)) (q (w 0x2b941e983a70087 0x20840e485730c9a 0x19ec414882f159a 0x434c89a3139e) (w 0x34dc0f384ab07b2 0x3c00e801f13a2 0xca2032c4a10002 0x30ac60f827f0606))) (q (q (w 0xa4412f815b0556 0xf3c26980910a76 0x1a6409c895680db 0xde415b407383ce) (w 0x1fe2d185a50106 0x31642328a370809 0x794019807f0c02 0xa4c0ec8d810432)) (q (w 0x2acc69b85eb127e 0x20bc5668ad11042 0x2c43f3867d1052 0xf3c0368073013e) (w 0x1d7c3da403389a6 0x12f41cf83c703ee 0x28342b98ae507a6 0x20840e4826714f6)))))) (q (q (q (q (q (w 0x20bc41381d3159a 0x19fc59d835f1052 0x308434c89cf12ae 0x1cc10589d10956) (w 0x134c1ec8d3703ce 0x3c00e80650066 0xdec6a340738002 0x25b40d3892700ff)) (q (w 0x273c57284bd0766 0x29ec5068d370bd6 0x209c5418ad10392 0x1f9c33e8829105e) (w 0xcc039809f0162 0x74269800100ca 0x107411f4033801e 0x38742c083d303ba))) (q (q (w 0x2b3441081c9009a 0x64414882f038a 0x1c33e8b3b1a72 0x277c0e689db0bd6) (w 0x4157801f13aa 0x74255800f07b2 0xf4c021401f8066 0x7344ea864d0b02)) (q (w 0xe9c03688210392 0x19f469c8945105e 0x17ac00f895d0976 0x1c4ed89a913be) (w 0x400e84ab0066 0x76283800f07b2 0x199456d822f0015 0xa8c6b7815d002e)))) (q (q (q (w 0x7434d8017867e 0x20a434d812a803f 0x269400f89590cfe 0x742e280011116) (w 0x401089a08067 0x23c1cf88aa8087 0x329450380f5017a 0x26bc4418c9d1aa6)) (q (w 0x1a6c35b86b9002a 0x20cc5668a830df2 0x18241ec867b1052 0x182400f80430c1e) (w 0x10e019801d001e 0xbec18f800308d9 0x2b4456680a900d6 0xcca001c67d1052))) (q (q (w 0xd6c1468651042e 0x226c57381ef0006 0xb6c00a89a106be 0x283437c8ca50d36) (w 0x2b3441081c914f6 0x20a441788271066 0x266c00f894d0cfa 0x3c1ec800110e6)) (q (w 0x1960218033003a 0x2e1451c802f0201 0x7ac397852703ae 0x329422a808f0112) (w 0x11cc10f843c80d7 0xa9c5be806900e7 0x11c41a58311072a 0x2240b68d5303fe))))) (q (q (q (q (w 0xf6403589551136 0x540008739001e 0x2b3434d82db01ea 0x1f5c53d8ad11506) (w 0xc0c0802e80d7 0x14ac37a80ac8007 0xd7c001831b04ce 0x7dc00283c68007)) (q (w 0xa4c05687570f5a 0xb3c38d838d0372 0x1af40ca81990326 0x1be4001807106ba) (w 0xe1af81c90b02 0x19443ab837f1c09 0x2b401786bd18b2 0x1d41e984490882))) (q (q (w 0x26bc2c0835f0006 0x253c34d8455002a 0x283437c806b10ee 0x2b4441081c914f6) (w 0x20bc4138833159a 0x3c1ec867b1052 0x1940218033003a 0x10b46b24003803e)) (q (w 0x182401080c0800b 0xbe00e80030296 0x2a404580ad16b1 0x85c02a4033819e) (w 0x7ac51c80d68087 0xe9c2f7857280ab 0x207c4038ae700aa 0x1154019828d0086)))) (q (q (q (w 0x2b345418ad1194a 0x354a02ac2db0d36 0xca032c455150a 0x19c02987d51482) (w 0x2a435d8065007e 0xbec0e2857680cb 0x87c21e8293072a 0x11c4034865108e6)) (q (w 0xcc028816d08d6 0x2a43e383d9194a 0x193c03182fa80a3 0x1e0422a80ad1696) (w 0xd2c5be80511002 0xf6405480650d7a 0x10a028c2db0d36 0xa341368173066a))) (q (q (w 0x564153805106b6 0x20745718ae703de 0x1543c2879b100a 0x1a6c00a80c107b2) (w 0xf145d740518306 0x5406080510a4e 0x52c00e800f0d36 0x14606e8001022e)) (q (w 0x193c02ac5f10085 0x18e1ad828d02e6 0x49a010c0210039 0x2eac1134025804a) (w 0x94179803d009e 0x10c14482930346 0xf6403184550066 0x1f743bd8001022e))))))) (q (q (q (q (q (q (w 0x16041d987fb194a 0x5640a58ae303ca 0x3743c3889b03de 0x49c40380c115ce) (w 0x208437c80210306 0x14442288471092 0xc093802f003e 0x2d641114003801e)) (q (w 0x1ea00fcd53015a 0x12400a40038006 0x2572010c5c50afa 0x154c012c4710b0a) (w 0xec4054803f02da 0x844ea860d01ea 0x2a0c56680071126 0x863eb8a0d15a2))) (q (q (w 0xbe04c80470719 0x315c2b481d902c5 0x9c41378c811aa6 0x2514149802f04f2) (w 0x15b400a80bf067a 0x1c44985c50afa 0x2802023c6010616 0x6e2024c33f012e)) (q (w 0xbc3ec864901f6 0xcc03787210a46 0x224c652855301ea 0x20a45688a83159a) (w 0x1f5c03c88330df2 0x26dc4d4867b104e 0xfa027c60d000e 0xbc05480771aa6)))) (q (q (q (w 0x12419e89450526 0x1834027895d002e 0x844b9804713aa 0x224c2e283d900f2) (w 0x20844148a83159a 0x209c3eb882f1566 0x26a433d88330df2 0x5e1858007136e)) (q (w 0x12542c280cb12b9 0x26a40b6851708e2 0x140a010c0150002 0x5440e9805d1b5a) (w 0x161439f810512ba 0x2b407e8447077e 0x1640eb8a070bd2 0xcf401080890a3e))) (q (q (w 0x3c1ec80150816 0x2b445418acd1126 0x20bc41088290f22 0x26a433d88270fae) (w 0xc2c003800113be 0x1f42a98036808f 0x13407a83b1044a 0x43c5c08a650466)) (q (w 0x275400c858115ce 0x2b3444983d9008e 0x20844148ad11506 0x1f5c506882f0392) (w 0x26dc4d4867b104e 0xc4ef8017000e 0xde000800f003a 0x62c017803118b9))))) (q (q (q (q (w 0xda42a8402f800e 0x18462c800b128a 0x281c2f480ed0882 0x10fc28f805903ae) (w 0x8419e802f0112 0x224c00783d9002a 0x20bc41088291506 0x20cc37c88270fae)) (q (w 0x44ef89a90cf6 0x354c019400b800e 0xcdc021401580ee 0x22ea010c28d04da) (w 0x2ec07684ed05e6 0x48402e87d9125a 0x1d6439081f70a46 0x3d42a9808b00de))) (q (q (w 0x1244ae8021002a 0x2a0c44983d90416 0xc2c41986f915a2 0x1f5c0e48a6512e6) (w 0x20a4566804d104e 0x26a433d882f1042 0x52010c007136e 0xa4c0f6804300be)) (q (w 0x29940268021128a 0x25cc00589d50032 0x3c1ec8017006e 0x2b34449801d0b8a) (w 0x72441088291506 0x1be441387d7105e 0x26dc4d4867b1066 0xc003800113be)))) (q (q (q (w 0x944019400b8616 0x25cc6a983b1182e 0x560038893048e 0x80c0f5814d0e25) (w 0x2dcc091839f074e 0xbbc05d892d07e6 0x72c0e782c1058e 0x354c1c685690656)) (q (w 0x9bc135800d1902 0x2a0c4138893069e 0x20cc37c882f1566 0x310c4ae82a10526) (w 0x26a433d882915a2 0x2b40bf400d800e 0x20544098d530476 0x9e430d83510322))) (q (q (w 0x2fc4a28293001a 0x224c2e2857d0ada 0x20cc37c88291506 0x209c3eb80790c02) (w 0x1c4db89a90cf6 0x101420a83d6801b 0xac01e8473087a 0x11c44ae892d09da)) (q (w 0xfc0b68c79180e 0xec0148395074e 0x2ac0548707003e 0x2b3444983d901de) (w 0x20844148ad11506 0x1be44188ac9105e 0x209c3eb80791066 0x1c4db89a90cf6)))))) (q (q (q (q (q (w 0x82c00689d50c1a 0x2ec0e58d3c802f 0x7ac38b84950aea 0xbb414583a70d46) (w 0x59a00fca83159a 0xcb435180f503d6 0x354c128801f12ba 0x2b34449801706a2)) (q (w 0x20cc37c88291506 0x261c00389a90cf6 0xcc029803e802f 0x5d45b9401f8152) (w 0x86198838f02e2 0xd441c681930081 0x25141498021003e 0x344ea860d002e))) (q (q (w 0x3c1ec8079002a 0x20a45418acd1126 0x1f5c506882f1042 0x19ec41986f9104e) (w 0x44ef89b71352 0x842006c987000e 0xec400ac0890bde 0x224c12389731aa6)) (q (w 0xf40a24017800e 0x24b41d984ed0056 0xec4ea8c070b02 0x2ac4a2870717f2) (w 0xe541a5834f0526 0x7fc6a9802112ba 0x224c1ec801518f2 0xa4c02a4015800e)))) (q (q (q (w 0x1cc6fb402190e2 0x7dc351831f0bd2 0xe541d3808b0eb2 0xb2c56682ed0516) (w 0x11b407a80228053 0xa44ae832d0d46 0x275400c8ae704a2 0x354c01089450062)) (q (w 0x540c5807106a2 0x224c00783d9002e 0x20a45688a83159a 0x283441781c91042) (w 0x1be44188ac9104e 0x26dc4d4867b1066 0x261c003800113be 0x74001800b001a))) (q (q (w 0x1aac0668494802b 0x1ca4351896503d6 0x3f4045808f0e8e 0x91c4b98d53165e) (w 0x257200bc9871126 0x1145f4892d034e 0x11042218a068043 0x8453289d48047)) (q (w 0x5c0118c59128a 0x75c2f885ef01da 0x3c006801500b2 0x20a45688a83003a) (w 0x283441781c91042 0x20cc37c88270fae 0x277c4db89a90cf6 0x2c00180070002))))) (q (q (q (q (w 0xc02d801c8007 0x277c006c07b0017 0xda41b38200802b 0x69c4964017804e) (w 0x18040168b4b0216 0x7646c081e50b4a 0x54c036895d128a 0x2a0c00a83cf0ada)) (q (w 0x2acc410882915a2 0x74001867d105e 0x2c00089a9001e 0x5b422a80248043) (w 0x15ca011c0011352 0x7cc07c86490406 0x2844167838d0492 0x7c1ab8161070a))) (q (q (w 0x2b341ec860b0046 0x2834410882915a2 0x224c41986f9104e 0x27544b9810f1352) (w 0x20bc0e480150042 0x3c00e80010cfa 0x5546b740238016 0x39c55d866506fa)) (q (w 0x25c38482c105f2 0x456682a3067e 0xdec07684c4804b 0xad41bf8027859e) (w 0xf0432885ef0026 0x20a4568844107a6 0x2e044138a0d1042 0x20bc0e485810766)))) (q (q (q (w 0xd5c01340138cfa 0x257422a8013003e 0x1341d98945004a 0x8c00c85811712) (w 0x134c1ec8973021e 0x20a45688acd002a 0x283441781c91042 0x224c007867d104e)) (q (w 0x7400180011352 0x4e005802113aa 0x69c5c285170371 0x665688a83159a) (w 0x324096833d0021 0x82c086892d0366 0x3384064801a8023 0x7c00889450bda))) (q (q (w 0x5c4ae8ca508aa 0x2b341ec860b0c1a 0x20844148ad11506 0x20c4564882f1566) (w 0x26a4449804b0cfa 0xdfc0cb401193aa 0x193432785171a1e 0x2e1400c833d07a6)) (q (w 0x257403f892d034e 0x442c083b3002e 0x26a401089d50026 0x54025800b1126) (w 0x20a45688a83159a 0x1be441781c91042 0xc000867d1066 0x1ec005c00f003a)))))))) (q (q (q (q (w 0x4e1e78c288023 0x7c3a88c79120d 0xcc401c4017819e 0x5c0b0838501f2) (w 0x1c5c12185730aea 0x854115824b0292 0x27540f9860b0d46 0xf643008c170026)) (q (w 0x1cf45688acd002a 0x1be441788211052 0x91c4d488931066 0x25cc3fc81e5144e) (w 0x28340058011130e 0xc000867d104e 0xa4200ac00f003a 0x4e12980130c66))) (q (q (w 0xecc26386a30455 0x5400989d50b02 0x289c3fc80ed03ca 0x20bc0e484d312e6) (w 0xc33e8827141a 0x444c3800f003a 0x307c26140138016 0x134c35182150456)) (q (w 0xc009800b130e 0x1a001c011001e 0xb54001c003001a 0x141a006c07b0017) (w 0x145c663400f8016 0x46c5db82b48023 0x2b4456685750ae6 0x4c00281fa8027)))) (q (q (q (w 0x2c4c38c7905ae 0x1a044148a8315a2 0x17d42e286e10c8a 0x257400089a91126) (w 0x3c00680031c4a 0xc00680068007 0x1602b80039562 0x14003c25b0005)) (q (w 0x2e3698390800b 0xc13b81bd0a0d 0x43c531801e801b 0x26c44e783e10816) (w 0x4434f89d712da 0x7243eb8ae917d6 0x2b34541882115ea 0x1a04414882f104e))) (w 0x1f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,213),(1,254),(2,181),(3,224),(4,17114677368),(5,140203907539131),(6,1892577),(7,4868357730335917248883903014068277),(8,1531273906789720093),(25,7220817619041424732943491440803844),(26,15101018203),(77,2089050),(80,140202833567927),(135,1612350795918270511),(208,140203907621051),(228,3481959),(313,17114234932),(398,140201558532283),(498,140202833559735),(580,1153061708313141463),(643,1917114),(754,17181794491),(1286,3383607),(1345,3416405),(1382,3416421),(1396,2916357),(1469,140202833797310),(1525,128657088274516),(1618,195720653479981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2105252 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0x400781a10a0d 0x1400182730136 0x135c493400f801a 0xcc07680f3098e) (w 0x273c65282cf021e 0x4434f89d712da 0x7245068ae917d6 0x20bc4138acd1506)) (q (w 0x10fc22f86811052 0x26c000800b063a 0x14e4006800504e6 0x2dec1a586d50912) (w 0x62838003001e 0x1601a86d50bc9 0x6001809b0002 0xc00080a107c9))) (w 0x26c00280030012 0x70006 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h32 h44 h48 h50 h52 h58 h59 h61 h64 h81 h97 h110 h114 h122 h123 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2105252 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3783,(R u1 Z6 1),(R u1 Z6 1)⟩,Z933,Z1844,Z2806⟩,⟨⟨(R u71 Z309 71),(R Z3924 u48 48),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1153 71),(R u121 Z2093 121),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z495,Z4003,Z495,Z495⟩,(R Z1422 u96 96),(R u61 Z2286 61),Z3341⟩,⟨⟨(R u70 Z667 70),Z4085,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1595 32),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3570⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,Z986,Z1905,Z2835⟩,⟨⟨(R u1 Z370 1),Z3945,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1246 121),(R Z2165 u110 110),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z529,Z4023,Z529,Z529⟩,(R Z1476 u125 125),Z2394,Z3401⟩,⟨⟨(R u71 Z720 71),Z4117,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1704,(R Z2644 u123 123),Z3619⟩⟩,⟨⟨⟨Z189,Z3880,Z189,Z189⟩,Z1057,(R u7 Z1965 7),Z2857⟩,⟨⟨Z428,(R Z3963 u48 48),Z428,Z428⟩,(R Z1317 u122 122),Z2218,Z3246⟩,⟨⟨Z575,Z4044,Z575,Z575⟩,(R u126 Z1516 126),Z2419,Z3445⟩,⟨⟨(R Z790 u96 96),Z4137,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1758,(R Z2697 u114 114),Z3663⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3906,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1102 70),(R u71 Z2004 71),Z2897⟩,⟨⟨Z463,Z3983,Z463,Z463⟩,Z1365,Z2261,(R u126 Z3304 126)⟩,⟨⟨Z619,Z4065,Z619,Z619⟩,Z1552,(R Z2482 u110 110),Z3508⟩,⟨⟨(R (R Z894 u81 81) u114 114),Z4166,(R (R Z894 u81 81) u114 114),(R (R Z894 u81 81) u114 114)⟩,(R (R Z1820 u44 44) u52 52),(R Z2748 u125 125),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z950 u81 81),Z1849,Z2811⟩,⟨⟨(R u71 Z313 71),Z3930,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1163,(R u121 Z2106 121),Z3096⟩,⟨⟨Z506,Z4007,Z506,Z506⟩,(R Z1427 u96 96),Z2320,Z3372⟩,⟨⟨(R Z682 u110 110),Z4102,(R Z682 u110 110),(R Z682 u110 110)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R (R Z2619 u52 52) u59 59),Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3859,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1000,(R u6 Z1921 6),Z2839⟩,⟨⟨(R u65 Z399 65),Z3949,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1258 121),(R (R Z2169 u110 110) u122 122),(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4028,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R Z1480 u125 125),Z2401,Z3415⟩,⟨⟨(R u71 Z727 71),Z4122,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1715,Z2679,Z3639⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3886,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1071 6),(R u7 Z1976 7),Z2863⟩,⟨⟨Z437,Z3969,Z437,Z437⟩,(R Z1321 u122 122),(R Z2222 u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z580,Z4049,Z580,Z580⟩,(R Z1528 u96 96),Z2424,Z3471⟩,⟨⟨(R (R Z814 u25 25) u49 49),(R Z4143 u48 48),(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1769,(R Z2723 u49 49),Z3690⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3910,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1118 7),Z2023,Z2908⟩,⟨⟨Z472,Z3987,Z472,Z472⟩,(R Z1373 u123 123),Z2265,Z3318⟩,⟨⟨(R Z628 u69 69),(R Z4069 u48 48),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1572,Z2486,Z3514⟩,⟨Z902,Z1826,Z2753,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3817,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z963,(R Z1876 u5 5),Z2815⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3934,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 Z1178 32),Z2135,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z513,Z4013,Z513,Z513⟩,Z1456,(R (R Z2327 u110 110) u125 125),Z3378⟩,⟨⟨(R u7 Z694 7),Z4107,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u1 Z1644 1),Z2626,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3863,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1004,Z1926,Z2844⟩,⟨⟨(R u65 Z408 65),Z3955,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1286,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z556,Z4033,Z556,Z556⟩,(R u32 Z1484 32),Z2410,Z3427⟩,⟨⟨Z739,Z4127,Z739,Z739⟩,(R (R Z1744 u97 97) u114 114),Z2683,Z3645⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3898,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1077 6),(R u71 Z1991 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z448,Z3973,Z448,Z448⟩,(R (R (R Z1346 u25 25) u28 28) u59 59),Z2253,(R u126 Z3291 126)⟩,⟨⟨(R Z601 u5 5),Z4054,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1537 32),Z2432,Z3489⟩,⟨⟨Z850,Z4154,Z850,Z850⟩,Z1789,Z2732,Z3707⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3916,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1130 7),Z2043,(R u121 Z2942 121)⟩,⟨⟨Z478,Z3993,Z478,Z478⟩,Z1405,Z2269,Z3325⟩,⟨⟨(R u6 Z644 6),Z4074,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1578,(R u50 Z2560 50),Z3524⟩,⟨Z911,Z1833,(R u50 Z2766 50),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3825,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z977 u28 28) u52 52),Z1892,Z2824⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3941,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1196,(R (R Z2143 u44 44) u58 58),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z522,Z4017,Z522,Z522⟩,Z1462,(R (R Z2352 u48 48) u62 62),Z3385⟩,⟨⟨(R u7 Z704 7),Z4112,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u50 Z1696 50),Z2639,Z3614⟩⟩,⟨⟨⟨Z163,Z3867,Z163,Z163⟩,Z1045,(R u70 Z1947 70),Z2849⟩,⟨⟨Z417,Z3959,Z417,Z417⟩,(R (R Z1295 u28 28) u58 58),Z2201,(R u61 Z3226 61)⟩,⟨⟨Z568,Z4039,Z568,Z568⟩,(R Z1506 u62 62),Z2414,Z3436⟩,⟨⟨Z772,(R Z4132 u48 48),Z772,Z772⟩,Z1751,Z2693,Z3653⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3902,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1093 70),(R u71 Z1999 71),Z2888⟩,⟨⟨Z454,Z3979,Z454,Z454⟩,Z1353,Z2257,Z3296⟩,⟨⟨Z612,Z4059,Z612,Z612⟩,(R u32 Z1541 32),Z2468,Z3500⟩,⟨⟨(R u50 Z860 50),Z4159,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1799,Z2739,Z3716⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3920,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1146 71),Z2060,Z3052⟩,⟨⟨Z486,Z3997,Z486,Z486⟩,Z1415,Z2274,Z3333⟩,⟨⟨(R u6 Z651 6),Z4080,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1583 u96 96),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3564⟩,⟨Z921,Z1839,(R u126 Z2788 126),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3784,(R u1 Z15 1),(R u1 Z15 1)⟩,Z942,Z1846,Z2807⟩,⟨⟨(R u71 Z310 71),Z3927,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1155 71),(R u121 Z2096 121),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z496,Z4004,Z496,Z496⟩,(R Z1423 u96 96),(R Z2298 u41 41),Z3351⟩,⟨⟨(R u70 Z670 70),Z4086,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1601 32),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z990,(R u6 Z1915 6),Z2836⟩,⟨⟨(R u1 Z373 1),Z3946,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1249 121),(R (R Z2166 u110 110) u122 122),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z532,(R Z4024 u48 48),Z532,Z532⟩,(R Z1477 u125 125),Z2395,Z3403⟩,⟨⟨(R u71 Z721 71),Z4118,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u50 Z1705 50),(R Z2645 u123 123),Z3620⟩⟩,⟨⟨⟨Z190,Z3881,Z190,Z190⟩,(R u6 Z1060 6),(R u7 Z1967 7),Z2858⟩,⟨⟨Z431,(R Z3964 u48 48),Z431,Z431⟩,(R Z1318 u122 122),(R Z2219 u123 123),Z3247⟩,⟨⟨Z577,Z4045,Z577,Z577⟩,(R u126 Z1517 126),Z2420,Z3446⟩,⟨⟨(R Z791 u96 96),Z4139,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1760,(R Z2699 u114 114),Z3665⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3907,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1103 70),Z2005,Z2899⟩,⟨⟨Z466,Z3984,Z466,Z466⟩,(R Z1370 u123 123),Z2262,Z3307⟩,⟨⟨Z622,Z4066,Z622,Z622⟩,Z1553,(R Z2483 u110 110),Z3509⟩,⟨(R (R Z896 u81 81) u114 114),(R (R Z1823 u44 44) u52 52),(R Z2750 u125 125),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3791,(R u65 Z25 65),(R u65 Z25 65)⟩,Z951,Z1850,Z2812⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3931,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u32 Z1168 32),(R u121 Z2109 121),Z3097⟩,⟨⟨Z507,Z4008,Z507,Z507⟩,Z1428,(R (R Z2323 u110 110) u125 125),Z3373⟩,⟨⟨Z686,Z4103,Z686,Z686⟩,(R (R u32 Z1611 32) u64 64),Z2621,Z3578⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3860,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1001,(R u6 Z1923 6),Z2840⟩,⟨⟨(R u65 Z402 65),Z3950,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1261 121),Z2170,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4029,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1481,(R Z2404 u48 48),Z3422⟩,⟨⟨(R u71 Z729 71),Z4123,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1730,Z2680,Z3641⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3895,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u6 Z1073 6),(R u7 Z1977 7),Z2875⟩,⟨⟨Z440,Z3970,Z440,Z440⟩,Z1322,Z2250,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z587,Z4051,Z587,Z587⟩,Z1534,Z2425,Z3472⟩,⟨⟨Z845,(R Z4144 u48 48),Z845,Z845⟩,Z1777,Z2727,Z3691⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3911,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1120 7),(R Z2033 u48 48),Z2909⟩,⟨⟨Z473,Z3988,Z473,Z473⟩,(R Z1374 u123 123),Z2266,Z3319⟩,⟨⟨(R Z630 u69 69),Z4071,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1573,(R Z2487 u110 110),Z3515⟩,⟨Z903,Z1827,(R u50 Z2754 50),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3818,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z973 u28 28) u52 52),(R Z1878 u5 5),Z2817⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3937,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1181 32),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z516,Z4014,Z516,Z516⟩,Z1457,(R Z2328 u125 125),Z3380⟩,⟨⟨(R u7 Z695 7),Z4108,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1661 u41 41) u49 49),Z2627,Z3602⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,(R Z1027 u5 5),(R u70 Z1938 70),Z2845⟩,⟨⟨(R u65 Z409 65),Z3956,(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),(R (R (R Z2194 u41 41) u44 44) u59 59),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,⟨⟨Z559,Z4034,Z559,Z559⟩,Z1487,Z2411,Z3432⟩,⟨⟨(R u32 Z745 32),Z4128,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1746,Z2690,Z3649⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3899,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1086 70),(R u71 Z1993 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z450,Z3974,Z450,Z450⟩,(R (R Z1347 u28 28) u59 59),Z2254,(R u126 Z3292 126)⟩,⟨⟨(R Z602 u5 5),(R Z4055 u48 48),(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1538 32),Z2433,Z3491⟩,⟨⟨(R u50 Z854 50),Z4155,(R u50 Z854 50),(R u50 Z854 50)⟩,(R Z1794 u97 97),Z2733,Z3708⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3917,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1139 71),Z2048,(R u121 Z2943 121)⟩,⟨⟨Z480,Z3994,Z480,Z480⟩,Z1409,Z2271,Z3326⟩,⟨⟨(R u6 Z647 6),Z4076,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1579,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3545⟩,⟨Z913,Z1834,(R Z2777 u62 62),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3826,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z979,(R (R Z1900 u69 69) u97 97),Z2832⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3942,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1210 u96 96),Z2147,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z526,Z4018,Z526,Z526⟩,Z1465,(R (R Z2353 u48 48) u62 62),Z3386⟩,⟨⟨(R u7 Z706 7),Z4113,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1698,(R Z2641 u123 123),Z3615⟩⟩,⟨⟨⟨Z164,Z3868,Z164,Z164⟩,(R (R Z1051 u69 69) u81 81),(R u70 Z1950 70),Z2850⟩,⟨⟨Z421,Z3960,Z421,Z421⟩,Z1296,Z2203,(R u61 Z3227 61)⟩,⟨⟨Z569,(R Z4040 u48 48),Z569,Z569⟩,Z1512,Z2415,Z3437⟩,⟨⟨Z778,Z4134,Z778,Z778⟩,Z1752,(R Z2694 u114 114),Z3656⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3903,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1095 70),(R u71 Z2000 71),Z2889⟩,⟨⟨Z457,Z3980,Z457,Z457⟩,Z1354,Z2258,Z3298⟩,⟨⟨Z613,Z4060,Z613,Z613⟩,(R u32 Z1543 32),Z2469,Z3501⟩,⟨⟨(R u50 Z863 50),Z4161,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1800,Z2742,Z3718⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3921,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1148 71),Z2061,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z487,Z3998,Z487,Z487⟩,Z1416,Z2275,Z3335⟩,⟨⟨(R u6 Z653 6),Z4081,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1584 u96 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3566⟩,⟨Z924,Z1840,(R u126 Z2793 126),Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3786,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z945 u81 81),Z1847,Z2808⟩,⟨⟨(R u71 Z311 71),Z3928,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1156 71),(R u121 Z2100 121),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z503,Z4005,Z503,Z503⟩,(R Z1424 u96 96),Z2313,Z3352⟩,⟨⟨(R u70 Z673 70),Z4087,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 (R Z1608 u28 28) 32),(R (R Z2617 u49 49) u52 52),Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z995,(R u6 Z1918 6),Z2837⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3947,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u121 Z1252 121),(R Z2167 u122 122),(R (R u61 Z3129 61) u62 62)⟩,⟨⟨Z538,Z4026,Z538,Z538⟩,(R Z1478 u125 125),Z2396,Z3410⟩,⟨⟨(R u71 Z723 71),Z4119,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u50 Z1707 50),(R Z2646 u123 123),Z3629⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3883,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1063 6),(R u7 Z1968 7),Z2859⟩,⟨⟨Z433,Z3967,Z433,Z433⟩,(R Z1319 u122 122),(R Z2220 u123 123),Z3257⟩,⟨⟨Z578,Z4047,Z578,Z578⟩,(R u126 Z1525 126),Z2421,Z3469⟩,⟨⟨(R u1 Z795 1),(R Z4141 u48 48),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1763,Z2700,Z3675⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3908,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1110,Z2011,Z2906⟩,⟨⟨Z468,Z3985,Z468,Z468⟩,(R Z1371 u123 123),Z2263,(R Z3315 u96 96)⟩,⟨⟨Z625,Z4067,Z625,Z625⟩,Z1560,(R Z2484 u110 110),Z3510⟩,⟨Z898,(R (R Z1824 u44 44) u52 52),(R Z2751 u125 125),Z3735⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3792,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z952,Z1851,Z2813⟩,⟨⟨Z315,Z3932,Z315,Z315⟩,(R u32 Z1172 32),(R Z2112 u97 97),Z3098⟩,⟨⟨Z510,Z4009,Z510,Z510⟩,(R Z1449 u25 25),(R (R Z2325 u110 110) u125 125),Z3375⟩,⟨⟨(R u7 Z688 7),Z4104,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2623,Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1002,(R u6 Z1924 6),Z2841⟩,⟨⟨(R u65 Z403 65),Z3951,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1263 u81 81),Z2188,(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4031,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u32 Z1482 32),(R Z2406 u48 48),Z3424⟩,⟨⟨(R u71 Z730 71),(R Z4124 u48 48),(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1742 u97 97) u114 114),Z2681,Z3642⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3896,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1074 6),(R u7 Z1978 7),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z442,Z3971,Z442,Z442⟩,(R (R (R Z1344 u25 25) u28 28) u59 59),Z2251,(R Z3261 u125 125)⟩,⟨⟨Z590,Z4052,Z590,Z590⟩,(R u32 Z1535 32),Z2427,Z3477⟩,⟨⟨Z847,(R Z4146 u48 48),Z847,Z847⟩,Z1778,Z2729,Z3692⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3912,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1127 7),(R Z2035 u48 48),Z2910⟩,⟨⟨Z474,Z3991,Z474,Z474⟩,Z1403,Z2267,Z3320⟩,⟨⟨Z633,Z4072,Z633,Z633⟩,Z1575,(R u121 Z2525 121),Z3517⟩,⟨Z905,Z1828,(R u50 Z2759 50),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3820,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z975 u28 28) u52 52),Z1881,Z2818⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3938,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1186,(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z519,Z4015,Z519,Z519⟩,Z1459,Z2334,Z3382⟩,⟨⟨(R u7 Z701 7),Z4109,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1693,Z2633,Z3611⟩⟩,⟨⟨⟨Z161,Z3865,Z161,Z161⟩,Z1034,(R u70 Z1941 70),Z2846⟩,⟨⟨(R u65 Z411 65),Z3957,(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),(R (R Z2195 u44 44) u59 59),Z3211⟩,⟨⟨Z565,Z4037,Z565,Z565⟩,(R u32 Z1492 32),Z2412,Z3433⟩,⟨⟨(R u32 Z751 32),Z4129,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1748,Z2691,Z3651⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3900,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1089 70),(R u71 Z1994 71),Z2886⟩,⟨⟨Z451,Z3977,Z451,Z451⟩,Z1349,Z2255,(R u126 Z3293 126)⟩,⟨⟨Z609,Z4057,Z609,Z609⟩,(R u32 Z1539 32),Z2434,Z3495⟩,⟨⟨Z856,Z4157,Z856,Z856⟩,(R Z1795 u97 97),Z2736,Z3712⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3918,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1142 71),Z2054,(R u121 Z2944 121)⟩,⟨⟨Z481,Z3995,Z481,Z481⟩,Z1410,Z2272,Z3328⟩,⟨⟨(R u6 Z648 6),Z4078,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1581 u96 96),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3546⟩,⟨Z916,Z1835,(R u126 Z2781 126),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3827,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z981,(R (R Z1901 u69 69) u97 97),Z2833⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3943,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1213 u96 96),Z2158,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z527,Z4020,Z527,Z527⟩,Z1468,Z2382,Z3388⟩,⟨⟨(R u71 Z714 71),Z4114,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u50 Z1699 50),(R Z2642 u123 123),Z3616⟩⟩,⟨⟨⟨Z187,Z3872,Z187,Z187⟩,(R (R Z1053 u69 69) u81 81),(R Z1952 u110 110),Z2855⟩,⟨⟨Z424,Z3961,Z424,Z424⟩,Z1301,Z2209,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z572,Z4042,Z572,Z572⟩,Z1513,Z2416,Z3439⟩,⟨⟨(R Z786 u96 96),Z4135,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1754,(R Z2695 u114 114),Z3658⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3904,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1097 70),(R u71 Z2002 71),Z2890⟩,⟨⟨Z459,Z3981,Z459,Z459⟩,Z1359,Z2259,(R u126 Z3301 126)⟩,⟨⟨Z616,Z4062,Z616,Z616⟩,(R u32 Z1544 32),Z2471,Z3505⟩,⟨⟨Z866,Z4162,Z866,Z866⟩,Z1803,Z2745,Z3719⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3922,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1150 71),Z2062,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z490,(R Z3999 u48 48),Z490,Z490⟩,Z1417,Z2276,Z3337⟩,⟨⟨(R u70 Z661 70),(R Z4082 u48 48),(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1585 u96 96),Z2594,Z3568⟩,⟨Z929,Z1841,(R u126 Z2794 126),Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3787,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z947 u81 81),Z1848,Z2809⟩,⟨⟨(R u71 Z312 71),Z3929,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1158,(R u121 Z2102 121),Z3095⟩,⟨⟨Z504,Z4006,Z504,Z504⟩,(R Z1426 u96 96),Z2317,Z3353⟩,⟨⟨(R u70 Z676 70),Z4089,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3858,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z998,(R u6 Z1920 6),Z2838⟩,⟨⟨(R u65 Z396 65),Z3948,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1255 121),(R (R Z2168 u110 110) u122 122),(R u126 Z3199 126)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4027,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1479 u125 125),Z2399,Z3413⟩,⟨⟨(R u71 Z726 71),Z4120,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u50 Z1710 50),Z2678,Z3633⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3884,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1069 6),(R u7 Z1971 7),Z2862⟩,⟨⟨Z434,Z3968,Z434,Z434⟩,(R Z1320 u122 122),(R Z2221 u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z579,Z4048,Z579,Z579⟩,(R u126 Z1526 126),Z2422,Z3470⟩,⟨⟨(R u1 Z798 1),(R Z4142 u48 48),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1768,Z2703,Z3689⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3909,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1116 7),Z2017,Z2907⟩,⟨⟨Z469,Z3986,Z469,Z469⟩,(R Z1372 u123 123),Z2264,Z3317⟩,⟨⟨(R Z627 u69 69),Z4068,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1571,(R Z2485 u110 110),Z3512⟩,⟨Z900,(R (R Z1825 u44 44) u52 52),(R Z2752 u125 125),Z3743⟩⟩⟩,⟨⟨⟨⟨Z35,Z3801,Z35,Z35⟩,Z957,Z1852,Z2814⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3933,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u32 Z1174 32),Z2117,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z512,Z4010,Z512,Z512⟩,Z1455,(R (R Z2326 u110 110) u125 125),Z3376⟩,⟨⟨(R u7 Z691 7),(R Z4105 u48 48),(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2624,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3862,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1003,(R u6 Z1925 6),Z2843⟩,⟨⟨(R u65 Z405 65),Z3952,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1269,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩,⟨⟨Z554,Z4032,Z554,Z554⟩,(R u32 Z1483 32),Z2409,Z3425⟩,⟨⟨(R u71 Z732 71),Z4126,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1743 u97 97) u114 114),Z2682,Z3644⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3897,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1076 6),(R u71 Z1988 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z443,Z3972,Z443,Z443⟩,(R (R (R Z1345 u25 25) u28 28) u59 59),Z2252,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z599,Z4053,Z599,Z599⟩,(R u32 Z1536 32),Z2430,Z3488⟩,⟨⟨(R u50 Z849 50),Z4153,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1780,Z2730,Z3696⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3915,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1129 7),Z2042,Z2911⟩,⟨⟨Z477,Z3992,Z477,Z477⟩,Z1404,Z2268,Z3321⟩,⟨⟨(R u6 Z635 6),Z4073,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1576,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3521⟩,⟨Z907,Z1831,(R u50 Z2765 50),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3823,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z976 u28 28) u52 52),Z1886,Z2823⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3940,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1190,(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z3103 u123 123)⟩,⟨⟨Z521,Z4016,Z521,Z521⟩,Z1460,Z2336,Z3384⟩,⟨⟨(R u7 Z703 7),Z4110,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1695,Z2636,Z3613⟩⟩,⟨⟨⟨Z162,Z3866,Z162,Z162⟩,Z1039,(R u70 Z1944 70),Z2847⟩,⟨⟨(R u65 Z412 65),Z3958,(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),Z2197,(R u61 Z3225 61)⟩,⟨⟨Z567,Z4038,Z567,Z567⟩,(R u32 Z1493 32),Z2413,Z3434⟩,⟨⟨(R Z761 u48 48),Z4131,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1749,Z2692,Z3652⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3901,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1091 70),(R u71 Z1997 71),Z2887⟩,⟨⟨Z453,Z3978,Z453,Z453⟩,Z1350,Z2256,Z3295⟩,⟨⟨Z610,Z4058,Z610,Z610⟩,(R u32 Z1540 32),Z2467,Z3498⟩,⟨⟨(R u50 Z858 50),Z4158,(R u50 Z858 50),(R u50 Z858 50)⟩,(R Z1798 u97 97),Z2738,Z3713⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3919,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1144 71),Z2059,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z484,Z3996,Z484,Z484⟩,Z1411,Z2273,Z3331⟩,⟨⟨(R u6 Z650 6),Z4079,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1582 u96 96),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3563⟩,⟨Z919,Z1837,(R u126 Z2787 126),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3828,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z985,(R (R Z1904 u69 69) u97 97),Z2834⟩,⟨⟨Z368,Z3944,Z368,Z368⟩,(R Z1215 u96 96),(R (R Z2164 u110 110) u122 122),(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z528,Z4021,Z528,Z528⟩,Z1471,Z2393,Z3390⟩,⟨⟨(R u71 Z717 71),(R Z4115 u48 48),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u50 Z1701 50),Z2643,Z3617⟩⟩,⟨⟨⟨Z188,Z3875,Z188,Z188⟩,(R (R Z1055 u69 69) u81 81),Z1958,Z2856⟩,⟨⟨Z425,Z3962,Z425,Z425⟩,Z1307,(R Z2217 u123 123),Z3245⟩,⟨⟨Z574,Z4043,Z574,Z574⟩,(R u126 Z1514 126),Z2418,Z3441⟩,⟨⟨(R Z789 u96 96),Z4136,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1757,(R Z2696 u114 114),Z3660⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3905,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1100 70),(R u71 Z2003 71),Z2896⟩,⟨⟨Z460,Z3982,Z460,Z460⟩,Z1360,Z2260,(R u126 Z3302 126)⟩,⟨⟨Z618,Z4063,Z618,Z618⟩,Z1547,Z2478,Z3506⟩,⟨⟨Z882,Z4164,Z882,Z882⟩,Z1812,(R Z2747 u125 125),Z3721⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3923 u48 48),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1152 71),Z2063,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z493,(R Z4000 u48 48),Z493,Z493⟩,Z1421,(R u61 Z2279 61),Z3339⟩,⟨⟨(R u70 Z664 70),Z4084,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1589 32),Z2613,Z3569⟩,⟨Z931,Z1842,(R Z2802 u114 114),Z3782⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
