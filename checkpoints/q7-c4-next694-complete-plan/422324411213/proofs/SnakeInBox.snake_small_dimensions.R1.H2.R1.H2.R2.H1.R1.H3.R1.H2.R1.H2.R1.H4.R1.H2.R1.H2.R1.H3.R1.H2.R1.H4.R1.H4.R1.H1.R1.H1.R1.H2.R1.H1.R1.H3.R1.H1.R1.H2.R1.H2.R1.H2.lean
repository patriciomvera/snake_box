import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2475975 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 116559507521576) (lf 548883) (lf 548883)) (lf 3959840787) (lf 6107586627) (lf 1711436585126035516)) (node (node (lf 945840594210685075) (lf 17046683734) (lf 945840594210685075) (lf 945840594210685075)) (lf 106115557187757) (lf 139103053766869) (lf 3227941)) (node (lf 10671579287) (lf 4765294659) (lf 136904835915945) (lf 3359079)) (node (lf 10994520702001000833058) (lf 12175328513094859710530) (lf 62129856897103) (lf 16107217008))) (node (node (node (lf 1220741) (lf 128655075131446) (lf 1220741) (lf 1220741)) (lf 1499289) (lf 990909030104334484) (lf 141304358756543)) (node (node (lf 819742003801809030) (lf 136355548954736) (lf 819742003801809030) (lf 819742003801809030)) (lf 1564735) (lf 52232909938767) (lf 3522871)) (node (lf 3422855203) (lf 5704818755) (lf 61030076801099) (lf 3482023)) (node (lf 3288703019) (lf 6241755205) (lf 132507192090799) (lf 14228185172))) (node (node (node (lf 368657) (lf 116561118134336) (lf 368657) (lf 368657)) (lf 1531963) (lf 991257) (lf 1157564759124410560)) (node (lf 102815008776339) (lf 106115691405471) (lf 876643) (lf 3178821)) (node (lf 11611218085) (lf 56630687883331) (lf 1071985919098699946) (lf 3391869)) (node (lf 1433647) (lf 6376005711) (lf 9372026984762097385646) (lf 12214255633))) (node (node (node (lf 1695919) (lf 138551887888456) (lf 1695919) (lf 1695919)) (lf 105015911211163) (lf 999920078253867162) (lf 3547567)) (node (lf 14832378013) (lf 9371810785588751548574) (lf 61029808365607) (lf 3359063)) (node (lf 1384489) (lf 110514274869385) (lf 132507057873069) (lf 11274616837)) (node (lf 16040583343) (lf 7583965263) (lf 8892402629997261095088) (lf 102264782405656)))) (node (node (node (node (lf 1597573) (lf 128654135607336) (lf 1597573) (lf 1597573)) (lf 1351829) (lf 14295916691) (lf 140754468831452)) (node (node (lf 10537312403) (lf 136354072559706) (lf 10537312403) (lf 10537312403)) (lf 12685107357) (lf 139103053717709) (lf 3457321)) (node (lf 14966579351) (lf 5570617411) (lf 132506789159081) (lf 3539303)) (node (lf 129204361732267) (lf 129206375243971) (lf 69826438324327) (lf 17046683653))) (node (node (node (lf 319495) (lf 139650191573046) (lf 319495) (lf 319495)) (lf 16711606441) (lf 12617996332616565440534) (lf 140754602934462)) (node (node (lf 720660063086346376) (lf 139654620758136) (lf 720660063086346376) (lf 720660063086346376)) (lf 35738356211743) (lf 69825364451359) (lf 3522875)) (node (lf 15235063971) (lf 97926090784102505085681668) (lf 13355938164155175485482) (lf 3473779)) (node (lf 7315365933) (lf 14832738507) (lf 140203907735759) (lf 15435874311))) (node (node (node (lf 1286277) (lf 128655746220096) (lf 1286277) (lf 1286277)) (lf 33539064422427) (lf 12765570287955625001034) (lf 3162371)) (node (lf 837756402579759250) (lf 140200686117047) (lf 15772475619) (lf 3162439)) (node (lf 30239724216359) (lf 127007083520195) (lf 62129722712109) (lf 3506557)) (node (lf 7449485359) (lf 7449862223) (lf 1657386792662171696) (lf 13422362641))) (node (node (node (lf 401425) (lf 126458065109076) (lf 401425) (lf 401425)) (lf 103366643761306) (lf 1810525) (lf 3195149)) (node (lf 8117414157133615939732) (lf 1581121) (lf 128108608643239) (lf 3391835)) (node (lf 1333091880732491784) (lf 128106595131529) (lf 139104396091565) (lf 12885426181)) (node (lf 62126769446957) (lf 132505178595529) (lf 679987) (lf 10201251864)))) (node (node (node (node (lf 1335443) (lf 139649252048936) (lf 1335443) (lf 1335443)) (lf 1396149973036711958) (lf 1744981) (lf 2089087)) (node (node (lf 7822122132367603810436) (lf 131956831289446) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12953559213) (lf 1135028616360984732) (lf 3244331)) (node (lf 35736342732825) (lf 13624713411) (lf 1080992019110232232) (lf 3457387)) (node (lf 102816082649251) (lf 129207314800843) (lf 69826438324271) (lf 10201653272))) (node (node (node (lf 1368199) (lf 12482953274) (lf 1368199) (lf 1368199)) (lf 2040001) (lf 991319) (lf 141304359002353)) (node (lf 50031738740763) (lf 34638576148527) (lf 139652943691934) (lf 3350935)) (node (lf 1017906985415508131) (lf 918844288368394372) (lf 130307900137643) (lf 3408249)) (node (lf 15906218155) (lf 15906513101) (lf 131407411994799) (lf 16107233392))) (node (node (node (lf 1679533) (lf 139650862661696) (lf 1679533) (lf 1679533)) (lf 94902964506261946789871642) (lf 12765570287405265141786) (lf 3227907)) (node (lf 4093911069) (lf 105015911309471) (lf 15772442787) (lf 3162443)) (node (lf 56628540203047) (lf 1035941177349128326) (lf 8389533805) (lf 3408255)) (node (lf 7449600047) (lf 13893198023) (lf 141303419363561) (lf 15435874321))) (node (node (node (lf 1712273) (lf 138552693194836) (lf 1712273) (lf 1712273)) (lf 68723839311931) (lf 6241869853) (lf 3326221)) (node (lf 2080595991) (lf 1441187619047604256) (lf 1071984270166999206) (lf 3408225)) (node (lf 15637749927) (lf 1044945627757707400) (lf 1135037413930401964) (lf 14228168788)) (node (lf 132504104607917) (lf 1080978823360086160) (lf 2039929) (lf 131951596797976)))) (node (node (node (node (lf 73733) (lf 116560447045686) (lf 73733) (lf 73733)) (lf 12819292311) (lf 121510330671253) (lf 1720444884026638398)) (node (node (lf 47832447049751) (lf 131957099724906) (lf 47832447049751) (lf 47832447049751)) (lf 139101174472861) (lf 6376087583) (lf 3359031)) (node (lf 864779649745617040) (lf 15235375299) (lf 61030211084363) (lf 3375473)) (node (lf 837765199746654370) (lf 1053962173398212802) (lf 110621361574202983892762670) (lf 12885426183))) (node (node (node (lf 79791760533807327459983364) (lf 136351925076026) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12953395353) (lf 991317) (lf 141304358904001)) (node (lf 120407194837147) (lf 69823216705567) (lf 6376005665) (lf 3473729)) (node (lf 10773096719422698307588) (lf 1630279) (lf 1071986469458690250) (lf 3539321)) (node (lf 12684992677) (lf 8707854109071898132676) (lf 140203773452463) (lf 17046683655))) (node (node (node (lf 1433735) (lf 126457259802696) (lf 1433735) (lf 1433735)) (lf 11584825526706189451290) (lf 121510733439179) (lf 3350935)) (node (lf 10537361557) (lf 140200551833775) (lf 195720318304292) (lf 3178833)) (node (lf 127005338427555) (lf 5436416071) (lf 8389501005) (lf 3539327)) (node (lf 12819226795) (lf 16040714439) (lf 141303419314385) (lf 16912449553))) (node (node (node (lf 5570256915) (lf 15704342614) (lf 5570256915) (lf 5570256915)) (lf 68723839311901) (lf 68725718605853) (lf 3293455)) (node (lf 6375858207) (lf 17248559295) (lf 136905372803303) (lf 3391845)) (node (lf 1400875) (lf 58829979623499) (lf 69826572574827) (lf 15435874309)) (node (lf 3959873587) (lf 5704933443) (lf 2072701) (lf 100066832859176))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11274993704) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11289668611578869858322) (lf 6107586579) (lf 141304224653533)) (node (node (lf 1220629) (lf 126458467762266) (lf 1220629) (lf 1220629)) (lf 106115557187741) (lf 121510733455517) (lf 3309861)) (node (lf 12819095707) (lf 5033730115) (lf 128108608430249) (lf 3408231)) (node (lf 10994736874783114616866) (lf 120410416455883) (lf 62129856897071) (lf 16643981317))) (node (node (node (lf 1351813) (lf 131953610063926) (lf 1351813) (lf 1351813)) (lf 2039991) (lf 120960574849172) (lf 140203773386943)) (node (node (lf 819742003734659206) (lf 138554572243056) (lf 819742003734659206) (lf 819742003734659206)) (lf 35738356244535) (lf 69825364451415) (lf 3359035)) (node (lf 2886000675) (lf 5167980613) (lf 13355938164705535475786) (lf 3359091)) (node (lf 3020251173) (lf 7315628109) (lf 140203907735783) (lf 704519))) (node (node (node (lf 630801) (lf 12885606464) (lf 630801) (lf 630801)) (lf 34638710399027) (lf 1794139) (lf 1157564759124345024)) (node (lf 120407194820755) (lf 140200686117051) (lf 811075) (lf 3195205)) (node (lf 774711505958748292) (lf 56630687948871) (lf 1941613) (lf 3416479)) (node (lf 3288719403) (lf 7449747535) (lf 1974385) (lf 12215001142))) (node (node (node (lf 927837191354318982) (lf 139651399532616) (lf 927837191354318982) (lf 927837191354318982)) (lf 104466222637226) (lf 999920078253801626) (lf 3383707)) (node (lf 12684861589) (lf 9371810785588751483038) (lf 1612349146651181126) (lf 3408215)) (node (lf 26940786663461) (lf 114912455614601) (lf 139104127639757) (lf 11275378728)) (node (lf 8781505959783715651750) (lf 7583965261) (lf 9445818464107209818288) (lf 105563317338136)))) (node (node (node (node (lf 1204359) (lf 131952670539816) (lf 1204359) (lf 1204359)) (lf 12617810068) (lf 14698569923) (lf 140754468831420)) (node (node (lf 14295408787) (lf 138553095848026) (lf 14295408787) (lf 14295408787)) (lf 16980091067) (lf 139103053717661) (lf 3522857)) (node (lf 14966841503) (lf 5570650179) (lf 136904835670185) (lf 3359083)) (node (lf 102815948431523) (lf 129207314784459) (lf 61030076833871) (lf 17046741118))) (node (node (node (lf 581639) (lf 105565599039546) (lf 581639) (lf 581639)) (lf 16711606425) (lf 712789) (lf 1153061708313116862)) (node (node (lf 1269787) (lf 139654889193596) (lf 1269787) (lf 1269787)) (lf 69823350956087) (lf 140202699612367) (lf 3277117)) (node (lf 11476983971) (lf 117111478853827) (lf 131407546245323) (lf 3506547)) (node (lf 11879686315) (lf 15906480331) (lf 140203907735727) (lf 15436144742))) (node (node (node (lf 1679493) (lf 131954281152576) (lf 1679493) (lf 1679493)) (lf 34638576115755) (lf 12765570287955625000986) (lf 3187075)) (node (lf 981871590655615122) (lf 140200686117039) (lf 15504007363) (lf 3211591)) (node (lf 56628003282983) (lf 127007486189767) (lf 8389501035) (lf 3539325)) (node (lf 3154468903) (lf 14027448523) (lf 1657386792661942320) (lf 14227767313))) (node (node (node (lf 663569) (lf 128657088397396) (lf 663569) (lf 663569)) (lf 104466155389082) (lf 6241869909) (lf 3244301)) (node (lf 1302559) (lf 35738356162593) (lf 131407143526567) (lf 3490139)) (node (lf 92919941079177) (lf 1044949476249747652) (lf 1135039063399416012) (lf 12885991488)) (node (lf 62126769446953) (lf 132505178579145) (lf 203416228479026) (lf 119856968712216)))) (node (node (node (node (lf 1597587) (lf 102266795671606) (lf 1597587) (lf 1597587)) (lf 1396146124410372118) (lf 6241820741) (lf 210015244632158)) (node (node (lf 1237015) (lf 136354877866086) (lf 1237015) (lf 1237015)) (lf 12953559197) (lf 1826911) (lf 3309867)) (node (lf 4362346525) (lf 15235326147) (lf 1117020816129196200) (lf 3285391)) (node (lf 129204361715875) (lf 129207314768067) (lf 69826438291535) (lf 11275395112))) (node (node (node (lf 1630343) (lf 126456320278586) (lf 1630343) (lf 1630343)) (lf 1384601) (lf 712729) (lf 141304359002305)) (node (lf 50031738707987) (lf 34638576148511) (lf 778333) (lf 3375425)) (node (lf 1351717) (lf 954873085387358340) (lf 131407411962059) (lf 3424633)) (node (lf 11879686309) (lf 14832738501) (lf 140203773485263) (lf 16643981319))) (node (node (node (lf 918828892453732484) (lf 116561655005256) (lf 918828892453732484) (lf 918828892453732484)) (lf 11584834534455804051498) (lf 122610379350227) (lf 3260675)) (node (lf 6241624093) (lf 140200551866551) (lf 1053968771877191842) (lf 3195211)) (node (lf 100616656707747) (lf 1646665) (lf 7584194637) (lf 3441023)) (node (lf 11879702699) (lf 14966972619) (lf 141303419363537) (lf 16107044881))) (node (node (node (lf 1812111379) (lf 139652204838996) (lf 1812111379) (lf 1812111379)) (lf 68723570860077) (lf 68725718605909) (lf 3162383)) (node (lf 4228112411) (lf 1441187618913386528) (lf 1044962122311188646) (lf 3490145)) (node (lf 15637749925) (lf 1044949476249747592) (lf 1135039063399170220) (lf 704517)) (node (lf 7084346957107568115856) (lf 1728595) (lf 3080313) (lf 136349643374616)))) (node (node (node (node (lf 303109) (lf 12214517814) (lf 303109) (lf 303109)) (lf 104465886920854) (lf 120960574963908) (lf 1720444884026638398)) (node (node (lf 87421443301523) (lf 136355146301546) (lf 87421443301523) (lf 87421443301523)) (lf 16980091053) (lf 8523604055) (lf 3408183)) (node (lf 1335331) (lf 8338874188302428700867) (lf 61030211084331) (lf 3408241)) (node (lf 1053937981860438178) (lf 5167996997) (lf 132507192090855) (lf 12886007872))) (node (node (node (lf 110512261243017) (lf 138550948364346) (lf 110512261243017) (lf 110512261243017)) (lf 16711688345) (lf 696345) (lf 141304224751857)) (node (lf 102814874558611) (lf 69823216672799) (lf 1585318752055590944) (lf 3522881)) (node (lf 95119098552483) (lf 43435608825923) (lf 1071986469458690218) (lf 3187075)) (node (lf 15906218149) (lf 1695823) (lf 9372026984762366017742) (lf 17046757502))) (node (node (node (lf 1695879) (lf 128656283091016) (lf 1695879) (lf 1695879)) (lf 11584834533905444192282) (lf 121510733373595) (lf 3416479)) (node (lf 12684861595) (lf 140200551833759) (lf 195719646969892) (lf 3211601)) (node (lf 127005875298467) (lf 5436416069) (lf 8389500973) (lf 1187973)) (node (lf 16040452267) (lf 16040845519) (lf 141303419314353) (lf 17046683665))) (node (node (node (lf 10403094675) (lf 16107044950) (lf 10403094675) (lf 10403094675)) (lf 11658630518499585654812) (lf 8389369941) (lf 3326223)) (node (lf 10805829787) (lf 141300197744801) (lf 132506789404873) (lf 3424613)) (node (lf 58827831877675) (lf 58829979639883) (lf 62129856929871) (lf 15436128358)) (node (lf 3691405347) (lf 5704933395) (lf 208915598770268) (lf 102265856147496))))) (node (node (node (node (node (lf 1204357) (lf 119858042454056) (lf 1204357) (lf 1204357)) (lf 1548453) (lf 14698586323) (lf 141304224653501)) (node (node (lf 10268876947) (lf 128657491050586) (lf 10268876947) (lf 10268876947)) (lf 139101174472891) (lf 139103053766861) (lf 3375401)) (node (lf 14966579355) (lf 5570601027) (lf 136905372803273) (lf 3424615)) (node (lf 96218878664867) (lf 129206509478091) (lf 69826572574799) (lf 16644087928))) (node (node (node (lf 1613957) (lf 136351656640566) (lf 1613957) (lf 1613957)) (lf 12953510057) (lf 6376054855) (lf 140754603065566)) (node (node (lf 1253401) (lf 139654083887216) (lf 1253401) (lf 1253401)) (lf 69823350956091) (lf 52232909938719) (lf 3391803)) (node (lf 11208532131) (lf 5704851525) (lf 13355938164705535475754) (lf 3391859)) (node (lf 7315267629) (lf 14027432139) (lf 132507192058063) (lf 1106006))) (node (node (node (lf 630829) (lf 119859653066816) (lf 630829) (lf 630829)) (lf 34638710399019) (lf 51133398212635) (lf 1157564758855909568)) (node (lf 120409073901723) (lf 106115691372719) (lf 811043) (lf 3293509)) (node (lf 1368103) (lf 98530627489893313900199942) (lf 7584194667) (lf 3441021)) (node (lf 3288719399) (lf 5302214727) (lf 62129856946225) (lf 12482723857))) (node (node (node (lf 139273) (lf 14227783764) (lf 139273) (lf 139273)) (lf 104466222637210) (lf 990912328639266970) (lf 3227913)) (node (lf 14832345237) (lf 9371810785588483047582) (lf 1612349146651181094) (lf 3424599)) (node (lf 1333091880732508196) (lf 128107132035269) (lf 139104127639725) (lf 12214902838)) (node (lf 62126769446959) (lf 7583965257) (lf 9445818464106941382832) (lf 109961363914776)))) (node (node (node (node (lf 1335431) (lf 136350717116456) (lf 1335431) (lf 1335431)) (lf 1499191) (lf 14698569875) (lf 140754468700348)) (node (node (lf 14295441557) (lf 139652607492186) (lf 14295441557) (lf 14295441557)) (lf 139100906021037) (lf 995415378645057692) (lf 3162411)) (node (lf 1318945) (lf 97322144410151951708749891) (lf 1117024664621465800) (lf 3391851)) (node (lf 129204227498147) (lf 120410416439491) (lf 61030076833839) (lf 1187975))) (node (node (node (lf 1122439) (lf 109963645616186) (lf 1122439) (lf 1122439)) (lf 1581225) (lf 8120885333) (lf 140203706269886)) (node (lf 50029859676187) (lf 69823350956079) (lf 140202699612319) (lf 3309885)) (node (lf 15235080355) (lf 117111747289283) (lf 131407546245291) (lf 3252619)) (node (lf 11611234469) (lf 14027432133) (lf 140203773485287) (lf 15704580202))) (node (node (node (lf 1417373) (lf 136352327729216) (lf 1417373) (lf 1417373)) (lf 34638576115739) (lf 12765570287955624935450) (lf 3195139)) (node (lf 1286173) (lf 140200686117023) (lf 15504007331) (lf 3227975)) (node (lf 56628540153895) (lf 127007486173379) (lf 7315742797) (lf 3359103)) (node (lf 4228243495) (lf 14966989007) (lf 1657386792527724592) (lf 704529))) (node (node (node (lf 1319057) (lf 131955623329876) (lf 1319057) (lf 1319057)) (lf 1548349) (lf 6241869901) (lf 3260685)) (node (lf 4228128799) (lf 1441187619047702576) (lf 127008828350631) (lf 3318163)) (node (lf 11879653543) (lf 936859236700815496) (lf 1135039063399415980) (lf 13422362629)) (node (lf 132503030849709) (lf 941365585509941392) (lf 1859795) (lf 126454038577176)))) (node (node (node (node (lf 1597603) (lf 105565330604086) (lf 1597603) (lf 1597603)) (lf 1396149973036613654) (lf 12544200348022960848916) (lf 210015244632126)) (node (node (lf 47832447000599) (lf 138553901154406) (lf 47832447000599) (lf 47832447000599)) (lf 16980123837) (lf 6376087639) (lf 3195187)) (node (lf 4362346521) (lf 13624729795) (lf 1117024664621220008) (lf 3309935)) (node (lf 129205167055019) (lf 981897982156300482) (lf 69826438291503) (lf 12214919222))) (node (node (node (lf 1122313) (lf 128655343566906) (lf 1122313) (lf 1122313)) (lf 2039977) (lf 5839069209) (lf 141304358969585)) (node (lf 10404368998033204142098) (lf 69823216705591) (lf 6376104017) (lf 3408193)) (node (lf 2751766563) (lf 954875284410613892) (lf 131407411962027) (lf 3449251)) (node (lf 12685025453) (lf 15906480325) (lf 140203773485231) (lf 16644104312))) (node (node (node (lf 9961593105864873607174) (lf 13422477384) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11584834534455804051482) (lf 122610379350219) (lf 3293443)) (node (lf 85837127663781805736280084) (lf 140200551866543) (lf 6644342821) (lf 3293515)) (node (lf 127004935774371) (lf 44535120453701) (lf 7584194605) (lf 3473791)) (node (lf 12819243183) (lf 16040714443) (lf 141303419347177) (lf 16643981329))) (node (node (node (lf 1812127763) (lf 14630469718) (lf 1812127763) (lf 1812127763)) (lf 68723570860061) (lf 51133398294557) (lf 3211535)) (node (lf 6375596059) (lf 12953575613) (lf 1071984270166769830) (lf 3514795)) (node (lf 15637815465) (lf 1044949476249731208) (lf 1957999) (lf 1089622)) (node (lf 8855301943827497320592) (lf 5839167571) (lf 17249018089) (lf 138548666662936)))) (node (node (node (node (lf 565253) (lf 119858981978166) (lf 565253) (lf 565253)) (lf 1581239) (lf 120960574963860) (lf 141304358887647)) (node (node (lf 100615582834835) (lf 138554169589866) (lf 100615582834835) (lf 100615582834835)) (lf 16980091037) (lf 8523604047) (lf 3424567)) (node (lf 2617548835) (lf 1613893) (lf 59930565173323) (lf 3441009)) (node (lf 1053944579064430763) (lf 6241755211) (lf 140203907735787) (lf 13422362631))) (node (node (node (lf 6198790635083801870468) (lf 139650460008506) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16711491737) (lf 991305) (lf 141304224751809)) (node (lf 120407060603027) (lf 96111964126363120197550110) (lf 1859683) (lf 3547567)) (node (lf 11342749859) (lf 47833655337027) (lf 1071986469458493610) (lf 3219847)) (node (lf 15906349229) (lf 5436465227) (lf 9372026984762366017710) (lf 10200743953))) (node (node (node (lf 1433759) (lf 131954818023496) (lf 1433759) (lf 1433759)) (lf 105016045559979) (lf 122610245001371) (lf 3449251)) (node (lf 14832345243) (lf 7084410014100092207262) (lf 195720318058532) (lf 3342673)) (node (lf 127005875364007) (lf 114912455614661) (lf 139104396091627) (lf 10200743941)) (node (lf 12819226791) (lf 8781650092566125297862) (lf 9445818464107210014928) (lf 92369177608216))) (node (node (node (lf 10403111059) (lf 16643981398) (lf 10403111059) (lf 10403111059)) (lf 11658900734477227884572) (lf 8389369885) (lf 3195163)) (node (lf 12819112095) (lf 9445602264933595480224) (lf 132506789404841) (lf 3457381)) (node (lf 58827831894059) (lf 58829979607107) (lf 62129856929839) (lf 15704563818)) (node (lf 3691405331) (lf 6107619411) (lf 208915598770236) (lf 105564391079976))))) (node (node (node (node (node (lf 1335429) (lf 126455112319016) (lf 1335429) (lf 1335429)) (lf 1548437) (lf 14295916739) (lf 141304224522429)) (node (node (lf 117108257235091) (lf 131956025983066) (lf 117108257235091) (lf 117108257235091)) (lf 12685107373) (lf 139103053766813) (lf 3424553)) (node (lf 12819095703) (lf 5033746499) (lf 136905372803241) (lf 3457383)) (node (lf 102816082665643) (lf 120410282221763) (lf 69826572574767) (lf 16912523388))) (node (node (node (lf 73735) (lf 138550679928886) (lf 73735) (lf 73735)) (lf 16711688375) (lf 52232641470535) (lf 140754603065534)) (node (node (lf 2214797335) (lf 138555109113976) (lf 2214797335) (lf 2214797335)) (lf 35738356211759) (lf 69825364451407) (lf 3440955)) (node (lf 11476967587) (lf 5704884293) (lf 13355929156955920744490) (lf 3424627)) (node (lf 4094009381) (lf 13758980293) (lf 132507192058031) (lf 14630838362))) (node (node (node (lf 9887797121271134814212) (lf 126456722931776) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 33539064487979) (lf 50033349713947) (lf 1157563659344281792)) (node (lf 120409073868947) (lf 106115691372703) (lf 7181492323) (lf 3342661)) (node (lf 56627600613411) (lf 98531217785703672605851654) (lf 68727060930667) (lf 3473789)) (node (lf 4228259887) (lf 6375989319) (lf 1657386792662171728) (lf 12885426193))) (node (node (node (lf 270353) (lf 119860995244116) (lf 270353) (lf 270353)) (lf 855787295844155546) (lf 999919527894007962) (lf 3178765)) (node (lf 14832607389) (lf 9371806279240076607646) (lf 1612345298024710182) (lf 3359067)) (node (lf 1333091880732508168) (lf 114912455598217) (lf 139104396091597) (lf 12483338298)) (node (lf 35737416605737) (lf 101553901283135817486237712) (lf 811059) (lf 116558433779736)))) (node (node (node (node (lf 1597575) (lf 138549740404776) (lf 1597575) (lf 1597575)) (lf 1396149973036711974) (lf 981901281160872082) (lf 139104060407996)) (node (node (lf 14295474325) (lf 128658296356966) (lf 14295474325) (lf 14295474325)) (lf 139100906021021) (lf 1135028616763637916) (lf 3195179)) (node (lf 4362346527) (lf 13356277955) (lf 1117024664621465768) (lf 3441003)) (node (lf 129205167038635) (lf 129206509461699) (lf 69826438324303) (lf 10200743943))) (node (node (node (lf 1237127) (lf 116560715481146) (lf 1237127) (lf 1237127)) (lf 1581209) (lf 712777) (lf 141304359002361)) (node (lf 50031738724379) (lf 69823350956063) (lf 122610177917086) (lf 3309887)) (node (lf 15235113123) (lf 117111747322053) (lf 130307900334251) (lf 3375481)) (node (lf 12684992683) (lf 14832771277) (lf 131407411994831) (lf 16107044871))) (node (node (node (lf 1679517) (lf 138551351017536) (lf 1679517) (lf 1679517)) (lf 32439015923739) (lf 12765561280206010400794) (lf 3219847)) (node (lf 4093878299) (lf 105015911309487) (lf 15772442819) (lf 3342663)) (node (lf 56628540137507) (lf 927851487757353094) (lf 7315742765) (lf 3383707)) (node (lf 7449468967) (lf 16040730831) (lf 132507192107241) (lf 1187926))) (node (node (node (lf 1450129) (lf 136353669906516) (lf 1450129) (lf 1450129)) (lf 35738222026797) (lf 8389369947) (lf 3293453)) (node (lf 6375612447) (lf 1441187619047702560) (lf 1071984270166999238) (lf 3375457)) (node (lf 11342766217) (lf 8560226109437932765320) (lf 1080994218401956012) (lf 13422862408)) (node (lf 106114751766697) (lf 1080978823360118928) (lf 1851602) (lf 128653061865496)))) (node (node (node (node (lf 873787397950718084) (lf 109963377180726) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819292327) (lf 121510330785941) (lf 210015244501054)) (node (node (lf 47832446984211) (lf 139653412798566) (lf 47832446984211) (lf 47832446984211)) (lf 139101174472877) (lf 8523604059) (lf 3277107)) (node (lf 864779649745649808) (lf 15235342531) (lf 1925227) (lf 3342703)) (node (lf 129205167022243) (lf 1053955576194228418) (lf 110620845065368920025317422) (lf 12483354682))) (node (node (node (lf 40134926082057) (lf 131953878499386) (lf 40134926082057) (lf 40134926082057)) (lf 2039961) (lf 696393) (lf 141304358969537)) (node (lf 102815008792731) (lf 69823216705583) (lf 778273) (lf 3440961)) (node (lf 3020234789) (lf 954875284611965060) (lf 129207851638955) (lf 3473785)) (node (lf 15906250925) (lf 15906611405) (lf 140203773452495) (lf 16912539772))) (node (node (node (lf 1302663) (lf 119860189937736) (lf 1302663) (lf 1302663)) (lf 11584834534455803985946) (lf 122610379350171) (lf 3326211)) (node (lf 10805813403) (lf 140200551866527) (lf 195720318304324) (lf 3342667)) (node (lf 100617059360931) (lf 4899528773) (lf 68727060930605) (lf 3506559)) (node (lf 11745452199) (lf 14966972615) (lf 132507057856689) (lf 16644186232))) (node (node (node (lf 3422773267) (lf 15435874390) (lf 3422773267) (lf 3422773267)) (lf 68723839311917) (lf 68725718605901) (lf 3244303)) (node (lf 6375596055) (lf 12953575601) (lf 1071983720075411622) (lf 3375461)) (node (lf 8560081976655523119240) (lf 1663051) (lf 62129856929895) (lf 14630821978)) (node (lf 8855301943827497287824) (lf 6107603027) (lf 17181909224) (lf 139648178307096)))) (node (node (node (node (lf 1122437) (lf 126456051843126) (lf 1122437) (lf 1122437)) (lf 1499305) (lf 117112082825364) (lf 141304358887615)) (node (node (lf 711652314142883974) (lf 139653681234026) (lf 711652314142883974) (lf 711652314142883974)) (lf 9298023808194401632412) (lf 8523603999) (lf 3473719)) (node (lf 2885984291) (lf 4899512387) (lf 59930564976683) (lf 3457393)) (node (lf 1417261) (lf 5436448837) (lf 132507192090831) (lf 13422878792))) (node (node (node (lf 237585) (lf 109964048269376) (lf 237585) (lf 237585)) (lf 1116998272919339160) (lf 598041) (lf 141304224686273)) (node (lf 120409073885339) (lf 106115691405487) (lf 843875) (lf 3424579)) (node (lf 11611185315) (lf 56630687899719) (lf 1062978719843958954) (lf 3375485)) (node (lf 8707709976289488486564) (lf 5436465223) (lf 8855513644349823500462) (lf 10201735192))) (node (node (node (lf 1695903) (lf 136352864600136) (lf 1695903) (lf 1695903)) (lf 105016045559963) (lf 999920078253867210) (lf 3482023)) (node (lf 10805813397) (lf 9371810785588751548590) (lf 1892455) (lf 3424597)) (node (lf 6715398561535624495238) (lf 128106595147973) (lf 132507057873101) (lf 10201636888)) (node (lf 16040452263) (lf 1712209) (lf 9445818464107210014896) (lf 100065759117336))) (node (node (node (lf 14161240211) (lf 16912449622) (lf 14161240211) (lf 14161240211)) (lf 12953559227) (lf 121510733455565) (lf 3440925)) (node (lf 14966595743) (lf 1597507) (lf 136904835915977) (lf 3539301)) (node (lf 58827831861283) (lf 12175256455500821782594) (lf 69826572574823) (lf 16107044869)) (node (lf 3959840803) (lf 5839151123) (lf 208915598639164) (lf 109962437656616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22b6437842b10f9 0x22b421c843110c9 0x10c421e8854915f 0x22ce046841e9163) (w 0x14e245ac08b083d 0x1d1245bc3130622 0x22ee2fd88b98cba 0x19d245ec67500a9)) (q (w 0xc02a864d0e7a 0x23060a78151117f 0x117a461c2b50c29 0x14a462c3910956) (w 0x138a463c5650ac6 0x1d3c34c48c98e02 0x199a466c72f1197 0xc02386490e76))) (q (q (w 0x133c1c9853e919f 0x1926324800291a3 0x19a2469c57709c9 0x19d4334c0470c9e) (w 0x6f41d580528ceb 0x231a46ac53b0a82 0x121402948d7851e 0x232633188c891b3)) (q (w 0x83a46dc4c90bdd 0x25410848dd829a 0x1bf632f86fc91bf 0x1182470c0c708c1) (w 0x1c1a471c2650216 0x239634f87078e42 0x2302473c20f09ca 0x1cc2460c099012e)))) (q (q (q (w 0x1892474c6f90e86 0x1822475c5a90c62 0x1d3c34248ed8756 0x14a2342c1650e02) (w 0x18d431248ef8982 0x23ce0f0806291e3 0x1c2e39f874f0e15 0x23d6260854b0a45)) (q (w 0x149247bc59b0a81 0x150247cc4c10a8a 0xf6447948fb832e 0x23f60e1818091e7) (w 0x193c32684c30005 0x23b61d488ec8c9f 0x1c0247fc4bf09b1 0x1cb436649018e9e))) (q (q (w 0x240e39a87528d9b 0x136a351c6630d45 0x11bc2ff4905897e 0x2426480872e920f) (w 0x14a485c74f0e99 0x125c30b490d852e 0x244632d8702921f 0x11bc32d87410bfd)) (q (w 0x24563a187409227 0x1a2248bc4890c11 0x9c42ff465f8cbe 0x198c38c85c88d13) (w 0xa2c13249198e9a 0x198c3a686169237 0x247e2a888fe923b 0x185233ec73d0cf9))))) (q (q (q (q (w 0x17ca1e4c6170792 0x17ca490c65d0e66 0x248e3a686630e5e 0x197439949258c2e) (w 0x1a643a786b2924f 0x24a6197841a8d33 0x14a481c9030c29 0x1d0c37c492b8ad2)) (q (w 0x24b649186128df3 0x17da497c3c30c25 0x774031493189f2 0x184c48586ee9267) (w 0x24d62db86248ddf 0x99249bc49b0c2d 0x15fc272493985a6 0x12fc273493b897e))) (q (q (w 0x24fe25f84e2927b 0x159c49549418afe 0x7400d89049257 0x251648586f69287) (w 0x184a343c7350d0d 0x198434545938b26 0x251e14a860c8d17 0x17ea4a4c0c704d5)) (q (w 0x31c233494b8aa2 0xff424a844a929b 0x15432c867a929f 0x19ee20c820a8cb3) (w 0x17f21e0c3c1125d 0x2546138892f8aa2 0x131c4a9c33f09c5 0x255e48086f692ab)))) (q (q (q (w 0x1b824acc1eb02d1 0x1cd437246e18e9e 0x256e15586168dcb 0x1674478495d8936) (w 0x2586485873e92bf 0x1cc42f949638bf6 0x259e15a893692cb 0x17924b4c4fb09e1)) (q (w 0x23624b5c5a907d2 0x182c14b88d9890e 0xa6430642978c12 0x15a42b388d900a6) (w 0xecc19a4297852e 0x25be476839492db 0x25c62d3815909e1 0x24aa486c2991219))) (q (q (w 0x25ce306860b0916 0x25cc4868567122d 0x101423049178c7e 0xc441d3833492eb) (w 0x1b4639d86d092ef 0x165c33c86ed0e29 0x22ec37d459780aa 0x152c2fd497989ae)) (q (w 0x1926325864892f7 0x11a325c8bb0e65 0xaa417846678cce 0x232438c4733821e) (w 0x22ee19f83e50b8e 0x193233ac67500a9 0x151426b464d8e7a 0x1a724bec4c11193)))))) (q (q (q (q (q (w 0x17f24bfc20f1206 0xc9c26b49818a96 0x139a4c1c4c10a9a 0x11ec2fd4985829a) (w 0x2541518210930f 0x262e19184d69313 0x17324c6c58909c9 0xf942e3498f87ca)) (q (w 0x22e645c86fa9323 0x26020b1c1630b91 0x126c30949939172 0x197437d84d8932b) (w 0x15e44ca49978e8a 0x266e2c484e29333 0x198c4cec6f709b1 0x198435d499f8e9a))) (q (q (w 0x1aee26985ee8cc3 0x243a4d0c6310c11 0xe5c23349a3854a 0x269e0ad84f6934b) (w 0x117a4d4c5750c49 0x15e430949ab8902 0x26be2ba84e2935b 0x17224d8c1290bdd)) (q (w 0x9b42ff49b383d6 0x4400984d2936b 0x198c39185ea936f 0x12fc0a784e48e47) (w 0x26ee26485389373 0x1d4c4dec7350e09 0x1a7639a869c937f 0x244439249c18ea6)))) (q (q (q (w 0x24460a685eb09ca 0x135a4e1c14d09c9 0x1d4c30949c58a86 0x184a32ec7050cba) (w 0x14d413549c78afe 0x272e4db85ee9393 0x82a4e6c08d047d 0xce44d749cf8116)) (q (w 0x23ee26888fa935f 0x27462bb84c709c5 0x184a490c9210e89 0x27562fd89d392c2) (w 0x1c624ebc9610bfd 0x1d363a689d98e9e 0x12fc4c249db8b8e 0x17cc2a8864a93bb))) (q (q (w 0x196c3a085fa8c97 0x198c39f85fa8cb7 0x141c2fb46638e02 0x277e20285ee8e83) (w 0x1efa4f0c4310f9d 0x27843eb82370866 0x1c2c29247cf8f9e 0x278624088ae8faf)) (q (w 0x135a4f1c59d0c59 0x31c4d249e5863a 0x151c2fd49e78026 0x1bce37a86f293d3) (w 0x83a33bc67700a9 0x103a460c2111182 0x24fa207c011002a 0xa9430a49eb867e))))) (q (q (q (q (w 0x1c7e390871e93db 0x14dc13549ef8d72 0x1a8635e86a093e3 0x198e2a886631281) (w 0x1bea4a0c53708cd 0x265c2fd46fb8e6a 0x171c32d871a932f 0x27ce2d686248cb7)) (q (w 0x173236fc7350dbd 0x18bc31249f583d6 0x27e6169821a93ef 0x18944fdc2c30c8d) (w 0x9421049fd8c5a 0x38c49549ff8042 0x255c26b4a018042 0xc441cb495789c6))) (q (q (w 0x19ce39d86729407 0x281625f84c1111d 0x1d02503c7b500c5 0xb5431347418c6a) (w 0xc44994a098b56 0x282e31a89309267 0x239a506c14d11cd 0x1c942f548e7898e)) (q (w 0x283e31a85f68e4b 0x28460fc82a3041d 0x2122509c3b107d9 0x171a50ac83504e2) (w 0x285e1f285770a8e 0x2866245848900a5 0x230a382c9030e09 0x17416f490393b6)))) (q (q (q (w 0x23b402942df85c2 0xb8622f81bd01b6 0x1014240860d12ea 0x13c026856e93b7) (w 0x28760ad821a9437 0x95250fc2a51029 0x1b22510c1f9056a 0x1fc4e546c98e76)) (q (w 0x15ac028856c80ff 0x98c06d88d48ad7 0x245438d456d84d6 0x28962e485fd1447) (w 0x214a513c4bf09c9 0x27643804a29885e 0x28924ecc5c70e03 0x11bc3254a2b8aa2))) (q (q (w 0x28b60cb82628c97 0x98a517c5890c25 0x11bc2fd4a31835a 0x28d609582629467) (w 0x98a361c73d0d85 0x11bc4f44a3784da 0x1b1637686c49473 0x219a326c64d0005)) (q (w 0x151c2fe486788de 0x11c376866e9477 0x7440e7820e8cdf 0x28fe0d8819a947b) (w 0x98a339c67300a9 0x15840294a41831e 0x1d0c3864a438abe 0x291629884648e1b))))))) (q (q (q (q (q (q (w 0xf72388c7210e21 0x16bc29c47218722 0x171a2d7c3910992 0x1d3430a435586aa) (w 0x29261c8853e948f 0x7d2525c39108bd 0x4e426c41f58356 0x25da526c5e703f6)) (q (w 0xe9c5014977804a 0x50e01181429407 0xcc219bc025066d 0x9419a4331804a) (w 0x45e0368116866b 0x57a051c02f0145 0xbc050415f8062 0x27e017809e8143))) (q (q (w 0x23f2479c03311e5 0xb401e48fd8342 0x1b60368118807b 0x7ca08cc06f03ed) (w 0x8404841f380de 0x7de03883ee8123 0xcca1f6c07107d9 0xcc1a74333804a)) (q (w 0xd460198350869f 0x25b21f7c07107e1 0x1c450943f1804a 0x1be03781f480e3) (w 0xe20fac06b07cd 0x7419440198032 0xca601583468073 0x4e21a2c02b0689)))) (q (q (q (w 0x132447b41398036 0xf9e2668970868f 0xa5a47bc57712a9 0x10344f342978c7e) (w 0x255625f89568c7f 0xa4abc551132d 0x194c00146518ca2 0x195632a80028ca7)) (q (w 0x11a001c6570005 0x19ac02346578cda 0x11e33880468cd7 0x35202ac67900a9) (w 0x1a5410140d58cfe 0x80e34b82028cdb 0x17aa186c6bf0619 0x1c9c2f546718e52))) (q (q (w 0x17ae39585ea8cf3 0x1aa233fc6f50dd5 0x1d3c37346958d7a 0x1a963a186a48d2f) (w 0x1c92354c7430dd1 0x1cd418646bd8e86 0x19e639a8678861b 0x1a3a346c73b0d19)) (q (w 0x1cf4369468f8e7a 0x19b639e866c8d7f 0x1a02332c72d0cc9 0x1cb432846818e5a) (w 0x194e38986528ca3 0x1b5232bc7130cad 0x1bb432a46d38dda 0x15637680548cab))))) (q (q (q (q (w 0x11a001c6b10005 0xbc00b40478d62 0x16e02d8016805f 0x5a016c02d002d) (w 0xcc00b40318062 0x15e02b80168067 0x5a02cc059002d 0x1e9c00b46b18f1a)) (q (w 0x1b9e3cb80168dab 0x5a374c793002d 0x1e4400b46eb8f56 0x1bd63cf80168ddb) (w 0x5a389c7ad002d 0x1ed400b47258f76 0x1ca63db80168e4f 0x5a395c795002d))) (q (q (w 0x1e8400b472d8f36 0x1cee3d280168e6b 0x18a00bc7b1002d 0x34031400b8016) (w 0x3e0078062801b 0x6603280270031 0x1ba013c01f0079 0x7c016403d83a6)) (q (w 0x18e3ad86b0805b 0x1b9a032c7770da9 0x1d8c374406f8ece 0x1b563bd86ea8d63) (w 0x1bd2373c75f0dd9 0x1df438946e98ede 0x1bb63c587248dd7 0x1ca237ac7850e4d)))) (q (q (q (w 0x1d9439547138f0e 0x1c9e3b5872c8e4b 0x1cea394c7710e69 0x1e0400b472b8eea) (w 0x1cb609b88fe802f 0x534107869905d9 0xbca39ac1f90546 0x6c42a0473b822a)) (q (w 0xa8c176473d8a72 0x120c39e80528e87 0x1cf42b9474f88aa 0xc427b475b8a72) (w 0x13c06447638066 0x21f421987f28ecf 0xc44196875a8edf 0x1dde2378064865b))) (q (q (w 0x1fa23bdc4310e55 0x14ea3bec4310882 0x11fc3a747818356 0x10242f7474f8f9e) (w 0x1e2e23788748f0f 0x28a3c6c4cb09dd 0x1df43b747918212 0x1e4e195836c8edf)) (q (w 0x1e563f9843f10bd 0x1e5421e84410fc9 0x27e084809e887b 0x1e5620384cf0bdd) (w 0x1e5e2e885d50a71 0x1e6e02d80570961 0x12c23cfc4d10bdd 0x1e861ed85c100ba)))))) (q (q (q (q (q (w 0x204444b89dd1051 0x1e9e15a86168f4b 0x1eae2a8854b1131 0x1bac3d6c4c109ad) (w 0x20ac4ad88128f63 0x1ede2a584d68f6b 0x1eb444f47bb940a 0x25c608280c892db)) (q (w 0x227a4cbc5770a45 0x25b64b689dd8a96 0x279e30b87a7143d 0x284e15282b51029) (w 0x22123dac9e70f69 0x131c4c649e788de 0x287e08480a0931b 0xf4c2a0873d0331))) (q (q (w 0x290c29c4a4f80c2 0x65c521853a94a3 0x5660ac84f694a7 0x29560ed81df0261) (w 0x208252bc1050195 0xf8433a4a598a96 0x65c2b64a5b87c6 0xa8c13882ec8adb)) (q (w 0xf341eb837294bb 0x2986237888894bf 0x83a531c1890a79 0x12544464a6583f2) (w 0x126c43a488d9102 0x21da446c88d092e 0x12fc4884a67897e 0xca400186ce9223)))) (q (q (q (w 0x1d42534c02b078a 0xa644634a6b8d7a 0x20c214cc6090c1a 0x21fa536c82f0856) (w 0x29c64388a6f8856 0x182a39ac1eb0e69 0x122c24488c7121a 0x13fc2fb42998532)) (q (w 0x29ce05988ce921b 0x19d253ac1f914d5 0x21fa53bc2b9056e 0x7ac4c74a798862) (w 0x29f61ec834e94f7 0x1d6253fc2b50421 0x10ac5144a818cc2 0x1b4636886669453))) (q (q (w 0x100c20080b1117d 0x2a160a6898c9507 0x1b0239dc1eb0e75 0x51c45f46c98d92) (w 0x10fc3fb4a878296 0x218421f87f49513 0x2a3615289249517 0x22a2547c4030ca1)) (q (w 0x15e44614a918872 0x2a562cd84ee9527 0x2a5e20284810839 0x23b4232807b12e1) (w 0x276c54b80e300a6 0x18240de840513fe 0x280a476c4810c1a 0x231c30549db87a6))))) (q (q (q (q (w 0x182417084609533 0x153429242e18c1a 0xf8c2e34a9b8982 0x2c01843e38aa6) (w 0x3fc17e4a9d801e 0x2a861fa8678953f 0x14ea551c0950fb9 0x200a552c4d1031a)) (q (w 0x130443c4aa78936 0x2aae2bf88469553 0x59225bc4b705dd 0x1182556c1c9039e) (w 0x130444d4aaf8156 0x2676391899c9563 0x2ace42882a31051 0x271a55ac12b0331))) (q (q (w 0xfec32649c78936 0x131432743f987f2 0x193e383867087f7 0x21f255bc4310f65) (w 0x16244494ab98936 0x2af600686f49577 0x220255fc00d0d61 0x1d405a4ac1885e)) (q (w 0x11ec433407581e2 0x219e2188880816b 0x9c4561c11505dd 0x2b1e1d283ec958b) (w 0x9ce139855b0bf9 0x29fa564c2a51589 0x156c3964a7f83f2 0xae415b88bc9597)))) (q (q (q (w 0x17cc4668a648573 0x2adc3d148cd829a 0x2b3621887cc956f 0x1142567c10508c9) (w 0x2bc2254ad18d52 0x2b5615a88de95a7 0x21f2569c47115a5 0x10342f74ad787fa)) (q (w 0x2b3e567845e95b3 0x2b6e187835f0661 0x2b7643f842f10c1 0x119256fc43f107d) (w 0x10cc4214ae192e2 0x2b96152861695c7 0xd12573c42f107d 0x10fc42e4ae98d96))) (q (q (w 0x296e0358a5a95d7 0x2232576c49b10f5 0x245434d4aef880a 0x219e43388a895e3) (w 0x1072579c43910e5 0xe9c1984af5880a 0x5345324af78622 0x2bee08a82f095f3)) (q (w 0x24ec2a8816311fd 0x11f413a85fe82c7 0x2bfe2bc861495fb 0x1852192c32512f9) (w 0x172a15bc2b70b0e 0x171a035c06b00d2 0x1bf43384b018e3e 0x25f44a289ac9607)))))))) (q (q (q (q (q (q (q (w 0x26b42bf888e960b 0xfd44004b078c26 0x1a5634a874a9613 0x2c2e39f86970891) (w 0x60a580cb010e8d 0x178a0c1c11f0346 0xfdc2254b0d83e2 0x2c4618e841a961f)) (q (w 0x2c4e01080250845 0xba58ac59b09e1 0x234a58bc00d001e 0x3e445e48d3898e) (w 0x13343754b19878e 0x1c042e44b1b8996 0x15440e681c71276 0x19a458c41c78afe))) (q (q (w 0x69c19180d3038e 0x250c2fd85fd0c2a 0x245448588ff09ae 0x1c7438d87190df6) (w 0xac2bf84bf0aa2 0x1c641ac85c68e33 0xcfc3e6857f0aa2 0x1c7c1aa84d686b3)) (q (w 0x184c3a987550df6 0x15fc25f855106b2 0x19bc341813886ab 0x4741d080d306b3) (w 0x17ec2fe806b034e 0x135c4a1893b02c6 0x26f448a871f11fe 0x1d4c3a887550df6)))) (q (q (q (w 0x58e2bf84bf0aa2 0xf1c180849b0689 0x1d1c25a85fa8e33 0x1b3c38c84d70dfa) (w 0x154403585c70cb2 0x18540e380f9097e 0x184c1e383550056 0xe2035c57f02c6)) (q (w 0x71e1d086c30826 0x71c36584250689 0x245426b85fb0602 0x1ac38e871b0df6) (w 0x12fc2a88355078e 0x1ae2bf81630c26 0x26f438e84b50b8d 0x184c03584e30cc6))) (q (q (w 0x154425f857f02c6 0x58e2648a9480d7 0xe20e3cb0309ad 0x8843b743558736) (w 0xbca212c2230827 0x1c6a088c2790222 0x135c4d986638df2 0x135a365c4c10af2)) (q (w 0x1c6625e85ed1622 0x99413481d9147d 0x72c0918180952b 0x72e13887348247) (w 0x2c0e13281af04d5 0xd4258ec42b10e5 0xed40294b1f861e 0x1834304828d051e))))) (q (q (q (q (w 0x14a590c8ed0902 0x22fa591c29b053a 0x45a1a1c3410686 0xf4c23240ff81fe) (w 0x2c9e391873e964b 0x233a594c551002d 0x1d0a595c3270642 0x1c7c4c7474383d6)) (q (w 0x2cb60f58164931f 0x13bc27985a702bd 0x42c08282668b4f 0x2cc62f986f4965f) (w 0x7c05380a90ebd 0x7e08680930042 0x1ca2053c77b0de9 0x14234847b13fe))) (q (q (w 0x14ea4ffc009000e 0x28f42e44b33832a 0x3441764b3583ca 0x7c17740d185e2) (w 0xb0c1428262803f 0x2ce64658212966f 0x99259dc6a10425 0xc0c1bf4b3d936a)) (q (w 0xbd617a820a967f 0x8bc5a0c4410dcd 0x145a1c2310dea 0x1ca25a2c009000e) (w 0x1423d89ff080a 0x1caa4ffc009000e 0x10142104b478866 0x144ff87769693)))) (q (q (q (w 0x185a3bbc009000e 0x3de15d821101ee 0x1b9a15dc58f0ce5 0x101424749ff8876) (w 0x84025841f1626 0x1ca4012c049004a 0x65416a826a8093 0x2c4e0f082e48097)) (q (w 0x8c105826d003d 0x8445a2876b0042 0x2b0c373401f8eca 0x1e14105823704da) (w 0x2d2e31d89309587 0x8dc37380950e55 0x8440048007000a 0x1adc4938b310eca))) (q (q (w 0x240038005003e 0x1ce42f98ac2803f 0x7c34e86a10d6e 0x2400380050046) (w 0x7e5a2876b0042 0x17cc3c2823713fd 0x1dc44ffc745124e 0x8c105828b004a)) (q (w 0x7c151806f0042 0x1c3b28b450ed6 0x1ddc4da80050012 0x1bc105828b0e26) (w 0x14011801f0546 0x1d940108009000e 0x82a00fcb450ed6 0x8401185ff04da)))))) (q (q (q (q (q (w 0x14004800713fe 0x1c00285f90092 0xa2c10540258012 0x92010c0210046) (w 0x1bc01087130eee 0x243b2801f03f2 0x189a00fc005000e 0x1ad2010c6390592)) (q (w 0xbb42fe8023922a 0x18b42e88628804b 0x3b407786168093 0x16cc255862c81db) (w 0x117c1ed853881df 0x1dae25186168ecb 0x5a3b8c5890c29 0x9dc2fe477780d6))) (q (q (w 0x18c431349ff8ab6 0x2cc62d686269587 0x2d1626485b11665 0x7c219822b0ebd) (w 0x143bd87750f0a 0x233a002c009000e 0x1e47f872d026a 0x1b9a004c4c909ed)) (q (w 0x7e374872b086a 0x1cb6395842b0e51 0x2bec374898f0d71 0x23c19a81f706da) (w 0x1ac40a181eb0416 0x16c11b82350dce 0xa7400b8033005a 0x2d0c39382ab000a)))) (q (q (q (w 0x158c2b285430dda 0x1c9403188c70aba 0x50a3afc0050446 0x3943bac20b046a) (w 0x1d7c317860d0f0b 0x18c463829d0aca 0x1b9a031c0a7000a 0x32a3afc1eb15f6)) (q (w 0x2d0437a48cf81ba 0x2d0e0d68198931f 0x1e6a5a6c0db0191 0xe9c1ca479b800a) (w 0x2d462518612969f 0xcc25a9c08f0839 0x3741334b55876a 0x1446b4b5781ce))) (q (q (w 0x231e00288c691af 0x14a46ac00511a9 0x1446c4053800a 0xa5e002829691b3) (w 0x24aa48bc005122d 0x144b9492b800a 0x290e0028a4292e7 0x1d8a50cc0051431)) (q (w 0x140194763800a 0xc600280308067 0xba02dc00500b5 0x1402b402f800a) (w 0x1d3e002874e80af 0x162528c00514a1 0x142b64059800a 0x294e0028a528adb))))) (q (q (q (q (w 0xb8254ec0051539 0x1414c42e1800a 0x2a660028a988533 0x2c8a58bc005162d) (w 0x145904b23800a 0x21dc57c8830800b 0x53404a87ec9643 0x846590820f0422)) (q (w 0x27e314809f0435 0x34007800b0dcd 0x2c944ba47bf8f7e 0x23c0654b25880a) (w 0x1ef43374b598116 0x6c26e4b5b8eba 0x72445e4b5d803a 0x72630a83c901da))) (q (q (w 0x12de3a58661096d 0x12ce25b84b30bfd 0x34005800f0e49 0xb2c31344b78f86) (w 0x262e2ac898a8f87 0x2d7e463829d0c19 0x1834304828f1255 0x2a3e2008a8e96c3)) (q (w 0x2d8e1db80e700a5 0x2d9611a8237004d 0x14a38bc6590e2d 0x14fa5b3c2870512) (w 0x2a1441a4b69832e 0x148a5b5c813107a 0xa2c1314b6d8a8a 0xdcc58f837496df)))) (q (q (q (w 0x2dce046841c96e3 0x1daa101c6530405 0x237a329c3fd14d6 0x2d52535c6bd0d36) (w 0xc4c1984b758626 0x2de6063846496ef 0xbba5bdc3130669 0x126c32e4b7d8046)) (q (w 0x2e062a8897896ff 0x9a25c1c54b09b1 0x9b41764b85818e 0x17162a185c50c1e) (w 0xd420d2c1a505d9 0x7ac1794351862e 0x2e261c9845e970f 0x17f25c5c27705d9))) (q (q (w 0xdc4ac4b8d84e2 0x238620688e0806f 0xb924acc40b0bdd 0x7a42e44b8f8446) (w 0x157430445578aae 0x2e4e24b895a9723 0x26ca5cac46f12c6 0x1392523c579148e)) (q (w 0xaac25f814d0e0a 0x15562aa8666972f 0x185a5ccc46f12f5 0xcc25cdc49f055e) (w 0x2e76211841d080e 0x165430a81cd144d 0x168c4b441cd8ce6 0x1c5e38b859892d3))))))) (q (q (q (q (q (q (w 0x476262811d09b1 0x13163a2869d0425 0x251a5cfc32b0835 0xb0c31349478c66) (w 0x2e8e2ce8ba18c72 0x14ea5d2c08d0415 0xa2c3074ba7832e 0x2eae09381429753)) (q (w 0x9c45c680230e85 0x2ebe31b85f6975b 0x1d0a5d8cb3b0e11 0xad45324bb384e2) (w 0x2a760068a9c976b 0x1d8a499c7cf1265 0x1f3c005800f001a 0x2c0078726976f))) (q (q (w 0x1b525dcc7cf001a 0x1f3c006800b001e 0x2c6e2648b1a9777 0x2ad25a1c1271685) (w 0xc0c1aa4ab583ae 0x262d6800886ab 0x5625b4c4d116d1 0xac58c4159899a)) (q (w 0x266e263899a9633 0x29a2527c3db149d 0x13045b64a69860e 0xcb6189832c96db) (w 0xd0a543c029150d 0x1842de402b8056 0x36402943438b76 0x145c3dd45bb8f9e)))) (q (q (q (w 0x1b2e2a286ca8b7b 0x154443c859d10f5 0x1f3c54e47bb8a96 0x1c4a0efc1df153b) (w 0x1f3c006800f0016 0x2efe0f085be977b 0x1242327c64f13a1 0x119c22f80dd0766)) (q (w 0xe940fb4bc192ee 0xd8c1dc43a58796 0x12fc5c0436386c2 0x2f16434886d1787) (w 0x2c5a5e3c4bf09ad 0x2b1258bc7cf0016 0x1f40644bc98546 0x2f362a888369797))) (q (q (w 0x119c22f80dd0191 0x2f4608382dc979f 0xfd45e9cb270bf5 0x210c25f847b0aa2) (w 0x2f56423884b1082 0x1eda5ebc3a9072d 0x16245cb47b78982 0x2f6e4b08ae497b3)) (q (w 0x16244aa4bdd971a 0x2f861bb88f497bf 0x186a4e9c9d312f5 0x2e325f1c6bd0ea2) (w 0x14925f2c9ed12c2 0x43c52d4be782f2 0x2fae0d581f297d3 0x25862fd896112b5))))) (q (q (q (q (w 0x18921e5c3cb158d 0x293459a4bed8b52 0x199c33586730d02 0x2fc1344a4d83d2) (w 0x19a424f88bc966b 0x13644c580d3034e 0x26042a5897b0b22 0x4045e5498b8982)) (q (w 0x2fbe2dc862c9797 0x2fc600a838f0335 0x2fce1e883150729 0x271e3838755138d) (w 0x2d7e3e78b5f0c11 0x12142438b231531 0x7640cc44858f9e 0x2fd629c853d09a2))) (q (q (w 0x34005800f00dd 0x76c0cc4bf78f9e 0x11925fcc53f0a72 0x26fc5134bfb88fe) (w 0x8dc3fa4bfd8c32 0x30060f58afb17ff 0x2afa601c0dd1795 0x14ea55fc7cf001e)) (q (w 0x2e32602c7cf118e 0x30265648c078046 0x2d9a605c0e7053d 0x179c1094b678f9e) (w 0x179e48088cb130a 0x303645282ab1095 0x17b41da83b70841 0x12ac2568a06981f)))) (q (q (q (w 0x3c55e4a078f9e 0x6ec1054abd8f9e 0x1f3c591860b1823 0x2e0e2608b829827) (w 0x1f3c241847f00a5 0x305e2ae853c982b 0x25a4277834b1265 0xcc27a49698b46)) (q (w 0x2a74005800f001a 0xd2c27a4c198f9e 0x98c08188ce9837 0x1f3c46b48cf84d2) (w 0x231e3e788c691af 0x14a46ac7cf11a9 0x1f3c47940538f9e 0x9e3e7802691e7))) (q (q (w 0xa5a46cc7cf11b1 0x1f3c48b42978f9e 0x24ae3e7892a922f 0x28024b9c7cf12e5) (w 0x1f3c5214a018f9e 0x28663e78a189487 0x2a007c7cf001d 0x1f3c006400b8f9e)) (q (w 0x29463e78a50801b 0x294a2b6c7cf0ad9 0x1f3c4764a538f9e 0xb863e782e091db) (w 0x2a6214cc7cf0531 0x1f3c5914a998f9e 0x163e780049647 0x2d925b0c7cf16c1)))))) (q (q (q (q (q (w 0x1f3c5b14b658f9e 0x2d8e043841c8f9f 0x30762cf85a10015 0x28863a886a51441) (w 0x165a0d2c1a90349 0x13da0d4c6150792 0x17b42db862d07ae 0x26042a587d68b2f)) (q (w 0x2bbc3094c1f8982 0x2d641054c218c22 0x9b430b82a104ca 0x1e8c3b989811316) (w 0x163c20281270f9a 0x13ec1a7805f10aa 0x13dc2bc887b09e2 0x65c43c858910ee))) (q (q (w 0x1024203872b0256 0x2ea24c5c5ed0aea 0x21fc50c8b610baa 0x21dc43d84f11316) (w 0x30842ba85890af2 0x1cc448a86f90bda 0x62c2f9872f1216 0x1cac0cb88790256)) (q (w 0x2eda4c5c409080e 0x21dc2cb891b020a 0x189c318887b0aee 0x165e2ba85ed0c5a) (w 0xb0c4e6c9cd0415 0x5842cb82d304ba 0x21e409581270322 0x1024203872b032e)))) (q (q (q (w 0x3086119876e8b2f 0x17c42cb88030be2 0x2d822cbc98b1102 0x165c47c4b618c62) (w 0x1c3450c8b6110f6 0x62c0bc85f30e62 0x101c395819710f2 0x165e4c588810812)) (q (w 0x21e42cb8b9910fd 0x1cac2028875032e 0x1cc448a8409080e 0x150c51945978be6) (w 0x17b45cc88790a76 0xb5c51b498b90ea 0x16ac3dd800d0bfa 0x108a4c5c98b0b52))) (q (q (w 0x28de09984dd063a 0x40c06580d90416 0x9b4234826904c6 0x21ec2a885fd0bf6) (w 0x101c39584051316 0x1cc448a86f90812 0x17324c5c5970be6 0x12d424c89f5149a)) (q (w 0xddc227845108da 0x286c30f80cd11f6 0x183c30680ab0196 0x1dcc1f988cf04d2) (w 0x101443a87cd0f46 0x206c43d8b371086 0xb5c00683bb05a6 0xb5420484070e56))))) (q (q (q (q (w 0x1cc435486f90516 0x1cbc46587370e3e 0x165c4c5887f0be6 0x3540418422896b) (w 0x296c197811308e2 0xf940f481e510aa 0x3ac2ba85c70b92 0x295c0658a190c5a)) (q (w 0xa3c14680ab00a6 0x12d4131826b04da 0x21d43d187730812 0x1cdc38f8927080a) (w 0x21fc59b88430be6 0x20e43d85971316 0x16cc4b7861f16dd 0x151443c853b16d2))) (q (q (w 0x17b443d80830a86 0x1024203872b080a 0x20e4c5887f0b2e 0x2d844b9828d1431) (w 0x262c43f80830c62 0x40450e88768107 0xa3c43c80cb0b12 0x15d4131826b0ada)) (q (w 0x243c309881b0542 0x245c421888d12b6 0x1024203872b0bda 0x356440840510ea) (w 0x21dc07c84a70399 0x15d42cd86150c26 0x156423c853b0cce 0x17fc43c85430ab6)))) (q (q (q (w 0x1e8c3b989810bfa 0x2bbc30b41cd8f9a 0x9b425ac2630542 0x17b406a887f039a) (w 0x1cdc3838731122a 0x165c2f9872f1216 0x20c440840510ea 0x73625a888081ab)) (q (w 0x235c0de83ab0ae5 0x12d62f688fb0a76 0x70c45e868f11f9 0x149425484a70b92) (w 0x13042a289ad0af2 0xa14497887e8c3f 0x287440d82ab1086 0x17c02e81010b82))) (q (q (w 0xa8413580db0196 0x21e425a85750c2a 0x21ec0e6826d0c3e 0x165c041888101aa) (w 0x101443a87cd0f46 0x1024203872b0236 0x1cc438689150482 0x1cbc48587370e3e)) (q (w 0xde433a40838be6 0xa3c146805281ab 0xa0c1408052839b 0xa16047820a8507) (w 0xa3e13481030195 0x22041528923121d 0x21d404188311342 0x12d648b8843080a))))))))) (q (q (q (q (q (q (q (q (w 0x105c09f829b0415 0x1cac25a85979432 0x220225ac409080e 0x1834318888d151a) (w 0x159c495848b1646 0x20c448b8843096a 0x137225ac4050106 0x9bc33385cd073e)) (q (w 0xbb406886730b8a 0x242c33082b70c2a 0x12a425386f90e3e 0x1cc439b872f0e72) (w 0x7ac15285f3151a 0xe43628714856f 0xf0c1f2839f0b32 0x23fc26184c1155a))) (q (q (w 0x13644d985cd09ba 0x197c102860f0a86 0x1cc439b86f90e3e 0xadc2f981eb0266) (w 0x1f343d187730822 0x20c418840510ea 0x286409984b510f6 0x1cac09e8803027e)) (q (w 0x206a102c409080e 0x242c3d382b7843a 0x20c41885f30e5e 0x210c4a38881111a) (w 0x101409f8a19040a 0x81620484070e56 0x884401873b0fd1 0xa8c40d821f0787)))) (q (q (q (w 0x206c10f8802894f 0x94c17681f903d6 0x17b40988179094e 0x129e20484070e56) (w 0x29540ec84af0c59 0x231c0ce806100ba 0x82c20b860f0362 0x4c4253826d050a)) (q (w 0x101c39584050bda 0x1dba0cec8310812 0x12a610584a7811a 0x200a261c2050be2) (w 0x29940f5881b02a6 0xf0a2ccc14505da 0x1664151881b02a6 0x19840ce84c304da))) (q (q (w 0x1cbc39c86a51196 0x81439585f30e62 0x20c41884b510f6 0x2b920a9c4070812) (w 0x17cc397890b15de 0x20c41881531102 0x210c14a84a882a7 0x54e2f8820502a6)) (q (w 0x241a0c9c1930019 0x9c420288751242 0x54c43f80831062 0x1544519419d9086) (w 0x10143258874840b 0x189a14ac15310fe 0x21e21e1c6390f76 0xf4c22485390a3a))))) (q (q (q (q (w 0x189435486bd0926 0x7e42f985a90e62 0xb24166881b001a 0x28cc2a183c30596) (w 0xa5443d863908de 0x101c39583f30bda 0x21d404188310812 0x6740a9887f080a)) (q (w 0x91c292419d9242 0x1d4c3a8870d0cf2 0x220446182b6848f 0x138426081a8856f) (w 0x3dc1078a3d0d7a 0x87440d81f9056a 0x1f343d183f3056e 0x67444080831062))) (q (q (w 0x232c4858731052a 0x72207bc5f30e5e 0x11dc23c81a50cd2 0x1a245c682ef05da) (w 0x210a0d2c271054a 0x1e8c3b981a501ee 0x20c420288750f9a 0x22040a9887f0106)) (q (w 0x242c3988915033a 0x17cc39c86610e5e 0x13c453e84f28107 0x54e2b38b2281ef) (w 0x2bea0cec60d0c12 0x18f414c41a583d6 0x162432e898c8353 0xa5616c8bee8393)))) (q (q (q (w 0x182c30484891645 0xbb62828a0e856f 0x54e4b98153056d 0x9a1e1c28d1481) (w 0x1b52114c22b0452 0x2ad2254c40b081a 0xe2c02944b58e7a 0x10144ba845f017e)) (q (w 0xa4c14880528987 0x176c2ea81be8523 0x4642b581be89c3 0x14c065839109c2) (w 0x113a28ec06100be 0xb34313459988e6 0xaee2c882ba8b8b 0x14f429c812f0331))) (q (q (w 0x192e37784ba8c3f 0x189232ec2d30c59 0x245451946758c8e 0x1c562d9862c8ddf) (w 0x9c456289130d69 0x9542348aae8e77 0x191c31447bb8d12 0x2c006872a920f)) (q (w 0x7ac512490f801e 0x24be5f382629227 0x17942ee81b703e5 0x42c0f0800c836f) (w 0x3c376494787b6 0xf6c0f0896f8016 0x7542f1498b8216 0x262e4a3898a931b)))))) (q (q (q (q (q (w 0x106a4d0c5b71835 0x16ac5614a1d88d2 0x1a5634a8254944b 0x1c9251ec63102a5) (w 0x29ca520c4cd0996 0x2fa41784a4d815e 0x295e2d6862c94ab 0x10145928a0308c9)) (q (w 0xa6c2b4860a94e7 0x193e263864e94fb 0x13924b7c00d12dd 0x2e22556c14b0b1a) (w 0x24242f94aaf8816 0x1f40514909944e 0x774172407d8202 0x4065b38b348147))) (q (q (w 0x2cd629d855f1486 0x17b413081710261 0x4f44bb8bc108c6 0x5d60ba81be966f) (w 0xcbc13080bf00a6 0x2cde09e8b37164a 0x101422f83d50c49 0x27ee4fd88af0956)) (q (w 0x2d86231825f0c1d 0x2d841c181cd0c1d 0x69433086fe9713 0x219421d87e89733) (w 0x10ac21987e68877 0x2f0611b843b8876 0x2f9e2558b8913f6 0x2ddc312850b0a39)))) (q (q (q (w 0x17bc1c183d50252 0x98412f80bf08be 0x445f38b25080a 0x12ac5c489fb0586) (w 0x22ac582889c8a3b 0x8cc04849fb9146 0x1eac26e4b058416 0x21ec21888a09713)) (q (w 0x226c57f88a897cf 0x2e2437b890b1162 0x22c44534b8997ce 0x55409881331712) (w 0x2e262868515099a 0x185c5f4c94509ad 0x308e26685ee9837 0x30960df82f70231))) (q (q (w 0x185c3a986fb09b9 0x140c612813310ce 0x309e3d584930542 0x309c287813b02e9) (w 0x14c4fd82a11712 0x117c2498b89065e 0x184150831d16d2 0x2fc13084050a3a)) (q (w 0x22bc592825f0c1e 0x5d60308c248277 0x13340ba812509ed 0x2cdc28741758a06) (w 0x14c1ea860f02ea 0x541c18331017e 0x97c09d83d108ba 0x4ee4578b2504c2))))) (q (q (q (q (w 0x5d65b4834307b9 0x306c1a1cb1d1101 0x281424987ab0542 0x135c4a28998963b) (w 0x22ac43f889d0a8a 0x281458e8ba91146 0x2da41af84ff02ea 0xcd44bb8333075a)) (q (w 0x4ec28e8015063a 0x218c21a87f682eb 0x224419f885c963b 0x22544e388f6966f) (w 0x271e455887f113a 0x1fb44cc8a810349 0x211c43b8807111e 0x2c744404b89912e))) (q (q (w 0x6fc1188118963b 0x2bb44524c1b80c2 0x309624d887695db 0x5345fe4c2780d6) (w 0x26c64d88c1a97fb 0xe0c19880530a16 0x2fc130801508be 0x5d42028b2504be)) (q (w 0x2cdc5ef4c1b8276 0x2294448889910f6 0x198c50b4bdf8f56 0x218c44f889712da) (w 0x198c5f48b068cc7 0x198e50287ab17be 0x198c43089c71145 0x7260a681c88cc7)))) (q (q (q (w 0x142c19789b100a5 0x124c1e98b690cc6 0x98428e831d1836 0x2c9412f860f017e) (w 0x4ec0ba84051846 0x7cc32085e28277 0x22bc282833282eb 0x1dba28ec13b002a)) (q (w 0x2aec44d49b18152 0x23a6474896c938f 0x229c3b889450b79 0x107255dc89b1126) (w 0x2c1e20284a7894e 0xbdc2f14bdf8a3a 0x1edc45342f785f2 0x17d42f14be99136))) (q (q (w 0x8c4283806103e6 0x306e202845f07b6 0x53404a85e70ded 0x20a43fb833f0b7a) (w 0x227c4558881112e 0x306a2f3c8631022 0xcc402883a7075a 0x4ec00a8bdf0a0a)) (q (w 0x12ac231413b8a3a 0xb8c11388ae8a3b 0x32428e8bdf85ce 0x4419a8977009e) (w 0x4ec030805f002a 0x30a616486749837 0xfd643683f510f5 0x2272272c4c709c9))))))) (q (q (q (q (q (q (w 0x1eac26b497d92fa 0x25f64be88a29857 0x36420e4c2b9856 0x445928c2d8192) (w 0x306c202813b00be 0x306e48587708277 0x22c442f842f10f9 0x30c606c80c8985f)) (q (w 0x30ce16d82d90019 0x3449981d90261 0x42c0818462986b 0xcca61acc35186f) (w 0x2f042874c39802a 0x18842f18159027a 0x118c00681d503c2 0x22a261dc0110192))) (q (q (w 0x242c39b86170be6 0x22a261ec6f70dfa 0x9c45154abb9576 0x214445281eb0aee) (w 0x22ac44b883d113e 0x30ec2584c3f9022 0x30d400880c908c6 0xcd44bb8c37009e)) (q (w 0x30e41b2835f002a 0x76429d4c358276 0x15fc6124c3983c2 0x30ee30b861515da) (w 0x25dc0278ae108bd 0x4461a85ed066a 0x24044694ae1802a 0x20a44b6814d0dee)))) (q (q (q (w 0x22ac44b889f114a 0x1b2c4234c359022 0x2262365c891111e 0x201a620c06b0ee2) (w 0x1bdc4858c410d96 0x26fc54246cb89b6 0x227460d88949883 0x281426d86cb0dee)) (q (w 0x142c2828c350d97 0x4c40ac8133115e 0x78415f82d5059e 0x9842f6800d1266) (w 0x2d84231845f018a 0x17ca60dcb690542 0x124c49288ab11d2 0x2ea41508b691576))) (q (q (w 0x23a6085800d05aa 0x1eac44e85451145 0x1d4c37d8c2a9887 0x281461a86171857) (w 0x142c2828ba90926 0xb54167815911d2 0x306c0858947001a 0x25dc1998b6906be)) (q (w 0x4ec00a82a1063a 0xb5c006415995c2 0x30b453948e985aa 0x1740ac84050022) (w 0x2b862688c38928f 0x2a045644947928e 0x30b622087f69837 0x30d6085810312e9))))) (q (q (q (q (w 0x56461a89470019 0x101461149478276 0x25b2623c159188b 0x17cc61e872f123a) (w 0x247449288aa923b 0xa8418e8c471576 0x124c61a800d05aa 0x101409d8a0308be)) (q (w 0x564539825f0c1e 0xeb4198491d928e 0x6fa623c5050bc6 0x14441978053027e) (w 0x542fa8c47046a 0x7640f0891d1846 0x97c20280bf03aa 0x56461a800d14e6))) (q (q (w 0x3457089470276 0x4ee09d8159186a 0x5660278051053d 0xccc19b80130ecd) (w 0x24764b688aa853f 0x22824a3c43910e1 0x1eac2fe496d80d6 0x227446488a28f57)) (q (w 0x2b866138aec9193 0x309e205840d00b1 0x311e2f7831300b1 0x309c45784ff00fe) (w 0x17ba14fc05d053e 0xa7c2324c498626 0x30c214fc977184e 0x1842584c4b80f6)))) (q (q (q (w 0xa7e09d829e989b 0x3c00587670669 0x3c005872c8ecf 0x103402d451d8a3a) (w 0x12ac22f8c4f8816 0x31443b3851c98a3 0x10343cd451d92ee 0x30dc28e8bde98a7)) (q (w 0xa7e09d829f12ee 0x1d4c49385f317d1 0x147661e891d0c2e 0x311a439ca9110e5) (w 0x4ec6138465018e 0x234a548c29f12ee 0x2afc5dd88d3829a 0x141427f850b002e))) (q (q (w 0x1bdc480842d157a 0x1bac2a5890f0f62 0x2c5de83330e52 0xb4c62884b7001e) (w 0x1ec64bb8c37063a 0xccc5efc40b1891 0x1bb25f4c8af0a0a 0x103425487130eee)) (q (w 0xccc27f84d30bde 0x309e3a886168953 0x1ec44578bdf0951 0x2a4414f813b17d2) (w 0x1194063879a8953 0x11923d8c97718a6 0x183c12f87b10816 0x12a45b086090c42)))))) (q (q (q (q (q (w 0xa7e09d8977053e 0x40c254cc4b15e9 0xfb23d8c29f14e6 0x10721f6c365075a) (w 0xc3c1a74a919896 0x2b9660d8ae495eb 0x2d8642d843f0fdd 0x1625f4c35f15e9)) (q (w 0x13ec6174c1b8116 0x219c6158c3a987b 0xc4402d4c2b940a 0xcac6174c479406) (w 0x17bc189879a9893 0x3156169840518a7 0x1efc00b81a5157d 0x281c11b84f90a02))) (q (q (w 0x19842f784d30ef6 0x13042a584d70dfe 0x3c5de8bb90dd6 0x117c15082d518a2) (w 0xc4c4ef4c51880a 0x315462882e500b2 0x97c3078c35063a 0x29cc0638c4708be)) (q (w 0xa7c20287b10276 0x31441618c5298a3 0x29cc0638c4708be 0x4ec14f84050f62) (w 0x1ec603082dc853f 0x266a628c2190151 0xa441054c53937e 0x206c590880298ab)))) (q (q (q (w 0x20cc5b587fa9643 0x21ac51d886c96d7 0x203a62bc5ff08f6 0x22744138895150a) (w 0x316614889ce950b 0xf4c5bcc40d16f1 0x311c22f4c5b8016 0x298c5fa4c4791c2)) (q (w 0x1445fc4c5d83c2 0x3c23283350bda 0x2fd23b3c9770ece 0x293c1ed8b7b00a2) (w 0x31743b38c4f08be 0x224a3b3c977186e 0x25b645488a712da 0x22dc02c808b0839))) (q (q (w 0xa7c3b3840503c2 0x2a442304c5f8276 0x2c3bd4c61880a 0xb72632c00f18c7) (w 0x1bd4633c2230462 0x2314007800b18ca 0x1d9c61a8c5f080a 0x2af2462c13b053e)) (q (w 0x2ddc5fc4c698ef6 0x1194064804f009a 0xcac3cd4c6b95ee 0x30d4462840518d6) (w 0x231609d829f0ece 0x23140058a911649 0x1d9c61a840518c2 0x1d9e62f813b053e))))) (q (q (q (q (w 0x23162068a4b0015 0x118c2f682610a7d 0x22dc02c4a4b88be 0x9842324a9183c2) (w 0x2c9629c853d0bda 0x317e28284ff0b81 0x16c62f84391579 0xf6c00783330e52)) (q (w 0x292c5488b250c46 0x4ec4bb8c3716f2 0x5a21cc767053e 0x136c2a8813309c2) (w 0x17d437a47298e32 0x1ca437e87370be6 0x12fc4ef85330c4a 0x117c18e80091776))) (q (q (w 0x130c0c78031080a 0x97c3078bbd0066 0x16402d8c3512ea 0xa7c3b388e1155e) (w 0x317c63447298276 0x2af2525c05900b6 0x1ac00b850518ca 0x292c29d84c91776)) (q (w 0x183c5de87290dda 0x16c0c7825f15ee 0x130c4ba845f00b2 0xa7c09d8aaf11c2) (w 0x10e461a84050ece 0x18416a84b08e53 0x1ca421c8c350ece 0x2dcc330875e9497)))) (q (q (q (w 0x1ac42a884d70dfe 0x1bd4282850b002e 0x12fc1508bbd0ef6 0x2bdc0048bbb0c12) (w 0x22dc5928be91266 0x188431184ab1772 0xa7c09d831d0586 0x1ca45258c5b080a)) (q (w 0x1d7e21c8c350ece 0x1d4c4de8953121d 0x12f42648bbb0c36 0x984007853f0dd2) (w 0x11942ba83db1316 0x10141508af7164a 0x186e61a8c5b0926 0x186c195805b0961))) (q (q (w 0x292c62d829f0276 0x10e461a87670e52 0x2d9c105413b8ebe 0x37408180c8853f) (w 0x4c30dc4670873 0x1d7e1f8840b0e53 0x25e23b3cc4312f1 0x21e24bccc43140a)) (q (w 0x2562216c86b085a 0x4ec1d983f116f6 0x229c5c088a090d7 0x13fc27d864692b3) (w 0x119c064862500fe 0x1740f082cb1406 0x1204241840500c2 0x1dba4c5c13b10d6)))))))) (q (q (q (q (q (q (q (w 0xb24525c11718a2 0x280c23342c985b6 0x186a548c05f0206 0x2c965488a030016) (w 0x2c3261ac2c905b9 0x29e262dc6390b52 0x135c37e87470bf6 0x17ba4accc4312b2)) (q (w 0x31a64ac8c65897a 0x30d62348c3518b6 0x32262dc22305b9 0x18941ea846700fe) (w 0x30d427f8c5b0c6e 0xda41b2898b164a 0x120c1d9831d0662 0x4ec60a84810832))) (q (q (w 0x262e43584051522 0x262c00983110c35 0x262e43584050276 0x2c9625e84f71409) (w 0x30d60ea85e312b1 0x3c62dc00d18c5 0x30d4635ca0718c7 0x12ac31186210216)) (q (w 0x228c39a880e986b 0x20ec413884f112a 0x4a40df826d0ece 0x142c27f85ef09a6) (w 0x1442636c31d0662 0xc4c27b8c6f846a 0xb2c2f18c6d0656 0x2c940ec81d505b2)))) (q (q (q (w 0x31b65c080168627 0x2ef400683310a0a 0x30d4189800f0016 0x2fa449983ed164a) (w 0x42c31086230956 0xecc234831d1316 0x21ac2408c15080a 0x2c944ac43138276)) (q (w 0x78416286410bc6 0x25624c5c1d503ba 0x8bc3b74be985ee 0xb7c5928be8986b) (w 0x7760ee81e11316 0x774111823105bd 0xc4c2408469063a 0x1841f683b315b6))) (q (q (w 0x26c20eec13b10d6 0x262e08383ed81fa 0xb8a592ca9105cd 0x8745924be99522) (w 0x21ac202831317d2 0x1ca419841dd83ba 0x2632394c40515ee 0xb8c320898d83c2)) (q (w 0x242c30b891c964b 0x17ec3a2873f0df6 0x31424fdcc4313f6 0xb9c1b48b0d05f6) (w 0xf6c3b78c2f05c6 0x27ec2588061079a 0x106423482a1063a 0x4ec4358481182a))))) (q (q (q (q (w 0x77408584930626 0xb8c11382e685f7 0x42c17d84b100c2 0xcda0eec31303ba) (w 0x2d0217dc3b30e52 0x45c0058abd18a2 0xc4e16d82d91866 0x20344498af91049)) (q (w 0x1a7449385f31072 0x20e4344884c866f 0x136c37e87370be6 0x17fc136820b0266) (w 0x229c466880e8e53 0x21ae41d8827112a 0x12f419b87450e52 0x142427d82a11872))) (q (q (w 0xb745e883ec8e53 0x23c4189872907db 0x18e458647298b3a 0x120460a87210e52) (w 0x22dc19a84830832 0x2b6c234831d0b3a 0xbec1b283690766 0x1d7a394c13b03ba)) (q (w 0x2f0c00b475f92ee 0x23365de800b1776 0x233257cc721154a 0x13fc57c85b31866) (w 0x11a416d82d90592 0x2d0604080568593 0xfb25e8c79f00ad 0x1204323862503c2)))) (q (q (q (w 0x2fa622d808087db 0x314662e80590142 0x15a638c5f50c49 0x119c3cf85330f0e) (w 0x78416e8c738206 0x101416483ed18e2 0xb2660a84810906 0x2a941f6c00b014d)) (q (w 0x341f64c758e42 0x23321f6cc750b66 0x13fc57c85b3001a 0xb2416682cb07da) (w 0x2b6c234831d0e52 0x10641b283690766 0x1d7c1958c150902 0xb2609d81dd05f6))) (q (q (w 0x1e7c08381031681 0x1ca610e8b2507db 0xb7a466cc5105cd 0x31cc17342f785ee) (w 0x141439482f70b42 0x292a17bc481080a 0x2922162cc75058a 0x1ca60c6800d09a2)) (q (w 0x2c2d782250a1d 0x7841718729014e 0x8645f44225858a 0xb8a10ccc5d00b2) (w 0x8665528219043a 0x8640f0822705c5 0x143a10cc3ed044a 0x2a9426488cd0472)))))) (q (q (q (q (q (w 0x101417381e11872 0x8964c582df182a 0x784552823b1199 0xb7c60a840505ce) (w 0x317c5528b40844f 0x17c02e81070206 0xbdc10c8225044e 0x106460a832b0592)) (q (w 0xd943af84050906 0xecc56d82fb06d2 0x3a10cc1dd0276 0xfc45bd8015149e) (w 0xc4c16e42258766 0x188431184ab161a 0x2743b742278216 0x89c173879b0102))) (q (q (w 0x27608587290a0a 0x2c5de84bd18d9 0x11a431184ab0e9e 0x3162113c4810216) (w 0x1e6c1ed853d1686 0x27411384b105c6 0xc74198836906ca 0x120c22b84530766)) (q (w 0x89460a87290832 0x86422a8c5d0216 0x3a04ec1dd0276 0x317404e88b707b6) (w 0x77410c810b08aa 0x784312409d8276 0x20c404a87e083bb 0x394073820a8433)))) (q (q (q (w 0x82c1108090844b 0x4c1c9861a844f 0x265441842c58816 0xb8e21788308593) (w 0xe442e042e7905a 0x30e40c7853b0a7e 0xbee1f8813a85ef 0x1c82189ca0512b1)) (q (w 0x2a21f6c4ab0b66 0x504134823f00fa 0xda414f81ad0372 0x305420c83b30662) (w 0x120c16b811705a6 0x4ec17d809d0586 0x31421282e480fb 0x2d9c14f81ad04d2))) (q (q (w 0xb445254453982a 0x19044c684528c37 0xbec2408419013a 0xecc198836500fa) (w 0xb92229cc350276 0x9a406280c700b2 0x2d9c14f81ad027e 0x256424d8aa88e43)) (q (w 0x143c46d886713f6 0x114c20282a1063a 0xbec03e84690902 0x42c54844538276) (w 0xcc245bc2e50ebf 0x120c30d48cd8a12 0x6fa30dcc150e42 0x7bc615818f02e6))))) (q (q (q (q (w 0xda4281861b0502 0x274150831d0662 0x114c4668c150832 0xbec03e84810766) (w 0x16a41ee407d8276 0xb5416b800f0956 0x7be0c7853e82e7 0x1f64578c4900f9)) (q (w 0xa060ec81d5037d 0x1aea17dc5050661 0x305427f829f027e 0xcd419884050832) (w 0x4ec1d9807d013a 0x135c5cc87be87bb 0x5c0548551097e 0x2c5c5de8bb9157e))) (q (q (w 0x45c3948bbb0016 0xb5416182d707da 0x253402d44538542 0x14f40f08c5f07b6) (w 0x116c5b382688c37 0x114c17b84d10c36 0xd9428584ff031e 0x10642408c1506d2)) (q (w 0xcd419884050906 0xbec04e831d15b6 0xf7409d83b300fa 0x162444c407d97be) (w 0x15e4447409d9122 0x285204ec09d0afe 0x78a09dc5ff12f6 0x4b42d586270bb6)))) (q (q (q (w 0xbde269812f001a 0x117c630805f1405 0xf762f9889a86d3 0x209c42782a310d5) (w 0xbdc2f744539076 0x30f402484ad0956 0x1aee00580c88c37 0xfc230dc07d0c35)) (q (w 0x101445747218902 0x2aea30dc61b0e53 0x21ae41c8825056a 0x253641a82a51091) (w 0x20e442682a51575 0x20ec152884e9317 0x284c49b8b20931b 0x1c1c48588cb16d6))) (q (q (w 0x232e2f987370e5e 0x2bdc19883b308bd 0x219c465898a93f7 0x27ec27d85090826) (w 0x1eb2209c61b063a 0x20d2465c82114b2 0x162446147b78f6e 0x20ec44a889d104e)) (q (w 0x247445c897a9493 0x104a48ec89f1156 0xad43db4413986a 0xad441347b79196) (w 0x1edc30b48cb9076 0x1cbc37c890b1492 0x16f444a4a4b8e62 0x17ca4a6c94d0b12))))))) (q (q (q (q (q (q (w 0x22a2435c86b1496 0x2bca525c86b185a 0x253252cc8a916e6 0x1be44858613043a) (w 0x14742f987310e5e 0x253410e898a929b 0x2536249831d10ce 0x21ac48e846914b1)) (q (w 0x30bc27d894d1496 0x104c249861b063a 0x1cc437c87b68827 0x147628e85f31196) (w 0x152c3d389450f59 0x20e444d88a7104a 0x117c1b489768c37 0x17bc274821a8f6f))) (q (q (w 0x21ae0828c4a89d3 0x1edc4578a73152e 0x1ca420988cb8e42 0x2476625820a8827) (w 0x1440ac84650286 0x129c4a2c33512ee 0x30bc28485ef09a2 0x1f42098049095a)) (q (w 0x262e5528056929b 0x118463085bb00f6 0x253431c86269497 0x2536209859d00fa) (w 0x82a52cc07d0091 0x14f40d68a91835e 0x305420c8a5908aa 0x104c4a6859d07e2)))) (q (q (q (w 0x14f455a821a929b 0x4144b88bcb183a 0x13c028845f08ca 0x26ea52cc33512ee) (w 0x2aee57b85130b36 0x2b6e22f886b08c9 0x1c9c0378a8d0de9 0x22c0298aa50dda)) (q (w 0x2a345dc4af3811e 0x30744b78bf7157a 0x124c5794a8d8b42 0x210a57cca4b15e7) (w 0x29624cac851132a 0x2966209807d094e 0x25dc29c84d11289 0x10745798c60928b))) (q (q (w 0x2aec4a68945065e 0x53448449458826 0x2afc5dd8abd096e 0x15d42d08c1d0b3e) (w 0x104c55d84fb128a 0x1440ba494594b2 0x10720bac05d066a 0x25340ba832f15f2)) (q (w 0x25142098abb06ca 0x296629985ee82eb 0x104c4a28175159e 0x30c4c5805282eb) (w 0x2b6c20e49458172 0x14241d383331317 0x82a0bac175119a 0x178c0d9c1b3036a))))) (q (q (q (q (w 0x9c415284b295e7 0x1c4c393806f151a 0x30742cf800d0dda 0x12ce3208af30b42) (w 0x14fa376c64115e5 0x202546c4d1031a 0x15c06184670212 0x12cc3768a59151a)) (q (w 0x106460a833106ca 0x104c0ba83b307e2 0x31340cc4175929a 0x12ce29c853d09a2) (w 0x1bb626881930a75 0x1d4a0bacc3502e9 0x1ca40ba4337866e 0x25362ce8ac282eb))) (q (q (w 0x14422f8acf0965 0x12ce390833512ee 0x296641582ab1025 0x12cc561c32f1645) (w 0x25345c8860f0ba2 0x2aec03e81750e42 0x25dc3cb44b38826 0x17462f684051722)) (q (w 0xe9c1998adb152d 0x174425988cd0a12 0x5d620981750e42 0x29cc20e84ad1895) (w 0x11a4634441386d2 0x5d418e88af0826 0x21cc28e861a8827 0x11942498bcb09d2)))) (q (q (q (w 0xcd44bb804f08be 0x12ce287831d07e2 0x1072274c3d51405 0xda61b48a7310d6) (w 0x256405384bd0f0d 0xda4234850f1846 0x1f418e84130966 0x140c189441382ea)) (q (w 0xc4e23483b30662 0x1194259c07f12e1 0x25dc027850308be 0x212a28ec3350666) (w 0x1746423884f00d6 0x104c18983690a39 0x117a189c175063a 0xc4a209c62d09d2))) (q (q (w 0x64c5fc43138e52 0x25dc028853f159e 0x13242d783f1066a 0x14ec0eb8bb68327) (w 0x2cc4256861d0012 0x29a004c4c90b5e 0x143c2648c230f0e 0x260048a56814f)) (q (w 0x5d428780a70325 0x41435d40a78626 0x14e45fd804f0b62 0x64c57b833113f6) (w 0x41628185af0992 0x14ea189c0c300ad 0x170228ec5b50312 0x10746308a4b00ba)))))) (q (q (q (q (q (w 0x29a2d8c45f0722 0x16d453140a79842 0x186e006877a8b83 0x12c429e80610331) (w 0x2b3c4b880110f42 0x25dc027805108ca 0x25ba0ccc3f1066a 0x2ef45dd800d0eee)) (q (w 0x1e9c40f47778016 0x76c29f47979066 0x1ca405348738a72 0x12c2465c8cb014f) (w 0x1454630835f0012 0x1f42d78193020a 0x232c053872102ea 0x22bc561860e8013))) (q (q (w 0x1c840ba80090a1a 0x2c8c3074009814e 0x17c501838b020b 0x29c3908009159e) (w 0x29e0fc86bc8013 0x220bac1f91049 0xa8c41140098e52 0xa8c59041939096)) (q (w 0x1456418881b1086 0x5fc3b48799117d 0x96415182b10566 0x1474029425984aa) (w 0x211c5c388068563 0x147621a87f08567 0x1d922d7caab1095 0x27b416447658722)))) (q (q (q (w 0x2ae445442c9932a 0x20cc15288468ed3 0x20ec23d882e8f33 0x2336559883c9197) (w 0x1fba4a6c5470b91 0x20d444e88491592 0x2a144df8a48906b 0x20dc344884a92b3)) (q (w 0x25c60a68a1092df 0x2424cacbdb0d11 0x562508c20b046e 0x29260278a110462) (w 0x228a525c47b1129 0x10dc4324a8588f6 0x1722514ca2910aa 0x7ac2bb86f90e36))) (q (q (w 0x203c427889d1192 0x310c5258a8508f6 0x22e462b48c9940a 0x21c442084db04e2) (w 0x49c29f8a051192 0x103452481330286 0x232646580510bde 0x2b6c10581290ee9)) (q (w 0x56402888c90bda 0x21dc5e1887a9193 0x21c2524ca6f0856 0x8c44648a49178a) (w 0xccc4bb85050a16 0x2418e83f1066a 0x1b540e587129193 0x1bc00b87250e4e))))) (q (q (q (q (w 0xa8c40f47138d62 0x10d43f04a49908e 0x12da525c82d1062 0x1b5400b82230396) (w 0x1ac402c80570e4e 0x10741f6879f0116 0xd941af840506d2 0x17d4313435f8a16)) (q (w 0x1be438d89b30aea 0x2f3441584bf09ae 0xd963fd8833106e 0x25c41f6caf10d11) (w 0x2f0c405884b1046 0x207c2a88bac8dab 0x1b544488807108e 0xd941af84690446))) (q (q (w 0x30021afc50b063a 0x25c4151869d0d6e 0x203c4278223104e 0xd7c41d88951146) (w 0x1aea1afcc6f0a16 0x189c25684ab0b56 0x12457b804f17f6 0x101428282fb0c6a)) (q (w 0x1f400488c906be 0xcc41d9898a86bf 0x1fd21b2c40515ee 0x232643f86d58866) (w 0xd7e004823106bd 0x18bc47683f10c11 0x10144c54a6f8012 0xcc419983b31317)))) (q (q (q (w 0x29bc1af84ff15ee 0x103456d435f8012 0x1c4a537ca110416 0x20a2389c7870f3e) (w 0x229440888510396 0x2022542c83d112e 0x2124410888f0e6a 0x2ace02f8c4a9557)) (q (w 0x101456d8a731406 0x1d9c50988ca9577 0x281461f89590d96 0x4cc0a181270a7e) (w 0x13c0ac822314de 0xc744bb823100a2 0x11940cc84b282b3 0xd7c0ac85ed08be))) (q (q (w 0xcd4027897707e2 0xccc27f850b0a0a 0x2a1445541598012 0x1e6c3d08aa48333) (w 0x14c045835f0b62 0xcbc202841d011e 0x16f441a44b382b2 0x1d4c3ac86fb0cc2)) (q (w 0x12cc04e82c912b2 0x564202831d16e6 0x2428582230332 0x2e044b744b386be) (w 0x1d4448a8713097a 0x66457081990f6a 0x1b2e2bf8b968b63 0x228c407884f104e)))))))))) (q (q (w 0xc742d84713912a 0x88c0cc8713080a 0x11a438989790a16 0xc7411181990966) (w 0xd7c004850b02b2 0x16c02b87768333 0x8c4004435f80b2 0x6660ac83650332)) (q (w 0xbec1d98af71315 0x240ac81990a0a 0x66427f83648333 0x21da0acc00902b2) (w 0x17d430441998856 0x260ac87210012 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725355524),(2,1153060607526346949),(3,484580037162635844347011856612615077806084),(4,8707912661913830965434),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,145140366901257),(15,900826588974874770),(16,1148550412104114359),(17,3121473),(18,4612172442925433061424),(19,11275534473),(21,2089303612203088261587729672962052),(22,106663500726409),(23,106663500767378),(24,106663836401810),(25,109414427410578),(27,89464679944441726964629529),(28,11953868503918762827842),(30,131954281685163),(35,15089778950057228369924),(36,1148550411768807614),(37,1148547110146531482),(41,13691617436),(42,14942214005766452543494),(43,106663500832914),(44,106664373272722),(45,113812473921682),(49,9335119983614356635794),(50,981891382267494490),(53,69827377897575),(54,105563922088088),(55,873800593164091450),(56,130306155331784),(58,1270064574820999191),(62,1062977619862528191),(63,128658296758419),(65,117112149319766),(72,954848893111279762),(78,1080992568865448047),(79,77380661150598404708171922),(80,100066162573463),(81,9371810785588482990238),(83,1878054926186668087),(90,119860995530845),(104,1441187619047604253),(106,145655974592827369775372087065332959723524),(118,210015244001311),(119,1148547112294277310),(123,8560329705973391835302),(127,122608432717980),(128,986400481130922141),(130,139104060408012),(136,11806479192864883712025),(139,105563922088092),(140,1080969475564880040),(142,195720317820963),(145,1342104577746755623),(156,1315075283132653602),(157,14020579443897663463516),(161,94569275629730),(169,140754468872405),(175,819750800968704162),(177,1085496718383702214),(185,5172611202226474890670650412228795),(186,1116992771199557683),(193,1342130966160039973),(201,8855301946572114747451),(204,15435874389),(206,140754468872412),(210,11806425149670294888473),(212,1139547610694721729),(217,11879686292),(219,633898146676441610717519790248),(227,486442641329258546),(228,4685954936513512267817),(229,37783101291024319775170601),(230,139101912670395),(238,1153061707239121071),(239,131405465313438),(247,8707921672961711890605),(249,864788446912544936),(250,12396716465226540220488),(251,131955422773452),(257,163425616602532670644250787844),(258,208915598811227),(264,767592344454436988266867998761),(268,837753097467387927),(274,14832402589),(275,7822266264599116611730),(276,16711606409),(291,948295319537619351837998555195),(300,3501478350807109748959603520813729562348371984),(313,208915598368813),(320,8707723493685574607012),(321,112163139592379),(322,117110606168221),(327,65893504672012992762839186),(328,13691789501),(330,1148544913472151727),(331,139104395944129),(332,1153060608600088769),(335,112162736734356),(344,77077728922105571733528732),(345,792351145461577608284103737376),(347,140754468831445),(348,118479416146543790858043398),(349,117572721930475793989894150),(354,71032583252144118314819770),(356,14094456492185049096302),(367,1144019871287689398),(368,9445872498505571590354),(369,12482846778),(371,13423296570),(374,140204444623049),(378,106115691217044),(379,42374031005785040302456246420737867934),(390,127243058445614023782727747),(393,986394981894971547),(402,1603343596932210761),(404,12027736546106405347394),(406,76171182144862936817508547),(408,112163609419970),(409,116561655931074),(410,116561924366530),(411,115763797849091484507504702),(417,17047388286),(418,12027664488512367419458),(419,1085496718316355754),(423,113263121064130),(424,126459072594119),(426,1459212463790161989),(428,188180185631299740482142339076),(431,76776087785532469634416786),(433,71334740848004541286244489),(436,70730278001253669399994554),(466,16107839691),(480,210015244394575),(481,1139539911093215405),(484,210015244378174),(485,14027415752),(494,206724830937194),(497,202317723713613),(499,1085495069048692899),(502,1400688209763508283),(503,131955422773448),(504,121510263562434),(506,131955623329875),(508,14499523693536048365572),(509,1769969080590188548),(519,119860996235427),(521,631420150387336677060953809086),(530,183),(534,128657088520298),(540,995400533492850834),(541,1736856),(542,16644636824),(553,623996741687014832859635843196),(578,1153060608600154331),(595,136354207539410),(596,8117553797861068751003),(602,71939757254709658328064167),(603,927841590474686518),(609,71032583247640519895376044),(610,1715901697953677334),(624,77682376290325531360313508),(626,1612349146919657510),(628,131407344656581),(650,93700237387201062685179990),(654,1080947480969535561),(682,117269973957713831009583108),(683,13577366650333440778285),(693,138554573168874),(694,8781708649255744790691),(713,1720444883556876367),(715,1139532216055521443),(716,104576695492558151838416922),(723,596757225156504625426975752354),(727,8855473088856519991360),(733,112161730027669),(734,1603407919570575428),(736,9408902456310104449197),(738,1153061708312879263),(744,9298240003516906070080),(755,42208100612816658185345895686741147716),(757,235302065684530),(781,7600932352364161155193),(783,71939794188730202393526444),(799,70730351788226115544768659),(804,14351864145614343290884),(805,4685968442364458041376),(806,14499438098204019703812),(807,4169446102448839639090),(808,14647012050793696116740),(809,4685914397519326462002),(810,14942159955973048942596),(811,14794631044877875544068),(812,15089787958356128956422),(813,4612194985665668808784),(814,1148548761762881719),(815,3481897),(816,3547457),(817,628949711139100025437410803780),(818,3252489),(819,14315015698961427202052),(820,14499483139698522718212),(821,14610163604140780027908),(822,14499402080404331839506),(823,14942204997467551956996),(824,233103042428978),(825,14351918195407746891782),(826,77078319276470424458477760),(827,14610172612439680614406),(828,231453774987314),(829,995412628859224228),(830,3219739),(831,3514715),(832,3252517),(834,1616818657256849444),(835,3449129),(836,1711436584052072507),(837,3547433),(838,3186987),(839,3219755),(842,14056698240332883968026),(843,3383643),(844,2629943),(846,3449143),(848,3547447),(849,3383611),(850,3416379),(852,3416411),(856,873790697559441448),(861,7600896323567142273179),(862,229254751731762),(863,3219787),(865,3219781),(866,3318085),(868,2679109),(869,4685981958109330333737),(870,3252551),(872,12212086874558538317828),(873,3318091),(874,138548666662999),(879,3449173),(880,3383639),(882,3449175),(883,873787398353469464),(884,900826588974825544),(885,1053948976305422442),(886,8781713157804248031390),(887,229256563884123),(889,3514721),(890,1116999371088609400),(892,3416421),(893,3449189),(894,3481957),(896,3023207),(898,197370860912702),(899,3481959),(901,3121515),(902,3416427),(904,3481963),(905,623994323835375601401323315324),(906,1148547112495603902),(907,2555858464789129534723152861593606),(908,1603406276679344236),(911,3481969),(913,227055728476210),(914,873798394140835894),(915,873803891698974784),(916,16644792531),(917,106663500726358),(918,116561252991122),(921,1441187618577842207),(922,34155954726159423440871465),(925,4612095881731767754777),(926,1071985919098699949),(928,140204444623017),(929,96718234826097957422948393),(934,3137905),(935,71939757254721205549359317),(941,76171182144862937689981130),(943,8634062630276407222431),(945,8781690634857503539346),(946,71335294344912241560273103),(948,139654620708959),(949,1720444882751512638),(951,2031768),(952,1720444883825385534),(954,1121499672852316308),(957,106663500726393),(958,1245305),(960,8781713157805590323373),(962,9187473947590642647197),(963,15168348307),(965,119855156797526),(966,1071984270166769859),(968,122607761547410),(969,7859249834636969795720),(970,15772328131),(971,115460902113240587350884446),(972,8486367067297953923135),(973,1144036913919049874),(975,15772303523),(978,108208232837426736717086790),(979,1720444882952609847),(981,1711499815500619836),(982,195720318378052),(984,7637816842660053696670),(986,14094177265709348806750),(987,70730351792736862400454842),(989,517281374421898235633436216954623013380146),(991,927837191354384408),(993,1153061708312879279),(999,130306960498860),(1003,14056914439506498437162),(1075,17047683198),(1077,122608030015637),(1081,1062978719843958959),(1094,17047437407),(1110,16644735096),(1111,2031828),(1112,1638521),(1113,117112082825369),(1114,117112082825363),(1115,5152311461462346989377852471165102),(1116,3121509),(1117,34156213174254881469030473),(1118,14462598659850004201478),(1119,1582191371073917402547305542893572),(1120,421967250557172199599835663569578553819140),(1121,1720444884026351671),(1122,71032583247640517277892755),(1123,139104127639708),(1124,16912679036),(1126,9371810782839703584831),(1127,8154442768665032343698),(1128,1062978719374139562),(1129,13208377722364716572713),(1130,8781708649255677542556),(1131,1139541013624758459),(1132,139103053766828),(1133,15772475602),(1134,11437445230550093021225),(1135,11437373172956055093273),(1136,999920078253678739),(1137,66499000698568177783922842),(1138,2941239),(1139,33249408106538926319484966),(1140,1148531167496462499),(1141,1148557009375445199),(1142,1153060607526346938),(1143,1630363545428901930),(1144,1148554810352320734),(1145,131404995747998),(1146,1630371791967707210),(1147,13208377722364716834889),(1148,1630365194897940522),(1149,1071985917487964323),(1150,1342104578082299938),(1151,195720318345252),(1152,3383655),(1153,38387564232380472663433271),(1154,195719982514212),(1155,77078319276470423384490174),(1156,66527836299302),(1157,3383679),(1158,140754200355017),(1159,113261375897686),(1160,4058747612061388652585),(1161,37783101322573157069455401),(1162,3416445),(1163,139104395894977),(1164,1724940787072729136),(1165,139100973129882),(1166,846778995534184603),(1167,1603350194404778020),(1168,3121273),(1169,3137657),(1170,69827109306430),(1171,3449209),(1172,990909030104408265),(1173,139104396091548),(1174,69827109437534),(1175,896326019355865019238262333538),(1176,140754200436967),(1177,113262516822174),(1178,1153061707843354831),(1179,210015244443710),(1180,1148521271623344282),(1181,1612358493171146790),(1182,196819494158374),(1183,196819964190790),(1184,71032767724088456044175514),(1185,23891599365),(1186,589330793994154389098380648603),(1187,138552693194873),(1188,986392784549527699),(1189,208915598811228),(1190,13577366650333441122352),(1191,1558296054712688666),(1192,1711436585461358651),(1193,13208364209366475923529),(1194,495455339551440964),(1195,563012082405703716),(1197,1720444882952658999),(1198,1720444882482896951),(1199,1148554810352296158),(1200,38388006945223346661892151),(1201,210564866211932),(1202,3407993),(1203,1720444882482847799),(1204,631422266376505427579788320926),(1205,77380661380308926490812592),(1206,9372081032906099441784),(1208,11437445232199628939305),(1209,1153060609002741948),(1210,999920078253891738),(1211,14228742341),(1213,208915598762076),(1214,13135216819544397938756),(1215,4685968424769788723238),(1216,208915598762044),(1217,195720251088973),(1218,13208332681418425950249),(1219,208915598770261),(1220,93694961046369001565208601),(1221,990912328840593594),(1222,9298023806541174374463),(1223,1116999371088658578),(1224,1657386792662171721),(1225,196271215042620),(1226,4686035996358868475963),(1227,109411956125732189210689610),(1228,1720444884228071511),(1229,1612358492768493638),(1230,486442641329111076),(1231,210563725279268),(1232,9408884439712907468966),(1233,1720444882751332411),(1234,579423041849166354041907200154),(1235,8781690634857772146851),(1236,140754602934383),(1237,9335052420825128517834),(1238,1720444884228071518),(1239,1612420071593664610),(1240,1116980678585647240),(1241,13577312605488510672937),(1242,208919893876828),(1243,128658297348243),(1244,1612349146650828835),(1245,1071986469458731210),(1246,3449191),(1247,3137895),(1248,3137847),(1249,13208364209366475661353),(1250,195728975347780),(1251,9150639029325103300719),(1252,8818602137952919707802),(1253,128658297208979),(1254,74961259993876903864107172),(1255,117110606168211),(1256,1612350796187099206),(1257,4686036005155968368732),(1258,4686036005156035477596),(1259,210564866080828),(1260,1616854396015837264),(1261,128657827389637),(1262,1144042956669296749),(1263,15168397525),(1264,139104865722587),(1265,1148550411903025342),(1266,195726291075170),(1267,1053962167961600093),(1268,1711436585461702748),(1269,1612349146651091017),(1270,1720444884026400827),(1271,3023169),(1272,8670992143372084797594),(1273,1153061708111864030),(1274,13577312604387119996969),(1275,1148557009912447198),(1276,1148520721598955670),(1277,8191340772507579359426),(1278,77078319276470424458477755),(1279,208915598417965),(1280,1139543212782231701),(1281,128656686538949),(1282,15705358435),(1283,9408956492909703970936),(1284,1153061708514156719),(1285,140204444623079),(1286,33249260510068338506219561),(1287,140204444623080),(1288,9187433415193459392658),(1289,864791192536604731),(1290,8633941019887496151101),(1291,13577366650333239763017),(1292,139103053717676),(1293,131957302050973),(1294,117112082825309),(1295,122607761555607),(1296,14130777950603501297690),(1297,3121521),(1298,1148557009375183023),(1299,196819964190758),(1300,1736904),(1301,563012083210747952),(1302,1058450378654703779),(1303,1720444883825385566),(1304,855787295844180133),(1305,208915598770267),(1306,855787295844130979),(1307,13135072689508284792940),(1308,1711436585461702747),(1309,1711436585461702716),(1310,140204713058517),(1311,1067481766225600674),(1312,1040456320707346486),(1313,132507057873052),(1314,71637525772793750729613466),(1315,38387564223372722646269993),(1316,8486367065097252626491),(1317,109963646271546),(1318,15121510078609214046209153087049875460),(1319,8670987650768714547362),(1320,8892402629447102578844),(1321,72846562340430663319314588),(1322,435580206647277824010837966210456329699332),(1323,1148547113099706558),(1324,7084387493899240202298),(1325,279798931323641768027426439172),(1326,11806479192865622122544),(1327,1044957722989633672),(1328,1117012562744901725),(1329,8781713157803979694253),(1330,1396149973305188390),(1331,15435849814),(1332,30830375736082308503060484),(1333,29621892683356498238521369),(1334,14228602938),(1336,16913170556),(1337,8634067138824910708890),(1338,1724932538856071223),(1339,21103076649220553042591711637287256068),(1340,16912449657),(1341,13577312604386650234921),(1342,140754468872365),(1343,1396185707433091094),(1344,3137857),(1345,15121652085187000624538223610226065412),(1347,2089281327771039405301756061679620),(1348,139648178307145),(1349,138551888117884),(1350,1062978718233108643),(1351,14647124667723489001476),(1352,95119232762004),(1353,14093884491596361588791),(1354,8744810636617775857818),(1355,139102919499924),(1356,1153060608599883932),(1357,1630363545428926506),(1358,113261375971486),(1359,77379480572492335946268831),(1360,1896069325031907378),(1361,6198790603742216781847),(1362,1071986469458256035),(1363,92367500337192),(1364,15704285270),(1365,4746653357707716867142007979999291),(1366,13208350698567593484329),(1367,1058467972988494019),(1368,136355146301539),(1369,113811936993429),(1370,102266125508775),(1371,2031623),(1372,136347965653087),(1373,70730278001253668527489173),(1374,9150512897751291936888),(1375,7600842277073078861864),(1376,17046683721),(1378,11806479192865823481881),(1379,114912791191752),(1380,11806488233050628382745),(1381,1603350193733214249),(1382,991249),(1383,990912328639266975),(1384,15385007945872021471258),(1385,12765570287405265018909),(1386,93696436884974090131488793),(1387,136347495653459),(1388,15168397459),(1389,8117553796212875280533),(1390,16913072252),(1391,109964048203801),(1393,12885426201),(1394,4686035996357056487449),(1395,109964048392256),(1396,14462634706242028232770),(1397,131954818023449),(1398,139654083772511),(1399,139652272644191),(1402,113263121064133),(1403,13624737989),(1405,1441187619047604249),(1406,208915598368797),(1407,1720444884228071486),(1408,1715933587817988176),(1409,104466155413658),(1410,7822266256902535217298),(1411,136354207588565),(1412,954855485818429480),(1413,14056842373115293614154),(1414,77380144857966262831554733),(1415,12765570287955625025562),(1416,120960574963781),(1417,9372022455321329320094),(1418,8892389116999288766630),(1419,113261375897751),(1420,14462675234789779685392),(1421,127008827916394),(1422,139651399745662),(1423,126457663250629),(1425,16980213949),(1427,209463542431794),(1428,8855310942778535420013),(1429,1724175665335251888982071854546948),(1430,10920981434130827100196),(1431,1004406083547381919),(1432,1153061708111863998),(1433,8781713157805590405295),(1434,72846562340430665466994858),(1435,8855473093253559672903),(1436,1860016886029533206),(1437,1950088878576943126),(1438,14020381282763132608604),(1439,12175256455500821782597),(1441,102266259726501),(1442,1062978720179380399),(1443,106663500726297),(1444,990912328840544404),(1445,139104932995303),(1446,851282594758877330),(1447,981897982089142466),(1448,1720444884026613847),(1449,120960574963869),(1450,130305551278274),(1451,995399983804268701),(1452,981901827359596693),(1453,14942547288632491999256),(1454,23891640325),(1455,140754468823260),(1456,128656283467882),(1457,990909030103982227),(1458,2039945),(1459,13691756731),(1460,1062978718233223331),(1462,1630365194897940554),(1463,139100973129898),(1464,8560325192478562525320),(1465,120960574963865),(1466,130307363242181),(1467,124808261599429),(1468,990912328102273171),(1470,1715907196317302816),(1471,197370860912727),(1472,563012082405703748),(1473,195721459228708),(1474,986391685037899923),(1476,5152311464786228779905044496302142),(1477,11806479192865823391789),(1478,1711436585125814331),(1479,9372067491317602959518),(1480,1153060609002922204),(1481,1720444882751332407),(1482,4686036004055382761527),(1483,4685968447310448222249),(1485,210015244263455),(1486,990909029701714068),(1487,990909030104375491),(1488,1148550412104114363),(1489,1148550411902787771),(1490,117110606168217),(1491,8781713157805590405283),(1492,139104060407995),(1493,94569476980901),(1495,140204444549313),(1496,1616822506151526422),(1497,96718677764131257345040425),(1498,1396185707433091110),(1500,927847088032825408),(1501,1035941175671111782),(1502,1135020367473262716),(1503,8855513644349823500479),(1504,2040020),(1507,195720318345284),(1508,11806479192865622122521),(1509,102265051635863),(1510,1080966173539803194),(1511,67103463608383188885553298),(1512,1058461374173405330),(1513,4612172461069388365874),(1514,72544035634020339384057906),(1515,1053963822665654466),(1516,4685954936511566110761),(1518,4686036004055584088123),(1519,14698455235),(1520,1630414673927848043),(1521,38387453497865138430525490),(1522,4686036005156035239995),(1523,16644964464),(1525,864788446912536744),(1526,1153061708514443471),(1527,1148544913472209071),(1528,7637866384454172639403),(1529,119860459299015),(1530,71939794188730202729169068),(1531,927843789497942074),(1534,38387453520383135225143337),(1535,138555176222744),(1537,121508518387863),(1538,9335124487216131555484),(1539,1445724207110955067),(1540,4686036004053637881881),(1541,9298154414233064259756),(1542,9372026958915654115383),(1543,1067477920552427668),(1544,130304745775252),(1545,1153060606519386260),(1546,121510733455532),(1547,9335137999664885350570),(1548,8781695141206715383966),(1549,959373385003188373),(1551,563010433741979690),(1552,2031785),(1553,15503868067),(1554,126452360855647),(1555,228706942173246),(1556,631425591512845717163849801911),(1559,2031816),(1560,837756402512601234),(1561,1148531167496429731),(1563,990912328102305951),(1565,14094456518576280952894),(1567,5152356033651507408378877432889470),(1568,14130777976444977340457),(1569,138554573144173),(1570,127008291594403),(1571,579423041886100376784526074018),(1573,102265185853589),(1575,120410684907682),(1577,1724948483452756038),(1578,112163139387540),(1581,927848187544453241),(1584,8191345281055881379998),(1585,113261375897721),(1586,1720419),(1587,1121501323059380382),(1589,77078171589916297077833886),(1592,1148554810150953182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475975,get4 s2475975 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475975 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210c43c8bd91035 0x16f20acc8771006 0x49c50842fb9326 0x15dc4d9436584c6) (w 0x2254451889d109e 0x1d1c38d87ab101e 0x310c26b86fd0df2 0xd94136827f140a)) (q (w 0x142c27f872d16d2 0xccc02788af0a0a 0x2de45d4831d066a 0xfc4004807d12ee) (w 0x98c0c5898e84ff 0x10f2199cb6700a6 0x23c0458333065e 0x101403e8b73083a))) (q (q (w 0x134a199c00904fe 0x98c2f7818b031e 0x23c1978b6700a6 0x1bf43a387aa866b) (w 0x2a2c621826d0e32 0x2da409782f704c6 0x12ac2f7801f1752 0x2b3c20e808b16e6)) (q (w 0x72441342f7880a 0x2d8417d880f112a 0x17bc097826304da 0x198c28382230bce) (w 0x124c57b82f716d2 0x1f420e833513f6 0x9fc5d4840516e6 0x1e6c199831d0012)))) (q (q (q (w 0xcd457b89fb05ee 0x1074045800900fa 0x7a097c27f080a 0x22c09784ff1846) (w 0x1014199841d16e6 0x28c414f401f84fe 0x106460a812f96ce 0x1f413f801f0766)) (q (w 0x65c13540098012 0x211c155881e803f 0x726606882280fb 0x9fe2a387d71475) (w 0x225c448807d1711 0xcce0c5813085ef 0xcd61eb83db09ed 0xd964d685791231))) (q (q (w 0xfc641082ab1091 0x10f644d82fb114d 0x30ba259c09d0c25 0x11744f845b18a12) (w 0x198e31a8a088bcf 0x2b3c3b28873001d 0x26f44a946fd8816 0x21244ad88208e43)) (q (w 0x2094155884c8e5b 0x1cb44d681c88ecb 0x10dc43747678c2e 0x2d3448e443790be) (w 0x184c2c4872c8eef 0x265ef80088f43 0x30523ebc50b1451 0x20fa41ac4571606))))) (q (q (q (q (w 0x1ffc42c881712e2 0x14542178873905a 0xa0c13348cb8d3a 0x206c0a684e484cf) (w 0x2466401887710f2 0x119a48eca131199 0x2566205800f018a 0x25be449899b1135)) (q (w 0x66a4bbc6510d21 0x25e6132826903b2 0x263e23383a916ce 0xa7a113c225044d) (w 0x167c29c499388fe 0x168459949f18722 0x29be0058abc9463 0x106a51dc9151475))) (q (q (w 0x1242542c405182a 0x119c60a80e70752 0x31c4708b0304ca 0x31c4c788e08923) (w 0x2af660a8420931f 0x23624b1c9630c29 0x12ac5f64ac3851a 0x2bc60a6821495c3)) (q (w 0x22a2579cc1512e9 0x15fc03e47658eca 0x2be630b86130392 0x2af6202808f1579) (w 0x1dbc459c4051165 0x244a592c8af1643 0x1c443aa491384e2 0x20dc46188229667)))) (q (q (q (w 0x2dae0458b489683 0x28ea5bdc5891091 0x117a123c751048e 0x24544bd846917c2) (w 0x1b0c01c4a3b8e1a 0x138c30a8b190602 0x242c39b8707125a 0x21e25c3c5f30e5e)) (q (w 0x153c0914b898862 0x41bf85230a52 0xe845c340018cda 0x21c43e585bd12f6) (w 0x1cc448a86f90b12 0x1a3c00041238be6 0x26044c640018d7e 0x4121c2410486))) (q (q (w 0x245401483f90d7a 0x24bc3e2466d8e1a 0xbcc4f6854b04da 0x19c03487c70fb2) (w 0xa4221866d117a 0x23ba336c2a10e1a 0x8041258a87060e 0x1abc35e82bd0497)) (q (w 0xa458c805507f2 0x1c340a3814d0296 0x1f02183c0f9078e 0xba418383f9843a) (w 0x52c2c489830cda 0x1be44a18147029a 0xc1e3b880f9078e 0xf1c21383090689)))))) (q (q (q (q (q (w 0x1140c08a9a8613 0x1af412180018002 0x19dc34786cd0612 0x1c3448a80291632) (w 0x1f62022c0f9078e 0x124c22180451476 0xc2412586bc808b 0x19dc35786cd057a)) (q (w 0x5340a5802900aa 0x15607c83c70e1a 0x101402282e907f2 0x52c49683070246) (w 0x16244848147029a 0x1be44a187390cc2 0x1cdc383899b0e62 0x17cc397890b0ee2))) (q (q (w 0xc2400086bc808b 0x15434786cd13da 0xa42c48b190cee 0x1c340a3814d0296) (w 0x63b880f9078e 0x1ab4110844116b5 0x1f1c17989ed04fa 0x19c02180690f82)) (q (w 0xa5c0008041007e 0x250c4cd80450bf2 0x1be4383890b0cc2 0x1cdc3978739029a) (w 0x17cc484892d0e62 0x28141a985890886 0xf143688b3e8003 0x23d41d081a701a6)))) (q (q (q (w 0x274c5c185bd1302 0x1c3448a87530df6 0x24b2014c6130ea2 0x144c2c48001154e) (w 0x12040d682268003 0x2fc4958ba911b2 0xa2c5b7891b018e 0xa5c150807d0f32)) (q (w 0x29dc157827a807f 0x184c30b858f0576 0x248c32b86ab0cce 0x260409b83a101a6) (w 0x24545c185bd12f6 0x1de43d487d10df2 0x225401f89248083 0x201c61289650082))) (q (q (w 0x156426b40018002 0x6b45d5403f864e 0xc744e280088083 0x22cc22087ee8087) (w 0xf7439886f90086 0x65028001085a 0xee2022c1e71715 0x63c02940558716)) (q (w 0x1a61d184d680cf 0x34e0a58595144d 0x19a423e82790bfd 0x3e624e849f117a) (w 0x99413180bf00cd 0x1b640fa406796ce 0x51e1f583b88247 0x2afa0a5c3bf09c5))))) (q (q (q (q (w 0x251461841a78016 0x2c920f3cb6b1692 0x11fc1dc42278012 0x157c1c583eb065e) (w 0x30542028b528487 0x89c2b08a430497 0x130a000c001115e 0x22e44ff427b982a)) (q (w 0x22e44c3427d9596 0xfe2ac803f052f 0xaf65b480c70de9 0x22f40fa810f0975) (w 0x2b2c2ad8296860f 0x2c8400088ac852f 0x3b425d43098012 0x15b2076c8bd03ea))) (q (q (w 0x26fc4b743a389a2 0x1f543c180290c26 0xefe449889b0b12 0xc1a1e2c4431572) (w 0x120420d43078db6 0x34c45e43c7880a 0xa5c3a28669137a 0x127424f8987007e)) (q (w 0x1e0c2498af310de 0x150c25f87d50f66 0x3b21eec0bf019a 0x1bcc36d80d30b26) (w 0x1d2433489bd1216 0xfc14b87450e7e 0xd4c437898708f6 0x12fc3ea87b30f06)))) (q (q (q (w 0x229c1ee80cd0a86 0x92c2898893101a 0xc242e185611486 0x445383c50002) (w 0xa8419b87a681db 0xa4c10e82fd104a 0x164c0fa42939072 0x242c37986db0976)) (q (w 0xa5c39f87490cd2 0x12fc4c3847b007e 0xfc125886e807f 0x2f744268293021a) (w 0x158452180cd0ed2 0x1e0c28983530b86 0x150c40688930faa 0x229c18485d70baa))) (q (q (w 0xfe00080ed1072 0x229c01f8769077d 0x1832000c0010886 0x15a42b388d91646) (w 0x618485d50002 0x256201fc10100a5 0x133c1c989f11462 0x3b61c58b68819b)) (q (w 0x40626783930e79 0x106a000c5b10001 0x26bc528410d880a 0xa4e26783930636) (w 0x27c400685a10dd9 0xaf4233429789a2 0xc2611987f2857b 0x1624309802918a5))))))) (q (q (q (q (q (q (w 0xa63b687c910b6 0x298a19bc49b10a9 0x2d221dfca430b42 0x24ac50080db14e6) (w 0x12044b98b910c12 0x61e0c38262878b 0x2a7a1eec1d904c9 0x74c2f143eb8216)) (q (w 0x62c09f84e087f3 0x3b62af80ec884f 0x14f2000c00110cd 0x21fa216c5e3158e) (w 0x21da220c87b00d6 0x10c4220447b8862 0x219c000896d08f6 0x11f639e827a88f7))) (q (q (w 0xdb2242c48516bd 0x14c4098449d83ee 0x364031846309a2 0xa7410581710112) (w 0x226557804f020a 0x183459183b51649 0x432289e10c12 0x291401f417188f6)) (q (w 0x8b4287403f817e 0x60b88001053b 0x4e459f86d30d05 0x11ee1c581cc82e3) (w 0x2e1224fc0c700b5 0x235c30644c3831e 0x2d22243c8c7090e 0x2c8c1da83ab15b6)))) (q (q (q (w 0x101430686090516 0x7142e444e18902 0x1c1c38f8583144e 0x14c6004810c838b) (w 0x15664188ac51085 0x1df22adc6891061 0x22bc2b4c0091166 0x92e12580528adb)) (q (w 0x2d4a2c9c04d1579 0x10142b68a430906 0x179c024456d915e 0x31c4a08b848baf) (w 0xe4c37e45e78bda 0x16743124657899e 0xb541d180588cdb 0x14c62ea85308d57))) (q (q (w 0x15a645785d50ad1 0x4ec2348b730ef9 0x10142b68731122a 0x1ab64578a790be6) (w 0x1abe35d800f1349 0x1ab4366c3c5115d 0x6ec14f45698ad2 0x23400483b5182a)) (q (w 0x10143be8b2516e6 0x1b4604c802a8d5b 0x15a645786ad0ad1 0x28ea2b6c56d1711) (w 0x1f0a356c4051352 0x318c00086390b56 0x15b435684ab095a 0x29e400085690c72))))) (q (q (q (q (w 0x42b48639078a 0x14c22b4c8af12ca 0x213448a868908d2 0x25d22b6c839114e) (w 0x15632b805503ce 0x1bd400484051169 0x226c1628c15154a 0x242ec859d00aa)) (q (w 0x15a444d85d50002 0x42b4889b13c6 0x62460a853080ab 0xcfc49e814503c6) (w 0x21f42ed850910be 0x16422a8b6a8313 0x164c12582930b82 0xa5c0c485130486))) (q (q (w 0x1542568621140e 0x1754004856d0e06 0x16742028893097e 0x15600085691136) (w 0x24540218a1d0d11 0x229c44984bf0df2 0x20320c4c569080a 0x62434d89710b62)) (q (w 0x213444982d9104a 0x189c2b48001140e 0x226c2ce80550cda 0x1562b488390002) (w 0x9c417d831d1649 0x15a44538839109a 0x2b84537405580aa 0x79e4b888248313)))) (q (q (q (w 0x281c125c5ab0c4d 0x15445742938092 0xb34165818880ab 0x402a86390ad2) (w 0x402a86390526 0x18c436640558ad2 0xaf202ac0550002 0x5ca066c391019a)) (q (w 0x109a0b9c319062e 0xe0c22f4293850e 0x134c1498c1500a6 0x3342c985ef02e6) (w 0xb5416b8a6f080a 0x42ec856900aa 0x33645785d50012 0x2c920b9c39108f9))) (q (q (w 0x25ec3a286fb0086 0x10e44984bf08d2 0xb5c53780cd15c1 0x15a4000805505aa) (w 0x229c021841a819b 0x122021c5691136 0x14f2024c001019a 0x16ac16a8a310bae)) (q (w 0x175450440cd832a 0x2d9c0c340cd819a 0x10c00483b50ae2 0x33416a88af080a) (w 0x402a8049140e 0xb5c0c440438ad2 0x126318862905aa 0x12450382d51449)))))) (q (q (q (q (q (w 0x42b480550086 0x2d240818c4a8087 0xea4233404992ea 0x3ec06b86ba80ab) (w 0x35e2068490819b 0x261207dc2d700ae 0xcfc0c3c97111ca 0x16ac165862a8313)) (q (w 0x79e0f388928527 0xaf632382f90c59 0xee1b6803b0ef9 0x1df2162cb8d1095) (w 0x10c28786470472 0xfd405388228473 0x2c0068b28814f 0x1544138884a8707))) (q (q (w 0xfd62fd85ff179a 0xf642b580090075 0x89a01dc5b3079e 0x318c08184670a56) (w 0x143c202803b177e 0x8e4314862503c2 0x22bc00080430a1a 0x89e614862c8077)) (q (w 0xc4a11cc4c7132d 0x16fa213c467151a 0x2aaa23ec05f00ba 0x231c4a24491942a) (w 0x2abc22f80b90716 0x1014240846118c2 0x143601d8509915e 0xea034c3a100d1)))) (q (q (q (w 0x14cc21343a193c2 0x14ac08244278bde 0xec1d0845f0716 0x119a01dc7290a1a) (w 0x17c009838d0192 0x143616d862c871b 0x1ec2289c2d90c59 0x286c307453180be)) (q (w 0x143403f8b4d0192 0xe843db8b248193 0x202201dc7290076 0x223c424882112e2) (w 0x14361ea83968743 0x14ce0f285831455 0x22b4caa110f9 0x1e44bb456d8cea))) (q (q (w 0x19e408f8183060a 0x7e4151825504a6 0x1e63d98783104a 0x10c287822d0ad9) (w 0x2e341518694860b 0x18b22b6c1f904e2 0x142418245938542 0xe7c1de8170860b)) (q (w 0x5fc48f85c70472 0x7a437d871f0e22 0x1d143a3843d04fe 0x229c5c682711456) (w 0x15144498577097e 0x9fe4f081719136 0x143c0b08305109a 0x110c02188a11072))))) (q (q (q (q (w 0xd04460443d8076 0x21f441289d103f2 0x1c6c2e383e10192 0x1c3c386869d137a) (w 0x118422f83770472 0x1f543d98783087a 0x226c2a288930aee 0xc1442681710b26)) (q (w 0x110c450850f02c2 0x4021803b1072 0x10c287822d0e52 0x1e416d89068193) (w 0x1bec351891f09ae 0x9c43a2873f0a66 0x22844538551171a 0x224c25f80431072))) (q (q (w 0x16cc5378517109a 0xec06480010b6a 0x2abc189846080f3 0x2ac353825a82e3) (w 0xa8c233856902f2 0x20941c988d103f2 0x180c10f886f084e 0x1e7c0b8848111b2)) (q (w 0x10c2878839090a 0x29bc4268893097e 0x32400085b50b66 0x2a32000c0790076) (w 0xc1646c84590aca 0x1a9c3f9869d11bd 0x5e405582510466 0xa8c1c5853f08c6)))) (q (q (q (w 0x2094082826d03f2 0x22410f88c7160a 0x21f437a8305027a 0x17b42058405081a) (w 0x143c41c80790002 0x601d884d0086 0x143c0b0884d04fe 0xec02188a11072)) (q (w 0x7e42b440798886 0x8e4387821f104a 0x117c630837710de 0x11f444984bf00f2) (w 0x143c44d85450192 0x10c00088a11072 0x10c14e87290076 0x117c60184668003))) (q (q (w 0x101424082e08077 0x2264a9887280f3 0x4064c5051451 0x1a8447a83a082c3) (w 0x94638187090e1a 0x203c4278189104d 0x2220c4c83b10c2 0x4ea044c69d137a)) (q (w 0x28140c480890e8a 0x23d43858b8c84ff 0x223c44a88470a96 0x94448c429d9066) (w 0xa7413f883110fe 0xb34081846706ee 0x11fc24186af05b6 0x584202804908d2)))))))) (q (q (q (q (q (q (q (w 0x15d42d585cf0012 0x18d43148ae10c4a 0x58600085070a0a 0x94642d858910c5) (w 0x1bdc2c489010f49 0x9fe2a585bd12aa 0x254a14ec2310001 0xa2166c83116fe)) (q (w 0x1c844214029866e 0xa741648be50ea6 0xa42a58589059a 0x42828161140a) (w 0x10bc43c429d8886 0x110c014829d059b 0x1a014c0010a0a 0x1be448a83ff15fa))) (q (q (w 0x1c1c191831f0ce2 0x1e9413f81f90e06 0x1ee43c488111052 0x218c111833f0fb6) (w 0x227c4ee8881107a 0x281428385050052 0x141456e81610002 0x30243f640078002)) (q (w 0xa61188237108e 0xa213fc42f10ed 0x225c44788950a96 0x58400080071066) (w 0xa65848802800f 0x5864b389bf1309 0x1f7a092c1250061 0x1f7a14ec7e3030e)))) (q (q (q (w 0x12fc21a833f02c2 0xc4e21a87dc85c3 0x10fc3f442e185c2 0x88c11d82e10647) (w 0xb8617180010a0e 0x2544b389c10429 0x205c3f282b5029a 0x20b442a82230476)) (q (w 0x141428382e10ffe 0x10d414e42e18002 0x1f7214ec33f097e 0x25c214ec29d0866) (w 0x206c3f48ac90d32 0x1f92171c8031086 0xa7441f833715ca 0xb9c111823705c6))) (q (q (w 0x417085070a0a 0x88c0b08826853b 0x21fc19f84bf101e 0x141414e883b10c2) (w 0x2cea0b0c0010a0e 0x5343fb8709012a 0x20a411b87a503f2 0xcfc44088110446)) (q (w 0x584431883d1102 0x44af85050a0e 0x1a741084161800e 0x1e5c15a81f90ea6) (w 0x3094111881f046e 0x5844198807112e 0x4283800712be 0x5861118000800f))))) (q (q (q (q (w 0x200440c81cb1081 0x1a6c4b8429d90da 0x202c41180a71096 0x2f540fc8814814f) (w 0x1a74215851485c3 0x15441708b8d0e8a 0x584118829d014e 0x29b40038001097e)) (q (w 0x29e53880010fae 0xa764d987011385 0x202c4118c411681 0x1e541af42e19132) (w 0x101420f808b0f3e 0x1e7c1af42e3800e 0x15cc0de81bb139e 0xb8c004832f0656))) (q (q (w 0xb8e0038511080a 0xb9e04e8577113d 0x274389806b05c1 0x5841718231187e) (w 0xcde0538001000e 0xd06019805b0939 0x9c23f808b0f2a 0x1e7c459841b083e)) (q (w 0x2ce437b435f880a 0x135c04a81f9029a 0x1b9c0378725097e 0x8dc4e7872b0d62) (w 0x150c2b981bd0376 0xc74004832f0656 0x1be202879f06be 0x18a43128531177d)))) (q (q (q (w 0x1bc11885f506bf 0x40038511066e 0x411a8161014e 0x212c263818680df) (w 0x22644058b371046 0x2462053c83710f6 0x21a2044c9bd0112 0x66603781878332)) (q (w 0x2744898231108d 0x664419880705c6 0x22442a888970002 0x8d40378895000e) (w 0x15d463841998002 0x201c11888471226 0x20cc11a88910aa2 0x225400380010332))) (q (q (w 0x23640ce400780de 0x2ff2037c63b14fa 0x1ff42d78a130936 0x6664288843102a) (w 0xd0a171c42b1031 0x25c434f87071276 0x206a171c2e3029a 0xb8e17188810d96)) (q (w 0x15fc4f684bf14e9 0xb8c40880290ff2 0x1b2c41540298332 0xa441e87fb1026) (w 0x1c2fa84848053 0x151452341998002 0xcde2a289b285c7 0xb86452809d05c1)))))) (q (q (q (q (q (w 0x58417082310051 0x4003806f0332 0xa600087d7030e 0x1214118822306bd) (w 0x4014862f00de 0x14342334001800e 0xa603f8013081a 0x36400488c71575)) (q (w 0x120420e89750836 0x60038001080a 0x19845e440078bee 0x7e44c4406f8e96) (w 0x18b20b0c69901b3 0x8c56441878a62 0x18bc2fb41998d12 0xd0e31d85f685c3))) (q (q (w 0x13921afc49b145d 0x1f3a0a8c58d02a2 0xc445a743a1837a 0xffe0308bf08623) (w 0x2472149c6390525 0x134452944278482 0x10f626689a68857 0xb9a22cc40916c5)) (q (w 0x16d435542e789be 0xefe02683be88c7 0x2ab2242c4fb12d1 0x106455d449d898e) (w 0x4be028812e89cb 0x304a1c1c00f0705 0xb41a0450980a2 0xb2630882c88683)))) (q (q (q (w 0x14a286c6110ecd 0xda420d403f807e 0x9660fc825886d3 0x1662173c5c305cd) (w 0x184461d450f87ee 0xda620283688ad3 0x19c2123c547048d 0xec40fb457f8e22)) (q (w 0x6d60da85e28b27 0x2c007800d0dd1 0x205c39a87fe8b33 0x92e31a824a8b5f) (w 0x1c62f280710bbd 0x21fa2d8c0bd01d1 0xb6412541898312 0x1ff446988148b7b))) (q (q (w 0x173e5e088ae8b83 0xe8a2ebca3b0ea1 0x185c30982a10aea 0x133c1c985408bb3) (w 0x118e2da819508c6 0x2ee22edc39312b1 0x3ea315c2d505ae 0x3ee02e84ad0bb6)) (q (w 0x12a33ac0c5003e 0x19d2025c463018e 0x2b0c305446385ae 0x7942e446958c12) (w 0x1a9e4db8ad88d43 0x15dc1f289d911ed 0x17244f782f28d57 0x12b416b862885e7))))) (q (q (q (q (w 0x18d457087bf0d5b 0xbc2358c7f10cc6 0x66a0f2c2a703ca 0x19d45dc419b9606) (w 0x12da365c04b01de 0x1b3654e8b1713f2 0x12c07786751775 0x1a6634c82148ceb)) (q (w 0x287c4bc82070101 0x20fa369c98f018e 0xe2c5b346d98d56 0x2ea42b1803e8db7) (w 0x15c5c7403f91b2 0xfc26183c300b2 0x6e45c2403f8516 0x2cd20dcc0410286))) (q (q (w 0x202261c5a1032a 0x119a042c0850136 0x31c2f685e70db6 0x9a40768b668137) (w 0x2cd42cf800d018a 0x3b626881970986 0xa72261c1fd0ca1 0x2274413880f0aee)) (q (w 0x88c40d45e7909e 0x2b84356890e8db7 0x119237ac6630c6a 0x1a5237ec391189e) (w 0x15144114487890e 0x4b410d46959042 0x119c5eb8460825b 0xdc41d681f68e03)))) (q (q (q (w 0x1f430b43ad86e6 0x2e5c40b407d8f42 0x94642c82510ffe 0x1ed21eec3dd04d1) (w 0x1342b947099382 0x17d41ba470b809e 0x179e2f388a28e1f 0x176e02e805f0bb5)) (q (w 0x1c4e3f6806b0fe1 0x17da220c44110ed 0x10d43df45118a22 0x1ca648785990e43) (w 0x1c0a397c54b07e1 0x131c29247379476 0x1c4e38987f48e73 0x5c25f85510539))) (q (q (w 0x2c5dd8bbd034e 0x23a431586cd001e 0x13ca39ec2d705aa 0x13ba1ecc4f107b2) (w 0xdba3b3c4f303be 0x311c019802d074a 0x17da1b7c8e108be 0xc54019477d8c86)) (q (w 0xc401984f28f13 0x148c59986148f2f 0x1e662bc85450982 0x1d9c49988f309e1) (w 0x238402a863e8f43 0x15e442d4055818e 0x66c135463f90ba 0x11741c382668337))))))) (q (q (q (q (q (q (w 0xe1e4eb861284cf 0x13ba3d2c05d0335 0x7da1a6c5b7069a 0x288c4fa43af875e) (w 0x1ec616a8bee8f4f 0x16e402c83490f19 0x117c06e838c8f6f 0x2ec44c240dd88ce)) (q (w 0xe3619f814d012a 0x223dcc4350b31 0x243a3e0c41f0ad6 0x20fa3e1c7bf0866) (w 0x22438e8a170b5e 0x45417945af8922 0x1fb4403884703d6 0xbce24885470b5e))) (q (q (w 0x210a053c0a71121 0xbca2d7c8470db2 0x12442a385af04e2 0x29e5258a8b014e) (w 0x2d82179c9b70f0d 0x11741dc831d05f6 0x9ac2b5826d16ce 0x29c545883504c6)) (q (w 0x106a053c3ef097a 0xeb4004836d075e 0x1014013856b014e 0x18a404f823506a2) (w 0x76c17984e10462 0x1742ba81e103be 0x1f0204fc4050bde 0x29e2fb8405152e)))) (q (q (q (w 0x216204fc237013d 0xa0460a41db887e 0x29c1b482070412 0x189c16a88ed0ad6) (w 0x2dd4004409f813e 0x6260c48894814f 0x211c4198bc9103d 0x1d2c04486610fda)) (q (w 0x232c3a240898e8a 0x29c08684690276 0xf142838a050312 0x75403884050bde) (w 0x28242de85ab0496 0x1c6118809f05da 0x23c431384ad05b9 0x69c0fc838c813f))) (q (q (w 0x166448784b717ee 0x4ea0efcbbb0f7e 0x1d7c02484690112 0x6240ef84ad0c52) (w 0xf141768405140a 0x8c4038809f0aea 0x1ee435840498e82 0x1c402486ad0dea)) (q (w 0x1ca2024c2ed0b86 0x12b4394408985b6 0x1c402480890c52 0x1cf2024c23705da) (w 0x10d437485f70a16 0x15dc11887bf09c2 0x3c005800d002e 0x1bac63382371776))))) (q (q (q (q (w 0x3c005800d121e 0x16fc3128627095a 0x1a024c0710092 0x1ffa003c0490956) (w 0x1c642e8817053a 0x21e2044c8bb0a39 0x1c20c4c9190e6e 0x255c44840718112)) (q (w 0x16bc42441df940a 0x1c40c441e19096 0x78450285e7140a 0x77c44a40719886) (w 0x8dc013879300e2 0x6fc099812909a6 0x1e42b584050232 0x97c13085ef046a))) (q (q (w 0x11a460a800705a6 0xf3c1ea845f08ce 0x18a431288f30aea 0x17c03084ab15c2) (w 0x1e11884050092 0x106c57b8b750a81 0x7542168561182a 0x8c4202809f03b2)) (q (w 0xbb42ce862715c2 0x1c82024c223000e 0x198c37a8599046e 0x12b41768ae10092) (w 0x1444024c00712be 0xe840dd867a80e3 0x7dc29e835106da 0x305423f84550e9e)))) (q (q (q (w 0x10741968c1a80f3 0xb740ec80790836 0x17dc00084ad0c46 0x124118853100e2) (w 0x1014003879f11da 0x12dc0e5801680e3 0x2c0d3800f17ee 0x16d45de8bb91776)) (q (w 0x18a431380ef095a 0x1e45b2807080f3 0x12400384050f3e 0xbc2038c8ed0462) (w 0x5c0f5814d0d32 0x2c0d38115012a 0x1b343df890f1776 0x1e615084ab0c56))) (q (q (w 0x27e2ba85b30e79 0x1ab404f80790c49 0xa7400b40798096 0x2ef400581a70706) (w 0x1b2c33a85750d9a 0x8dc03c862701de 0x8c42f78795097a 0x12c24386ad0092)) (q (w 0x1c20280710f3e 0x1f8a003c2350446 0x1bc5c6401795c6 0x28142f388948093) (w 0x5845e4406f9886 0x1fc4411887b106e 0x20c421987e080e3 0x205c21a881a80f3)))))) (q (q (q (q (q (w 0x3be2a88070813f 0x12408cc4331035 0x1cd411a87dc8093 0x9c402487ed0fbe) (w 0x232403880ef00f2 0x18d43178231002e 0x21c20f4049800e 0x12611b8048810f)) (q (w 0x216a077c4330fc5 0x16a0c4c879086a 0x3ea04dc4ab0136 0x38420e40fb80be) (w 0x127a06fc11701be 0xe440b98467099e 0x25ea070c4ab0b66 0x1be448a871908d2))) (q (q (w 0xaa40fd802a82e7 0x85424e84e703fa 0x5cc34d87030426 0x22644058095029a) (w 0x1dfc3f8882310f6 0x310c50288910fa6 0x5cc38d89b28057 0x69e3fc88210aee)) (q (w 0x1fbc0dfc43310f1 0x76614e857703ab 0x77e3ee84331005 0x1bec48f41d983b2) (w 0x69c50281d883c3 0x173413b8a5a834f 0xacc0f287330222 0x7ac0b986b50e36)))) (q (q (q (w 0x223c40f8807022a 0x69c3bc87a90fda 0x101411a85ef0056 0x10cc43d402b9886) (w 0x10cc43b41a78fe2 0x8dc01541d98fda 0x1e5404d87c28057 0x3ec02582370bde)) (q (w 0x18d401584050f3e 0x1c31780490462 0x26e20280e08057 0x17bc2e081730e05) (w 0x211c4248551046a 0x1b2c04d862a81c3 0xac42580e10f3e 0x18d43178231080a))) (q (q (w 0x2ef2015c049000e 0x12c3cf80fb0136 0x8f436a40e1880a 0x18d4118887f00de) (w 0x18bc024802b01c2 0x12b40074007800e 0x88c003400f8956 0xae58f83ac800f)) (q (w 0x212a024c5a311e1 0x61a037c8a300e2 0x5840d240718b6e 0xa1c0d6826881c3) (w 0x2d1c37340fb853e 0x308c2f7808b0996 0x8dc202841f000e 0x15ac004876682c3))))) (q (q (q (q (w 0x5ce23f848116ee 0x1874265803109e9 0x15aa018c5f70ece 0x162fa8009000a) (w 0x2bd40b98b790061 0x308c57b84ab095a 0x5840028405000e 0x132c1a689588063)) (q (w 0x1401887b113f6 0x58457b8007080a 0x262a002c0071416 0x12ac2568af502e6) (w 0x5840028af7000e 0x27ec26585ee800b 0x5840038405000a 0x236a002c0071416))) (q (q (w 0x14018c007080a 0x1c040278bca800b 0x106a0b0c03b072e 0x31c41a817394e6) (w 0x188430e8c190f6e 0x13fc2fb84ab095a 0x10140038c23000a 0xd241b541e58062)) (q (w 0x106c23f834103ee 0xcc1d64209880a 0xce104832b005a 0x20202ac40500aa) (w 0x31c05083710832 0xdbc02d823d02de 0x268432e878d02be 0x15402f85b70696)))) (q (q (q (w 0x308c01881e50f62 0x1c27f82ed080a 0x2d941ba4031800a 0x101420d847f03ee) (w 0x20411b8a1e80ab 0x7965c0884e82df 0x107422b822302dd 0x101427f805509ca)) (q (w 0x5bc611805882df 0x187460c80550656 0xbb401884ab095a 0x1c20284ff0bee) (w 0x308c019416f800a 0x1fd2019c40509fe 0x21fc407883b01c2 0x8d40f28b81104e))) (q (q (w 0x13d41b080a900de 0x2fbc25e82a11266 0x37c2f785b9052a 0x11a401980c30016) (w 0x13943808161083a 0x8c402a831d0656 0x17dc31782ed0062 0x14003840509fe)) (q (w 0x85c316403382de 0xcc2db80711342 0x1427f823102de 0x101446d8031000e) (w 0x1e6178005800e 0xc644d854b114d 0xf12019c08b01f5 0xb2c32340558c62))))))))) (q (q (q (q (q (q (q (q (w 0x16e45f780df8c4a 0x132c266805681c3 0x796061870082df 0x340c888e904c5) (w 0x64631c8628801b 0x16ac2d480c50d99 0x826106865d1606 0x4ea0c8c2c30321)) (q (w 0xb4c104421388d2 0x364184880c8413 0x1782125c82503ce 0xa620d5c53d0356) (w 0x23ec04d42818c66 0x2a4204dc5b30722 0x16c29e808b1686 0x1014030839101ba))) (q (q (w 0xcac1e340dd954a 0xa6619783c6852b 0xb2e5bc800d00b1 0xa5414c8397039a) (w 0x15ac25684ab000e 0xbce1978a84852b 0x1c30781cd051a 0x75c1334295852a)) (q (w 0xd2426584f70636 0x24a2133c4050656 0xa0c16542fb880a 0x191c13382fb072e) (w 0x12ac00380050c4e 0x99e14a82d5095a 0x189a165c9e50219 0x1414a82d50c8e)))) (q (q (q (w 0x1441798006852b 0x164195810c85e7 0x12ac2568283001a 0x101417989cb000e) (w 0x162086c29504ce 0x2c1a133c4cb099a 0x3c62d4295800a 0x12b4255810d001f)) (q (w 0x2c8c608410d86d2 0x1459242f3820a 0x24542fd897c85f7 0x17cc39883098df2) (w 0x310c23482fb063a 0x191a086c10d0902 0xc6e16c8627043a 0xc264b28c430611))) (q (q (w 0x183414c81bd0add 0x3214cc4810c12 0x4a43bb800d96ce 0x1fe03f80590bde) (w 0x1fc23284690611 0xc74195832f13b6 0x12ac20285b905f6 0x43430e8299095a)) (q (w 0x12b4255800f000e 0x1c443a38980801f 0xddc132852704da 0x25245bc80c702f2) (w 0x2e04453407f8982 0x15ba086c4690902 0xa52094c10505e6 0x130417d831d021a))))) (q (q (q (q (w 0x14007889b1142 0xb5c0628b02801f 0xa6637d82ca821b 0x142028481094d) (w 0xe5c1ea89fc8597 0xcac002840508be 0x1dea184c007065e 0x3ec14f80c7027e)) (q (w 0xb2c1848c150832 0x1c17d832b065e 0x11a45c0432d801e 0xc7416588a70612) (w 0x319419688a105f6 0xb2e0078005080a 0xc261e883150e01 0x189218ac4e5152d))) (q (q (w 0x1aea15ec005057a 0x1c040b0821b0206 0x3842db84cb09d6 0xcb60028227080a) (w 0x4a627284810251 0x1d7c16e82f90c49 0xb7622f841309d2 0x1c44d0822d02bd)) (q (w 0x1c5e786bb0022 0x17ba17cc40508ce 0x119c17c80c302de 0x5ac0af42f9880a) (w 0x1c44d0837305ea 0x280c61183090c5a 0xbe41d2845b09d2 0x139420282dd0906)))) (q (q (q (w 0x4a4070856b0012 0x1c60028007065e 0x17bc22f84830659 0x1014038822709d2) (w 0x1c1978129000a 0x11f40148bce80e3 0x4a420282bd09d2 0xbec0388007065e)) (q (w 0x18b2007c2cb001e 0xa600285b501be 0x1c602f8391179d 0x37e04d84630015) (w 0x3042043c0870edd 0x26c03840e18742 0x12c06f4071880a 0x10143cf80588137))) (q (q (w 0x3c00382fb0656 0x37c30d8a0681bf 0x1c17d832b000a 0x231a06fc4ad0956) (w 0x2c8c22c806d0b62 0x22c2408281020a 0x11540708a6280db 0x6ec4e74129982a)) (q (w 0x14c531816b837a 0x287c040845d017a 0x1b418d812908b2 0x37c045800b0b6a) (w 0x1420284ab095a 0x1c17d832f001e 0x4143cf8062817b 0x1182031c4050902)))))) (q (q (q (q (q (w 0x6ec3bb820b0832 0x1643768573037a 0x101402e804b0b6a 0xcac197806300e2) (w 0x29ba031c00f000e 0x3c19580710c36 0x2f40318005000e 0x3c2028bd105f6)) (q (w 0x18e00382fb0656 0x1014240817100d9 0x5ac2b9406d8022 0x2f4036802880e3) (w 0xbec1978063001e 0x37460a4029800e 0x37600588c50b66 0x37406180850edd))) (q (q (w 0x1b404d80710052 0xbec19780bd00c6 0x3c0038005080a 0xb640ab81e2801f) (w 0x18e16a88348053 0x1b62d184fb09e9 0x16400689db1315 0x12b4003832f0656)) (q (w 0xd9c4d840718956 0x242f080ff0f22 0x6140708c550052 0x120c60a81ed027e) (w 0x16400684e500e2 0x12ac00780050b56 0xbec197832b095a 0x12ac0028c6b000e)))) (q (q (q (w 0x10140434009895a 0x10a006c009000a 0x6c42f0402989f6 0x57427a81e306ba) (w 0x1c2d582d90d4e 0x10e0078c1503da 0x1c653c89210275 0x20944bd81f90989)) (q (w 0x1c444d8839114e 0x1e1c4db806d028a 0x2042f0809306ba 0x18c02181ed01c2) (w 0x2dcc2348c1508ae 0x2c2d58029080a 0x1c00684ab095a 0x22c002800f00aa))) (q (q (w 0x2de44c540438012 0x14021876e80c7 0x38431c85de8087 0x18c60a804303da) (w 0x16ac00689db0116 0x12ac25680090016 0x14003800f0052 0x2e0f286ae8013)) (q (w 0x3a006c6390c49 0x7c42b840438322 0x280c1f4896b0bba 0x2a2031c63909d2) (w 0x45c11f802d005e 0x4340a0813f018e 0x14104829f01f6 0xd9c2f0402d801e))))) (q (q (q (q (w 0x1abc05480e103da 0x11fc60a8483022e 0x101419581610832 0xbc3af862c805f) (w 0x140078029080a 0xbec1958419005a 0x120c60a847f000e 0xb40c38009052a)) (q (w 0x1c17d832b0832 0xa542418c1508fe 0x92c426402f8012 0x249c28a85f31072) (w 0x114c10987450d3a 0x15401785a30466 0x10640168005001e 0x11fc00382fb0656))) (q (q (w 0x2414a8483182a 0x1aba017c0050ede 0x18b42f0875f07d2 0x3c00384050a26) (w 0xec619812c80db 0x168c27485a909a6 0x17bc07081b300da 0xcac20c802d005e)) (q (w 0x120c60a847f05f6 0x3c0148405052a 0xb60048005000e 0x2c066843905f9) (w 0x120c60a81f112d6 0xa44031845f08ce 0xbec195832f0086 0x2401682930c72)))) (q (q (q (w 0x1c00284050052 0xac2004c00f00aa 0x11541df400b9486 0x240078295182a) (w 0x12b4255800518d6 0x295c26487a0805b 0x12a2017c05d00c2 0x1184004804b00ba)) (q (w 0x273a01dc405005a 0x245426d8133136a 0x10e2f987310df2 0x21f442683ed0495) (w 0xc7422980431072 0x20405088b30466 0x12f422d80590116 0x2c08083bf052e))) (q (q (w 0x11a42418c151486 0xa4c289802f0076 0x154202805d0096 0xa400482430b3a) (w 0xb40028007001e 0xbe6318a6e8017 0xbc1f483910355 0x167460a84831486)) (q (w 0x3c014800b052a 0x160048005000e 0x22c04081070c59 0x10140028057128a) (w 0x40401680070486 0x16742418a43154a 0xa5460a800f0012 0x9c43dd40058b9e))))))) (q (q (q (q (q (q (w 0x13340aa83d8800f 0x7a42a485c88013 0x3e0688a548017 0x1c02006c5a30019) (w 0x8945084029818a 0x2ecc0118600805b 0x16e4312402384e2 0x10e16986288077)) (q (w 0x12e2b087810bbd 0x270a02ac4330fed 0x2202031c14d0d0a 0x14258406d8882) (w 0x2160848071895e 0xada043c32f0845 0x11ac43840938742 0x106a04dc0b51116))) (q (q (w 0x2f1c18e84310106 0x154c2aa40a18df6 0xd94175864a8153 0x205c34a849707ca) (w 0xaac0e483f1103a 0xf942a285c6817b 0x138c4488859111e 0x1d4c3aa89bd0e3e)) (q (w 0x2f424b88448187 0x27406186130c2a 0x9c430040bd940a 0x3362138a648187) (w 0x37640e82ab1089 0x37e53282190429 0x3fe466842714b1 0x2c4a086c2a104c6)))) (q (q (q (w 0x45e13482630206 0x169a094c5430bf9 0x132c393412d861e 0x1faa0a0c5ef1846) (w 0x57643a81578866 0x1392096c4cb0259 0x4b446d879b188e 0x107420d8c450116)) (q (w 0x8dc27c815d080a 0x13bc2e98372825b 0x2f04237812c82c3 0x2d2c11b88c908d2) (w 0x2de2096c4f9141e 0x17bc5208b6b15ee 0x8d4096416b880a 0x5c63c5887e825b))) (q (q (w 0x3062096c2230259 0x13340b7826700b6 0x10ac3c48a5082df 0x222a0b1c1630b36) (w 0x20b20c2c8ab092e 0x61e21f883f0332 0x1f840c8c4971329 0x4b40c387e30fd6)) (q (w 0x15620c3c231046e 0x24dc3f4861101fe 0x1cfc3a5890b0cc2 0x4ea0d5c61101fe) (w 0x6ac096823111b6 0x8dc1188187080a 0x2daa09dc2231782 0x5bc04581b91326))))) (q (q (q (q (w 0x1854249857513f6 0x5be26584050c2e 0x50406b883500fd 0xa84155872f07e2) (w 0x132461185f902de 0x264a03fc4050bde 0x1c940b5808b0372 0x10142f784cb1846)) (q (w 0x5060dc89ce81af 0x9b40a0897b1635 0x1fc3a889150bfe 0x10142f78c2301ae) (w 0x35e2a58b9480ff 0x2c6c52080650e4e 0x10cc3f740658996 0x1fc03285ee82d7))) (q (q (w 0x8d41118bc10276 0x101c27c8231025a 0x4ec03f80650f2e 0x4b411182351782) (w 0x622032c4f90462 0x5be3a8891512f6 0x5be0b78b9315bd 0x27c0b7843f10ad)) (q (w 0x1f7c06b87ee813f 0x236c04f87e30fd6 0xa24065409f8812 0x4ac1728a3504d6) (w 0x45c136838681af 0x17c1a784ef0aea 0x2bbc07b812b01ae 0x133400a86110bde)))) (q (q (q (w 0x8dc04f806507ce 0x8d45e0813b00fe 0x13e4118812d0446 0x242c4ad801680cb) (w 0x1e1c3b1407f8e7e 0x15d426483a30f2a 0x184c3da872d0542 0x58c0ea409f8c2e)) (q (w 0xd24092820b011e 0x35e58d84f102c2 0xecc092c04d091d 0x50420f841d0eea) (w 0x35c008808b0812 0x2d9411b823509f2 0x3fc06f40d79262 0x166c278814501ae))) (q (q (w 0x1d4c34e81d50992 0x17fc4bd826d013e 0x4b427c823100fe 0x17e45e08065046e) (w 0x1f7a032c6110446 0x8dc032807f8232 0xa1c36940658446 0x1324265872b0282)) (q (w 0x66441885ef1846 0x126c42188750fd2 0x8d41118aef092e 0x2f040328611046e) (w 0x1fda032c12d0462 0x8dc27c8433141e 0x282c440409f80ca 0x2072032c065013e)))))) (q (q (q (q (q (w 0x126c24a8829000a 0xdec2c58522813f 0x89420c848c81af 0x297208cc3b30416) (w 0x8dc3df412d980e 0xbe017890f0866 0x2ed209dc8c70c1d 0x297c1d64141829a)) (q (w 0x58e31e801682c3 0x58a0b7c28f16dd 0xa2c0b74163846e 0x16402b802e82df) (w 0xb94132405780b6 0x1dd202cc0cb07ba 0x14c01680e5024e 0xedc46781b11432))) (q (q (w 0x16e145860b0c1a 0x1422072c04d0f09 0x2a640298a9500f6 0x18341db801101ca) (w 0x173a0c3c28b0c16 0x61c02d81898902 0x1dd202dc28b0c1a 0x49c0d680e50122)) (q (w 0xcfc128402d805a 0x1aaa048c0bd02b2 0x229444088630a8a 0xdb417b8b610122) (w 0x58c18b84cb03ee 0x105c02c85ef00be 0x82c08c80570446 0x63c0d6818b004e)))) (q (q (q (w 0x286424582350912 0x11a40c488cf005a 0x18bc31e82370516 0xaa016c05b0c76) (w 0x17bc5bb806104ce 0x31420283c705ca 0x5bc01382230bea 0x6c411a8b6f04d2)) (q (w 0x8dc1458051009a 0x16c31d862f0c7a 0x16ea026c02d1752 0x16620d841d076a) (w 0x2dc45ac8b550845 0x17b4203840509e2 0x28c030859300b2 0x2d942fa811705ca))) (q (q (w 0x2dbc13481030446 0x18ec317863d0516 0x16c026802d1752 0x1dd404788c680b3) (w 0xa2c0eb812b147e 0x158c0478b9c8123 0x22412840a3918e 0x281417b809d02b2)) (q (w 0x17d411180f7163a 0x106c11a85ed080e 0x8dc051856f076a 0x150c31d862f0c7a) (w 0x22602d81631752 0xec411a80270e1d 0x28e02d8237076a 0x15bc04781970ee9))))) (q (q (q (q (w 0x24404480a300a6 0x16c31d828b00b2 0x2f04026802d1752 0x20141fe844a805b) (w 0x26643a886a905c6 0x13421987f0809b 0x1841ca853d02d6 0x2ac060846905ca)) (q (w 0x6b407d841d022e 0x8d411180510376 0x102404589cf0eea 0x223421d80130022) (w 0x1ec0978774809b 0xb4008828b1236 0x2dac01f89da80b3 0x10140c488e116f2))) (q (q (w 0x16c317863d0b9e 0xfe01680130022 0x164150804d00a9 0x18f411b828b02c6) (w 0x18bc01f802d0c76 0xb8c401404d80b6 0x1e1c264823510f2 0x21dc02c82a10876)) (q (w 0x13443d88431102 0x18ec317863d046e 0xb92026c02d00b6 0x304015808980c2) (w 0x14420f80330662 0x1dd41118b650bea 0x1645e084090116 0x44009804d09be)))) (q (q (q (w 0x18f4317863b005a 0x18a2009c28b00b6 0xae298862707b6 0xb61f2846f0cb5) (w 0xce30981d10c2d 0x2112026c6970e7d 0x2f4a02cc851000a 0x7e440d405b87ee)) (q (w 0x8a452f40919062 0x26c1c389468147 0x207c06c87ec817b 0x2c52072c833108e) (w 0x12d41a340f78992 0x27cc5d183d3066a 0x46626485a50c72 0x13ba05cc0b908c9))) (q (q (w 0x15e445041278a56 0x10342058056825f 0x5ae160802e82c7 0x49a0b7c2c104c5) (w 0x49e26483ab17e6 0x61e3fb85790fdd 0x11bc0c4cb0b1465 0x6ae0cb82688333)) (q (w 0xba0d8c49713a9 0x308a0d9c2d705aa 0x40c17241b9881e 0x22020ddc26904c6) (w 0x107a0e4c7f70866 0x81c20e81d18766 0xba0eac5ed16ce 0x18943138a090216)))))))) (q (q (q (q (q (q (w 0x15041d5839483af 0xf5429f41e38a76 0xb7a0f2c5ed0a76 0x219a0f4c2910512) (w 0x7b639f890b0c2a 0x6143a980a10179 0x22ac45388950c2a 0x7a411181ed0bfa)) (q (w 0xa8413683a1186e 0x1852050c5750a86 0x88c45588a71246 0x30dc04780b4817b) (w 0xa844b1846901d2 0x3f408185750a86 0x22a44908b8c816b 0x2f405a88510446))) (q (q (w 0xa842a18575058e 0xb4405a883c830b 0xa842ba80bd030a 0x30dc047809a816b) (w 0x3f4081846901d2 0x15d42a182a112c6 0x167c017855f0142 0x1574521852b0b42)) (q (w 0x9a2047c59d0b36 0x290c2af852b0142 0x16742cf802f0206 0x15742d0852d0b36) (w 0x8b450688108137 0x26c16f883d03f2 0x23c44b8829097e 0x28405a85750542)))) (q (q (q (w 0x16842cf802f0abe 0x166c2ae8a430a56 0x1a7c0a0408f8b3a 0x8b440789c30e0e) (w 0x22ac13482df1076 0x23c44a84bf104e 0xbc08180a1016a 0x167c2cd852b0b3a)) (q (w 0x15742ba85a10a5a 0x222047c55f1486 0x52c2e3408980be 0x1684017409b8b02) (w 0xf6c03840a18b3e 0x2d6314862708fa 0x2bea01ac03506d9 0x2f615289a31502))) (q (q (w 0x3a6313810b0c49 0xd0a040c08100ad 0xc8c42a40c98192 0x32620880c881fb) (w 0x21920a0c3131005 0x20bc25f81f9071a 0x214c40088190fce 0x3241a185050a0e)) (q (w 0x32631d81530026 0x13e43f6850503b5 0x88c11b80c90686 0x293c1eb843c8193) (w 0x27cc08580710056 0x52e2648b310b5a 0xba06ac37b01a9 0x1fda0c2c5b30b6a))))) (q (q (q (q (w 0x6bc1f541db8e26 0xb5c01741e983e2 0xee31489350076 0xfe1e3803f0629) (w 0x7b60278a1b0209 0x206a01fc03f0b9d 0x10cc0ed409f813e 0x7c621987ec83b7)) (q (w 0x2b4a0fbc2371511 0x11c47e84990806 0x1b1c34686730c92 0x122c54c42098d82) (w 0x286430442138c1a 0x866109828d11ae 0x24f2112c9c111b9 0x1a744de82150da2))) (q (q (w 0x194c3a981fb03fa 0x6c2113c4bf0ed6 0x1444341b188de 0x6340f283948453) (w 0x122450c8565151a 0x8a4576418d880e 0x6ac45b41e5892a 0x210a114c00507ba)) (q (w 0x8b6251881b0556 0x8fe3c3879500ad 0x20c440181cb1085 0x72e40d887f10ee) (w 0x21ea121c2a30e75 0x10cc3f2424b8396 0x26444d9883e84a3 0x1fe453d881684cf)))) (q (q (q (w 0xa3611b87f08503 0x32a147c237034d 0x1ec02b40118022 0x32e204805680f7) (w 0x15a063c0c700ad 0x2ec02b40c18182 0x15e04580568177 0x58a045c4070195)) (q (w 0x16b44dd40cb860a 0x32e065818c8523 0x35a0c6c0c10f49 0x7e456a40d7898e) (w 0x33610680cc8527 0x26a14ac4bf0539 0x184457c409b897e 0x92e174824a852f))) (q (q (w 0x27d214ec08b0bdd 0x34400786730152 0x1e2054c1eb0e66 0x24c5af4079846e) (w 0x1e7c02b40938426 0x84e2a587ee81a3 0x10cc158c54b10f1 0xac621882b0856f)) (q (w 0x18d401d83cd03ad 0xb1e5be85fe857b 0xc415b82370425 0x2f4a109c5f90562) (w 0x11bc1fe81990a42 0xade3a68b508563 0x29aa165ca690851 0x34c11342d387fa)))))) (q (q (q (q (q (w 0xa4c3f14227829a 0xa5c42842dd846e 0x119432b80c6852f 0x19c1c5855f08fe) (w 0x1ed430b85d90542 0x20fa033c40500fa 0x2bc203ec32f13d6 0x1f8c3fe810d012a)) (q (w 0x14c11b82350316 0x2dea086c20d16ce 0xed41d3807d16d2 0x2fc114826480fb) (w 0x214403e8b67021a 0x1f61068405000a 0x15c03e82dd1055 0x10d441f832b083a))) (q (q (w 0x101400288510fc6 0x10145b989bd0d3a 0x241203ec8470b9e 0x17fc136820b0266) (w 0x17440338751122a 0x1064240884f0936 0x173c18e807d08d2 0x834423800510a2)) (q (w 0x22cc077407d8df6 0xa5a03ec5cf00fa 0x1442885cf00ce 0x1d4c03e884280cf) (w 0x2052033c20d00ce 0x173a033c0670446 0x129433b407d93be 0x126c02c410d8942)))) (q (q (q (w 0x2ac2274059892a 0x8a606288e28317 0x118423283d3005d 0x218a114c22907ba) (w 0xb9c44b84ff03ee 0xa5e00281f7914a 0x225445185771139 0x21dc11081f085bb)) (q (w 0x9e415941f189fe 0x27d43998a5b0226 0x1ea43bc884703d6 0x7c440f8231100e) (w 0x1c7c3308b83026e 0x1d143a3874b0df6 0x201c0028883040a 0x142c2bb857d112e))) (q (q (w 0x310c27f82dd013a 0x59c1ef803483e3 0x8c442489f503d6 0x20840a684e70672) (w 0x279c5028b81063a 0x1d1c38f89bd0d0e 0x1444282050e8a 0x13fc447850b1012)) (q (w 0x2740f8889f0446 0xd662184ff05ba 0xf7c32c84990975 0xc041a2836d0d9e) (w 0x10cc49e831d0672 0x1bec4de86f309ae 0x17ec08a87450e92 0x1f4c3d783531096))))) (q (q (q (q (w 0x534118846f051a 0x1444382231046 0x2244013858d0b16 0x8dc44c88a51016) (w 0x281416e8c43006a 0xd627f850b013a 0xd40b3caeb0519 0x21642bb885a83e3)) (q (w 0xb3213fc27f0567 0x7c4159827f0aee 0xf943d341f1806a 0x1fac3f2827f840a) (w 0x88c15482808567 0x694088813714b6 0x1c7c3308b8313ea 0x1d143a3874b0df6))) (q (q (w 0x1e7442b876d040a 0x7ac11b82b3087e 0x8dc21f87e28223 0x2a2a088c111107e) (w 0x4466218111046e 0x4443ff82370281 0x7c401a85010afa 0x2122088c03502ce)) (q (w 0x216c404888504fe 0xd40888899113a 0x4460f88c430a02 0x4420a0c57902cd) (w 0x10fc0c341118462 0x216c44c8005046e 0x5020b3c111006a 0x44414b8167006a)))) (q (q (w 0x215411b8322806b 0x4c118802a8223 0x10bc088402b8c5e 0x27dc01580708283) (w 0x15d40fb862f01d2 0xa32015c223006a 0x13fc31f8579087e 0x13fc166863e806b)) (q (w 0x27401a802b013a 0x6fc0c3402b8056 0xd62bc8611046e 0x276321802b0bed) (w 0x3a626584cd00ad 0x76201ac035051d 0x15dc0df4167846e 0x187851e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1049465171914481850),(1,15089733908562725355524),(2,2089179),(3,63144699026110624466972194452468621362),(4,1044962121035882659),(5,13577312605488443564077),(6,1148550411634589889),(7,53171411944247781251322993922174664708),(8,981874339568910491),(9,16980582587),(11,12886147136),(12,145140366901257),(15,1058450378587398298),(16,1148550412104114359),(17,309519165960660268824035516457),(18,4612172442925433061424),(19,11275534473),(20,579423041849166354041236054175),(21,1121528264315969647),(22,4612194985665668800585),(23,13825851550),(24,1135043461243666541),(25,210015244501039),(26,1121528264315101295),(27,89464679944441726964629529),(28,11953868503918762827842),(29,1153061707843354811),(30,131954281685163),(31,139104932937947),(32,11476992165),(33,1153061707239088311),(34,11806479192865823367209),(35,15089778950057228369924),(36,1148554810352263390),(37,77380144857965714686623917),(38,3121499),(41,13691617436),(42,139648178307159),(43,117111008805013),(44,105559492321344),(45,37782916801080430097506354),(49,33249260510064489745686564),(50,136905372786813),(51,9187514497031060832320),(52,195719647174733),(53,69827377897575),(54,1144052859925217366),(55,76171181937670413842841712),(56,14966964382),(58,1270064574820999191),(60,16711630906),(61,106663500800149),(62,1851611),(63,12215058486),(64,7748506298356499398804),(65,117112149319766),(66,14966964375),(67,990909029768831124),(68,1144028117692047542),(69,14295916706),(71,1085498917742534847),(72,102266795900979),(73,140754468823253),(77,13578415989046484197455),(78,76776087826070366523490415),(79,12214591542),(80,132507192090782),(81,9187523506430346338487),(83,1049463522445557957),(84,33618105931663123158120630709261550915440292708356),(90,9445881515601370595518),(92,8117553796212875059357),(93,873801142919995547),(94,4685882858026404544537),(96,873801142920011931),(97,14020088505352482988091),(99,986394983572717723),(100,16980582641),(101,9335110968719795970211),(102,11438125345562350247974),(104,1058463024514875541),(105,1612358492499599401),(106,17780270328602092265278209970992627716),(107,13355929156956256428111),(108,11437373174605591011353),(110,8043645207329901330495),(111,11437819078797657825318),(112,130306960367764),(114,767592344675951105515920867415),(116,127008828465301),(118,1085496717510926499),(119,105563317526592),(123,1085496718383702182),(124,517250301749795982039723633076316626010116),(125,918837139931873428),(126,13423018070),(127,1144019870952112191),(128,1071985918628880557),(130,139104060408012),(134,119687161433097691044380678),(136,16711745622),(139,76775607953990680858509482),(140,9408924974310187720897),(142,195720317820963),(145,14315177848892333588552),(146,1135028616763637933),(147,8744815164409612288203),(148,208923115102268),(150,4612172442925231693872),(151,9150665994297548857451),(156,1315075283132653602),(157,1139539913106489500),(160,16711745609),(161,94569275629730),(163,72846488485888830205403332),(165,9445881512852389888186),(168,1612347497383387183),(169,140754468872405),(171,119856968712279),(172,70730646814520908402647126),(174,14630977626),(175,819750800968704162),(176,8855482113103171731592),(177,14698569890),(179,16711991398),(181,927847638929727662),(183,869298094726267039),(184,138553095594070),(185,8634067138824910815386),(186,1116992771199557683),(193,1342130966160039973),(194,140203773485214),(195,9187559541268236001305),(196,37782916783066031587999818),(197,12765845007532894601290),(198,8633950029289935356063),(200,4686035995259289739323),(201,8855301946572114747451),(204,4612172458870298001482),(205,8633932013241286017178),(206,140754468872412),(210,11806425149670294888473),(211,16107372656),(212,1139547610694721729),(213,1058449279075770522),(216,572025879535648859),(217,140201558532283),(218,77380144857966262831521965),(219,633898146676441610717519790248),(220,127008224477347),(221,76773873942032803559751850),(226,1914091971288031279),(227,486442641329258546),(228,17046896766),(229,623991300118846993628696289366),(230,139101912670395),(232,995412629731778708),(234,124808865489083),(235,9445881516151394648251),(237,9372081028507381203031),(238,1153061707239121071),(239,11275534376),(240,1896084170183860260),(241,71939757254718455763452074),(242,131948912304215),(243,767597786244073872459924201513),(244,77380144790388626572009631),(246,1139542662825345181),(247,8707921672961711890605),(249,864788446912544936),(250,12396716465226540220488),(257,163425616602532670644250787844),(258,208915598811227),(260,258937625823242484991772593896565196514078413247528964),(264,767592344454436988266867998761),(265,15704498285),(268,1153060608600088763),(274,14130669865311687557161),(275,59485528932437803439786498933083209732),(276,8117553796211935764634),(278,7084369449262013702207),(284,13355951675504417628234),(287,129207784612002),(289,4612095881731566395417),(291,948299853193923863182257569851),(293,623994323835348579803558756417),(296,109961364037704),(300,427426556495008514277295351661830611288080),(307,111228554966928626138578985),(313,208915598368813),(317,8670969634171584471212),(318,563006582632587305),(321,112163139592379),(322,117110606168221),(326,136905304703000),(327,16712073328),(328,1148547663124029642),(329,11437553330685313736729),(330,34156213174254879254175785),(332,15533149422392282284130),(334,15168348322),(335,112162736734356),(344,309518561497818031448925069362),(347,1661898088870797399),(348,118479416146543790858043398),(349,117572721930475793989894150),(350,77078208564479684828078267),(354,114856808165305007630811195),(355,4612100385331395133472),(356,1720480623255085166),(357,465523227511552004791115300514372415275012),(361,29622040279827086051786777),(368,140204713124072),(369,4685981960308353646633),(374,140204444623049),(377,1139531665695416468),(387,4371425195095725532393666776781342634942791686),(390,127243058445614023782727747),(392,119860593516741),(402,1603343596932210761),(404,12027736546106405347394),(409,8338770589565932830883),(411,13577312605488443564073),(419,1085496718316355754),(426,1459212463790161989),(428,188180185631299740482142339076),(431,1720444883825385559),(433,71334740848004541286244489),(451,4686036005155095937084),(464,15906611389),(465,1071985916682657955),(479,1085496716369977517),(480,210015244394575),(481,1139539911093215405),(484,210015244378174),(485,14027415752),(494,103366643802266),(497,202317723713613),(506,14020606465495427686492),(508,77380144857966262831407275),(509,1769969080590188548),(511,932356736383549611),(530,183),(533,8892402629444485013660),(539,136353670561912),(541,1736856),(573,9335110967619613073595),(578,77077913371531910118367390),(590,1612347497383321641),(601,14094393464882962882654),(609,119988322814695694584037380),(646,115461271264300344905031774),(647,12765709898993914953754),(650,93700237387201062685179990),(665,4612194981814492168239),(683,13577366650333440778285),(685,14020363234275601596481),(692,1720507014486941758),(693,138554573168874),(694,4612172442925231693850),(703,199567937781810),(715,1139532216055521443),(736,886423103283045288725422334016),(738,1153061708312879263),(743,212),(747,115762838568873246023598187),(748,14094370921041806483550),(749,8670969634170376511647),(757,235302065684530),(783,71939794188730202393526444),(804,14351864145614343290884),(805,4685968442364458041376),(806,14499438098204019703812),(807,4169446102448839639090),(808,14647012050793696116740),(809,4685914397519326462002),(810,14942159955973048942596),(811,1062978719441445059),(812,15089787958356128956422),(813,4612194985665668808784),(815,3481897),(816,3547457),(817,1148554810351902895),(818,3252489),(819,14315015698961427202052),(820,14499483139698522718212),(821,14610163604140780027908),(822,1153061708514549982),(823,14942204997467551956996),(824,233103042428978),(825,14351918195407746891782),(827,14610172612439680614406),(828,231453774987314),(830,3219739),(831,3514715),(832,3252517),(835,3449129),(836,1711436584052072507),(837,3547433),(839,3219755),(843,3383643),(846,3449143),(848,13577312605488510672943),(849,3383611),(850,3416379),(852,3416411),(862,229254751731762),(863,3219787),(865,3219781),(866,3318085),(868,2679109),(877,16710811702),(879,3449173),(880,3383639),(882,3449175),(887,229256563884123),(889,3514721),(892,3416421),(893,3449189),(894,8670960626971926872218),(898,197370860912702),(899,3481959),(900,11474739607242592477278),(901,138554573168797),(902,3416427),(904,3481963),(906,1148547112495603902),(907,2555858464789129534723152861593606),(911,3481969),(913,227055728476210),(921,1441187618577842207),(924,13355938164705535516714),(929,96718234826097957422948393),(941,76171182144862937689981130),(946,9372062987717371166783),(948,139654620708959),(951,2031768),(952,1720444883825385534),(954,1121499672852316308),(958,9372081033455855272128),(970,15772328131),(972,572019282264277054),(975,15772303523),(981,1711499815500619836),(982,195720318378052),(984,1148544913472184495),(986,14094177265709348806750),(1050,8228243272802927886523),(1077,122608030015637),(1094,17047437407),(1111,2031828),(1112,1638521),(1117,34156213174254881469030473),(1118,14462598659850004201478),(1119,1582191371073917402547305542893572),(1121,1720444884026351671),(1123,139104127639708),(1124,16912679036),(1130,8781708649255677542556),(1133,15772475602),(1134,11437445230550093021225),(1139,33249408106538926319484966),(1140,1148531167496462499),(1141,1148557009375445199),(1148,1630365194897940522),(1149,1071985917487964323),(1150,1342104578082299938),(1151,195720318345252),(1153,38387564232380472663433271),(1157,3383679),(1158,140754200355017),(1160,4058747612061388652585),(1161,37783101322573157069447209),(1162,3416445),(1163,139104395894977),(1164,108207494967663788334891094),(1165,139100973129882),(1179,210015244443710),(1180,1148521271623344282),(1183,196819964190790),(1189,208915598811228),(1190,13577366650333441122352),(1191,1558296054712688666),(1192,1711436585461358651),(1198,1720444882482896951),(1199,1148554810352296158),(1200,38388006945223346661892151),(1201,4686036005156035461182),(1203,1720444882482847799),(1206,9372081032906099441784),(1208,11437445232199628939305),(1210,999920078253891738),(1213,208915598762076),(1215,4685968424769788723238),(1224,1657386792662171721),(1226,4686035996358868475963),(1230,486442641329111076),(1231,210563725279268),(1232,9408884439712907468966),(1233,1720444882751332411),(1236,140754602934383),(1237,9335052420825128517834),(1238,1720444884228071518),(1241,13577312605488510672937),(1244,1612349146650828835),(1246,3449191),(1247,3137895),(1248,3137847),(1249,13208364209366475661353),(1251,9150639029325103300719),(1252,8818602137952919707802),(1254,74961259993876903864107172),(1261,128657827389637),(1268,1711436585461702748),(1269,1612349146651091017),(1274,13577312604387119996969),(1279,208915598417965),(1281,128656686538949),(1282,15705358435),(1292,139103053717676),(1296,14130777950603501297690),(1299,196819964190758),(1301,563012083210747952),(1302,1058450378654703779),(1305,208915598770267),(1307,13135072689508284792940),(1308,1711436585461702747),(1310,140204713058517),(1313,132507057873052),(1316,8486367065097252626491),(1318,15121510078609214046209153087049875460),(1328,1117012562744901725),(1331,15435849814),(1340,16912449657),(1342,140754468872365),(1343,1396185707433091094),(1344,3137857),(1345,15121652085187000624538223610226065412),(1351,14647124667723489001476),(1353,14093884491596361588791),(1355,139102919499924),(1361,6198790603742216781847),(1364,15704285270),(1368,136355146301539),(1369,113811936993429),(1370,102266125508775),(1371,2031623),(1372,136347965653087),(1376,17046683721),(1380,11806488233050628382745),(1382,991249),(1383,990912328639266975),(1384,15385007945872021471258),(1387,136347495653459),(1394,4686035996357056487449),(1395,109964048392256),(1396,14462634706242028232770),(1399,139652272644191),(1401,999919528095088794),(1403,13624737989),(1407,1720444884228071486),(1408,1715933587817988176),(1409,104466155413658),(1414,77380144857966262831554733),(1415,12765570287955625025562),(1416,120960574963781),(1417,9372022455321329320094),(1425,16980213949),(1427,209463542431794),(1429,1724175665335251888982071854546948),(1430,10920981434130827100196),(1431,1004406083547381919),(1438,14020381282763132608604),(1442,1062978720179380399),(1451,995399983804268701),(1454,23891640325),(1455,140754468823260),(1459,13691756731),(1460,1062978718233223331),(1462,1630365194897940554),(1463,139100973129898),(1465,120960574963865),(1472,563012082405703748),(1473,195721459228708),(1478,1711436585125814331),(1481,1720444882751332407),(1482,4686036004055382761527),(1485,210015244263455),(1487,990909030104375491),(1488,1148550412104114363),(1489,1148550411902787771),(1490,117110606168217),(1491,8781713157805590405283),(1492,139104060407995),(1495,140204444549313),(1497,96718677764131257345040425),(1504,2040020),(1513,4612172461069388365874),(1518,4686036004055584088123),(1521,38387453497865138430525490),(1522,4686036005156035239995),(1523,16644964464),(1525,864788446912536744),(1530,71939794188730202729169068),(1535,138555176222744),(1538,9335124487216131555484),(1540,4686036004053637881881),(1541,9298154414233064259756),(1543,1067477920552427668),(1544,130304745775252),(1546,121510733455532),(1547,9335137999664885350570),(1551,563010433741979690),(1552,2031785),(1553,15503868067),(1554,126452360855647),(1555,228706942173246),(1559,2031816),(1569,138554573144173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475975 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15dc0c382370fdd 0x218a0c3c167051e 0x50401a802b175e 0x218c01a8ac08283) (w 0x8f43f441bf806a 0x1c7c4fa843f1006 0xf942a389e90e8e 0x215443f81711086)) (q (w 0x10bc12841d990f2 0x7640fbc23703e3 0xa3c0df82e1000a 0x2ffa0a0c1410056) (w 0x8dc02a41bf8866 0xac0df82e1006a 0x17bc045843a837f 0x8ac2ba84f102b6))) (q (q (w 0x86c276816082b7 0x584051808482c3 0x8ac013862d02b6 0x61c0a085750056) (w 0xbc10b89a0804f 0xac01382d905b6 0xac3be8141030e 0x9e0df82e90bf2)) (q (w 0x6fc17485f90139 0x17403887b0810b 0x1ccc45f409d80c2 0xdf433081fd03f6) (w 0x12540cc874b0562 0x15ec2a389e907fa 0x1d743c787eb0afa 0x1421987bd0fde)))) (q (q (q (w 0x28c21987de8147 0x28e14781eb037e 0x6fc051846f02ad 0x8dc0138085000a) (w 0x10cc11b87dc804f 0x18dc4864027804e 0x190c11d8054810b 0x8dc07740558bf2)) (q (w 0xd448680550c6e 0x6fc0138141030e 0x140dc4027846a 0x23a40c5826a80ab) (w 0x1cfc03c83550d2e 0x2aa451c812d1702 0x1b0c54780550822 0x4ac07588bd0cee))) (q (q (w 0xd4c0af802f0236 0x151c3d187730f9a 0x1443a846f10f2 0xd2c40181eb041a) (w 0x15426684ee80ab 0x63202ac20d02be 0x1334265802f05ae 0x27402a84f11342)) (q (w 0x8d4401802300f2 0x61c01585751086 0x151c2bd857d0282 0x21d4237828f10f2) (w 0x9c01a8881000a 0x5040c380850db6 0x8e01380351102 0x220401182e110fd))))) (q (q (q (q (w 0x8e01a802b004e 0x722013c4110b9d 0xb3c017402b846e 0x172a01ac26305a2) (w 0xf541ca4055856e 0x6aa042c53b0a7e 0x27611f819711aa 0x13440ea80570415)) (q (w 0x3ae08180108147 0x3be10281e10e89 0x21ea06ec22d01b9 0x1fc4425882301b2) (w 0x105403983fa81b3 0xc841c040739702 0x22f435f80730736 0x185c019858501e6))) (q (q (w 0x242c3a286df0c26 0x112c2a885fb0e7e 0x165415687048067 0x37430a407381a6) (w 0x11ec11440d38c26 0x3760b180c708ca 0x3ce00a84d10109 0x38c05c83930101)) (q (w 0x60205cc16301ce 0xc0c5b685270afa 0x19bc33586930ca2 0x10c404140e38982) (w 0xca436480388237 0x4b606382688257 0x5063d98783117d 0x1f5202bc0570839)))) (q (q (q (w 0x14a0abcacd046e 0x10cc3e6415b8176 0x57c0ab87bc82bf 0x17c01a81ba82af) (w 0xe24029403580ba 0x65c0c780c1016e 0x57e0fd84c2816f 0x1e8c21982370f1d)) (q (w 0x26b40194161956e 0x17ec39f890b0d2e 0x11cc1fb85510312 0x1d2019c15702c2) (w 0x1d6129825b019e 0x33e2a083d303c5 0x3ca0b1c1751071 0x80a079cb690752))) (q (q (w 0x26f44f5417582c2 0x16442141878ea6 0x199a033c06700b3 0x55c334418b82ae) (w 0x6e60ab866a831b 0x19ba023c157008d 0x55c32c41bf82ae 0x58433941c982c2)) (q (w 0x55c33b41d582ae 0x55c45e41d982c2 0x58432441e182c2 0x85e0b086508407) (w 0x86e0b081571505 0xa115c1610c99 0x58432a400382c2 0x5840ab82b8845b)))))) (q (q (q (q (q (w 0x8f60b083fa8477 0xaea128c161151d 0x293213fc16102ae 0x962140c16102ae) (w 0x58407c425982ae 0x55c18340f982ae 0x584007429782c2 0xac60ab8358801f)) (q (w 0xace0b081571655 0xade0ab81610e2d 0x2a60ab81610151 0x3560ab816101a9) (w 0x8260b081570411 0x432113c157044d 0x38a086c16102ae 0x502071c15702c2))) (q (q (w 0x5840af414182ae 0x25604a821482af 0x62a0afc1d50315 0x39443b41618406) (w 0x80e202822881cb 0x113412884710371 0x14444421588a2 0x8a643e8769092a)) (q (w 0x3b45b3818f0259 0x7c05c805281db 0x3141328b030716 0x4be097889a8173) (w 0x42c41a80c502e5 0xa6202805f0052 0x42441a80b9159d 0x2e601484050216)))) (q (q (q (w 0xa40c782870069 0x2bcc0028b030582 0x17ea014c0c50172 0x6f459740b98426) (w 0x2b3c60a818f03de 0x10142ed8393099e 0xc642f741098052 0x4240cd810b08ce)) (q (w 0x1740628029002a 0x8c0974029880a 0x125c4d588888213 0xcbc0a3410b8926) (w 0x18a2097c4890ace 0x51e038802f03ba 0x9bc2ba800f00a9 0x5243a181eb09e2))) (q (q (w 0x1f8c3f587dd028a 0x3e14980df0eba 0x49202ac1e510f5 0x165c04540df80a2) (w 0x1fb45728846824b 0x12543f54173912a 0x5f40bd80d48337 0x18402e807082f7)) (q (w 0x18633281d880bb 0x6f65cd8a810e65 0x920aec23702b9 0xd52012c55103d6) (w 0x1ce41f185c90412 0x1b1a0eec5770472 0x21455441e58006 0x1cc437c84db097a))))) (q (q (q (q (w 0x38409981ad0be6 0x2c8c54b8a190416 0x23420f831d16e6 0x236c55440e18106) (w 0x1cc437c84db14ce 0xa7c2ad41ef8be6 0x7bc3988133122a 0xcac070887f0be6)) (q (w 0x11a4421831d065e 0x2dcc117808d083e 0x1dbc45788b10106 0x1072041c4310be2) (w 0x17b420e40e18116 0x8e60d68a1883df 0x120409d80bf0405 0x99c4c887fe8277))) (q (q (w 0x29c074841e8407 0x13fc2e7807d080a 0x4b41e581b480fb 0x15840c781010a7a) (w 0x101413d879f0142 0xa5440140a78052 0x151c01688550a16 0x16a42d9805510f2)) (q (w 0xb5c2ba881b028e 0x21dc31486250086 0x57424a84930076 0x88c125402d800a) (w 0xee2fc84ff0a16 0x26a42a88b010185 0x15401d885507ca 0x57423784950926)))) (q (q (q (w 0x1640168079000a 0xb42828110805b 0xb6002815d092a 0x173c053822302b1) (w 0x13e428285070002 0xac24d888d0926 0x1f40364001805a 0x2234015849b0bf2)) (q (w 0x572000c02d0002 0x126c24a802b000a 0x17da01dc879005b 0xb440140018002) (w 0x14408080ec805b 0xa4249827b0142 0x16242eb87708087 0x10c01d84050926))) (q (q (w 0x42fc86430b9e 0xac02c809f0556 0x194612403b800a 0x14321802b0076) (w 0xee11180010bf2 0x10141528493000d 0x25c434d89150d4a 0xb403285cf184a)) (q (w 0xac00085f90c86 0x27c0fc800500b2 0x8d401d80790446 0xee04a819a800f) (w 0x75411b8149054e 0x9dc111818b013e 0x15402c81eb1456 0xb4000888d0c6a))))))) (q (q (q (q (q (q (w 0x129423c8477046a 0x5742fc81710942 0x73c01d4043800e 0x62c04f81d5046e) (w 0x129402c82770446 0x94003815d0942 0x10c2ba862d0542 0x124c0b8847708f2)) (q (w 0x1bec5ae869d0bf2 0x18d402a80590aa2 0x1c0ae8001111a 0xbc2012c235005a) (w 0x15d431682a10972 0x1c7c33089b313ea 0x942fd87470e96 0x1540f584930aa2))) (q (q (w 0x8d401680010c6a 0x96003888d00b2 0x223431a894b00a9 0x943a280070002) (w 0x8c4003815d08de 0x1e11b88c88003 0x26e404d800b03b9 0x1c440e283010cfe)) (q (w 0x17ac0e387030e36 0x12fc35e86710c9e 0x26c1158ae8804b 0x1c0c38d893f1372) (w 0x10e1ca853c8077 0x1561e081d50245 0x1662c3814912fd 0x1ff2036c2130361)))) (q (q (q (w 0x178a04ac7dd0486 0x204204fc53b17d6 0x182a053c805000a 0x23ac1e9853d04ba) (w 0xb5401785a90aba 0x2b5c44440c385ae 0x181432b40ed800a 0x1fa080c4810276)) (q (w 0x34420e407f846e 0x11a4237815d080a 0x120408080dc8247 0x22c02b40dd8432) (w 0x225c002888280af 0x13540ab87228203 0x20c444412d8642 0x7ec107413b82ba))) (q (q (w 0xaa40f0411d823a 0x5ae15f816a828f 0xbc1c283ff02b5 0x2de0ca818f016e) (w 0x15a0adc2131719 0x22220b8c08b173e 0x189a08dc15d0236 0x30e2ce86310186)) (q (w 0x1a820aec4d1174d 0xde40b041958afa 0xac454416186fa 0x6d603c88388337) (w 0x71e08782af05dd 0x133c29780bb04d1 0x242c0008616839f 0xf7413685ff0e7e))))) (q (q (q (q (w 0x1e7c06e800708d2 0x376002802b080a 0x3744ba802900e1 0xa84111808905ca) (w 0x9a2014c029000a 0x11fc60a8283031e 0x1e7c014816b0dfa 0xe9c2104029880a)) (q (w 0x14dc1348b670752 0x5ae0c28b1281bb 0x9a429e8c0f16cd 0x63c12e8774841f) (w 0x41c06e816b041e 0x1e7c2f780d10102 0x1a040c7950446 0x11bc22440dd8252))) (q (q (w 0x3745b483770002 0x18543a889150d52 0x15d40b582d70056 0x6ac1368289013a) (w 0x2042f683f30116 0x4c00382a10446 0xa611880290276 0x3ca040c62f0431)) (q (w 0x1c2a04ec1970742 0x204385408f811e 0x78c067808912be 0x214081822302d6) (w 0x1e5426880eb009e 0xa4130879f080a 0x1aa43a885d8819f 0x23ec1bb888d08a2)))) (q (q (q (w 0xa408d83f30156 0x33c16184050056 0x33c0d4808f0f3e 0x1014075804f010a) (w 0x1e54130879f09a2 0xea4210404f8052 0x14a042c3950622 0x21429e8c0f1822)) (q (w 0x40c0b5829d04be 0x22c063807b0176 0xa41308795009e 0x14f2042c2310446) (w 0x2142478385181e 0x5ac0f780bb018e 0xa7411181030462 0x984027879500f6))) (q (q (w 0x22402140858052 0x21404088c70912 0x2ec118816b03de 0x13c063807b053a) (w 0xa413081030f2a 0x123c0f740298446 0x17bc01480530786 0x10e01483a30116)) (q (w 0x13e01483a301c1 0xa40278b570085 0xedc1d4853c8087 0x9aa021c04f0086) (w 0xe8c021879500f6 0x31c13540438052 0xa41d180430f2a 0x13e03d81ee8087)))))) (q (q (q (q (q (w 0xa41d1829d0f2a 0x2ec03d805303a2 0xe8c0458795031e 0x34203dc0430052) (w 0xa41d1808b0f2a 0x39c02983b3083e 0xe8c0458043031e 0x15c014807b04ca)) (q (w 0x10e01483a30f2a 0xa402189c90bdd 0x1e5402785ee80af 0x123a027c79f00ae) (w 0xe1c003407b839a 0xac446807b0912 0x98c027846904da 0x31c0608535030a))) (q (q (w 0x15c3ca85ef0176 0x10c2ba80290f3e 0x2741038422809f 0x36c008805f0622) (w 0x7c2028b69145a 0x46014804f0116 0x1cfc34b81230895 0xfcc00885430bfa)) (q (w 0x7c055826d080e 0x1c00084050236 0xa4027808b145a 0xddc56887508023) (w 0xac5778b6901a6 0x440d48081118e 0x28b400f80db0156 0xfcc202811b0116)))) (q (q (q (w 0xa40218575009e 0x622008cbc10446 0x13d200fc54306ee 0x6dc2f283d702da) (w 0x18d433181d7057a 0xa627c85a30092 0x10cc33c84c10fdd 0x26cc0d3404387fa)) (q (w 0x1bbc38d81df002e 0x1c11a82370426 0x4401180050276 0x1bba00bc0130052) (w 0x125c28687510426 0x88c032802b0022 0xa60098017000e 0xa409d807d0bed))) (q (q (w 0x1c00b80650c86 0x59c00bc2310026 0x1a5c2ab81dc8053 0x2e040fd8711038a) (w 0x1cfc38d837b06fa 0x66423780250e8e 0x29c1fe82050dde 0x22ec009800700d6)) (q (w 0xb440188090ec2 0x2814111807f052a 0xa42088011002e 0xa60088023051e) (w 0x4401480131885 0x1bbc3814029846a 0x12617681f6805b 0x1d4c23482990275))))) (q (q (q (q (w 0xac4ae8961172a 0x2814111807f0092 0x40088213002e 0x12601480c9000e) (w 0x5640cd82ed0221 0x17c40148049046a 0xba400b80110446 0xb0c05a40298b9e)) (q (w 0x12600b80110c6e 0x26f448c822f03b5 0x8c01584b30ea6 0x1c00080110092) (w 0x4c11a8223002e 0x1704016813a8093 0x1c2a3823500ce 0x212c42488470026))) (q (q (w 0x5c00882230092 0x162403640138052 0x4442482ed0056 0x1c0148017108e) (w 0x4c09d8ae70192 0x5c03380291086 0x1452008c2310052 0x7e41088a7f1546)) (q (w 0x4e008807900fe 0x254200bc1f101f9 0x1a014c4bf164e 0x1c72016c0c900ca) (w 0x151401189b30086 0x4403c81f90b86 0xb4146822300fe 0x8d43f187ef0fba)))) (q (q (q (w 0x10e11b813b0866 0x19842198bb30fc5 0x8d41fa80950e96 0x8dc003806f08de) (w 0x1fc00880790276 0x13fc00740498446 0x10c2648237046a 0x1d4c3ac86610d3a)) (q (w 0x1fc008807912ce 0x1a7406c81f10446 0xac07f89670ea6 0x1e402480930c5e) (w 0x1fc0218011046e 0xb12007c02d0446 0x1d5448a871f0406 0x190c164890d0ea2))) (q (q (w 0xfc6218023000e 0xac0088079046a 0x3c20288db000a 0x3e11b843b005a) (w 0x1fc00282430275 0x243401682230c86 0x4403c88430fd2 0x44411b8007001e)) (q (w 0x60c01b402d801e 0x1a3c27f807510aa 0x15d40f084f10cfa 0x2bfc1e484c9028a) (w 0xfc0668a7f1186 0x1a1c34e86a51216 0x1adc35a86b30276 0x6f430881a5017a)))))))) (q (q (q (q (q (q (q (w 0xa94048805903d6 0x21ec008807900fe 0x1fa201bc8430192 0x8d44018037046e) (w 0xde111800f005a 0x10e292817b0a45 0x69435c871f066d 0x88c03f82a30093)) (q (w 0x210c43d80790fd2 0x8c43c82351006 0x18bc06480110296 0xdc0cd800f005a) (w 0x1132007c2370be2 0x4a016c21508da 0x270400940378e12 0x4407f80368027))) (q (q (w 0x8dc00b40378056 0x1ed41128094809f 0x7e409d849702e6 0xac003807900fe) (w 0xda02bc01101fe 0x25c43f140018002 0x1a7407281df0866 0xde03f801100f2)) (q (w 0x72c01b874507e9 0x4ec176846f00de 0x440038001000a 0x3fc00985688003) (w 0x324049862f0056 0x8dc11a800f0022 0x13c11b82350002 0x4e5e08223001e)))) (q (q (q (w 0x270a015c9110ff9 0x450280c90046 0x3c46e869f0e0e 0x1e403f81f90026) (w 0x91412c40378022 0x2db447c80d7088e 0x100420186a50e1a 0x289c01585450e06)) (q (w 0x212417680230326 0x4c01b82a301fe 0x534008807903f2 0xbb402b402b80fe) (w 0xd545b640378192 0x1b1c37c870d09ae 0x100420180030076 0x239c0a782d3004a))) (q (q (w 0xdc011880b0a8a 0x1d843ee88090546 0x28141a9802b0ffa 0x7e4221800f0026) (w 0x8d4008807900fe 0x88c00040258446 0x4c007803f046a 0x4ec01380248003)) (q (w 0x12444840018002 0x402011c88f0046 0x1c1098c090486 0x8d440380230192) (w 0x1fb4111807f1492 0x4403c8001108e 0x7c4000c013001e 0x4ea000c00101fa))))) (q (q (q (q (w 0x8dc0004007800a 0x3e140802c8003 0x2f4a000c2310001 0x8ec059824d047a) (w 0x1d4434b89370896 0x4e11989cc8023 0x2bc0b040238002 0x1e0c41c889b0166)) (q (w 0x2dc29c40258002 0x307c44d402b8a76 0x112201bc001114e 0xff411488a714c2) (w 0x4002813b10fa 0x4642e280708077 0x3631c859d001a 0x7e47d801f02b9))) (q (q (w 0x2fd201fc3770899 0x2d7c59186270752 0x30c2ce8a7d0c16 0x187a024c55d0c62) (w 0xec1bb866d00ba 0x18e40b185eb0cfe 0x21f41fe859d0042 0x224c25f80050276)) (q (w 0x124041884d001a 0x2e8c426404f8002 0xba02bc0010106 0xefc336853d03d2) (w 0xec42f837707d2 0x17ac586867f085e 0x18e402b8163009e 0x21f41fe859d0042)))) (q (q (q (w 0x224c25f80050276 0x124041884d001a 0x58c5e9404f8002 0x150c5d0800114c2) (w 0x224c1fe84bf009e 0x229c010800d10fa 0x1409d8083109a 0x3600080490b3a)) (q (w 0x23fc0998013115d 0x10cc3f9800105d2 0x10da009c00110fa 0x4c4498485047e) (w 0x2d9c13281cf05ae 0x1d1437d8a430abe 0x112c055859d003e 0x28cc39f86970452))) (q (q (w 0x340028a610276 0x402488a70a86 0x4c5b389388027 0x157c114844b0156) (w 0x4ec519873f0d2e 0x229c2a1800514c2 0x3b2009c0010092 0x4e04180130002)) (q (w 0x58c25f83fd17a5 0x229c4498a6110fa 0x4c11080830002 0x1409d80490a86) (w 0xd1a00fc0010ede 0x175409380f7156a 0x1584009801f0296 0x4e00682e9000a)))))) (q (q (q (q (q (w 0x298401d804d0d11 0x400288a71072 0x50c06f8b72803f 0x10429d85ed09a2) (w 0x302a010c2210046 0x7bc02081af0146 0xec1bb85390a7a 0x9b42ff873f0d2e)) (q (w 0x29843b7808d0042 0x141748083114e 0x461040218002 0x4c2ce80210047) (w 0x2cf2010c049001a 0x19fc01581b30e92 0x229c01d801f14c2 0xe3c1bb8015000a))) (q (q (w 0x20c00084cf0a72 0x124006859d0042 0x1600088af0026 0x1fca006c0011125) (w 0x443740138002 0x86000887c803f 0x229a015c00110bd 0x432040498002)) (q (w 0x13e00088a0809b 0x226a02bc0011049 0x432240598002 0x17e000884c80bb) (w 0x2032032c0010f05 0x43b740678002 0x1b60008ab880d7 0x2732037c001185d)))) (q (q (q (w 0x44b640718002 0x1e6000876480eb 0xc203dc00103cd 0x45f340318002) (w 0x1fe0008ab080fb 0x58a040c0010281 0x408540858002 0x2460008228811f)) (q (w 0x122000c001138d 0x32c045404994f2 0x25602880fa8117 0xaca00dc01b0561) (w 0x5bc01a401d803a 0x276180812a806b 0x822051c46f0321 0x101409d40a78342))) (q (q (w 0x2d61c5813a8167 0x4ea05bc3930275 0x31409d40bb8902 0x2fe05f813a817b) (w 0x4ea060c4830275 0x31c09d40c388fe 0x31e230813a818b 0x4ea064c45f0275)) (q (w 0x110c1cc40cb88ca 0x33e2218394819b 0x29a028c05105e5 0x151402740a78386) (w 0x7fc01240d380b2 0x54c00f4025836a 0x34c0188631004e 0x36e3a889a281b3))))) (q (q (q (q (w 0x78418f833b0619 0x5fc058828104a2 0x94c12a851f02fa 0x153c0dc818d0982) (w 0x2bc0af40dd8a9a 0x164428c844d0162 0x100400740af8b1e 0x37e294844902fe)) (q (w 0x3862f4844704b5 0x96225802517c5 0x2c422885e904b5 0x2bc238818d03c2) (w 0x163c2c8851b0a32 0x2be35486a5092e 0x2c8c01580cd025d 0x9240f080dd0776))) (q (q (w 0x63417f80b1049e 0x11c4007802d0c1e 0x37c0be817f08d2 0x34c26085430a52) (w 0x1c3435486a50062 0x153c05786190ea6 0x125c03280590a9a 0x3640cd805f054a)) (q (w 0x183c1368256801f 0x3840128469088a 0x1aa4057800f0a3e 0x130403285430d4a) (w 0xc402c854f0a9a 0x17c1528241092e 0x17c06d80d90336 0x82007c0d90336)))) (q (q (q (w 0xb6224802587fa 0x1d443548ba908d2 0x66c24b85430c2e 0x2bc150891a815f) (w 0x7c00781b50156 0x16428c80d90062 0x1541a9806e815f 0x1aa437887510976)) (q (w 0x62c2388113089a 0x17c03282af04fe 0x14640cd8591092e 0x125c3548c2680ab) (w 0x36e2348ba88163 0x2bc02a80b1089a 0x15342a285430a32 0x66c24b80590a9e))) (q (q (w 0x7c00781b501b2 0xa2c5d240558062 0x4c057c4db0266 0xa5c25d843f06b6) (w 0x1d4c3ab86fb0de6 0x784157810f0c32 0x125c02f8065031a 0x112a058c54301b6)) (q (w 0x66c24b80ad004a 0xd6c0578016815b 0x72436e81f506a6 0x1aa437984bb015a) (w 0x1d4c3a887570df6 0x44c0cd84970c32 0x7d432540ad80be 0x1b740cd8021085e))))))) (q (q (q (q (q (q (w 0x44c05682af0392 0x13042a180db0162 0x1642a7854d0a8a 0x3640cd849700be) (w 0x7c018800f036a 0x1aa401640ad80aa 0xdec24b86130ea2 0x150c05680db00b2)) (q (w 0x3c0da80d90336 0xb602a8031003e 0x2dba02ac0a500d5 0x2ea41458ba50472) (w 0x884009801f0112 0x2260da80550026 0x2e9450c81ad0069 0x6d40098ba90516))) (q (q (w 0x1540e0802f003e 0x150c007802d0112 0x3e018801f01b2 0x34000818706bd) (w 0x2ec5d4400180b2 0x2ac5108616805b 0x2ec05980cb011e 0x280c55980c6805f)) (q (w 0x21ac065403593b6 0xd420d40558192 0xb420e80b300aa 0x150c00780b30176) (w 0x7c48b8031003e 0x3e01380d30062 0x202012c02517a5 0xaa013c099012e)))) (q (q (q (w 0xc6010802d885e 0xd605b84cf0a71 0x2fc01a842b0189 0x156239805a806b) (w 0x1ba02dc2a7028d 0x2260468105010e 0x23e01084330026 0x23c3028a371749)) (q (w 0x4c046800f033a 0x25743a986fb0866 0x23e02f80570042 0x21404680ab0129) (w 0xff432980130896 0x1d4435480210866 0x2ec50c8b93092e 0xaac03f808f08d2))) (q (q (w 0xba047c05700be 0x71c0da81130086 0x194136828b05de 0x29c01c402f8556) (w 0x10fc17887ad023a 0xdf41bd8379022a 0xe411980128073 0x174017860d0176)) (q (w 0x184403f80650822 0x19c3cc8377001e 0x1d4c34e86fb05c6 0x23e43ac86610d52) (w 0xaac57f87510e1a 0x13c02c805700be 0x14a017c08f0212 0x234037808700a2))))) (q (q (q (q (w 0x66c51e81ed00d6 0x10cc0104039805e 0xf8403040438026 0x1ccc4fa81950032) (w 0x1a2c330871b02d2 0xc7426e86ff0df2 0xd4c5d2841f0266 0x8cc03381eb0062)) (q (w 0xa6c02180a5011a 0x17c01c8a19024a 0x13c007805900ae 0x66017819b147a) (w 0x45c055803f182d 0x1c2017c18f012a 0x13242cd8c05035a 0x1aa401781b500f6))) (q (q (w 0x19c3a987510d3a 0x181c1198b93092e 0x11a405d8a190916 0x66c021808d0112) (w 0x15c02f8a3d0aba 0x82a017c0190126 0xada01cc79501a2 0x26cc0a4814d07c2)) (q (w 0x1c6c596873313ea 0x1bfc37c868b0cc2 0x4cc18e81eb09ba 0x8cc5d2842300ce) (w 0x145c02b860f0a86 0xfe0468611009e 0xfc59180870059 0x2a2016c08d0042)))) (q (q (q (w 0x1c741e987150542 0x197c34380cf0d72 0x160c2c081650a7a 0x12fc031814d0aea) (w 0x4cc0d6800d0656 0xc45d288db083e 0x8cc0cf806703d6 0x122404586070c06)) (q (w 0x1ac046802d1432 0x17c032805d000e 0x13c00c809300ae 0x21a00cc425005e) (w 0x20c00c402d811a 0x32c4ed80c68033 0x100c200822c805f 0x1a0c36283550892))) (q (q (w 0xc626c84d70272 0x32a017c02f0841 0x28201fc42115ee 0x32c01ac035017a) (w 0x13f404f4043816a 0x11d40868b0e809f 0xc8400e82170502 0x6600c85ce803b)) (q (w 0x1492028c0790c29 0x8bc035405d8afe 0xd200cc01900c3 0x12201ac0bf1486) (w 0xf2c29c40498032 0x177c0e981f280c7 0x27a025c53b0096 0x12c27d83cb07f2)))))) (q (q (q (q (q (w 0x13242cd853b0a72 0x1772038c5430426 0x157c021406380c6 0x642b540438186) (w 0x13600c804c80f7 0x1d2043c0190eb5 0x6401b40758032 0x6600c803a806f)) (q (w 0x14e403183cb009d 0xee2cd84c9168a 0x14a027c0f50891 0x12a031c0c10186) (w 0x20c03a404b8b36 0x5444dc81808113 0x22e2bb85470e72 0x11a40598b110f59))) (q (q (w 0x24e05988da811f 0xa7c09f80c50129 0x304061832b00a6 0x2340598b73083e) (w 0x27e05985ee812f 0x25403180b3007d 0x9a40208038807f 0x2cc021803516ce)) (q (w 0x132c062802e8073 0x2cc2f78c2301d2 0x1060418064805f 0x2444ca846916e5) (w 0x6d40cd80a30166 0x3e2021c0490106 0xb1c37d891500d2 0x2b9408a86b70d6a)))) (q (q (q (w 0x1cc02180131592 0x173c011806704fa 0xa94138800d097e 0x18402f81b50336) (w 0x10e04180410092 0xfc01580350001 0x1ac041808d012e 0x20c0cd80430042)) (q (w 0x26fc11340018b9e 0x88402b807912ba 0x20c020805f0336 0x20c033802100d6) (w 0x4030800d0046 0x127403340018106 0x4c1158233052e 0xde41be81fb03fa))) (q (q (w 0x640128433085e 0x109402b80210122 0x26f402f84c70b86 0x1bcc39f86970e8a) (w 0x1d1c38880d70e92 0x16423780610bf6 0x140078007001a 0x12402080830002)) (q (w 0x1b40388bdc8003 0x8cc0cd805f0002 0x1240da822f009a 0x1bec04740358106) (w 0x15c4ae89610ea6 0x8404880590442 0x17c00080710072 0x8bc02682330336))))) (q (q (q (q (w 0xe60418049006a 0x132401d84fb0095 0x15c4b08543001e 0xe423784970442) (w 0x17c000804d006a 0x20c119819b045e 0x44c16340018092 0x16c022816104f2)) (q (w 0x7ec1bd837d0456 0x19c012801903fa 0x1d2c34b86610046 0x15c2378a330e7e) (w 0x164007807f084a 0x17c0008007000a 0x20c0208049045e 0x254029400180d6))) (q (q (w 0x132c06180c1018a 0x27c611802f01d2 0x56a002c0b30126 0x1fc0da8085164e) (w 0x173a007c0830092 0xbe03e80018002 0x5d201ac0010111 0xc0c5e9828100ee)) (q (w 0x641fe894f0736 0x19c09b81350042 0x1cfc5c086970046 0x3bc2a88205097e) (w 0x1c237820d001a 0x20c0248041006a 0x47c10d4035805e 0x1a8c47f809b04a6)))) (q (q (q (w 0x14cc37d89bd0e3e 0xa43a287470e7e 0x254413882a30ada 0x17c00681b5010a) (w 0x154401a805700c2 0xbc0208075000e 0xa600080830092 0xd5418181fd03c9)) (q (w 0x62409a80251702 0x10bc04880ef08de 0x12fc2a8803500ae 0x1c01083fd001a) (w 0x124017804100ea 0x8c03380010106 0x143a011c0830822 0x12423983f7009e))) (q (q (w 0x15dc005808a804b 0x26c04080250702 0x71434b86930dae 0xc4de871f0e22) (w 0x1d143a3873f045a 0x7f40fd8321064e 0x11cc02a8b810bf6 0xa41208023003e)) (q (w 0x1d42a884bf000e 0x15c030805f001a 0x20c024802f006a 0x137c001c0010082) (w 0xbc2a88048801b 0xa604980028047 0x1bbc39f85850021 0x1544102846f0362))))))))) (q (q (q (q (q (q (w 0x12402083fd0946 0x20c0cd8021005e 0x173c0418029036a 0xa601485ce8023) (w 0x125c26485d9047d 0xd600180830336 0x1d4401a8033003d 0x66c2a884970dde)) (q (w 0xbc02480410022 0xb2008c0290106 0x4c1488087076e 0x8400c843306ee) (w 0x1cfc34b85ad0992 0x40088007040a 0x12401780830006 0x162008c06f0b9e))) (q (q (w 0x17a009c0110106 0x66c084821d17ca 0x20c0008011036a 0x173a00cc0230092) (w 0x160018019000a 0x9e438680d516d9 0x1c6c15682af04ee 0x7ac19b82e31456)) (q (w 0xbc0cd810900ce 0x402480410026 0x1410f80110106 0x16041821d00be) (w 0x1b5c1bf83bd1205 0x1eac1398275008e 0x1e6448a830b073a 0xad43a8824712c6)))) (q (q (q (w 0x15c0cd81091526 0x4c000807f000a 0x104011802f0106 0x267a00cc0110092) (w 0x1a4c0e08181023e 0x9e40bc81bf0376 0x27fc3d588f904da 0x1d441ce89150e1a)) (q (w 0x1e402889630f32 0x640da806100be 0x140cd810900fe 0x1040098023005e) (w 0x20c00880010092 0x8c0cd81090362 0x4404180010092 0x3c40ea4005800e))) (q (q (w 0x274360894f0852 0x1b8c1bc83550d2e 0x1bbc0cc873f1702 0x1fc0488a3908de) (w 0x841fe857d0af6 0xbc009800d000a 0x4404180230092 0x5a003c41106a6)) (q (w 0x4c5c18133174a 0xcf40ab40178092 0x1bdc37087230852 0x7542528099002e) (w 0x10940c581b900ae 0x11e423b826d04ee 0x15ec03f897b0f56 0x841fe802b0afa))))) (q (q (q (q (w 0x104030805f000e 0x1240088083000a 0x5e01780130002 0x9c08683570851) (w 0xc7c212805702ae 0x19e45c187ad0242 0x5c3a286fb0dca 0x1c015802107fa)) (q (w 0x142be857b00fe 0x4c00880410106 0x1e01780490046 0x87c00e813700cd) (w 0x4840da80850402 0x5e02080050106 0x76408682cb0049 0x15c09681fd004e))) (q (q (w 0x1540908021084a 0x1b941fb857d0af6 0x2e0c192873f0d2e 0xc8405c87450df6) (w 0x7c03f84731702 0x14020800d000e 0x8c02480110106 0x3a003c013005e)) (q (w 0x17c4898067043e 0xff400381b500c2 0x12404180110042 0x360028023005e) (w 0x1c3413b80e30f59 0x1c7438d8a2b0df6 0x90400389b303d6 0x7f40fd806100be)))) (q (q (q (w 0x11dc23c842500ae 0x8c01780130082 0x3e04180050092 0x9b41b1828500a5) (w 0x5e401e803702ee 0x4c42798333019a 0x140c0aa813d0012 0x54266800f00ce)) (q (w 0x1c03d846902e2 0x44041800d00c2 0x600180050002 0xc409c86810219) (w 0x2e0c19b800b032a 0x1cfc37d871f0d2e 0x405c87450e8e 0x84003807f03f6))) (q (q (w 0x109402b841106a6 0x8c002806100be 0x124009802f0082 0x6a000c0830022) (w 0x11e423b811f066e 0x2f4c4ce81a30e3a 0x17c000805d0cf2 0xff4003807f00c2)) (q (w 0x124009802f0042 0x440418023000a 0x8400b80548003 0x1fc5c0865b073e) (w 0x23e40e1873f0d2e 0x1bec5c1871f129a 0x2e43a387110e8a 0x1c000801f08e6)))))) (q (q (w 0x4c0118049000a 0xe008802f0106 0x23f402b812d0d21 0x47c0018241084a) (w 0x1c445c1894d11f2 0x1d1c39f86fb0e3e 0x11cc05c8b810e8a 0x1c03f8001003e)) (w 0x20c020802107fa 0x124009802f0022 0x6f000a 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h44 h48 h50 h52 h58 h59 h61 h64 h89 h90 h92 h107 h112 h114 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u28 := (R u92 Z1375 92)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475975 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4037,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u57 Z1235 57),(R u57 Z2081 57),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z417 u89 89),(R Z4131 u107 107),(R Z417 u89 89),(R Z417 u89 89)⟩,Z1509,Z2361,Z3491⟩,⟨(R u71 Z723 71),(R u1 Z1644 1),Z2682,Z3784⟩,⟨(R Z1025 u5 5),(R Z1875 u5 5),Z2812,Z3932⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4072,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u92 (R u90 Z1404 90) 92),(R Z2168 u122 122),Z3247⟩,⟨⟨(R Z525 u107 107),Z4162,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1534,Z2393,Z3579⟩,⟨(R u1 Z800 1),(R u50 Z1701 50),Z2712,Z3830⟩,⟨(R u6 Z1060 6),(R u6 Z1923 6),Z2836,Z3958⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4091,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1428,(R u48 (R u44 Z2242 44) 48),(R Z3313 u112 112)⟩,⟨Z618,Z1563,(R u57 (R u50 Z2493 50) 57),Z3632⟩,⟨(R u90 Z882 90),Z1760,(R Z2752 u125 125),Z3874⟩,⟨Z1110,(R u7 Z1967 7),Z2857,Z3985⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4111,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1468,(R Z2325 u125 125),Z3339⟩,⟨(R u70 Z674 70),Z1583,Z2607,Z3716⟩,⟨Z951,Z1829,Z2783,Z3905⟩,⟨(R u71 Z1156 71),(R u48 Z2019 48),Z2908,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4043,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 (R u90 Z1309 90) 92),(R u121 Z2100 121),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u90 Z453 90),Z4137,(R u90 Z453 90),(R u90 Z453 90)⟩,(R u90 Z1513 90),Z2372,Z3512⟩,⟨(R u71 Z730 71),(R u1 Z1655 1),Z2692,Z3792⟩,⟨Z1034,Z1884,Z2817,Z3937⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4076,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u92 Z1410 92),(R Z2196 u59 59),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z575 u108 108),Z4166,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1540,Z2398,Z3596⟩,⟨(R u65 Z828 65),Z1715,(R Z2726 u61 61),Z3839⟩,⟨(R u6 Z1077 6),(R u70 Z1940 70),Z2840,Z3967⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4097,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1436,(R Z2297 u61 61),Z3317⟩,⟨(R Z627 u69 69),Z1567,(R u121 Z2525 121),Z3642⟩,⟨Z903,Z1775,Z2757,Z3878⟩,⟨(R u7 Z1120 7),(R u7 Z1978 7),(R (R Z2881 u52 52) u64 64),Z3991⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4117,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1479 u89 89) u125 125),Z2329,Z3373⟩,⟨Z682,Z1587,Z2624,Z3735⟩,⟨(R (R Z977 u28 28) u52 52),Z1841,Z2794,Z3913⟩,⟨Z1178,Z2043,(R u57 Z2928 57),(R Z4022 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4047,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1345 u28 28) u59 59),Z2117,Z3211⟩,⟨⟨Z469,Z4154,Z469,Z469⟩,(R u90 Z1518 90),(R Z2381 u112 112),Z3521⟩,⟨Z751,(R u65 Z1673 65),(R Z2696 u114 114),Z3806⟩,⟨Z1041,Z1892,Z2821,Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4080 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u92 (R u90 Z1414 90) 92),(R u48 (R u44 Z2229 44) 48),Z3292⟩,⟨Z596,Z1545,(R (R Z2433 u107 107) u112 112),Z3613⟩,⟨(R Z840 u89 89),(R Z1742 u114 114),Z2736,Z3859⟩,⟨(R u70 Z1093 70),(R u70 Z1947 70),Z2845,Z3972⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4101,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1449,(R Z2302 u61 61),Z3321⟩,⟨(R u6 Z647 6),Z1572,(R u121 Z2532 121),Z3661⟩,⟨Z916,(R Z1798 u107 107),(R u50 Z2764 50),Z3882⟩,⟨(R u7 Z1130 7),(R u71 Z1997 71),Z2890,Z4003⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4121,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1485,(R u48 Z2333 48),Z3380⟩,⟨(R u7 Z697 7),(R (R Z1612 u28 28) u64 64),(R Z2642 u123 123),Z3759⟩,⟨(R u92 Z986 92),(R Z1849 u108 108),(R Z2804 u114 114),Z3918⟩,⟨Z1204,(R Z2062 u112 112),Z3052,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4066,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u92 Z1354 92),Z2161,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z493,Z4158,Z493,Z493⟩,Z1523,(R u48 Z2386 48),Z3572⟩,⟨(R Z790 u112 112),(R u65 Z1685 65),Z2703,Z3826⟩,⟨(R Z1051 u69 69),(R Z1904 u69 69),Z2832,Z3953⟩⟩,⟨⟨⟨Z163,Z4087,Z163,Z163⟩,(R u92 Z1418 92),(R u48 (R u44 Z2235 44) 48),Z3299⟩,⟨Z610,Z1550,(R u48 Z2444 48),Z3617⟩,⟨(R Z866 u26 26),Z1746,(R Z2747 u125 125),Z3864⟩,⟨(R u70 Z1100 70),Z1952,Z2850,Z3977⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4107,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1453 u61 61),Z2307,Z3328⟩,⟨(R u70 Z664 70),Z1578,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3689⟩,⟨Z937,(R u44 Z1804 44),(R u50 Z2770 50),Z3886⟩,⟨(R u71 Z1150 71),(R u71 Z2003 71),Z2902,Z4011⟩⟩,⟨⟨⟨(R u1 Z386 1),(R Z4127 u107 107),(R u1 Z386 1),(R u1 Z386 1)⟩,Z1497,Z2339,Z3388⟩,⟨(R u7 Z706 7),(R u92 Z1620 92),Z2678,Z3776⟩,⟨Z1004,Z1860,Z2808,Z3927⟩,⟨(R u57 Z1229 57),(R u57 Z2072 57),Z3158,Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4038 u107 107),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1237 u26 26),(R u57 Z2083 57),Z3198⟩,⟨⟨Z421,Z4134,Z421,Z421⟩,Z1510,Z2362,Z3495⟩,⟨(R u71 Z726 71),(R u1 Z1647 1),Z2683,Z3786⟩,⟨(R Z1027 u5 5),Z1880,Z2813,Z3933⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4073,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u92 (R u90 Z1405 90) 92),(R (R Z2169 u108 108) u122 122),Z3257⟩,⟨⟨(R Z526 u107 107),Z4163,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1535,Z2394,Z3589⟩,⟨(R u1 Z804 1),(R u50 Z1705 50),(R Z2721 u61 61),Z3833⟩,⟨(R u6 Z1063 6),(R u6 Z1925 6),Z2837,(R Z3959 u107 107)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4092 u107 107),(R u6 Z257 6),(R u6 Z257 6)⟩,Z1429,Z2276,(R Z3314 u112 112)⟩,⟨Z619,Z1564,(R u57 (R u50 Z2496 50) 57),Z3633⟩,⟨(R Z894 u114 114),Z1763,Z2753,Z3875⟩,⟨(R u7 Z1113 7),(R u7 Z1968 7),Z2859,Z3986⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4112,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1476 u89 89) u125 125),(R Z2326 u125 125),Z3341⟩,⟨(R u70 Z676 70),Z1584,(R (R Z2615 u52 52) u59 59),Z3718⟩,⟨Z952,Z1832,Z2787,Z3906⟩,⟨Z1158,(R u48 Z2025 48),Z2909,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4044,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R u121 Z2107 121),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u90 Z457 90),Z4138,(R u90 Z457 90),(R u90 Z457 90)⟩,(R u90 Z1514 90),Z2374,Z3515⟩,⟨(R u71 Z732 71),(R u1 Z1658 1),Z2693,Z3801⟩,⟨Z1035,Z1886,Z2818,Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4077,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u92 Z1411 92),(R u48 (R u44 Z2224 44) 48),(R Z3262 u123 123)⟩,⟨⟨Z580,Z4167,Z580,Z580⟩,Z1541,Z2422,Z3602⟩,⟨(R u65 Z830 65),Z1721,Z2729,Z3840⟩,⟨(R u70 Z1086 70),(R u70 Z1941 70),Z2841,Z3968⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4098,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1439,(R Z2299 u61 61),Z3318⟩,⟨(R Z628 u69 69),Z1569,(R u121 Z2528 121),Z3644⟩,⟨Z905,Z1778,(R u50 Z2758 50),Z3879⟩,⟨(R u7 Z1122 7),(R u71 Z1988 71),(R (R Z2884 u52 52) u64 64),Z3993⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4118,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1480 u89 89) u125 125),(R u48 Z2330 48),Z3375⟩,⟨Z686,Z1595,Z2633,Z3739⟩,⟨Z980,(R Z1846 u108 108),(R Z2800 u114 114),Z3914⟩,⟨Z1181,Z2049,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4063,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1346 u28 28) u59 59),(R u44 Z2128 44),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z474,Z4155,Z474,Z474⟩,(R u90 Z1519 90),Z2382,Z3524⟩,⟨(R u48 Z755 48),(R u65 Z1676 65),(R Z2697 u114 114),Z3823⟩,⟨Z1043,Z1895,Z2823,Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4084,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u92 (R u90 Z1415 90) 92),(R u48 (R u44 Z2230 44) 48),Z3294⟩,⟨Z599,Z1546,(R u48 (R u44 Z2436 44) 48),Z3614⟩,⟨Z845,(R Z1743 u114 114),Z2738,Z3860⟩,⟨(R u70 Z1095 70),(R u70 Z1949 70),Z2846,Z3973⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4102,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1450 u61 61),Z2303,Z3323⟩,⟨(R u6 Z653 6),Z1573,(R Z2537 u114 114),Z3663⟩,⟨Z926,Z1799,(R u50 Z2765 50),Z3883⟩,⟨(R u71 Z1139 71),(R u71 Z1999 71),Z2893,Z4007⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4122,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1490,Z2335,Z3382⟩,⟨(R u7 Z700 7),(R (R Z1613 u28 28) u64 64),(R Z2644 u123 123),Z3762⟩,⟨(R u92 Z992 92),(R Z1850 u108 108),(R Z2805 u114 114),(R Z3919 u107 107)⟩,⟨Z1210,Z2064,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4067 u107 107),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2164 u108 108) u122 122),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z501,Z4159,Z501,Z501⟩,(R u90 Z1525 90),(R u48 Z2388 48),Z3574⟩,⟨Z792,Z1687,Z2704,Z3827⟩,⟨(R Z1053 u69 69),(R u6 Z1912 6),Z2833,Z3954⟩⟩,⟨⟨⟨Z187,Z4088,Z187,Z187⟩,(R u92 Z1420 92),(R u48 (R u44 Z2236 44) 48),Z3301⟩,⟨Z612,Z1553,(R (R u48 Z2459 48) u64 64),Z3619⟩,⟨Z872,Z1747,(R Z2748 u125 125),Z3866⟩,⟨(R u70 Z1102 70),Z1958,Z2853,Z3978⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4108,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1454 u61 61),Z2311,Z3331⟩,⟨(R u70 Z667 70),Z1579,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3690⟩,⟨Z939,(R u44 Z1810 44),(R u50 Z2771 50),Z3902⟩,⟨(R u71 Z1152 71),(R u71 Z2004 71),Z2903,Z4013⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z4128 u107 107),(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1502 u26 26),(R u48 Z2341 48),Z3390⟩,⟨(R u71 Z714 71),Z1623,Z2679,Z3778⟩,⟨Z1013,Z1866,Z2809,Z3928⟩,⟨(R u57 Z1231 57),(R u57 Z2074 57),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4039,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 (R u90 Z1306 90) 92),(R u121 Z2096 121),Z3199⟩,⟨⟨(R u90 Z450 90),Z4135,(R u90 Z450 90),(R u90 Z450 90)⟩,Z1511,Z2363,Z3508⟩,⟨(R u71 Z727 71),(R u1 Z1649 1),Z2690,Z3787⟩,⟨Z1031,Z1881,Z2814,Z3934⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4074,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u92 Z1406 92),(R u44 Z2175 44),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z527,Z4164,Z527,Z527⟩,Z1538,Z2395,Z3591⟩,⟨(R u65 Z821 65),(R u50 Z1707 50),(R Z2722 u61 61),Z3835⟩,⟨(R u6 Z1073 6),(R u70 Z1935 70),Z2838,(R Z3960 u107 107)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4093,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1430,Z2285,(R Z3315 u112 112)⟩,⟨Z622,Z1565,(R u57 (R u50 Z2497 50) 57),Z3639⟩,⟨Z898,Z1768,(R u50 Z2754 50),Z3876⟩,⟨(R u7 Z1116 7),(R u7 Z1971 7),Z2863,Z3987⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4113 u107 107),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1477 u89 89) u125 125),(R Z2327 u125 125),Z3353⟩,⟨(R u70 Z677 70),Z1585,(R (R Z2616 u52 52) u59 59),Z3719⟩,⟨(R (R Z973 u28 28) u52 52),Z1837,Z2788,Z3910⟩,⟨Z1172,(R u48 Z2028 48),Z2910,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4045,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1322,(R u121 Z2109 121),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u90 Z463 90),Z4139,(R u90 Z463 90),(R u90 Z463 90)⟩,Z1516,(R Z2377 u112 112),Z3517⟩,⟨Z739,Z1661,(R Z2694 u114 114),Z3803⟩,⟨Z1037,Z1889,Z2819,Z3942⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4078,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u92 (R u90 Z1412 90) 92),(R u44 Z2226 44),(R (R Z3263 u123 123) u125 125)⟩,⟨Z584,Z1543,Z2424,Z3603⟩,⟨(R u65 Z834 65),Z1724,Z2730,Z3854⟩,⟨(R u70 Z1089 70),(R u70 Z1944 70),Z2843,Z3970⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4099,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1440,(R Z2300 u61 61),Z3319⟩,⟨Z633,Z1570,(R u121 Z2529 121),Z3645⟩,⟨Z907,Z1784,(R u50 Z2759 50),Z3880⟩,⟨(R u7 Z1127 7),(R u71 Z1993 71),(R (R Z2885 u52 52) u64 64),(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4119,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1481,(R u48 Z2331 48),Z3376⟩,⟨(R u7 Z694 7),(R (R Z1609 u28 28) u64 64),Z2636,Z3756⟩,⟨(R u92 Z982 92),(R Z1847 u108 108),(R Z2801 u114 114),Z3915⟩,⟨Z1193,(R Z2059 u112 112),(R u121 Z2942 121),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4064,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1347 u28 28) u59 59),(R Z2142 u58 58),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z484,Z4156,Z484,Z484⟩,(R u90 Z1520 90),(R u48 Z2383 48),Z3555⟩,⟨(R u48 Z758 48),(R u65 Z1679 65),(R Z2699 u114 114),Z3824⟩,⟨Z1045,(R Z1900 u69 69),Z2824,Z3950⟩⟩,⟨⟨⟨Z141,Z4085,Z141,Z141⟩,(R u92 (R u90 Z1416 90) 92),(R u44 Z2232 44),Z3295⟩,⟨(R Z602 u5 5),Z1547,(R u48 Z2437 48),Z3615⟩,⟨(R u50 Z849 50),(R Z1744 u114 114),Z2739,Z3861⟩,⟨(R u70 Z1097 70),(R u70 Z1950 70),Z2847,Z3974⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4103 u107 107),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1451 u61 61),Z2304,Z3325⟩,⟨Z656,Z1575,(R u50 Z2551 50),Z3668⟩,⟨Z928,Z1800,(R u50 Z2766 50),Z3884⟩,⟨(R u71 Z1144 71),(R u71 Z2000 71),Z2896,Z4009⟩⟩,⟨⟨⟨(R u1 Z379 1),(R Z4123 u107 107),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1491,Z2336,Z3384⟩,⟨(R u7 Z701 7),(R u92 Z1614 92),(R Z2645 u123 123),Z3763⟩,⟨(R u92 Z995 92),(R Z1851 u108 108),Z2806,(R Z3920 u107 107)⟩,⟨Z1213,(R u57 Z2067 57),(R u92 Z3096 92),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4068,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u92 (R u90 Z1402 90) 92),(R (R Z2166 u108 108) u122 122),Z3245⟩,⟨⟨Z503,Z4160,Z503,Z503⟩,(R u90 Z1526 90),(R u48 Z2390 48),Z3575⟩,⟨(R u1 Z795 1),Z1693,Z2706,Z3828⟩,⟨(R Z1054 u69 69),(R u6 Z1914 6),Z2834,Z3955⟩⟩,⟨⟨⟨Z188,Z4089,Z188,Z188⟩,(R u92 Z1421 92),(R u48 (R u44 Z2240 44) 48),Z3303⟩,⟨Z613,Z1555,Z2488,Z3620⟩,⟨(R u90 Z873 90),Z1748,(R Z2750 u125 125),Z3868⟩,⟨(R u70 Z1103 70),(R u7 Z1962 7),Z2854,Z3979⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4109,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1456,Z2317,Z3333⟩,⟨(R u70 Z668 70),Z1581,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3696⟩,⟨Z942,Z1826,Z2781,Z3903⟩,⟨(R u71 Z1153 71),Z2005,Z2906,Z4015⟩⟩,⟨⟨⟨(R u65 Z405 65),(R Z4129 u107 107),(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1506 u26 26),(R u48 Z2345 48),Z3443⟩,⟨(R u71 Z720 71),Z1637,Z2680,Z3780⟩,⟨Z1019,Z1869,Z2810,Z3930⟩,⟨(R u57 Z1232 57),(R u57 Z2076 57),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4042,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u92 (R u90 Z1307 90) 92),(R u121 Z2098 121),Z3200⟩,⟨⟨Z451,Z4136,Z451,Z451⟩,(R u90 Z1512 90),Z2365,Z3510⟩,⟨(R u71 Z729 71),(R u1 Z1653 1),Z2691,Z3789⟩,⟨Z1032,Z1883,Z2815,Z3936⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4075,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u92 Z1408 92),Z2181,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u44 Z534 44),Z4165,(R u44 Z534 44),(R u44 Z534 44)⟩,Z1539,Z2396,Z3593⟩,⟨(R u65 Z824 65),(R u50 Z1710 50),(R Z2725 u61 61),Z3837⟩,⟨(R u6 Z1074 6),(R u70 Z1938 70),Z2839,Z3962⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4096,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1433,Z2294,(R Z3316 u112 112)⟩,⟨Z625,Z1566,(R u57 Z2499 57),Z3641⟩,⟨Z902,Z1769,Z2755,Z3877⟩,⟨(R u7 Z1118 7),(R u7 Z1976 7),(R (R Z2880 u52 52) u64 64),Z3989⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4114,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1478 u125 125),(R Z2328 u125 125),Z3372⟩,⟨(R u70 Z679 70),Z1586,(R (R Z2618 u52 52) u59 59),Z3733⟩,⟨(R (R Z976 u28 28) u52 52),Z1838,Z2793,Z3912⟩,⟨Z1174,Z2034,(R u57 Z2927 57),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4046,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1344 u28 28) u59 59),(R Z2112 u107 107),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u90 Z466 90),Z4153,(R u90 Z466 90),(R u90 Z466 90)⟩,Z1517,(R Z2379 u112 112),Z3519⟩,⟨(R u48 Z749 48),(R u65 Z1670 65),(R Z2695 u114 114),Z3805⟩,⟨Z1039,Z1890,Z2820,Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4079,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u92 (R u90 Z1413 90) 92),(R u48 (R u44 Z2228 44) 48),Z3291⟩,⟨Z590,Z1544,(R (R Z2430 u107 107) u112 112),Z3611⟩,⟨(R u65 Z837 65),Z1730,Z2733,Z3858⟩,⟨(R u70 Z1091 70),(R u70 Z1946 70),Z2844,Z3971⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4100,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1445,(R Z2301 u61 61),Z3320⟩,⟨(R u6 Z641 6),Z1571,(R u121 Z2531 121),Z3651⟩,⟨Z913,(R Z1794 u107 107),(R u50 Z2760 50),Z3881⟩,⟨(R u7 Z1129 7),(R u71 Z1994 71),Z2886,(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4120,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1483,(R u48 Z2332 48),Z3378⟩,⟨(R u7 Z695 7),(R (R Z1610 u28 28) u64 64),(R Z2641 u123 123),Z3758⟩,⟨(R u92 Z985 92),Z1848,(R Z2802 u114 114),Z3916⟩,⟨Z1200,(R Z2061 u112 112),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),Z4027⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4065,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u92 Z1353 92),Z2150,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z490,Z4157,Z490,Z490⟩,Z1522,(R u48 Z2385 48),Z3559⟩,⟨(R Z789 u112 112),(R u65 Z1682 65),Z2700,Z3825⟩,⟨Z1048,(R Z1901 u69 69),Z2829,Z3952⟩⟩,⟨⟨⟨Z161,Z4086,Z161,Z161⟩,(R u92 (R u90 Z1417 90) 92),(R u48 (R u44 Z2234 44) 48),Z3297⟩,⟨Z609,Z1549,(R u48 (R u44 Z2442 44) 48),Z3616⟩,⟨(R u50 Z858 50),(R Z1745 u114 114),Z2745,Z3862⟩,⟨(R u70 Z1099 70),(R u70 Z1951 70),Z2849,Z3976⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4104,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1452 u61 61),Z2306,Z3327⟩,⟨(R u70 Z661 70),Z1576,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3670⟩,⟨Z935,(R u44 Z1801 44),Z2768,Z3885⟩,⟨(R u71 Z1148 71),(R u71 Z2002 71),Z2898,Z4010⟩⟩,⟨⟨⟨(R u1 Z385 1),(R Z4126 u107 107),(R u1 Z385 1),(R u1 Z385 1)⟩,Z1496,Z2337,Z3385⟩,⟨(R u7 Z704 7),(R u92 Z1618 92),(R Z2646 u123 123),Z3775⟩,⟨Z1000,Z1852,Z2807,Z3922⟩,⟨Z1214,(R u57 Z2070 57),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4071,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u92 (R u90 Z1403 90) 92),(R (R Z2167 u108 108) u122 122),Z3246⟩,⟨⟨(R Z522 u107 107),Z4161,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1531,(R u48 Z2392 48),Z3577⟩,⟨(R u1 Z798 1),(R u50 Z1696 50),Z2710,Z3829⟩,⟨Z1057,(R u6 Z1918 6),Z2835,Z3956⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4090,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u92 Z1426 92),(R u48 (R u44 Z2241 44) 48),Z3305⟩,⟨Z616,Z1562,(R u57 (R u50 Z2490 50) 57),Z3625⟩,⟨(R u90 Z876 90),Z1754,(R Z2751 u125 125),Z3873⟩,⟨Z1105,(R u7 Z1965 7),Z2855,Z3980⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4110,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1457,(R Z2323 u125 125),Z3335⟩,⟨(R u70 Z670 70),Z1582,Z2594,Z3710⟩,⟨Z945,Z1828,Z2782,Z3904⟩,⟨(R u71 Z1155 71),Z2011,Z2907,Z4017⟩⟩,⟨⟨⟨(R u65 Z412 65),(R Z4130 u107 107),(R u65 Z412 65),(R u65 Z412 65)⟩,(R u90 Z1508 90),Z2360,Z3454⟩,⟨(R u71 Z721 71),Z1640,Z2681,Z3783⟩,⟨Z1022,(R Z1874 u5 5),Z2811,Z3931⟩,⟨(R u57 Z1234 57),(R u57 Z2080 57),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4036⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
