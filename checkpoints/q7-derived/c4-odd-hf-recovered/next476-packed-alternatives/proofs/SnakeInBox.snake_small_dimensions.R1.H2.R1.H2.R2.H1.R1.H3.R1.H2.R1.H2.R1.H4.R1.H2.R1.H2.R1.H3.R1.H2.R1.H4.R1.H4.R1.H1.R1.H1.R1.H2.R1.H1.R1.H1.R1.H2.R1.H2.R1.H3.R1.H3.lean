import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2474881 : Store4 := (node (node (node (node (node (lf 548869) (lf 0x25406a01700b0056022) (lf 62127843434569) (lf 3227925)) (node (lf 1302673) (lf 1499191) (lf 68725718605853) (lf 10201636888)) (node (lf 0x3800c8058028008) (lf 8523341883) (lf 59380809351242) (lf 12482723857)) (node (lf 2214846489) (lf 0x73835c18e0c3) (lf 0x7883b41d20d1) (lf 0x7302d80cc036))) (node (node (lf 73733) (lf 7315234859) (lf 5839151171) (lf 3309863)) (node (lf 1319057) (lf 3825655833) (lf 69825364451407) (lf 15436128358)) (node (lf 0x23403a00f0070036012) (lf 0x7f82fc16e0af) (lf 68726792478797) (lf 16643981329)) (node (lf 93469629776035) (lf 0x7483641a20c9) (lf 8389492796) (lf 0x6b03200ac048))) (node (node (lf 1630343) (lf 4228243499) (lf 51682885648406) (lf 3309887)) (node (lf 1946361877) (lf 33539064487979) (lf 811043) (lf 1474567)) (node (lf 6241394717) (lf 5033746499) (lf 0x7e83c41da0ad) (lf 0x7c02600f0018)) (node (lf 0x49806c02e014009c044006) (lf 0x75836c19a0cb) (lf 0x8083fc1fa0f1) (lf 15034171482))) (node (node (lf 1286289) (lf 7583703081) (lf 1794139) (lf 3211615)) (node (lf 87421443301523) (lf 8389107771) (lf 56631426072614) (lf 16107044871)) (node (lf 6375612447) (lf 0xcc0640314184084) (lf 17114685615) (lf 12483723322)) (node (lf 0x380148098048008) (lf 14027432133) (lf 3350935) (lf 0x7e03980f8066)))) (node (node (node (lf 0x204042011004800c004) (lf 0x7582b41560a3) (lf 0x70834419e0c9) (lf 3195163)) (node (lf 1433735) (lf 0x3e01c00dc064026) (lf 0x7083741b60cd) (lf 1474693)) (node (lf 0x6c82e4132097) (lf 8523341871) (lf 0x6c035818809402a) (lf 14362001425)) (node (lf 0x70828413a099) (lf 1646665) (lf 679987) (lf 0x7e02d80f8036))) (node (node (lf 1122437) (lf 4094009381) (lf 6241804357) (lf 3244331)) (node (lf 1812111379) (lf 8120639529) (lf 0x2bc05f02d015809c01e) (lf 16107217008)) (node (lf 0x6d8274136093) (lf 0xfe05f82d815c09e) (lf 7584194605) (lf 17046683665)) (node (lf 0x24802c0140094044004) (lf 0x1d00d8068032418c088) (lf 17249050845) (lf 0x7503200d4048))) (node (node (lf 0x420090028008002400c004) (lf 1450159) (lf 0x6c035c18c096) (lf 3162443)) (node (lf 99516339658901) (lf 0x3e01e00ec05401a) (lf 7181459491) (lf 12483354682)) (node (lf 0xb803c0100074034014) (lf 13356277955) (lf 17114734827) (lf 0x5b02a006c028)) (node (lf 0x7382a414e0a3) (lf 0xea06703301960c2) (lf 0x8083e41e20e1) (lf 0x7c03680f005a))) (node (node (lf 1679493) (lf 0x7882c415a0a9) (lf 0x5c02d814809401a) (lf 3178861)) (node (lf 0x6b827c132097) (lf 8389107741) (lf 0x74039c18c0a6) (lf 16912449543)) (node (lf 4228112407) (lf 56629748359235) (lf 0xfe078039819c0ae) (lf 1835188)) (node (lf 0x7482e41520a5) (lf 1695823) (lf 3178765) (lf 0x7e03a80f806a)))) (node (node (node (lf 1204359) (lf 0x7582ec15e0ab) (lf 0x7883841a20cd) (lf 3277089)) (node (lf 1695919) (lf 0x5f82e416e097) (lf 0x7e83741b609d) (lf 13422862408)) (node (lf 0x1b00b8050026412c088) (lf 69823216705567) (lf 0x7603ac1940aa) (lf 1835025)) (node (lf 2617548835) (lf 43985364631560) (lf 2072757) (lf 0x6d02e80b403a))) (node (node (lf 1105927) (lf 12684992683) (lf 6174687300) (lf 3309873)) (node (lf 3422773267) (lf 0x5c82dc16a099) (lf 0x10007083701b00d0) (lf 16912523388)) (node (lf 0x6d82ec136093) (lf 4094042145) (lf 8389500973) (lf 0x5b026006c018)) (node (lf 99517413531813) (lf 50033081278531) (lf 0x10007e83b01b80bc) (lf 0x6d03580b4056))) (node (node (lf 237585) (lf 12819226791) (lf 0x7c83841b20d7) (lf 3342667)) (node (lf 47830433718291) (lf 0x5f82ec15609b) (lf 7315431461) (lf 14362402902)) (node (lf 12684894365) (lf 1613893) (lf 16175128783) (lf 15033761832)) (node (lf 0x7382dc14e0a3) (lf 5436448837) (lf 3162371) (lf 15705309290))) (node (node (lf 0xcc0560270120084) (lf 3691405347) (lf 14765744282) (lf 3187075)) (node (lf 0x6b82dc12e093) (lf 0x7e82f41760ad) (lf 0x74839c1920a9) (lf 10200743953)) (node (lf 10805829787) (lf 56630687883331) (lf 7584186416) (lf 16644472952)) (node (lf 0x1d00b80548298148088) (lf 6375989323) (lf 3293453) (lf 0x7f03c00fc070)))) (node (node (node (lf 1597587) (lf 1417261) (lf 745555) (lf 3309861)) (node (lf 270353) (lf 0x5c02dc14c096) (lf 0xfc070037419809c) (lf 14630821978)) (node (lf 32437539397651) (lf 0x5f82ec16e09f) (lf 62129722712109) (lf 15704342545)) (node (lf 2886000675) (lf 0x7483641920c7) (lf 0x10007c83a01b00b8) (lf 0x7802e80e003a))) (node (node (lf 581639) (lf 3288719403) (lf 6174572564) (lf 3277107)) (node (lf 84672462880915) (lf 0xf805c82d8150098) (lf 0x10007083601a00a0) (lf 1105937)) (node (lf 1946378261) (lf 34088618950688) (lf 0x7883b41d60ad) (lf 15033630744)) (node (lf 56628003282983) (lf 0x29406a0270130096042) (lf 8523595838) (lf 0x7803580e0056))) (node (node (lf 368669) (lf 3288719401) (lf 0x708364192099) (lf 3342673)) (node (lf 47830836371475) (lf 0x5f02ec15409a) (lf 7248314404) (lf 15435874311)) (node (lf 1302559) (lf 5167980613) (lf 17114685671) (lf 0x7c02a00f0028)) (node (lf 26940786663461) (lf 7315628109) (lf 3227907) (lf 17047486590))) (node (node (lf 385055) (lf 0x26403a01b00cc044012) (lf 1810525) (lf 1106053)) (node (lf 0x1ac0b604f025c124086) (lf 1564735) (lf 0xf807803a41cc0a8) (lf 1474577)) (node (lf 12819095703) (lf 0x6b832418e0c3) (lf 17248952553) (lf 0x6402d8090036)) (node (lf 58827831877675) (lf 13893198023) (lf 3244303) (lf 58827831877675))))) (node (node (node (node (lf 286739) (lf 0x5d82bc15a0ab) (lf 0x2a00510270130090010) (lf 3277077)) (node (lf 1433745) (lf 34638307680295) (lf 8389369933) (lf 11274616837)) (node (lf 0x38010006402c008) (lf 4228309039) (lf 59380809351210) (lf 12483436602)) (node (lf 2214830105) (lf 0x73835c19e0c7) (lf 0x2000f107603a01a00b0) (lf 0x7502d80d4036))) (node (node (lf 172037) (lf 3288703013) (lf 5839151123) (lf 3326247)) (node (lf 1450129) (lf 8120639543) (lf 69825364451359) (lf 15704342533)) (node (lf 0x23405a00f0070036012) (lf 0x7f82fc16e09f) (lf 68726792478765) (lf 16644186232)) (node (lf 1351717) (lf 0x1b00d00648318188088) (lf 8389361724) (lf 0x6d03200b4048))) (node (node (lf 1122313) (lf 4228243495) (lf 47834259308566) (lf 3350935)) (node (lf 0x22801c00c0054024004) (lf 0x7c03c01d80c805401a) (lf 7181492323) (lf 1474695)) (node (lf 4093878293) (lf 5570617411) (lf 0xfc07803b41d40cc) (lf 0x7e02600f8018)) (node (lf 0x4980cc02e014009c044006) (lf 0x6d833c1960c3) (lf 0x8083fc1fa0e1) (lf 0x7303680cc05a))) (node (node (lf 1679505) (lf 0x4c00e003101700b0050010) (lf 52233044189259) (lf 3277151)) (node (lf 0x5b826412e093) (lf 68723570860077) (lf 6912786470) (lf 16107233392)) (node (lf 2080595991) (lf 0x660314184084) (lf 17114652879) (lf 13423247432)) (node (lf 0x3801800a404c008) (lf 14832738501) (lf 3178761) (lf 0x7f03980fc066)))) (node (node (node (lf 1204357) (lf 0x7582ec15a0ab) (lf 0x7883841a20cf) (lf 3244315)) (node (lf 1695879) (lf 0x3e01c00dc064016) (lf 0x7e83841ba0db) (lf 12214902838)) (node (lf 0x1700a004c8258128088) (lf 8523341855) (lf 58830449360938) (lf 14362484822)) (node (lf 0xa104f0270130090) (lf 44535120453701) (lf 6577340466) (lf 0x7f02d80fc036))) (node (node (lf 1220741) (lf 7315234853) (lf 6241804309) (lf 3260715)) (node (lf 3422724115) (lf 8120639513) (lf 0x2bc07e02f816809c01e) (lf 16643981317)) (node (lf 0x6d82ec13a09b) (lf 4228358193) (lf 68727060930637) (lf 17046839422)) (node (lf 95119098552483) (lf 0x1d00d80680324188088) (lf 0x8083f41ba0bd) (lf 0x7c03200f0048))) (node (node (lf 0x6482a4132089) (lf 11745452199) (lf 0x6c035c18c096) (lf 3195211)) (node (lf 0xb404e0254124084) (lf 0x3c01d80c805401a) (lf 7315677253) (lf 13422362631)) (node (lf 10805813403) (lf 13624713411) (lf 16175161551) (lf 0x5d02a0074028)) (node (lf 0x5b82bc1520a7) (lf 5167996997) (lf 0x10107f03f01f00f0) (lf 0x7e03680f805a))) (node (node (lf 1417373) (lf 0xb105702b0150090) (lf 0x5e02d814809401a) (lf 3342701)) (node (lf 0x6b82dc132097) (lf 0x27807c01e80e805801c) (lf 0x7883a41ce0c9) (lf 16912539772)) (node (lf 6375596055) (lf 56630151028807) (lf 0xfe075039819c0ae) (lf 15436513382)) (node (lf 0x5c82c4152089) (lf 5436465223) (lf 3195149) (lf 0x7f03a80fc06a)))) (node (node (node (lf 1335431) (lf 0x7582ec1560a3) (lf 0x7883841a20c9) (lf 3178789)) (node (lf 0xce0570278120086) (lf 0x5f82dc14e097) (lf 0x7e83841ba0cd) (lf 14362001413)) (node (lf 0x1b00b80500264128088) (lf 69823216672815) (lf 1941613) (lf 1835153)) (node (lf 2885984291) (lf 43985364615176) (lf 16913465524) (lf 15033909306))) (node (node (lf 73735) (lf 11879686309) (lf 6174687252) (lf 3162419)) (node (lf 0xa403200d0058028013) (lf 0x7c82e416e0b5) (lf 0xe106e03601a00a0) (lf 17046683653)) (node (lf 0xba04f0270136092) (lf 34088887451696) (lf 0x5b00f807003681a809802c) (lf 0x5d0260074018)) (node (lf 1368103) (lf 58829979639883) (lf 2089087) (lf 15034138710))) (node (node (lf 368657) (lf 1433767) (lf 0x7083641ae099) (lf 3178833)) (node (lf 47830836387863) (lf 0x5f02f01760aa) (lf 7248560196) (lf 14630838362)) (node (lf 14832378013) (lf 4899512387) (lf 16175128751) (lf 0x7302a00cc028)) (node (lf 0x7382dc15e0a7) (lf 6241787981) (lf 3187075) (lf 16107962480))) (node (node (lf 253969) (lf 3691405331) (lf 0x6e036c19409a) (lf 3219847)) (node (lf 0x6b82dc13e097) (lf 0x7e82f417609d) (lf 0x7c83c41d20c9) (lf 10201735192)) (node (lf 12819112095) (lf 56630687948871) (lf 62129655382064) (lf 16912908412)) (node (lf 0x1d00b805802a414c088) (lf 6375989319) (lf 3326221) (lf 0x7e03e00f8078)))) (node (node (node (lf 1597603) (lf 3288703019) (lf 680003) (lf 3162407)) (node (lf 401425) (lf 0x5f02dc14c096) (lf 52232909938767) (lf 1835013)) (node (lf 50031738724379) (lf 0x7f82fc1760b7) (lf 8389501035) (lf 15704662122)) (node (lf 3422871587) (lf 0x7483441920c5) (lf 2072701) (lf 0x7c02e80f003a))) (node (node (lf 1122439) (lf 3288719399) (lf 1761367) (lf 3309875)) (node (lf 1220629) (lf 0xf805c82d0150098) (lf 843875) (lf 1187975)) (node (lf 6241361947) (lf 32989107322912) (lf 0x7e83b41d60cd) (lf 0x7302600cc018)) (node (lf 56628540153895) (lf 0x29406a02d013809804b) (lf 8523595838) (lf 0x7c03580f0056))) (node (node (lf 630813) (lf 7583703087) (lf 0xf807003641ac098) (lf 3195229)) (node (lf 47832446984211) (lf 1548349) (lf 1892455) (lf 15436144742)) (node (lf 2214846491) (lf 5167980613) (lf 15772475599) (lf 0x7e02a00f8028)) (node (lf 22542605918217) (lf 14027432139) (lf 3260675) (lf 0x7503980d4066))) (node (node (lf 647199) (lf 12685090997) (lf 6241869901) (lf 1187845)) (node (lf 1253401) (lf 4228341815) (lf 0xf807483981900a8) (lf 1474705)) (node (lf 0xbe050027c134096) (lf 0x73832418e0c3) (lf 16175145169) (lf 0x6b02d80ac036)) (node (lf 58827831894059) (lf 1695947) (lf 3260687) (lf 58827831894059))))) (node (node (node (node (lf 548883) (lf 0x7582bc15a0ab) (lf 0x2a00700288138098010) (lf 3277079)) (node (lf 1695889) (lf 34638307680279) (lf 8389369885) (lf 11275378728)) (node (lf 0x380100064028008) (lf 4228309023) (lf 0x6c035818809402a) (lf 13422362641)) (node (lf 0x24002100f0070030010) (lf 0x1cc0ce064031c184086) (lf 811091) (lf 0x7802d80e0036))) (node (node (lf 303109) (lf 4094042157) (lf 6107586627) (lf 3162411)) (node (lf 1712273) (lf 66524279136297) (lf 69825364418639) (lf 15704563818)) (node (lf 0x23405a01d0070036012) (lf 0xbf05d02d815c09e) (lf 8389533805) (lf 16912449553)) (node (lf 2751766563) (lf 0x1d00d00648318188088) (lf 68726725247036) (lf 15034024008))) (node (node (lf 40134926082057) (lf 11879702695) (lf 14497276102) (lf 3162439)) (node (lf 99516071190675) (lf 0x3e01e00ec06402a) (lf 6913024067) (lf 12214919222)) (node (lf 6241361941) (lf 6644392003) (lf 0xfc07803b41d40ac) (lf 0x7f02600fc018)) (node (lf 96218610196643) (lf 0x75836c19e0cb) (lf 0x8083fc1e20e1) (lf 0x7503680d405a))) (node (node (lf 1286277) (lf 97318524526761) (lf 0x5e02e016c0a404a) (lf 3318163)) (node (lf 0x6b826412e093) (lf 68723570860061) (lf 56631426072614) (lf 16643981319)) (node (lf 4228112411) (lf 0x66032018a084) (lf 17114652847) (lf 14362771542)) (node (lf 0x3801800a4048008) (lf 15906480325) (lf 3211529) (lf 0x7803a80e006a)))) (node (node (node (lf 1335429) (lf 0x5d82bc1560a3) (lf 0x70834419a0c9) (lf 3277083)) (node (lf 1433759) (lf 0x3801b80c804c016) (lf 0x7083741b609d) (lf 12482723845)) (node (lf 0x1b00a004c8258128088) (lf 69823216705591) (lf 15906726091) (lf 14630469649)) (node (lf 0xe00508278138090) (lf 43985364631620) (lf 2072825) (lf 0x6402e809003a))) (node (node (lf 1351813) (lf 7315365933) (lf 5570600981) (lf 3309867)) (node (lf 1812127763) (lf 66524279021593) (lf 0x2bc07e02f815809c01e) (lf 16644087928)) (node (lf 0x6d827c136093) (lf 4228325425) (lf 68727060930605) (lf 92369177608216)) (node (lf 99517145063587) (lf 1663051) (lf 16980484285) (lf 0x7e03200f8048))) (node (node (lf 0x150098048022410c084) (lf 12819226795) (lf 14430027926) (lf 3244363)) (node (lf 1237015) (lf 0x5f82f417609b) (lf 7315677221) (lf 13422878792)) (node (lf 12684861595) (lf 13624729795) (lf 16175161519) (lf 0x6b02a00ac028)) (node (lf 0x7382dc1520a7) (lf 6241755211) (lf 0x10107f03f01f00e0) (lf 0x7f03680fc05a))) (node (node (lf 1679517) (lf 0xf005882b8158090) (lf 0x6e836c19609b) (lf 3285391)) (node (lf 0x5b827c12e093) (lf 0x5e82ec16a0ad) (lf 0x7883a41ce0a9) (lf 17046683655)) (node (lf 6375858207) (lf 56630687899719) (lf 1974385) (lf 15704948842)) (node (lf 0x1700b00548298148088) (lf 6376005711) (lf 3244301) (lf 0x7c03c00f0070)))) (node (node (node (lf 1597575) (lf 0xba05702b01560a2) (lf 0x1e00d10670330190090) (lf 3195173)) (node (lf 1187857) (lf 0x5f02e016e0a6) (lf 0x7e83841ba09d) (lf 14362386518)) (node (lf 1269787) (lf 0x4f80fc03f01d00d805c01e) (lf 7584194667) (lf 15435874321)) (node (lf 3422855203) (lf 0x74832418e0c5) (lf 2039929) (lf 0x7302e80cc03a))) (node (node (lf 188423) (lf 12684992677) (lf 5503483924) (lf 3195187)) (node (lf 10134659219) (lf 0x5c82dc152099) (lf 0x10007083701b00a0) (lf 17046741118)) (node (lf 0xda04f0270136092) (lf 34088887451680) (lf 0x7e83c41da0eb) (lf 0x640260090018)) (node (lf 30239321546787) (lf 58829979607107) (lf 1040478) (lf 0x7303580cc056))) (node (node (lf 630801) (lf 1564847) (lf 0x6c835c192099) (lf 3211601)) (node (lf 47832447000599) (lf 0x5f02f017609a) (lf 7248560164) (lf 1835015)) (node (lf 14832345237) (lf 5167947843) (lf 17114734799) (lf 0x7502a00d4028)) (node (lf 0x1cc0ae054029c144086) (lf 6241755205) (lf 3195139) (lf 16644833400))) (node (node (lf 385041) (lf 3959840803) (lf 0x6e036c19409a) (lf 1105925)) (node (lf 0x16c09e04c025c124086) (lf 0xfc05e82e815809c) (lf 0x7883a41920a9) (lf 11274616849)) (node (lf 10671579287) (lf 0x5180ac04e024011c084006) (lf 7583957040) (lf 17047126142)) (node (lf 0x1d00b805802a4148088) (lf 14027448523) (lf 3162383) (lf 0x7f03e00fc078)))) (node (node (node (lf 0xc2051024810c084) (lf 3020251173) (lf 679955) (lf 3211559)) (node (lf 663569) (lf 1515577) (lf 69825364451415) (lf 1835141)) (node (lf 50031738740763) (lf 0x7f82fc1760af) (lf 7315742797) (lf 16107044881)) (node (lf 11476967587) (lf 0x7483641920c5) (lf 68726792364093) (lf 0x7e02e80f803a))) (node (node (lf 1237127) (lf 4228259887) (lf 52232641470535) (lf 3277117)) (node (lf 1677893651) (lf 1531963) (lf 876643) (lf 10201653272)) (node (lf 2214830101) (lf 4765294659) (lf 0x7e83b41d60ad) (lf 0x7502600d4018)) (node (lf 56628540137507) (lf 0x6d833c19a0cb) (lf 17249067199) (lf 0x7e03580f8056))) (node (node (lf 630829) (lf 62125695672361) (lf 0xf806c8358190098) (lf 3342685)) (node (lf 47832447049751) (lf 4094124077) (lf 6913015878) (lf 15704342535)) (node (lf 2214846487) (lf 598085) (lf 15772475567) (lf 0x7f02a00fc028)) (node (lf 26940786663433) (lf 13758980293) (lf 3293443) (lf 0x7803980e0066))) (node (node (lf 647215) (lf 12685058213) (lf 8389369947) (lf 1089553)) (node (lf 18143619768341) (lf 4228341807) (lf 1925227) (lf 12214255633)) (node (lf 1318945) (lf 0x6b833c1920c7) (lf 16175145137) (lf 0x6d02d80b4036)) (node (lf 58827831861283) (lf 1695943) (lf 3293455) (lf 58827831861283))))) (node (node (node (node (lf 548899) (lf 0x5d82b41560a3) (lf 0x2a00700288130090010) (lf 3162395)) (node (lf 1302663) (lf 30239992635415) (lf 0x2b807c02e816809801c) (lf 1474565)) (node (lf 0x6c8284132097) (lf 8523341879) (lf 59380809154602) (lf 13422960712)) (node (lf 0x70828413e099) (lf 0x1cc0d6067031c184086) (lf 811059) (lf 0x7c02d80f0036))) (node (node (lf 565253) (lf 7315267629) (lf 6107586579) (lf 3195179)) (node (lf 1543675923) (lf 66524279136281) (lf 69825364418591) (lf 16107044869)) (node (lf 0x6d827c13a09b) (lf 0xfe05f82e815c09e) (lf 7584194637) (lf 16912621692)) (node (lf 3020234789) (lf 0x1d00d80648318188088) (lf 68726725247036) (lf 0x7303200cc048))) (node (node (lf 0x420090018008002400c004) (lf 12819243183) (lf 14497276054) (lf 3227975)) (node (lf 99516339626131) (lf 0x3e01e00ec06401a) (lf 6913024035) (lf 12482723847)) (node (lf 6241624093) (lf 0xc40520250118088043) (lf 16175161575) (lf 12080971816)) (node (lf 0x5b82a414e0a3) (lf 0x75836c1960c3) (lf 0x8083f41e20e1) (lf 0x7803680e005a))) (node (node (lf 1417349) (lf 0x7882c415e0a9) (lf 0x5e02e016c0a401a) (lf 3342687)) (node (lf 0x5b827c132097) (lf 8389107757) (lf 15503777959) (lf 16644104312)) (node (lf 6375596059) (lf 1630279) (lf 0xf0075039819c0ae) (lf 14631207002)) (node (lf 0x7482e41520a7) (lf 0x1d80dc06803341940c4) (lf 3227913) (lf 0x7c03a80f006a)))) (node (node (node (lf 1597573) (lf 0x7582bc1560a3) (lf 0x78834419a0c9) (lf 3211553)) (node (lf 1695903) (lf 0x3e01c00dc04c016) (lf 0x7e83741b60cd) (lf 12483338298)) (node (lf 0x1b00b804c8258128088) (lf 69823216705583) (lf 15772246187) (lf 14630920282)) (node (lf 1335331) (lf 40136872591368) (lf 2039989) (lf 0x6b02e80ac03a))) (node (node (lf 1613957) (lf 11611234469) (lf 6241689621) (lf 3211569)) (node (lf 3422740499) (lf 0x5c82dc16a0a9) (lf 0x8083841ba0d9) (lf 16912449541)) (node (lf 0x6d82ec13e09b) (lf 4094107697) (lf 8389501005) (lf 12080840728)) (node (lf 99517413499043) (lf 58829979623499) (lf 16980353213) (lf 0x7f03200fc048))) (node (node (lf 0x1900a8048022410c084) (lf 1433771) (lf 0x7083641ae0c9) (lf 3293515)) (node (lf 30238247673875) (lf 0x5e82ec15609b) (lf 6644342821) (lf 14362001415)) (node (lf 14832345243) (lf 0x6503181880c3) (lf 17114734823) (lf 0x6d02a00b4028)) (node (lf 0x7382bc14e0a3) (lf 7315497035) (lf 0x10107e03e01e00e0) (lf 15436873830))) (node (node (lf 1679533) (lf 3959873587) (lf 14765744330) (lf 3252619)) (node (lf 0x6b827c12e093) (lf 0x5e82ec16a09d) (lf 0x7c83a41ce0c9) (lf 17046757502)) (node (lf 0xbc03e010007c034016) (lf 56630151012419) (lf 7584186448) (lf 16107602032)) (node (lf 0x1d00b00548298148088) (lf 5302214727) (lf 3260685) (lf 0x7e03c00f8070)))) (node (node (node (lf 1335443) (lf 0xea05702b01560a2) (lf 712787) (lf 3227941)) (node (lf 139273) (lf 0x5f02e016e096) (lf 0xfc06e836819809c) (lf 14630469637)) (node (lf 0xf8074036013) (lf 0x5f82ec16e0af) (lf 68727060930667) (lf 15436226662)) (node (lf 6644080675) (lf 0x7483441920c7) (lf 16711884985) (lf 0x7502e80d403a))) (node (node (lf 319495) (lf 0x1d80bc05802b41540a4) (lf 50583038361620) (lf 3227955)) (node (lf 10403111059) (lf 0x5c82d4152099) (lf 0x10007083701a00a0) (lf 1187847)) (node (lf 1286173) (lf 34088887386144) (lf 0x7883b41d60cd) (lf 0x6b02600ac018)) (node (lf 56627600613411) (lf 0x29405a0270130096042) (lf 1040446) (lf 0x7503580d4056))) (node (node (lf 368645) (lf 1450033) (lf 0x7c83841b20c9) (lf 3244369)) (node (lf 30238650327059) (lf 0x5e02ec15409a) (lf 6577225764) (lf 1835143)) (node (lf 14832607389) (lf 565315) (lf 17114734767) (lf 0x7802a00e0028)) (node (lf 1384489) (lf 7315497029) (lf 3219847) (lf 16913268860))) (node (node (lf 647185) (lf 3959840787) (lf 14698496154) (lf 1089543)) (node (lf 0x1ac09e04c025c124086) (lf 0xfc05e82d015809c) (lf 0xf807803a41cc0c8) (lf 11275477032)) (node (lf 12819095707) (lf 0x5180cc04e024011c084006) (lf 62129655382064) (lf 0x5d02d8074036)) (node (lf 1400875) (lf 1712335) (lf 3211535) (lf 0x7f03f00fc07c)))) (node (node (node (lf 1089541) (lf 4094009387) (lf 6107619411) (lf 3227943)) (node (lf 1187977) (lf 3825655849) (lf 52232909938719) (lf 15435874309)) (node (lf 50031738707987) (lf 0x7f82fc17609f) (lf 7315742765) (lf 16107315312)) (node (lf 11476983971) (lf 0x74832418a089) (lf 8389492828) (lf 0x7f02e80fc03a))) (node (node (lf 1368199) (lf 3154468903) (lf 51682885648454) (lf 3162431)) (node (lf 1946329107) (lf 34638710399027) (lf 811075) (lf 11275395112)) (node (lf 4093911069) (lf 5033730115) (lf 0x7e83c41da0cd) (lf 0x7802600e0018)) (node (lf 56628540203047) (lf 0x6d83341960c3) (lf 17181958334) (lf 0x7f03580fc056))) (node (node (lf 0x21804c0160070020004) (lf 7583703085) (lf 0xf80700364190098) (lf 3162463)) (node (lf 0x45806c01e00c005c024006) (lf 4094124061) (lf 6913015846) (lf 15704580202)) (node (lf 4228128799) (lf 630853) (lf 17114685647) (lf 12215287862)) (node (lf 26940786647049) (lf 14832738507) (lf 3326211) (lf 0x7c03980f0066))) (node (node (lf 0x21c04e0170078020006) (lf 0xbc05c02d4148094) (lf 6241869853) (lf 1187973)) (node (lf 0x38010006402c014) (lf 4228341791) (lf 59930565173323) (lf 12215001142)) (node (lf 2214846493) (lf 0x73835c1920c7) (lf 0x8083c41da0e9) (lf 15033876534)) (node (lf 0x25403a01700b0056022) (lf 1712209) (lf 3326223) (lf 0x25403a01700b0056022))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d223fcc2a30ebd 0x17dc03f47498552 0x175433985f68ff7 0x6fc3fec00900fe) (w 0xf0c1a747ff837a 0x200e1bf84449003 0x11ba402c30d0b6d 0x14ec0384807878a)) (q (w 0x19c4329453b8a7a 0x19c42f448098c92 0x202e004805f0ba2 0x22406c3c70a21) (w 0x175c2f545d18ba2 0x17de2fb85eb80be 0xa22407c48f00e1 0xd5c26948118376))) (q (q (w 0x205609884709027 0x205e06e80db0ffd 0x24a40cc4bd0a15 0x146c280481b84aa) (w 0x1454281481d897a 0xff440d481f897a 0x208611c81fe9037 0x175c2ea84bf0011)) (q (w 0x208e20c858a8baf 0x135a412c4bb09a9 0x19b4315482786ba 0x106421a462b8c1a) (w 0x126c1b9843e9053 0x19bc323482b883e 0x20b61b984dc8c8f 0x135a30fc66f0c3d)))) (q (q (q (w 0x9c012882f8976 0xdae1b584dc9063 0x20a2419c2af0531 0xa62414c0270046) (w 0xe042264835839a 0x20e617085a2906f 0x9c01184170869 0x20f629288249077)) (q (w 0x181a304c6730c11 0xdfc22546078ce2 0x21062a08070907f 0x24a421c36709b9) (w 0x734419484584a2 0x212618d82d4908f 0x1382425c4bb09bd 0x213e1b6884d8976))) (q (q (w 0x2102428c4bb09b9 0x20c434f453f8a7e 0x214e292859e9083 0x17fa42ac13108ed) (w 0x199c2f0c07f0bc2 0x197e338865e8bff 0x168242bc3ed0b69 0x216e17088598a4a)) (q (w 0x130c42ec36d09b9 0x218618385b890bf 0x1a4a431c1b30531 0xc1c2db48659076) (w 0x21a628d86a290cf 0x7c2435c37d0895 0x158c049486d838a 0x21be33d86750aca))))) (q (q (q (q (w 0x4ca407c491101d 0x11bc22680b70922 0xf8c1b1487188ee 0x21d60e681f290e7) (w 0x21de1a583dd06c5 0x134a324c6710c91 0x145c2cf487986ba 0x12f428d887890f7)) (q (w 0x8a4405487d8e36 0x162c26a85a5032a 0xd7c1ab80c1017a 0x12f428d84310866) (w 0x116438586f3082e 0x126443e8707089e 0x254031806108f2 0x1c6c39386b70cf6))) (q (q (w 0x21f628d859e8b4b 0x174243fc36d087d 0xeb440e45d18ba6 0x11f438785d388de) (w 0x1c6c393851b0b3e 0x17a402f45a58b4a 0x220628a88788bd3 0x16fa441c5c10b7d)) (q (w 0x164437d48858636 0x11322d2c5a5110f 0xf3c1db4889819a 0x402445c50b0a06) (w 0x88c199488d817a 0x17dc03f488f8452 0x175633985d48bef 0x134a448c0090c3a)))) (q (q (q (w 0x225625e88938a2a 0x202a44bc26f0b15 0x19ec04a80bd0182 0x146c2d048998d6e) (w 0x227620d88989137 0x12f428e835f09a5 0x106c20e880a913f 0x228e13b858a9143)) (q (w 0x134a452c2fb0515 0x9bc145435b86b6 0x22a61e48476914f 0x13a2455c4bd09a9) (w 0x105c2c548ad83a2 0x22c620b8432915f 0x10c2459c3670749 0xd7421848b5882e))) (q (q (w 0x22e61308570916f 0x220245dc0d50881 0x105c2204881897a 0x22fe2c78722917b) (w 0x21fa460c2db0b45 0x6f426f48c3882e 0x6ec26f48c58976 0x232628984d2918f)) (q (w 0x1372465c2d50e05 0x12ec38b48cd8986 0x1c6a468c4eb119f 0x153c2a487170986) (w 0x235629285a691a7 0x134a46bc4790b45 0xe8c38348d98a4a 0x6409888a891b7)))))) (q (q (q (q (q (w 0x1326264858a91bb 0x221c0308063092d 0x23861b6844291bf 0x1fa471c8530e3d) (w 0x205c14445f98bf2 0x15642d248e58516 0x22ae28a88aa91cf 0x16da474c36d10a1)) (q (w 0x106445b48eb8602 0x23be1c0844491db 0x232a478c49d0b69 0x1c6a465c2f90602) (w 0x162a479c51b0a8e 0x122c38948f58976 0xbe42db48f791be 0x23ee1ae838c91f3))) (q (q (w 0x1c9a47ec35d0871 0x11e447b88ff90a6 0x12ec29288789203 0x2416292856e9207) (w 0x22a600c80b71151 0x1112444c3671111 0x234c26e83670b4a 0x1c7c2a4854f0e2e)) (q (w 0x219c37f48d39202 0xd3a483c8d30e56 0x1374227836706ca 0x7424c84bb0972) (w 0x11b409882d30426 0xbe441c88cb0e06 0xb6c38b856b0b6e 0x11e42cf85a311e6)))) (q (q (q (w 0x19fc35d808500c6 0x294050808300c2 0x1c9c480871f11be 0x1c5a030c8d30e56) (w 0x10e2031c36710a2 0xd742978431113a 0xdfc00e8707031e 0x3ac37980630702)) (q (w 0x12bc223844501e2 0x168c116867f0d76 0x16542e684790b3e 0x1c9c4698061120e) (w 0x1bea030c70b11ee 0x18439180638b1e 0x15ae130833880c3 0x22da2e6c4790b3d))) (q (q (w 0xdb446d4723882e 0x2276052809f06ce 0x15da465c4791071 0xc6c14d48d384c2) (w 0x17ec336860491b7 0x1c7a06fc07f01be 0x11e42cf852511e6 0x1c5c302c8f70e4e)) (q (w 0x23ce1a583c891bf 0x1f6a2fac6710be9 0x16fa480c4bb097a 0xfc42249078646) (w 0x242617d8288908b 0x12ec43c490b84de 0x243e1708796921b 0x1c2488c3eb087d))))) (q (q (q (q (w 0xa52249c493092a 0x19c43224495839a 0x150c03785448c8b 0x151616d85a08a87) (w 0x207a489c3ff0745 0xd9c489491583ee 0x84c169491386a2 0x24660cf82d2922f)) (q (w 0x42a2a2c5250a89 0x844169491b8096 0x247e1b3844c923b 0x22490c47908dd) (w 0x145c2d045d58baa 0x24962c284d29247 0x249e24e841f087d 0x17c602f86650be1))) (q (q (w 0xb4a2fac5f500fd 0x14e403849298416 0x12c089492b8a6e 0x24be2278444925b) (w 0xbda498c04b0751 0x24ce0ab849900de 0x161c13881a909a9 0x21de0178876926b)) (q (w 0xd921eec3dd11e5 0xbc1b04365805e 0xd8e017836286c3 0x6320eac03f03a9) (w 0x28c136418d8142 0x3e601e80f884db 0x3d207bc03d01ed 0x10440d40f5807a)))) (q (q (q (w 0x208610d88209037 0x62a026c03b0099 0x28c135418b8142 0x32e01580ca84d7) (w 0x13a20ac0a50829 0x1041c2403b8076 0xe160208386809f 0x30a1c3c02f10e5)) (q (w 0x8402440c38046 0x101e04e84068093 0x11a202c09d0809 0x27420140478042) (w 0xdde01c83768807 0x7021bac03906e9 0xdc0e141c1806e 0x6a601281a88387))) (q (q (w 0x98a0c2c0990309 0xdc3ff42638136 0x205e01a88168fff 0x222ecc5d90011) (w 0x177400445db8bb6 0x262ef80088bbb 0x17a2efc5ef00bd 0x17cc02f45ed8bda)) (q (w 0x17be2fd807e80bf 0x9e203fc5fd00fd 0x18dc13c45f38c76 0x17f631982788bf7) (w 0x9e2319c63504f1 0x19c430d42798c72 0x189633886248c37 0x17f231ac6710c7d))))))) (q (q (q (q (q (q (w 0x19cc30a45fd8ce2 0x189e33986268c2b 0x196a31bc6730c95 0x19cc31946398ce6) (w 0x179e33785e68c67 0x185a300c66f0c01 0x19bc2ec46178cde 0x17ee33785fa8bb3)) (q (w 0x177a2edc66d0bb5 0x19b42f745df8cda 0x18ee332864e8bdf 0x1fa2eec6650bb9) (w 0x190c311407f8cca 0x2632180088c47 0x7202fc64300bd 0x22c00e403d807a))) (q (q (w 0x18fe33a801c8117 0x72018c0310039 0x10400e403f807e 0x21e043801c8083) (w 0x72044c0890039 0x1aec00e46438d72 0x193e369801c8c97 0x7232dc6c90039)) (q (w 0x1b6c00e46658d7e 0x19be35e801c8cdb 0x72338c6c30039 0x1b7c00e46738d9a) (w 0x1ae6377801c8ceb 0x7235dc6e70039 0x1bac00e46bd8dae 0x1b0e362801c8d7f)))) (q (q (q (w 0x72362c6d10039 0x44049401d8dc6 0x4e00980928023 0x24a00ac0150125) (w 0xcc02440938cf2 0x11e01980468093 0x11a024c0970091 0xa40264047812e)) (q (w 0xee014803a809b 0xc231fc01f0c7d 0x19f432140318cee 0x192e33f864a8c87) (w 0x193a049c67f0125 0x1a3c32d464f8d32 0x199634286648cb7 0x19ba336c6a10cd9))) (q (q (w 0x1a24338466f8d02 0x19ce34886728ce3 0x1ae233ac6a50ce9 0x1ab435d46798d6a) (w 0x1a6634e86bc8cff 0x1b0a358c6b10d7d 0x1a5436246b98d16 0x76354801c8d77)) (q (w 0x204235ec1a71049 0x1afe13782fb053e 0xea1a7c3c7069d 0x146c3f2403b813e) (w 0x12f426946c38a4a 0x134a364c6750d8b 0x1faa366c9010a36 0x146c3f546d18d8a))))) (q (q (q (q (w 0x16e2368c6d10da7 0x130c26f46d78602 0x93c12981a08db7 0x1b8e28d87828dbf) (w 0xa22373c89b0ce9 0xaa43a346eb84de 0x204630487fa8ddf 0x482439c35f0861)) (q (w 0x4c32748119022 0x1c3e38780150022 0x17a2479c2fb0f15 0x47c405493787b2) (w 0x24e60668296823f 0x17da49dc4bd0b15 0x162a49ec311061e 0x19242f4493f8986))) (q (q (w 0x250e13085749283 0xa5a4a2c1bb0db5 0x984199494781d6 0x6e40db87fc9293) (w 0x1096212858a9297 0x17da4a6c0eb088d 0x16e24a7c7150db2 0x17c33549518622)) (q (w 0x10742e8466b8a66 0x10b426b49538836 0x11ec439442d8b0a 0x12f428e850292ab) (w 0x255e02283928a3b 0xfa4acc04503c5 0x80201fc0150022 0x1362315c1230c56)))) (q (q (q (w 0xd54218495b86ba 0x45423843558836 0x25c04d81e492bb 0x25861ae843492bf) (w 0x1efa41fc455107d 0x10742ea4963882e 0x13042eb49658836 0x17a41aa85d48baf)) (q (w 0x259e06080bd06ab 0xe324b4c35d071d 0x25ae226835d06ce 0x1fea4b6c0c10209) (w 0x16d21aac5f506aa 0x59c163496f894a 0x25ce29885ea92e3 0x108e05384230881))) (q (q (w 0x19924bac0130cfd 0x4c33849778026 0x25e637d8011002a 0x25ee17185310b41) (w 0x1fea4bec5310d79 0xb12188c311061e 0x88617185a10442 0x130425f83d91015)) (q (w 0x26060dd86ea92ff 0xd824c1c6250401 0x10fa1b0c349072a 0x14b42b84985882e) (w 0x108421f425d84ba 0x261e20c84308843 0x262617e82ff0ff9 0x262e26381b709bd)))))) (q (q (q (q (q (w 0x16824c6c4551299 0xb8e171898f8a5a 0x200a4c8c2e50b45 0x17c32c4803889e) (w 0xd422149938806 0x29425c49958072 0xc3c2db49978142 0x29403084b6861f)) (q (w 0x26c2ba49998142 0xfcc47d499b813a 0x194c201499d90ae 0x12a62ff84a8933f) (w 0x15da2ffc25b0665 0x87410049a18a4a 0x106423342018326 0x269625085b49347))) (q (q (w 0x27404b83930e09 0x4c00a803c934f 0xa2c121828c9353 0x26b60b687fa9357) (w 0x5d407a49af87e6 0x26ce121884a9363 0x14942b7838b09a5 0x17ac4d749b58976)) (q (w 0xfcc1e88402936f 0x15bc2fa865309a6 0x5b425d85251336 0x26d401c85b71366) (w 0x26da4d9c5b507e6 0x26cc26e49b58072 0xf7c03849b38976 0x26de238847702ae)))) (q (q (q (w 0x1c4c00980110d31 0x26ee18d82d29373 0xba417383d31325 0x17d24dec5a10b3e) (w 0x26fe14589ab060a 0x8fe11f819903fd 0x8c616a823105b1 0x1ff24e0c3490709)) (q (w 0xeaa3fec37106e6 0xb9c2d349c389e6 0x5cc2df49c58a62 0x5dc19249c78316) (w 0x2726292801c864b 0x272e1af83571015 0x10d24e6c49d10c1 0x184c0d449cf8b0a))) (q (q (w 0x155404949d192a6 0x5f408549d38aae 0x162c26584308217 0x275e267843493ab) (w 0x135c29881a51141 0x120c242842909a6 0x161433e8677003e 0x27564ea859e9143)) (q (w 0xa224ecc3a50ce5 0xc4c2db49db860e 0x277617085a08627 0x15c24efc42f09a5) (w 0x115422349e184b6 0x51c0a188b093c7 0x50409e88b093cb 0x22d209ec9e5066a))))) (q (q (q (q (w 0x15d24f3c3d107a6 0x4fc19949e984b6 0x114348413f8672 0x27b628782d893d7) (w 0x11da4f7c12f08e1 0xeda4f6c12f13da 0x120c2cf49f1867e 0x18f24fac52f13e7)) (q (w 0x113c1d5463d8bbe 0x27de01780290826 0x167a4fcc0a90241 0x5ac2dc49fb87aa) (w 0x235e16d88d693fb 0x2c352851b0d91 0x26ba364c00f001a 0x25a434849ff8baa))) (q (q (w 0x111c226844f06ce 0x13644bf84d69403 0x19f433b801f116a 0x24c2af821692ff) (w 0x3741454a03849e 0xbe42df4a05860a 0x84418e82d8940f 0x282e12a83289413)) (q (w 0xb4a506c453088d 0xbe417d865b1406 0x19c007800d0016 0xfcc26e4a038d16) (w 0x284610882d8941f 0x70a509c5490b9d 0xc7416948919122 0x285e2c78688942b)))) (q (q (q (w 0x286620c847d0865 0x19bc06a84470d75 0x34005817d021a 0x3340158029001e) (w 0x7644e5897e9437 0x1a0415b8665036a 0x111c34a80d501b6 0xb6c17482e704fe)) (q (w 0xb450d83350672 0x19f433b802b003e 0x1a2c14580cd0512 0x3400785910d62) (w 0x168a4bfc6890016 0x163c3564a1b88fa 0x2876344868b0546 0x281c35a497f92fe))) (q (q (w 0x287e4bf868b060e 0x158432789ef0125 0x235423c847d0abe 0x27be007800d0016) (w 0x19d2510c32b0ae1 0x1494510889b13de 0x170c2e286b1003a 0x3417d865b143e)) (q (w 0xc1c35a800b001e 0x25fe34e868b12fe 0x19d250fc3570861 0x214c28d86a90a92) (w 0x2c007800d0b3e 0x19bc06a828e9447 0x1aa42e284b4944b 0x168419a852502fa)))))))) (q (q (q (q (q (q (q (w 0x1a242c886b1143a 0x289e005800d001e 0x16742f688130bb1 0x4bc5018a2705ce) (w 0x19f433b801f08e2 0x121413882730b0e 0x1a7423e864f0906 0x16443588a2308f2)) (q (w 0x1a2c4bf826f0cb6 0x2c006800f0d12 0x164435885451027 0x2c006800f0d12) (w 0x28a626f866c9407 0xa0c50186a90a9e 0x1a7440982db144e 0x1ac42c38a2308f2))) (q (q (w 0x1a24345897f0b22 0x204e005800d001e 0x1a2c40988670d69 0x164442c86b09027) (w 0x3c006800b0d12 0x3400586e692ff 0x1aa42a486e7801e 0x1ac418386b512fe)) (q (w 0x3c344868b0b22 0x281a4bfc00b001a 0x1a2c18386b50b8a 0x14945104a038d3a) (w 0x1ac44bf8a03003a 0x3400586890b22 0x273c43c497f801e 0x164434449cf86ba)))) (q (q (q (w 0x281e29289ce9407 0xb9c24180a71015 0x1684429828b05d2 0x21e42c384c1097e) (w 0x19f433b801f140e 0x1494345897f143a 0x340078a030d62 0xcc407f4a238016)) (q (w 0x26f42698577085e 0xfcc29288530b42 0x35414584430b0e 0x1a5433784171176) (w 0x288c339844f08b2 0x7c34e8a030d62 0x2c4098a1d0cfa 0x25fc345800f001a))) (q (q (w 0x13d445984429447 0x19bc15c841701aa 0x113c22c84130d2a 0x285c409802f0052) (w 0x9fc51186a90d16 0xb4005800d001e 0x176215cc6890056 0x130425f828b014e)) (q (w 0x1a444e788790b0e 0x120c34e85ed0572 0x25fc33e8677003e 0xb9c174868b143a) (w 0x1a2416d85910d62 0x167c005800d001e 0x3c34485910d62 0x1a72459c00b001a))))) (q (q (q (q (w 0x3c16d86730572 0xa2215cc00b001a 0x162421689530322 0xae41ae84390862) (w 0x22cc2ce852f0bd2 0x164435882e905ce 0x1a2433e8677003e 0x340058a1d12fe)) (q (w 0x1ac215cc68b001e 0x1a242d188b38b22 0xae4007800d0016 0xe3c1f58404942f) (w 0x7741ae8393144f 0x18bc511823b04c6 0xcd40a085eb0caa 0x25fc15c8333044e))) (q (q (w 0x285c1ec801f143a 0xfac2fa462f8cfa 0x77c12c8393071e 0x17641a984d70352) (w 0x5742c3827304e2 0x185c317828f0512 0x5041ec85ed0bd2 0x19dc00f8227142e)) (q (w 0xae419a83330cfa 0x77e50e897f0d16 0x1a241a9c5a11165 0x18be007800d0016) (w 0x7ba0efc2b903be 0x7be014802d09ea 0x162a317c2b90c5d 0x1aea50bc273083a)))) (q (q (q (w 0x25fc09e869d089e 0x340058813143a 0x115435d4a2b801e 0xa2c06780db0d02) (w 0x2c4098a1d04e6 0x25fc345800f001a 0x204c227869c819f 0x17d449b8354945b)) (q (w 0xa3c22183f3036a 0x7c06a81811176 0x1a2c50e867d0cee 0x1a721aac41712fe) (w 0x28ac1aa868108b2 0x18bc113866504b2 0x28b434a80cf0666 0xae419a81df0ce6))) (q (q (w 0x3c006800b1026 0x2892067ca1d12fe 0x7bc0fa81b3056e 0x28b434a80cf09ea) (w 0xccc12b81df0ce6 0x1a24014802d0572 0x1aa44bf868b143a 0x3c006800b1446)) (q (w 0x90c11d8332819f 0x7be0ea829a83bf 0x283215cc25103a9 0x15e42df435581d6) (w 0x9b6123826c8c5f 0x1a2e0af81610b71 0x204e1e289210b45 0x1ad22a2c5450d61)))))) (q (q (q (q (q (w 0x226c4d9867513de 0x9fc35882db05ea 0x2c01686890b22 0x194015800f001a) (w 0x7b2490c29d00ce 0x1a140e6849504da 0x19c014802d0552 0x110a49bc29d019e)) (q (w 0x24dc350497f882e 0x7c2490c56d1242 0xaa434284ed039a 0xa740678029005a) (w 0xa4c0858336926f 0x33c015802905f2 0xdb420589d88217 0x3ac07386950126))) (q (q (w 0x13841b3810b052e 0x7c412b82670366 0x34005802d03ea 0x33c0178029001e) (w 0x114c224410b8976 0xd9c1b686bb01d6 0x33c007800d0016 0x13d434884dd04af)) (q (w 0x1a0413f82db0216 0xaa415586890d0a 0x1aa414e802b005a 0x1aa449b866d0976) (w 0x3c006800b1242 0x163c338410b8d3a 0x2c007810b0d5a 0x105c470410b801a)))) (q (q (q (w 0xcde24e85b88527 0x33a205c30b0bed 0x6cc4254921910a 0xe3e1b4838e926f) (w 0x276629784830b4d 0x162c05581950bf9 0x13b451445fd8856 0x22844a986850322)) (q (w 0x14c42f485fd086a 0x133435485a3090a 0x2c1ae85a10a4a 0x19dc007800d003e) (w 0xaf406782810cfa 0x10d24f7c2db13b2 0x13d42fe86651142 0x134424286a90bd2))) (q (q (w 0x168c2928531099a 0x3400f800b0b42 0x33c140867d001e 0xaf44f7867313b2) (w 0x1ac4032806705ea 0x1a2413f82db0b22 0x34005802d0056 0x171449045fd801e)) (q (w 0x16d418489b49243 0x19b425d85b709ba 0x3400f800b09d6 0x1a824f7c67d001e) (w 0x1a4441384bb0a8e 0x1a7449086b513de 0x149429884850d52 0x27642fe85a10b46))))) (q (q (q (q (w 0xbd4358889b0cea 0x1a2413f859105b6 0x19c032802b005a 0x17f6007800d0016) (w 0x24a202c8570809 0x1a140ba81f10396 0x19bc0228471089a 0x19b41b682570d76)) (q (w 0xe4c1c683670a8e 0x204c32c86b5080a 0x1a74327805f1242 0x168c23c847d090a) (w 0xd744ec85a10a62 0x19f4014801f005a 0x3c006800b019e 0xe1212bc56d0bfa))) (q (q (w 0x27dc40983a50a8e 0x11f434e864f0826 0x17f401780290b46 0xb6c35882570ce6) (w 0x1b9c007800b001a 0x3c006800b0d62 0xfec1e4425785b6 0xe4e24e8440871b)) (q (w 0x19c212bca0304ad 0x2c016825704fe 0x95e015800f001a 0xb413f859105e9) (w 0x19c403380650056 0x95c006800b001e 0x9fc2c8854484af 0xb412b801d0d12)))) (q (q (q (w 0xac007800d0016 0xb620f83928057 0x75212bc13308e1 0x26cc00e42f584a6) (w 0x34c06887fc8727 0x17f6079829a8a8b 0x7ba342c4a30b71 0x33c006808d01e6)) (q (w 0xb5416d8a1a83df 0x3432785910d62 0x34338800b001e 0x136c0f78135001e) (w 0x168a373c00b00ca 0x204e17484818902 0xbe418d85b70d69 0x522373c0cf0dce))) (q (q (w 0x46c0a4c1830182 0x9dc2ec85ed08fe 0x10641af83570b16 0x248633e8677003e) (w 0x3c006800b06a5 0x2c17088b286a7 0xd4c4ecc00f001a 0x248433743538d12)) (q (w 0x3c006800b0562 0x1a3c06784bb0056 0x248413a88229243 0x248634784bb0d12) (w 0xcca1c7c045071d 0x7641d887fb05fe 0x19dc42683470372 0x13e21d8c4bb0cfa))))))) (q (q (q (q (q (q (w 0xd9c1d183a70826 0xe3c339844f0762 0x17ac2f4869d0ba2 0x10c406080bd07b2) (w 0x20bc0d28419086a 0x7c15982b10cde 0x19f433b802f0052 0x136c015810b019e)) (q (w 0x1b9c490868f06a6 0x3400586650c9e 0x14c4459438f801e 0x1a3c1a98689071e) (w 0x3c006800b0dce 0xd4c4ec868886a7 0x11121a9c6e70d1e 0xec625d838f9086))) (q (q (w 0x16fc09984af08e1 0x114500829101e6 0xec434e844f0d22 0x1a24158866f00ca) (w 0xac067866506a6 0x1ad4007800d0016 0x22e2347c68f11d6 0x170c35886918a4a)) (q (w 0x1a74007800d0016 0x7bc2df89d3003a 0x2c33284db0636 0x1a3c067800f001a) (w 0x16bc13d82f68dcf 0x93c1e482d308de 0x3c03480930a9a 0xaea032c06700ca)))) (q (q (q (w 0xb4c084859704f6 0xff410b8445089a 0x3403280910a96 0x19c2032c1ef00ce) (w 0x19e007800b001a 0x1aa426d829100c9 0x1a3c2c886b11366 0xd4c37386b500ce)) (q (w 0x34005802b019e 0x113c4f54065801e 0x199403284471402 0x33c34e83550cde) (w 0x196007800d0016 0x34c068894b09bd 0x19f433b801f0202 0x105c21a83570976))) (q (q (w 0x19dc00f854480cf 0x25cc41240698cfa 0xd7c0ed8183090e 0x22c421a806701fe) (w 0x1fec3fe8639017a 0x105c33e8677003e 0x24e0dc81b700d2 0x40608181dd0671)) (q (w 0x22f4049818102da 0x42c0dc81b700d2 0x2c33284bb105a 0x19434a800f001a) (w 0x12ec33784df10a2 0x1184007800d0016 0x24e158867080d3 0x2c01580cf00d2))))) (q (q (q (q (w 0x33a034c00f001a 0x34005802b0126 0x127c45e4109801e 0x286445941dd81a6) (w 0x19dc00f894b017a 0x199425d882d0cfa 0x774007800d0016 0xaec26f80650d2a)) (q (w 0x424337802b0b2a 0x2c41783570976 0x110a0f7c00f001a 0xacc33842f781a2) (w 0xac06781ef0d5a 0x7be007800b001a 0x3044b3847b0bd5 0x76c3fd85f500ce))) (q (q (w 0x19f433b801f0372 0x77426f81a5034e 0x42433781ef105a 0x2c33284bb0216) (w 0x19434a800f001a 0x3400580690c9e 0x33414d4065801e 0x1a6027844c80cf)) (q (w 0x2c03282af0ce1 0xac067800f001a 0x4260ba80f680cb 0x14c4085c2e70b41) (w 0x2c50186b103b7 0x1aa20f7c00f001a 0xd4e29282b38a8e 0x1ac444d86750b42)))) (q (q (q (w 0x1a84007800d0016 0xd4c350454580ca 0x289c4ab435380ca 0xd4c33a4597808a) (w 0x3400786b10a36 0xf4c40543538016 0x12fc4ab80bd0b3e 0x21e41ae89cf0982)) (q (w 0x199433e8677003e 0x33c17481ef055e 0x3400786b10056 0xd4c34485450016) (w 0x101e45c84068b5f 0x195420388d30565 0x19f400f84830bd6 0xabc33280650d42))) (q (q (w 0x33c35882e903de 0xd4c34485450056 0x3c005800d0b5e 0x3c2cf86b08567) (w 0x193e1a9800b001a 0xe9434a836705ed 0x1744275841313ee 0x135446981a50d52)) (q (w 0x195425e8357080e 0x17ac2f486a50d92 0x228424182b30d3a 0xd4c2d786730c9e) (w 0x7c358854505d2 0x19f433b802f0052 0xabc33280650d42 0x2c01580cf0d12)))))) (q (q (q (q (q (w 0x280c0f7800f001a 0x7c0498680803f 0x3c006800b0056 0x3cc14b400b819e) (w 0x3e0d2880a801b 0x58407f401f834e 0x137a014c0d30882 0x1af4007402b8372)) (q (w 0xfcc220400f904a 0x13ac1d2402f8886 0xeec1a340658826 0x33e41683710127) (w 0x90c141807f0be5 0x137426f83f30336 0x5b42c380ab057e 0x168c2da85b713aa))) (q (q (w 0x66c12189fe83df 0x16dc26e84df067a 0xace2c380ab0b6a 0x129c17bc30b0b75) (w 0x101e1f689ac86a7 0x1c229dc00b0a75 0x2c40740718016 0x14fe005853e8a8b)) (q (w 0x124a2d7c00b1255 0x2c02044938016 0x22e005808a8083 0x21a01ec00b0079) (w 0x2c04440878016 0xfe005803e8113 0x26da2ddc00b1351 0xcf4210400b8016)))) (q (q (q (w 0x17ce12f85f68843 0x193e50b82710bb1 0x1996013802509b1 0x19be3ce89090f11) (w 0x4c00880150d71 0x14bc1ad46778dfe 0x59409d881086b7 0x162a0b2c46b08ca)) (q (w 0xb942f4467d84ea 0x1a062cf85a30a56 0xbbe17682ef00e1 0xa5a344c2130a21) (w 0x140215cc2990572 0x23dc259468f8a2a 0x10ca34ac0a50142 0x25423c841703de))) (q (q (w 0x1a5439384b30d6e 0x7be38980a50142 0x29405084b30e25 0x9e20f7c1ef11be) (w 0x181425942798bb6 0x1a5638980a50142 0x167a23ac13108e9 0x4c4381469d88fa)) (q (w 0x1a9641c87028d43 0xb5a354c51b09a9 0x79c14b46ad8262 0x89c19941e78536) (w 0x1af61d6846e8d6b 0x15ba364c3c708dd 0x120c44c46e787da 0x167c25f84c105ce))))) (q (q (q (q (w 0x149450388790b42 0x221c39385c50e3e 0x120c11488989017 0x167c26c84bf0982) (w 0xd7443c89cf0b42 0x130444c8434901f 0x1a92408c585097e 0x192c2c581310856)) (q (w 0x255c0d4818f032a 0x17c432c8619080a 0x25433d80c100be 0x1a82215c8870e4e) (w 0x63c0c9864b0596 0x106c20e85ed0bb2 0x10d4242859d0b12 0x4541e3842b11fa))) (q (q (w 0x25433d847108de 0x146c38d85250d6e 0xd7429785311022 0x294259844f0e0e) (w 0x1c9c38580a100c2 0x11f44c34115910e 0x204441381150e1e 0x1cac407852f0a62)) (q (w 0x113c383835d1016 0x20c04080850966 0x221c39380a50142 0x1bcc4cc80610e16) (w 0x238a215c8f1022b 0x1c9c215872b0b8a 0x221c47f442b910e 0x1a2c185816e8c97)))) (q (q (q (w 0x16da0b7c0d3094e 0x25bc3fd86a18612 0x5bc405c6b7012a 0x177c2f5860d024a) (w 0x167c41c83d7045a 0x2f406084310b46 0x1c7c2e2872b0866 0x1c9c04a867b0c96)) (q (w 0x45420b86f3110e 0x13e41d241258856 0xdb414a8707055e 0x137c26e81b306ce) (w 0x29404f85590e2e 0x16942ac88ce82df 0x29425984170b16 0x454050812508f2))) (q (q (w 0xc244b987fa874b 0x19ec2d085b706a6 0x120c24286b7012a 0x4544438727024a) (w 0xc2418587fa8857 0x16962db86b7012a 0x10ac173864b8bd6 0x25433d83a50e56)) (q (w 0x1c9c0928483090a 0x211c37b43a5910e 0xdcc1f587171286 0x73427187168857) (w 0x250c37b88330366 0x1c7c215843f07da 0x3344b7872b0b8a 0x105c37d83a5005e))))))))) (q (q (q (q (q (q (q (q (w 0x129c22043a5822a 0x76c2f5480f81a6 0x120c24280950cf6 0x16944438727024a) (w 0x100c4f445a58e56 0x1adc04a86550ff6 0x2286173898e9023 0x40c0b6856b0091)) (q (w 0x204406981810882 0xe2445085eb0bca 0x171438f84b308ba 0x28404a867b0b4a) (w 0x11e420b843b014a 0x16540928483090a 0x45444387270de6 0xabc18d829681a7))) (q (q (w 0xcd417086fb0e06 0x1bdc42c832b0662 0xabc37d433184c2 0x10fa2b5c2f9052e) (w 0x1bec2b9842b07da 0x10ae01780cd0b3a 0x10d415d835102dd 0x15ac07e871b052e)) (q (w 0xccc19d851705f2 0x1c7c198842b0b42 0x25bc066872b0b8a 0xe942c380d3005e) (w 0x1bcc2ca8125082e 0x34e08a88870e4e 0x3f62f086670955 0xccc1818307060a)))) (q (q (q (w 0xcd20b7c6b7012a 0x219c2558181060a 0x5bc113805f0cce 0x1c9c2d080950cf6) (w 0x35401788bb110e 0x60408081c282df 0x17ac4da87fb051e 0x26fc13885f10c42)) (q (w 0x25435b867b0bd2 0xc0c2db84aa8203 0x193c1b8810100f2 0x17b433389bf0b0e) (w 0x5bc173805f0bd2 0x35445d8443005e 0x25433d80d30dfe 0x45420b86f30d6e))) (q (q (w 0x494241847d090a 0x1bcc15588870e4e 0x20c0428979117e 0x11e425b40798102) (w 0xba42f5880a8103 0x11e42cf85a30a56 0x19ec40788a1096e 0x1bcc05280a1012a)) (q (w 0x1c9c08a8079082e 0xacc2c54083910e 0x144c38b858311a2 0x10cc218859f0c0a) (w 0x29405180950cf6 0x221c39384790d6e 0x1174041871f082e 0x265c08a843b00c6))))) (q (q (q (q (w 0x29405084b700f2 0xc6c352406380f2 0x35437f80838b7e 0x226413889d4810b) (w 0x168c2cf83d7045a 0x214221833d0866 0x45420b86f30862 0x12dc23c80830dfe)) (q (w 0x18c39580a50142 0x18e443872700f2 0x1e605280a10101 0x20622c87230e0d) (w 0x1e44cc8063132e 0x2ec066810c80f3 0x27c44e88b10886 0x18425940838142))) (q (q (w 0x114c05280a100c3 0x18c04080858e16 0x1a5404187168103 0x105c45a83510102) (w 0x1c1a040c063010a 0x29425984591206 0x1c7c050808108f2 0x221c39380630b8a)) (q (w 0x239c259407980f2 0x2840408479014a 0x17ca03cc0790e2e 0x7bc030408184b6) (w 0x1e439580a50142 0x120c1ac843080c3 0x19ec0ed864a8107 0x221c393896f012a)))) (q (q (q (w 0x114c38580790e56 0x168a03cc06300c2 0x1e2042c2e9090a 0x1c1c20b80850106) (w 0x18422984590e16 0x186443872700c6 0x16e4031c1690881 0x2560a0833480f3)) (q (w 0x13a04fc2f90535 0x12ec46340a1869a 0x29629485e88147 0xea2069c22504c5) (w 0xae2080c9c31382 0x184389411581ee 0x496492843080c3 0x13520b4c4bb09a5))) (q (q (w 0x98a0b7c4c10322 0x7be19a833b047a 0xa52112c2fb114d 0x210c1d14227838e) (w 0x98e31e82ea847b 0xace07582b10531 0xfa15cc31b0529 0x184422403f8026)) (q (w 0x42605b810885d7 0x4c00880150cd9 0x2dc4d8433180c2 0x2861fc80a086b3) (w 0x101a1d1c039135d 0x12f434743a5813a 0x10ae34f894e880f 0x1ff22b5c0371295)))))) (q (q (q (q (q (w 0x9400f45738072 0x16562c3864e803f 0xfa2d2c4fd0d99 0x3cc223403f80c2) (w 0x17ce129803e8bcb 0xd8a302c1791035 0xe9e1d383a907c2 0x4c00a80110d61)) (q (w 0xdc4472463d80c2 0x193e2c787728c97 0x159a333c37d0889 0x72c14a467b84aa) (w 0x53c1f184988d1f 0x1a5643b847708de 0x16ea352c47d0f81 0x4ca2ddc0610022))) (q (q (w 0x14943cc46b7816e 0x1bce03584988d9b 0x11dc237814f0265 0x1bee1ef83c88def) (w 0x1bfe3b0826f0ebd 0xb4a381c9dd0ec1 0x83c12a86df046a 0xf1c4bc80710ce2)) (q (w 0x4ac09783c50782 0x1d9a107c0610262 0x1dcc23c847d08de 0x21f411ac58f0b1a) (w 0x16343b9881d075a 0x22043b147078b1e 0x1c4e1b388cc8e17 0x1d8238bc1c903e1)))) (q (q (q (w 0x2c4090471b91d6 0x1c7e4d9876e8163 0x15842a6876b0eea 0x83c38147238aba) (w 0x11f411a876708e2 0x1494383876d08f2 0x83e2c7858d0ee6 0x167a070c0e1010d)) (q (w 0x16343b98525041e 0x11441c7420f8b1e 0x1da42c7876b0976 0x23a43b542358b1e) (w 0x11462c782350eca 0x40403081eb0099 0x1c8c2a58979030e 0x12e40a985af0b06))) (q (q (w 0x115c20985990962 0x1724228876309e6 0x1db42c687730ed2 0x163c107876f0e0e) (w 0x2e2080c061046a 0x151c3b641eb82f2 0x83c3b781010e0e 0x105c44b41018b1e)) (q (w 0x11940b389f8841f 0x6644c1423588d2 0x4ec28b85e903be 0x1bac16382c507b2) (w 0x9bc41c89dd05c6 0x177430c413b85c2 0x17a44f085f488a3 0xba404a85a688af))))) (q (q (q (q (w 0xb9c12f83328b33 0xc8c19089788b4f 0x285c0b788908b93 0x15c41ab86eb04b6) (w 0x145444a87611172 0x25e43b6831f097a 0x1d7c15182550ab2 0x1a1c36085630b92)) (q (w 0x153c3b784db05f2 0x2ca26dc1010ee2 0x37408b8273017e 0x254c2e885f106ea) (w 0x184c30c86450bea 0x1374111825b0352 0xd5c4128571118a 0x231c44a835f06ba))) (q (q (w 0x184a08bc5150976 0x212c0d481c10c36 0x7ec0fc81fd1172 0xc6c3b088ab0a06) (w 0x1db428a81170ebe 0x1be434386c10abe 0xfa426d876b0976 0x192a08bc5550ede)) (q (w 0x1d843b2826f105a 0xd9c0bc831f089a 0x1b0412a84dd12f2 0x12ec17c86f90d0e) (w 0x1dac08b85c90ebe 0x4043b882a309b6 0x45e08b85c90ebe 0x11c20f6c04b03d9)))) (q (q (q (w 0x4ac16b44db82ee 0x45c47c87748c8b 0x192e28b876c822f 0x3da35bc1750d6d) (w 0x3c414d46c18032 0x2fc08c80b28e0f 0x11c205fc5eb0baa 0xf04038848d024e)) (q (w 0xa8c472411980c2 0x5432d412785f6 0x1c8e03080130022 0x856288824f0429) (w 0xb4a393c5950bd9 0x1ada395c31d049e 0x113423787fd829e 0x203e1fd880b88ee))) (q (q (w 0x18414c860509d1 0x18400a89768c0b 0x113422a80f49023 0x1841774843888a) (w 0x4ee151813a85df 0x25d2422c3070fe1 0x16fa443c061002a 0x12f435448918b8a)) (q (w 0x82c09580708d53 0x226603082d305aa 0x1c229dc0610a75 0x18440d407180c2) (w 0x136030804c9037 0x14fa2a2c0610a89 0x1842d7453f80c2 0x124e03084928b5f))))))) (q (q (q (q (q (q (w 0x4200ac0610029 0x184009401180c2 0x2e030800a8027 0x1862a5854d0021) (w 0xa7c13881b513b5 0xa7e11686b4836b 0x1c235ac2a90e99 0x248a44ec2f305e2)) (q (w 0xbec09d48a785c2 0x1cf6155873c8277 0x1cc615582a30e61 0x1c2459c2f11251) (w 0x11bc09588bb8782 0x11f423448bf88e2 0x158c2b285ba919f 0xb1c23c895c91a3))) (q (q (w 0x173c2df48df9072 0x239e28b857091c7 0x5400880130d75 0x23de15784948d77) (w 0x17b210ac3c70429 0x154c2dd48fd8c2e 0x156c2dd48ff8aa2 0x60c4b649218aba)) (q (w 0x4400a8678924b 0x13a62f984e89253 0x2342495c3230bf9 0x3b414d48d181e6) (w 0xc8c00a40ed8646 0xc8c40d494b8642 0x3ac229844b0b7e 0x255e0978330929f)))) (q (q (q (w 0x47a4a4c2a91291 0x190418a411f8236 0x25760d8827e8c83 0x1ec238bc1ad0e2d) (w 0x259e45a84310832 0x25b62a5854d0b75 0xca2494c0131251 0xbbc322497384a2)) (q (w 0xbce17980708c8b 0x25d63f788950fd1 0x11ba4bbc3fb08dd 0x22543db498390ee) (w 0x22ac3f4498f8f72 0x26660d184d6932f 0x1fda4d4c5c50961 0x16943b649ad8da2))) (q (q (w 0xe741ca8444935f 0x26c620b878e872b 0x1d8a4dbc4170f71 0x1d943b689c190be) (w 0x1b0c26949c38ed6 0x26cc3cc49d392ea 0x23c048832693b3 0xc8c190801293d3)) (q (w 0x27be2db87f493d7 0x1fc24ccc9011331 0x1fba4fbc7eb112a 0x27e636187e90a2a) (w 0x27fe18e831f0025 0x1ef2500c20d0341 0x1eb43f487e110be 0xe6c1f083649407))))) (q (q (q (q (w 0xf864d987ec8737 0x1fba503c6c30b41 0x274a449c7e91126 0x105c49f49d39202) (w 0x1f843c487bd04de 0x72506c79d0fd2 0x22543cc4a1d8022 0x2dc07b4a238f2e)) (q (w 0x4341488112944b 0x1e6c47587f48227 0x1fcc1f087de8523 0x544dc43e18fea) (w 0x53c0bb8132944f 0x27e42cf88929453 0x6451484769127 0x28ae45a87bc9453))) (q (q (w 0x260c43b8a29070d 0x28b64fc859e9453 0x23c0bb83dd08ed 0x112c35b847687bb) (w 0x1f844c0875a945f 0x21a4c0c79d0f12 0x28c60bc81770172 0x1cca519c9b10861)) (q (w 0x1ef251ac78f01aa 0x12340384a37882e 0x1e0c28b87849473 0x28f60bc85ba9477) (w 0x15a251fc2d108ed 0x9541058511078a 0xe1e1c389829483 0x52521c81b0889)))) (q (q (q (w 0x291618e831f0aaa 0x20344cc857d046d 0x123416882cd00e2 0xd2c1a8869508ee) (w 0xd942758a29070e 0x8da168c98307c6 0x15f612682471332 0x32c08982bb0229)) (q (w 0x6418c818d0b22 0x15f422283290036 0xd441ee82f1148a 0xe7c1ce83870692) (w 0xf8c1b284f509d6 0x260c2a284910916 0x1442065c2d11452 0x151406581138416))) (q (q (w 0xd2c514898305a2 0x240444940cb870e 0x63645a898e822b 0xd2423c8351088a) (w 0xd941ce80cb070e 0x1442065c98307c6 0x32c168c34b147e 0x452065ca29070e)) (q (w 0xd9427984ef0b1a 0x260c1f1847906a2 0x28a41c382d10196 0x168c43e890e8197) (w 0xa9417d8980822b 0x1e743f9875b0f12 0xb460088132854b 0x1e721cfc3010f2d)))))) (q (q (q (q (q (w 0x21fc3d643dd8602 0x13ea248c7bd0fc2 0x4a423844f38a8e 0x163618387768afb) (w 0x62a43fc9b30f09 0x172c25b889382e2 0xa6c15a8a249303 0x6824c7c1cb052a)) (q (w 0x7140d049998356 0x8161028089038b 0xcc400983931251 0x14421c9c0110c7a) (w 0x2d401e4a25849e 0x10d40a28430816b 0x28a617d8784828b 0x1f3a47ec8fd0351))) (q (q (w 0x1e9251fc7d10db6 0x1e4a522c7cf10ba 0x5d42394a4791d6 0x292e18087949493) (w 0x1dba479c8f30f3d 0x2dc01e464b8c96 0x293e4758798949b 0x1e32528c1410675)) (q (w 0x20e43cc4a538602 0x168c2cf890f0a2e 0x295e07385ba94ab 0x15a252cc2e10ec1) (w 0xa52512ca25100e 0x21c1c941d383a6 0xcd252dc0890116 0x27ba52ec783060e)))) (q (q (q (w 0x4a4f7c787060e 0xc1c3c34a019402 0x1edc4a2877a94bf 0x17da530c7b50e9a) (w 0x50c2d14a638d42 0x1b7c0094a658872 0x299e10982d88dbf 0x4a534c3070f01)) (q (w 0x281a0e7ca01039e 0x13b42794a0185b6 0xc1c3c144f389d6 0xa540f481a094d7) (w 0x146c3e84a6d838e 0xb4a538c5a114df 0xa8c3a44a738406 0x91612282368e93))) (q (q (w 0x1eca53ac4bd0fd1 0x22e43ad4a45948a 0x29e62c8876894ef 0x91253dc1150fad) (w 0x13bc1b242458496 0x13be43387888497 0x111253ec87b0ce9 0x2a062df8a7f895e)) (q (w 0x28ca541c8b50f6d 0x23ca519ca2b1072 0x9140ea4a858602 0xe741b08444848b) (w 0x2a1e4c183e306ca 0x29824d7c9af1455 0xac414a4a61916a 0x15e425c818b14c2))))) (q (q (q (q (w 0xbbc169822f048a 0x11e40658351135e 0x4bc00d839d0736 0x1234038811308ee) (w 0x2a1c43b83630d2a 0x260c1f1836509ea 0x21dc1a8811313a6 0xf8c34a848d00e2)) (q (w 0x28bc51942459306 0xd8423c8351048a 0x123443b8365073a 0x9164c183e30d2a) (w 0x9141b1c48b14f1 0x22d43da42459306 0x1c40898a2c935f 0x111434a8a2b091a))) (q (q (w 0x21dc1b2839d09d6 0xd84122847906a2 0x632089c98307c6 0x11e41a8836509d6) (w 0x11dc0a786b7089a 0xd861f183610696 0x1a541ce85cb0971 0xd84279839b06ca)) (q (w 0x11dc0a7813302e2 0x44c1c380190696 0xd8c122898307c6 0x4bc23b41139306) (w 0xe540c6414f802a 0x44c2ac862f06ca 0xf8c23c80cb06a2 0x91412582451306)))) (q (q (q (w 0x85a065c98307c6 0xbbc16a82d7049a 0x1bca089c47707be 0xf0c00a418d80de) (w 0x542dd80688497 0xd2e2a689ed00d3 0xd2a1b0c0a10899 0x28e21a5c54b11f2)) (q (w 0x95448e43638912 0xe1e008888686cb 0xe5625b83a10969 0xe6e118800b05a9) (w 0x55c1cec3df0931 0x8c416a847706c6 0x1af21e1c131102a 0xefc03844f388f2))) (q (q (w 0x1bce238846f0256 0x44e09881131029 0x24763d6836d0f79 0x26024c1ca5f0fe9) (w 0x26062e584b108b2 0x130c1db87151281 0xd162838503068a 0xe662268399088d)) (q (w 0xf2283c4c509b9 0x120c2f440e381c6 0xaac3964941890a 0x11e42e9472d8552) (w 0x5b425445d390fa 0x13742db89d387e6 0x147c11f49ed8b6a 0x141db85010a16)))))))) (q (q (q (q (q (q (q (w 0x25942c58a2f8c66 0xc0444f86270c6e 0x1d1c1d189451316 0x240423088310df2) (w 0x16d446683f3006e 0x1d1e36d85b70486 0x25160b8814b0315 0x1d1c3b54a3388b2)) (q (w 0x189c51747478eda 0x226c1ee4a2f8c6e 0xdd215fc2bd057e 0xd0e1f9843d0686) (w 0x28bc02e81ff0a39 0x191c1a1858b057e 0xdc1d185f90c4e 0x1c9215fc16d07e6))) (q (q (w 0x16d423082bf0ba6 0x212c0db81bb0372 0xe242c885b7119a 0x51c4da41b79202) (w 0x1a842db822907aa 0x169443e889b119a 0x1a0c3ad82bf8d52 0x66c2c5443d8dea)) (q (w 0x188432381c10686 0xc240b6807f0bf2 0x23342db886707e6 0x164421e43439096) (w 0x1d1c27d81b70b6a 0x10f61f889f0836f 0x51c02f8651103a 0x21f444d822907aa)))) (q (q (q (w 0x1a7c38a86a90b4a 0x1a0e09584708a3b 0x118428e85910fc1 0x6de3a381b70b6a) (w 0x14761af84831169 0x1c6426e89ed136a 0x134a4f6c6a30dba 0x16da517c35f0a5e)) (q (w 0x25f4230808513da 0x27942d149ed8d42 0x1fec2f58a39890a 0x27b43aa4a5f894e) (w 0x1d1c48085910fd2 0x102a0dbc1b70fb6 0x2324122440b810a 0x6dc2da424586a2))) (q (q (w 0x1d1e1e083e6836f 0x54422c889308e1 0x104c2d883950962 0x224e29a848b0b8e) (w 0x12a2464c545117d 0x137401b83f314be 0x1a84418816d1096 0x16dc4f6c4bb145e)) (q (w 0x2a1e230897d14c3 0xde01c803709c1 0x2a2637c8a870ee5 0x27ee29789fb02d1) (w 0x25617480950b45 0x4c41b186c90c85 0xb4c48b82d50416 0xc0419d870105b6))))) (q (q (q (q (w 0x2a2e04d809905f2 0x14dc1e0848907cd 0x264545833887cf 0x134a545c2a90136) (w 0xd7c5158a8d87b2 0x2a461778898951f 0x212a1eec2f907ba 0xf742db4a938372)) (q (w 0x2a241f38a8b150e 0x104c25d81b7048a 0x11e445f43dd89f6 0x1c445434a898b3e) (w 0x25b21eec3dd0fae 0x25b6227844701e6 0x1184543c1db14c1 0xf761ee875b0dea))) (q (q (w 0x26be1af8483135d 0x12944d786a114bd 0x1a7c36c87150f6a 0x29a42db49af83b6) (w 0x26be4d7896d14bf 0x2a2e29b80cb07cd 0xf743f089af0f9d 0x29e21eec1b709f6)) (q (w 0x22cc46448939126 0xb5a4d7c2f91496 0xbc42a5836512ae 0xf724abc8c90416) (w 0x16d40db84fb1126 0xf762428990836f 0xbce44c88b305e5 0x2042449c3eb09b9)))) (q (q (q (w 0x20e43c948118022 0x26404d83389133 0x2a5636b87929323 0x1a2254bc04703c9) (w 0x1ab416b867f08da 0x11b61b1820b101a 0x153416b812f110d 0x11bc33f83c50426)) (q (w 0xbbc23688150d92 0x221e475879a88db 0x1f52236c7d508da 0x103e236840f1516) (w 0x11b618c8317070d 0x103e0db840f09f5 0x16dc205c3090815 0x6dc20787709517))) (q (q (w 0x1fcc2e987e6881f 0x103e0db840f1533 0x1164238812f0315 0x12dc2d884b102a2) (w 0x1f5424585c70826 0x221c0db840f09f6 0xd8c45f4151836e 0x54429c87d5081f)) (q (w 0x2a660db8a99036e 0x277254dc9dd0f35 0x1e6c3f981510a26 0x221a54cc1b71532) (w 0x151429f81b70d06 0x54654c81510a82 0x6de10581b1046d 0x15063218a870d61)))))) (q (q (q (q (q (w 0x6de1768269036d 0x103a1f3c41107cd 0x209c3394a99836e 0x8dc35681a30356) (w 0x1dcc54ec8c10ce7 0x2a7e105880d08f2 0x6ae0d589370341 0x203454f88150a82)) (q (w 0x12ec230820b04d2 0x54427a8a99081e 0x10c42c28a9c8a83 0x2a66105880d08f2) (w 0x19b44cc81c714bd 0x9a44068a99102a 0x1e9c3f0835d0416 0x54427a8541081e))) (q (q (w 0x82c0d58698881f 0x63436488150f9e 0x150632280708357 0x1442322c12f1371) (w 0x15062a08a998782 0x1c4287812b08ed 0x11dc2a58644953b 0x5440d58a9d0782)) (q (w 0x6ac2a08211081e 0x53a2a0c151081e 0x19161e3854b0a9a 0x55c16b45418a82) (w 0x2a6424c41578256 0x7ac008415782ae 0x11dc1e286710786 0x1a620f5c1550256)))) (q (q (q (w 0x12641e084770262 0x55c109821103d6 0x6ac2a088bf0c8a 0x1eb20abc151081e) (w 0x2a220d5c7e1121a 0x144c29c81ab0a26 0x55e0a884f502ae 0x1e320f5c8390cb5)) (q (w 0x269c530440f9072 0x1e52207c40f06ba 0x864230840f1072 0x27440c8884a881f) (w 0x12ec1ae88270862 0x1abc37487e10f5a 0x55c10c840f0a83 0x11e40a881d709ea))) (q (q (w 0x19b43218a86881f 0x11c409680608ce3 0x16dc4258a4a80c3 0x19c410489990366) (w 0x544364846100c2 0x1e72030c40f02ae 0x55c030812d91d6 0x63c2be865a80c3)) (q (w 0x8ac2f886190352 0x12ec4fd84d702d2 0x1a34380879506ba 0x1172207c1370f1a) (w 0x23ac207445d8312 0xf9c1b180710d92 0x103e06584f503ae 0x226210ac01b0429))))) (q (q (q (q (w 0x55c030840f08f2 0x5142f8457d82a2 0x14c40d489d10c32 0xd740c78879104e) (w 0x1b5434c84bb13f6 0x1f3c3d2869b0e22 0x22662a680128ce3 0x75c33848bf8a96)) (q (w 0x22ea10ac4f5042a 0x854238846f0252 0x55c0a8840f0afa 0x4dc335412980c2) (w 0xf9c2a0807107b2 0x1c9435784fd0ada 0x1f8425d88270456 0x4a40d587d70f5a))) (q (q (w 0x32c0a884f503ae 0x52c238406180c2 0x55e1b184b70253 0x55c3d2890d0f9d) (w 0x15fc289815109ea 0x1842d785390b02 0x1c6454387da80c3 0x22c1e4415790fa)) (q (w 0x11c4237812f0496 0x55c23c8815042b 0x6c411b82070406 0xf9e037846105da) (w 0xf9c3b586f914c1 0x274a1f3c21908c2 0x1b6c46685b70486 0x1f843f48a030876)))) (q (q (q (w 0x11841f386e90e4a 0x81c101821487cf 0x1bc17681b1046e 0x25940a24207902a) (w 0x6444da83a3042b 0x9d416242378486 0x189430b82010352 0x17b44f686a1104e)) (q (w 0x1f6c3d487970bd2 0x146c2ce87190d46 0x1ea2100c485145e 0x21e438287a7057e) (w 0x806100840f8cca 0x150648081d7022a 0xc422bec21908c2 0x6441f989b5042a))) (q (q (w 0x23342db82158486 0x209c1ae889f0db6 0x1f843f487ad0f3a 0x15f435786e90e4a) (w 0x240410c826907ce 0x63c37986748433 0x8ac2f686170352 0x1a8c3d4882710f2)) (q (w 0x28bc1b188150e32 0x1c1415f87a68623 0xc4428d866510f2 0x55e2308157090a) (w 0x1f4434d8711057d 0x8da0abc1570f9e 0x209c1ae889f0a3e 0x6ac36d88cd0b6e))))))) (q (q (q (q (q (q (w 0x1c943f087e90f5a 0x75c0ab86af0dd2 0x184480815109ea 0x21e4115854082af) (w 0x8de48087a9104e 0x226c43e82290401 0x24040eb82370d52 0x227c28f82148403)) (q (w 0x23342db882706ba 0x1eb43ce81ab0db6 0x1ba439287e10fd2 0x8640ab82010d5e) (w 0x24040a884f508c2 0x103c0d5415780c2 0x54427a81570a26 0x1352030c0611202))) (q (q (w 0xc3411f851f043a 0x187c44581990382 0x5b42fc86270c6e 0x90c1f983a306d2) (w 0x55e36d88cd0b6e 0x16d20dbc539036d 0x292c2dc406180c2 0xd6c2c280828403)) (q (w 0x1c241b68390842b 0x168210cc09d012e 0x87629884d50452 0x1ada0f7c14103dd) (w 0x13c0a6844d0696 0x201c2d886c908e2 0x8de29a848b0b8e 0xbc4134820b0ce5)))) (q (q (q (w 0xafe29a86451192 0x90c1f987110951 0x16dc26e884b02da 0xdc21d8461046e) (w 0x8dc3e7430d8976 0x5c41684237861a 0x5342bd854d096e 0x16c42a582bf08e2)) (q (w 0x14d427a848b0b8e 0x1e9447487b2861b 0x12ec18684f50623 0xd2c4d785b68697) (w 0x1840a884f5046e 0xd2e24587d4846f 0xc3454a84bb057d 0x80215fc4f50976))) (q (q (w 0x1840a882bf12ae 0x22742d84201846e 0x269c0ab87d0846f 0x1e9415fc03706ba) (w 0xd6e2c8876a861b 0xc361ad830d0b69 0xc321b6c23f1115 0x240424581d708c2)) (q (w 0x1c143658342861b 0xdc0ab43438f52 0x79c3fc8a5d0432 0x5f40c5810708a6) (w 0xb3420884b70962 0x16c409782db113a 0x1644341853f08e2 0x13d41a184610b8e))))) (q (q (q (q (w 0xd744d3410783ae 0xafa0abc1570317 0x75c2308343020e 0x804186890109ea) (w 0x16d4030815109ea 0xef436f866c820f 0x227423786f3025e 0x171c2d882f10016)) (q (w 0x21e428987cf102a 0x41c3d388270346 0x184100830d1202 0x16da005c15109ea) (w 0x54427a800b14a6 0x1842c8876c820f 0x55c2da42bf8402 0x41c15f8461006e))) (q (q (w 0x54427a890103ae 0x292c2db41078402 0x2e005810702af 0x1bcc33f8a6d13dd) (w 0x16c416782cd05e2 0x171c341853f08e2 0x18440a800b02a2 0x184005834b0faa)) (q (w 0xb52005c00b110e 0x4bc16b4061849a 0x82c2a5854d1252 0x844356410786c6) (w 0x54645f89290cf2 0x2e423b81550739 0xb5c0bc82130cf2 0xb5a0aac12f05aa)))) (q (q (q (w 0xf1442a42018416 0x55445f81510cf2 0x167a083c1070c8a 0x1e7a0a8c7f70da6) (w 0x11e40a88839020e 0x5dc45f41078fee 0x19e4109891705ae 0x140a0aac8150d92)) (q (w 0x24fc26a819503fe 0x1b4c25d89ad0852 0x1eba126c7f70fd6 0x1fdc36984f510f2) (w 0x1d74015824c857f 0x17a431282bf0976 0x12ec35987290906 0x1f8c0a887f7057a))) (q (q (w 0x1b4c2d0814705ce 0x54600581510fee 0x542126c4b70fb1 0x41e005810702aa) (w 0x17441ab8371068d 0x20b413b82750776 0x25b43df8963115e 0x13d43ae86bf0f16)) (q (w 0x12ec37686b308c2 0xbfc09141518c92 0x9d40c982c50596 0x75c41381a90006) (w 0x185c0a884fb0f5e 0x17a42f687d90c0e 0x1acc3948461010a 0xb8444d87e30976)))))) (q (q (q (w 0x2774298852f0da6 0xe00587f70f3e 0x235c3fb4107820e 0xb640b9824c82a3) (w 0x22fc09785790af6 0x1b2440a86790426 0x1fdc16d889b0fd6 0x2c083800302a2)) (q (w 0xe00587750b22 0x2e4a988a30ba1 0x41e3dc89b30f79 0xd8c379881514b5) (w 0xe3a0a8c1b1035a 0x93625d8155889e 0x82c16b812f1415 0x13ba15fc2ef1522))) (q (q (w 0xabc15f89f90b3e 0x22c417780bb04fe 0xafe23c848906c6 0x81636482050725) (w 0x81c1e482650495 0x102403882050a86 0x4ac0978981081a 0xafc40a846f08e2)) (w 0x13e40a8824d020e 0xa8c00309ee 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,0x1fc0f807883a41cc0db),(4,0x332042011004800c004),(5,0x6140c404201d808800c004),(6,0xd705f02e016e09f),(7,0xd8067026010805201c009004000c004),(8,0x6702b813c093),(9,0x6702b814609e),(10,0x67030c15c09e),(14,0xf00610288124070),(15,0x26010805202500e0048020006),(20,0xae05201c007c032014),(21,56631425884201),(22,69825095983126),(23,47834259382294),(24,0x610288124007),(27,6913015815),(29,13423149193),(30,0x61028812e092),(31,0x6702b814e09e),(32,0x638308144092),(35,0x840120030009),(36,0x840120050009),(38,11275534473),(39,0xe6067032018e0c2),(47,0x33204c0160070020004),(48,0xbc05d82bc15609a),(49,0x5e02b814807e01f),(50,0x3c41ce0e10648318188088),(51,0x5f02dc14c017),(52,0x1cc0d7067032015c09e),(56,13691617436),(60,0x7f02f015c0a401f),(63,0x32a04e0170078020006),(64,0x71027013006201e00e004000c004),(65,68724980293705),(66,1024029),(67,0x61028813e092),(68,0x6102bc144092),(69,0x678308144092),(73,0x29406a03101680a404e0260118088043),(74,68723637944349),(79,0x5b829812c03f),(80,0x73032c1900c7),(81,6912663593),(82,0x6100e206d0260070020004),(88,0x23403a019807803801b),(90,0x61028812e095),(95,0xc4814809804201d80c805802200b004000c004),(97,0x11400e006002a012),(101,0x7603a41b60c5),(103,0x29406a03381880b40570290130088043),(105,0x26007001e80c405c028),(111,0x4e01b00b803c01800b8048020006),(112,0xc2051027c132097),(113,0xc205b8288132097),(118,0xff05b829813e093),(122,0xb604f026012e092),(123,0xd604f026012e092),(124,0xd605b027812e092),(126,0x3f017c0b404e0170078020006),(128,249),(131,0x1f80f006b01fc0ce056),(132,0x6b026c130097),(133,8389492781),(137,0x3a81b60bb05a82b0144093),(138,0x7502e80fa05c),(139,1564852),(140,0x1d60e106d832c15809f),(143,0xb604c02100ec05802200d804000c004),(146,7248511044),(147,0x1e40ce0570270108076037019004000c004),(148,0x6e036c14209d),(150,0x7e02e80fe07c),(157,0x1f40f207101d80dc020004),(158,47832917016605),(159,34088618950685),(162,5503483933),(164,0x5c01e0074034019),(167,0x1b60ce065030c1760ae),(168,0x3f81f80f807483981c20db05d82d40fe067),(170,0xe106b83240ce062),(171,0x7302e80fe066),(178,0x1780b6052027012807e03a0170048020006),(180,7248601156),(183,7248076835),(194,0x1200108078038018),(197,13422370833),(198,0x7e03801ba0ad),(212,0x12401600a004a022),(213,0xfc07303200f806c),(218,69822679687203),(219,0x1e20eb05d82d415a0a9),(224,0x24c03601700a004e022),(225,0x24c06601700a004e022),(226,0xaf05502a41480a3),(231,0x1ce0ce05d829014609e),(233,0xe705f02e016e0af),(234,0xe605702a014e0a2),(237,1024045),(238,50033617788953),(239,32989107314727),(243,0xe905f02dc152096),(245,0x1840ba05102480fa05c),(246,0x3241700b00548298148099),(247,0x9801c00ba03c01c00b005001d),(256,0xeb05e02ec15a09a),(263,53881908715575),(266,8389238857),(268,0x6b019c092011),(270,8389410861),(272,0x7d01f00ec06402d),(274,32439351566358),(275,0xbe05c02dc1520a3),(280,0x5f02ec15a09a),(282,0x8d01700b605202500e8038015),(283,0x2000fd07603701980bb),(286,0x3601a00c906202200ce062),(287,0x12a01d00b0056027),(290,0xe9073036c18a062),(294,0x70835c192067),(299,0x1b80db05d0278138092),(302,68727060406313),(305,0x3e013007a03a0160070020004),(309,97318457409704),(310,0x7802fc1620ac),(316,0x2100e806c033011004800c004),(328,0x7f03e0174078),(329,56630687899670),(335,59927544922157),(338,0x3f01f00e605d02d815007c),(345,0xd705b82d414c099),(348,0xff05d82e016e0a6),(360,0x19c0ba057027813809b),(369,68727060521005),(373,0x6702fc14e09e),(375,0x6602f41760b5),(377,0x1fa0eb06d833017c0bb),(378,0x7302a014e0a2),(379,8523595807),(391,8523309103),(392,0x700358190067),(393,8523276335),(402,0xbf05d02d815c09b),(408,0xe606702b813c066),(411,69825095983166),(418,0x1cc06c035816809c04c01600a8038004),(423,0xeb06d83181880c3),(425,8523538463),(426,0x70835c16e099),(428,0x5b026c130097),(429,16980426854),(432,0xe606b832c190096),(433,0x7083741b60ac),(434,0x7582f01760af),(437,56631426146377),(438,0x29412a03581880b404e02100e8058027),(442,0x28c056027012008e042),(443,0x28c066027012008e042),(450,0xe606b033818e0c2),(451,0xf806702b813c078),(454,0x7503301960c2),(458,0x2000e907083701920a0),(460,0x74835c192096),(461,0x6d82f817609a),(463,0xea05d01fc0d403f),(465,0x31005f02380fc05c010),(466,0x31005f02880fc05c006),(467,0x1d00d80648318184088),(472,14497276007),(481,0xfc06d82f8176093),(494,8389091357),(496,0x1fc0fc07c03c01cc078),(513,0x1500288138098048),(514,0x15003f81c00a204c),(515,7584178250),(517,0x7f03e813809803f016004000c004),(522,0xf006883381980c8),(528,51682885541955),(529,51682885148691),(530,53882177216562),(533,0x73019809c04c01700b003c01c),(534,5570330645),(542,0x29405f02d0130096045),(552,0x24a042011004800c004),(555,0xe206c027013005801e00e004000c004),(558,0x3e01c20d906b032014209d),(566,0x1f00ce05f82ec16e078),(570,0xdc06d8328176093),(576,68725584134173),(584,0x3f01cc0d606401f00bc052),(585,0x7e83841ba0ac),(586,0xe705f02e016e0a9),(596,0x2f81680ac04e0170078020006),(612,58829375422499),(621,0x6e036c17e09f),(628,0xe8073833818c09e),(633,14697603147),(643,6912786499),(654,8389320781),(669,0x7e83b41d609c),(671,0x7e83c41da09c),(674,0x7e83741b60ac),(693,0x67027010805202700f0048020004),(697,0x6702b811c05c02200f0048020004),(710,0xba05b01fc07e03a),(714,0x31a04201b80cc00c004),(715,0x5400e004c0248110052019),(716,0x7d03600f807001d),(722,0x7301f40d6044),(723,0x7d03880f807002d),(733,0x6702b813c097),(740,0xff06702fc16e0b4),(742,14832083052),(744,0x30a042011004800c004),(745,14697865323),(746,0x312042011004800c004),(747,0x189031804800c004),(748,0x31a042011004800c004),(749,0x322042011004800c004),(750,0x32a042011004800c004),(751,0x32204c0160070020004),(752,0x33204e0170078020006),(754,0x6c035c16e09f),(755,3252489),(756,0x30804c0160070020004),(757,0x31204c0160070020004),(758,0x31804c0160070020004),(759,0x32204e0170078020006),(760,0x32a04c0160070020004),(761,13825794206),(762,0x30a04e0170078020006),(763,0x4e02600b805801e00e004000c004),(764,0x31804e0170078020006),(765,0x31a03a01b00cc044012),(766,0xd705f02dc14c09f),(767,0x7101f00f007002f),(768,3252501),(770,0x1d00e705f82e016e0a6),(771,3186971),(772,3219739),(778,3219749),(779,3252517),(781,3186983),(783,3252519),(785,3350823),(786,3186987),(787,3219755),(789,0xd405a01700b005602200f0070036012),(791,0x7f83c41d20be),(793,0x31203a01b00cc044012),(794,3187007),(795,3219787),(796,3219805),(797,3318091),(798,0xfc06702b813c07c),(799,0x610288124005),(800,0x6500fc03f01d00d805c01e),(801,0x610288124011),(803,3252551),(804,3187019),(805,0xf007502d00fa06d),(807,16913473660),(813,0xc205d028812403a),(815,3187039),(818,884741),(819,0x6c035c19e0c9),(821,0x7c03801b40d404c0160070020004),(823,0x3f01740b603e00e0064026),(826,0xea061028812406a),(827,0xce05b02b813c036),(829,0xf0075039819c0bf),(830,53881573171235),(832,0xc201f40e205c01d80b0020004),(834,69825095778335),(836,0xec07583281760a3),(837,8523096095),(839,0xbe05c02dc15e0a9),(840,8389533737),(842,0x7e03801b60c5),(844,0x700308144092),(846,8389492827),(848,1040431),(850,0x7003680fa05d),(852,8389484580),(854,0xdb05e02ec154093),(856,0xfc061028812407c),(858,0xd605401e40ac039),(859,0x5d0270136097),(860,0xc205b0288124036),(861,0xd606702b813c056),(862,14765744203),(864,0xd60618278130097),(865,0x7803a80fa06d),(866,7248633924),(868,0x7583701b60c3),(870,0xf005d01f40da03a),(872,0xfe07501f80fa044),(873,0xfe07501f80fa06d),(875,8523595835),(877,7181492262),(881,0xea05b01f40da036),(883,62129655504975),(885,0x3e01d80e006e026),(887,98967321780281),(889,0xdc06d830c1760ac),(891,0xdb06502e813c092),(893,0xea06e83381960c2),(895,0x5d02d8168033),(897,0x5d02d00fa06c),(899,0xd705f02dc14c093),(901,0x6402d00e206b),(903,0xda06702b813c05a),(905,13355540583),(907,0x3a01ce0b805a82a4146088),(909,12483723391),(911,0xf005a01fc0fa067),(913,0xce05d02b813c03a),(915,0x4c02100dc06602c00e004000c004),(917,0x7f82f01760af),(918,92369178271801),(920,0x5b02600f2039),(926,0xea04c01e40d4039),(931,0x3b01d60dc06d834019a0c4),(932,0x5b02a00f2039),(1020,0x5b02d00f2039),(1021,0x31004e0170078020006),(1022,0x6e82e8136097),(1023,0x67027010806e02700f0048020004),(1024,0xdb06783181880c3),(1025,0x7383841ae0c9),(1026,8523309111),(1027,0x7583701b60cf),(1028,2761035),(1029,0xdb06b832818c0ba),(1030,0xec075836c1860aa),(1031,0xdb06b833c18c0ba),(1032,0xce05702a013c028),(1033,8389353501),(1034,0x6e036c176093),(1035,0x6702b8138084037013805c020004),(1036,7181254698),(1037,13356228766),(1038,8389484618),(1039,7584178218),(1040,0x12a01d00c4056022),(1041,6577414194),(1042,7248601124),(1043,6577266724),(1044,745477),(1045,56630956449871),(1046,56631426211919),(1047,6912770084),(1048,843781),(1049,0xb705a82a414c096),(1050,0xe705c02dc152096),(1051,0x73835c186096),(1052,8389361723),(1053,712709),(1054,68727060881444),(1055,0xe706b8324132096),(1056,1884165),(1057,0x1ae0c906302d813c092),(1058,0xfe07801c007e037),(1059,0xe705b82d4152096),(1060,0xff05e02ec16e09a),(1061,843814),(1062,6912786470),(1063,56630687899686),(1064,843846),(1065,8389533788),(1067,8523489359),(1068,8389533756),(1069,8389533755),(1070,56631426211913),(1071,58830785011785),(1072,8523595831),(1073,0x5c02dc12c027),(1074,1753093),(1075,1040439),(1076,0x7501f40da005),(1077,0xd806b833c192096),(1078,0x3a01700af0548290146088),(1079,0x7f839c13c005),(1080,0x3f41b60d7065031817409e),(1081,6174687309),(1082,0x3a01ce0b805b82c0152088),(1083,1663173),(1084,7248560201),(1085,68727060914268),(1086,8389484636),(1087,0x1e00b603f81f40ce036),(1088,7584178249),(1089,0x7f83f41e20be),(1090,0x8003fc1760b7),(1092,14428987415),(1093,0x5280d606202d013808402a),(1094,0x3800c8058026008),(1095,34088618926117),(1096,0x7f83c41c20be),(1097,56631426162767),(1098,7584178244),(1099,53881573171255),(1100,0xf1075833814609e),(1101,8389484604),(1102,0x7e833017a0bb),(1103,876621),(1104,8389533741),(1106,0x3b01c00dc064016),(1107,68727060914235),(1108,0x1d40db067033012e093),(1109,7584178212),(1110,0xe8073831816e0a3),(1111,6577381426),(1112,6174728212),(1113,0xfd07582f81760ad),(1114,6174728260),(1115,6174687305),(1116,7584186409),(1118,6308945942),(1120,12684599388),(1121,56631157776457),(1122,6912663587),(1123,56631425949737),(1124,0xfd075836c1760ac),(1125,14832083003),(1126,7181492294),(1127,0x7d02d814809401a),(1128,0xff073835c16e097),(1129,62129655382057),(1130,68727060791356),(1132,68727060840516),(1133,0xff05d82dc14c096),(1134,0x1d40db0670330176093),(1135,0x1b607d01f00f0076032),(1136,0x6702b8148092016),(1137,0x1fe0fc07c03c01c00be),(1138,0x19c0ae04e02100f8070037019004000c004),(1139,68727060914224),(1140,6912925769),(1141,1040443),(1142,6174761033),(1143,0x7383601ae0c3),(1144,8523571287),(1145,0xfe05d02d80fc03f),(1146,6912884786),(1147,0xe705f02dc16a0a9),(1148,1564799),(1149,5369307206),(1150,0x2600b00500250110070020004),(1151,0x78839c13c097),(1152,15705358435),(1153,68727060881481),(1154,8389533776),(1155,0x8003fc16e09f),(1156,0x3b01c00dc064026),(1157,32439351566374),(1159,0xea05d01f40d403d),(1160,0x5e02b81480a204f),(1161,0x1b00c9044014408e045),(1162,11476541547),(1163,0xeb05f02f01760a3),(1164,0xbe05e02ec14e0a3),(1165,0x3241700a9050026412c094),(1166,0x1f80d606401f00ce047),(1167,14429634631),(1168,0x75839c13c097),(1169,68727060914236),(1170,30788271939592),(1171,69825095983174),(1172,0xfe06702b813c07e),(1173,0xff06b82dc14c09f),(1174,0x3601920b80548280132094),(1175,0x70835c1920c6),(1176,0x3a01b00d00648318152099),(1177,0xfc070037417a0b4),(1178,0x4900d803701980b0050004),(1179,1368167),(1180,0x5f02e016e017),(1181,7181320242),(1182,0xfe04e02600fc07602c00e004000c004),(1183,58830784970802),(1184,0x30807d02e80b0020004),(1185,7583957033),(1186,10805797016),(1187,0xd705f02e016e099),(1188,0x7903880f8078029),(1189,0xff067030c17e0b7),(1190,0x6c035c16e099),(1191,0x2000ff070835c16e099),(1192,69825297080351),(1193,0x185029808800c004),(1194,6107578445),(1196,0x9203801800a404c019),(1197,7248355364),(1198,0x1780b805a82b4152094),(1199,30789077336081),(1200,5503524884),(1201,0x7f03580fc053),(1202,0x189029808800c004),(1203,0x6d03580b8044),(1204,4899520520),(1205,0x6b82580a0049),(1206,0x1e20eb070835c1920b7),(1207,8523538511),(1208,0xbe03e01e00ec06401f),(1209,0xfe05f82d814e09e),(1210,0xfc07803a80f8044),(1211,14765744335),(1212,0x6702d015c09e),(1213,8389091373),(1214,68726389317673),(1215,5839044630),(1217,0xfe07c02d80f003f),(1218,6308945990),(1219,6174761028),(1220,0x4e02100fc076022009004000c004),(1221,6912548899),(1222,0x6b832416e099),(1223,0x35817c0b705782a413c09b),(1224,4161208337),(1225,0x2881380980480160070020004),(1226,5839142919),(1227,0xfc07501f00e2024),(1228,0xad05502a414c0a3),(1229,925713),(1230,69825364353097),(1231,0x1840288138098048),(1232,68727060693040),(1233,51683221266458),(1234,8523571279),(1236,0x1fe0f107083701b00d0),(1237,0x3801b80c805e016),(1240,0x6b02e80a603a),(1241,69827377897575),(1242,0x5f026011c07e02e0160070020004),(1243,0x7803580e0053),(1244,0xe0067030815c09e),(1245,0xff05e02ec16e0aa),(1246,0x1f40d80510270120020004),(1247,0xc281380700370190058020006),(1248,0xc805a01ac0ce057),(1249,0xea07303581900b4),(1250,8389361709),(1251,0x10007f8284138098),(1252,0x1e00c205102480fa06d),(1253,0x2280b004401c009004000c004),(1254,69825095983159),(1255,7248355348),(1258,68725651423282),(1259,54431328804884),(1260,0x1e00ba03f81f40ce03a),(1261,0x7f01c00dc064026),(1262,8389492795),(1263,59380205330453),(1264,7584186415),(1265,0x6b8324132096),(1266,5838970909),(1267,5839134797),(1268,0x7f033c17e0ba),(1269,0xff06702fc16e0a3),(1272,0x29405a0270130096045),(1273,8389492813),(1274,1024077),(1275,0xfe07803a80fc044),(1276,0x7e03c01d406d),(1277,8389451853),(1278,69823149367319),(1279,0xff06702fc1760a3),(1280,0x7803a817a07d),(1282,0x5701c00dc06401f),(1283,0x7803a80fa03c),(1284,0xff07582ec15e09a),(1285,0x7f02fc16c09e),(1286,0x3f01d40e606b02e816c07c),(1287,56631426277455),(1288,0xeb05f02ec15e09a),(1289,0x2020ff07e03e01d60e0),(1290,0xff05e02ec15e0aa),(1291,6577119251),(1292,8389353492),(1293,8389353532),(1294,0x3c019c0c2057028813c070),(1295,6174687299),(1296,62129655242813),(1297,0xf007502e808803a),(1298,0x7f03c01d80eb07303701b60ca),(1299,0x70033815c09e),(1300,0xf005b01c007e03b),(1301,0xfc06b01f00b8044),(1302,0xfc07803a80fa05c),(1303,8389410893),(1304,0xc205f828813e094),(1305,0xe106c832414209b),(1306,0x1ac0ba04c00e806e017),(1307,0x7e03580f8053),(1308,8389320733),(1309,0x1e00ea05b01f40da036),(1310,0x6702fc15c097),(1311,0x7503981c0026),(1312,0xfe07803b01d60e606d82fc1760ad),(1313,0x6c035c17e09e),(1314,0xe60700358190062),(1315,15033909375),(1316,0xdc06d832813e097),(1318,0x610288136097),(1319,0x7802e80fe070),(1320,0x5d01e00e006001d),(1322,0xf007502e80fa05c),(1323,0xce05b82b8132097),(1324,0x5d02d00fa03d),(1327,0x7302d80fe066),(1329,0x7f027013005801e00e004000c004),(1330,68725651308573),(1331,0xeb05f02ec14609a),(1332,0xe605b01fc0cc03f),(1333,0xea05b01fc0d403f),(1335,0x7503800fa06d),(1336,0x7503800fa03c),(1337,0xbe05e02ec15e0ad),(1338,0x7e03a80f8063),(1339,0xfc05401f00e206c),(1340,2072800),(1341,0xfc075038017405c),(1342,0x3a81840a204901f40e205c),(1343,0x10107083741ae0c6),(1344,0x1fe0e106e835c18c0be),(1345,0xea06b01a80b8044),(1346,0xfe05d02d807e03b),(1349,0x3f81f409c04c016004000c004),(1350,53882311516228),(1351,0xfc06b01f00c404d),(1353,6912598057),(1355,0x42009003801800a4048018),(1357,0xf805d01f40f006c)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474881,get4 s2474881 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474881 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc09689b3149d 0xe5c497415182a2 0x15ba102c44f0962 0x1c543da896f137a) (w 0x11e410285250d3e 0x5443ee87e110a6 0xc2e584f70712 0xc38f877282a3)) (q (w 0x5460a8876b02a2 0x1f3c3eb89b30fa5 0x6820a8c00302a2 0x197424342078426) (w 0x1734102424b80be 0x1fdc3f885250b96 0x81600184f702a2 0x17b40ca86170351))) (q (q (w 0x1684042858b05ce 0x75c4b18a2f04cb 0x1494359872909f2 0xc3f8883d0976) (w 0x54410287f70fc6 0x1d1a0a8c1510fb2 0x6244964205881a 0x32622c82b70192)) (q (w 0xbca15fc59102a1 0x151429e848f1482 0xc0a8848b148e 0x15a41b2871a8597) (w 0xc15f82cb100e 0x23ac4338776859b 0x81444e871a859f 0xb2c15f81510196)))) (q (q (q (w 0x16b400184f7059a 0x291a065c2cd02a2 0x54451283c1113a 0xc06582cd0596) (w 0x81648a82d28197 0x1ab2165c6bd080d 0x122c3b442cd8416 0xc3615f815105e7)) (q (w 0xb2e3b782cb0ed9 0xafc00180cb061a 0x88c1f589928197 0x15c42b7885106be) (w 0xe2425d84d502d2 0x4dc3b786870df2 0xafc06585130a76 0x32e00184f702a2))) (q (q (w 0xc36151830511c9 0xafc17980cb0595 0x1daa001c00302a2 0x101a001c003057e) (w 0x16443ba40cb875a 0xc15f877482a3 0x212c11d85708007 0xb2e072803c857f)) (q (w 0xbce4a583231371 0x1ac21a1c5490005 0x4434c434783d6 0x541a3434b802a) (w 0xe641b043478022 0x1e4c53789dc86c3 0xe461a187d7071f 0xe4e00185c10b8a))))) (q (q (q (q (w 0x11da1cbc47914f5 0xd860bc817706c2 0x155c1cec3230c79 0x113c03443bb8c5e) (w 0xd8452185550aae 0x117409943bd8b7e 0x5dc4d484b70022 0x1554317857b0aae)) (q (w 0xe441de811508f2 0x11c400183430726 0xf9e1a1811508f2 0x1f843d688e90f79) (w 0xe4c1c883bd07ce 0x4a44e343bd8006 0x104c1ca89a908b2 0xa942aa83ba8253))) (q (q (w 0x13d40948479022a 0xd0c0018391077a 0xd8403442a58726 0x1a62aa862f0aae) (w 0xe462c881170c5d 0x155431785571479 0xe4415243938732 0x21f43eb42a58006)) (q (w 0xd7451543918fa2 0x162a1ddc87d0f5a 0x140a1dec4e1050e 0x146c16d82d303ee) (w 0xe4c03443e79136 0x147c0a2824a80d3 0x1ef4547835d082e 0x15544bc41ab8356)))) (q (q (q (w 0xc317831d063e 0xc6c3174393854a 0x103e1a187d0881b 0xe4c2c885d30fad) (w 0x1c9c457440f881e 0x25f45418357010a 0x13d4094875508f2 0x1e0c51788e90f52)) (q (w 0x1b7435187b70fd2 0xd0c48087db0e32 0x15e41c9859100d2 0xc152840f081a) (w 0xf54214826488bb 0x1c5410c870484cb 0x169433282648433 0x1eb2247c51b0d52))) (q (q (w 0x86424786af0356 0x11840eb84f50776 0x164403483431202 0x1a622e80030726) (w 0x1f843ad88c70f11 0x13ec094847910fa 0x16441a1890100d2 0x103c20685790726)) (q (w 0x1a622e8003054a 0x3f2094c3df08ed 0x52c16841ab82d6 0xf0c043414b82e2) (w 0x157c0014219863e 0xb464cb87ee854b 0x1e743de820f0f11 0xd0e03485ce841f)))))) (q (q (q (q (q (w 0x4521c9c37d125d 0x140448743bb88f2 0x11bc1d6840d8b42 0xeee4fc89010776) (w 0x1942207c069054a 0x6640e0845d8c46 0x2a3c203828113e2 0x25d436d881f057e)) (q (w 0x1fbc3f087e9041e 0x27e41a18393081e 0x11841f482a51202 0x1a427c81d709ee) (w 0x26dc44b8784854b 0x4400989c8881f 0x168c17086cc891f 0x123c4ee44ef8b3e))) (q (q (w 0x9940b4448f8e46 0x1e6438086cd107a 0x216c20745398976 0x14ec29c84ee8a77) (w 0x292229cc4bb1062 0x684287820906c6 0x79c07681e9007a 0xd9c1a7848f052a)) (q (w 0x212c12284dd0366 0x93429c85610976 0x13dc27c85bd03ae 0xc1a182a500d2) (w 0x1f7442d87948343 0x79c0d083ba83cf 0x5543f041a180d2 0xa54157877283d3)))) (q (q (q (w 0x49e13781268413 0x6cc09382090f11 0x16f426e84df06e2 0x1e7439286e90d5e) (w 0x1ef441687e10976 0x1a427c84f703d2 0x1f8425d80030686 0x203c2dd41a18342)) (q (w 0x9541b083991036 0x27e42e6846e83d3 0x9162af820987f6 0xe72126c371102d) (w 0x49a152c5bf04aa 0x27c21a1c37306e2 0x140414081c108ba 0x202c10782bf02de))) (q (q (w 0xfec4fc87e912ea 0x1fbc23083e90abe 0x12ec26e83671096 0x7a60f485be86c3) (w 0x9544a58323091d 0x14e40f343998b7e 0x9140f481d70732 0x1a427b81a109f2)) (q (w 0xa9410741e78006 0x12ec0f48a8f06c2 0x75c0d081e70fc2 0x1a400184f909ee) (w 0x79e26185008343 0x22a423b83df08e1 0xff440740b7816e 0x1e3c42f879683d3))))) (q (q (q (q (w 0x3d2107c7950f1a 0x2342b340f588a6 0xac407b4245811e 0xe6625d88ae86c3) (w 0x2a321cec4bb0ed5 0x56c31543bb87aa 0x56e19983350472 0x11c211cca790341)) (q (w 0xe542af85610296 0x13dc11c85c30916 0x52e0d080690006 0x1e621cac2a30f05) (w 0x101c3e943d59156 0x11bc22ec3ad0fa2 0xfec33d85be891f 0x13de24585c308de))) (q (q (w 0xc0d0814b0472 0x149454d414b80d2 0x52c03487ed0fe6 0x16440a5877080d3) (w 0x1ff423b406980d2 0x7a433d414b88de 0x2fc3fd41a18b7e 0x23141b981bf102e)) (q (w 0xd7c1ab84dd09be 0x9bc25d841709a6 0x1a60808068817f 0x1e7a11cc58f0ee9) (w 0xd743d744f993b2 0x1f4c4d987d88a73 0xfd41ed84148a77 0x15060098a1c882b)))) (q (q (q (w 0x150e3e9885b0f25 0x22e22b4c55f0549 0x22043d2457d8a2a 0x160628a876c8aff) (w 0x1e4c2d2c8eb0fb1 0x1f5c29d87ce8b5b 0x1b41ef82568a77 0x4400a86f7071a)) (q (w 0x16be0ab87e284af 0x15d22e0c8510fc1 0x181c09145cd8806 0x18ae20b87b28c47) (w 0x220a317c9010b15 0xcea2e4c5550b92 0x27c2322c0990136 0xf2c21e465d8796))) (q (q (w 0x10f615e8a848797 0x263a015c4c30055 0x199449a466d811a 0x19ce04e89bc8ce3) (w 0x115a007c665001d 0x106446744578cca 0x19ee17186808cf3 0x19fe22c84131261)) (q (w 0x1fc227cc4f90f39 0x227c1db46818a4a 0x21fc3c44683880e 0x27fc18f834a8d37) (w 0x53e1e3814e8697 0x4bc533808d0432 0x16fa35ec31f0433 0xdc428346bf863e))))))) (q (q (q (q (q (q (w 0x1b7e11882168a0f 0xfc2dd88db0ced 0x1c6e2aa863c8ddb 0x158400989ff0431) (w 0x1f442be87508433 0x29dc3f7471f8fa6 0x1d1e18d83e68e4f 0x11d23fec3570b29)) (q (w 0x11d62d5889d0782 0x1dba403c35908ed 0xc5c34745818b02 0x1f442bf87d28d1f) (w 0x11dc37d84708aff 0x202e183828a8df7 0x201a407c8670efd 0x205e22284470142))) (q (q (w 0x9aa418c0f30b75 0xb5a124c5830492 0x72c0f9406180c2 0xf422641cb84ce) (w 0x1c642fb42678082 0x11c2135c6a30dba 0x53a2c1c23106c6 0x21a0a7c08d011e)) (q (w 0x53c09783c314ce 0x1e2c34d878090ab 0x1cec4d9873e8d37 0x41e08387b490ff) (w 0x22227cc4f90f29 0x205410682030de6 0x221e28d8a6a8de7 0x1d0a451c4c30a05)))) (q (q (q (w 0xfec23b487f90fe 0x22ee47c829a9153 0x99a45fc95b0f51 0xe6a463c0150026) (w 0x4a446e439b825e 0x233e49984708253 0x4a609881291029 0x1db246bc8b10f79)) (q (w 0x22fa46dc76f0e16 0x22043d748bf8d52 0xb6246ec7f10fd6 0xc1c3c446df8dbe) (w 0x243604686de91cb 0x1eb248ac5451265 0xc7c486492d9102 0xc7c1cd490d825e))) (q (q (w 0xfec1a684e88737 0x24be302849489d3 0x289a498c5250fa5 0x42414d49338abe) (w 0x1bec03686b6926b 0x1fca35bc14b0792 0x15ba4abc7e70a36 0x101c3f449818a2a)) (q (w 0x2074487498f8fde 0x173a4c7c98f140e 0x1f824c9c5bf0a9e 0x1a7e34f87150276) (w 0x1c563de884f0f59 0x7d613481b103e9 0x1682134c5cf0341 0xac414b484f93f2))))) (q (q (q (q (w 0x1e5434f8780932f 0x1af41c3469f8fba 0x1dbc4918772934f 0x26043f749a98eda) (w 0xc7c0978230935b 0x1bce3798a148463 0x4ca4d7c31d14e5 0x1b603683bf010e)) (q (w 0x4ce1fc834d0df5 0x72a1dfc7f90ee1 0x11da3fcc2b50096 0x40c37841338266) (w 0x26f61ab801e9373 0x1a0c4c088090805 0xd5c44f87cf105a 0x1f4448087b3112a))) (q (q (w 0x93436d46838fa6 0x103c3cc424d905a 0x1f8412687889013 0x1f3c1a1877e849b) (w 0xd406f43438072 0x440098a7c81bf 0x25e441988109393 0xccc10d82c29067)) (q (w 0x26bc2a242c385ba 0x141c09345458de6 0x15fc1c48682824f 0x15842b284610876) (w 0xa541b0829a8d07 0x25fc41681aa86c3 0x1e4c1a184bb087e 0x265441d87cf0e22)))) (q (q (q (w 0x2dc14d41ab882e 0xc842f980b786c2 0x234048840f0ede 0xd0e3f287dd0986) (w 0x18ba207c5570d05 0xa1c270468384de 0xc7447149af8886 0x225e25d889691c7)) (q (w 0x123a4e8c3791085 0x155c2df85450b56 0x155c471831d0ac2 0x151620787b2891f) (w 0x16ae46688890515 0x22263c982fb0efd 0x23341b380cb10e1 0x15142b2808d0f9e))) (q (q (w 0x15843e987d1091e 0x159413445458aae 0x123c20785450f66 0x103e17088de84d3) (w 0x103a134c55704d1 0x232c238448f84de 0x9a62b082688a8b 0x9a2438c01913a1)) (q (w 0xd743d542698202 0x237e2d4846e8f57 0x1b3a284c1ff0a11 0xd601c803512fe) (w 0x17d42e880db005d 0x265e073899691c7 0xc8c4f5894b1439 0x274e0df884a93a3)))))) (q (q (q (q (q (w 0x15c42b789e70101 0x15c24ecc99b1076 0x165228cc25f0a32 0x1396272828906e2) (w 0x702117c22f042d 0x222c0fd82c11292 0x1754004861d0ca2 0x9d44c4827704ea)) (q (w 0x1722004c58b04ee 0x19cc2b741fb8b22 0x262609d87828b93 0x1b141328a171379) (w 0x21f435484bd113e 0x1f5c3bf80850a36 0xd43e8883b0e22 0xb5243ec7b314f2))) (q (q (w 0x29124f6c12f063e 0x2404157804d074e 0x67c4cb82b908b6 0x6c16c88cf070a) (w 0x1bb4486812f13da 0x173c2bc854f0aaa 0x29e4134831b0b7e 0x1f5a1c2c87d0502)) (q (w 0xe141c7887d94f2 0x233e1918996870b 0x26aa4f7ca750b15 0x17a42ec88e301b6) (w 0x9bc4f748e38bda 0x544e449ab8f3a 0x27c636d87e89393 0xb32501c269144d)))) (q (q (q (w 0x299c04388c908ea 0x16fc513814f025e 0x157c134834b04d2 0x9a4499414f870a) (w 0x53e0a7838510aa 0x157c0a7831f1405 0x2154376414f870a 0xb36140831b0abe)) (q (w 0x238c30681230585 0x9bc14580db0bb6 0xa8c0df82888247 0x1e4c44481ab04de) (w 0x11842d9814f0f9e 0xd4421841ab8efe 0xb0e364834f08f2 0x6ae1c285590355))) (q (q (w 0x17521a5c5590f9d 0xe9c3308043111a 0x22f422d87390956 0xa5406680e7053a) (w 0xb0c34c818f0536 0x20b40d9836701da 0x12ec425815909ba 0x16cc2308a270622)) (q (w 0xd2c283841700d2 0x15640a780351076 0xbcc1c282690356 0x157c3d981ab04d2) (w 0x284c2df4043870a 0xb8c4a0867a80d3 0x10e02187d4829f 0xc7c4ff801504cd))))) (q (q (q (q (w 0x243400d86fa8357 0x9a409488c7025e 0x245c13341298086 0xbc4356880d0356) (w 0x6ae464853d0416 0xa2a179c011118d 0x11c2188c77f1112 0xe0422681750b52)) (q (w 0x220c2b385bf05e6 0x236a1a5c2690086 0x11341bf834f8b22 0x159c094834b0d6e) (w 0xd2e13480431106 0x5e40bb81330899 0xe141a58992870b 0x116e021826905e6))) (q (q (w 0x1f3c23ac90109b9 0x11c222dc45b06ce 0x116c2268175072e 0xbcc1c281290696) (w 0x1564094c04304d2 0xe5e42887ce8697 0xe5a22dc0e913c5 0x14f61a5839786ce)) (q (w 0x164439886ff0621 0x14f422680cd01d2 0x10c13481ab05e6 0xe5c22641ab8252) (w 0xbcc0d580f30623 0x6ae13480430696 0x6ac03481790621 0x4a4134804305e6)))) (q (q (q (w 0x4a62b180698696 0x1a40d5c5550afd 0xc4422a86668623 0x205a188c0690086) (w 0xd64454434b88be 0xc441a5837d089a 0xc4609480690086 0xc6c2df83fb11bd)) (q (w 0x237a188c31100d2 0x4a418881a108ba 0x157c03480430aaa 0x2454356412980d2) (w 0x20540c682170226 0x1a2089c2690116 0x210c0d5418d87fa 0x23c4008113002e))) (q (q (w 0x634094869500d2 0x44e034855f0086 0xc6c2df85550b9d 0x44e09480690226) (w 0x44c02181e900d1 0x1b41e440438faa 0x4437d86f70022 0x10e080804280d3)) (q (w 0x243a036c3ad131d 0x23f2089ca071276 0x22845118483137a 0xf54151809510a6) (w 0x1b1c38087970f32 0x9cc13782710d1a 0x1dda089c9ab0226 0x105c089878913ba)))))))) (q (q (q (q (q (q (q (w 0x4ec3bd411393f2 0x1e3c3dc87bd0253 0x1bca0c6c6930e12 0x21ec491847905b6) (w 0x238c03d830c8343 0x105c45784c5098e 0x9a62ca89be8357 0x93420186530cae)) (q (w 0x141c41682a3113e 0x1fbc4d685c11102 0x240439287e90fc2 0x2804395424d9076) (w 0xf9c3c1424d849a 0x240401a824d0f12 0x170c2b285c5063a 0x6843de424d8086))) (q (q (w 0x171412687b90f6e 0x19ca126c0430b86 0x217c28b856f105a 0x1e5a186c4c31012) (w 0xc3438c87e50276 0x28ec4ee430d9076 0x283434f830d0eee 0x170c2e2824d031a)) (q (w 0x1fca0c6c5650086 0x17143f685c30342 0x2a6c0c687e70086 0x1f9c3f987ed0a2e) (w 0x10c2e185c5031a 0xd8416d89a8831b 0x171404683c31376 0x94c12783210b86)))) (q (q (q (w 0x2da126c043031a 0x94c190808d0122 0xc3628b8702816f 0x1db2188c3430f31) (w 0x2dc3b98311061a 0x17142b2818d049a 0x111205bc0430b86 0x3d6021844d01ea)) (q (w 0x6843f488cd0fc1 0xc741e180f506ce 0x170c2b2808d016e 0x23343ee418d8086) (w 0xf0c07a8367031a 0x159404680b7063a 0x63602185c50b86 0xd9c0c684750fb5))) (q (q (w 0xc742b283c301ea 0x2dc02185c3011a 0x936401892c831b 0x1f82186c7e90086) (w 0xbec151830d0b56 0x1e743c487ef04de 0x123c3c2430d8fd2 0x13cc52a43118f32)) (q (w 0x145c34f84c3081a 0x1e6451483108687 0x1c644c487968623 0x159418883430d46) (w 0x170c2e2818d061a 0x24b20c6c0b70086 0x13741b38445089e 0x1fa43f787e10986))))) (q (q (q (q (w 0x27e445c430d8086 0xb6c503830c8687 0x6342b2824f1376 0x10c2e285c3016e) (w 0xd2c03686f68697 0x63419082530e0e 0x10c2e185c5011a 0x4cc53f40b7816e)) (q (w 0x1f9a099c04308e2 0x1fcc2e287ed0342 0x2a6c02185c3016e 0x1f9c3f987ed0a2e) (w 0x10c2e285c3016e 0x21ec27981e6816f 0x9542df418d8a2e 0xd2e19085be8343))) (q (q (w 0x1eb205bc0b70341 0x9c4228439790f2 0x1abc4f78a170ce2 0xd5c53a89f90dd2) (w 0x27e445c851912ea 0x17143f787e90f12 0x10c2e187bd082e 0x29d41d6850487ab)) (q (w 0xd8c0fb847313f2 0x18f4097823105b2 0x1fa42e2831b0ac6 0x3d2118c0430b86) (w 0x4bc098863d0706 0x2dc11883d50266 0x1e22118c0430b86 0x1d6a1b1c4171356)))) (q (q (q (w 0x16f43b988f70686 0x17143f787bd06c6 0x8c412680430b86 0x17142e187ef0fd2) (w 0x19341b642318086 0x105c2c585950c52 0x130c26f837106e6 0x9141b08772849b)) (q (w 0x9343c4831b0786 0x1ba43578461057a 0x6cc28c87bd09ba 0x1fa43f084c309be) (w 0x49c00443438fde 0xdc426f83430f3a 0x1ef420b84dd06e6 0x1ba4357872508c2))) (q (q (w 0x1fbc3f487e10986 0xff4540846e8013 0x22093c31b07f6 0x17142e18231061a) (w 0x122c26d42318086 0xd0e02185bf061b 0xd86021848b12ed 0xd841b6c59112f1)) (q (w 0xd8a1b0c343016e 0x16fc31e82a5063e 0x24152c7bd0ac6 0xd8c35f871a86c7) (w 0xd8e05b823106c2 0x2834483871b0011 0x8c41b082a506c6 0xc6c1ac4009816e)))))) (q (q (q (q (q (w 0x7a4226847708a6 0xbcc40d83fb1486 0x8c400485bf070a 0x812004c0b70086) (w 0x145c2d082db0b7a 0x540098675003a 0x7a602185c50022 0x81649182db13d9)) (q (w 0x2405b839b03d1 0x1374450824c83d3 0x18fc01886750986 0x4c3768331003a) (w 0xaf435d8011002a 0x1b143fe893a8463 0xa960c28338849b 0x9941acc67311a5))) (q (q (w 0x12f445588810d8a 0x28b21b0c87b0a2e 0xd843dc43638b36 0x7a21b9c6930e12) (w 0x7dc1a2439b8ac6 0x21ec24185bd05a6 0x168416d82e91076 0xfa41cd84611142)) (q (w 0xd16004851703d2 0x20941ab800f04c9 0x1f742cd89f902d2 0x120c35386e10e3a) (w 0x2450b808506c6 0x10c2e287dd0986 0x9960b584aa801f 0x2400787470f09)))) (q (q (q (w 0x17141a287dd0986 0x17141b9839b0086 0x240f483e90086 0xd161b889ae801f) (w 0x17b40d585950b0e 0x27ca1b9c085082e 0x5ac14943c38a56 0x2142e489d91186)) (q (w 0x230c132829282d7 0x166c4fc816a84cb 0x1f9436e86a307d2 0x5ae3db80430b8a) (w 0x1f6a149c9370571 0x7a41cd800f02d6 0x204473400f8012 0x1b9c488856e82d7))) (q (q (w 0x5641e1816b03d3 0x1b1c38087231362 0x168417482e10d1a 0x233c3bb416b8a2e) (w 0xe6e39187610e66 0xb84346870106c1 0x5ac1f485170b42 0x5ae05b8009001e)) (q (w 0xd863cc82e1140d 0x3c02185c502d6 0x229c3dc416b8012 0x1714004816b0f1e) (w 0x19d20b5c00f0086 0xf5600a80110026 0x3c0b5890f140d 0x3e02185c50012))))) (q (q (q (q (w 0xd8a093c1270085 0x11bc23c80090b8a 0x4c409380f507f2 0x2dc099812f05e6) (w 0x11ba0b5c00f0086 0x5d422384af00da 0x17142cd856305e6 0x1e52036c1330086)) (q (w 0xd8428b89dd031a 0x5ac02185c500da 0x1b60078009016e 0x3d41be89030f51) (w 0xbcc2b181270fb6 0x1f940998131025e 0x213a07ac0430b8a 0x3c03680f5121e))) (q (q (w 0x166c05b80430b8a 0x9342f6400f8012 0xa8c2cc84831142 0xc400e85171392) (w 0x21bc17c84170c86 0x5400880130a9e 0x158c2df86bb0dda 0x15b4118406d8d7e)) (q (w 0x21ec23c897681eb 0x118435f806d01ea 0xdc4143844281eb 0x49e20b859509ca) (w 0x4ce29085230bd9 0x167c17384830bd9 0x4ce04281330b42 0x22bc09983450b29)))) (q (q (q (w 0x105c321863f0062 0x5400880130986 0x5ae19886bb0dda 0xdc42218285024d) (w 0x130c15181330b2a 0x26dc3ee8785127e 0x1c7437086a70f72 0x221435f816b0aaa)) (q (w 0x2400780f500da 0x28bc1b9406d816e 0x1c6436e86a31202 0xdca07ac7db0546) (w 0x1eda0b5c2a30786 0x15543f288a101ea 0x158c44287830012 0x3c05b86bf07aa))) (q (q (w 0x114c403406d80da 0x206c52183fb089a 0x221403685bf05e6 0x3c05b80430d7e) (w 0x3d62cd811280db 0x241c4a589eb00d1 0x16fc17c854f01ea 0x2dc004800f00da)) (q (w 0x1ee4483812880d3 0x1a4c38486bb0f1e 0x3c05b854f00d2 0x1e52034c00900da) (w 0x49c49f40f58d06 0x264409980f50986 0x105c151883b132a 0x1ddc37189dc81eb))))))) (q (q (q (q (q (q (w 0x3d62df82f901ea 0x1dec13782fb081d 0x95a07ac0f50f1e 0x2dc03480f5120e) (w 0x1a6004806d001e 0x120c0d5854f0fb5 0x1f9404a88390442 0x1a8c1ca813b05f6)) (q (w 0x1e0c13787190dba 0x1edc1ea8797120e 0x1b400780b700d2 0xe1417940698012) (w 0x3c05b80690b7e 0x166c2aa8208801f 0x1f9a004c00f0012 0xe1c2e287ed040a))) (q (q (w 0x10c2e187f3016e 0x1fb428b8a9b0012 0x10c2e187f30b8a 0x1fb2007c0090fce) (w 0x1fcc3f3854f114e 0x3c35f879b0686 0x1a600480b7070e 0x1f9c034893f0fbd)) (q (w 0x1e1c13787bb082e 0x3c35f879b120e 0x1a600480b7070e 0x3c03483850b7d) (w 0x3e00480b7070e 0x1a62b1818d0fbd 0x1b62b184f70085 0x15b403680690fe5)))) (q (q (q (w 0x1a600487e7001e 0x2403485550fd9 0x22840b54009801e 0x10422686bb001f) (w 0x190c31f8031003a 0x16ec00883310cee 0x86435e863d002a 0x1dda034c5610ab2)) (q (w 0x1564004406d90b6 0xf5c1ec88b4816f 0x1b9c283812301eb 0x36c2b9898501fa) (w 0xa2c0df81bd01ba 0xa8c137813d0cde 0x1ba43ce841705f6 0x1f843de87250d5e))) (q (q (w 0x3c3ca40db8f12 0x1a3436387010f1e 0x664056815a8227 0x229404a82c5058e) (w 0xb8417d82e31212 0x44a091c2a30226 0x36c036812304de 0x13a036c4fd0b66)) (q (w 0x113422784af0d92 0x1e72027c043088e 0x99a089c2a3044a 0x1c8c08c80ef1332) (w 0x6ec3a585610a1e 0xf1c066828d0366 0x3be15180430296 0x4662c3828309bd))))) (q (q (q (q (w 0x169c0dd88fd1079 0xf0c0428119051e 0x1c043ca80ef04e2 0x33408982a30d1a) (w 0x1a4230806d009e 0x89402185c50b86 0x1b402780cd0546 0x10c2e285c300d2)) (q (w 0x5d42a240ef88c2 0x4642b085ba8233 0x13c07787890eee 0x170c034846100da) (w 0x6aa077c0430b8a 0x25441c82210906 0x3bc18887ee8233 0x17140048069016e))) (q (q (w 0xb3205bc0430b86 0x9942e640ef8ac2 0x195418a807d04b6 0x17a42f586350cbe) (w 0x56445083c3010a 0x1a342d985610e46 0x3441cd407d8e02 0xbc25588bc81a3)) (q (w 0x131c32f85d101a2 0x16cc1e1858b0bd2 0x56438086c70d1a 0x141c450813d0e46) (w 0x48e155839a81a3 0x17ac04086550b99 0x161c1e1882d10ba 0x2284091813d01a2)))) (q (q (q (w 0x1e54391807d02b2 0x1c043ce878f1362 0x1564140868d0d8e 0x19c45e407d8ac2) (w 0x20b426f80fd0366 0xc8c0ac85b308c2 0x1dcc157822681a3 0x3b4161875b0d62)) (q (w 0x3440d983670372 0x1ba439284df09ba 0x10c19185c3082e 0x1f843de863d0976) (w 0x10c2e185610ab2 0x16ec01f883281db 0x1f442d80ec81fb 0x2dc2e180ef08c2))) (q (q (w 0x13a076c0430012 0x13e2b085591062 0x3b600480b701da 0x1cfa091c0150a81) (w 0x49e155876f132e 0x161c26f81df01a1 0xb8409181270732 0x1c7437087dd13a2)) (q (w 0x3b43dc87990fde 0x3bc2ac8561009e 0x170c2e28009016e 0x13e004855f0086) (w 0x25e405bc30d0085 0x3462c881a10b7e 0x3442b082cd00d1 0x113c05040ed8ada)))))) (q (q (q (q (q (w 0x3be223844d08ee 0x16fc0d080cd064a 0x15a43c480db0226 0x10c2ac85b308c2) (w 0x1b442d807c81b7 0x3b406d855908c2 0x5dc077406d81a2 0x16fc0d082f302f2)) (q (w 0x1564036807d8086 0x1a2036c009009e 0x3442b082cd0a92 0x1b42a487ee80d3) (w 0x346004804f01a2 0x28a413782a30231 0x1ee43ee87990f0a 0x152438e86e10d4e))) (q (q (w 0x1a62ac806900fa 0x158448385490245 0x36c03480d081b7 0x157c004804f00da) (w 0x15844d3404f8012 0x2fa034c04f0012 0x1c8437286ab0a4a 0x1fb445087df0fda)) (q (w 0xa843a0406d82b2 0xb8442c87ec817f 0x1a43cd87f30b8a 0x10e02780430b86) (w 0x1e6c3c3806d0fe5 0xe1c18f8323016e 0x1eec2df85610a92 0x10c004855900fa)))) (q (q (q (w 0x404004855f009e 0x10e25e88788013 0x13e0af815d0515 0x1a60d681c703e1) (w 0x1efa01ec03d01f2 0xdf41d3406d820e 0x6b44368013007a 0x105c3d8403d8036)) (q (w 0x24001407d8832 0x2de35287d68007 0x5bc11181d911f9 0xdd2068c8250ae2) (w 0x149c05240db867a 0x3b64288794814b 0x1eb2077c4110491 0x286421a80f986ba))) (q (q (w 0x1f2c28d87c4820f 0x46636987f68227 0x48e479843d0b19 0xb5c16981771415) (w 0x4a6004807c824f 0x15442dd413392c6 0x52e1f883b88277 0x1405486791346)) (q (w 0x30c05589d4800b 0x50c1eb85df0c06 0x286c2cf8431045a 0x2439441438832) (w 0xecc280415d8e1a 0x20fc07488fe82d7 0x6860608432831b 0x3a4072803d0081))))) (q (q (q (q (w 0xf622a804b056e 0x1062ac84bd07a9 0x39620984f50751 0xbe4183829b0d71) (w 0x10fc1a083b88357 0x59620f849d02ca 0x16ec01f81ab0b6d 0x6ae00a80130022)) (q (w 0x162c02084bb0661 0xee427f858a8083 0x8d419f83f10b2a 0x17a42f686070c92) (w 0x168c376822d07ae 0x2140f588390b3e 0x18fc0188a190862 0x5400980110c86))) (q (q (w 0x24a4004870f0832 0xdb435841b98356 0x5400881b9037b 0x3f435c41b98026) (w 0x6fe20c88f481fb 0x2438784190081 0x40a020c1ab1252 0x30c024818102c6)) (q (w 0x182c30185e30242 0xd742ca85db0ba2 0x119c2328139067e 0x9cc13884330862) (w 0x18fc01882bd0082 0x75c00a80130022 0x24a4004870f0832 0xe1c15181b90356)))) (q (q (q (w 0x9bc02040318202 0x4400980310cb6 0x4c00880fd002a 0x6f2018c1d7002a) (w 0x24387803108fa 0x24a400980150022 0x11f41a340318356 0xc440880a30dda)) (q (w 0x24387836d0c7a 0x219c49440418026 0x16dc49440fd8082 0x3f435c809f0082) (w 0x4c00885bb007e 0x14842cf403f802a 0x153c19840418906 0x27e0d58929007e))) (q (q (w 0xf5404f857d0039 0xcc40d589290ab2 0x4c00a8011007e 0xc8c008c0311022) (w 0x562af80108027 0xc8419185630021 0xc61bc803c803b 0xf622c804b01c9)) (q (w 0x1d5a01fc2b1128d 0x27e3ee87850146 0x42072c3d311a5 0x272a07ec5530aa2) (w 0x27743cf410384e2 0x6ae151878a82c7 0x21c04580890021 0x156c2ae8010810f))))))))) (q (q (q (q (q (q (q (q (w 0x22e26284248113 0x420dcc21305ad 0xca20dec31f063a 0x76616b82d302ee) (w 0x135a068c52901a1 0x11fc06889cb11fa 0x77e0cd84bb08f6 0x15ba0f5c3171421)) (q (w 0x153400842059126 0x15e425842098a96 0x13b449742198af6 0x31c0434227839a) (w 0x15844838010818f 0x66c27042318abe 0x1d52124c4c70b16 0x128c1e5424d8a36))) (q (q (w 0x7fc316863b00fe 0x2e4043425787e2 0x996385876e8173 0x99e2af85610021) (w 0x42141c87f0e89 0x48c2db4285863e 0x27e453a8396850f 0xa861838774851b)) (q (w 0x1fc4161c8450b6d 0x10a426942cd8f0a 0x21aa171c5850b3e 0x16dc3fb42f3889e) (w 0x15841918014861b 0xb0e1618784802b 0x1fda150c2a10ebd 0x37445e431191ca)))) (q (q (q (w 0xf4421840dd893e 0x12ca18ac41908f6 0x1154225431d82fa 0x11f43a7431f86fa) (w 0x3de00b80f6864b 0x4d200bc0170269 0x4c404340198032 0x31606280868263)) (q (w 0x5aa043c0f1010d 0x12ec10240f18986 0x34602e80d0826b 0x2862076c36701d9) (w 0x155439141438286 0x1ddc2ab85bf0646 0x8162c8876082d7 0xd0e52a83318f3a))) (q (q (w 0x11ec19c81dd0101 0x271c39981370556 0x12dc258817d08b2 0xfdc107834308f2) (w 0xc8c39183e90ac6 0x1b1c2df82f9002a 0x1e4c3bb868d0e02 0x1e6400487910876)) (q (w 0xd2c080879b02d6 0xd4c2fb40158eee 0xf0c042896f0d42 0x1d842c8879d1142) (w 0x1e7c34687010d8e 0x298a09bc0150f32 0x13b430241dd93f6 0x772107c8f7039a))))) (q (q (q (q (w 0x25bc0ed808506a6 0x1b1c191c5910f3a 0x1d843cf868d0e02 0x1045454343802a) (w 0x1042a387968083 0x16443ce896f03b6 0x1a3438086c70ec2 0x1e5400a879f026e)) (q (w 0x12140d040158686 0x17a413485ec826f 0x286c2cf822d07ae 0x4dc45a849b067a) (w 0x1c0436388bd0886 0x11f415384170d1a 0x1ec1dc41378f22 0x119c23280050242))) (q (q (w 0xeec43940058832 0x9a6261882280f7 0xa1e00482870f3d 0x1d8207bc17901ed) (w 0x11f427742a78b1e 0x242e28791067b 0x1b1c0ed840a8687 0x25bc2db868d0e02)) (q (w 0xd0c3cf43458a3a 0x1e3c3c98015068a 0x2f408140158662 0x27544b389c50286) (w 0x1b1c3c8847d1432 0xa1c042868d0e02 0x544d883310502 0x544018792802b)))) (q (q (q (w 0x3b60768444802b 0x40e3c9844f002a 0x3ec0b58a35026d 0x214c3cc81430b8a) (w 0x1c042c8879d08fa 0x1e3c153879b0d1a 0x1e4c3b080090f22 0xc8c3b041378206)) (q (w 0x1c0436381370f3e 0x1e3c00a87950d1a 0x128c17b40158206 0xd742428a648207) (w 0x1e343b085910f3a 0x276c3bb4137802a 0x1e7c0c8829d055e 0x242ec827f0e96))) (q (q (w 0x1e442f681a3003e 0x14c405d842d05b6 0x162420c841b083a 0x10c409284390b46) (w 0x4dc34687010d8e 0x1e343ce821506ba 0xac43bb4125802a 0x29c05e880b0e66)) (q (w 0x9fc2f6829d0bb2 0x8a40cb8587097e 0x16744ad84d30346 0x1a3438086c705b6) (w 0x543c6835d026e 0x11f43c880090f3e 0xe8c2da416b8176 0x101447d85b70612)))))) (q (q (q (q (q (w 0x14c402f85eb0cb2 0x1c040b585a10a4a 0x1e3410a81370d1a 0x1e44004879f002a) (w 0x5ae3ce812508fa 0x63c526840512d5 0x23f41e384710cb2 0x11bc00f805f0f2e)) (q (w 0x1494298851b09ae 0x161420d89b1083a 0x1e7c0b58435139e 0x11e423e87910012) (w 0x1b1c1ae8215024a 0x543c6868d0e02 0xa9c2c9879d026e 0x181414a4015840a))) (q (q (w 0x4de50785b4824b 0x620b5c3830889 0x5a00cca4d02ea 0x255a00cc01902ea) (w 0x934154818f8202 0xaa43278956832f 0x1eda0cbc1970eb6 0x129c03c42058a36)) (q (w 0x1c640ee87da80f3 0x1322126c51b0a62 0x11f40a1428784e2 0xbde28d87da8287) (w 0x160a191c47d11d9 0x139c14d4343825e 0x44c1a1839e868b 0x16dc4788a6f05f2)))) (q (q (q (w 0x153c08c80fd0a36 0x22ea1a1c59b0d86 0xd0c10280f309ce 0x1b0c2a7811901fa) (w 0x3cc22643478b36 0x1b0c07e8343040a 0xba42d14205868e 0x46444385b68687)) (q (w 0x166c10286c30a9e 0x93217bc2f7040b 0x240417b803710d2 0xc2c2db424d840a) (w 0xd2e2ce8430868f 0xd2406280e3021d 0x104c22c867f0756 0x932034c04b00d2))) (q (q (w 0x24040428137068e 0x452071c2f7040a 0x1554008847d0d7e 0x2408985c50aae) (w 0x1b0c2cd80e30232 0xa142df40e394de 0x46612a8a3c822b 0x8163f7881f0fd1)) (q (w 0x93624d849f0bf1 0xa1608189a50be9 0x2e217bc4f110e9 0x21c22440b9818e) (w 0x7600e88f6818f 0xb4c18c83170021 0xd8e23e883886c3 0xd9e0e98a57052d))))) (q (q (q (q (w 0x18342ec833f0469 0x101a1b6c5df0bda 0xdc62f685d9067e 0x11921b9c4c10cf9) (w 0xde61ba83ef07e6 0xa621bec235086d 0x62c38243859242 0xe1e4cd871c8317)) (q (w 0x2744d043958a8e 0x38c2cf409d8136 0xe662c88724872f 0x1bf423e830702b9) (w 0xb6c13f82b1072e 0xe6415486451322 0x12f44ef415d872a 0x26408280e3072e))) (q (q (w 0x1cc1ca826b012e 0x1dc02a807500a2 0x57437882ad00a6 0x174c38641058732) (w 0x41405d826b1432 0x1441ca85910e4a 0x154039807500ee 0x163c390410580a6)) (q (w 0x257a082c6f9020a 0x1c8408281a30552 0x3344dc41058202 0xa5414d82b102bb) (w 0x6ec37e833905f2 0x25c04c81e30366 0x154082842b0136 0x1d4029807700a2)))) (q (q (q (w 0x1c8415486f900e6 0x2741cc41058202 0x41437a80690e3a 0x27427a8386813b) (w 0x1be40c581050dea 0xaac378409d853a 0xa8c37e409d813a 0x10aa04ec711013a)) (q (w 0x41437a81cd126e 0x14c03b805100aa 0x572028c07300ea 0x26414a829b056a) (w 0x14408286f5012e 0x26c04c833905f2 0x22443944051813a 0x26419c82f9060e))) (q (q (w 0x14437e809d0136 0x155c2aa811480a3 0x1441c340538b8a 0x163c37c40518e22) (w 0x21ca028c0510e42 0x12ec01b40558906 0xd621d8034806f 0x1ce1bf84550889)) (q (w 0xe440189690d95 0x1b3c01b86d90066 0x1f1a019c6d5006a 0x3dc14a403588fa) (w 0xcc13c40378532 0x1d4c4d987568073 0x1de02887fe80eb 0x17a204bc0510ad5))))))) (q (q (q (q (q (q (w 0x1442f5409980a2 0x27602885ec8137 0x17c202fc05100bd 0x1442ef40f780a2) (w 0xcc028807e820b 0xcc02885ee80ff 0xcc02885e0822b 0x14401985f482bb)) (q (w 0xcc02885f88317 0xcc02887fa83c7 0x9e601985d084d7 0x175214cc0330bb1) (w 0xcc2ee43878066 0x144019893c872b 0xe6e01985d68733 0x25921cfc03312a5))) (q (q (w 0x1444da43a78066 0xece02885728753 0x26fa1d1c0510745 0xe921e8c0510066) (w 0x14400f43a58066 0xcc2ca401f8066 0x98e028826287a7 0xf56028803308ad)) (q (w 0x47e0198051023d 0xf6601980510815 0xf9e02880330951 0x2a125c0510495) (w 0x144040400b8066 0x14433540818066 0x37e02880de87ef 0x3e0288033001d)))) (q (q (q (w 0x27620a7c051029d 0x14447143f98066 0x14447e44058066 0xcc02889ca8817) (w 0x1440198164881b 0x29602880a482cb 0x77e019805103bd 0x95a068c05101a1)) (q (w 0x10212bc03300a2 0x772020c03300a2 0xa120eec0510066 0x50a142c03300a2) (w 0x144126414380a2 0x1441b6424d8066 0xcc1b8436d8066 0x62c04c403380a2))) (q (q (w 0xdc613c809880a3 0x110a207c29903c5 0x212c3f143bd877a 0x107618c86de8837) (w 0x42212c2ef00c1 0x8ec36d441d883a 0x41db423b8ae2 0x87c1e684630136)) (q (w 0x228c2d0859f028e 0x574328826b03ce 0x16d411d85b702da 0x437385b48003) (w 0x36606c82788003 0x4a0f3c18b133d 0x18dc13540138642 0xc6c49a8848843f))))) (q (q (q (q (w 0xc8615b895c8477 0x3860c380e10219 0xe92086c5890779 0x13d403443b78136) (w 0xef62da87cc80d3 0x1f341de86a107cd 0xef41a387cc877b 0x7c411981f2877b)) (q (w 0x5c40ba811083e3 0x7ce07b863082e3 0x62119c2a30f09 0x17c32c43cd829a) (w 0x71c10344298806 0xd7c23d88b48857 0xebc0fc8370885b 0x14042818275076a))) (q (q (w 0x4e409041f98b16 0x8c21b40a98152 0x39c0884121804e 0x1bc0774111830e) (w 0x29e053828a80df 0x1da077c2850131 0x223c4124077884e 0x23bc0634139853e)) (q (w 0x31e1bf84eb115a 0x22e213ac2ad12b1 0x792145c3330b3a 0x392010c021004a) (w 0xba452840e58a56 0x90c13a840283cb 0x19541d283ed04eb 0x9d613a818a855b)))) (q (q (q (w 0x1e8c3d8844f0965 0x9d41f58401130a 0x57c0c282ad08fa 0x183c32a833b02fa) (w 0x26404d83ff0b3a 0x11e412e89431172 0x394010859b016e 0xa2c154826103ca)) (q (w 0xa3a010c2a904c2 0x31a072c2a90376 0x57c19d40c7889e 0x13c19a415f8666) (w 0x243ae404f860a 0x9dc0fc417d8e9e 0x1fc32041858b16 0x25bc28e805083cb))) (q (q (w 0x10d40a280c280a3 0x1f8c00487c28187 0x1f2401085a283f3 0x7e212ec2e10202) (w 0xa5424a81b31096 0x9d62d9831b055e 0xa2e24289e511a9 0x1a841a9896f0315)) (q (w 0x2643b382750f9a 0x15434b874f0216 0x27743c8828b00fa 0x214a03ec5250f62) (w 0x4043e4807d0042 0x42e010840a80fb 0x8a421881450982 0x20c2d0835d10f2)))))) (q (q (q (q (q (w 0x4043e482e30d2e 0xf4c2c540838a4a 0xd2a13ac357099e 0x13442d0428b89a2) (w 0x33c2a387c2851f 0x162c0ca80ab04f2 0x146c26684350226 0x19242cd8417051e)) (q (w 0x168411586970132 0x17141de40cf8f8e 0x1f0c428836f0962 0x1e8c22784130a8e) (w 0x30c13c87b10b2e 0x11e435280ab019e 0x10c414584350b16 0x13343e3840b073e))) (q (q (w 0x264268859b0226 0x414301809b0caa 0x2212067c6970456 0xf3416941138b86) (w 0x9cc20684d28517 0x149434b8587032a 0x9c4144428f8452 0x51c14742ad82de)) (q (w 0x161c42985a109aa 0x2884144428f8a4a 0x42c41286910386 0xa3c4f0809b0c3a) (w 0xb9c1518853028e 0x4043e485250b42 0x42e42984830d2e 0x1f3444d85590f89)))) (q (q (q (w 0x9c415689db0656 0x4043e482a302de 0x14943e185710216 0x70e182826a82df) (w 0x42e0b788c50215 0x7720b7c0530f99 0x256a144c4bb026e 0x53a041c5250106)) (q (w 0x26a0a7c30f0316 0x38c43c428f8a5e 0xcae2c88766860b 0xb621a5c5910f95) (w 0xdfe1b0836f879a 0x1e441cfc0e313b9 0xf36085877c874b 0x5bc25888cb0f21))) (q (q (w 0x104c3e685c5089e 0x264056862287d7 0x89411082c7009e 0x1e4417082fb04de) (w 0x1f2c042816f13ea 0x1f2415186970b22 0x1f1c3b388670202 0x2b619587ca809f)) (q (w 0x209c43c8191019d 0x16cc09b83bc819f 0x1ec405687c707d6 0x33c425416f8976) (w 0x21425d816f0f46 0xc12067c0ad13ea 0x31c3d180ad0a8e 0x1f1c3d880cf0f86))))) (q (q (q (q (w 0x1f120b7c04f0efa 0x1f0c0b784bd0a8e 0xe92067c7c7019e 0x2b42e280530462) (w 0x13e3e3804f0efa 0x25bc0b7c3d90b6d 0x13c3e681db0443 0x1a5c067841700aa)) (q (w 0x1f41e6404f815a 0x13a03ec0ad009e 0x16443e580838106 0x2b603e88030f46) (w 0x1e443e682af0525 0x42c42d89b30efa 0x2b43e1804f0f96 0xedc4a140ad8b22))) (q (q (w 0x2142db85b50d42 0xbd2067c8a10786 0x24ac460831b122e 0x1a5c06787cd04ce) (w 0x1f1412e879100fa 0x13c3a7802110f6 0x1e8a067c1010f92 0x1f2c06788030106)) (q (w 0x1f6056807d0b22 0x1f43be810b009d 0x13e3e087670696 0xb2a00bc14d002d) (w 0x454331407d90e2 0x138c26283748107 0x180406140ad89be 0x275a061c09d081a)))) (q (q (q (w 0x3ac18f40cf8b0a 0x29a085c03f0026 0x1c44540a78156 0xd820a6c1c10332) (w 0xd9428881d907f6 0xed41d78370844b 0x8e611c87f48463 0x107212ec2a70f35)) (q (w 0x2462046c08f011a 0x272047c19f06de 0x674117429387a6 0x8be004804e833b) (w 0x1032153c1010fa9 0xbd621884330182 0xeac0a983e3092d 0x104c22c84b90962))) (q (q (w 0x54e02584f50012 0xa6a17dc2ab0e89 0x5c16c4305926e 0x27c43f0401785a6) (w 0xa6c0d985f30ac6 0x1ac00c42d98636 0xc9200cc6df042e 0x1f82010c0350042)) (q (w 0xabc3b4406b860a 0x85e029831b052e 0x6636f80190515 0xa6a145c35109a5) (w 0x1f6a129c31b04a6 0x26ec42581f70a06 0x91416c8a0705b6 0x6cc0ea821713f2)))))))) (q (q (q (q (q (q (q (w 0x94c480831b0536 0x9140298a3e83ab 0x240ea819f002e 0x5e18d829b0366) (w 0x167c01a88b90649 0x73400489f90e4e 0x153c00b831b0536 0x2dc1c84017802e)) (q (w 0xdfa01ac00900a6 0x5c18d8091049e 0x842cf40918012 0x1fb43d588d88043) (w 0x173c227828d0042 0x240444283fd088a 0x8ec0ba88d10022 0xac4157827b1092))) (q (q (w 0x23c15c803513f2 0xc6c00b80910032 0x4042c981010012 0x1cc405f8786802f) (w 0x130420240198202 0x225c3c44021897e 0x31448d40358fc2 0x11a40b380b0811f)) (q (w 0x22d4349409188ca 0x6b40e240b1804e 0x2fe08084fa816f 0x1dc20b3c1010fbd) (w 0x4043dd41758202 0x71608087f2833f 0x1fb20eac1010b25 0x4043c341f78202)))) (q (q (q (w 0x8ee08087e6842f 0x1d62122c1010d55 0x4042e5424f8202 0x9ee08082ba84a7) (w 0xf82148c1010521 0x4044c1429b8202 0xe08080028573 0x1eaa15dc10108d9)) (q (w 0x4041df42d98202 0x56e0cc815a8203 0x666075891f1199 0xeac1a880e302d1) (w 0xc025841308b2 0x6643b287691382 0x1cbc3b586ef0202 0xe3b687730556))) (q (q (w 0x63b7864b0001 0x26a40a9c5c502a5 0x1dd43b6885f0ec6 0x2964155872f11e2) (w 0x13c4788775002e 0x1dcc3b586ef0202 0x43ba41998eca 0x1dcc3b580090006)) (q (w 0x1da41aa81990eda 0x6155872f0202 0xbdc0f8826d0929 0x11dc0274003839a) (w 0xc0e5813a8013 0x13a09dc4f1106a 0x11bc027419988e6 0x12c27880028397))))) (q (q (q (q (w 0x444025813a8007 0x8ea09dc04b08b2 0x8cc0fb41f18e7a 0x9b627a87f88467) (w 0x1032012c0250815 0xac403442f7804e 0x15e02b80d080d3 0xdb2002c47d0009)) (q (w 0x161c01040238046 0x3461e0804e8043 0x13a182c3c7009d 0x1224027431f878a) (w 0xcae245804e864b 0x13a1a5c48d009d 0x4ac027412f825e 0x4c6098804e8257))) (q (q (w 0x41a027c471009d 0x161c08641078832 0x2462c48090821b 0x8202bc05900ad) (w 0x94401f40218b0a 0xe4c00842518566 0x279c18a83e686cb 0x13ac092431587da)) (q (w 0x1a1c20c818486db 0x616261822f0ec2 0x226a1b7c4c306d5 0xdc63b6877314b2) (w 0x5fc0b0823108d5 0x86c0fe858904ee 0xb241638333066a 0x142a0b0c2ff023a)))) (q (q (q (w 0xdcc13b82c10462 0xe743b58687127e 0xb7c16e822f0eda 0x1a1c0b084190ec2) (w 0x5863b0822f0eda 0x170c397894f1385 0x5fe08087690556 0xe240ba837102c2)) (q (w 0x4089876882c3 0x2252089c1750202 0x16042b788cd0716 0x7f63b6876b0ede) (w 0x7f410dc0530ed1 0xb060fd86fe8463 0x242c49f808b00ed 0x1a1c0fd875f0dfe))) (q (q (w 0x7f43b0822f0ed6 0x5843b5876d06de 0xdc40bf823106e2 0x1de1c481750462) (w 0x13740a289131301 0x253c0258129030a 0x1cbc3b7858108b2 0xaac08985c303f6)) (q (w 0x1da408080010dde 0x1db40ba876b073a 0x2ca000c0770ec6 0x109c13980a701ae) (w 0x7040ff811d05fe 0x186c312818b04f2 0x22e40d483b50c26 0x15c203881f01e2)))))) (q (q (q (q (q (w 0x212c26a8191057e 0xe74343876f0b02 0xb0203bc76d0ed6 0x86c3b0408b857a) (w 0x8bc49f80770116 0x10643b580010eda 0x86c1b8408b845e 0x8bc00080770116)) (q (w 0x1de23e88528003 0x1dbc3b9808b845e 0x16fa000c0010a92 0x1da400085c3022e) (w 0x15642be876c8003 0x156400040a78002 0x110421080d88167 0x184c30b818b049a))) (q (q (w 0x14640d440d7883e 0x7a44f0819501ae 0x160444a88ab1276 0x15b434380b30eda) (w 0x29e053822f083e 0x15b4000880304c9 0x29c3b487650eda 0x153c00040a78166)) (q (w 0x27e2000c0a70ede 0x42c885590a9e 0x44079806a814f 0x22443eb406b8026) (w 0x38c0fd85550026 0x157c03540b38a92 0x1ae05380b313f2 0x6cc292884b0fb9)))) (q (q (q (w 0x16444fc82671256 0x29c000859100d6 0x15844fc406b8166 0x2cc000806b0b22) (w 0x2ce2c887d680d7 0x2ca06cc2ab0e71 0x27a408c40b381c6 0xa52078c8f7108e)) (q (w 0xd04466410184f6 0x18dc25e88191116 0x1840ce411384d6 0xeb40e5411785ae) (w 0x111c22d807c8233 0xf7c1c6407d929a 0x63a08ec009009e 0x1c2094c1750b22))) (q (q (w 0x10c20b0c3250696 0x19f4005417585b2 0x155400985be82ff 0x4c402740138b8a) (w 0x74c41882968263 0x63e19581ca830b 0x72a0cec0d10395 0x7ee0b081d3863e)) (q (w 0x1c40fec12b009d 0x1304114802483ff 0x144210dc4d309b2 0xc0c0e1423181a2) (w 0x9960c180808387 0x1dfa031c16d00c5 0xda14ac2a70546 0xaa43ae4037838e))))) (q (q (q (q (w 0xa5e1558734838f 0x1e3a160c1690fc5 0x203c3ec42c991d6 0xcd40c0826485b3) (w 0x65401241818666 0x5ee18c817a84cb 0x822001c2b50005 0x3440cc82b5825e)) (q (w 0xc0e121841a85ff 0x17fa041c0830959 0x16443b742fd85fa 0x32e06581ca8667) (w 0x6821a0c4031285 0x26742da41a188fe 0x4c409581b88697 0x344182889d00e2))) (q (q (w 0x15da095c32b031e 0x25520c7c4030102 0x2940c7436f8832 0xdd6097804e86e3) (w 0x15742ad837f8022 0x15d21c6c32b0717 0xfe404085290852 0xe4e05283f88723)) (q (w 0x62c04080a50ae1 0xdbc2da81450942 0xd7409584191052 0x7ac00840819166) (w 0x16440408762874b 0x5417c830b0612 0x16dc1808333069e 0x16dc11c408182a2)))) (q (q (q (w 0x4412a82d2869f 0x74c178820b025e 0x4ae195812b009e 0x79a12ac65306e1) (w 0xd4c12d89e703d2 0xe2420b85710ade 0x96e3ba87650ede 0x96a125c8f10495)) (q (w 0x96e2c880810b02 0x36c20186470cad 0xbc62be824e81b7 0x225442b835f03cd) (w 0x16dc350830b0ade 0x16441c4876f0eda 0x79e2c885810102 0x15bc26e813501b5))) (q (q (w 0x27dc1af88030fc6 0x1fac3f88515097a 0xe2412d843b03ce 0xc39940db8102) (w 0x103a0f3c2cf11d6 0x97c0d4425b86ae 0x702167c57711a6 0x212c3b543718336)) (q (w 0x250c265858b06e2 0x16c0a284030ade 0x62c31086530726 0x16dc350830700fe) (w 0xe341a9841712de 0x2041c4883b11e2 0x164419980db0eca 0x2941af8168871b))))))) (q (q (q (q (q (w 0xeb6135818b0136 0x136426984c1059d 0x2940c7835f062a 0x79a0c7c18b0ca6) (w 0x1d2c024832d124a 0x16c20189430aea 0x62c2f186530726 0x1e6434684a50612)) (q (w 0x23ac1a985b50b6e 0xd02024c2c90712 0x63c02dc37100b6 0x188432984df0b16) (w 0x1fc0c584bb0c2a 0x105c3ca830704d6 0x16d42db86a112de 0xe2441d88eb06a6))) (q (q (w 0x2040248a4f0592 0x7340924049871a 0x1240a8412589e2 0xeb402e82548093) (w 0x149c1fc405d8316 0x34c19a418f8722 0x200c02440d38672 0x16c2c541e78102)) (q (w 0x212c20c805b80ba 0x16dc1838a690976 0x62c32981e30c3e 0x210435089a50206) (w 0x12ec02d884a8593 0xe242c884190ed6 0x62c32981e30c3e 0x210435089a50206)))) (q (q (q (w 0xe240f382c90502 0x36c09580810666 0x200c076405b82a2 0x204024844f11d6) (w 0xec43f1405b80b6 0x124227805b1006 0xae41a740498102 0x2064f3842880b7)) (q (w 0x1dd42c882a10b6d 0xcac1ba40db8b22 0x4ae4a2804e81db 0x12c425b8a33009d) (w 0xcac17f823683cf 0x14fa150c5350b8e 0x3f20fec32b03fa 0x17f407e40ed81da))) (q (q (w 0x23c43b242c9839a 0x3b62c880ed062b 0xd5413d85510309 0x16dc17c80ed0592) (w 0x23ac00a40ed8b22 0x12406d80ed030b 0x1d9442e876281db 0x104448081e70ed6)) (q (w 0x2fe05f806e83cf 0x7f42d881e71139 0x1242c880ed0b8e 0x8da0f3c1850656) (w 0x61419585c703fa 0xd544a284b70822 0x171c19581e7009e 0xc520f3c0db0092))))) (q (q (w 0xe1a0fec1e70b22 0xda41d1819b0156 0x1a842da85b712c2 0x1dac3b184dd1096) (w 0x1064480858b1202 0x5543b542379082 0x79c0768901046e 0x3b60a8859103fa)) (q (w 0x47c23f824d1345 0x47e1ab82f70532 0x556024854701d9 0x162c0f3c3711095) (w 0x10640eb8281073a 0x40c4d281e30c3e 0x1fd8d42 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2089140),(1,0x1e00e706482dc152099),(2,0x52823407d03501780b604c02100e8038015),(4,13557252186),(5,0x30a06202100ec044004),(6,0xd705f02e016e09f),(7,0x1f40f2071033815c06e004),(8,13825851550),(9,0x7f83c41c20b7),(10,1523770),(11,0xff07e03a81760b7),(12,12215058489),(14,0xff07382dc16a0a9),(15,0x980420148094038012),(16,0x6302b81300700370160078038004),(17,0x1700b6052026011407402c011007002a012),(18,0x9802c014009404401c),(20,0xae05201c007c032014),(21,58830784684073),(22,69825095983126),(23,47834259382294),(24,0x74035c1920c705a82a4132097),(25,0x71035813008a02c0110070024004),(26,0x1f80e605b01f00a403b),(27,0x1ac0b805b82a4146098),(28,0x1080740360198088024004),(29,13423149193),(30,0x1e20e10648318152099),(31,0xd705f02dc16a099),(32,0xfe07d0358138058004),(33,7248633929),(35,0x840120030009),(36,0x7f03f41e00e1),(38,11275534473),(39,14765211738),(40,0x3f81f40ae02e0160078038004),(41,0x7f83c41c20bb),(42,8389279821),(43,62129319551015),(45,17047142520),(46,0x38819c09c0480170078038004),(47,0x19902600b0038004),(48,0x5e02ec15e09a),(49,47834259251231),(50,0x3c41ce0e10648318188088),(51,0x5f02dc14c017),(52,0x3c41c20c905b82d4152099),(53,0x7f835c16e06d),(54,0x1fc0fc07803981ac056),(55,0x4001e20ec074038419a0a8),(56,13691617436),(57,0x73835c192099),(58,0x1e00e605401fc0fa028),(59,8389533787),(60,69824827506719),(61,6577340493),(62,0xd806b8324144099),(63,0xca813805c01e),(64,0x15c0a204e02400b0038004),(65,0xfc05f02b013805c01e),(66,1024029),(67,0xd706102dc144097),(68,15772475550),(69,17113784433),(70,0x1d40bb05b828813e09a),(71,0xc906102e016a0a90510280132096),(72,0x4680b805b02500e806601c),(73,0x29406a03101680a404e0260118088043),(74,68723637944349),(75,0x3381380840290138078024004),(76,0x18402600b0038004),(77,0x18902600b0038004),(78,0x18c02600b0038004),(79,0xf007302d8150070),(80,0x73032c1900c7),(81,6912663593),(82,0x18403881b4038004),(83,17114652781),(84,0x11a01d0078036015),(86,0x28c06702b0138090026),(88,14362050565),(89,0x75038016a06d),(90,0x61028812e095),(91,0xb505782a81520a3),(92,0x1840b50510274134096),(95,0x8003c41d80e607083341900a8),(97,0x29013005802200e0060024004),(98,0xc205a8288132095),(99,0x1e20e7070835c1920b7),(100,0x1c20c905a82a413a099),(101,0x6e01c40d605a),(103,6644080660),(104,0x75833419605a),(105,0x4c00e003e01c00b8050020),(107,0x92816c0ae04e02280b8044004),(108,0x7002600f2039),(109,17047724214),(110,50033617985567),(111,0x13806c02e00f006002e012),(112,0x7083601840a204f8264128088),(113,15704498285),(114,0xf206701f00dc052016),(118,0x7f03f41d40e1),(119,0x1fc0b604c01700b0038004),(120,0x1fc0e705d02dc16a0a9),(122,7315578957),(123,0x19502600b0038004),(124,0x7e03200f8045),(126,16175128734),(128,0x17c0b705a02a014c098),(129,8523571231),(130,0x19102600b0038004),(131,0x7e03200b6014),(132,0x6b026c130097),(133,0x1fe0d706482dc16a099),(134,0x6702b811806e033),(136,0x3841b00b805b827c132088),(137,0x1ac0ce05a02700b805401e),(138,0xc8813805c01e),(139,0xea05e02ec14a09a),(140,14764687435),(142,0x75030813405a),(143,0xb6057026011407602e0160088024004),(144,6174687237),(145,0x7f02e816c03f),(146,0xe706482e016e0a9),(147,0xfe05e02ec16c0aa),(148,15704457325),(149,0x6e028413005a),(150,0x7e02e80fe07c),(151,0x5d827c13605a),(152,0xdc06102ec14405a),(153,14362329171),(154,62129655570511),(155,69825901379663),(156,56629010038829),(157,0x39c1c20c905c02dc152099),(158,47832917016605),(159,34088618950685),(161,68725583839236),(162,5503483933),(164,0x5c01e0074034019),(165,0x29406a02f8130096042),(166,0x29412603581880b404e01b00b8050027),(167,0x1fc0fa07102700ec03c004),(168,17047724158),(169,0x3fc1f80f10708324152099),(170,0x7f03f41ce0e1),(171,0x7302e80fe066),(173,0x1a80b403e01e00e005802b0138070036012),(174,0xcc813805c01e),(175,32989107322911),(176,0x70837415805a),(177,0xfe05d01f80fa06c),(178,0x5280fe06a02d815c09c04c01f80e805c012),(179,15436021862),(180,7248601156),(181,0x7383601ae0cf),(183,0xfe07d0270130058004),(184,0x1b00b804f826c132088),(186,0x6401e00b8052),(189,0x1760b7050027c134096),(190,92367433187368),(191,0x30a0620290108076004),(192,0x38813809803e01e00e0032004),(194,1523839),(197,0xc2813805c01e),(198,0xf1073835c192099),(199,0x1c40ae04e0240078038004),(203,0xfc07502a00da039),(204,0x6e032813405a),(206,0x75837019a05a),(207,14362280022),(208,50033282228249),(212,0x12401600a004a022),(213,0xfe05b01f80f2039),(218,69822679687203),(219,0x1e20eb05d82d415a0a9),(220,0xeb05e02ec14609a),(222,0x7f833817e0bb),(223,6912958514),(224,0x24c03601700a004e022),(225,0xc4013807e037),(226,16912449656),(227,0xfe05401f80f2039),(229,14765604954),(231,0x1ce0ce05d829014609e),(233,0x75837019e05a),(234,2064564),(236,0x1fc0bc05d82d815c0aa),(237,1024045),(238,0x3f81f40ce04e0160078038004),(239,0x7103381740b6033014009c024004),(241,0xc6013805c01e),(242,0x1f809c03f01d00d805c01e),(243,0x24c06701b00cc05c028),(244,0x71036015c0a404f),(245,0xeb05d82dc15e09a),(246,0x3241700b00548298148099),(247,0x9801c00ba03c01c00b005001d),(248,0x7502600d4039),(249,0x13102600b0038004),(250,0x3c41d00b805a82b4152088),(251,16107110512),(252,0x7301f80cc05a),(253,0xeb070833c15805a),(254,0x39816e0b405481fc0ce05b),(255,0xdc06602ec15805a),(256,0xeb05e02ec15a09a),(258,0xfc07803a80f802a),(259,0xeb05d82981480a3),(260,16175161502),(263,0x1e20e705c02dc16a0a9),(266,8389238857),(267,12214796342),(268,0xf107483841b80d8),(269,0xd804c02200f405001c),(270,8389410861),(271,0xa5813805c01e),(272,0xfe07d02b8130058004),(274,0x1fc0ec07582f01760aa),(275,0xf107382e016e0a9),(279,2089050),(280,0xec075833415405a),(281,0x7802d80e0039),(282,0x8d01700b605202500e8038015),(284,17046683768),(285,15704457322),(286,0x3601a00c906202200ce062),(287,0x12a01d00b0056027),(290,983045),(292,56630352330787),(293,0x3f81f00ba05702600b0038004),(295,11275272232),(296,0xd705b82d415e099),(297,0x8083f81f80f0),(298,0xc201c409c04c0240078038004),(299,0x7f02f812c08a03a01700b0056022),(301,0x13808a02e0110078024004),(302,12483231802),(305,0x1f009803d01d00b0038004),(306,0x9803301600a004a01c),(307,17114685598),(308,58830785044530),(309,0xc4013805c01e),(310,0x1e20c905b82bc152099),(314,0x31a05202280dc04a004),(316,0x1850210088024004),(321,0x1fc0fc0780398130018),(322,0xc281fc0b602e),(323,58829375463459),(324,0x1fc0fa0670160078038004),(325,13221331042),(326,0xfc07803a819007c),(327,0x31207d03680b0038004),(328,17047175288),(329,0x13008403701980b0038004),(330,15033876537),(331,0xc804c01e4090039),(332,0x18d0210088024004),(333,0xfe07e03c01cc078),(335,59927544922157),(336,0x1fa0f1075838417605a),(338,0x48007c0380180078038018),(339,1835128),(342,0x6c01f00e006e023),(345,0xd705b82d414c099),(346,0xf107582ec13605a),(348,0x7f02d80f003f),(349,0xce05f82ec16e078),(351,62129655570479),(352,0xfe07301f80d8044),(353,0xfe07802d80fe070),(357,0xd70610288132097),(358,0x7f03c016c070),(359,0x248071036014004a022),(360,0xfc07803a80f8024),(364,17047486646),(369,8389492819),(373,0x6702fc14e09e),(375,0x6602f41760b5),(376,92367030722667),(377,0xe106b833c192096),(378,0x1700a402c0110064024004),(379,0x450160088038012),(381,0xfe04c01f80f2039),(382,0x7101e00ec07002f),(383,0x1e20eb06e033417605a),(385,0xfe07301f807e02f),(386,0x75832c18605a),(390,0x7f03f00f803e),(391,8523309103),(392,0xfe07e02d80f803f),(393,8523276335),(398,0xe106e03601a0021),(399,0x75833c19605a),(400,0x1780b505682a4132094),(401,8389353545),(402,0x70837419a05a),(408,12483264570),(411,69825095983166),(414,0x7802e80fa05b),(417,8389361693),(418,0xe706382f816e096),(419,1040415),(421,8523472969),(425,8523538463),(426,0x70835c16e099),(428,0x1f40e206c0270120052004),(429,16980426854),(432,0xce05e02ec16e0aa),(433,8389353531),(434,0xe106b832415c09e),(435,0x1ce0ce05f02e016e099),(437,56631426146377),(438,0x1e20e706482e016e0a6),(439,745549),(440,0x24c03601980b8050027),(441,5503410211),(442,0x6e02ec13e05a),(443,0x28c066027012008e042),(444,0xa301700b6056029012008e042),(446,0x8d01700b6052025011007401c),(447,0xdc06702ec15c05a),(450,0x1d60e705c02dc14c09e),(451,0x1890210088024004),(453,0xeb073837017605a),(455,0x75038017407d),(458,0x1950210088024004),(459,15704498268),(460,0x3f813809803f01d80b0038004),(461,0xc4818c024004),(463,15704498235),(465,0x18802f811c07e02e),(466,0x1d60ce05d82dc13c09a),(467,0xc4814c044004),(468,0x2f813008e03f01700b0038004),(470,0x38819c09c02e0160078038004),(473,0x33815c08e02e0110078024004),(477,6577430605),(481,8389533773),(485,0x14a02f8168096045),(488,0x30a04e01c00dc064016),(489,0x18d02100dc066004),(490,0x1c40d804e02600b003c01c),(492,0x1fc0fa04e02600fc058004),(494,8389091357),(499,0xbe05a02b013805c01e),(507,0x3e01c00da06a02600b0038004),(513,0x1500288138098048),(515,7584178250),(522,0x7803441960c8),(529,51682885148691),(530,0xcc05d82d415e09a),(533,0x1d60bb05b82a41480a3),(534,6107619405),(576,68725584134173),(584,0x3f01cc0d606401f00bc052),(585,0x7e83841ba0ac),(628,0xe8073832c18609e),(631,0x7802e80fa05c),(636,0x1fc0fc078039817403a),(643,6912925763),(644,0x12a03601ac0c404a01d00b8058022),(652,7584178221),(654,8389320781),(668,0x7f03200fc045),(669,0xfe07e03c01cc0e0),(673,0x78038017407d),(722,17047486523),(726,17047486650),(727,0x7f0398174066),(736,0x7e03980f8046),(754,0x6c035c16e09f),(755,3252489),(765,0x31a03a01b00cc044012),(772,3219739),(779,3252517),(783,3252519),(787,3219755),(789,15034138707),(791,0x7503980a4032),(793,0x31203a01b00cc044012),(795,3219787),(796,3219805),(803,3252551),(804,3187019),(814,0x14a02d0138096045),(818,884741),(822,0x1ac0be05b82bc15209b),(824,0x24806c01b80cc058028),(825,0xfa06c0288138090004),(832,0xfe07801f80fa06d),(834,69825095778335),(836,0xec07583281760a3),(837,8523096095),(839,0xbb05c02dc15e0a9),(840,8389533737),(845,0x1fc0fc078039816c036),(846,8389492827),(848,1040431),(852,8389484580),(858,0xd605401e40ac039),(864,0xd60618278130097),(870,0xf005d01f40da03a),(872,0xfe07501f80fa044),(875,8523595835),(877,7181492262),(885,0x3e01d80e006e026),(905,13355540583),(906,0x1f80d606401f00ce026),(907,0x3a01ce0b805a82a4146088),(911,0x7803a81c00a8),(915,0xfc07802a00f806c),(918,92369178271801),(932,0x5b02a00f2039),(1025,0x7383841ae0c9),(1026,8523309111),(1033,8389353501),(1036,7181254698),(1038,8389484618),(1040,0x12a01d00c4056022),(1041,6577414194),(1042,7248601124),(1045,56630956449871),(1046,56631426211919),(1047,6912770084),(1051,0x73835c186096),(1052,8389361723),(1053,712709),(1054,68727060881444),(1056,1884165),(1058,0xfe07801c007e037),(1059,0xe705b82d4152096),(1061,843814),(1062,6912786470),(1064,843846),(1067,8523489359),(1069,8389533755),(1071,58830785011785),(1072,8523595831),(1073,0x5c02dc12c027),(1074,1753093),(1075,1040439),(1083,1663173),(1084,7248560201),(1086,1835132),(1095,34088618926117),(1100,0xf1075833814609e),(1101,8389484604),(1102,0x7e833017a0bb),(1103,876621),(1104,8389533741),(1111,6577381426),(1112,6174728212),(1113,0xfd07582f81760ad),(1114,6174728260),(1115,6174687305),(1116,7584186409),(1118,6308945942),(1119,0xea06401f40d8024),(1126,7181492294),(1131,0xfc06b01f00b8014),(1134,0xfe07803a819007e),(1136,0x6702b8148092016),(1140,6912925769),(1141,1040443),(1144,8523571287),(1147,0xe705f02dc16a0a9),(1148,1564799),(1152,15705358435),(1154,8389533776),(1159,0xea05d01f40d403d),(1166,0x1f80d606401f00ce047),(1170,30788271939592),(1171,69825095983174),(1176,0x7803800fa06d),(1180,0x5f02e016e017),(1181,7181320242),(1183,58830784970802),(1185,7583957033),(1186,10805797016),(1187,0xd705f02e016e099),(1188,0x7903880f8078029),(1192,69825297080351),(1206,0x1e20eb070835c1920b7),(1207,8523538511),(1208,0xbe03e01e00ec06401f),(1209,0xfe05f82d814e09e),(1210,0xfc07803a80f8044),(1213,8389091373),(1214,68726389317673),(1215,5839044630),(1219,6174761028),(1221,6912548899),(1222,0x6b832416e099),(1227,0xbe05b82d413e099),(1233,51683221266458),(1234,8523571279),(1240,0x6b02e80a603a),(1243,0x7803580e0053),(1254,69825095983159),(1255,7248355348),(1257,6912663599),(1258,68725651423282),(1262,8389492795),(1264,7584186415),(1266,5838970909),(1268,0x7f033c17e0ba),(1276,0x7e03c01d406d),(1277,8389451853),(1278,69823149367319),(1282,0x5701c00dc06401f),(1283,0x7803a80fa03c),(1284,0xff07582ec15e09a),(1291,6577119251),(1292,8389353492),(1293,8389353532),(1295,6174687299),(1303,8389410893),(1304,0xc205f828813e094),(1307,0x7e03580f8053),(1308,8389320733),(1318,0x610288136097),(1327,0x7302d80fe066),(1331,0xeb05f02ec14609a),(1336,0x7503800fa03c),(1338,0x7e03a80f8063),(1340,2072800),(1353,6912598057),(1355,0x42009003801800a4048018)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474881 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2b422c81b30201 0x2fc10c838911e2 0x16c444e81fd00de 0x16dc17c88b30926) (w 0x78c32385350b8e 0xd6c3508103134a 0x592037c2a10b22 0x2b60168337015e)) (q (w 0x3b40aa806f0309 0x792024c04901b6 0x542031c0630606 0x16da024ca790092) (w 0xc241d6406f8572 0x69c26a40bf8616 0x10cc05489a281b7 0x12f428f80da8153))) (q (q (w 0x2a620c80a881b7 0x3b62c48a1f07a5 0x40601283f71049 0x5463298403059d) (w 0x78a0aaca1705ed 0x57c12a416584ea 0xbdc13c825f05ba 0x250c012415f86ae)) (q (w 0x5a426b85290102 0x20d3c4bb02be 0x134a000c0490b22 0x74c1bf40498736) (w 0x1064b7804083cb 0x4c60e583050261 0x1420eac00103a9 0x8ac13241fd80f2)))) (q (q (q (w 0x12ca10cc4d702d2 0x4ae22784130256 0x50a115c2b5009d 0xeca058c47d0162) (w 0x233436d85b70486 0x9ac42b8904846f 0x93635082848487 0x87a12fc54701c5)) (q (w 0x9041f883cb02da 0x81420385b50b6e 0x42b687e912ea 0x19440498386843f) (w 0xecc0ae826b124e 0x24e2c4827700f2 0x90614288130131 0x27ec0ee83990d09))) (q (q (w 0x9e64bd84bb026e 0x168a13dc2e50901 0x1fc174863103de 0x12ec09b86a10512) (w 0x2540f980d283df 0x8740f7868b0616 0x34e35089fb0976 0x7be18d866d1411)) (q (w 0xa3a0f9c31f0011 0x43ad428f8a62 0xae600084988543 0x1eb2164c0010f79) (w 0x43fb42cf8002 0xbde00087e085bb 0x1d0a181c0010fdd 0x40e243158002))))) (q (q (q (q (w 0xc7e0008788838b 0x94a195c0010fd1 0x435742538002 0xcce00089f8865b) (w 0x124219ac00112e9 0x414d43398002 0x4b6000812c8537 0x1a6a1a0c0010a75)) (q (w 0x4393434f8002 0xb4600082d086b7 0x1c521afc0010b81 0x453a437f8002) (w 0x1b6000806c871b 0x3e21c8c001146d 0x408340f98002 0xc460008310820f))) (q (q (w 0xa0a186c0010619 0x40cb42838002 0x8160008204832f 0x24721c9c00111ad) (w 0x400b43998002 0xa36000828c802f 0x13e201ac0010069 0x40a9439b8002)) (q (w 0xad40e983a48003 0x6c08e415386ea 0xcaa00dc12f011a 0xbdc16782c910be) (w 0x3cc44c8086811b 0x72c0508305089a 0x39c0bd408783a6 0x39e0f58011030e)))) (q (q (q (w 0x167c28084790231 0xf3c304837c81e7 0x466120826b07ae 0xcda006c3190019) (w 0x254208ec2c90622 0x82c0b0417b894e 0x74e34781e4830f 0x7f20a5c14b0009)) (q (w 0x6740ff42419472 0x216c12e419d82c2 0xdf635081fc83ff 0x15b4069439d810a) (w 0xe6c3ca868d0f3e 0x9e613c87d881a7 0xd5c04c82e302fd 0x8742d0816905ca))) (q (q (w 0xb9625d8a2f0976 0x87442089fb02dd 0xe960ab84bb026e 0x1fc41aa812b010d) (w 0x38c292847908fa 0x1acc3cf82e51072 0x21e2d683a50fc6 0x21c096c12d05b9)) (q (w 0xb74402831e810f 0xa22172c0870662 0x25f4072809513fa 0x1e54346877701a6) (w 0x21c17288eb0246 0xb1c0ad86ea81a7 0x285c10e889b058a 0xb841378a1b012a)))))) (q (q (q (q (q (w 0x1f8c3cf878b0976 0x21c172812301a6 0x8dc12d8092810f 0x9dc03c807b061e) (w 0x162c1b984bb105a 0x1e3c4d882408127 0x210410e86a111d6 0x2560ab80870976)) (q (w 0x121404c85070015 0xeec10e813306e6 0x1efc3cf84bb1072 0x21c04a87e30d66) (w 0x12ec1c880928017 0xbdc19882dd0592 0x2e043800b065a 0x12da043c0c5021d))) (q (q (w 0xbcc1754095928a 0x396021878c81a7 0x2c091c69d045d 0x55e005854901c6) (w 0x42c0ea415b90fa 0xc7c13788228217 0x130c198822f0026 0xbdc00585490656)) (q (w 0x50a0abc15b02ae 0xabc01b415b8d4e 0xcf4117403783aa 0x1e6211bc1570016) (w 0x9bc0df424186c6 0xcc4117810b063e 0x42e005823705ee 0x3e401a806b02d1)))) (q (q (q (w 0x6fe117841905ee 0x2c11b83310216 0x51417e811e8217 0x9dc0d3805905be) (w 0x12ec2168373115e 0x8bc1c4882b083e 0xbdc1988303065a 0x47e16481570016)) (q (w 0x218a0d3c2370216 0xbdc01a837f0562 0x75411782c9083e 0x69c16788e1019a) (w 0x8bc08582c9083e 0x8dc17b83310016 0x11fc16f81488217 0x9dc0af411b8236))) (q (q (w 0x1ac2c58169026a 0xd425d836f06e6 0x8bc20c82f7065a 0x2c11783890236) (w 0xc540ab83030662 0x2c0df82370216 0x47c005c2370662 0xe641af4035846e)) (q (w 0x2c11b82f7006a 0x734157836c8017 0x151c005403583aa 0x3f406280e08217) (w 0x12c01e871706f6 0x7542758459056e 0x38c4ee801481c3 0x150a08dc00b0a8e))))) (q (q (q (q (w 0x47e08d800b1006 0x4960ea82af0249 0x52608d88eb0fe1 0x55e08d86cd0a4a) (w 0x52608d81490f31 0x1e3c4d888a106f9 0x167c2d0814713ba 0x55c332814902c6)) (q (w 0x46c19e411f823e 0x47e08f822f0237 0x74417580c51461 0x3160ea803f0566) (w 0x12dc25884531289 0x150c02781cb082a 0x52623c822f04a6 0x1fc20abc0f103a9))) (q (q (w 0xe720afc8eb10b6 0x1e7c3c789b103b6 0x13bc0a4886502be 0x42e085822f023e) (w 0x1e320a4c5250cc9 0x46c085415f8646 0x46e42d815e8217 0x3920afc5390da1)) (q (w 0x38c2d0890f05c2 0x42e085811f01cb 0x4b208fc41703f9 0x153c1ad412d8216) (w 0x29e0ea80a7003a 0x208a0b1c01d03a9 0x9bc1178559071a 0x2c09680a7063e)))) (q (q (q (w 0x1f3a005c10b0662 0x25ec14440a784f2 0x1e4c13d80a68217 0x5dc0508008814f) (w 0xfc0758327089a 0x3640ea898d04a2 0x18ac049403f8016 0x219425d87930f66)) (q (w 0xfe01f87cf0fb2 0x21f401f8841014d 0x28615482a0807f 0x1112053c2ab0e75) (w 0x25b422781f10e26 0x8644b883e681b3 0xc04170808506d6 0x12ec1ae82150dae))) (q (q (w 0xa5c15586a10e66 0x29c21d81d701b2 0x50a06cc00b06aa 0xbec06c88410556) (w 0x366005803f06aa 0x28e4096c3530511 0x1efc47487ae82ef 0xfc03485af030a)) (q (w 0x5da0c2c1d501b2 0x2194399873712f6 0x29c17d800b0556 0x29e00580d9030a) (w 0x1a41aa839910a1 0x29c17b82ab062a 0x29e0ea803f0016 0x9ac4ee8a39051d))))))) (q (q (q (q (q (q (w 0xaa41a986a10e96 0x28441d800b12de 0x1cb40e383550d6a 0xfe005803f014e) (w 0x1dda053c2a3063d 0x36600582a311d6 0x6aa049c4bb0125 0x2c01f80d981b2)) (q (w 0x3ac41b80c4807f 0xd9a062c94713d2 0x5de14e855111f2 0x71a0c2c54701c9) (w 0xfc113872d02ee 0x7520bbc00b053a 0x5dc14a40b98172 0x61405341a78016))) (q (q (w 0x69c3a4801901c2 0xfe0058177007e 0x5ec0a7810b0fb9 0x92085c84112de) (w 0x12ec02a821d06e6 0x42c3f187f1107a 0x42a0bbc4171472 0x24c17b410b87ba)) (q (w 0xe6a049c4170216 0xb72085c03f0b4a 0x1b441d809302ee 0xfc1cd810b06aa) (w 0x2c06c815703ae 0x36615582828127 0x24c00c803f01e2 0x1d2049c1d50016)))) (q (q (q (w 0x1d5a03ac0a10552 0x53c00a40f18552 0x20ec20b896f00f2 0x71c07880a10d6a) (w 0x314005803f0126 0x1cb401f829d00ea 0x2c0498749038e 0xfe071869c802b)) (q (w 0x1d621880270285 0x542a480b30245 0x21f2049c87d03aa 0x56a049c0930a86) (w 0x407d822f00ee 0x8f2059c0150126 0x440a2840906a2 0xccc29485610186))) (q (q (w 0x162c13b822f06de 0x5fc0a840c58976 0x209415f835701ae 0xdcc41680c502d2) (w 0xb2417b84bb06de 0x2cc19683310606 0x12c00084590222 0x2c14e8389003a)) (q (w 0x8bc1aa841901f6 0x760ea8093002a 0x4e04980130029 0x54117811b02b5) (w 0x23a40b182f68167 0x4c05982cf0592 0x540498355003a 0xe3c053401381f6))))) (q (q (q (q (w 0x542a480010016 0x1dc11940018026 0x29c00a822f0002 0x392000c00b0026) (w 0x405380150a92 0x4059800b0026 0x3ec0058013014e 0x65c09180a08003)) (q (w 0x2c00080150a92 0x2c00080a1067a 0x50a000c015045e 0x48c00a40139076) (w 0x542a480e3003b 0x2c155831480ef 0x149400e40018002 0x5411780770482))) (q (q (w 0xda400f40018002 0x12ec417884d142e 0x1a9a005c35d0376 0x11e417f40158292) (w 0xb6c17785a314e2 0x4200ec1d50002 0xad416a831903e6 0x20b40b7401f8002)) (q (w 0x120c3e787b3043a 0x7400f83971202 0xd413687d91082 0xc140474035931a) (w 0xca40b9800902f2 0xadc00e806105aa 0x75400082b5006a 0xbbc29b823080c3)))) (q (q (q (w 0xad403082130372 0x1aa2030c1d50002 0xa8c18382ad004a 0x120c3bf87d103b6) (w 0x1de0718397090a 0x1f6401a81d700c2 0x7ac00e801e806b 0x10aa030c001056a)) (q (w 0x1f42047c1d5035a 0x18407187a50086 0xb5201ac0350087 0x415a801d11f2) (w 0xd43ec8077003b 0x7ec073403583ae 0x1de0ea81b7056a 0x1ea43d38195127d))) (q (q (w 0x87443c82e3004a 0x51c4808a2f09aa 0x24e07185a1072e 0x2ce0ea82b7041d) (w 0x75c03480770126 0x1de0ea8001006a 0xadc02581f50339 0xeaa049c1d509ea)) (q (w 0x12c22c84130516 0x38c070890109ea 0x24e00080350126 0x6640f280d10849) (w 0x7540db82b502c2 0x1de4149858a818b 0xd5c21780cf0452 0x86c17188bf06ba)))))) (q (q (q (q (q (w 0x33e24185a1028e 0x38c0eb8665072e 0x1dc0498001018a 0x1c4c17b4035806a) (w 0x23203bc0e1007a 0x406283550166 0x24e18885b6811b 0x3141958077011a)) (q (w 0x401a82dd10fa 0x1d620c8074806b 0xd4046c47d01f6 0x1d623e807481af) (w 0x2c2070c6b30285 0x21f2072c0fb06aa 0xc4043410b81ae 0x47443b83e50d12))) (q (q (w 0xeac03883490656 0x32401e807703ea 0x1a427a84590826 0xb7401a82b70096) (w 0x754000810b01ae 0xb2424e83388063 0x24c20c83550166 0x35c16e810b0062)) (q (w 0x2a4c0fe4031806a 0xb9c3d987cf082e 0x21044c680850ea2 0xd400d80fc806b) (w 0x6e000806114e2 0xd607e8319132d 0x234018801b05b1 0x1d416c80430fb2)))) (q (q (q (w 0x61c16b401b81f6 0xd601a81d4807b 0x5ba021c25f0b3d 0x1a63da8061826e) (w 0xd4c4bf828906ed 0xe4057806912de 0xd5c04e81950c8e 0xb8c269821d0c5e)) (q (w 0x210400082bd09aa 0x51c24180e31202 0x11e40a980e30b42 0x7a01cc2810002) (w 0xe5c16d82b503d6 0x401c801f8b46 0x19740d285088073 0x1fac36884d50056))) (q (q (w 0x12ec00082bd01c6 0x7cc073406992fa 0x19443168069056a 0x25f402f80f7105a) (w 0x1f8c04280550976 0xe43ae81330f7e 0xc41aa80351082 0x1a600083890036)) (q (w 0x27413a80610f01 0x1354269821d090a 0x38c48082e30776 0x210400084790456) (w 0xad401e822a80eb 0x168c1cb82db007b 0x1d6000807500ef 0x219c3c180410ef5))))) (q (q (q (q (w 0x11e411581db010f 0x10c059c8650002 0x552064c075031a 0xb8c25e80db050e) (w 0x35e07187eb0da2 0xc940b082ef0401 0x21406b82b50456 0x1a4064875d0f16)) (q (w 0x75400d80310002 0x3ac00680d280d3 0x75415882b3128e 0x2c607d80b08193) (w 0x1a400d80010192 0xba41448a5e81a7 0x21042d1822d0206 0x10a073c47d0b3e))) (q (q (w 0x34c07080e708fa 0x21e2021c0fb00d2 0x11e40a980e31202 0x7c00040698002) (w 0x7c0348038803f 0x1e8402087a88073 0x8a413f80bb139e 0x75416d88bf0346)) (q (w 0x11e40a980e30b42 0x7e4328001003e 0x57c218847902a5 0xd5400f85390266) (w 0xac4021801b0002 0x7e00d80e503aa 0xd341c181cf1499 0x11140278375088e)))) (q (q (q (w 0x68c05984530396 0x8ac0718075117e 0x403b800108f2 0x10c00f801b011a) (w 0x2c2a387e28037 0x1e2c3688085042a 0x6c3ae87af0a72 0x2e0188043003e)) (q (w 0xb4164401b90fa 0xac408780cd01d6 0x2084089401f83aa 0x504195833b1316) (w 0x11e42438153028e 0x18e43138001057a 0x10617b86a104d6 0x25c2fd819503c1))) (q (q (w 0xe4c45a80ab06ae 0x37a021c2c9065a 0x10c020802d015e 0x1ec2c585e3008e) (w 0x25bc03c818b03c6 0xe4416486a10976 0xa0401a80c905ee 0xe2407d8001057a)) (q (w 0x227c06d824a806b 0x423c822b0656 0xd40494041865a 0x28415082dd0036) (w 0x10200dc00b0062 0xe4416488b7028a 0x108c06f403586aa 0xcdc24e802d0612)))))))) (q (q (q (q (q (q (q (w 0x7c22982c912de 0xd408181070176 0xb3c07c80fb0502 0x6c01d887d0126) (w 0xc400582a105ba 0x6e0b0822a8017 0xaf418489a50231 0x106423e81210002)) (q (w 0x40c34e8a1b045a 0xfc117401f810a 0x21f40058549005b 0x2e005800100a6) (w 0x752018c2b703a9 0xabc0ea40358562 0x10613e81d48077 0x752021c1ad03a9))) (q (q (w 0x6bc0ea40478362 0x1de17681d480d3 0x75203dc27f03a9 0x23dc0ea409785de) (w 0x32642381d48167 0x752069c99703a9 0x2dc0ea40df8642 0x2c1178340816f)) (q (w 0x39609a835881c3 0x34a070c08d01c1 0x22419940e78632 0x1a8417381fc81d7) (w 0x42e005893081ef 0x384065838b0fa1 0x2c3e984790002 0x236046810b0b3e)))) (q (q (q (w 0x67410580770449 0x32e11785130666 0x11e018804703d9 0x1a60988069040d) (w 0x1a443380d702f9 0xb4c4b98247008e 0x25c03880110406 0x62420a83db07ea)) (q (w 0x72c1ba84b50962 0x42298479090a 0xd54117834f04a6 0x32c2cf800b011a) (w 0x11e000800b011a 0x73c1068041024d 0xe0407480110596 0x11c222844702d6))) (q (q (w 0x114c000822f06aa 0x5c45334041811a 0x1f42af8267037a 0x56a023c0310096) (w 0x10400580fb0a4a 0x12c34e80408097 0x25c05d80de8083 0x11e419281611162)) (q (w 0x4117806d03a6 0xc4020808d0016 0x3ec009806c8097 0x42009c00b0082) (w 0x4c0f7855f01ce 0x419980410096 0x1844152404b8016 0xd3c433868080d3))))) (q (q (q (q (w 0x2c2025c04b0016 0x12e025822f0082 0x1c63ee853103b9 0x1c429686a100a1) (w 0x20ec4b7808506a6 0x2c117806d0d02 0x27a009c0130082 0x12e025800b0a4a)) (q (w 0x14618d80d304cd 0x419980130096 0x3ec0ad40138016 0xba4096404b8016) (w 0x1f743dc85a105ce 0x10400587f10d4e 0x105c07b407d8026 0x4c04bc5a113ca))) (q (q (w 0x4e413288ae813f 0x7e403184bb107a 0x415e81e9013e 0x4c2d089e5082e) (w 0x8bc020806d0786 0x2042bb40638016 0x23a409a82e7065e 0x2794031809f03f2)) (q (w 0x2c036883b0b42 0x1f40eb80130082 0x4c34e4063845e 0x14602880168103) (w 0x20ec04f800f03f1 0x8bc031807d00da 0x4c34e80410016 0x5f447480e4801f)))) (q (q (q (w 0x20ec03e809f03f2 0x104005822f00da 0x3e040800f0026 0x11e40f285b702bd) (w 0xc5c18c80eb0b3e 0x2c09d80b305f2 0x4018808d045e 0x1a041618013801e)) (q (w 0xc6292800b045e 0x4c117800b0599 0x104433877a80c7 0x20641d809680fb) (w 0xf4c502407d80fa 0x86c04e83d506ae 0x12142d088a103d2 0x1acc099859f0906))) (q (q (w 0x1f40d5878b0f7e 0x8bc020803100c6 0x1a2009c01303ae 0x4141ec835304b2) (w 0x1214173896f023e 0x1ee42cf851d0b42 0x1fc43ab80f10d4e 0x8bc020800b01f6)) (q (w 0x22e43a640318026 0xc400980810082 0xe2404488dc80c7 0x9842bb81e90ce6) (w 0x5f43df86b30266 0x2c075803100c6 0x39c009822f0082 0x30a007c001001e)))))) (q (q (q (q (q (w 0x2140da8021142e 0xc428e8079053e 0x1e1442287b9136e 0x8bc07d87f10eae) (w 0x4c00788650e92 0x5f2007c0410016 0x3c29280631172 0x1494025800f8026)) (q (w 0x4c34e800e8027 0x251c17c830c801f 0x4e1178035001e 0xc2c581e705ed) (w 0x2940a280f90996 0x1a840f1818b0c3e 0xb241c8896f06a6 0xc0c19681d70026))) (q (q (w 0x8bc16e800b0502 0x134454b4003801e 0x179c052814506ba 0x25bc1a981e30316) (w 0x1a8400982c90722 0xc05082a104c2 0xcb407d822f05ba 0xe007800b0606)) (q (w 0x86007835510f9 0xb7401088f10591 0xc007800100a2 0x20940c881c08007) (w 0xa0400782f71096 0x39c1c240318006 0x40eb8031039a 0x78c30f835b006a)))) (q (q (q (w 0x25bc10f86a106a6 0x8bc16e80130592 0x3c001800b0606 0xbe449c88bc8007) (w 0x84164849d0b72 0x4001805105ba 0xb72001c035001e 0xc11780138126)) (q (w 0x3c0094021801e 0x3e422a80468063 0x162c13880c3028a 0xc7c19680fb142e) (w 0x106418185290a4e 0x3c01080310002 0xd600583330006 0x12ec020c55905ed))) (q (q (w 0x3c0188333006a 0x43201ac0030016 0x9c413980dd0766 0xcb425d89d30b16) (w 0xb2420f8003063e 0x104023c021001e 0xc1998031006a 0x4a018c00b001e)) (q (w 0x6a2009c00f0006 0xe1c30c81c3111e 0x285c1ab8271072a 0x4d441281690b16) (w 0x156414640358976 0x4c01a82f700e6 0xc7c181832d0832 0x2c0078003014e))))) (q (q (q (q (w 0x4e018802103ae 0xb4419a89e102c9 0x7a42ac8303065a 0x273417b82dd01ba) (w 0x4c1648047083e 0xc7c18180210062 0x4e005800f0006 0xaf44a4813f04c5)) (q (w 0xc0c130832d0002 0xbda010c00f0016 0x8418885590146 0xc0c19985270a52) (w 0x2c00180a7063e 0xd6c00780130542 0xe007800b0026 0x2e3da88f10fc5))) (q (q (w 0x314007c01d0fb1 0x24200ec0010027 0x27541ab80218772 0x17c08286510c1a) (w 0x10644c3808507ae 0x11f434e85a3045a 0xfa44208001057a 0xec006868f0022)) (q (w 0xc600e84fd0002 0x9c41bc84e10f01 0x132c1ab819b0c8e 0xbd404e88b713aa) (w 0x261c04280bd07ae 0x167c11681431432 0x210423e84191436 0x7621d801d0062)))) (q (q (q (w 0xc600080cb0681 0x79410880b70261 0x4018859f08f2 0x7c2db4031803a) (w 0xc423e859f0d02 0xfcc010401d803a 0x2754328860d000a 0x17c08280070492)) (q (w 0x167c05e83d70046 0x50c04282e70862 0x11f450c8a1b0016 0x210400082bd0832) (w 0x7427e80010026 0x1e23c8130800b 0x882005c001011e 0x168c34080f5045a))) (q (q (w 0x1c2009c8410b3e 0x16741a983070302 0x7e00182830d02 0x26430b867107a1) (w 0x7c2d082e7013a 0x2c1a780d5005e 0x28e4009847d0906 0xa0c03680d9082e)) (q (w 0xc00e8841000a 0x9942c5400583ae 0xb8c02a821d09aa 0x75c2cf85a1028e) (w 0x16002890101c6 0x183411a833f0295 0xf5c02f81050ca2 0xb9c0138a190b3e))))))) (q (q (q (q (q (q (w 0xaf42d1843105d2 0x2e20c847d0002 0x14009c22f09fa 0x802002c005005a) (w 0xad4007819d00ee 0x3e27e800b0002 0x11e4112850d0395 0x32c03b820b0b3e)) (q (w 0x3c0008341033a 0x1f3a007c4fd0016 0x1684173890100c2 0x1ea200ec84101c6) (w 0x2404095887901e6 0x38c001859f08f2 0x743ec401f801e 0x167c48083bb003e))) (q (q (w 0x7200fc00f01c6 0x7600787d1113e 0x7c00e803900e9 0x26c014826a803b) (w 0x120c015842f105a 0xb043f581330f7e 0x743ae87e30e8a 0xb9c0a38841003e)) (q (w 0xc396859f0b42 0x3c48080e3000a 0x7600780e30d3a 0x7e3ae88b90fe1) (w 0xc2440e82430fc9 0x16dc12683cb0616 0x264324801f0b6a 0x87426983bb0136)))) (q (q (q (w 0x281c2cf81471082 0x3c0718901003a 0xfc0098005800a 0x3f2002c005045e) (w 0x151c002400f825e 0x940c985028027 0x1aa425e82290776 0x760a380e30fa2)) (q (w 0x168433282e7010d 0xdd407e401f81c6 0x141cb84790002 0x4c1cb847d0026) (w 0x16dc092815e8027 0x3417c80110ab6 0x401d80b30d1e 0x32c4984011800a))) (q (q (w 0x11e41c540218002 0x1400080210b3e 0x8600984fd0016 0x5400e8803019d) (w 0xe5c0098a0701c6 0x75c0088021000a 0x2cc18c83848023 0x560e680010076)) (q (w 0x281c16d811700f5 0xc6436080b5002a 0x32405980370212 0x5600180010076) (w 0x7602181c9040d 0xae2011c47903c9 0x58406883050172 0x82c098800902f2))))) (q (q (q (q (w 0x168c16d81d905aa 0x3ac2ae812f0046 0x740098011002a 0x167a004c001000a) (w 0x1400e8009000e 0x1e27e800b0002 0xa40f482e707a9 0x7c3a287bf0fe2)) (q (w 0x120c171821b085e 0x54071801903ae 0x281c1cb81470022 0xc0028013000e) (w 0x261298094800f 0xfd41d084e90791 0x2425a841507b6 0x13c4a282530396))) (q (q (w 0x1c000871f06ea 0x841cb84790026 0xe5c23e8003000a 0x8401f40058042) (w 0x21f2002c005045e 0x2cc188400780a6 0x1443e400985f2 0x2f405280488017)) (q (w 0xcb407c8107028a 0x1420c8003062a 0x4e0c982568023 0x5600d80770079) (w 0x401d800d0411 0x4e423f8100801b 0xc7c188827101da 0xc541b782ab065a)))) (q (q (q (w 0xaf405640198006 0x3400c401b8002 0x542b684fd03ae 0x104c18e400d8002) (w 0x41c07f8479089e 0x106405580af0866 0x4e429981688033 0x18cc14c830706ae)) (q (w 0x34150898b0032 0x19a4328801b0592 0x5740f1826b0b16 0x12ec3508137050a) (w 0x13f4155832d057a 0x106416e81030ada 0x2c000801506de 0x360028003062a))) (q (q (w 0x14006854705ed 0x30403380fe801b 0xbe418880bf0306 0x4dc18681b300ae) (w 0xcb417b84bb1096 0x16da00cc30305ba 0x49a004c2dd0012 0x1dc105855b06c2)) (q (w 0x3400c800b033a 0x1400183150556 0x68412a40198002 0x62c13580110712) (w 0x40c20c89a506de 0x3418186a10032 0xc18a82dd065a 0x9a40a6400d800a)))))) (q (q (q (q (q (w 0x18dc43386db06e2 0x1fc310835f0746 0x1a842da85b702da 0xb7417b81370656) (w 0x66002800d071a 0x44c40c84630865 0xea411f83a70182 0x189c00c80db1316)) (q (w 0x16d42db83a302da 0xbdc1af86db026e 0xe341968001057a 0x3419586a1113e) (w 0x1416e8003062a 0x6400280088033 0x141a382dc8013 0xd441a280648037))) (q (q (w 0x4f40a282f90622 0x33440182c90722 0x30402280ff059e 0xc5415589250306) (w 0x14150800b0032 0x760018009009a 0xc4416480c7059d 0x16d42db84a50696)) (q (w 0x1416e86a10316 0x2e00d800b0032 0x36c005801d0131 0x227c19680090542) (w 0x26002800d0656 0x101c2da85190025 0xc0c1688335040a 0x3419586a10012)))) (q (q (q (w 0x1400082bd05ba 0x1400080070013 0x2e0ac8266800f 0xeb4306847f0151) (w 0xc7a006c1150106 0x4e15f89d300d6 0x4402c838900b9 0xaf40c5826b001a)) (q (w 0x8bc2d9832d0002 0x1c18180130876 0x1192006c0050012 0xfbc0dd8a1703be) (w 0xd7c425831f07e6 0xcb4006813500d6 0x106425d858b0016 0x1c18182f7045e))) (q (q (w 0x682006c0050012 0x23a40c740118832 0x3400582c91056 0xbdc1178011065a) (w 0x1c1818003062a 0xd2005c0050012 0x5c199831f1172 0xcb400082f70016)) (q (w 0xc0c004822f0832 0x242ac8005000e 0xcc11185708017 0x24ec18f819504e6) (w 0x5c19982d1066a 0x4008800b0656 0x1c1818419065a 0x14001831506de))))) (q (q (q (q (w 0xc541558009045e 0x714000c003000a 0x1600082448007 0xa9a003c00102e9) (w 0x414840098002 0xc042828e8017 0x36135869d000a 0x5411d812901e5)) (q (w 0x2400581670976 0x1a008c0030002 0x1e001847d0832 0xec2f2868f06c9) (w 0xd0c0014013889e 0xc4c0068002802b 0x85c43084a30942 0x411c80070026))) (q (q (w 0x1e00880090016 0x2a4c4be801501dd 0xc25d847d145e 0x44003824f000a) (w 0x1600081670472 0x67c11c88f10021 0xa002c001000a 0x160028549005a)) (q (w 0xe7c00140078a8e 0xb6c00782d48013 0x2412e81290b42 0xc17c8005000e) (w 0x8bc11c85b70002 0x97c00240078002 0x1a7400140058006 0x7da002c005000e)))) (q (q (q (w 0xa6a003c0050002 0xc00380010116 0x7fc0034005800a 0xa004c0010006) (w 0x12005c0070a4a 0xaec059400d8ab6 0x3403780050002 0x2600082390012)) (q (w 0x8bc005c00b0d39 0x93a004c0030012 0x1c00180090d22 0x411d40098002) (w 0x23e405940098012 0xbc400280010472 0x16c0008009000e 0xa000c22f0002))) (w 0x10016 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

set_option maxRecDepth 65536 in
private def yy_s2178986 : Store4 := (node (node (node (node (node (node (lf 0x204042011004800c004) (lf 0x7802a00e0028) (lf 0x204042011004800c004) (lf 0x204042011004800c004)) (lf 0x3801800a4048008) (lf 0x7483441920c7) (lf 17114652847)) (node (node (lf 1302663) (lf 0x7c03c00f0070) (lf 1302663) (lf 1302663)) (lf 12819226795) (lf 0x78834419e0c9) (lf 0x8083fc1f20e1)) (node (lf 0x3800c8058028008) (lf 8120639513) (lf 6241869901) (lf 3195211)) (node (lf 12819112095) (lf 4228358193) (lf 0x7c83a41ce0c9) (lf 14362001415))) (node (node (node (lf 1122437) (lf 0x6b02e80ac03a) (lf 1122437) (lf 1122437)) (lf 58827026571307) (lf 58829979639883) (lf 17248952497)) (node (lf 1204243) (lf 450611) (lf 6241804309) (lf 3293443)) (node (lf 32437539397651) (lf 0x5f82f417609b) (lf 52232909938767) (lf 3342701)) (node (lf 3422855203) (lf 13624713411) (lf 58830449360938) (lf 17046757502))) (node (node (node (lf 0x420090028008002400c004) (lf 0x7e03200f8048) (lf 0x420090028008002400c004) (lf 0x420090028008002400c004)) (lf 0xea05d02b81580ab) (lf 7315529805) (lf 16711884985)) (node (lf 1946361877) (lf 32989107224596) (lf 14497276054) (lf 3293455)) (node (lf 1286173) (lf 499741) (lf 0x10007083601a00a0) (lf 12482723845)) (node (lf 95119098552483) (lf 47833655337027) (lf 7584194637) (lf 1835153))) (node (node (node (lf 1286277) (lf 0x7f03680fc05a) (lf 1286277) (lf 1286277)) (lf 12685025453) (lf 5302214727) (lf 0x8083f41ba0bd)) (node (lf 0x45806c01e00c005c024006) (lf 0x5f02dc14c096) (lf 0xf80700364190098) (lf 3326247)) (node (lf 14832345237) (lf 8523341879) (lf 7248560164) (lf 16644087928)) (node (lf 0x5b82a414e0a3) (lf 0x6b833c18e0c3) (lf 0xfc07803b41980ac) (lf 0x6b02600ac018)))) (node (node (node (node (lf 1204359) (lf 0x5d02d8074036) (lf 1204359) (lf 1204359)) (lf 0x7482e41520a7) (lf 0x7483441920c5) (lf 0xfe07803a819c0ae)) (node (node (lf 1695903) (lf 0x7f03e00fc078) (lf 1695903) (lf 1695903)) (lf 1564847) (lf 0x7883841a20c9) (lf 0x8083e41e20e1)) (node (lf 0x6c8284132097) (lf 0x7c82e4152099) (lf 8389369885) (lf 3178833)) (node (lf 0xbe050027c134096) (lf 34088887451696) (lf 0x7c83c41d20a9) (lf 1835143))) (node (node (node (lf 1105927) (lf 0x7502e80d403a) (lf 1105927) (lf 1105927)) (lf 0x25406a01d00b805802b) (lf 0x6d833c19a0cb) (lf 811091)) (node (lf 1812127763) (lf 3959873587) (lf 6174687252) (lf 3211529)) (node (lf 0x23403a00f0070036012) (lf 0xbe05e02ec15409a) (lf 69825364451359) (lf 3219847)) (node (lf 0xc40320150098048023) (lf 4899512387) (lf 0x7603ac1940aa) (lf 11275477032))) (node (node (node (lf 0x1900a8048022410c084) (lf 0x7303580cc056) (lf 0x1900a8048022410c084) (lf 0x1900a8048022410c084)) (lf 3020251173) (lf 14027432139) (lf 2072701)) (node (lf 86321931657363) (lf 0x3e01c00dc064026) (lf 0x7083641ae0c9) (lf 3227927)) (node (lf 6241394717) (lf 8389107757) (lf 811075) (lf 14362386518)) (node (lf 94569275629700) (lf 56630687899719) (lf 8389501005) (lf 15704662122))) (node (node (node (lf 1679533) (lf 16644833400) (lf 1679533) (lf 1679533)) (lf 0x1d80bc05802b41540a4) (lf 1712335) (lf 0x10007e83b01b80bc)) (node (lf 0x6b82dc132097) (lf 3825655833) (lf 51133398278171) (lf 3260715)) (node (lf 2214846491) (lf 69823216705583) (lf 1892455) (lf 17046741118)) (node (lf 0x7382dc1520a7) (lf 0x1ac0ce064031c184086) (lf 16175161519) (lf 0x7502600d4018)))) (node (node (node (node (lf 1597587) (lf 15033876534) (lf 1597587) (lf 1597587)) (lf 0x5c82c4152089) (lf 0x748364192089) (lf 7584186448)) (node (lf 139273) (lf 7583703085) (lf 745555) (lf 0x10107e03e01e00e0)) (node (lf 0x6c82e4142099) (lf 1531963) (lf 0x7083741b609d) (lf 3277149)) (node (lf 0x24002100f0070030010) (lf 32989107322912) (lf 0xf807803a41cc0a8) (lf 15704580202))) (node (node (node (lf 581639) (lf 0x7f02e80fc03a) (lf 581639) (lf 581639)) (lf 0x7582b41560a3) (lf 0x75836c19e0cb) (lf 2072825)) (node (lf 10403094675) (lf 3959840787) (lf 1761367) (lf 3244301)) (node (lf 0x6d8274136093) (lf 499771) (lf 0x2bc07e02f816809c01e) (lf 139269)) (node (lf 1351717) (lf 565315) (lf 62129722712141) (lf 12483436602))) (node (node (node (lf 237573) (lf 0x7e03580f8056) (lf 237573) (lf 237573)) (lf 7315267629) (lf 14832771277) (lf 8389361724)) (node (lf 30238247673875) (lf 0x5f82e416e0a7) (lf 0x6c835c192099) (lf 3277083)) (node (lf 10805813403) (lf 0x7e02f415809c) (lf 6913024035) (lf 1835141)) (node (lf 30239724216359) (lf 0x5180ac04e024011c084006) (lf 0x7883b41d60cd) (lf 16644186232))) (node (node (node (lf 647185) (lf 0x7803980e0066) (lf 647185) (lf 647185)) (lf 4228259887) (lf 1712209) (lf 8523595838)) (node (lf 0x6b82dc13e097) (lf 8120639543) (lf 0x5c02d814809401a) (lf 3162431)) (node (lf 4228112411) (lf 0x7f82fc1760b7) (lf 6912786470) (lf 1187975)) (node (lf 0x7382dc15e0a7) (lf 0x1cc0d6067031c184086) (lf 17114734799) (lf 0x7f02600fc018)))) (node (node (node (node (lf 73733) (lf 0x7c02d80f0036) (lf 73733) (lf 73733)) (lf 0x1d00b80548298148088) (lf 0x1d00d80648318188088) (lf 16175177961)) (node (lf 1187977) (lf 0x7882c415e0a9) (lf 5839151171) (lf 3219847)) (node (lf 0x1b00b804c8258128088) (lf 0x3e01e00ec06402a) (lf 0x7e83841ba09d) (lf 3318163)) (node (lf 0xe00508278138090) (lf 5570617411) (lf 59380809351242) (lf 16644104312))) (node (node (node (lf 1630343) (lf 0x7303200cc048) (lf 1630343) (lf 1630343)) (lf 0x7582ec15e0ab) (lf 5167996997) (lf 17249018073)) (node (lf 1677893651) (lf 32989107339300) (lf 51682885648454) (lf 3162383)) (node (lf 0x6d82ec13e09b) (lf 4094124061) (lf 0x10007083701b00d0) (lf 10201636888)) (node (lf 3020234789) (lf 0xcc0640314184084) (lf 7315742765) (lf 14362484822))) (node (node (node (lf 0x21804c0160070020004) (lf 0x7503680d405a) (lf 0x21804c0160070020004) (lf 0x21804c0160070020004)) (lf 11879686315) (lf 0x1d80dc06803341940c4) (lf 17249050845)) (node (lf 47832447000599) (lf 0x5f02e016e0a6) (lf 0x7c83841b2099) (lf 3162407)) (node (lf 10805813397) (lf 4228341791) (lf 7315677221) (lf 15704563818)) (node (lf 56628540203047) (lf 0x73832418e0c3) (lf 0x7e83c41da0cd) (lf 17046839422))) (node (node (node (lf 0x21c04e0170078020006) (lf 0x7803a80e006a) (lf 0x21c04e0170078020006) (lf 0x21c04e0170078020006)) (lf 11879702699) (lf 0x2a00510270130090010) (lf 17181958334)) (node (lf 1253401) (lf 991289) (lf 0x6e036c19409a) (lf 3211591)) (node (lf 6375858207) (lf 0x7f82fc16e09f) (lf 0x74039c18c0a6) (lf 12482723847)) (node (lf 26940786663461) (lf 40136872591368) (lf 15772475567) (lf 0x6d02a00b4028))))) (node (node (node (node (node (lf 1204357) (lf 0x7c02a00f0028) (lf 1204357) (lf 1204357)) (lf 0x7482a414e0a5) (lf 0x68832418e089) (lf 0xfe07803a81cc0ce)) (node (node (lf 1433735) (lf 0x7e03c00f8070) (lf 1433735) (lf 1433735)) (lf 1433771) (lf 0x7883841a20cf) (lf 0x8083fc1e20e1)) (node (lf 0x38010006402c008) (lf 0x5c82dc152099) (lf 8389369947) (lf 3244363)) (node (lf 10671579287) (lf 4228358177) (lf 0x7c83a41ce0a9) (lf 14362402902))) (node (node (node (lf 1220741) (lf 0x6d02e80b403a) (lf 1220741) (lf 1220741)) (lf 58827831894059) (lf 58829979607107) (lf 0x8083c41da0e9)) (node (lf 1543675923) (lf 483379) (lf 5570600981) (lf 3326211)) (node (lf 50031738724379) (lf 0x5f82ec15609b) (lf 69825364451415) (lf 3285391)) (node (lf 2886000675) (lf 13624729795) (lf 15906726091) (lf 10200743953))) (node (node (node (lf 0x6482a4132089) (lf 0x7f03200fc048) (lf 0x6482a4132089) (lf 0x6482a4132089)) (lf 0xea05d02b81560a2) (lf 6241755205) (lf 0x8083e41d20d9)) (node (lf 1946361877) (lf 1499191) (lf 0x6c035c18c096) (lf 3326223)) (node (lf 1946378261) (lf 1024061) (lf 0x2000e106e03601a00a0) (lf 12483338298)) (node (lf 0xac0540294144084) (lf 56629748359235) (lf 7584194605) (lf 15435874321))) (node (node (node (lf 1417349) (lf 15436873830) (lf 1417349) (lf 1417349)) (lf 12684992677) (lf 6375989323) (lf 16980484317)) (node (lf 0x4580ac01e00c005c024006) (lf 1515577) (lf 1794139) (lf 3162411)) (node (lf 14832607389) (lf 8523341871) (lf 6577225764) (lf 16912449541)) (node (lf 0x7382a414e0a3) (lf 0x73833c18e0c3) (lf 16175161575) (lf 0x6d02600b4018)))) (node (node (node (node (lf 1335431) (lf 0x6402d8090036) (lf 1335431) (lf 1335431)) (lf 0x5c82c41520a5) (lf 0x7483641920c5) (lf 0xfe078039819c0ae)) (node (node (lf 1695919) (lf 0x7f03f00fc07c) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 0x1e00d10670330190090) (lf 0x10107f03f01f00f0)) (node (lf 0x6c82e4132097) (lf 0x7c02e416c0a8) (lf 0x2b807c02e816809801c) (lf 3211601)) (node (lf 1318945) (lf 34088887451680) (lf 0x7883a41920a9) (lf 15435874311))) (node (node (node (lf 73735) (lf 0x7802e80e003a) (lf 73735) (lf 73735)) (lf 0x5d82bc15a0ab) (lf 0x6d83341960c3) (lf 811059)) (node (lf 5570256915) (lf 3691405347) (lf 5503483924) (lf 3227913)) (node (lf 0x23405a00f0070036012) (lf 0x5e02ec15409a) (lf 69825364418639) (lf 1105925)) (node (lf 11476967587) (lf 4899512387) (lf 1941613) (lf 12214255633))) (node (node (node (lf 237585) (lf 0x7503580d4056) (lf 237585) (lf 237585)) (lf 7315234859) (lf 13758980293) (lf 68726792364093)) (node (lf 85771907383428) (lf 0x3e01c00dc064016) (lf 0x7c83841b20d7) (lf 3277079)) (node (lf 4093878293) (lf 0x7e82f41760ad) (lf 811043) (lf 14630469637)) (node (lf 1368103) (lf 47834057990211) (lf 8389500973) (lf 16107044881))) (node (node (node (lf 0xcc0560270120084) (lf 16913268860) (lf 0xcc0560270120084) (lf 0xcc0560270120084)) (lf 1433647) (lf 13893198023) (lf 2089087)) (node (lf 0x5b827c12e093) (lf 8120639543) (lf 0x5e02e016c0a404a) (lf 3309867)) (node (lf 2214846487) (lf 0x4f80fc03f01d00d805c01e) (lf 6913015878) (lf 139271)) (node (lf 0x5b82bc14e0a3) (lf 0x1cc0ce064031c184086) (lf 17114734823) (lf 0x7802600e0018)))) (node (node (node (node (lf 1597603) (lf 0x7302d80cc036) (lf 1597603) (lf 1597603)) (lf 0x1700b00548298148088) (lf 0x1d00d8068032418c0c4) (lf 7584186416)) (node (lf 270353) (lf 7583703081) (lf 680003) (lf 3162371)) (node (lf 0x1700a004c8258128088) (lf 33539064487979) (lf 0x7e83741b60cd) (lf 3342685)) (node (lf 0x70828413e099) (lf 1597507) (lf 0xf807483981900a8) (lf 16107044871))) (node (node (node (lf 1122439) (lf 0x6b03200ac048) (lf 1122439) (lf 1122439)) (lf 0x7582ec15a0ab) (lf 0x75836c1960c3) (lf 2064632)) (node (lf 10403111059) (lf 4094058533) (lf 52232641470535) (lf 3260685)) (node (lf 0x6d82ec13a09b) (lf 4094124077) (lf 0x8083841ba0d9) (lf 1187845)) (node (lf 2751766563) (lf 5167980613) (lf 62129722712109) (lf 13422362641))) (node (node (node (lf 630789) (lf 0x7f03580fc056) (lf 630789) (lf 630789)) (lf 4094009381) (lf 14832738501) (lf 68726725247036)) (node (lf 47830433718291) (lf 0x5f82e416e097) (lf 0x7c83641ae099) (lf 3211553)) (node (lf 10537361557) (lf 1564735) (lf 7181459523) (lf 15435874309)) (node (lf 56628003282983) (lf 0x5180cc04e024011c084006) (lf 0x7883b41d60ad) (lf 16912449553))) (node (node (node (lf 385055) (lf 0x7c03980f0066) (lf 385055) (lf 385055)) (lf 3154468903) (lf 62127843434573) (lf 8523595838)) (node (lf 0x16c09e04c025c124086) (lf 66524279136297) (lf 0x6e836c19609b) (lf 3309887)) (node (lf 6375596059) (lf 0x7f82fc1760af) (lf 56631426072614) (lf 10201653272)) (node (lf 0x16c0ae054029c144086) (lf 1646665) (lf 17114734767) (lf 0x5d02a0074028)))) (node (node (node (node (lf 172037) (lf 0x7e02d80f8036) (lf 172037) (lf 172037)) (lf 0x1d00b805802a414c088) (lf 0x1d00d8068032418c088) (lf 17248952553)) (node (lf 1319057) (lf 0x7882c415a0a9) (lf 5839151123) (lf 3227907)) (node (lf 0x1b00b8050026412c088) (lf 0x3e01e00ec06401a) (lf 0xe006e836819809c) (lf 3342687)) (node (lf 1335331) (lf 6644392003) (lf 59380809351210) (lf 16912449543))) (node (node (node (lf 1122313) (lf 0x7503200d4048) (lf 1122313) (lf 1122313)) (lf 0x7582ec1560a3) (lf 7315497035) (lf 17249018041)) (node (lf 1677893651) (lf 32989107339284) (lf 51682885648406) (lf 3211535)) (node (lf 0x6d82ec136093) (lf 8389107771) (lf 0xe106e03601a00a0) (lf 11275378728)) (node (lf 3020234789) (lf 0x660314184084) (lf 68726792478797) (lf 14630469649))) (node (node (node (lf 1286289) (lf 0x7803680e005a) (lf 1286289) (lf 1286289)) (lf 11611234469) (lf 1695823) (lf 17249050813)) (node (lf 47830836371475) (lf 0x5f02e016e096) (lf 0x7c8364192099) (lf 3211559)) (node (lf 12684894365) (lf 8523341883) (lf 6644342821) (lf 16107044869)) (node (lf 0x49806c02e014009c044006) (lf 0x6b833c1920c7) (lf 0x7e83c41da0ad) (lf 0x5b026006c018))) (node (node (node (lf 1302673) (lf 0x7c03a80f006a) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 0x2a00700288138098010) (lf 0x8083fc1fa0f1)) (node (lf 18143619768341) (lf 8120639529) (lf 0x6e036c19409a) (lf 3227975)) (node (lf 0xbc03e010007c034016) (lf 0xbf05d02d815c09e) (lf 0x7c83c41d20e7) (lf 12483354682)) (node (lf 26940786663433) (lf 43985364631560) (lf 17114685647) (lf 15033761832))))) (node (node (node (node (node (lf 1335429) (lf 0x7e02a00f8028) (lf 1335429) (lf 1335429)) (lf 0x5c82c41520a7) (lf 0x7483641920c7) (lf 0xfe07803a81cc0ae)) (node (node (lf 1695879) (lf 0x7f03c00fc070) (lf 1695879) (lf 1695879)) (lf 12819226791) (lf 0x70834419a0c9) (lf 0x8083f41f20e1)) (node (lf 0x380100064028008) (lf 0x7c82e416e0a9) (lf 6241869853) (lf 3293515)) (node (lf 12819095707) (lf 4228325425) (lf 0x74839c1920a9) (lf 14630838362))) (node (node (node (lf 1351813) (lf 15033909306) (lf 1351813) (lf 1351813)) (lf 0x25403a01700b0056022) (lf 0x29405a0270130096042) (lf 0x7883b41d20d1)) (node (lf 1812111379) (lf 417827) (lf 6241689621) (lf 3350935)) (node (lf 50031738740763) (lf 0x5f02f01760aa) (lf 52232909938719) (lf 3252619)) (node (lf 3422871587) (lf 0x6503181880c3) (lf 0x7683ac1960ab) (lf 10201735192))) (node (node (node (lf 0x150098048022410c084) (lf 0x6d03580b4056) (lf 0x150098048022410c084) (lf 0x150098048022410c084)) (lf 1417261) (lf 7315497029) (lf 0x8083e41d20b9)) (node (lf 204821) (lf 34638307680279) (lf 0x6c035c18c096) (lf 3162391)) (node (lf 6241361947) (lf 8389107757) (lf 843875) (lf 13422862408)) (node (lf 92370051022980) (lf 47834058006599) (lf 68727060930637) (lf 15436226662))) (node (node (node (lf 1417373) (lf 15705309290) (lf 1417373) (lf 1417373)) (lf 15906218149) (lf 6375989319) (lf 16980484285)) (node (lf 0x5b827c132097) (lf 466999) (lf 52233044189259) (lf 3195179)) (node (lf 0x1b80bc0500274134094) (lf 8523341855) (lf 59380205125668) (lf 16912523388)) (node (lf 0x5b82bc1520a7) (lf 0x73835c18e0c3) (lf 17114734827) (lf 15033630744)))) (node (node (node (node (lf 1597575) (lf 0x6b02d80ac036) (lf 1597575) (lf 1597575)) (lf 0x7482c41520a5) (lf 0x74832418a089) (lf 0xfe075039819c0ae)) (node (lf 0xce0570278120086) (lf 7583703087) (lf 0x1e00e00688338198090) (lf 0x10107f03f01e00e0)) (node (lf 0x6c82e4132095) (lf 0x7c02e416c098) (lf 0x7083741b60cd) (lf 3244369)) (node (lf 2214846489) (lf 34088887386144) (lf 0x7c83a41920a9) (lf 15436144742))) (node (node (node (lf 188423) (lf 0x7c02e80f003a) (lf 188423) (lf 188423)) (lf 0x7582bc15a0ab) (lf 0x75836c19a0cb) (lf 679987)) (node (lf 0xa403200d0058028013) (lf 3691405331) (lf 50583038361620) (lf 3178765)) (node (lf 0x23405a01d0070036012) (lf 0x5f02ec15409a) (lf 69825364418591) (lf 1089543)) (node (lf 11476983971) (lf 5167947843) (lf 7584194667) (lf 12215001142))) (node (node (node (lf 368657) (lf 0x7803580e0056) (lf 368657) (lf 368657)) (lf 3288703013) (lf 14832738507) (lf 8389492828)) (node (lf 85772108734596) (lf 0x3801b80c804c016) (lf 0x7083641ae099) (lf 3162395)) (node (lf 6241361941) (lf 0x7e82f417609d) (lf 7181492323) (lf 14630821978)) (node (lf 30239321546787) (lf 56630687883331) (lf 0x5b00f807003681a809802c) (lf 16107315312))) (node (node (node (lf 253969) (lf 17047486590) (lf 253969) (lf 253969)) (lf 3288719403) (lf 1695947) (lf 1040478)) (node (lf 0x6b827c12e093) (lf 3825655849) (lf 0xbc05c02d814809401a) (lf 3244337)) (node (lf 4228128799) (lf 0x5f82ec16e0af) (lf 6913015846) (lf 1187847)) (node (lf 0x7382bc14e0a3) (lf 0x1cc0d6064031c184086) (lf 16175128783) (lf 0x7c02600f0018)))) (node (node (node (node (lf 0xc2051024810c084) (lf 0x7502d80d4036) (lf 0xc2051024810c084) (lf 0xc2051024810c084)) (lf 0x1d00b805802a414c0a4) (lf 0x1b00d00648318188088) (lf 7583957040)) (node (lf 401425) (lf 0x4c00e003101700b0050010) (lf 679955) (lf 3187075)) (node (lf 0x1b00a004c8258128088) (lf 34638576115755) (lf 0x7e83741b609d) (lf 3162463)) (node (lf 0x70828413a099) (lf 4765294659) (lf 1925227) (lf 16107233392))) (node (node (node (lf 1237127) (lf 0x6d03200b4048) (lf 1237127) (lf 1237127)) (lf 0x5d82bc1560a3) (lf 0xea06703301960c2) (lf 2039929)) (node (lf 84672462880915) (lf 3422855189) (lf 52232641470487) (lf 3293453)) (node (lf 0x5d827c136093) (lf 4094124061) (lf 0x8083841ba0a1) (lf 1089553)) (node (lf 3020202019) (lf 598085) (lf 8389501035) (lf 13422960712))) (node (node (node (lf 630813) (lf 15034171482) (lf 630813) (lf 630813)) (lf 7315234853) (lf 15906480325) (lf 68726725247036)) (node (lf 30238650343447) (lf 0x5c82dc14e097) (lf 0x7c83841b20c9) (lf 3244321)) (node (lf 12684861595) (lf 4228341815) (lf 7181459491) (lf 15436128358)) (node (lf 56628540153895) (lf 0x5180cc056027012008e006) (lf 0x7e83b41d60cd) (lf 16912621692))) (node (node (node (lf 647199) (lf 0x7e03980f8066) (lf 647199) (lf 647199)) (lf 4228243499) (lf 62127843434569) (lf 8523595838)) (node (lf 0x1ac09e04c025c124086) (lf 466985) (lf 14765744330) (lf 3350935)) (node (lf 4228112407) (lf 0x7f82fc17609f) (lf 15638257831) (lf 11275395112)) (node (lf 0x1cc0ae054029c144086) (lf 44535120453701) (lf 17114685671) (lf 0x6402a0090028)))) (node (node (node (node (lf 303109) (lf 0x7f02d80fc036) (lf 303109) (lf 303109)) (lf 0x1d00b805802a4148088) (lf 0x1d00d80680324188088) (lf 16175145169)) (node (lf 1450129) (lf 0xb105702b0150090) (lf 6107586627) (lf 3252619)) (node (lf 0x1b00b80500264128088) (lf 0x3c01d80c805401a) (lf 0xfc06e836819809c) (lf 3178861)) (node (lf 2617548835) (lf 0xc40520250118088043) (lf 0x6c035818809402a) (lf 16912539772))) (node (node (node (lf 0x420050018008002400c004) (lf 0x7803200e0048) (lf 0x420050018008002400c004) (lf 0x420050018008002400c004)) (lf 0xba05702b01560a2) (lf 5436448837) (lf 16712016089)) (node (lf 1946329107) (lf 30789681315860) (lf 47834259308566) (lf 3244303)) (node (lf 0xba04f0270136092) (lf 68723570860077) (lf 0x10007083701b00a0) (lf 12214255621)) (node (lf 335909) (lf 0x66032018a084) (lf 68726792478765) (lf 14630920282))) (node (node (node (lf 1417361) (lf 0x7c03680f005a) (lf 1417361) (lf 1417361)) (lf 12684992683) (lf 5436465223) (lf 0x8083f41da0dd)) (node (lf 47832446984211) (lf 0x5c02dc14c096) (lf 0xf807003641ac098) (lf 3227943)) (node (lf 14832378013) (lf 4228309039) (lf 7315431461) (lf 16107217008)) (node (lf 0x4980cc02e014009c044006) (lf 0x73833c1920c7) (lf 0xfc07803b41d40cc) (lf 0x5d0260074018))) (node (node (node (lf 1433745) (lf 0x7e03a80f806a) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 0x68833c19a0c9) (lf 0x8083fc1fa0e1)) (node (lf 18143619768329) (lf 8120639513) (lf 14698496154) (lf 3342663)) (node (lf 10805829787) (lf 0xfe05f82e815c09e) (lf 0x7883a41ce0c9) (lf 13422362631)) (node (lf 0x3801800a404c024) (lf 43985364615176) (lf 17114685615) (lf 0x7302a00cc028))))) (node (node (node (node (node (lf 1597573) (lf 0x7f02a00fc028) (lf 1597573) (lf 1597573)) (lf 0x7482c41520a7) (lf 0x74832418e089) (lf 0xf0075039819c0ae)) (node (node (lf 1433759) (lf 0x7e03e00f8078) (lf 1433759) (lf 1433759)) (lf 1433767) (lf 0x7883841a20cd) (lf 0x8083f41e20e1)) (node (lf 0x5c8284132097) (lf 0x7c82e416e099) (lf 8389369933) (lf 3342667)) (node (lf 12819095703) (lf 4094042145) (lf 0x7c83c41d20c9) (lf 1835015))) (node (node (node (lf 1613957) (lf 0x7302e80cc03a) (lf 1613957) (lf 1613957)) (lf 0x25406a01700b0056022) (lf 0x29406a02d013809804b) (lf 0x2000f107603a01a00b0)) (node (lf 3422724115) (lf 417811) (lf 6174687300) (lf 3178761)) (node (lf 50031738707987) (lf 0x5f02f017609a) (lf 69825364451407) (lf 3187075)) (node (lf 6644129827) (lf 1613893) (lf 15772246187) (lf 11274616849))) (node (node (node (lf 0x190098048022410c084) (lf 15034138710) (lf 0x190098048022410c084) (lf 0x190098048022410c084)) (lf 3288703019) (lf 7315628109) (lf 0x10007c83a01b00b8)) (node (lf 237589) (lf 30239992635415) (lf 14430027926) (lf 3211543)) (node (lf 2214830101) (lf 8389107741) (lf 876643) (lf 14362001413)) (node (lf 94569074278532) (lf 56630151028807) (lf 68727060930605) (lf 15704342545))) (node (node (node (lf 1679517) (lf 16107962480) (lf 1679517) (lf 1679517)) (lf 15906349229) (lf 14027448523) (lf 16980353213)) (node (lf 0x6b827c132097) (lf 3825655849) (lf 52233044189211) (lf 3244331)) (node (lf 1302559) (lf 69823216705591) (lf 7248314404) (lf 17046683653)) (node (lf 0x7382bc1520a7) (lf 0x73835c19e0c7) (lf 16175161551) (lf 0x7302600cc018)))) (node (node (node (node (lf 1335443) (lf 0x6d02d80b4036) (lf 1335443) (lf 1335443)) (lf 0x7482e41520a5) (lf 0x7483641a20c9) (lf 1974385)) (node (lf 1187857) (lf 3288703017) (lf 712787) (lf 0x10107f03e01e00e0)) (node (lf 0x5c8284132089) (lf 0x7c02e4150098) (lf 0x7e83841ba0db) (lf 3342673)) (node (lf 2214830105) (lf 34088618950688) (lf 0xf807803a41cc0c8) (lf 15704342535))) (node (node (node (lf 319495) (lf 0x7e02e80f803a) (lf 319495) (lf 319495)) (lf 0x5d82b41560a3) (lf 0x6d833c1960c3) (lf 6577340466)) (node (lf 10134659219) (lf 3959840803) (lf 6174572564) (lf 3195149)) (node (lf 0x6d827c13a09b) (lf 1548349) (lf 0x2bc05f02d015809c01e) (lf 1106053)) (node (lf 93469629776035) (lf 5167947843) (lf 68727060930667) (lf 12482723857))) (node (node (node (lf 630801) (lf 0x7c03580f0056) (lf 630801) (lf 630801)) (lf 4094042157) (lf 14027432133) (lf 8389492796)) (node (lf 1237015) (lf 0x3e01c00dc04c016) (lf 0x7c83641ae0c9) (lf 3244315)) (node (lf 6241624093) (lf 0x5e82e815809c) (lf 6913024067) (lf 1835013)) (node (lf 56627600613411) (lf 56630687948871) (lf 0x7e83c41da0eb) (lf 16643981329))) (node (node (node (lf 385041) (lf 0x7503980d4066) (lf 385041) (lf 385041)) (lf 3288719399) (lf 1695943) (lf 1040446)) (node (lf 0x6b82dc12e093) (lf 3825655833) (lf 0x5e02e016c0a401a) (lf 3260721)) (node (lf 6375612447) (lf 0x5f82ec16e09f) (lf 56631426072614) (lf 1105937)) (node (lf 0x7382dc14e0a3) (lf 0x1cc0d6067032018e086) (lf 16175128751) (lf 0x7e02600f8018)))) (node (node (node (node (lf 1089541) (lf 0x7802d80e0036) (lf 1089541) (lf 1089541)) (lf 0x1d00b00548298148088) (lf 0x1d00d00648318188088) (lf 62129655382064)) (node (lf 663569) (lf 97318524526761) (lf 6107619411) (lf 3195139)) (node (lf 0x1b00b8050026412c094) (lf 0x7c03c01d80c805401a) (lf 0x7e83841ba0cd) (lf 3211615)) (node (lf 0xa104f0270130090) (lf 5033730115) (lf 59930565173291) (lf 16643981319))) (node (node (node (lf 1368199) (lf 15034024008) (lf 1368199) (lf 1368199)) (lf 0x7582bc1560a3) (lf 1679437) (lf 17249018089)) (node (lf 1220629) (lf 4093943829) (lf 52232641372183) (lf 3326221)) (node (lf 0x6d827c136093) (lf 8389107771) (lf 0x8083841a20a1) (lf 1187973)) (node (lf 303139) (lf 630853) (lf 7315742797) (lf 14362001425))) (node (node (node (lf 630829) (lf 0x7303680cc05a) (lf 630829) (lf 630829)) (lf 7315365933) (lf 15906611405) (lf 68726725247036)) (node (lf 47830836387863) (lf 0x5f82dc14e097) (lf 0x708364192099) (lf 3277089)) (node (lf 14832345243) (lf 4228341807) (lf 7315677253) (lf 15704342533)) (node (lf 56628540137507) (lf 0x6b832418e0c3) (lf 0x7e83b41d60ad) (lf 17046683665))) (node (node (node (lf 647215) (lf 0x7f03980fc066) (lf 647215) (lf 647215)) (lf 4228243495) (lf 62127843418185) (lf 17249067199)) (node (lf 0x1ac0b604f025c124086) (lf 466969) (lf 14765744282) (lf 3162439)) (node (lf 6375596055) (lf 0x7f82fc16e0af) (lf 15503777959) (lf 12214919222)) (node (lf 1384489) (lf 43985364631620) (lf 15772475599) (lf 0x6b02a00ac028)))) (node (node (node (node (lf 565253) (lf 0x6402e809003a) (lf 565253) (lf 565253)) (lf 1400875) (lf 1663051) (lf 16175145137)) (node (lf 1712273) (lf 0xf005882b8158090) (lf 6241804357) (lf 3260675)) (node (lf 1269787) (lf 0x3e01d80c805401a) (lf 0xfc070037419809c) (lf 3244397)) (node (lf 2885984291) (lf 13356277955) (lf 59380809154602) (lf 17046683655))) (node (node (node (lf 0x420090018008002400c004) (lf 0x7c03200f0048) (lf 0x420090018008002400c004) (lf 0x420090018008002400c004)) (lf 0xea05702b01560a2) (lf 6241787981) (lf 16712016057)) (node (lf 172051) (lf 32988704571412) (lf 14497276102) (lf 3260687)) (node (lf 0xda04f0270136092) (lf 499757) (lf 0x10007083701a00a0) (lf 12214902838)) (node (lf 368677) (lf 1630279) (lf 8389533805) (lf 1835025))) (node (node (node (lf 1679505) (lf 0x7e03680f805a) (lf 1679505) (lf 1679505)) (lf 11879686309) (lf 6376005711) (lf 0x8083f41da0bd)) (node (lf 47832447049751) (lf 0xbe05c02dc14c096) (lf 0xf806c8358190098) (lf 3309863)) (node (lf 12684861589) (lf 4228309023) (lf 7248560196) (lf 16643981317)) (node (lf 96218610196643) (lf 0x73835c1920c7) (lf 0xfc07803b41d40ac) (lf 0x640260090018))) (node (node (node (lf 1695889) (lf 0x7f03a80fc06a) (lf 1695889) (lf 1695889)) (lf 1450159) (lf 0x70834419e0c9) (lf 0x8083fc1f20f1)) (node (lf 0x38010006402c014) (lf 8120639529) (lf 1810525) (lf 3162443)) (node (lf 10805829783) (lf 0xfe05f82d815c09e) (lf 0x7883a41ce0a9) (lf 13422878792)) (node (lf 0x380148098048008) (lf 0x74832418e0c5) (lf 17114652879) (lf 0x7502a00d4028))))))
set_option maxRecDepth 65536 in
private def yy_prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e2446c3030235 0x1ca435d488f8d76 0x224600080790d2e 0xe92449c1d703b2) (w 0xed441b4895885e 0x22661ef84be912f 0x16fc44dc3430c9d 0x227e1b3866e913b)) (q (w 0x1aa450c43109e9 0x1c222eac5d70baa 0x1ab2451c6ff0e4e 0x229602c86930e4e) (w 0x22a606388a78002 0x2455c4330b51 0x1a5405f88ad8d26 0x16434c86ae915f))) (q (q (w 0x175235dc6bb0d5f 0x144c03548b1869a 0x40df88a49167 0x22d634b8000914b) (w 0xb2a45bc1d50591 0x4ec27b48b981b2 0x37c06e88929177 0x22fe2a385a0917b)) (q (w 0x226a460c2890119 0x16d42cc48c38b6a 0x160c2bc48c58a8e 0x16b42cd48c783c6) (w 0x11bc04648c98a8e 0x11bc46048cb8c02 0x1a5c2a480009183 0x124431748cd8d32)))) (q (q (q (w 0x23462a28560919f 0xae2469c3b50ac5 0x1ba246ac2a30676 0x12aa374c6d10e46) (w 0x1c9437d48d78922 0x23661ef85788df7 0xaf246dc3cf0ad5 0x1b7246ec01d0036)) (q (w 0x15142b148df8e4a 0x238e00f801d11c3 0x235a472c30505b9 0x194246bc01f0036) (w 0x123c25548e7866e 0x23ae00f801b11d3 0x1b32476c5bf11a1 0x176c03546cd8e4e))) (q (q (w 0x23c626484c091df 0x232479c3bf0ad5 0x15142b648f5850a 0x23e62a2856e91ef) (w 0x23ba47dc5450ad5 0x238c3a948ef8bb2 0x23fe2df864c91fb 0x13f2480c62d0955)) (q (w 0xcec18d49038276 0x1e435286c2920b 0x1c52361c71b0d4b 0x117c33647158e4e) (w 0x6c15082bc920f 0x16fc3274909803a 0x15aa486c3371217 0x24462a6890f8792))))) (q (q (q (q (w 0xb72489c3610ce1 0xd8433749158396 0x24662da8756922f 0x242248dc3db0989) (w 0x18a4469490985d6 0x18042ff808c923b 0x150248fc7330e56 0x1454459492189ae)) (q (w 0x2cc28a813c9167 0x248e27e84f5098e 0x211a492c4530775 0x20ca493c4cf09aa) (w 0x249e49388370996 0xeea494c1e90435 0x1bfa495c3a10896 0xed42af46ff8e4e))) (q (q (w 0x24be2d7864c925b 0x151c498c5b51259 0x24d606282ba9267 0x1942499c9330f91) (w 0x94c45349378686 0x18bc2b086550342 0xedc1d880c30176 0x151c2da84a70952)) (q (w 0x135c3dc87a5091e 0x147c49987b50992 0x23c02f805b09fe 0x1f243ea876d0e66) (w 0x24e62da864c9267 0x14fa49dc3c90971 0x22b249ec09f0136 0xd4c19248ad8d2a)))) (q (q (q (w 0x13d420f88c4927f 0x193428187bd1283 0x24cc3e487d50b6a 0x250e06284a89267) (w 0x6f44694945891e 0x15f42bf87b50f52 0x1ab63568058928f 0x157c34985b70d2a)) (q (w 0x31c0db81bf0002 0xae424a84930946 0x1a4e2a3862f0576 0x19e234ac1e905c1) (w 0x252e49989498cb6 0xdc43d682a10d25 0x1db4399808f1296 0x17402d834f0f92))) (q (q (w 0x18c43e882f9065e 0x1f4306494b9266 0x1ed24a5c94b00fe 0x7a410b83b50b0a) (w 0x6f415a87a90956 0x18b404e80990362 0x189a4a6c2a10f5a 0x15842d687cd128e)) (q (w 0x1994349894b129a 0x274047832f0cb6 0x151c3b68733013e 0x18c43e882f90f92) (w 0x1a1c3e0465b9266 0x16b43e689470c4e 0x27c04e85610b56 0xc943d846938a8e)))))) (q (q (q (q (q (w 0x1eb4164835306aa 0x72c0f181e9047e 0x24b24a3c07d00ba 0x1f343da894b8b5a) (w 0x251c10b857f0b0a 0x6c40de894d0f52 0x151c04e80990d26 0x18c43e882f90f92)) (q (w 0x66c0fb81da8d27 0x42c11f86dd061e 0xb8416c83250d3a 0x1e43d687b10d7a) (w 0x5e41a9836106b6 0x19bc0e5827708ca 0x1742b6856b0cda 0x151c3b6808f00fa))) (q (q (w 0x196c34987c50f92 0x19e202ec9330c62 0x24cc3e0869d8cfa 0x19e236ec05d0fb2) (w 0x162c20b49478cf6 0x16b41d387b50f9a 0x264468856311a6 0xc324a6c547013e)) (q (w 0x181a085c10b05a6 0x1ee41e487b50b16 0x85c03f807d098e 0x1f141df894d0362) (w 0x1f24499865b0d26 0x42c04e81cb0132 0xefc4a681b10426 0x2642b6856b0396)))) (q (q (q (w 0x1f143e48547013a 0x24cc318865b0d26 0xcc415c410b8dba 0x19e236ec2f90546) (w 0x1b743d8894d86e2 0x19ec2b681d50f5a 0x6f446885ad0f9a 0x42c3d4494f8a8e)) (q (w 0x1f1402e87d9129e 0x18c43e8865b0d26 0x131a02ec7c91266 0xcc41c5410b819e) (w 0x1a4e06288e88cb7 0x16842cd843b0849 0x1ea615082ca8b43 0x12f2474c0bb0201))) (q (q (w 0x9341c4493381b2 0x1e24a8c253129f 0xec445a46bb8d76 0x1ca434b46998d32) (w 0x22d600086db0d2f 0x3060c780c101fd 0x151c4a9c5ad0abd 0x255e154862e92ab)) (q (w 0x157a4acc5b50c9d 0x256e2a385b7076e 0x25762498495114d 0xb2a4afc2b10c5d) (w 0x16d432a496186aa 0x258e15482ca8cab 0x13d24b2c43509f9 0x151c2b04967886a))))) (q (q (q (q (w 0x25ae0f7857892d3 0x12a24b6c48f0c5d 0x123c253496f891e 0x25ce1da84a692e3) (w 0x12ea4bac2930c25 0x151c4a5497781b2 0x25ee24784ba92f3 0xaf24bec3b50f69)) (q (w 0x6f4470497f837a 0x260e19786509303 0xc6a4c2c48f1275 0x75c2b649878662) (w 0x6f415c49898a8a 0x26360ea856c9317 0x157a4c7c0c50579 0x6f42b149918b56))) (q (q (w 0x26560de88d09327 0x15aa4cbc2a10571 0x16fc3e649998a9a 0x267627f86509337) (w 0x1ed24cfc5bf0abd 0x4ec4b249a1882a 0x3143d249a38022 0x269426b897c934b)) (q (w 0x125c27f896f094e 0x12f24bec7c10f7a 0x23fc3e649a58792 0x1af635e8078934f) (w 0x26a616588bd0591 0x25a24d5c5f500b9 0xf2447d49ad8b5a 0x26c61ad866e935f)))) (q (q (q (w 0x13243da849112e5 0x13fc3e0897d0f72 0x19f42a0497d8f7a 0x4fc05984c09367) (w 0x16c1ad87b1064e 0xf9425f49b580f6 0x26d61a989b4936f 0x1f224dcc5230cd9)) (q (w 0x18ba3e4c5b50bc6 0x26d433749bb8a8a 0x19843ec89b90f72 0x146c28e85411366) (w 0x16c02f87bd12fa 0x1f0202dc09f0136 0x146e02d805f8a1e 0xfda28ec3530cdd))) (q (q (w 0x23fc3ea497d876a 0x15142df892c9367 0xf9407984c6936b 0x2cc4b249bd8022) (w 0xefc08549bf8022 0x270627f89368217 0xa4c1c749c38faa 0x16c02f89c2938b)) (q (w 0x270e27f864c80bf 0x267a4e3c48f12e5 0xf244d049c98a8a 0x268604f8099077e) (w 0xb824e5c4ff11cd 0xa8c15c49cd86e2 0x16fc3e487cc939f 0x146c3ea84ff0c9a))))))) (q (q (q (q (q (q (w 0x1f261d084348a37 0x18ba35cc7270d71 0x151c43749d18546 0xde433c49d38a8a) (w 0xa8c150880893ab 0x23d601b88f493af 0xb224ecc3b51069 0x277615489db86aa)) (q (w 0x20a24efc5451259 0x1a41a749e1866e 0x117425c49e380ce 0x145c28c806a93cb) (w 0x279e1b788c08a33 0xb624f4c1ef05c1 0x1c9c37b49eb83d2 0x177403485de8def))) (q (q (w 0x177e0a883268bbb 0xc924f6c21f1191 0x10c20e49ef8476 0x10c26d811a93e3) (w 0x27d60d581c693e7 0x2c605881530195 0x27de2c684db0c8d 0xb224fcc2390649)) (q (w 0x24fdc27104de 0x16bc32746978d2e 0x27fe314855e93fb 0x148c500c4970971) (w 0x16438c86b49407 0x28160a682ba8d6b 0xc9235cc6b900f1 0x174c0354a078466)))) (q (q (q (w 0x169427d4a098ba2 0x282e021811c8b4b 0x22e2506c4c9097d 0x11a43134a0f85d2) (w 0x284e03483509423 0xa7a50ac1630a3e 0x9c4954a1784b2 0x112e22587c89257)) (q (w 0x70a058c0230161 0x940e241c3804a 0x71e01281c6838b 0xee21dec0270779) (w 0x9c1dd43b9804e 0x7d601b81f48777 0x7220ccc09b0331 0x27414f41c9804a))) (q (q (w 0x33601180cc853f 0x7ca07bc03501ed 0xd407a41f3806e 0x3ce01a80f281eb) (w 0x11a3e4c0391181 0xcc02240478066 0x65e04d8196808b 0x32a14ec09d0539)) (q (w 0x27c24540cb8046 0x123604f848c8917 0xfaa024c0330091 0xe41f743eb8072) (w 0xfb601c83ec87df 0xfc21f4c03907d1 0x9c49243f18072 0x27604e8a169183))))) (q (q (q (q (w 0x102492c25b13e9 0x25c23d40418032 0xf600c803c88f7 0x11e200cc019007d) (w 0xc41e9403f812e 0xf5601883d487a7 0x76a1e8c03107a1 0xbc0ee41db805e)) (q (w 0x38601680e083bb 0xa520c8c0930321 0xb40714295812a 0x11e601c88ca81c7) (w 0x279a465c30913e5 0xc244fb49e78072 0x30617b80c093e7 0x224a4dec00d1379))) (q (q (w 0xb445e4893805e 0x1a6e34d8000917b 0x234fc69f0001 0x1a8c00046a18d42) (w 0x1a8e35980588003 0x162358c6b100b1 0x1afc03c40598d6e 0x1e636080788d67)) (q (w 0x1b6235bc7270d89 0x1c9c37146bf8e4e 0x1b1639386f08d83 0x1c0236cc7290dc9) (w 0x1c9435546e38e52 0x1b2639286c88d57 0x1bba34dc7250d35 0x1c8c34f46e58e46)))) (q (q (q (w 0x1a8e39186a28d3f 0x1c12359c7230d65 0x1c6435046ef8e32 0x1e638c80788d43) (w 0x2370c6f50dc1 0x1bd402c40018dea 0xd601a801480b3 0x52042c0850029)) (q (w 0xa400a46f18e56 0xce01980148053 0x5201bc0370029 0x20400a40398072) (w 0x20e04180148103 0x5237ac76f0029 0x1e1400a47018ee2 0x1c663bd80148e0b))) (q (q (w 0x52391c7750029 0x1dcc00a47258f1a 0x1ca63bf80148e4f 0x52395c7910029) (w 0x1e6400a476f8f42 0x1dce3c480148ee3 0x523bac79d0029 0x1e0c00a47778eee)) (q (w 0x563ca80148ef7 0x232004c0090119 0x34046400b8016 0x236397808c801b) (w 0xf2020c02b0081 0xac00c403d8056 0x10604880408033 0x6201ec0910079)))))) (q (q (q (q (q (w 0x8402340198122 0x1160108044808f 0x272024c0210091 0x94492409d84f2) (w 0x1bc600b86f084f3 0xca014c72d0051 0x1cd437a40338042 0x1c0639b87008deb)) (q (w 0x1c12046c7370119 0x1d0c38c47058e9a 0x1c8e39d87228e33 0x1c9a392c7550e49) (w 0x1d1439447278e72 0x1cae3ac872a8e53 0x1dc2397c7690edd 0x1d443b9474d8ec2))) (q (q (w 0x1d963b287748edf 0x1dea3b8c73f0eed 0x1d7400a47738e92 0x1dd60dd88d0802b) (w 0xaa41aa82ed116d 0x70e12d81c28eef 0xe2212dc4330749 0x262a3bdc35505da)) (q (w 0x1e0e151877f85ea 0x203a0d5c1ab0385 0x1220e1c7e301b2 0x16d443c40498132) (w 0x151c2af47858b7e 0x274c2da855e8f13 0x1e463c4887e8f1b 0x1e443cac5b510fd)))) (q (q (q (w 0x1e661ad86708f23 0x130a3cec54d0ad9 0x6ba3d0c039006a 0x2052492c283050e) (w 0xaa416449f58b6a 0x285e198878293ef 0x18bc50cc5451091 0x28761db84a69437)) (q (w 0x34004800b0e09 0x17d441447bd8f7a 0x287e2a28547104e 0x229a510c3551039) (w 0x33c16d4a23824e 0x289e2a3862e944b 0x18ba514c46f07d1 0x1bfc3564a2b8a9a))) (q (q (w 0x28be1498614945b 0xae2518c1d50f39 0x3a416d4a338372 0x28de1498388946b) (w 0x28e60e981cf1121 0x154c24ec49d0c5d 0x28f607484c09477 0x28fe3e1878b0d75)) (q (w 0x1c862e680590e41 0x290624984951159 0x290e31484a30ac5 0x140450e4a45857a) (w 0x29260de8566948f 0x166a4e7c1bd139d 0x2401b4a4b8b6e 0x31c15d4a4d801a))))) (q (q (q (q (w 0x29461518339149f 0x89a529c5471095 0x159a374c12b0dd2 0xeb42534a55876a) (w 0x2fc25443ad8926 0x47c18d4a57892a 0x19a427b832f14b3 0x29041db86ac94b7)) (q (w 0x129a52ec4a9095e 0x13da48ec3b5123a 0x151c43d4a5f823e 0x24404a820094c3) (w 0x29961da84aa94c7 0x299e0f783e71499 0x7fa534c48f10a5 0x22b435581cf0032))) (q (q (w 0x31c05f86ad0d62 0x124c24a869683ff 0x29b650b87fa94d7 0xfe2466c54b1199) (w 0x30c0824a6f876a 0x29ce0db8a6a94e3 0x191a53ac52b0cd9 0x28f253bc4db0b02)) (q (w 0xbec4e74a7989a6 0x165e2cb8226939f 0x1d32484c9090e79 0x2c3914a7b8016) (w 0x29fe1d983fc94fb 0x1dd2540c5cb0c9d 0x92c18c47758b96 0xaf2541c33d0c9e)))) (q (q (q (w 0xce45024a858366 0x152422388a68673 0xa8c19c4a058a96 0x2a1e0ea89f68673) (w 0x1b5a544c1eb05b1 0x16c43084a8b8d66 0x33c1654a8d88ee 0x2a463608226951f)) (q (w 0xee2549c46b0869 0x22621dcc39f07fe 0x1be41e84a95899e 0x123c25c4a9794d6) (w 0x69e0d385969533 0x21da2cbca8b0321 0xd644484a8b8a8a 0x73c2b64a9b86ae))) (q (q (w 0x171c32741cf8aa2 0x226219ec33d0b8f 0xcc451b48998992 0xecc28084a6953b) (w 0xedc2e08a48953f 0x22be45786ac9543 0x2a8e01f80590e1d 0x2a96018802d0979)) (q (w 0x14fa553c3b307ed 0x6f45314aa98a1e 0x27c02f853e94c7 0x25430a4aab8136) (w 0x11944be4aad812e 0x1c2401f4aaf920e 0x2ace0de89ac9563 0x2992297c6c30a5d)))))))) (q (q (q (q (q (q (q (w 0xbdc49a46c3818a 0x2ade1468388956b 0x2ae60cf8249044d 0x19b2277c49109dd) (w 0xff43d94abb8a4e 0xd255ec0970122 0xaea55fc00b001a 0x862560c0b9054e)) (q (w 0x12f2561c1e9060a 0xb32562c4990782 0x223a563c2cb04ee 0x2b2e2328ac982f2) (w 0x23da566c18301e5 0xfd42af4acf84ee 0xfd62a285bf0c22 0xfa568c6af1595))) (q (q (w 0x1c242af8465087a 0x16fc55686110d72 0x19bc56781790a8a 0x19b423283f50062) (w 0x2b3e0188ad087eb 0xfd62a283f50ad5 0x2b462a582a50c5d 0x2292540c3491501)) (q (w 0x113403548a5836e 0x2b4e27b84fd02c6 0x1f0400580090edd 0x2b5e1b8832495ab) (w 0x158456cc62b0571 0xd1421f8aa295b7 0x2b76327864d068e 0xb2c563835f0d71)))) (q (q (q (w 0x9cc0d1822495bf 0xc9c12e832c95c3 0x2b96244854295c7 0x106a573c39f07e1) (w 0x3142554ae98912 0x3fe1c180fe95d7 0xe0e1e683cf1121 0x24ca576c5870839)) (q (w 0x6fc4b449338792 0x65c0c0867895df 0x2bce0c2837a95e3 0x229a57ac5bf0029) (w 0x31c57bc3b70762 0x16244c5872295f3 0x2bee00380050006 0x1a4a57ec5231225))) (q (q (w 0xfd43924aff876a 0x2c0e28388a69603 0x12aa3bdc2930ef5 0x2c0400a4b058c52) (w 0x1c944c087229603 0x14001857b0b12 0x9ec14f4b07800e 0x840128219043a)) (q (w 0xed43a24b0980c6 0x15242a588ac9617 0x2c3e0c5838a961b 0x1582588c18b0225) (w 0xf7c3aa4b13837a 0x2c5e244841c962b 0xaf24b4c1bd12d1 0x156c2554b19894a))))) (q (q (q (q (w 0x2c7624f862e9637 0xae258fc3610591 0x193a590c1bf067e 0xa343094b238676) (w 0x53c0a5896e964b 0x5240a3896e964f 0x25c2594cb270716 0x1852595c43d087e)) (q (w 0x12442544b2d851a 0x2cc617e8934965f 0x402599c32f0cd1 0x169c19641018082) (w 0x2cde09c84f6966b 0x2cd609c8b3509f9 0x19321cbc3970849 0x2bfc3a24b398a0e))) (q (q (w 0x136426a87490e4e 0x1c00280030996 0x2cf622385669677 0x1244255855b0c5d) (w 0x1224264841c967f 0x171a5a0c0270042 0x29409445c78692 0x2d16221864c9687)) (q (w 0x2d1e35380c50031 0x1aba4cec32f1339 0x16045804b498372 0x1c00280030b0e) (w 0xa8417289349603 0x18c43b283430e7e 0x2d2e0018005000e 0x2325a6c3431269)))) (q (q (q (w 0x24dc3b24b4f88d2 0x2d4e34b8aca96a3 0x13241df8a6f0e89 0xe3c07e84c1098e) (w 0x72c3b982130516 0xb2c16480cf01b2 0x3e41868021004a 0x1d4415e81bd0e76)) (q (w 0x1c00280031696 0x1cfc15080c505ca 0xd8434e876881fb 0x1cfc3a880fd06a6) (w 0x2d2e562869681fb 0xa8407e8b4d0ec9 0xc003800505ca 0x5fc07b40fd8e7e))) (q (q (w 0x840018119023a 0x184400a4b558046 0x1ca42c2841d0912 0x1ab401e8b2b07fa) (w 0x2fc34b88ad0d52 0x15642558755018e 0xc2ad85450a92 0x840038005002e)) (q (w 0x3f439a872d004e 0x6dc0df81f7091e 0x842c58b1696af 0x2d5c3174b17804e) (w 0x2d5e39f82a1091e 0x25c42b38a050ac5 0x281639a872d002e 0x161439281d711f1)))))) (q (q (q (q (q (w 0xc20a841d077e 0x9c0108007000a 0x85c13f829e96b3 0x72c0eb87550b0a) (w 0x11c459682290352 0x2c5c00a85ad16b2 0x1c0028003004a 0x1cfc15080630042)) (q (w 0x152c2b08b0b0a96 0x1ad435886eb0d36 0x2fc50283b70762 0xaf436e833f0682) (w 0x1cb400b8b570572 0x1cfc15082e50e6a 0x1c00280030e9a 0x1ce42588b550616))) (q (q (w 0xc9c38c41a981fa 0x60c165818706aa 0x1400180cf01ee 0x12c415082e5000e) (w 0x17ec11f42298e7e 0x196a185c283011a 0x29fa32dc2e506aa 0x12e253fc6af1656)) (q (w 0xf2585c52b078a 0xfdc1fc843f1692 0x5c1d483c112e2 0xf453f43c18e6a) (w 0xf0434b81b3036a 0x2fc39a872d002e 0x28120d9c2bb0572 0xecc25580bf056e)))) (q (q (q (w 0x5c0d9833f0d5e 0x293a0d9c48f0e6a 0x6d415c43c18682 0xea43588697067e) (w 0x117c06e83f70766 0x1ae41e284b9097a 0x5c0d986a70d56 0x1d1424787350e5a)) (q (w 0x1ce40d484d70782 0x1cfc17282a101fa 0x12e422f897c836b 0x1cb40da888f078a) (w 0x135c3a2848f0e6a 0x6d607e87390352 0xfde1af80df0595 0x6ca502c2a105ca))) (q (q (w 0x64436986d50d56 0x6d41ae89fb071e 0x135c3a283c1140a 0x1ce415082e50352) (w 0xcaa0d4c73f01fa 0x18c43b241b3847e 0x1aae0e882c8836b 0x24da36ac6310351)) (q (w 0x2c3c08a49fb8a06 0x8c0108229149f 0x1cfc1b0834305ca 0x1d941a880fd0e72) (w 0x136403180610daa 0xc07e87390352 0x14f2114c007000a 0x62c36ac93709fe))))) (q (q (q (q (w 0x136439f82e50716 0x1da434080fd0e72 0x29fe1a181a90452 0x29fc58bc3530cf1) (w 0x1c00280030eca 0x6a411487690d02 0x4620d4c1a90c62 0xb940118021151e)) (q (w 0x6a43b984cd0542 0x1ce40018007000a 0x1f22114c73f01fa 0x8408a84c50326) (w 0x1cde26687370046 0x41c0738b4f0a81 0x2c5c14482290e6e 0x1dcc266867d0cf2))) (q (q (w 0xc00380050352 0xdfa114c0fd0e72 0x133426047378512 0x140d4877314ff) (w 0x3f439c8003000e 0x2a3e15082e5151e 0x1cfc114876906c2 0xb2c0678a4e8453)) (q (w 0xb94011802106c2 0x1dcc266873f0542 0xd0c07e87390352 0x1400382290eca) (w 0x2a3c39f4a4f8006 0x64c0738114951f 0x2c5e26680230042 0xd5438c830b0649)))) (q (q (q (w 0x1c002800306a6 0x2c5c547873f00c6 0x6a43b980fd0e72 0x1da40018007000a) (w 0x1841148351149e 0x11942b540fd80c6 0x8a611c832c8353 0x1a42185c2e512c1)) (q (w 0x3f43a8473f8bca 0x293e05f80ac81fb 0x253e19f894f0571 0x28ca547c3730649) (w 0x140c3284a33867e 0x2d260c5853e962f 0x2c161da8b051259 0xff41fc845d08f5))) (q (q (w 0x2d5624a862e969f 0x13243a842ad855a 0x2d66137838896af 0x2d6e0d2819d0571) (w 0xc3a5acc27716b1 0x3f416c82e101d2 0x2d7e153862e96bb 0x29fa5b0c28503e9)) (q (w 0x186c33c4a7f81d2 0x2d9613e829e96c7 0x2d9e0b6816f0ce1 0x7a44f58b650425) (w 0x2dae24784bc96d3 0xd4c16b8b110719 0xe3607e80230042 0x2c4607484cd0985))))))) (q (q (q (q (q (q (w 0x94561c5831585 0x6d25b6c0fd0042 0x163400a8745136a 0x145b687250b12) (w 0x1caa5b6c0070006 0x23444d85b50bce 0x1ce431880e50eca 0xc00380fd05ee)) (q (w 0x2db40f28b09000a 0x1d8417182d905b6 0x1c8a5b7c0fd05f2 0xc0038b6f05ea) (w 0x13640cc4b6f800a 0xb5c08981190302 0x1cec39c8b6d0432 0x945b782f505ee))) (q (q (w 0x3f403080230042 0x8e17182f90ec2 0x1d2416bc48f1349 0x3f416d80cf01d2) (w 0x269629186708ec3 0x3f25b6c3650d75 0x227400a4b6f929a 0x2cec3238afb16e3)) (q (w 0x1a045b787430546 0x1400180070686 0x2274583875c95f7 0x1d4459d83b50c8e) (w 0x13545808646960f 0x140018b070e52 0x1d4457d8769000e 0x1a245b84afb8046)))) (q (q (q (w 0x14001800715f6 0x1400181b50ea2 0x945b441b5800e 0x2bee07e80630042) (w 0x84c580c1cb11ed 0x18c010802516ca 0x143078afb0e4a 0xb62031c0070006)) (q (w 0x2bec39280631602 0x1c002800301fa 0x17dc04640638c1e 0x72c16c836f06da) (w 0x285c0fe872b0e32 0x16440de82931566 0x3f430780630e46 0x1c0028003036a))) (q (q (w 0x28cc45740638046 0x152422384ab0782 0x2924314862b0a96 0x5c1da88d3123a) (w 0x24760de87350e5a 0xaf451980c503fd 0x6f439a872d002e 0x7fc128820095f7)) (q (w 0x1cb400b80c5168e 0xec41db81bd0e6a 0xcfc1a086b083ff 0x22b434d81ff0582) (w 0xec457d82a7054a 0x1c944ca88e1076e 0x6f448e87290afa 0x1c00280170006))))) (q (q (q (q (w 0x1ab2583c7350e5a 0x29042238b3b8782 0x5c25584af0c5a 0xfe25a3c7350e5a) (w 0x1aa4456803d0786 0x1cb400b86af0d5a 0x1a9c01e43f98e6a 0x111c1d683fd115a)) (q (w 0x31406383f90882 0x9540db8b47017e 0xed42a2855f11a6 0x162c2bf87450e4a) (w 0x18c3ae8b070e76 0x14001872d002e 0x232031c023000e 0x11b421a43ad81ca))) (q (q (w 0x2c1e29184ba87f3 0x12f447c80cf1229 0x12243a8491581fa 0x2da60138021082e) (w 0x7c41ee836f0119 0x33c3aa82db05ba 0x2da41df84bd122a 0x2da6247806301fa)) (q (w 0x7a439283c91229 0x1d1448e873b0432 0x3f4010848f16d2 0x1c01280630046) (w 0x1d825b4c0050006 0x31415b8739071a 0x234c0db81bf168e 0x1c941458545125a)))) (q (q (q (w 0x1cec10c81e9043a 0x8401283b5123a 0x14001802301fa 0x2321c6c063000e) (w 0x1d8607e836f06da 0xe343948b410ea1 0x140018b690ee6 0x245248ec063000e)) (q (w 0xf743a48725091e 0x120420b83bf07b6 0x1400180270042 0xe22240c063000e) (w 0x273c39d821d0516 0x8c010802506a6 0xcc403181b50e9a 0x1d0c0028003000e))) (q (q (w 0x7941d68738804b 0x285c15d873b018a 0x120401282db05b2 0x8c07e838d0e52) (w 0xc00383310546 0x6d648e8743000a 0xf7416d87610049 0x23ec25e8755019e)) (q (w 0x9624780fd077e 0x8420b8471145d 0x2c543b943ad804e 0xeb41df802511f6) (w 0x6d400a8b090e46 0x1c002800300c6 0x18e5ab8418804b 0x96012838d0e89)))))) (q (q (q (q (q (w 0xa9c0dac2a51159 0x158a1c6c72d002e 0x234a1d5c3ab0a92 0xeb60de897f0c56) (w 0x13da1eec497160d 0xa1c0fa4481827a 0x1d0e1fa801483eb 0x1ab23a2c0f105c1)) (q (w 0x11143a4c3b1071a 0x12fa48ac735002e 0x25fe2a2891d91e6 0xaf412b83411229) (w 0x6f44ca88e10582 0x7fc1c68afa960f 0xe3a0ffc4450762 0x7f20fdc10303f6))) (q (q (w 0x7fa147c28f0376 0x6f458388e111a6 0x1c8c2a280231626 0x7fe00380050006) (w 0x2bee06b852512f5 0x131a583c0cf05c1 0x6fc1604b0987d6 0x34c0804b15867e)) (q (w 0x1ab435788ad0d52 0x40639a872d002e 0x1ab4020818f0209 0xed41d8838d0d4e) (w 0x5c31684ab076e 0x142a1c6c0c50e6a 0xedc3518711167e 0x157a59fc735002e)))) (q (q (q (w 0x6dc52e8b3f168e 0x151439a872d002e 0x2c541c683c1169a 0x1c9c01181f7018a) (w 0x3f401281ff0606 0xaf40018007000a 0x1c9c0628b15071a 0xc0ff81f70606)) (q (w 0x8c07e8007000a 0x2d1c4ff41ff804a 0xf7c031472d8956 0x1ca408085850ee6) (w 0x1cb41db83b50762 0xe3415e83c1036e 0x8400380050006 0x8c39d80c5004e))) (q (q (w 0x1d22010c1ff0eaa 0x18b41a084ab076e 0x1cd400b82bd0582 0x8c01081bd002f) (w 0x3140118b15018a 0x9e0c180f48043 0x18e14985e30eb9 0x1d5455985f50e55)) (q (w 0x1ce4181872303fe 0x1407e80250042 0x1d72080c003000e 0x7fc3aa81010bd6) (w 0xa3e0e5828e8203 0xe36080866d0ed1 0x2d74063828f1229 0x158c1c685230ee6))))) (q (q (q (q (w 0xb0415c862b1626 0xc0c39181bd065e 0xc1c08087690046 0x3f401280210e72) (w 0xc00380050e0a 0x72c03181fc8203 0xc9c09f80e505c2 0x7fc3aa80610202)) (q (w 0x1d3401186dd0e32 0xc0c39181bd060e 0x3f401280210e72 0x1860018007000a) (w 0x4e40c481930ea1 0x6f436e871901ca 0xc1c3a683030e46 0x1c0018005004a))) (q (q (w 0x23407e80210e72 0x1d5403085f70bf2 0x17dc3b0406183fe 0x1c640ff875500c2) (w 0x6f4183874d0dba 0x8439c83030e46 0x1c00280fd004a 0x245431740618006)) (q (w 0x158c00b8a43018e 0x1d642a38b130b72 0xc0c39181bd00c2 0x8c01280210e72) (w 0x3f400380050006 0x1606283ac8007 0x1e0db82a50579 0xa8c3b889cd0e31)))) (q (q (q (w 0xc01b80350542 0x8658a86ac802f 0x12ea011c1d30ad9 0x2d4a012c4bd08ca) (w 0xec4452406184ee 0xd0c32b4063876e 0x3f61b28672811b 0x24fc33741018a5a)) (q (w 0x7fe22f8ac883fb 0x4f2147c2eb132d 0x55c194438d82aa 0xc458467382c6) (w 0x175600185d48e0b 0x22ca035c00300d5 0xc477472d8006 0x1ce60018a088e6b))) (q (q (w 0xe228cc0030a31 0xc3d040398006 0xde00180368e77 0xd2042c0030109) (w 0xc04040358006 0x20e00180828103 0x299a3a4c0031499 0xc55f47518006)) (q (w 0xe0018ad28eab 0xb223acc2910d75 0x26ea3aec2a105ca 0x2439347618542) (w 0x1c9e3d2800b001a 0x1a6a3b4c55915b1 0x159a156c2ad0556 0x206a3d0c01f003a))))))))) (q (q (q (q (q (q (q (q (w 0x1dc2452c82f13b6 0x1eb40058009001a 0x22ce157862e9163 0x115e22b816300d5) (w 0x9540d082a7114d 0xea425282c10576 0x23be2ac862e8753 0x16a248ac2710cdd)) (q (w 0x2d8416d493f8476 0x16b42cc4a0985ba 0x1e436f81da9487 0x106c573841c949b) (w 0x299e1528a8494bb 0x27c04d851b0a75 0x4ec27d451b8f82 0x2a16281864c89f7))) (q (q (w 0xcaa55fc5b50ac1 0x82416d4ac98276 0x53c15d420985c2 0x24d4062890095a7) (w 0x26c29d4b3f85fa 0x143c02d4b41813e 0x2d1e33687d880b7 0xe2c594828d0b2d)) (q (w 0x165e3b6808f0712 0x7f25abc41f09e9 0x1ec409d87010476 0x13dc27a84331362) (w 0x16c3ec8b4100ba 0x1ed424886c280bb 0x1ee426684c90f4a 0x26c29d8b470a46)))) (q (q (q (w 0x1ef402d87d9013e 0x1f403d807f00ba 0x1ee02d893c80bb 0x41203ec2930721) (w 0x1a5c0a486a90082 0x1c1d88063037a 0x3144a284ab0582 0x1ed426b87a501a6)) (q (w 0x123c3b6808f0e66 0x7f621984f480ff 0x22e203fc07f0181 0x2c6c4c7470186c2) (w 0xb0403f80628f63 0x2b040628b3f07e6 0x23c39987a509be 0xbe419784b10eda))) (q (q (w 0x26c02d809f0a76 0x1a143e8867d00ba 0x3845a5407f80f6 0x1af425586c9017e) (w 0xd841da8ad1111e 0x135c2cb87b506c6 0xcbc17c807f01f2 0x23c399848f00ba)) (q (w 0x1f34295852d0eda 0x1a1c5a3853b0fb2 0x27c34287d10cfa 0x1fe03d809b00b6) (w 0xed402e832f167d 0x13343d284c90f6a 0x27c29d807f0f72 0x1f4433e809b00b6))))) (q (q (q (q (w 0x184202dc07b0d0a 0x14241d4405d88be 0x2cfc49b889b0766 0x1db404787330686) (w 0x26c29d84c90f6a 0x1ee402d87d5013e 0x1ee3d2830100be 0x1ec3e884cb0a75)) (q (w 0x27c04d87b900be 0x269a03fc9b900f7 0x1f5403f87d90d06 0x16c4d9407f80b6) (w 0x2d9c1b2817a8753 0x19ba0bdc0d70a5a 0x29d4447859786c6 0x4b40bd876d011e))) (q (q (w 0x95c35186af0da2 0x194432688e7088a 0x12a405d80c3094e 0xea43e686830fb2) (w 0x16c3ea808f0e66 0x1fc03d848f0f4a 0xd8c1b2888e80ff 0x2ee337876d011e)) (q (w 0x2d343d240c38d5e 0x12ea096c05b0faa 0x1aba0bdc0d70a5a 0x142404787331502) (w 0x16c3ea807f0a0e 0x2cb205dc7d90176 0x23c385888f007e 0x271402043a98eda)))) (q (q (q (w 0x63425d810302f2 0x1abc35483a901ae 0x14ec26f83f30b8e 0x1ccc05d86830f9a) (w 0x12c404f809b011e 0x141c28484ff091e 0x1f543d2863500fe 0x41205dc07b00b6)) (q (w 0x1044858387018a 0xdaa082c3f30526 0xd0c1c482c30546 0x1abc37986a9020a) (w 0x14ec2e384df0d6a 0x29d43ec86830f9a 0x4b405d807500ee 0x27c04d808f0e66))) (q (q (w 0x141c28484ff0962 0x1f543d2863500fe 0x14c205dc07b00b6 0xd7c082c6a50e36) (w 0x23c1c4835d06c2 0xd7c1c5412d8eda 0x1c6c48b8531031a 0x1ccc096825100b2)) (q (w 0x16c3ea864f011e 0x4b606c802512ee 0xb3c0c681fb03b9 0x1b7c3578acf111e) (w 0x1ab456f82ab0d6a 0x636047876d0e66 0x1cc1ae866f0a61 0x18ac15683cd031a)))))) (q (q (q (q (q (w 0x1ab4358871b15be 0x94096834500b2 0x1eb406c8977097a 0x1db404787330176) (w 0x142403d848f0f4a 0x1f5403f85070a06 0x1ee3d2830100b6 0x16c3ea86891335)) (q (w 0x1f4402d87d51136 0xa84380407b80f6 0x1ec555407f85de 0x135c4e387b480f7) (w 0x2dc06781148177 0x2644d0896f097a 0x17c29d40998136 0x133402fc09f0136))) (q (q (w 0x1ec05d80d98f72 0x146c04c87c48177 0x123c4b883a70176 0x1ed204cc07b01b2) (w 0x27c29d84d7136a 0x1f3404d809909fe 0x16c3ea807b0d06 0x26ac29d40bb9556)) (q (w 0x26c04c84ff013e 0x1d6204cc0bb0f8a 0xecc253409b851a 0x2a04061409f8a0e) (w 0x1f5453a808f0e66 0x1ee404c87d900b6 0x23e03d805f099a 0x2661a385090ca1)))) (q (q (q (w 0x123c04c809f011d 0x133426b87b90f6a 0x16c3ea807b00be 0x125c291893a80b7) (w 0xd0c15082ba80bf 0x23e0a4838a80f7 0x263204fc3a307d5 0x170c35640bb8a8a)) (q (w 0x94412b83908187 0x2bb4573841a81b3 0x52607a8a08825b 0x1f020c6c39f0775) (w 0x27fc253405b80b6 0xb3e1508a0e83f7 0x76a177c5450abd 0x6742b04387916a))) (q (q (w 0x34445643a98a96 0x9c414a40d18d5a 0x2652138c38b0722 0xd544b143b38b7e) (w 0x146e47984148977 0xb62379c3430575 0xb944cb470186e2 0x1d22399c3430e37)) (q (w 0x16c47a47498016 0x200c0f488728eb3 0x206c31888188edb 0x9e05980268f4b) (w 0x2c004800d0e49 0x2cc56647ad80b6 0x27e235809e8f6b 0x2b2a0d3c24b034d))))) (q (q (q (q (w 0x25c0ff424b8062 0x1ee617a8a3283ff 0x28fa3e0c5471485 0xc045a647c58ea6) (w 0x1f460178a388f9b 0x18a1c1c0310705 0xbd451b4063803a 0xab631582ac8fab)) (q (w 0x180e301808b0c09 0x1e32302c5b915dd 0x16c3a4478d8b2a 0x1f6607884c08e93) (w 0x1f2245ac2870e91 0x130425f88f3830e 0x1a0433c805b0996 0x106c22783ba91eb))) (q (q (w 0x243b244198832 0x24ee02d800b001a 0x19e249ec2a10c5d 0x285c40249638d02) (w 0x243c42049779196 0x1fba4bbc54512ee 0x275c17289771172 0x6041ba87a5105e)) (q (w 0x214431a8379030e 0x25de1a9863111ea 0x210426a858d0825 0x157c40283a7076a) (w 0x21f444185ad132a 0x24ec2fd85f108d2 0x258c14489770f92 0x16c31888750a8a)))) (q (q (q (w 0x26361ed84be92ef 0x1d824cbc2890c0d 0x79416c4761891e 0x55c229851e9337) (w 0x268649584fd09ea 0x112623384490919 0x22a24d3c2350649 0x21aa4d5c493036e)) (q (w 0x219a4bbc63112ee 0x13d427f897711fe 0x271628188549367 0x1d5602d80090ea9) (w 0x27fe4bb89c5126d 0x282602d88f30cf1 0xc94519c0b30279 0x1a4226835109ee))) (q (q (w 0x17f4141843500ce 0x16fc4154a398eaa 0x290e32688e7147f 0x13dc2d384ff065a) (w 0x28e404381830c0e 0xe8c23589770cee 0x130450489ff1366 0x147a4d9c631097e)) (q (w 0x55c09e49ff80ca 0x1fca51cc4fd09ea 0xecc4134aab837a 0x10d2565c82b0fe6) (w 0x13542094acd889a 0x98c1924ae78b0e 0x2cb626584be95df 0x14e25a0c4cf013d))))))) (q (q (q (q (q (q (w 0x282a5a3c63d0c6e 0x8440224a0b8612 0x4b6096821180b6 0x2025a5c1870169) (w 0x123c4ab4b4d81da 0x2d8610f826896bb 0x2d0a5b3c58b0c4d 0x5ce27884eb02e6)) (q (w 0x1ab45ac81a31521 0xc6422381450b5e 0x2c8c19e89f70636 0x13c619b82a911ce) (w 0x195a23bc477154d 0x289a32bc347011e 0x61427b49f78552 0x2a9e099832a9523))) (q (q (w 0x3d2519c1831465 0x21c04583e90022 0x2da607782e09687 0x2b246cc58511b1) (w 0x1abc34b80bd0242 0x2f609784f6815b 0x16c216806b0a22 0x2dbe28884f68243)) (q (w 0xd545b8c2f11351 0x24006871896e7 0x8f238cc05b0016 0xc9211ec5a90506) (w 0x28ca5bac3730506 0x131c27a8b7782ae 0x2dee2368b7989fa 0x16c16e88f30af1)))) (q (q (q (w 0x16c0068a7c91e7 0x1cb421684f894fb 0xd341a5832100d6 0x10ac27a4b7d80b6) (w 0x2dfe02d806b0e5a 0x12fc26384d101e5 0xdd43e484be9703 0x122a5c1c05b0cf2)) (q (w 0x114629e854108a2 0x2212278c2f109e1 0x16d44ef4b8586c2 0x1abc15287b8970f) (w 0x3453d47b98d2e 0x1a0c33c4a7b80b6 0x2e2e17b8ac09713 0x2afa5c6c3031469))) (q (q (w 0x95c15c4abf8a8e 0x1ac25c7c1bf11a2 0xaf42b1814b088a 0x4cc035414b8572) (w 0x16c19283270466 0x1c1602d87049723 0x1aa2eac05b0ba9 0x16c3e4406b80b6)) (q (w 0x11e02d80468f93 0x11e2022c05b0089 0x16c396447980b6 0x1cd602d87348e5b) (w 0x146239cc05b0e71 0x16c4f3451980b6 0x3602d800c93cf 0x2a004c05b0011))))) (q (q (q (q (w 0x16c3a8400b80b6 0xe02d80028ea3 0x2202dc05b08ad 0x2c7a22bc5e70bd2) (w 0x73617682ab039a 0x1aa155c3611019 0xc62176c34d0696 0x8dc0054b1f86b6)) (q (w 0x2e5619b89fc9727 0x15e2278c35509e1 0x16b44254a299452 0xc0417887da972f) (w 0x281e1a58a069733 0x13d4099842d00d5 0x18043aa4b9b89ee 0x97c14f4b9d8bfe))) (q (q (w 0x297a5cfc21b0432 0x297e473831b09fe 0x1dca5d0c6910cf1 0x1dce00680090016) (w 0x2a5d1c15b032d 0x2401c4ba58bfe 0x8f25d3c3e507ce 0x15dc263423d8866)) (q (w 0x3bc2634ba981e2 0x29c60c78a709757 0x2eb6004800d0e5d 0xe2a5d7c8b50af1) (w 0x3c45ce4bb18686 0x2ece1f28038973b 0xb825dac0e505bd 0x32075c37901d6)))) (q (q (q (w 0x1f225dbc37706f2 0x1334262867906f2 0x4e43d64bb981d2 0x1c8c54e80149777) (w 0xde438c8ba50012 0xbe41a9837106ee 0x1c8e2ff8679176e 0x2e744f48bb3098d)) (q (w 0x15dc5b44a9d8cee 0xde45d34ba59756 0x3c5d58ba506ee 0x2a742f58722974b) (w 0x16bc4ba4723974a 0xbfe17f8a36953b 0x1d52091c1231445 0x12fc26083e701ce))) (q (q (w 0x248624489209447 0x25c425384911089 0x179c2f48754946f 0x12bc4d584a6974b) (w 0xed44ad88d314ae 0x2eae0058bac9357 0x2eb643a850310ad 0x2ef60c180b301ed)) (q (w 0x1aa449c8930591 0x255443e4bbf869a 0x1e1444d4bc19106 0x2f1623684f49787) (w 0x13d245bc2a1116d 0x25544254bc79256 0x151c2b14bc9909a 0x21e44b488009797)))))) (q (q (q (q (q (w 0x2f3e5598804979b 0x20125e8c88310fa 0x158a5e9c8751302 0x1a0c29c4bd58362) (w 0x1e463c8888a97af 0x158c3c681bd0ffd 0xffc25f4bd993a6 0x123c41043ff8816)) (q (w 0x2f76247884c97b7 0x46408d81590195 0x2416151890482b3 0x2f7e5e087850abd) (w 0x2a5f0c3f51055 0x2f525f1c37906ee 0x2cc43ee4bd593a6 0x25544424be5905a))) (q (q (w 0x16b44414be790fe 0x2a5f4c78510fa 0x6ba5f5c37306ea 0xa161428bed846a) (w 0x21f443a891110a1 0x1e544ca4bef9082 0xef25f8c80710ee 0x2202204c409089e)) (q (w 0x252c420444f87ea 0x193a4a5c87d1106 0x254c4414bf38f0a 0x274c5ef495390fa) (w 0x2fd62478a2a97bf 0x21d440d88510552 0x28ca5fbc82f10fa 0xb9440c4bf982aa)))) (q (q (q (w 0x2f0c4354bfb85f2 0x2ff600480149787 0x1f52002c2f50009 0x16d44b44bff8686) (w 0x300605980f492d3 0x21da601c3e10071 0x30164298843135e 0x472603c08b06f5)) (q (w 0x2fd2169c11505a6 0xa8c4c34bf58546 0x20bc4d8888a930f 0x20b44d888889813) (w 0x12fc26987b49817 0x113c4394c0d898e 0xaea227c889110e 0x2b52607c8310546))) (q (q (w 0x61409e4c11801a 0x19344a94c1382ae 0x304c27e495397d2 0x25c44284c138022) (w 0x24ac60988c0982b 0x2fa43264c13978e 0x61422584fc982f 0x1ddc402444b8112)) (q (w 0x3066417881b10ea 0x306e2628a3309f9 0x206c43a8a871009 0x2d40404a87905e) (w 0x209260ec187030a 0x2a744404c1f94da 0x6bc0414c219006 0x30965ed84a69847))))) (q (q (q (q (w 0x14440354c2794da 0x20542d788169853 0x30b60c387549857 0x182a617c32309f9) (w 0x8cc618c5a90862 0x23045e34c338512 0x30de16787ee986b 0x222a61cc7c9097d)) (q (w 0x324cfc885133e 0x30ee1b983750be2 0x22ac5ea861f04d1 0x1444191832100d6) (w 0xe841d389a109fa 0xef42be8c13186a 0x9a2191cbc708a6 0x2f56140827d17aa))) (q (q (w 0x32c169830f0291 0x4c008836f0332 0x30ec5ea84bf06fe 0xe7c1d3844b0696) (w 0x15f4206840b186a 0x143c22983bd0b16 0x304c5e3872d0a2a 0x8cc2d440cb8646)) (q (w 0xc8c39680cb0293 0x30d41d08c13178e 0x6664e989528197 0x12fc169c9711791) (w 0xe7c27f83a70647 0xef420580cb186a 0x16a2065cbc708a6 0x21aa206c3a1185e)))) (q (q (q (w 0x32a225cbe90c9a 0x32e6098c35081a 0x6620d9c36d0365 0xef42c385810c62) (w 0x2f1c22984ff074e 0x304c61a840d0196 0x194449c89e08197 0x1d243aa82e08333)) (q (w 0xbcc1aa8a86881b 0x20bc44388051036 0x2a1e004813c92a7 0x1d525e4c35b1051) (w 0xb6c16c803503d6 0x304e2f1859297ab 0x22c2098c13109ed 0xcec18e4c2f8176))) (q (q (w 0x30f61b088089877 0x300261fc17d032d 0x79416c82e10606 0x31061ad88249803) (w 0x202206cc010819 0x21c3054c43826e 0x311e0e081ae988b 0x8b404181df035d)) (q (w 0x2c3a18baa83bf 0x267a3a1c93b0f5a 0x243a1499f9516 0x28fe51f889a8e87) (w 0xd2545c2830b51 0xaa440c40af815e 0x12ac0a684a69893 0x31361aa88169897)))))))) (q (q (q (q (q (q (q (w 0xc7418d8275044d 0xc361868212844f 0xc7645a8c230c15 0x1312611c8a11889) (w 0xc725fcc4f717f2 0x26c44124b939726 0x313e0c184f8988b 0x20c2628c35b104d)) (q (w 0x26c44154a219442 0x31561ad881e98a7 0x27842d788e71055 0x1ff262bc6510c9a) (w 0x228430547fd942e 0xecc4034c599516 0x316e0f882d88767 0x20c04280810e85))) (q (q (w 0x317e62780f498bb 0xe2a545ca8b0c15 0x2a630c81506c2 0x4e427c4bed97da) (w 0x31961b0881898c7 0x1fdc4258a311019 0x165c35d4c679092 0x2c0f58bec98d3)) (q (w 0x2496492800a98d7 0x1ffa636c23b0659 0x27f203ec87900fa 0x31c64388c6f8686) (w 0x205a639c3611025 0x2143044c75970a 0x6f44024c778106 0x2fb40f6800a98f3)))) (q (q (q (w 0x31ee1978bf283db 0x304e2be857f1825 0x219263ec3611029 0x8ac1924c7f8b6a) (w 0x320e1a1898a9903 0x21f2642c283047d 0x29243ff4c878a8e 0x2fa444d4c898f12)) (q (w 0x32364ba88049917 0x309a62fc30718bd 0x21aa647c4ff074e 0x1ddc4054c918332) (w 0x324e40f87f51072 0x1caa64ac5810779 0xf2441d4c97925e 0x12fa2b8c79d0ae2))) (q (q (w 0x326e33c8c998a66 0x309660a88e71849 0x12fa64ec35b1441 0x114c1de840b0772) (w 0x2f6460a4c9f978e 0x1ac0a484ff074e 0x327c49589a10a22 0x2f1c22983bd0b16)) (q (w 0x24ac1d3814917be 0x114c4d0851100d6 0x306c6124bdf978e 0xee427f83a717be) (w 0x144449583bd0816 0x2f7e5e384531342 0x6744b88a97094d 0x23dc471856b005e))))) (q (q (q (q (w 0x116c4e988630ac6 0xe9c192822b001a 0xef41f984ff0196 0x5241a5850f0726) (w 0x2f7c27e81390e5a 0x24ac5e384530776 0xe9c2c58c268727 0xef42058c1b09fe)) (q (w 0x14541c9850f0772 0x24ac5e3845317be 0x2a5c54582d2952f 0xe4c60d813d0112) (w 0x102c1dc84ff074e 0x13f428a8011077a 0x2f1c22983bb17be 0x25c442443939256))) (q (q (w 0xe4c32c8678952f 0xe4e5e38bdf0196 0x26f625f84cd1379 0x14440358149182d) (w 0x15f425f89a1182a 0xe9c49583bd0816 0x114c1dc839309fe 0x15f41694bdf978e)) (q (w 0x131c27f83a7077a 0xe8427e81571466 0x1502612c4530772 0xef44d0840b0d16) (w 0x5f46128c130812 0xe8427e8157027a 0x114c5ef8c350022 0xc8a0abc393178e)))) (q (q (q (w 0xef40a4840b0afa 0x13fc1d383b91256 0x55c396839308a6 0x131c6474323978e) (w 0x14541d084fd1466 0x143c1918c35073e 0x55c22983bd0b0a 0x13f20abc393178e)) (q (w 0xb4a191c00d0272 0x17d45b183bd07fe 0x13fc06583a702ae 0x32541c98bc708a6) (w 0x32e5e384530726 0x8ac01c83e10645 0x55e27e813b045e 0xd42179c2f3116d))) (q (q (w 0x1a44ff43a184c6 0xf86217800c8773 0xffe00687551611 0x131a204c5e9166a) (w 0x1474204440b813e 0x143461444098bce 0x22de14489f8885f 0x14f24fcc00914f5)) (q (w 0xc9a207c53f081e 0x147a4ffcae30006 0x10bc0b18b09889a 0x22ec571832709fa) (w 0x13fc5ab4b358276 0x4cc215806a978f 0xe925efc4f709ea 0xa1c3054c1387ae)))))) (q (q (q (q (q (w 0x24fc11d81af0862 0xe942378a8a984b 0xdb40054c278866 0xbcc53e4c2986de) (w 0xbce45887ad14f6 0x28b253dcc651111 0xe6c2a684250f86 0x1f421cdc59f0b36)) (q (w 0xa8c18c459f82f2 0x6b40fa4a2d8676 0x2e4c2188a38835b 0x2e4e07780f1006a) (w 0x101626384050981 0x7ac6184b939726 0x15aa0d6c1f5035a 0x107c2cc41f58a9e))) (q (q (w 0x21e261ac4f51863 0xe2632c8710f3a 0x2502647c0ef07ae 0x22fa4a0c93909fe) (w 0x1b8c1ca8ae1084a 0x92c2b185b70db2 0x11940bc852e992b 0x2c4c0de8c94993f)) (q (w 0x9dc2328a6306b6 0x1c0ed4c958c0a 0x256c35686df018e 0x1e9c35c807906c2) (w 0x11940178605192a 0x138c471827702f2 0x19b44cc82f913a6 0x14e264ac79d0cde)))) (q (q (q (w 0x65a650c4890992 0x32960be8ca382a2 0x14fc4ff8ca789ae 0x143c34384890a72) (w 0x209c337835310c6 0x18cc2c98c950ffa 0x1f445358b5e992b 0x19bc23281790496)) (q (w 0x73c2b5856d0cda 0x6f42b183b10046 0x1d5c43787ff0fa3 0x274c64a87c70f1e) (w 0x12cc1cc83d096bf 0x53c567439988ca 0x165c33782530886 0x1e3449c89591332))) (q (q (w 0x69431744b3957e 0x1b7c37d81db0732 0xd8c0bc80790d7a 0x2664337891708ca) (w 0x118c1cb4c9591ee 0x32ae09984f69953 0x32b61db850712e1 0x32be1db85c90abd)) (q (w 0x1abc2848b270ca1 0x1312658c52d111e 0x2645b644c5819e 0xe9c4c8839296db) (w 0x264621684588727 0x56c26b8c3f09ed 0x1224334840f0a72 0x30fe2e7850f0d0e))))) (q (q (q (q (w 0x14ba659c72d1735 0xbec5314cb59962 0xbc2328cb494c7 0x238c0bc88f70ad6) (w 0x19bc2a28caf0b2e 0xc4017856e996b 0x238c53187d0996f 0xbba65cc545196e)) (q (w 0x19425a2c5c9168a 0x1162047c347011e 0x17462e8842d0a1a 0x305465dc4470abd) (w 0x74c47b4cbd876e 0x193427f8b9a83a7 0x13040788ba4997f 0x2a0465a4cc18992))) (q (q (w 0x20143d384e3196b 0x141c54b4cb99972 0x165c6584a97876e 0x1f0c424852b152e) (w 0x2a5e54087530f16 0x3304658cc730cdd 0x32e443a8863152e 0x1f4254bcb5f0b26)) (q (w 0x1efc2a28cb711c6 0x281c65947d1987e 0x30fc3e887fa9973 0xd4c65c8c508fa3) (w 0x22dc5dd832a9973 0x32cc119834b0bce 0x30fc3e888629777 0x19b45af8593152e)))) (q (q (q (w 0x2a5e06281908fa3 0x2d7e5c88a07177d 0x29f25dfc45d0ad5 0x2541c74a7d8012) (w 0x1e644124c3f8126 0x304e2198c129987 0x27e2662c9b11059 0xb62663c36f06da)) (q (w 0x1c6c40c4cc98396 0x33361b18b6c9997 0x32bc3ba8ccf8cde 0x332c660884f0a56) (w 0x1f3c3cb875f0686 0x200c0de88870a8a 0xa9c4544ccb90d2 0x164c665866c99a3))) (q (q (w 0x21ea665c7d110e6 0x1f4466588871282 0x13dc09c81969283 0x19a429c815b09ae) (w 0x143c34384890a7e 0x25042c988691997 0x334e3e88cc50fa2 0x20b266ac42f1735)) (q (w 0x32ac6624cd79646 0x176c39687350fa2 0x1d923e8c94119a6 0x17423b2c6f5196a) (w 0x234c39445d1890e 0x9a456481b10382 0xff24c1c9831283 0x1ab4669c03d0882))))))) (q (q (q (q (q (q (w 0x7ec1e08b310d4e 0x129c197862d1482 0xed44a082f9036e 0x1e6c3e9884111a6) (w 0x260c12281f70ec6 0x336611988ab09fe 0x336e0e08b01035d 0x22ac66c88bb0eca)) (q (w 0x151427182330536 0x33663e8858b19aa 0x13fc25386291305 0x32c24c1c2331156) (w 0x22ec3928c4703c2 0x8cc14d88ab1306 0x335441c8875076a 0x260e3e8858b19b2))) (q (q (w 0x218c1198cdb0edd 0x32c61dc81fd1176 0xc8a66cc42d0b51 0x336e21985e70bd2) (w 0x58e09981630655 0x58e0b18cd90a3d 0x2d2e59a8b4b0011 0x13fc27e843116a2)) (q (w 0x1dba5a8c1610266 0x147c21684fd0276 0x58c11d823916a2 0x260c6588b9b19b6) (w 0x10b449f41638fa2 0x21d44ef8840927f 0x260c2d58cbe9307 0x162c0b185ab0ba6)))) (q (q (q (w 0xf41fe41638fa2 0x17340628cd296a3 0x7ec38f86a7095e 0x1254249869b1482) (w 0xed446984a7036e 0x1e6c43a88410a8a 0x13fc4e084938ec6 0x1f442c581f70c1e)) (q (w 0x32d238fc2450b2a 0x115a4e0c7250dea 0x314222bc4f7026e 0x311c0e5866f11ee) (w 0x138c22b89c10462 0x8c4134445783fa 0x1d9439249c18382 0x58c22b87d08ecb))) (q (q (w 0x26c441744578e3e 0x137a22bc16308ae 0x4c11e471f832a 0x179c2f4800a847b) (w 0x138c3b280bd1963 0x1744217806b0262 0x32d205ec23d0196 0x2f427188630f7e)) (q (w 0x173205ec16308ae 0x18bc52084470e3a 0x95415181b70926 0x20bc2a288d31306) (w 0x1d8c3cd88751082 0x162c0fb860f017a 0x2f60b185950fa2 0x14fc098c15109ed))))) (q (q (q (q (w 0x218a11ec42f02c7 0x8f611e883713be 0x8f222bc3371049 0x188c2d587d10b16) (w 0x2f439c85d30c4a 0xed415b84ae817b 0x24e4328883b11a6 0x1c2c01e8b4e847b)) (q (w 0x142459f86af0d52 0x1f1c3ab883b076a 0x124e2da85c90c96 0x327a2e6c2b31639) (w 0x29ac62545d184ee 0x9dc0ce8acf0496 0x1ecc25988388c47 0x12ce2da87a1125a))) (q (q (w 0x20ec4968a810925 0x188a11ec23d0966 0x234c1da895b0b72 0x260c3ce89990cde) (w 0x1f4c43a887d1082 0x183c11e87630f36 0x274c3e8858b03ee 0x9242b040bd817a)) (q (w 0x76c1b38ae10b72 0x1b8c46f85a10346 0xf0c0bc86bd0db2 0x19bc13b84650496) (w 0x2b8a11ec79d1332 0x187409c853f0302 0x21a43a68cb10c36 0x92666d84ff1176)))) (q (q (q (w 0x12bc25380c712b9 0x3354124893686cf 0x331405e888710d2 0xed43c64249817a) (w 0x92443d88870927 0x1f442c580bd107e 0x314433840bd8cda 0x12ce15a84aa8493)) (q (w 0x6dc3568a410c5e 0xf241fd46238132 0xf2604b80910f6e 0xfee27a809f097d) (w 0x172c2b082530c9d 0x131c2048a3284a7 0x7f427b83eb02aa 0x143c34388a10cd2))) (q (q (w 0x8cc4a044098b9e 0x336c659834b0536 0x1efc297464b8b9e 0x23dc0bc827708ca) (w 0x138c204866f0ad6 0x19c62a28cb70962 0x1026338840910c5 0x17a429f817d150d)) (q (w 0x192c27b81550c3a 0x143c34386690bce 0x211a338c5cf0b16 0x209238ec837135e) (w 0xa8c41047398546 0x19c42c5871c8ecb 0x32e433747a18a8a 0x10262c584090f42)))))) (q (q (q (q (q (w 0x1e8619882f90711 0x102605e84090fa1 0x24e63178a730ac5 0x19c466185450c95) (w 0x922325c58b0a8a 0x2f43e8864b1776 0xbb433442498812 0x192e3548b508813)) (q (w 0xed455e823d10c9 0x250641b86a9996e 0x1d4c41c89ab10dd 0x19b24c1c7c30f16) (w 0x16824a0c9831282 0x138c4a0498395c2 0x1cb4287824503ee 0x32524a0c9d309fe))) (q (q (w 0x29ce41d87b30efa 0x31841e48cb70479 0x424266820917f6 0x14fc29c818b032e) (w 0xcbc1768321090e 0x1cd427b86690272 0x29cc27186871956 0x2af21e4c1f70b16)) (q (w 0x1aa211ec23d076a 0x7dc2718a730792 0x9244a089d30b16 0x19b405e87d10b16) (w 0x10a449287248793 0xbb427a8bdf0272 0x1a1c334834b0006 0x24b42d588631176)))) (q (q (q (w 0xf2441c88d30362 0x2f4124894113a6 0x19ba1e4c7d10b16 0x162c1e486a998aa) (w 0x92c2b547258fa2 0xa8c52d893906d2 0x1d5c3c787c70d0e 0x19b42d5882910ca)) (q (w 0x25044e983b5125a 0xf243e8858b017a 0x19b205ec7250492 0x2f42718cb7047a) (w 0x162c4e981f70e4a 0x19ba05ec2490fa2 0xf2405e823d98a2 0x926522862e817b))) (q (q (w 0xc9a0b1c50f02c5 0x2a9c09983698502 0x18940b187348793 0xcaa0b1c50f0cd2) (w 0x179c2f48bab0272 0x2b22312c42f0466 0x32c45d5872f0472 0x13f40b08b088e4b)) (q (w 0x61c11d872f016a 0x1f4609c83270656 0x1c9439784311205 0x189466d87d11962) (w 0x222c3ca864c8c4b 0x239c31288308e4b 0x189644584ff0e4a 0x27bc19581851961))))) (q (q (q (q (w 0x22ec0fe872f0476 0x684112859a8fa3 0x1e4424f8a2b0ac2 0x222c43f87950a8a) (w 0x162c4968842893f 0x127a3c8c88b0f2a 0x1e442a288070046 0x1f5c28386ad0d82)) (q (w 0x222c18885450ece 0x53c1a288770e4a 0x1c9444587950c9e 0x14fc4364023817a) (w 0x18943e88022893f 0xf341ce4023817a 0xabc21388ad0762 0x29a44b688db0562))) (q (q (w 0x1ddc40e8cc110a6 0x1d9c271858b100e 0x189637f85450f3e 0x210c1da862311a5) (w 0x264356886d0c4a 0x15143cf87670fae 0x1e5419b895910ee 0x20c459185cb0b92)) (q (w 0x8c2e4c0bd1116 0x188e4ce888a8047 0x18741968181093d 0x8ec65881390c36) (w 0x21fc0fe88bb0e5e 0x188c445832f12b2 0x8e05e80230b92 0x2f4436868702c5)))) (q (q (q (w 0x6c449241638046 0x210c09c842911a6 0x121c665800308b2 0x22ec39782ed0bb2) (w 0xd341a58b7f0e5a 0x1764065854510da 0x8c05e887705da 0x12844d5400382c6)) (q (w 0x1d9c3eb887f0c5e 0xd3641882a30f3e 0x210c1a6867110d9 0xaec4038b8f0b16) (w 0x222417c82a3139e 0x58c0018831065e 0x2f443b85450046 0x29044af88ac8007))) (q (q (w 0x214205ec6ad0047 0x14e20b1c84d07ea 0x24721a6c50d090a 0x17262a2849f8992) (w 0x2832311c9b10fb9 0x189626485390802 0x23dc33785d10cd9 0x32dc49b87d311f6)) (q (w 0x1746258854509c6 0x18bc3e982a519a1 0x25bc65b8545126e 0x25c400f83b70762) (w 0x9142e88163091e 0x17462a284ff085e 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def yy_delta0 : List (Nat × Nat) := [(0,0x332042011004800c004),(1,0x1fc0f807883a41cc0db),(2,4899282969),(3,3758383124),(4,0x6702b813c093),(5,0x6702b814609e),(6,0x67030c15c09e),(10,0xf00610288124070),(11,0xff0610288124033),(12,0x840120030009),(16,0x61009803800e0050020004),(17,0x6140c404201d808800c004),(18,47834259382294),(19,0x6b026c130097),(20,0x610288124007),(25,0x610288124089),(26,0x61028812e092),(27,0x61029c144092),(28,0x638308144092),(30,0x8400a0030009),(31,0x1500288138098048),(32,0x840120050009),(34,11275534473),(35,13423018121),(36,13423149193),(44,0x33204c0160070020004),(45,0x76837417a0ac),(46,62129655504975),(47,0x7f033816c0ae049),(48,0xbe04702100fc04e022009004000c004),(49,0x8a02500e0048020006),(53,13691617436),(60,0x32a04e0170078020006),(61,68723235282964),(62,0x3c01d40a803500f0070020),(63,69824827285529),(64,0x61028813e092),(65,0x6102bc144092),(66,0x678308144092),(70,8389492828),(71,68723637944349),(76,1024029),(77,0x71027013006201e00e004000c004),(78,16107577515),(79,0x73032c1900c7),(86,0xc4814809804201d80c805802200b004000c004),(87,0x61028812e095),(88,1269909),(93,6912663593),(94,0xc404c02100ec05802200e004000c004),(96,1946361878),(97,0x6100e206d0260070020004),(101,0x7603a41b60c5),(102,10470228117),(104,0x130084037016008803801900b804000c004),(108,59927142178848),(112,0x22c03600f006002e012),(113,0x22c05600f006002e012),(117,0xff05b829813e093),(121,0xb604f026012e092),(122,0xd604f026012e092),(123,0xd605b027812e092),(126,8523595807),(127,0x7e03d01c006402c014),(128,8523538463),(130,0x3f017c0b404e0170078020006),(133,14428987415),(144,0x1d60e106d832c15809f),(145,0xb604c02100ec05802200d804000c004),(150,0x7c83c41d00e606c03581a00ce06482e4162098),(152,0x6e036c14209d),(164,0xec07583281760ad),(165,0x18c03681880700320160090020004),(171,0x36c1ae0ca06382ec15a0ab),(172,0x1b00b804c8258124088),(177,0x1f80f006b01fc0ce056),(185,0x8d01700b605202500e8038015),(189,0x7f02b814803e019),(198,13691838661),(200,0x1200108078038018),(203,88521290514584),(204,0x7502e80fa05c),(211,0x12a036818c05c02b),(212,56631426277455),(213,11476992165),(214,0xfe07803b01d60e606d82dc1500a7),(217,0x7502fc1780bb05b82b014409a),(218,0x30a042019804800c004),(225,0x1b40b604c01680ae017),(226,11275640994),(227,11544076450),(228,11544101029),(230,69822679687203),(231,6912548899),(233,6912598057),(237,0x24c03601700a004e022),(238,0x24c06601700a004e022),(239,0x3ac1840af05682a4148092),(246,0x1ce0ce05d829014609e),(249,0xb605702a014e0a2),(250,6912786499),(253,7248511044),(254,0x7583701b60c3),(255,0x31005f02880fc05c006),(260,0xe905f02dc152096),(264,0x5c82c4130089),(275,0x9501a807803b01900b004401a),(276,0xeb05f02ec15e09a),(286,0x7302e80fe066),(292,53879828267044),(293,0x31005f02380fc05c010),(297,8389410861),(301,0xeb06d83181880c3),(312,0x4c00e003c01c00b0050020),(316,1400997),(322,0xbf05d82bc1480a3),(327,66524480462884),(330,0x26007001880b8058028),(334,97318457409704),(335,0x7802c415c0ac),(341,0xd605b01fc0ac03f),(342,0x31a04201b80cc00c004),(359,47832917008409),(361,0xf007503580b8044),(363,56630687899670),(374,0x7e833017a0bb),(375,7248601156),(377,0xf8073033816c0ae054027812403e),(383,0x7903880f8078029),(389,32439284416534),(390,0x7c02d81600a90530290130088),(398,0xfe078039819c0c2055029013c092),(401,0x1b60ce065030c1760ae),(412,51131250573341),(414,68727060521005),(422,0x2000e106d836019a0c9),(435,0x2e013008802c011004000c004),(436,0xbc05d82bc15609a),(449,0x6702b811c05c02200f0048020004),(451,0x4201b00b8050027011004800c004),(454,0xbd05d0278136092),(457,0xe9073036c18a062),(459,0x29405a0270130096045),(460,0x14602f814c090047),(461,0x1cc06c035816809c04c01600a8038004),(464,0x7e02f414a09c),(468,7248076835),(469,4899495972),(470,40135932846100),(473,0x1fc0a803f01f40e2067),(476,0x7e03801ba0ad),(477,13691822274),(478,13691846853),(480,3758506013),(484,0xdb05e02ec15e09d),(488,0x28c056027012008e042),(489,0x28c066027012008e042),(490,0x28c06602b0138090047),(494,69825095983126),(496,0xdb065830c15c09e),(500,0xd6067032018e0c2),(501,0xe6067032018e0c2),(502,0xe606b032018e0c2),(503,0xe606b03381900c7),(504,0xe606b033818e0c2),(506,69827377897575),(507,0x5701c00dc06401f),(508,0x7503301960c2),(509,0x1cc0dc06d83601ae0c8),(511,0x1cc0d7067032015c09e),(514,0x74835c192096),(516,0x2000fd07603701980bb),(517,0xe606b832c190096),(518,0x35819c0be05b82a413c09b),(519,0x2000e907083701920a0),(524,0x1d00d80648318184088),(535,0x7083741b60ac),(548,0x7803801a20cb),(549,0xfc07803a81c005c),(551,0x1fc0fc07c03c01cc078),(552,0x4001e00e106c03381900a0),(555,0x7002e80fa03d),(571,62127574949958),(572,0x7f839c18e09e),(573,0x150038014409c04c),(576,0x1b80db05d0278138092),(581,0xf006883381980c8),(582,0xf0070034419c0cc),(585,0x7301f40d6049),(590,53882177216562),(591,0xe106b83240ce062),(601,45084540559397),(605,32439351566358),(610,0x6c035c18c017),(631,51683221266458),(632,0x1f40f207101d80dc020004),(637,0xdc06d8328176093),(652,0x7e83841ba0ac),(653,0x3601a00c906202200ce062),(654,1564799),(663,0x2f81680ac04e0170078020006),(696,0xea064019c0ae026),(715,1040431),(719,0xce05f027010807e0290138048020004),(720,0x5280d606202d013808402a),(722,0x1da0eb06e036c15609a),(739,8389533741),(740,0x70835c192067),(742,0x6202e811407a025),(744,0x3f01e00e106e836c0fe067),(746,0x7e83b41d609c),(750,0x7e03c01da0ea),(751,0xbe05e02ec14209d),(769,0x7f03c01d40e6),(770,876589),(785,0x5d02600fe018),(786,0x2000e907083701ae0c9),(805,0x3100500248110050018),(810,68726658138172),(811,0x7d03600f807001d),(813,3959873568),(825,0xdd05f02ec15409d),(841,5839028249),(842,0xe705f02dc152096),(843,0x312042011004800c004),(844,0x312045011004800c004),(845,0x31a042011004800c004),(846,0x7f83f41c20be),(847,0x322042011004800c004),(848,0x32a042011004800c004),(849,0x32204c0160070020004),(850,0x33204e0170078020006),(852,0x6402e80fe048),(853,0x7c03801b80c805e029),(854,0x30804c0160070020004),(855,0x31204c0160070020004),(856,0x31804c0160070020004),(857,0x32204e0170078020006),(858,0x32a04c0160070020004),(859,3186967),(860,0x30a04e0170078020006),(861,0x4e02600b805801e00e004000c004),(862,0x31804e0170078020006),(863,3186983),(865,5503524889),(866,3187007),(868,3252503),(870,3186971),(874,0x100070836014007d),(876,3219755),(878,8120655908),(880,3350823),(881,3219787),(882,3285297),(884,0xd405a01700b005602200f0070036012),(887,3318091),(888,0x610288124005),(889,68723235242004),(890,0x610288124011),(891,3187015),(893,3252551),(895,3187019),(896,0xff05d82e016e0a6),(898,0xfd07683ac17a0bb),(906,3187039),(908,0xce05d02b813c03a),(909,4026982436),(910,0x700358190067),(911,0x3e01c20d906b032014209d),(912,0x7c03801b40d404c0160070020004),(913,0x1fe0e706b82dc150079),(915,0xce0570278130018),(916,0xc80610288124048),(917,0xea061028812406a),(918,0x7e83741b60ac),(919,0xfe061028812407e),(921,8389058596),(922,0x7e83c41da09c),(923,0x7f02fc16c09e),(924,15033909299),(925,0xd806b8308144092),(927,0x2020ff07e03e01d60e0),(929,0x7f03f01e00e6067030815c09e),(930,0xd705f02dc14c09f),(932,0x6702b814e09e),(934,0xf80610288124078),(936,0x39c1ae0c705b82b814e09e),(938,0x6702b813c097),(940,0x6702fc14e09e),(942,4161200166),(944,6912925751),(946,0x6b02e80ac033),(948,59930027982904),(950,0x1f00b705381e00cc028),(951,0x700308144092),(952,0xc205b0288124036),(953,0xd606702b813c056),(954,68726389317673),(957,0x7101e00ec06e029),(959,4026941481),(961,4027015209),(962,0x7803a80fa06d),(964,7248633924),(966,0x7301f40d6044),(970,0xfe07501f80fa06d),(972,8523595835),(974,7181492262),(976,66524614713392),(978,0x5b01f00f0036),(980,34088619008022),(982,0xe606702b813c066),(984,0xc605201c00c8032014),(986,0x5b026c130097),(988,0x189026010805201c009004000c004),(990,0xda06702b813c05a),(992,7584178250),(994,0x73019809c04c01700b003c01c),(996,13356228766),(998,68727597318169),(1002,62126568210473),(1004,0x6c035c16e09f),(1022,0x7302a00cc03b),(1094,0x36016e0a9050026412c088),(1095,0x31004e0170078020006),(1096,0x4e02100b804401e009004000c004),(1097,0x19c09c04201f00e006e03200f0048020004),(1098,0xdb06783181880c3),(1099,15034024005),(1100,0x7383841ae0c9),(1101,1024108),(1102,1024113),(1103,8523309111),(1104,0x7583701b60cf),(1105,2761035),(1106,0x3f01740b603e00e0064026),(1107,0x4c02100b004401c009004000c004),(1108,0x4c02100b0044015009004000c004),(1109,0xec075836c1860aa),(1110,0x30a042011004800c004),(1111,0x4c02100b004401c00a804000c004),(1112,0xce05b02b813c036),(1113,53881573171235),(1114,13825794206),(1115,0x7582f01760af),(1116,0xae03e01c00dc064019),(1117,0x6e036c176093),(1118,0x6702b8138084037013805c020004),(1119,7181254698),(1120,14832672962),(1121,1024107),(1122,8389484618),(1123,0xf907383181520a3),(1124,7584178218),(1125,0x1f20c90548280132096),(1126,0x189031804800c004),(1127,6577414194),(1128,7248601124),(1129,6577266724),(1130,68723436617764),(1131,745477),(1132,0xe706b83241520a6),(1133,56631426211919),(1134,3758505989),(1135,3252519),(1136,6912770084),(1137,843781),(1138,0xf905b82a414c096),(1139,8389361723),(1140,0x3800c8058026008),(1141,712709),(1142,68727060881444),(1143,59928887050277),(1144,0x70835c192096),(1145,0x1d00e705f82e016e0a6),(1146,0x7f83e41c20d7),(1147,843814),(1148,6912786470),(1149,843846),(1150,1884165),(1151,8389533788),(1152,4563820564),(1154,68723637968922),(1155,8523489359),(1156,12214804485),(1157,8389533756),(1158,8389533755),(1159,56631426211913),(1160,58830785011785),(1161,8523595831),(1162,8523227183),(1163,1040439),(1164,0x7501f40da005),(1165,0xd806b833c192096),(1166,0x6c035c0ce062),(1167,0x7f839c13c005),(1168,0x2000f10708324140099),(1169,0x3f41b60d7065031817409e),(1171,0x7c83640ac048),(1172,0x3a01ce0b805b82c0152088),(1173,1663173),(1174,7248560201),(1175,68727060914268),(1176,68726658187337),(1177,0xce057029012406e019),(1178,32989107339289),(1179,1024092),(1181,0xfc06702b813c07c),(1182,6577340471),(1183,0x1d80eb06d83341760a3),(1185,6174687257),(1186,6174728217),(1187,0x7f83f41e20be),(1188,0x7f83f417c0bd),(1189,0x1f80f007503200f8062),(1190,0x8003fc1760b7),(1191,34088618967085),(1192,34088618926117),(1193,0x3f01f00e605d02d815007c),(1194,7584178244),(1195,53881573171255),(1196,8389484604),(1197,876621),(1198,0x29813005802200e004000c004),(1200,0x3b01c00dc064016),(1201,0x7f83e41c20be),(1202,0x1d40db067033018409a),(1203,0x1d40dc06d83381980c2),(1204,8389484585),(1205,0xe8073831816e0a3),(1206,6577381426),(1207,6174728212),(1208,6174728260),(1209,6174687305),(1210,7584186409),(1211,0x7f83e41cc07c),(1212,7584178249),(1213,6308945942),(1214,5369307206),(1215,14497276007),(1216,6912770089),(1217,0x29412a03581880b404e02100e8058027),(1218,56631157776457),(1219,4161232922),(1220,6912663587),(1221,32989107339305),(1222,0x6c035c19e0c9),(1223,30789681315865),(1224,0x3b01d60dc06d834019a0c4),(1225,6577225769),(1226,7248601129),(1227,0xf0075039819c0bf),(1228,7181492294),(1229,0xbe05c02dc15e0a9),(1231,0x1fc0fc07803980fc044),(1232,0x7e03801b60c5),(1233,0x1d40db0670330176093),(1234,69825095983166),(1235,0xbe05e02ec15e0a3),(1236,0x19c0ae04e02100f8070037019004000c004),(1238,7584178212),(1239,6912925769),(1240,1040443),(1241,0x3fc1f20f007303801b00d7),(1242,68727060881481),(1243,0x7383601ae0c3),(1244,8523571287),(1245,6912884786),(1246,0x39c1c20d7063030c16c09e),(1247,0x1d40db067033012e093),(1248,0x3b01d60bc05802b41520a3),(1249,14832083052),(1250,0x7003680fa05d),(1251,6174728265),(1252,68727060881476),(1253,14832083003),(1254,0xff05d82dc14c096),(1256,6577340475),(1257,15705358435),(1258,0x8003fc16e09f),(1259,12483739699),(1260,0x6d03200b4045),(1261,0x3b01c00dc064026),(1262,32439351566374),(1263,7248601161),(1264,0xea05d01f40d403d),(1265,13758865594),(1266,0x5e02b81480a204f),(1267,0x6382fc1760b7),(1268,0xe705f02dc146096),(1269,0xe705f02e016e0a9),(1270,11476541547),(1271,0xeb05f02f01760a3),(1272,0x3a01b00d00648310152099),(1273,0x10007c8324152099),(1274,0xea05b01f40da036),(1275,58829375496247),(1276,0xf806702b813c078),(1277,1024091),(1278,68727060914236),(1279,0x6d82f817609a),(1280,51683154124870),(1281,69825095983174),(1282,5838921759),(1283,0xfd07582f81760ad),(1284,0x8003fc18e097),(1285,0x3e41b00c90548280132094),(1286,0x70835c1920c6),(1287,0x5701f00dc064019),(1288,0x2000f107603a019e0b0),(1289,0x7e033417a09c),(1290,0x7e03801ba0bd),(1291,483369),(1292,0x7303580c6056),(1293,0xe606b01580a4032),(1294,6174687309),(1295,0x7f82e80c603a),(1296,0xfe05d02d80fc03f),(1297,0xe706c035c15c099),(1298,0x5f02e016e017),(1299,7181320242),(1300,0x1d00e706b03201840a6),(1301,58830784970802),(1302,68723637968938),(1303,7583957033),(1304,58830784749609),(1305,0x5d0270136097),(1306,0xd705f02e016e099),(1307,0x6d03580b8044),(1308,0xdb06502e813c092),(1309,58829979541554),(1310,0x6c035c16e099),(1311,0x7802e80fa03a),(1312,0x185029808800c004),(1313,0x7802e80fa05c),(1315,6107578445),(1316,7248314409),(1317,58830449385514),(1318,0x4e01b00b80500270110078020006),(1319,0x52019006802c013),(1320,3959881757),(1321,0x7503580c6056),(1322,7248355364),(1323,753683),(1324,0x9b01f00f0076032),(1326,0x7403981b00d60680338192088),(1327,0x1b607d01f00f0076032),(1328,0x7c03a80f0063),(1329,8120508433),(1330,5503524884),(1331,30789077327892),(1332,0x7f03580fc053),(1333,0x189029808800c004),(1334,15033761851),(1335,4899520520),(1336,30788271939592),(1338,8523538511),(1339,0x2000f90738324170099),(1340,0x7c835c16e099),(1341,0xfe07c02d80f003f),(1342,0xce05702a013c028),(1343,0x70835c16e099),(1344,1024045),(1345,0x7d01f00ec06402d),(1346,8389492827),(1347,0x19c0ba057027813809b),(1348,0xbe05c02dc15e0a3),(1349,0x3f81e00ec075839819c0ca),(1350,62129588248649),(1351,0xff05e02ec15e0aa),(1352,0x6e036c17e09f),(1353,0xea066032c18e0c2),(1354,0x7c839c1ae0c9),(1355,0x1200108078038015),(1356,6308945990),(1357,0x4e02100fc076022009004000c004),(1358,68727060914217),(1359,50033282621513),(1360,7583932457),(1361,0x2881380980480160070020004),(1362,5839142919),(1363,0xdb05e02ec15409d),(1364,0x2000fd070836c1a00a0),(1365,0x5d02a0074025),(1366,925713),(1367,69825364353097),(1368,0x1840288138098048),(1369,7584178217),(1370,4026941465),(1371,0x7101f00f007002f),(1372,0x12a03500b8056025),(1373,8523571279),(1375,8389484580),(1376,32989107134483),(1377,0x1f20e705b82a4148088),(1378,47833655304214),(1379,0x3801b80c805e016),(1380,0xdb05e02ec154093),(1381,0x1e00e605d02a00fa03a),(1382,0xea06e83381960c2),(1384,671779),(1385,0x5d01c00c803a014),(1386,0xe0067030815c09e),(1387,0xff05e02ec16e0aa),(1388,54429852565540),(1389,59377654890532),(1390,0x1f40d80510270120020004),(1391,0xc281380700370190058020006),(1393,0x5f02ec15a09a),(1394,0x4001e20e106e03601920a0),(1395,0x3e41e20e1068032418c0c4),(1396,0x3c41d00e106c032418c088),(1397,5503483929),(1398,0x3e41e20d80680324188088),(1399,0xbe05d82b41540a5),(1400,0x10007f8284138098),(1401,0xbf05d02d815c09b),(1402,0x1e00c205102480fa06d),(1403,0x2280b004401c009004000c004),(1404,0x2280b0044015009004000c004),(1405,50033617788953),(1406,69825095983159),(1407,5839069209),(1408,1368167),(1409,0xfa05d02100b004401c009004000c004),(1410,7248355348),(1411,0x5f02dc14c017),(1413,0x7f02b814809e049),(1414,0x185031804800c004),(1415,88514847277112),(1416,0xe106b831816e099),(1417,7248560169),(1418,3758465044),(1419,8389353532),(1420,0x5d02280e0064024),(1421,54431328804884),(1423,0x7f01e00ec06402a),(1424,3758506029),(1425,8389492795),(1426,7584186415),(1427,5838970909),(1428,47832917016605),(1429,5839134797),(1430,0x7c83841ae0c6),(1431,6174760980),(1432,66524480421913),(1433,0x10007e83b01b803d),(1434,0xfc06d82f8176093),(1435,0x6e036c17609f),(1436,8389492813),(1437,0x61009803801900b0020004),(1438,51132458631204),(1439,66525017374745),(1440,0x1f20e606c835c1960c7),(1441,0x1ac0c806382bc130097),(1442,8389451853),(1443,0xf907483841b80d0),(1444,0x10007083701a0021),(1445,0x7e036c19c0bb0570268128093),(1446,0xd7061028813e097),(1449,0xbe04702100fc05c022009004000c004),(1450,6577078291),(1451,14765744203),(1452,32989107314727),(1453,32989107249187),(1454,53881908715575),(1455,0x1fa0eb06d833017c0bb),(1456,0x1d80bc05802b414802b),(1457,0x7f83c41d20be),(1458,0x7802fc1620ac),(1459,0x4001e20ec06803241600a9),(1460,0xd705f02dc14c093),(1461,5839044630),(1462,0xfe07d027013007e02e016004000c004),(1463,0x70836c13a09a),(1464,0x1e40ce057027010807c037019004000c004),(1465,0x1e40ce0570270108076037019004000c004),(1466,0x7f82f01760af),(1467,0x6e82e8136097),(1468,0xdb06b832818c0ba),(1469,0xdb06b833c18c0ba),(1470,0x1fa0eb06d82fc17a0bb),(1472,0x1ae0c906302d813c092),(1473,0x10007f83601ae0bb),(1474,0xfe07801c007e037),(1475,68726658228297),(1476,0x7f83c41c20be),(1477,4026736659),(1478,0xd705f02dc152099),(1479,56628607336493),(1480,0x1d60db06602f81780bb),(1481,0x7f03c01d60e9073036c1ae0c906102e816e0a4),(1482,68727060914235),(1483,0xea06b01c40da056),(1484,0x5b02600f2039),(1485,0xeb06e036c1760ac),(1486,0xff073835c16e097),(1487,0x3c01d00b805702a414c088),(1488,0x1fe0fc07c03c01c00be),(1489,0x5e828413c098),(1490,0x7883ac13c097),(1491,0x1ce0d706382b814409e),(1492,0xe706b82dc14e09f),(1493,0xfe06702b813c07e),(1494,0xfc07303680cc05d),(1495,0xe8073833818c09e),(1496,68723637944352),(1497,0xe706b831c144092),(1498,0x17c0b805b829813e099),(1499,0xff067030c17e0b7),(1500,0x2000ff070835c16e099),(1502,0x6b02d8136097),(1503,56631426162767),(1504,0xfc07803a80f8044),(1505,0x7e03c01d40e0),(1506,14765744335),(1507,14697603147),(1508,0xea05d01fc0d403f),(1509,7181205540),(1510,0xf007502a00e006c),(1511,0xfc05401f00e206b),(1512,0xfc07803a815007c),(1513,0xfc07302a00f8044),(1514,0x3381840be05c02dc13c092),(1515,0x1fe0f107083701b00d0),(1516,0xea07302a00fa044),(1517,0x6b02e80a603a),(1518,0x7803580e0053),(1519,0xdc06d830c1760ac),(1520,0x1e00ba03f81f40ce03a),(1521,0xff06702fc16e0a3),(1522,0x1f00ba04c00f0074032),(1523,0xfe07803a80fc044),(1524,0x7e03c01d406d),(1525,0xff06702fc1760a3),(1526,0x19c0bb053029014609e),(1527,0x1f80ea073035819007c),(1528,0x1fc0ea07302a00fc07d),(1529,0x7803a80fa03c),(1530,58830785011771),(1531,0x3f01d40e606b02e816c07c),(1532,0x3701b60d806b831817a0ba),(1533,16644489273),(1534,0x3c019c0c2057028813c070),(1535,68727060545577),(1536,0x35817c0b705782a413c09b),(1537,0xd7067831c144092),(1538,0xfe073035819007e),(1539,0xcf05f82e816c09e),(1540,0x7f03f017407c),(1541,0x7f03e0174078),(1542,0xf906b831816c09b),(1543,0x1fc0ba03f00f0070014),(1544,0x70033815c09e),(1545,0x1d60db06b83241880c3),(1546,0xfc06b01f00b8044),(1547,0xfc07803a80fa05c),(1548,0x1f80e605d02d815007c),(1549,0x36c1b00d7065031817409c),(1550,0xc205f828813e094),(1551,15033909416),(1552,0x1f00f005401f40f006b),(1553,0x3f81e00eb07303701b609f),(1554,0xfe07803b01d60e606d82ec1480a3),(1555,0x7f03c01d80eb073036c1880c3),(1556,0xce05f82ec16e0a3),(1557,0x1e00ea05b01f40da036),(1558,0x6702fc15c097),(1559,0x19c0b605702780ce029),(1560,0x6581b00d6062),(1561,0xfe07803b01d60e606d82fc1760ad),(1562,0xdc06d81b00d6062),(1563,0x1f809803e015c07c037),(1564,0x6c035c17e09e),(1565,0x7d01d80c805401a),(1566,0xba05b01fc07e03a),(1567,4161208337),(1568,0x7002e80fe03f),(1569,0xdb061028813e09b),(1570,15033909375),(1571,0xad05502a414c0a3),(1572,0xf805b01e0076033),(1573,5503483933),(1574,0xf005b01c007e03b),(1575,0xdc06d832813e097),(1576,0xe605d01fc0cc03f),(1577,0x7802e80fe070),(1578,0xc805d01fc09003f),(1579,0xf007502e80fa05c),(1580,0x7f03c01d80eb07303701b60ca),(1581,0xe705f02e016e0af),(1582,0x3f81f80f00730308144092),(1583,0xf906e036c1ac0ca05c82dc12e092),(1585,0xdc06d832817609f),(1586,0xf007503980e0026),(1587,0x1d40e606b02d8150056),(1588,0x7f027013005801e00e004000c004),(1589,0x19c0bb05b829014609e),(1590,0xeb05f02ec14609a),(1591,8389533803),(1592,0xf007301f40d6066),(1593,0xe605b01fc0cc03f),(1594,0xfe07802d80e003f),(1595,0x1fc0f00750308144092),(1596,0x7e02a00f8025),(1597,0x7803a817a07d),(1598,0xea05b01fc0d403f),(1599,0x7503800fa06d),(1600,0xbe05e02ec15e0ad),(1601,68723235242025),(1602,0x7502b01560a2),(1603,0x7e03a80f8063),(1604,0x7502a00d8044),(1605,0x7e03c01d407d),(1606,0xfc05401f00e206c),(1607,0x1ae0c906382dc144097),(1608,0xfc075038017405c),(1609,0x1cc0c805d02d8150048),(1610,0x7f035819c0c405f02400a0020006),(1611,0x3a81840a204901f40e205c),(1612,0x10107083741ae0c6),(1613,0x1fe0e106e835c18c0be),(1614,0xfe05d02d807e03b),(1616,0x2000f107083701ae0c9),(1617,88521290506392),(1618,10805797016),(1619,0xe106c832414209b),(1620,0x29405f02d0130096045),(1622,8389320781),(1623,8389410893),(1625,0xfd075836c1760ac),(1627,6913015815),(1629,53882311516228),(1630,0xfc06b01f00c404d),(1634,0x7c02e80fe078),(1635,0x1f00ce05f82ec16e078),(1636,0x5f02e016e027),(1638,0x7f03e813809803f016004000c004),(1639,0x3f81f409c04c016004000c004),(1642,0xeb070836c1760ac),(1643,0xf805d01f40f006c)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready0 : fits4 (runProg 6 (evenMask 217) (yy_s2178986,get4 yy_s2178986 0) yy_prog0).1 yy_delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank0 : Store4 := carry4 6 yy_s2178986 yy_delta0
set_option maxRecDepth 65536 in
private def yy_prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1892338c401097d 0xc2c785d10d16 0x2db417c8bb08c4b 0x2d142cb82530f96) (w 0x151465b88e307ea 0x1a5c1b1824a84a7 0xa9c337866d079a 0x94c3e988fb15a2)) (q (w 0x32dc471848f0c5e 0x18940b1854511b6 0x163c2e8840f0316 0x92e001868b089e) (w 0x92c438889d10e9 0xfd4433424b8006 0xc125886310d6 0x94e17587a88497))) (q (q (w 0x18bc13b81a51499 0x1c4c28542778cde 0x158a2e8c059089f 0x17343264625856a) (w 0x15144cf88ed0c9e 0x221444585bf10ee 0x19ba125c0030496 0x325433645cd98fa)) (q (w 0x1e4c43888790d17 0x12144c846c18f96 0x10a421583f08e4b 0x13cc1958c448eef) (w 0x175c13c82630b52 0x1e46125850f0e5a 0x175c2898c3316bd 0xa8c58f47d18e5a)))) (q (q (q (w 0x11b430548ed8662 0x175c04e82970b52 0x143c3e88c44813b 0x1aa14bc0030496) (w 0x5455389c1127e 0x20ac2d58ac91156 0x9e410686dd11a2 0x274134420d8362)) (q (w 0x10b4415806b0466 0x240e2ea8c591362 0x314c492c0651735 0x836438820d1206) (w 0x158c1d889890d35 0x20242a288d10296 0x2ab44d88779104e 0x2fec4eb80a111ba))) (q (q (w 0x9140e082d90106 0x182c03588b70512 0x22ac62c88a1085a 0x2dba050c1b10baa) (w 0x2840ca811d02a6 0x10c13c8203041e 0xa5c106858f09ae 0x28600185910496)) (q (w 0x8cc11688ed0e31 0x308c04e8269043e 0x228462c842d00d6 0x22341bf414b8baa) (w 0x19c1e48b910eaa 0x2bc11b831c82a7 0x46c08e87550192 0x26c448b8808815f))))) (q (q (q (q (w 0x54c05783030193 0x32c61388a11846 0x52c0ca84d70086 0x15141c9851a815f) (w 0x10c30884710237 0xc2c784d70b22 0x2dc52c816482a7 0xbe419882a30576)) (q (w 0x54c0b2cc51104e 0x65405785ab124a 0x164410680a10296 0xa5c12580030b1e) (w 0x4cc2d28aa68143 0x52e1b08252815f 0x1ae40ed83d101b6 0x1ab435f86f7115a))) (q (q (w 0x10f41d4845d072a 0x23dc47d824d04de 0x2ab43098611196e 0x15142b0801d05de) (w 0x163c1f9859103ee 0xcc458740db8006 0x3144413816505f2 0x5040578c5301b6)) (q (w 0x1a3c33485ab0baa 0xa5c12580030142 0x1c941768c528143 0x314c21682ec81b7) (w 0x92c001866518b2 0x94a0b2c0a1052e 0x236c1e68361117a 0xc0c4d888211012)))) (q (q (q (w 0x72c1df821317f2 0x238c55688f711f6 0x80e2a2826104c6 0x33c4d8814b1011) (w 0x57c08e81150606 0x8f4101834f032a 0x92c065872505da 0x28414b85910086)) (q (w 0xc2c784d702ca 0x52e050824b0cca 0x10b40b2c2ed1889 0x28414b824b18b2) (w 0x28433280030296 0x22dc66240a18496 0xc4508c2313f2 0x33120a5c24b0a1e))) (q (q (w 0xc12586690fa2 0x14540578cc48407 0x52c34782030baa 0x52e00180a10496) (w 0x13ec20083a50e99 0x144c216893f1322 0x1c14106c0cb05da 0x163c050814b198a)) (q (w 0x2ef2050c24b0006 0x2c408e81150606 0xefc29b84f7097e 0x143c02188fb0236) (w 0x16442c784d70496 0x16b461a41158006 0x19a4360811510de 0x163c1f9859103ee)))))) (q (q (q (q (q (w 0x143c00180a113a6 0x54c36041158496 0x7dc1f980a113a6 0x16ac001858f0b22) (w 0x1c2437f8396823b 0x10f422f803f0b32 0x52e4aa86110cda 0x4542d5811d10de)) (q (w 0x2844e986c109c6 0x16440fb858f07e6 0x27b419241158006 0x84e2d68864823b) (w 0x2ab4116c68b10c9 0x1b041f988f7005e 0x12a211bc1f707e6 0x18c06383c10c5a))) (q (q (w 0x16b452b89550ac2 0x1f0c3c5886f05f2 0x1b0433484ff046e 0x8b2126c1f707e6) (w 0x23dc308802f012e 0x1a3c12685ab07e6 0x274c360824b022a 0x7dc2c783f30142)) (q (w 0x45443180030b22 0x12141768828805f 0x54c2d6811b1362 0x274c36080430496) (w 0x16440fb83f30142 0xc2c784d7005e 0x21bc2d6814a805f 0x274c36084e3005e)))) (q (q (q (w 0x7dc2c783f30142 0x8da017c0030b22 0x16442c780a113a6 0xbc4318003005e) (w 0x11643bb8414805f 0x12141a6865f0196 0x29fc4f6832505da 0x19bc416835314f6)) (q (w 0x92c28784d71362 0x21ec2c785910086 0xc01788810142 0x212017c02f10d2) (w 0x123427e8c1b0276 0x23ec08d83bf0892 0x27445af88248143 0x211c337848f06a6))) (q (q (w 0x46e5ab87c0822b 0x144c04e89c10141 0x304c28785150e5a 0x311c050414b8196) (w 0x1cb4289814b04ba 0x92c2878b010a2a 0x16442c780cb1826 0x101c25f40a18006)) (q (w 0x286001858f0142 0x16445c9809d0619 0x163c0658c130e5a 0x72c001824b0fa2) (w 0x1e44050841111ee 0x27601780030b1e 0x452050c2331591 0x2742a2850f0a26))))) (q (q (q (q (w 0x19c429d409d8496 0x132461184f71946 0x1014059838c822b 0x10b461182ed09ee) (w 0x454347866918b2 0x163c125809d005e 0x30cc659414b8006 0x30401041539722)) (q (w 0x31413586b90886 0x4044a28693096e 0x26c423288210e32 0x23ec55682fd0cda) (w 0x308c0a9862318a6 0x151465b88e31142 0x236c15082768043 0x20845ed8be50202))) (q (q (w 0x36c47b8aad1362 0x32dc010832f05da 0x59433440218a8a 0x2a2a010c0210d1e) (w 0x84216899108fa 0xbc065809d0296 0x163c2c881f70496 0x143c43140218006)) (q (w 0x27408a8862813b 0x163c125802f0042 0x22843d640db8006 0xbb45c882891522) (w 0x27442ad898e8297 0x123c0a588270546 0x212443187250d26 0x1f9c17e809d01b6)))) (q (q (q (w 0x92c001858f0042 0x1fa2010c0cb005e 0x1be41cc409d8d16 0x250c0038a6b0cda) (w 0x2d4a06dc2fd018a 0x295c1d483b104e6 0x2554464866d0cde 0x23dc06d87e90b5a)) (q (w 0x238c5568cb711f6 0xf0403140db90ce 0x26b452b89550c5a 0x1f9c43782fd1286) (w 0x36c3e1878b10e2 0x163c1f984ff0a1e 0x844e9802f0496 0xb0c13b40db8006))) (q (q (w 0x5ec3c787c70b9a 0x283442588db091e 0x1fa447d88f7077e 0x52e1f986c10236) (w 0xec433680610cdd 0xbf45ad8ac1167e 0x32dc47d88f7013a 0x18636088e3155a)) (q (w 0x18204ec3f30d81 0xfcc0a5868f1666 0x21c408d886e80c3 0x844e980db00c2) (w 0xc2c881f70b1e 0x2a8a010c02f0496 0x113c52b406188ba 0x6fc1db806300b2))))))) (q (q (q (q (q (q (w 0x1e4c46882ef01b7 0x192427187cb0eb6 0x6fc21e80608297 0xbbc556861111f6) (w 0x52c030c8e311a2 0x16ac2ea814107e6 0xc2c7824b0042 0x2762a2809c8297)) (q (w 0x596178835f1351 0x1ae40ed83d1054e 0x1c2435f86f7115a 0x9bc22e803f072a) (w 0x32dc47d88f7036e 0x234417786130c22 0x184025805100aa 0x16ac0fb809d0a8a))) (q (q (w 0x16441f980210296 0x157a028c0030b1e 0x1ec2030c56101b6 0x31403086290c56) (w 0x16ac32484e305fa 0x1f9c3a9878b0f86 0x8401785d50282 0x7fa030c24b00a2)) (q (w 0x241c48a83970dc6 0x1f04336866f087a 0x21bc2af86110c26 0x1e2c438806113a6) (w 0x138c01085ab00a2 0x274441640218006 0x308c4fc828916be 0x454427848f1142)))) (q (q (q (w 0xbc2c780cb0e4a 0x8443980030a8a 0x3312017c24b0a1e 0xbc028c5d71966) (w 0x3312017c0210496 0x163c3478203041a 0xbc00180210496 0x2344031855e805f)) (q (w 0x145438280ae80c3 0x1514030409d8baa 0x92c028802e80c3 0x107c3e0402f8042) (w 0x143c08d887a80a3 0x36e31683c0815f 0x220401780af10d1 0x8601080030496))) (q (q (w 0x32c39282ed02a5 0x5ac0c8402f8a1e 0x207432d830b015f 0x142c4b8885314fe) (w 0x1abc02c86d30e26 0x2fc03080630b82 0x1b745288b8f181e 0xbc41882a30662)) (q (w 0x1f5c32484e301f2 0x21dc17c879f0ece 0xcc46074115910a 0x1fc401780c51062) (w 0x2d52017c2f9022a 0x17540a08061054e 0x92c2c7802f0b56 0xc444879f0fae))))) (q (q (q (q (w 0xbe01088770a8a 0x1ae40ed8a0507a1 0xfc38486bf0dee 0x184c4cc828d08ba) (w 0x18440db83b70762 0xfcc2b0895511ee 0x16b42a2879f0fae 0x16440fb802f10fe)) (q (w 0x21dc00188850b1e 0x2fc03140038042 0x84001886c805f 0x29042ae84aa8007) (w 0x17043568007057a 0x23dc13786128043 0x2edc1bc8ad4822b 0x52e2f280028237))) (q (q (w 0x54e00680090edd 0x2c8a0ffc4050815 0x21ac101c82518fe 0x1a0c116c14b041b) (w 0x324211bc0030cf6 0x12942b1424b89fe 0x6140ff84fc849b 0xde449d41ff830e)) (q (w 0x9765b185f304a7 0x17c42f984c907fd 0x9be33c81ff1872 0x14fc004871f0279) (w 0x18742f9818517ae 0x66427f85f116c6 0x52c11b822d04de 0x66427f84f70006)))) (q (q (q (w 0x26bc42842778296 0xc2e43a82979082 0x8dc116826f04ee 0x4c4578426f8006) (w 0x12242078bd709ae 0x254c2f8825c8263 0x162c09884ff0332 0x52c001822d04de)) (q (w 0x7fc1ff4131846e 0x8b62f88b630be6 0x13d454883e10869 0x18642f9866913c6) (w 0x259212ec5f116c6 0x1b72137ca87001a 0x90c33382690362 0x61427e84350026))) (q (q (w 0x1454289872d04de 0x176c2f88b630be6 0x1ca2121c25d0e5a 0x343b9826f935e) (w 0x9de3d6800b0012 0x123c4e8430d8be6 0x2d8c2f98c2c869b 0x20921a7c4050be2)) (q (w 0x4c40a5861f0486 0x972121c003046e 0x8dc09882430a1e 0x3052098c14b0006) (w 0x166a0a5c841076a 0x16d41978325043e 0xd3c116423792b2 0xdd42f8830c845b)))))) (q (q (q (q (q (w 0xc116813116c6 0x17c400482f28487 0xd4c1b9837106ea 0x90c2c5800316c6) (w 0xabc05e41318262 0x20a45ae8814817b 0x17c44fc42439096 0xbce1bc837704bb)) (q (w 0x213c24789571059 0x206411688730a8a 0x2d8c098800305e6 0xdd412e42f38006) (w 0x4c400182f306e6 0x13f2098c00316c6 0x6041bd425d889a 0xc360bb810485e7))) (q (q (w 0x5460be8151150d 0x5f61ba8b350101 0xa1a7c94510a1 0x2d7440d43998bf6) (w 0x1a421e4c82f10a2 0xf6c50644018262 0x104627f8198880f 0x1056327859913c1)) (q (w 0x274c20884f5083e 0x4c41cc841197d2 0x11263708706887b 0xb0c1cb81a303b6) (w 0x232408a8cbd0f82 0x21f41e48bc10f3a 0x101c21e888310ea 0xe644e98be90802)))) (q (q (q (w 0x7dc2c784e308b6 0x27021ccc1310b22 0x81e0e081af040e 0x10f65ee8957102d) (w 0x113e004800b15e9 0x11f627b81830809 0x121638c844f1645 0x2a42246c90d0879)) (q (w 0x123451f44b789fe 0x10bc627448d8a8a 0xd40d785a70462 0xb6410480eb041e) (w 0x72c1df825b090a 0x151447b83930ad6 0x19dc2e4848d0bfa 0xe64098858f0b22))) (q (q (w 0x209a107c0030802 0x1042118c871121a 0x83e0988231041e 0x2dca1c9c49f10e9) (w 0x274441743998552 0x214424788750a8a 0x1004098858f0726 0x83e10788750a8a)) (q (w 0x10143e48b7b0ea9 0x13d21c9c28903fe 0x10062368be91386 0xf3445e44118bf6) (w 0x19e41448252893f 0xf3c1e6839884a7 0x76c22483968a37 0x4541d485990586))))) (q (q (q (q (w 0x21f45e08b790792 0x116c2fd846d17d2 0xefc47b888309c6 0x19e21cbc5450ad6) (w 0xde424243a98726 0x112633c8289176e 0xea4224848d0461 0x4c42c7820f0822)) (q (w 0x94c1e442318006 0x15141d48cbd072e 0x7dc107823110ea 0x4c400185910b1e) (w 0x8c62a68598841f 0x26fc27e844d09ed 0x11bc5bd43978166 0x12162a689d08893))) (q (q (w 0x1236217812109e9 0x20a229bc6d30321 0x209c40f88211222 0x172626680f28b4b) (w 0x173604480870c0d 0x11bc23683a50109 0xc641458b608bab 0x1b7419887a10362)) (q (w 0xec405e460b8546 0x182e3058824817b 0x208430cc54512d9 0xd54458461f904e) (w 0x19c62218cba8cbf 0xe2c13681690dd1 0xd4c305468b8712 0x196433186670cf2)))) (q (q (q (w 0x182e10780030e5a 0x1a3e54881830411 0xe3417086770cd1 0x1a3c45a80090eaa) (w 0x1c6423e861e871b 0x1ac103808088fb 0x261a097c12f026e 0x252409742078cbe)) (q (w 0x275c23e82071522 0x10b42d185a7071a 0x13dc0fe84f5023e 0x4c42c7820f0c16) (w 0x4be00185fd0bf6 0x17ec2fe815109ed 0x4bc33e850f081e 0x83c09880030b1e))) (q (q (w 0x54636e8718825f 0x4be098812f0b21 0x23dc52b83b1070d 0x26b408a81fb036e) (w 0x209c41588290b5a 0x90a103c7410ef2 0x224603424393a6 0x90c3e0843c870f)) (q (w 0x2052121c82513a6 0xf5c21a438d85e2 0x28cc05980671702 0x26b443340b3880a) (w 0x9fc13481b110ca 0x197433086070506 0xea639683a90892 0xaea207cbdd13a1)))))))) (q (q (q (q (q (q (q (w 0x274417c83310946 0xb4c10389d30546 0x83c00184ff0752 0x16440fb858f025e) (w 0x219a103c2c30262 0xea620f88650f82 0x4bc103847d89ea 0x2cc12142078262)) (q (w 0x13dc27a841f08da 0x17342c782070c16 0x19e2059c131025e 0x81e27a846d132e) (w 0x81a121c9d70c5d 0x21e2103c50f0cfa 0x12164388bdd090a 0x83c09782070165))) (q (q (w 0xba059c1310006 0x1a74434402f818e 0x163c05980030726 0x25b442740038262) (w 0x20b41518003025f 0x83c05988730a8a 0x13d45bb84fc8007 0x4c622489968167)) (q (w 0x19e2107c9311071 0x2b444741318262 0x26241e781d9117a 0xedc1d8856b0ada) (w 0xaa42a2848f0abe 0xe4e4878c92815b 0x274c437820f10e9 0x161c6338393041f)))) (q (q (q (w 0x9ba1c9c9d30b12 0x2edc3d687730012 0x161c1c9837917c6 0x17cc2f8822d0cf2) (w 0x243a116c0030cfe 0x27c059426f93a6 0x132c1c9c4c1097e 0x163e1da8bd88947)) (q (w 0x212a2c8c6a91085 0x9be2c8849304de 0xa5a249c9af1081 0x8b42c384a304de) (w 0xc2c3820f0006 0x8b44368c45041f 0x162460f420f841e 0x15144e8422d8006))) (q (q (w 0x1e0c3fb426f891e 0x162419b826f0b23 0x29d42838cce8c17 0x207c1da8775094e) (w 0x20843f98bdb0ef2 0x162430587410f5e 0xc2c3822d0946 0x2142305c86b045b)) (q (w 0x20bc30584a3069a 0x8b400185450b0e 0x83c2f2886d045b 0x128c53489d08c17) (w 0x151441885870c16 0xc10785e5045a 0x8b63fe8826841f 0x83e10780030b12))))) (q (q (q (q (w 0x210a305cbe11061 0x207a30fc3f5136a 0x210a32ec821135e 0xfd4436465f876a) (w 0xa241ff468f90ce 0x19e409881ff0bf6 0x2ff20ffc3930c86 0x190c09846c18016)) (q (w 0x1fba374c0030726 0x277c41e434f869e 0x1be662988848def 0x1be460483f50765) (w 0x20f237fc20f0767 0x2132382c55f076a 0xa5c305861f04de 0x1bfc2c6863d0726))) (q (q (w 0x2092137c20f0006 0x187e4358867121a 0x17f42fd837907fd 0x1ba41c986430cf2) (w 0xddc54443938006 0x28243aa873b0c8a 0x3c425f83db07ae 0xe4c20284cf01de)) (q (w 0x103c41543938006 0x243432e440f8a8a 0x190e14b840f881e 0x19164158a171001) (w 0x19144868bff0fe5 0x26542fd8be88cbb 0x163432e880504a6 0x258c34083530c86)))) (q (q (q (w 0xc10783930c3e 0x83c207439384de 0xd4c32e4297852e 0x2b2c4868644881f) (w 0x229230fc0030b1a 0x201440d82e703aa 0xc14b858d0c3e 0xa5e1c989d7041e)) (q (w 0x219a0ffc1ff0005 0x3064565861f921a 0x133c25f8a090d02 0xa5c0ff858d080a) (w 0x83c001826f0726 0x9be2fd825283ff 0x21c214bca9d1095 0x209c1078393921a))) (q (q (w 0x219a0ffc1ff10ea 0x25e441b420f8d0a 0xc31881fe880b 0x1fdc559884a8007) (w 0x191637b887083ff 0x1fec4328a311021 0x20944d8886c8cbb 0x21ac34788628dd3)) (q (w 0x19c22684808d1f 0x240068a3907f2 0x179410189768903 0xde43b942038dd2) (w 0x61c20584fc8def 0x102e26783ff030a 0x80c37fc89d10cd 0xaa4507420390d6)))))) (q (q (q (q (q (w 0xdec25b88e68e27 0x1fc225bc9630be6 0x1c7e19b89351362 0x1c7c17289b11039) (w 0x191c26c89d7096e 0xd5438944b78d12 0x80c00184b68e27 0xddc1bc8480896f)) (q (w 0x1c964b185e50be2 0x1f8238fc2a30e3d 0x1c7c17b87df135e 0x1d3411e88768e9b) (w 0x136426584d50e4a 0x8f600186890c8e 0x214c3f889331039 0x12da3a6ca691086))) (q (q (w 0x1f7211ec203047a 0x132c41084d90d26 0x191c26a881f076a 0x80c001823d0d12) (w 0x12de4eb8618847b 0xed42f2878d1095 0x1dd4337874c8eeb 0x12dc493880d06aa)) (q (w 0x1d3610184d509b2 0x4b431385d30c19 0x10bc0cb8089010e 0x12242a0853902ba) (w 0xe7c460412d8d12 0x14e40878aed0836 0x1dde34484891242 0x17c40c085f30ee5)))) (q (q (q (w 0x1224096854112c6 0x19bc42947838d12 0xc3c188330eea 0x16423bac80d06aa) (w 0x12dc19b87750612 0x1646101823d0e9a 0x22e43f383090459 0x204c42483550552)) (q (w 0x8b611e82e30b22 0x17c40c085f30e31 0x1224096854112c6 0x1f74499881f09aa) (w 0x208441386890006 0x275c64187f28b23 0x2f6c40485910612 0x80c11e82e3045a))) (q (q (w 0xb8c392871e845b 0x8f411683070406 0x1354392812c8b23 0x1fcc3ee8005103e) (w 0x8b418283070b22 0x8b6101823d0006 0x14e40ae817f032d 0x12242c8c7770a82)) (q (w 0x8b426584c10946 0x8f410186890006 0x1f74002881e845b 0x2434426423d8fe6) (w 0x258a25bc22d096e 0x191c18283b3081e 0x103e11682030006 0x1c7e59185bf0df1))))) (q (q (q (q (w 0x1c7a392c3050765 0x8b425b840f0d02 0x8b41c9820309aa 0x12dc1168642896f) (w 0x1f7225bc22d0726 0x13fc56589450612 0x182c34086470a7a 0x135420782f3104e)) (q (w 0x1a0414489af103e 0x209c305882112c6 0x8b41018003096e 0x103e4e584f685e7) (w 0x1c941d989f30f6a 0x8b4001864711ea 0xbcc10184cb0982 0x2214626866e896f))) (q (q (w 0x328c27b4643921a 0x311c201842f0a76 0x9f414083b30436 0x1cec3a18bd503d6) (w 0x29e439280ef01e2 0xc25b86810c86 0xf6c26584c1045a 0xbcc1018b2d07ae)) (q (w 0x80c251822d0726 0x1a04504427d85e6 0x130413e88270c16 0xbcc1168b2d0996) (w 0x8b64bb82038406 0x135432387770259 0x8b4604412d8d12 0x164432342038406)))) (q (q (q (w 0x21d2116c6890912 0xc24323427d91f6 0xbce01f86148503 0x282a140c4d90501) (w 0x17cc205439389b6 0x218a1d9c6790be2 0x123c42343d78cba 0x130464784be8807)) (q (w 0x2d0426344a3899e 0x274c31744b78982 0x80e318820289b7 0x1c622c8c9d312d9) (w 0x2541c8460b86f2 0x99c02d46438126 0x10e621c8ca880b7 0x1d4232ec3111939))) (q (q (w 0xbec533471f83e2 0x1cee2448ae68e4b 0x293a3a6c2a31875 0x342274495892a) (w 0x1d4647a89b2889f 0x30023a1c00d0e85 0xf944de4775810e 0x1e0e09d8b4a8eef)) (q (w 0x8204bc09715b9 0x37444940218b86 0x12523c6c2cb01be 0x6fc4684495854e) (w 0x31c25447918b86 0x1ec61ac89868f3f 0x80c41682a3025d 0x4be10188730a8a))))))) (q (q (q (q (q (q (w 0x1f4626b81930a79 0x12a452b82451151 0x1823fec4ff085e 0xbdc3ed488d94ae) (w 0x1c9c2fe87e88fb7 0x3400587289127 0x128415d48a98012 0x238e55a87f0917b)) (q (w 0x226a476c4d515c9 0x256c21249038b56 0xdd40a944258f82 0x8ec040415397d6) (w 0x4c11f49158866 0x5843c18915086a 0x28541dc851f0656 0x4e427b84fd089a))) (q (q (w 0x230c4324915810e 0x30442f488c390d6 0x18c431a812f122a 0x24842f388c29243) (w 0xbc15c49218c62 0x21ac49086fe924b 0x248621983228dff 0x4e4636808702fa)) (q (w 0x1bfa493c37502fb 0xdd433c46ff8c62 0x24d6099832c9263 0x80208ccbbd0231) (w 0x1a9c35680190372 0x6e61e681f48033 0x22c20facae3047d 0x8063a48755139a)))) (q (q (q (w 0x5f249cc5f11275 0x24fe2fe800b17d6 0x219c4328ab30ff5 0x252664688829283) (w 0xab24a9c371046d 0x18c434749578762 0xbb421684fa8d1f 0x99c1a844fb8cc2)) (q (w 0xdb41b7874292bf 0x26263da84fc92cb 0x264640a85ad102d 0x266a3d4c2e50f51) (w 0x1014433499786da 0x2f3c441440590ca 0x13f456684f69337 0x267e1988ab4933b))) (q (q (w 0x26224d4c9171021 0x26ae25f84c1013e 0x21924d9c1b1042d 0x26f64358837170e) (w 0xffa4dfc8d31081 0x300a1ffc5e7122a 0x13f41b787590276 0x131c25b82db03c2)) (q (w 0x26f225bc30511ca 0xc144cb863107fe 0x26f643186ff0d1e 0x18c437f85e907fd) (w 0x29044ad8b3a87ff 0x92431781d7037e 0xd8415082e50592 0x206c3e9879b10fa))))) (q (q (q (q (w 0x22f432849c18ec6 0xa841a182e50c5e 0x274c4e088111397 0x204c4e588749383) (w 0x18c41ff89d31382 0x13f24dec9bd0d1e 0x26f443649c1981a 0x272e0788754937b)) (q (w 0xc1425b8997131a 0x24543aa44b7899e 0x27362f4898d0982 0x1bfc4de84b71351) (w 0xed45e949bd90da 0xa844c549cf9082 0x1fd405d880a93db 0x9fc14e40bb9072))) (q (q (w 0x18c44614a058c4e 0xcaa1ffc68f07fe 0x2bbc0e4436986d2 0x24546148c6b04f2) (w 0x18c426784a3131a 0x9e61ff86ff137a 0x26f434789cd07ad 0x18c437f83ff099e)) (q (w 0x131a13cc20304f2 0x1aea01ac039006a 0xf5e3ab878f0f8e 0x24521ffc46d1381) (w 0x5f42e6468f8112 0x102a0bec08906ea 0xdcc1b887c907fe 0x1d440be86390cf2)))) (q (q (q (w 0x30e433c417d8c62 0x5f4347867f0766 0x1bfc13c82030c62 0x2b8c21784f682fb) (w 0xece09c836f04f3 0x102e04380891241 0x4e459a8c6d0101 0xb9415d46398816)) (q (w 0x16c195467f8542 0x9a35dcc330466 0x17541f746ff860e 0x7f428683bd04b6) (w 0x16c0a4475198ba 0x16e21981fd085e 0x1cbe3b889170e5d 0x168c45b82631849))) (q (q (w 0x22845cd87510016 0x1faa2d1c8bb09ea 0x2122490c7e707ea 0x27bc3a8416382c6) (w 0x30124dec42f0142 0x20324e0c3530cde 0x1d6416d49cd891e 0x1c9a3acc30511ca)) (q (w 0x1dcc5d588b100fe 0x8ac5ef808280ff 0x13da504c8bb046a 0x2142505c53f194a) (w 0x4cc1d04a0f986e 0x22d41968325042e 0x28c6043808b0506 0x291653e8c2f0f59)))))) (q (q (q (q (q (w 0x1c9c53e80051151 0x124e24988749153 0x282e50584d90a71 0x201c1a182e513d9) (w 0x16d463e49ed903a 0x20e42b88832949b 0x319c4d78c728ae3 0x24d41d04a4f8cde)) (q (w 0x29665f689358356 0x2cd4045805b0106 0x299e638886e94b7 0x2012539c361141d) (w 0x201a543c875132a 0x29cc40d4a89932a 0xb3c3f84a739116 0x3352545c853103a))) (q (q (w 0x1aec2464a9d9866 0x12361bf8139166e 0x1cda35dc54d0b35 0x2a8e286842d18c6) (w 0x58e0b189451241 0x10c44de895f0b51 0x10bc11985111382 0xe8402d831c9243)) (q (w 0x24844b289bd166a 0x168c288842f0466 0xc760be86310766 0x10bc49088b5188d) (w 0x18e43a885a30476 0x2b240ef49bd966a 0x1784132826704b6 0x123454e83bd0472)))) (q (q (q (w 0x29620efc9bd1546 0x168c4f78921116a 0x168e59a86390ea2 0x96c1428ac90e5d) (w 0x8e42f0826504ce 0x2a8c2468a9d077a 0x7f20efc1df0b46 0x77c1f683ef1242)) (q (w 0x322c0be8631063a 0x9a0efc6310616 0xb6c45085350726 0x1634182840d0c8e) (w 0x1bfc16c426789aa 0x2a1c2d581ad05c2 0x77c4ff80b104ce 0x6b6318817d0766))) (q (q (w 0x163420d8043069d 0x30cc3e485ab150e 0x11fc45084ff085e 0x77c26a81ad12ca) (w 0x6b60be86310766 0x8e419288b514b5 0x257c0a442398e86 0x10c4286842f1722)) (q (w 0x2c413382391142 0xecc0ef89ff0266 0x221211cc17d0c62 0x10c0b188771392) (w 0x1634209841b074e 0x19bc544887682c7 0x30cc3e485ab02c6 0x11fc45084ff085e))))) (q (q (q (q (w 0x6b411c835312ca 0x77c26a86310766 0xc240ac416382fa 0x14345cd41598086) (w 0x309462e41ad80d2 0x2e4402d895f0742 0x6b44ff8b350266 0x16c144848c80b7)) (q (w 0x180c318817d02c6 0x77e44e888a82c7 0xc144cb4239910a 0x1cec18388a884cf) (w 0xfc41dd875905ba 0xecc00687550e92 0x2a2a142c17d0bd2 0xc761a9830b8cde))) (q (q (w 0xd3e2f3807f0c72 0xa0634485890501 0x27b4522851d0c71 0x1cec1a78281139e) (w 0x22ac2f4892b07e2 0x335411985d30292 0x5f42f381ad050a 0x1d620a4c1630c62)) (q (w 0x9c16d42858eaa 0x11b427e434f93fe 0x7841de85d48727 0x9c29f88e50a1a) (w 0x120c1c9813b194a 0x99c140812d050a 0xecc0b186890b12 0x147417041e182fa)))) (q (q (q (w 0x1d545d5874907db 0x274c63c89be87e3 0x104c2c785708827 0xc1c16c81cb0c62) (w 0x5f41d983f106da 0xda0f0c1e10292 0x13cc0f583bd074a 0x150429e82e1090e)) (q (w 0xd3c65280270c82 0x58c34483ef03c2 0xfc41b68b3513fe 0x786318817d0766) (w 0x52a096c5870259 0x1a2450584ff126e 0x4b40f086310906 0x28c20a5c17d02c6))) (q (q (w 0x99450841e18532 0x10bc320829b043a 0x1fc2418a0b0a82 0x27fc09c8ca503c2) (w 0xa042c486890c62 0x4b41408047063a 0x1fe0a5817d02c6 0x273c5f88a4f0175)) (q (w 0x524096814b00fe 0x1fe0b1863102fa 0x9f205dc2670509 0x16c1978be90ca6) (w 0x55c27f83bf064a 0x27c26583fb085e 0x4e43e48631165a 0x1fc596809f09fa))))))))) (q (q (q (q (q (q (q (q (w 0x15ac43a412d82fa 0x4b45d289d3126e 0x13fc1df84c10c62 0x13f409c84cb07f6) (w 0x5f403f8b2d013e 0x6ac49a8324825b 0x12dc0788c2918d6 0x27fa0a4c6310946)) (q (w 0x180a0a5c139030e 0x524318873700b6 0x4b44c684c10296 0x16e03f817d0996) (w 0x4b402d85870459 0x5f403f84cb0982 0x7543ae405b8406 0xd4c10087ad14fa))) (q (q (w 0x1c9a03fc37506e6 0xd4c1008773059e 0x1f6a096c37506e6 0xdcc13b414985ca) (w 0x258c47a841106ea 0x25dc318817d0406 0x564096414b80b6 0xdcc3aa800900fe)) (q (w 0x13fc60b407f86ea 0x1fc23f85fb0a72 0x1a0447a814b09aa 0x18c40be820312c6) (w 0x29f203fc05b12ee 0x1cac14085b5132a 0x3400487ad025a 0x1fc2f885e517d6)))) (q (q (q (w 0x80c1b9837512ee 0x5f402d88f512c6 0xfa401b857880b7 0x52e2378578825b) (w 0x160c1f488c70259 0x55e1098866825b 0x2a0b1c5f91821 0x18e40b141ab8bf2)) (q (w 0x79c2bc41e180b6 0xa1c30441eb8b06 0xe45d742038af2 0x18e42fc800d0016) (w 0x7845e14213966a 0x11b462f41e18c62 0x8b60f789e905b2 0x210c40380050fe1))) (q (q (w 0x2241f084f484cb 0x8b44d442678116 0x22ec042886d00b6 0x112a116c1e104ce) (w 0x18c411684ff0bee 0x7b20f0c1e100b6 0xd45c8822d8742 0x13d445d81fd085a)) (q (w 0x99e27b81330272 0x2ecc25f863d0405 0x282419283a103da 0x4cc09c82670c12) (w 0x11b445d84f70c62 0x2c01a426789ea 0x18e42fc8277801a 0x32143394285966a))))) (q (q (q (q (w 0x2ecc1d2844d0a3e 0x1822167c3b918ee 0xa141678a15134e 0x18c459a89a104ce) (w 0x25aa142c05b03c2 0xb3c26980f30c7a 0xf9c2fb84bf098e 0x2cd44d082850112)) (q (w 0x16c0f082670c62 0x99e1f1889483c3 0xa1602d8c771342 0x8fc09c8a150651) (w 0x15ec2bc85ef116a 0xb3e31883b900b6 0x4e45d783a30071 0x15e218ec4f509ee))) (q (q (w 0xc8a01bc0370072 0xc7416783a30bde 0x16c2bd8213006e 0x27fa167c631166a) (w 0x17bc00583298272 0x16c2f6805b059e 0xa2430441e183c2 0xd3e3e48bae859f)) (q (w 0x78402d83b38d1e 0x2040b143e18c62 0x147c14481610f06 0x13f427b844d0866) (w 0x58602d863103c2 0x16c0b0813902c5 0x6aa0b0c1e1059e 0x584318805b122a)))) (q (q (q (w 0x1a41dc896682c7 0x16c48a81ed0392 0x160c0b081630026 0x586318805b07c2) (w 0x6ca0b1c25d1345 0x4ec45d83b9142a 0x2241bf85f7050a 0x7840b086310116)) (q (w 0x8bc19541b380b6 0x160c2fb894084bb 0x16c1bf81ef0296 0x584045808903c2) (w 0x15ec1d941618366 0x58431881e100b6 0x58602d81610bda 0x22ea0d9c0671425))) (q (q (w 0x18e20b1c13b02c6 0xd3c10941e186de 0x1d7440e41e183c2 0x201a0f7c1cb0cde) (w 0xa1633788850faa 0x7bc2bc83e91196 0x60405080cd065e 0x2043c18353030e)) (q (w 0x784043840b0c72 0x5843188cd500ca 0x17e400641e180b6 0x7be1a78b35006e) (w 0x3340f084d30981 0x18e40408783030e 0x1940f780870816 0x584318805b19aa)))))) (q (q (q (q (q (w 0x18dc26c854083c3 0x2043c18181019a 0x18c4043840b0c72 0x52032ccd500ca) (w 0x3453e844f12ea 0x22066c5f91276 0x122c03280cd0bf2 0x160c0b08631035a)) (q (w 0x19602d81e10b02 0x98c0d781e30509 0xd3c09c832b065e 0x16c66a821306a6) (w 0x19411d81610c62 0x6b631c81aa819b 0x18f422881810355 0x160431881ad0c6e))) (q (q (w 0x58402d8065019a 0x20ec55987f480cb 0xa1463a81ff138e 0x6ae3288bd0819b) (w 0x17740e28269065e 0x6b6115827b03ce 0x28c410a8309008d 0xc1c5a141c584fe)) (q (w 0x71406682e105b2 0x13fc192832f0742 0x18c4217822b0a22 0x21c1a781ad02c2) (w 0xf6427f842f0646 0x2ecc01c831d0746 0x18c402d820302c6 0x1d22066c06502c2)))) (q (q (q (w 0x6b616c8c5b0272 0x160c5a384ff0355 0x6cc245832f00ca 0x16c2c081610c62) (w 0xb3c0d689fe8357 0x7161b48608835b 0x71405881191949 0x18f431f8451035a)) (q (w 0x12403281610c6e 0x6ac02d85810b06 0x2ecc59640b1819a 0x16c0b180b1019b) (w 0x8b2058c16100ca 0x13d427e85110272 0xc9400981b3086a 0x2c11a8631069e))) (q (q (w 0x466009899d0272 0x2d1c27f864d17a1 0x16040e480690916 0x4e40f681190b06) (w 0x19402d8be9133a 0x2c400981610c62 0x7cc140830a80cb 0x27fc2bc835306de)) (q (w 0x3419181390746 0x58c01b80cd0bde 0x1942bd81610bc6 0x4e44ce40b180b6) (w 0x2c400985ef0016 0x19602d80650bc6 0x7a4021865114e5 0x2c41a18a728163))))) (q (q (q (q (w 0xef426a841b02b2 0x13fc0f480f703d2 0x3de60b8bd08163 0xf8c1d284690162) (w 0x143409d8085019a 0x11b427a84fd09fe 0x1942fb80890296 0x2c60b0863100b6)) (q (w 0x22ec07bc4ff01ed 0x31dc02d85830c62 0x2c42ee80cb04ce 0x16c03285f70c62) (w 0x32e1f38b2c8163 0x11b40f180f709e9 0x2c42fb86310296 0x3da058c05b00ca))) (q (q (w 0x2c42c186310bee 0x2d1a07bc06500b6 0x2c407b84f508ce 0x1942f6806502c2) (w 0x25e4421406580b6 0xda058c88510fe 0x7d419640378012 0x46647f886a81ef)) (q (w 0x3da0acc3611035 0x1cb450a4161810e 0x2fac00680368357 0x258c02d85ff06e6) (w 0x25d453e403780ca 0x542d780370b06 0x24ec00680090e56 0x17fc318837317d6)))) (q (q (q (w 0x19402d85f512c6 0x16c2ff8064806f 0x6ce4bc8840835b 0x19430081ad1821) (w 0x16c2f5803700b6 0xdd40b0403780ca 0xdd419441618272 0xde0328037035b)) (q (w 0xc142bc87c913d5 0x2eba0e2c58303d2 0x27aa0e4c46d0746 0x7a418281e191e6) (w 0x7be2fd8c1083db 0x7ce004800d0029 0xce004800d0065 0x28ca0fac3430cfd))) (q (q (w 0x2cc21a899d00ce 0x21ec2da888683ff 0x84e2d686108407 0x8ae44187c110f9) (w 0x8ac5f988c513c1 0x19e42f586908457 0x4de09b899c845b 0x1d4c3e184f110e9)) (q (w 0x99e3488130846b 0x204a134cbe90c9d 0x8d64388827046a 0x220a142c92713f1) (w 0xcec415430b8426 0x4e4571431d9106 0x2824547432386ea 0xe861b98c8086d3))))))) (q (q (q (q (q (q (w 0x19c21580810279 0x11ac1d1899c80cf 0x40c3d1413d89fa 0xe962a389d08207) (w 0x109410988a3007d 0xec44ad886311b6 0x21944e9884712aa 0x127c3ce43b390ce)) (q (w 0xa8c26d43bd91b6 0x10f441543e1904e 0x21d41de881a87c7 0x218c28d8810877b) (w 0x161420b43e98062 0x240058c9687df 0xfee19986ae87e3 0xccc1c48247062d))) (q (q (w 0xda41d0872c848f 0xcce0dc8398862f 0x12c420283f30765 0x17f430084e30733) (w 0x2dac46d830c8743 0x20941f485450972 0x2a9447588630f7e 0x17cc1d0430d891e)) (q (w 0xece15484da8743 0x15ba1e4cc870791 0x2e821f4c4bd058e 0x198423e441186e6) (w 0x17f42f98679062e 0xc5e2f9841106e6 0xb2a208c3a1108d 0x2042085c9990216)))) (q (q (q (w 0x105e412841386aa 0x26641df80511245 0x1044300808710c6 0x17f44338865062e) (w 0x180413344118be6 0xc5c1d08411108e 0xc5e19b8a5e84cf 0xc5a133c5f304cd)) (q (w 0x17f413343a18552 0x99c300805a84cf 0x10461da883e84cf 0x13dc27f889705a5) (w 0x17ac1338c110272 0x11c41f742d38bfe 0x25d430883a714fa 0x1cac00a85ad12aa))) (q (q (w 0x11e4006800b0066 0x99c19483ef8bfe 0xb4c2ff81630bd6 0xca62f5840485a7) (w 0x25b220dc65909e9 0x78c0a544258542 0xdd45f581f2887b 0x17fc00483ee83e7)) (q (w 0xdd42f582670652 0xe9439542d385a6 0x340058719091e 0x1e02194c7730012) (w 0xb6018802d16d6 0x1ae445680dd0049 0x25b44a880bc8897 0x151c4d6895512b6))))) (q (q (q (q (w 0x2f659488eb187e 0x151c46483150c5d 0x9218ac847091e 0xc54432444d81c2) (w 0xb405e8846862b 0xb4c412831510ca 0x17ac433886905f2 0x138c3078398817b)) (q (w 0x153421242d3817a 0xe664318811062b 0x184c3088b2b0135 0x184a227caad11d6) (w 0x211a233c2910b66 0x17c43d642d385a6 0x11c6438867b1262 0x15cc16483cd0559))) (q (q (w 0xe6605e839888f3 0x19ec49885f10ee5 0x75c4ad895c88fb 0xd544ed89d1129e) (w 0xa841e0847d1042 0x213442482f10a9a 0x1d1c3db8781101a 0xb4c05e82670732)) (q (w 0x205415085908733 0x21a405e83991096 0xc4c17f81da8733 0x1b6c38385a10446) (w 0xac415786970002 0x18bc15882af1536 0x11c424783e08003 0x251c303422384ce)))) (q (q (q (w 0x274438c42b186e2 0xac4303894706f2 0x88c2a68267091e 0x88c2f888668447) (w 0x2f605e839905a6 0x2f8c5db80090e55 0x21e44a385f106f2 0x251c2f886f68447)) (q (w 0xb4c11180bd109a 0x184205ec39904ce 0x13c440a4223812e 0x2f605e88c28563) (w 0xb4e09c8375064d 0x2b1a189cc870c5d 0x1ab434d844b01ba 0xaa418943998d62))) (q (q (w 0x151c21243e1905e 0xfc600683f08897 0x3042238c79d10f9 0x13ec050447d84ce) (w 0x4e463680811966 0x99c33c8c110816 0x2f42fd826702a6 0x18e413381ee8143)) (q (w 0x11f2050c0a1017a 0x2f42fd80a106ea 0x17ec31c82008143 0x91a0a9c2c306e2) (w 0x1a7c1cc86d10256 0x7be15482cb01ba 0xaa417881d90591 0x218c4128417061a)))))) (q (q (q (q (q (w 0x2044271866b0142 0x13fc1d384a6848f 0x91a164c1fd04b6 0x218a123c0bd0bea) (w 0x23a434b430d8bea 0x14c420c87170076 0xb8c4bd84dd0fca 0xb8416c80cf01ca)) (q (w 0x3ac164876f0336 0x15ac46d81cb077e 0x1c742a288f702ce 0xc33584e31822) (w 0x23ac18681b9091e 0x91c2fa80a1005a 0x99c08d80bd04ce 0x2f42fd8847048e))) (q (q (w 0x28639f86788077 0x21a205ec925094d 0x3401a403b8076 0x2672072c37517d6) (w 0x9dc09c81610026 0x3ae01d826702c6 0x22ac07289ef0069 0x175c119834b1592)) (q (w 0x2413b40e59966 0x204420b82ca8237 0x60c32c84f682c3 0x19e408d83e5098e) (w 0x99c01d89470c0e 0x2094209898682c7 0x3ac0b1899d023e 0x27a45b48bb282c7)))) (q (q (q (w 0x58c5ce8ba9098e 0xec08d89470c0e 0x4f4263416384ce 0x8b20cdc187030a) (w 0x99c08d819b02c6 0x274c2b5422d8076 0x8b41df8863048f 0x60c12584f6845b)) (q (w 0x3ac0b1822d098e 0xec133811b0336 0x218a0b1c5f501d7 0x58c116c3bf11f6) (w 0x2e644eb81608497 0x92c26380cf01ce 0xec13380e50236 0x8b426340e581d6))) (q (q (w 0x46c07280f102c3 0x396133803b02c6 0x394050818702c1 0x3ac133803b0236) (w 0x3962ff80a182c6 0x284075c5f10809 0x584268898c82c3 0x26aa0b0c0a10076)) (q (w 0x1ed41c9416389c2 0x5840b183db098e 0x58607280a10076 0xdc433c846d0835) (w 0x106a0b0c1610142 0x3940b081310752 0x17ec050803b0be2 0x6ac56440e58142))))) (q (q (q (q (w 0x21445d83b9047e 0x11bc050413184ce 0x3c5c080ea82c3 0x28404488950262) (w 0xec0b080e51342 0x1a42075c0a10bf6 0x3ac1b886790be2 0x282072c0e50142)) (q (w 0x21a4072803b0892 0x10d2050c6310077 0x267451c800900ce 0xdc10640678012) (w 0x286050803b01cb 0x8aa075c58303d9 0x17d40504131883e 0xc7201dc03b00b6))) (q (q (w 0x275c189864f113a 0x2032050c48f17d2 0x2134428816189e2 0x58e3a387b71042) (w 0x27f427f832f06d1 0x1d40b241ab925e 0x25b42a785510732 0xab456f4165891e)) (q (w 0xef401f87090e1a 0x6e446d82f112b6 0x220c185827d12f2 0x274c3e9887d10ea) (w 0x31ec5ba41ed91d6 0x8dc40a41ed83da 0x274c01681ed1036 0x19f4300868306e6)))) (q (q (q (w 0x6ac42841ed8076 0x1a0c0f6884d1096 0x25a0f6c03b0cfa 0x24442d7861111b6) (w 0x20a204bc54d07c6 0x25c3e3887909e2 0x30ac591409791d6 0x2fdc11a80971012)) (q (w 0x19f434181ed02c6 0x221a04bc6010076 0x1a0c440867d0356 0x335c04b887b0076) (w 0x21ec44388810b5e 0xec33e8683012e 0x25ec2cf82fe812f 0x12541e783cd08e2))) (q (q (w 0x220c402854d0ad6 0x21443b1887d10ea 0xa9458141638fa6 0x28ac32a80990f96) (w 0x73c1c141ed8356 0x1f1c03e87ff02de 0x25ec24a83cd03da 0x12f401888eb14ce)) (q (w 0x1fda03ec26b091e 0x58c03e884d052e 0x21ec610888680fb 0x1dd41a8824500fa) (w 0xb8c067811f0266 0x1c04170832d065e 0x180433e868315ae 0x25c143828306ee)))))))) (q (q (q (q (q (q (w 0x2fd443a407d8076 0x25e428887d105e 0x22ba0b1c4851055 0xaec2e3854f0aa2) (w 0x274432784470a12 0x123c49b82a305f2 0x20a442589e110de 0x31bc3ab878f0f8e)) (q (w 0x1f4097809702c6 0xec33e86830c02 0x131c2e484be80fb 0x266443a40978076) (w 0x25c1df81ab10fa 0x21c03e8373166a 0x4be01d867d0c02 0xefc097899910e1))) (q (q (w 0x1f41b98b35012e 0x1a0c33e8601010e 0x91c437412f8076 0x2cd404b83bf025e) (w 0x19f404383730c02 0x6ca097c07d0076 0x21f401d81639132 0x5bc085887482df)) (q (w 0x220c154835505e2 0x42e43e882f1036 0x5be41583a1102d 0x153420a8bc718ad) (w 0x5ba0f6c5af046a 0x20a20b7c82b189a 0x7b43ab87c70562 0x4bc085860102de)))) (q (q (q (w 0x1f401d867d0d06 0x12fc26481b28217 0x21d42a6856b077e 0x4be01d887d1106) (w 0xa0c56b832f17e6 0x19f403e810b0c02 0x28e20d9c03b0d06 0xa1c5b481b30262)) (q (w 0x1a0c043810b06ee 0x1f603e803b0cfa 0xec27b813d1931 0x22040d5887a8217) (w 0x19f403e88870d06 0x22042d78cd70076 0x19f403e887b110e 0x8c203ec03b0d06))) (q (q (w 0x6ae2d7892f178e 0x19e20d9c2890cf1 0x1f40d941ed86ee 0x206c150831280fb) (w 0xec33e8851091e 0x321c20f859c8457 0x10bc10f84f917d2 0x24ec09c8323065a)) (q (w 0x21f434183710bfe 0x25a116c03b0cfa 0x4e409d893b07ce 0x1f4116822b0216) (w 0x206a115c03b0cfa 0xc4a116c48f07c2 0x20bc1518851091e 0x8ac0b1803b0cfa))))) (q (q (q (q (w 0x1a0c33e888310fa 0x1c0c4c141638076 0x123c31782ad0dce 0x15342b683cd079e) (w 0x73c2d887fc8457 0x41c40289490a76 0x11a407a830309ae 0x2cd430385cd05c2)) (q (w 0x8ac40d83710e02 0x1f4c01d84e30622 0x123c5f7879b0ec6 0x119c428856b079a) (w 0x21d42a6856d0396 0x20e7c88310fa 0x15b40e7882f0666 0x123c2b583cf079a))) (q (q (w 0x1d8c3e984e310a2 0x21f443a854d0f36 0x326c27a40019106 0x73e1b8846d08de) (w 0x19f40b1812f0001 0x4be03e803b0d06 0xfbc39589790e51 0x7cc45d8beb001a)) (q (w 0x19e4287807d1262 0x58e01d85eb0bfe 0x19e40f9c50f1521 0x58c24042318076) (w 0x58e118807d0bfe 0x8d601d850f1789 0xa841e783cd16e1 0x1bd437880290ad6)))) (q (q (q (w 0x1dcc006800b0402 0x22ec4e982350f5a 0x19e41a9850f00fa 0x8d60b182310076) (w 0x8d410385f10651 0x8c403e803b02c6 0x13d4236875482c7 0x8c43e48163098e)) (q (w 0x1f401d850f0cf2 0x94c1ba822c82c7 0x21442ff86791276 0x24e211ac001045b) (w 0x4bc0b182351262 0x24e4000423580fa 0x8b411a8bf713aa 0x603e812f02c6))) (q (q (w 0x13f426683710f69 0x11b461c8449098e 0x19e40cd811b0f92 0x1f401d812f0002) (w 0xcbc33b811c8003 0x1cac00a85af0c9e 0x1a0c004800d0016 0xcbc169411d8076)) (q (w 0x6b408e412f93fa 0x8aa08ec00100fa 0x1cac2a6856b0b8e 0x1eb400a86f10052) (w 0x24006800b0402 0x289a0b1c3110ee6 0x305a0d6c78912ae 0x31bc426422b8c92)))))) (q (q (q (q (q (w 0x8d62ff811c845b 0x19dc192821f0735 0xd1c475892f0a0e 0x138c2e3864f065e) (w 0x16bc08e845b046a 0xc5443842378002 0x14c211fc03b0d06 0x254c40b424782ee)) (q (w 0x21c42a68001047e 0x8d401d8683046e 0x401d8683045a 0x8de1e683e8845b) (w 0x1ac40b282ad0c56 0x2ce211fc099091e 0x5dc16b424b8b8a 0x264111844f130a))) (q (q (w 0x261412382d682ef 0x19245f481768447 0x21e43c7875708b6 0x21bc425803b0d06) (w 0x408e8235045a 0x1744f28610823b 0x8b6637800082ef 0x8d6415833717e5)) (q (w 0x47401d8683045a 0x2c395422d8002 0x2fca123c00d0012 0x408e822d13c2) (w 0xea08ec03b0d06 0x1a0c11541cf839e 0x11ac27a84ff0002 0x46c09d81cf012e)))) (q (q (q (w 0xec03e810b0272 0x4c427a422b823a 0x46c0c184c10a66 0xec34186490bfe) (w 0x6ac41341318216 0x4c411a85af1646 0x1f4115803b0d06 0x20ea098c11d0002)) (q (w 0x21bc04b83db136a 0x4e408d85ff039e 0x1a0c43c810b0276 0x278413440978076) (w 0x1a0c08e8131012e 0x4324807d0076 0x171c0d686b0812f 0xfc417886570a0e))) (q (q (w 0x1bd401480150b5e 0x17ac48f8353091e 0x80400680090016 0x24c42ff86790ee6) (w 0x47630781628217 0x47449784ff1789 0x47627189310216 0x11e41e682c70979)) (q (w 0x1ac2098c48f055a 0x1ac20b1c5bb0b7a 0x193c32683450a0e 0xab20b1c09902c6) (w 0xa44b68163046e 0x153424786f50de2 0x80400680090016 0x4c20d6c7ad0ee6))))) (q (q (w 0xab41e684bd058a 0x28ac2a682f102c6 0x21345ee8871102e 0x17c43e587930eb6) (w 0x42c4a68931035a 0x1f40008097023a 0x274c657823e8217 0xbc43e3878f0eae)) (w 0x11d90de 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def yy_delta1 : List (Nat × Nat) := [(0,0x1fe0f8075036c0f8079),(1,0x7483981b60ba),(2,4899282969),(3,3758383124),(4,0x6702b813c093),(5,0x6702b814609e),(6,0x67030c15c09e),(10,0xf00610288124070),(11,0xff0610288124033),(12,0x30804c02400e006002900e0060020004),(16,0x7103680e006401c00a004000c004),(17,0x6140c404201d808800c004),(18,47834259382294),(19,0x6b026c130097),(20,0x610288124007),(22,1753095),(23,0x450128054020006),(25,0xce057028813c089),(26,0x6b8308144092),(27,16711901371),(28,0x638308144092),(29,17114595547),(30,0x8400a0030009),(31,0x1500288138098048),(32,0x840120050009),(34,11275534473),(35,13423018121),(36,13423149193),(40,13624025195),(44,0x33204c0160070020004),(45,16711991515),(46,62129655504975),(47,0x7f033816c0ae049),(48,0xd806700e0048020006),(49,0x8a02500e0048020006),(50,0x7f03e41b60bb),(51,0x75036c19c0c205d02b814409e),(53,13691617436),(60,0x32a04e0170078020006),(61,68723235282964),(62,0xff07c03a81b60af),(63,0x7c83c01cc0db),(64,0x61028813e092),(65,0x6102bc144092),(66,0x678308144092),(70,8389492828),(71,68723637944349),(75,0x2020ff07c03a81b6079),(76,1024029),(77,0x71027013006201e00e004000c004),(78,0xfd07683ac1b60bb),(79,0x73032c1900c7),(80,0x1f80f007502e816c057),(86,0xd806702b80ec06e02c00f004000c004),(87,0x1200108070030017),(88,0xfe07803a819007e),(89,0x6d8328174097),(93,0x1f20ce05d82dc15209e),(94,0x2e01480780380190054020006),(96,1946361878),(97,0x6100e206d0260070020004),(100,12483739775),(101,0xf907383841ae0cf),(102,0x1f20e7070835c144092),(104,0x130084037016008803801900b804000c004),(108,59927142178848),(109,5570494493),(112,0x22c03600f006002e012),(113,0x22c05600f006002e012),(114,0xfc07c83a81c00db),(117,0x7c839c16e0a9),(121,0xb604f026012e092),(122,0xd604f026012e092),(123,0x1d40be05d82b814409a),(126,8523595807),(127,0x7e03d01c006402c014),(128,8523538463),(129,0x1300380100058022008),(130,0x3f017c0b404e0170078020006),(133,0x7f83e01d40db06b02ec0f206b),(138,62129655570479),(140,0x7e03800e205c),(141,0x6b833815c09e),(142,0x7503980fa079035015c06e02c),(144,0x1d60e106d832c15809f),(145,0xb604c02100ec05802200d804000c004),(150,0x7c839c1ac0ce0640308152092),(151,0x3fc1b60bb04f81f40e206b),(152,0x31a067031015c07c03801b80cc00c004),(155,0x1d40db067030813e093),(158,0x75036c18e09a),(164,12215058489),(165,0x74039c19e0a6),(168,0x19c0ba05702780f2024),(169,0x3fc1f80eb06d82ec16e0ae),(171,0x7803a81c006d),(172,0xfc05b01fc0f803f),(176,0xd605b01f40f207102b00ec020004),(177,0x18c03e81ac020004),(178,0x3c819c0ae04c01c00dc06402c00e004000c004),(183,0x1e00db05d02d80fa070),(185,0x8d01700b605202500e8038015),(187,0x71036015c0a404f),(189,0x7f02b814803e019),(190,0x7c83981c00db),(198,13691838661),(200,0x1200108078038018),(203,88521290514584),(204,0x7502e80fa05c),(205,0xea06d835c17e09f),(211,0x12a036818c05c02b),(212,56631426277455),(213,0xdb03e81c40d6067),(217,17181958319),(218,0x30a042019804800c004),(220,6912925763),(225,0x1b40b604c01680ae017),(226,0xf907382dc15209e),(227,11544076450),(228,0xe8073832c18609e),(230,69822679687203),(233,6912598057),(237,0x24c03601700a004e022),(238,0x24c06601700a004e022),(239,0x7f03f00fc071),(240,0x1d00e705c02dc1520a6),(245,0xf9073831815e0a9),(246,0x8003fc16e0af),(247,0x1680ae052026010807c03b01c00dc04401e00e004000c004),(249,0xfd070836c17e09f),(250,8389058580),(253,7248511044),(254,0x7583701b60c3),(255,0x1d40db0670308174097),(257,0xfc07c03a80f006d),(259,0x3fc1fa0f007503981c20db),(260,0xe905f02dc152096),(262,0x7e03a81c00ba),(263,0x10107e83e41e0070),(264,0x5c82c4130089),(265,7584178256),(273,0x5780fc06702d015c09c049),(275,0x9501a807803b01900b004401a),(276,0xeb05f02ec15e09a),(280,0x10007f83f41b609f),(284,0x7f03f01e007e),(286,0xc805d02a013003a),(287,0x1f40f206702b8130070037016004000c004),(289,0x5d02d80c4052),(291,0xea06702b813c06a),(292,53879828267044),(293,8389533773),(294,53882311180309),(301,0xeb06d83181880c3),(302,0xbc05d82b414609a),(306,0xfe06402a013007e),(311,0x2000ff07e03ac16e07c),(312,0x4c00e003c01c00b0050020),(316,0xe106d82f817609a),(320,0xf90788384152099),(322,0xff07e03e01d60db06702ec15c078),(327,66524480462884),(330,0x26007001880b8058028),(334,97318457409704),(335,0x7802c415c0ac),(341,0xd605b01fc0ac03f),(359,0xfe07803a819c0bf),(374,0x7e833017a0bb),(375,7248601156),(377,0x2a00710270130090030),(383,0x7903880f8078029),(395,0xdb03e80f8076032),(412,51131250573341),(414,68727060521005),(422,6577381435),(423,0xe8073833817e09e),(435,0x2e013008802c011004000c004),(449,0x6702b811c05c02200f0048020004),(451,0x6782fc1740b6),(454,0xea05b01e40d4039),(459,0xea06d833812e093),(460,0xae052026010807003701900b004401e00e004000c004),(466,7181320251),(469,4899495972),(470,40135932846100),(473,0xea0730148076037),(477,13691822274),(480,3758506013),(484,0x1f80ea06b02e816c07c),(488,0x28c056027012008e042),(489,0x28c066027012008e042),(490,0x28c06602b0138090047),(491,0x7501a809c04c01700b003c01c),(494,69825095983126),(501,0xe6067032018e0c2),(502,0x5b829812c07f),(506,69827377897575),(507,0x5701c00dc06401f),(508,0x7503301960c2),(509,0x62409803d01d8070020004),(511,0x1f20db06b833c18c0b6),(512,0x1f80f0075036c19e07d),(513,15034138707),(515,0x70835c19e0c9),(516,0x2000fd07603701980bb),(518,0x35819c0be05b82a413c09b),(519,0x6d82680fa03b),(520,0x7c03200f0045),(530,6577381431),(540,0x14a02f8168096045),(542,0xe8073833c1520a3),(549,7181361207),(550,0x8b015c0a404f01b0078030012),(551,0x1c40d80570270078038006),(552,0x4001e00e106c03381900a0),(555,0x7002e80fa03d),(563,7584178221),(571,62127574949958),(573,0x150038014409c04c),(576,0x1d40db06702e815c09e),(585,0xfc07303200f8057),(590,53882177216562),(601,45084540559397),(605,32439351566358),(610,0x6c035c18c017),(621,0x7503980a4032),(631,51683221266458),(632,0x1f40f207101d80dc020004),(652,0x7e83841ba0ac),(663,0x2f81680ac04e0170078020006),(667,0x1880108078038018),(715,1040431),(722,0x1d40e606b032017403a),(739,8389533741),(742,0x7803a81cc09f),(744,0x3e01740b404c0160070020004),(751,0xbe05e02ec14209d),(770,876589),(773,0x3fc19c0bf05d02dc15c03a),(780,6912925746),(783,0x7803800fa03b),(785,0x5d02600fe018),(786,53880633581589),(801,4026990609),(802,0xf007303200e006c),(805,0x3100500248110050018),(813,3959873568),(814,0x7f02d807e03b),(815,0x7f03200fc045),(824,6577430605),(837,0x1a80b403e01e00e005802b0110070036012),(841,5839028249),(842,0xe705f02dc152096),(843,0x312042011004800c004),(844,0x312045011004800c004),(845,0x31a042011004800c004),(846,0x7f83f41c20be),(847,0x322042011004800c004),(848,0x32a042011004800c004),(849,0x32204c0160070020004),(850,0x33204e0170078020006),(852,0x6402e80fe048),(853,0x7c03801b80c805e029),(854,0x30804c0160070020004),(855,0x31204c0160070020004),(857,0x32204e0170078020006),(858,0x32a04c0160070020004),(859,3186967),(860,0x30a04e0170078020006),(861,59380809392170),(862,0x31804e0170078020006),(863,3186983),(864,0x1e00ce06102b813c070),(865,5503524889),(866,3187007),(868,3252503),(870,3186971),(874,0x100070836014007d),(876,3219755),(878,8120655908),(880,3350823),(881,3219787),(882,3285297),(884,17047486650),(887,3318091),(888,0x610288124005),(889,68723235242004),(890,0x610288124011),(892,0x7f03c0174070),(893,3252551),(898,0xf006401c00d8062),(905,47832715681817),(906,3187039),(908,0xce05d02b813c03a),(909,4026982436),(911,0x1ce0d706382dc14e09e),(912,0x7c03801b40d404c0160070020004),(913,0x1fe0e706b82dc150079),(914,66523205230612),(921,8389058596),(922,0x7e83c41da09c),(924,15033909299),(930,0xd705f02dc14c09f),(932,0x6702b814e09e),(934,68723436503066),(938,0x6702b813c097),(944,6912925751),(946,0x6b02e80ac033),(948,59930027982904),(950,0x1f00b705381e00cc028),(952,0xc205b0288124036),(953,0xd606702b813c056),(955,0x1ce0e106b830c16c09e),(957,0x7101e00ec06e029),(959,4026941481),(962,0x7803a80fa06d),(966,0xce057027010807c03801b80c8020004),(968,7584145453),(970,0xfe07501f80fa06d),(972,8523595835),(974,7181492262),(975,6174687261),(976,66524614713392),(978,0x5b01f00f0036),(980,4161200150),(982,0xe606702b813c066),(984,3959676954),(986,0x5b026c130097),(988,0x189026010805201c009004000c004),(990,0xda06702b813c05a),(994,0x73019809c04c01700b003c01c),(996,13356228766),(998,68727597318169),(1000,0x2000e106e032413e099),(1004,0x6c035c16e09f),(1094,0xd806702e0070020006),(1095,0x31004e0170078020006),(1096,0x4e02100b804401e009004000c004),(1097,0x1fe0ce04f02600d4018),(1100,0x7383841ae0c9),(1101,1024108),(1102,1024113),(1103,8523309111),(1106,0x3f01740b603e00e0064026),(1107,0x4c02100b004401c009004000c004),(1110,0x30a042011004800c004),(1112,0xce05b02b813c036),(1113,53881573171235),(1115,0x7582f01760af),(1116,0xae03e01c00dc064019),(1118,0x5d02980f0070032),(1119,7181254698),(1120,14832672962),(1124,7584178218),(1126,0x189031804800c004),(1127,6577414194),(1128,7248601124),(1129,6577266724),(1130,68723436617764),(1131,745477),(1132,0xe706b83241520a6),(1133,56631426211919),(1134,3758505989),(1135,3252519),(1136,6912770084),(1137,0xfe04c01f8078032),(1139,8389361723),(1141,712709),(1142,0x4001f20f107083701920a0),(1143,59928887050277),(1144,0x70835c192096),(1146,0x7f83e41c20d7),(1147,843814),(1148,6912786470),(1149,843846),(1150,1884165),(1152,4563820564),(1153,1941629),(1154,68723637968922),(1155,8523489359),(1156,12214804485),(1157,8389533756),(1158,8389533755),(1159,56631426211913),(1160,58830785011785),(1161,8523595831),(1163,1040439),(1164,0x7501f40da005),(1165,0xd806b833c192096),(1166,0x6c035c0ce062),(1171,0x3fc1f80eb06d833817609f),(1172,0x3a01ce0b805b82c0152088),(1174,7248560201),(1175,68727060914268),(1176,0x8003fc17609f),(1177,0xce057029012406e019),(1179,1024092),(1181,0xfc06702b813c07c),(1182,6577340471),(1183,0x3fc1f80eb06d83381760a3),(1185,6174687257),(1186,6174728217),(1187,0x7f83f41e20be),(1189,0x1f80f007503200f8062),(1190,0x8003fc1760b7),(1191,34088618967085),(1194,7584178244),(1196,8389484604),(1197,876621),(1200,0x3b01c00dc064016),(1201,0x7f83e41c20be),(1204,8389484585),(1205,0xe8073831816e0a3),(1206,6577381426),(1207,6174728212),(1208,6174728260),(1209,6174687305),(1210,7584186409),(1211,0x7f83e41cc07c),(1212,7584178249),(1213,6308945942),(1214,5369307206),(1215,14497276007),(1216,6912770089),(1218,56631157776457),(1219,4161232922),(1220,0xdb06502d8130097),(1221,32989107339305),(1222,0x6c035c19e0c9),(1223,30789681315865),(1224,0xf007502d80da036),(1225,6577225769),(1226,7248601129),(1228,7181492294),(1229,0xfc07802a00f806b),(1231,3959832601),(1232,0x7e03801b60c5),(1234,69825095983166),(1236,15033876607),(1238,7584178212),(1239,6912925769),(1240,1040443),(1241,0x1d00b00548298110025),(1243,0x7383601ae0c3),(1244,8523571287),(1245,6912884786),(1247,0xfc06401f00c4024),(1249,14832083052),(1250,0x7003680fa05d),(1253,0xd706702dc15c097),(1254,0x6b02d80a6036),(1256,6577340475),(1257,15705358435),(1258,0x8003fc16e09f),(1259,12483739699),(1260,0x6d03200b4045),(1261,0x3b01c00dc064026),(1262,32439351566374),(1263,7248601161),(1265,13758865594),(1267,0x6382fc1760b7),(1268,0xe705f02dc146096),(1269,0xe705f02e016e0a9),(1272,0x3a01b00d00648310152099),(1273,0x10007c8324152099),(1274,0xea05b01f40da036),(1275,58829375496247),(1276,0xf806702b813c078),(1277,1024091),(1278,68727060914236),(1280,51683154124870),(1281,69825095983174),(1282,0x4001e20ec07403401580a8),(1283,0xfd07582f81760ad),(1286,0x70835c1920c6),(1287,0x1f80d604c01f007c037),(1291,483369),(1292,0x7303580c6056),(1293,0xe606b01580a4032),(1294,6174687309),(1295,0x7f82e80c603a),(1296,0xfe05d02d80fc03f),(1297,0xe706c035c15c099),(1298,0x5f02e016e017),(1299,7181320242),(1300,0x1d00e706b03201840a6),(1301,58830784970802),(1302,68723637968938),(1303,7583957033),(1306,0xd705f02e016e099),(1307,0x6d03580b8044),(1308,0xdb06502e813c092),(1309,58829979541554),(1310,0x6c035c16e099),(1311,0x7802e80fa03a),(1312,0x185029808800c004),(1313,0x7802e80fa05c),(1315,6107578445),(1316,7248314409),(1317,58830449385514),(1318,0x1d40b603f81f40da03f),(1320,3959881757),(1321,0x7503580c6056),(1322,7248355364),(1323,753683),(1326,0x7403981b00d60680338192088),(1328,0x7c03a80f0063),(1329,8120508433),(1330,5503524884),(1332,0x7f03580fc053),(1333,0x189029808800c004),(1334,15033761851),(1335,4899520520),(1336,30788271939592),(1337,0x1fc0fc06b02d813007c),(1338,8523538511),(1339,0x2000f90738324170099),(1340,0x7c835c16e099),(1341,0xfe07c02d80f003f),(1342,0xce05702a013c028),(1343,0x70835c16e099),(1344,1024045),(1345,0x7d01f00ec06402d),(1346,8389492827),(1350,62129588248649),(1353,0xea066032c18e0c2),(1354,0x7c839c1ae0c9),(1355,0x1200108078038015),(1356,6308945990),(1359,50033282621513),(1360,7583932457),(1362,5839142919),(1364,0x2000fd070836c1a00a0),(1365,0x5d02a0074025),(1366,925713),(1367,69825364353097),(1368,0x1840288138098048),(1369,7584178217),(1370,4026941465),(1371,0x7101f00f007002f),(1372,0x12a03500b8056025),(1373,8523571279),(1375,8389484580),(1376,32989107134483),(1377,0x1f20e705b82a4148088),(1378,47833655304214),(1384,671779),(1385,0x5d01c00c803a014),(1388,54429852565540),(1389,59377654890532),(1393,0x5f02ec15a09a),(1396,0x3c41d00e106c032418c088),(1397,5503483929),(1398,0x3e41e20d80680324188088),(1400,0x10007f8284138098),(1401,0xbf05d02d815c09b),(1403,0x2280b004401c009004000c004),(1404,0x2280b0044015009004000c004),(1405,50033617788953),(1406,69825095983159),(1407,5839069209),(1408,1368167),(1410,7248355348),(1411,0x5f02dc14c017),(1413,0x7f02b814809e049),(1414,0x185031804800c004),(1416,0xe106b831816e099),(1417,7248560169),(1418,3758465044),(1419,8389353532),(1420,0x5d02280e0064024),(1421,54431328804884),(1424,3758506029),(1425,8389492795),(1426,7584186415),(1427,5838970909),(1428,47832917016605),(1429,5839134797),(1431,6174760980),(1432,66524480421913),(1433,0x10007e83b01b803d),(1438,51132458631204),(1439,66525017374745),(1442,8389451853),(1444,0x10007083701a0021),(1446,0xd7061028813e097),(1452,32989107314727),(1458,0x7802fc1620ac),(1459,0x4001e20ec06803241600a9),(1470,0x1fa0eb06d82fc17a0bb),(1473,0x10007f83601ae0bb),(1474,0xfe07801c007e037),(1476,0x7f83c41c20be),(1477,4026736659),(1478,0xd705f02dc152099),(1479,56628607336493),(1482,68727060914235),(1483,0xea06b01c40da056),(1486,0xff073835c16e097),(1487,0x3c01d00b805702a414c088),(1489,0x5e828413c098),(1491,0x1ce0d706382b814409e),(1493,0xfe06702b813c07e),(1494,0xfc07303680cc05d),(1497,0xe706b831c144092),(1498,0x17c0b805b829813e099),(1499,0xff067030c17e0b7),(1500,0x2000ff070835c16e099),(1503,56631426162767),(1508,0xea05d01fc0d403f),(1509,7181205540),(1510,0xf007502a00e006c),(1517,0x6b02e80a603a),(1518,0x7803580e0053),(1521,0xff06702fc16e0a3),(1523,0xfe07803a80fc044),(1524,0x7e03c01d406d),(1533,16644489273),(1540,0x7f03f017407c),(1541,0x7f03e0174078),(1550,0xc205f828813e094),(1558,0x6702fc15c097),(1560,0x6581b00d6062),(1563,0x1f809803e015c07c037),(1564,0x6c035c17e09e),(1566,0xba05b01fc07e03a),(1567,4161208337),(1568,0x7002e80fe03f),(1569,0xdb061028813e09b),(1570,15033909375),(1571,0xad05502a414c0a3),(1572,0xf805b01e0076033),(1573,5503483933),(1574,0xf005b01c007e03b),(1577,0x7802e80fe070),(1578,0xc805d01fc09003f),(1581,0xe705f02e016e0af),(1586,0xf007503980e0026),(1588,0x7f027013005801e00e004000c004),(1593,0xe605b01fc0cc03f),(1594,0xfe07802d80e003f),(1596,0x7e02a00f8025),(1598,0xea05b01fc0d403f),(1599,0x7503800fa06d),(1600,0xbe05e02ec15e0ad),(1603,0x7e03a80f8063),(1604,0x7502a00d8044),(1605,0x7e03c01d407d),(1616,0x2000f107083701ae0c9),(1618,10805797016),(1619,0xe106c832414209b),(1622,8389320781),(1627,6913015815),(1635,0x1f00ce05f82ec16e078),(1636,0x5f02e016e027),(1638,0x7f03e813809803f016004000c004),(1643,0xf805d01f40f006c)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready1 : fits4 (runProg 6 (evenMask 217) (yy_bank0,get4 yy_bank0 0) yy_prog1).1 yy_delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank1 : Store4 := carry4 6 yy_s2178986 yy_delta1
set_option maxRecDepth 65536 in
private def yy_prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b6178824b047d 0x21e42e3811d1095 0x253440a80010be2 0x1f449882470bfe) (w 0x2622085c10b012e 0x30e423684c7099a 0x42c33c811b0f92 0x1f401d8931129a)) (q (w 0x1924050410b812e 0x2edc5f180668143 0x19e42f580a113aa 0x1f400080970216) (w 0x21344ea816080cf 0x1d1c3db87731042 0x25c03e85eb00ce 0x209a033c0010216))) (q (q (w 0x4c451540a18766 0x30fc0b180a10a9a 0x123c17888eb154a 0x20244fa8b228143) (w 0x28633c83530142 0x20341548355062d 0x1202050c0a11042 0x19c050811d93aa)) (q (w 0x4085809700fa 0x5942f5886e80cf 0x23c4738a830a0e 0xe34278835510f2) (w 0xaa43e3878f0eae 0x91c41489d5102a 0x25c03e80671096 0x46a033c0010216)))) (q (q (q (w 0x1f403386790336 0x17c42004067812e 0x603380010c92 0x1a0c440812f10f5) (w 0x19f4443807d13f2 0x16bc66b80010076 0x19f444386831102 0x19e000887b0076)) (q (w 0x21ec2f58b951101 0x24c44168231110e 0x403e89f900ce 0x25c5158872812f) (w 0xaa4427848f10f6 0x24c441689d51032 0x403e89f900ce 0x25c0cd8678812f))) (q (q (w 0x403e89f900ce 0x17fc0d5887280cf 0x17fc103803a80fb 0x25c03e8886812f) (w 0x443d80670c1e 0x1f42f8888080fb 0x6b2000c0670002 0x131c3b980678b8e)) (q (w 0x1bc401480150072 0x243d688b10dea 0x249c49d800d0eaa 0x562fe85f5127e) (w 0x2014c90d1011 0x111c4b840398bea 0x6e40f7807d888a 0xe0c54c810500ba))))) (q (q (q (q (w 0x7640eb80df01ba 0xaa459488a50596 0x20bc247835505e2 0x21443e987630f36) (w 0x209a04bc81b10ea 0x1de43d7882100ce 0x2a434540678e82 0x23c18c831b0346)) (q (w 0xd5419e89db12c2 0x2861788067066e 0xa405082a900cd 0xa62ca866b012e) (w 0x132429981fd07d5 0x19e01d84c1098e 0x28617884bb105d 0x4840768c470069))) (q (q (w 0x1fcc2fe85a70e32 0x33c16681cb03aa 0xbc401d80b30866 0xa403388270542) (w 0x1a0c33e801509c6 0x33c17884bb0076 0x19f400a802900ce 0xd6271803b0d06)) (q (w 0x1d52054c183081d 0x206c40480a90bfa 0x138c0148067006a 0xec341867d002a) (w 0x2a0c2838164806b 0x220a047c08f11ce 0x5401c803502de 0xec33e86830002)))) (q (q (q (w 0xe62fe8152806b 0x1dc146822305e5 0x1b1438a870b06d6 0x92c04c86ad0d5e) (w 0x17f438c81670b8e 0x1de3d787410cd6 0x25ea054c0a30de5 0x22b405480250a62)) (q (w 0x18bc35685510e2a 0x1de43a0866b0496 0x2ca438c81670f5e 0xbca054c1b90b8e) (w 0x243c357809b0e16 0x2a4315824b11b6 0x59c2e382f91652 0x2f6c413871900ee))) (q (q (w 0x1de43d7882f1042 0x17f42fa82c30e82 0x72c583897a80ef 0x138c46d856d020a) (w 0x2a61bc81670cd6 0x2a41ab828d0f41 0xec33e879b0fa6 0x21d4428893b0a8a)) (q (w 0xe403b85fd0bea 0x2434271803b0cfa 0x19f401c84e300ee 0x2ce01d8001006a) (w 0x17f42fa89cb00cd 0x401a80b300cf 0x3b600686c08167 0x18ac2b68b590151)))))) (q (q (q (q (q (w 0xcdc07682f90c32 0x220c3e5879310e2 0x19c059884d1056 0xd401c85f50bfa) (w 0xec33e86830002 0x27c201ac0010bf6 0x2df4334403988fe 0x7cc01d4067813a)) (q (w 0xa2c181821c813b 0xbfc1c481b114fa 0xbe4598889302a2 0xdec01980170662) (w 0x27438c80090016 0x19e41a980670006 0x143c0d985f503fa 0x27407685950076))) (q (q (w 0xe2f281b30cf2 0xc2fe81530029 0x132404f40338c1e 0x19e26084c709fa) (w 0x19e40d980cf15e6 0x9bc40d80970142 0xec2fa866b09c6 0xa44868076812f)) (q (w 0xcc04b85f509c6 0x61403340298006 0x19e40d9811b030e 0x17d401480338076) (w 0x52014c001006a 0xc2fe81530bca 0xa42f28882802b 0xe00080350006)))) (q (q (q (w 0x313415482f1011d 0x2134438882b102e 0x17943e587930eb6 0x562fa80150066) (w 0x17f44ea85e501d9 0x19c00a800280cf 0x17ec00080350052 0x17f414240038002)) (q (w 0x2b200ac0030002 0x1f3c3cb875f0b7e 0x22042e388731102 0x242c440402982ce) (w 0x221c3418035866e 0xec33e8015105a 0xa444340158006 0xde404e882d1032))) (q (q (w 0x17f42f289f906ea 0x17d4019884f0cf2 0x17ec00180150002 0x23d41e440018002) (w 0x16c01b85f50c62 0x13f2001c03b0002 0x20a441585af1862 0x287c02d85eb0bea)) (q (w 0x24b200ac001006e 0x2fa459140298a8e 0x18045798003002a 0xdc31885eb12c6) (w 0xec000805b0bea 0x180401b85f5023a 0xec340805b0bfe 0x5ac16540018002))))) (q (q (q (q (w 0x18c255400382da 0x18c40fa888a802b 0x207418487f1018a 0x22744424033860a) (w 0x222c43686890077 0x19e01986470c62 0xbf415380b90579 0x1244247884480ef)) (q (w 0x25e53484aa811f 0xa9c45683410d59 0x2763178ad10582 0x21aa050c2a1119d) (w 0xe541e840a9938a 0x2ce0f488d8815b 0x30a05cc6311115 0x23ec41340c38b82))) (q (q (w 0x41626584c081db 0x2812085c361101d 0xed4420411b890e 0x4860e18844823b) (w 0x4be42f85b510b1 0x30f2098c7951115 0x23a0a8ca210cba 0x31520a9ca690002)) (q (w 0xcd41fd4161876a 0x596210859882c7 0x14e42a0815d032d 0x5b652e808902bb) (w 0x87c05b81af1839 0xa8c0d883190576 0xb441a986dd0662 0x18b417e82ba82df)))) (q (q (q (w 0x12642a9862e830f 0x13542c38ae88337 0x6ae1da89808347 0x6b62fa8547048d) (w 0x9c20d8c259042d 0xb843b8418f831e 0x1d24337835306c2 0x3400580090eaa)) (q (w 0x6b42a287ac8387 0x43de84910c5e 0x2400b81c31756 0x70c5d5800d0016) (w 0x2e2d6883a8013 0xdfa006c3b50fbd 0x285c3fc40178116 0x70e1bc8008835b))) (q (q (w 0x73e40e89b91019 0x220eac5fb0011 0x75e1bb83790bfe 0x137a0ecc52310bd) (w 0x7be29f853d0912 0x7ce2f785ed0011 0x22010c14f0041 0x20604080850106)) (q (w 0x131c26083df09c1 0x17dc2fc80088107 0x7040d88c46810b 0x7062a7849c8363) (w 0x220fac23b0655 0x17fc33c837506e6 0x806568869a83fb 0xcac192818506fd))))))) (q (q (q (q (q (q (w 0x81e15a84ac830b 0x1aba10ec36d0451 0x5a111c697075e 0x2efc30840178112) (w 0x6040bf82e08453 0xb040a78af68457 0xbf4003855d00ee 0x18b4010422d818a)) (q (w 0x170c11684ab167e 0x272010c0c505fa 0xaf422283b10c5a 0x15144ca8563162a) (w 0x2bda04ec2f5037a 0x1c16082a70682 0x22116cb15057a 0x14e2118c5e70bd2))) (q (q (w 0x28a211ac61d0c36 0x60c07b42378026 0x274207bc9e705c2 0x151c07b883102a6) (w 0xc0c5da40f790fe 0x4c2f180f68477 0x15e41f281f30bde 0x78207bc57f03d2)) (q (w 0x5ba0f0c1e90afe 0x4f4430416f85c6 0x279c0b78830827b 0x15fc2bc814b069e) (w 0x784182888903d2 0x125c09e40f781ee 0x3c40c18853097a 0x33c2bc83bf03e6)))) (q (q (q (w 0x178c0f480f705c2 0x275400440f78afe 0x150a09ec5fb0bfa 0x14a421c416f89ae) (w 0x89437586ef00f2 0x1de403c418388c6 0xa8c41840798f5e 0x2d605a808083c3)) (q (w 0x70a11fc35b1045 0x70e2f889470be6 0x91e04480870c19 0x20d2125c10905bd) (w 0x604228425392f2 0x9a61b0838884cf 0x722135c3750011 0x11b430483f9010e))) (q (q (w 0x2fa4327886a8393 0x421581c884df 0x9c60a8866e8393 0x13544f4827780ce) (w 0x4032812d01ea 0x16c2c18081087a 0x3cc182821a81eb 0x132c46c84c1008e)) (q (w 0x2040f1858301ea 0x115c43540f380b6 0xb3c04380f304de 0x20421e860904fe) (w 0x18c42c1800100ca 0x21c30440f380b6 0x16c00081c50112 0x18240448a3881eb))))) (q (q (q (q (w 0x160c0e4800100ca 0x324058412d80b6 0x19409681eb07b2 0x402d80f301ea) (w 0x44044813681e7 0x245d383fe8023 0x392008c00f0022 0x32c1cb40e58c62)) (q (w 0x39426584c10197 0x1fc2079c0f300b6 0xbdc37940f58c46 0x3d41e489d7018a) (w 0x19431880f301d6 0x21b2079c05b0002 0x160c000806709aa 0x3ac06440f580b6))) (q (q (w 0x3d402d800100ca 0x4b6349885281eb 0x54433787f10cbe 0x8dc12f81c6826f) (w 0xc140f48ac31252 0x19407a8047026e 0x3d602d85830002 0x191c09bc4cb0419)) (q (w 0x3d42c186310c42 0x3cc000806500b6 0x2ecc09b84be838b 0x403286310022) (w 0x78c0f3801180b6 0x4de02d80f501d6 0x132c26080cb0199 0x1302065c05b01ca)))) (q (q (q (w 0x4032864103fe 0x86c0658013087a 0x4dc02d80f50b06 0x4dc0d74013808e) (w 0x4032829b0482 0x71410580f30532 0x4c14c80110026 0x16c07a80eb01e6)) (q (w 0x4602d80f5152a 0x21b4408889f1049 0x9da009c00100ca 0x4032801309b2) (w 0x3ac008805b0b06 0x18c4441401180b6 0x22145c2866e8027 0x29e4066c8170197))) (q (q (w 0x39447a886681cb 0x19242fa8c8a81cb 0x205c06580f38026 0x216c0328c528197) (w 0x220c253850300cb 0x2f7441e83b50c62 0x394065830714ee 0x32e10780f3110a)) (q (w 0x32c44189fb00c9 0x4a032c0f3110a 0x1fc42d40cb8a06 0x4a03fc0650196) (w 0x246a009c07f126e 0x148c155407f8992 0xdd41b981d48197 0x752079c96301cb)))))) (q (q (q (q (q (w 0x222a07ac5fd06f2 0x4c3f5413782b2 0x149406f897a82b3 0x6be2488a9e81bf) (w 0x71644581370cdd 0x71e3f18b170fdd 0x202007c00f027d 0x3bc040413b8276)) (q (w 0x20609a808081df 0x592033c00100cd 0x151411441358a9a 0x5961728268827f) (w 0x15842af81b70445 0x1b7c0ee41c9919a 0x2bdc127801883ab 0x19f409e41e7961a))) (q (q (w 0x3b61df80ec827b 0x7ae314862d0491 0x7fe15380bf0579 0x1da2105c2b50c5d) (w 0x158c5e5872104ae 0x2c4a106c2fb1492 0xb0457b862b04ae 0x83e17d8725057a)) (q (w 0x94415c81b50031 0x2b4457b401984ae 0x1d043d787790032 0xec41da81ff03d6) (w 0x152c0f38ad88033 0x83c06280190ac2 0x1ebc3bc820d076a 0x6617d81ff0e82)))) (q (q (q (w 0x6d63188a3f105d 0x79e3188937105d 0x8f426a84890a71 0x1364323420d8d12) (w 0x1a242bd820d060e 0x16c07584ff104a 0x18c441785031046 0x6d60f381b51012)) (q (w 0x19e41bc85f10e31 0x26b20f3c8090be6 0x1de44b8896f005e 0x836414882b0f5e) (w 0x14041c78afb0135 0x2bc43ee81410602 0x14fc29c818b09ae 0x11a42d2820d09fe))) (q (q (w 0xde438c845b0bfe 0x1de433c835301ea 0x209440487410f5e 0x20ac00088230962) (w 0x7b40da882d03ce 0xa9c34c418b9012 0x79e35783c11896 0x170c19f81bf15b5)) (q (w 0x72405f84aa83db 0x79c02a85c1076e 0x2b442cb8101111e 0x1de40f3c1ed14ea) (w 0x2f6c41887410f5e 0x20b441582f90962 0x31a2106c1b50316 0x76c47c420f968a))))) (q (q (q (q (w 0x1ebc03c83830dbe 0x18bc15385970e82 0x236c2a2810115a2 0x62c418848f0a8a) (w 0xec406387b880f3 0x223c222809d03fe 0x15140e989950ac6 0x1d043d787791556)) (q (w 0x151446d810103ee 0x62c41882f900f2 0x6203cc1b5105a 0x111406384a5126e) (w 0xb0456c8b130ac6 0x2bdc59e84a68447 0x2f6c0ff8ad10032 0x88c1a1833f0682))) (q (q (w 0x1ebc3bc87f31556 0x2aa200cc4b10e82 0x148c40f88230912 0x151c54c88d30c66) (w 0x7ba111c8311052 0x19bc28781610fa2 0x148c15a88230956 0x2f6c3198a9912da)) (q (w 0xefc2a3822b0446 0x15e4414814b0e32 0x7a42f1857f0bde 0x183c25888250032) (w 0x62c418820d05f2 0x209c40481b5105a 0xf4c25e401980f2 0x170c0dd8a5480f3)))) (q (q (q (w 0x5863388a1c8297 0x19e20ddca7f0fb9 0x83630085ff0c16 0x209c111c54d119d) (w 0x208c0e185eb13ae 0x155406842298002 0x133446783c10fba 0xb2c51d818108a2)) (q (w 0x20244eb838706f6 0x208c3a087af0ef2 0x34617c83530002 0xa941538505114d) (w 0xf0c24888cf1286 0x209c3ee854d1332 0x2a34068820d1772 0x1de4114882b08ce))) (q (q (w 0x208c41487410f5e 0x6cc34e881f0002 0x124412140d18cfa 0x83600088230367) (w 0x1f244108a0d01a1 0x83416183790316 0x18c4416867d0cf2 0x2b42068c8290a8e)) (q (w 0x258a0c5c1b703d6 0x9c441840f581ea 0x140c411800103d7 0x83416181b4841b) (w 0x20bc49b8631105e 0x140c52141b58c62 0x83600086831046 0x1ebc3bc8a811999)))))))) (q (q (q (q (q (q (q (w 0x32b453a866f0e82 0x8a410688308453 0x83641088250032 0x2094404813d01a1) (w 0x123c17c81e68453 0x79c343882a83cf 0x1d043d787790032 0x20c441281b5105a)) (q (w 0x83441780198452 0xb0c0f541e79042 0x10942a388290bea 0x295c57c41eb9042) (w 0x2c62106c96f094e 0x7ac0f342298ab6 0x79c44c882483cf 0x3b607684be83cf))) (q (q (w 0x7ae41284c903ce 0x8de0da86490c65 0x15145ed893d0031 0x7ac41081e7104e) (w 0x3f200cc237105e 0x61c0dd40fd8a52 0x12ac2578bdb029e 0xed4063882d1012)) (q (w 0x53e0da8019103e 0xbac1508ad3095d 0x53c41241bb818e 0x6440f83b50376) (w 0xf20a7c1b5105a 0x110425783fd018a 0x290435386ad088e 0x24b40de81bf036e)))) (q (q (q (w 0xf61da86290ac6 0x10fc0e48a490c95 0x158a0ddc057088e 0x1ab458681e78416) (w 0x209c2f1882a83d7 0x159c41485450b86 0xed40df860511a6 0x6ec0f58019103e)) (q (w 0x129c57584ab017e 0x207c0a783b5007a 0x1d043d787790032 0x53e0d4866c8033) (w 0x1ab406181bf0acd 0x7ae14d8b668353 0x212a105c50312e5 0x83c43742378b6a))) (q (q (w 0x83e2da85cb0f8e 0x9e211ec5b510dd 0x3c40f942418272 0x4bc1208bc88493) (w 0x19bc4dc8c7f06a6 0x17ac09881f30b6a 0xfb2120c6490f0a 0x90411b80f10aee)) (q (w 0x1e142f5813103e6 0x3c4263424f8c92 0x1e140f98241046e 0x29343374237849e) (w 0x8dc3c285eb0262 0x8f611e82378c92 0x83a120c48916cd 0x274c11e8cb71232))))) (q (q (q (q (w 0x8dc02d420f846e 0x93c4fd812e849f 0x114c29c424f8c92 0xd943374251890e) (w 0x274c04c814f041e 0x662107c23d046e 0x17c400485031262 0x409786830be6)) (q (w 0x1e14324820f0262 0x8440b6412f98fe 0x122426a86270c8e 0x9ac33c41318b0e) (w 0x66634081fc82db 0x277a107c63110a1 0xed451b4211849e 0x211426a88330a06))) (q (q (w 0x83a11bc4cb0002 0x285c0da420f8996 0x93e06287e2847b 0x20ec3f489331029) (w 0x2114488885884af 0x9a63248bad0a06 0x2a12108c2111091 0x441d88350b5e)) (q (w 0x21ba135c4d501e6 0x9ac134892f04ae 0x1364335815306e2 0x132c4b180f30002) (w 0x20ca12bc4d50332 0x132c07982570422 0x20f2079c4d50332 0x3cc4268871135e)))) (q (q (q (w 0x17c40cc84d50996 0x258c1ba83730012 0x83c318849281e7 0x3ce0cc80f309aa) (w 0x54c07985450485 0x1f9a107c4cb0cd6 0x1364107883915fe 0x2c8c4a5420f89aa)) (q (w 0x17c45f489d3036a 0x2407a80f309aa 0x258c107837706f2 0x1d944cf420f8c62) (w 0x6d410784d90fc2 0x22e2107c4cb01e6 0x1fba108c9d706a6 0x3425385030c62))) (q (q (w 0x135426c80010fc6 0x3633584cb02a6 0x202c407820b0f49 0x19ac0a980010c6a) (w 0x132c11b88508417 0x341748210846f 0x132c318820b046e 0x75c079896309aa)) (q (w 0x30b2006c20f12c6 0x60436a40f38512 0x3d42fa837b12ee 0x258c144800d0d02) (w 0x23d40a984da81eb 0x3d40da82a30cd6 0x30dc4f9899a8417 0x18d43d2885110fa)))))) (q (q (q (q (q (w 0x23d4340808d0c62 0x14f427f863117d2 0x17fc004818106f2 0x1a0407a820b0bd6) (w 0x258c1448353001a 0x57444e8012811b 0x25dc004847f0be2 0xa24046819906ea)) (q (w 0x4e006868112c6 0x4bc0c089c30a79 0x1a042f885e50012 0x99a046c289001a) (w 0x227432240f58112 0x3d400485fb025e 0x1a0433c8289011a 0x2364bb8013001a))) (q (q (w 0x17fc4b180f50011 0x1a0404685eb0c02 0x6d2006c013001a 0x7f2009ca6d006e) (w 0x2aec35c408d8cfa 0x161449440f581fa 0xdc30f81b48333 0x178c00841fd938a)) (q (w 0x4c4e2817d03fa 0x130a009c4cb138a 0x34c44840ef81de 0x9441dd40d381ae) (w 0x1140d1841d073e 0x1224344858709aa 0x35e0878540808b 0x1a24323848915da)))) (q (q (q (w 0x5f602284d50b0e 0x23041cf80d70345 0x1a2432380450912 0x35e0be84d50b0e) (w 0x23b4087818d0345 0x161c344864701ae 0x1160be804509aa 0x11403484551409)) (q (w 0x161c344848902fa 0xdbc1b68008808b 0x18c411c40d7864a 0x183c01d410f808a) (w 0x1364132403b8172 0x197c4c040b9821e 0x5f643b810f100e 0x99418387331039))) (q (q (w 0x191c08786311116 0x2e40be81bd0af6 0x201c01d88850d12 0x32c085403b90da) (w 0x1f6205cc66d0cde 0xb840f88009099a 0x2bdc25340cb81d2 0x22ca087c62d054a)) (q (w 0xc0c013417d8a96 0x636075805a804f 0x1dac39885490401 0x1d320d1c2a30c5e) (w 0x1b3c373812b034e 0x1bc036804b0346 0x68e151862f1646 0x68c05f8559057d))))) (q (q (q (q (w 0xcec2818b230c5e 0xbac3d541a38546 0x12843db82bb14fe 0x2cc43d181a3091e) (w 0x68e3df833b0546 0x1e9c075865b0f55 0xcec15182bf037a 0x1920fec05b0126)) (q (w 0x1e9a032c281121a 0x3143d18065142e 0x68c3e7805b03fa 0x239c28187bf0f76) (w 0x227455a815880cb 0x71a0acc2a30676 0x19240d688550502 0x178c02d41a38676))) (q (q (w 0xa8c55a8b170346 0x226c0ac812f0676 0x68e039812a82b3 0xce2c480330c8d) (w 0x22420d6cb1710c1 0x4ba0e3c7970ebe 0xd20fecb230bca 0x2ae201ac1fd02b2)) (q (w 0xa8c18d874d04ea 0x2c5c42d42018676 0x83e55c8a2c8417 0x23ba108c07306b2) (w 0x294108812b09d2 0x1bac10589fd0402 0x95435186b50da2 0x237446a82bb0672)))) (q (q (q (w 0x1944223803505f2 0xa8c00081fd1646 0x69a01ac0650676 0x5c451689050346) (w 0x128405f862f0256 0xcec3288b230546 0x1bac11385030132 0x2b4435186b50da2)) (q (w 0x6c03282a31502 0x19440a68b23088e 0x165419d82bf0676 0x12841518b23025e) (w 0xa8c19d82bf0ca2 0x45c26b80488133 0x22f431740498226 0xcec3288b230ab2))) (q (q (w 0x83a089c2a30132 0x2ac095807302e2 0x1b441518959044e 0x7435a86eb0d46) (w 0xcec328844700ca 0x13a404c8b2304aa 0x67c0a285590c5e 0xa8c1ad8a2d120a)) (q (w 0x2c8c19d86510132 0x222417c8112803b 0x7601a8159003a 0xd602d858300cd) (w 0x21b401d86890065 0x1fc4265812c8067 0x77c44282810066 0xec32f886d0c62))))))) (q (q (q (q (q (q (w 0x135401a81ac8067 0x21b4318888b0686 0x1f2a019c0330076 0x18c43e74035955a) (w 0xd0c17a86428077 0x19e31887d280cb 0x1f4a039c4ff0cd1 0x190a032c63100ca)) (q (w 0x33c08140998686 0x19453187ce8157 0xb6401382e080cb 0x7a458087c4804f) (w 0x12c02780650f4e 0x1b4037804d00e2 0xb8418180aa8207 0x1e9c048809305b2))) (q (q (w 0xe3c1a9810300ca 0x24617c80950126 0xd4c1b08b890fad 0xbe404a8093071e) (w 0x5b2048c0910f56 0x1a0c049c5f30be2 0x1efc0488034812b 0x2ae0c985428123)) (q (w 0x190a01dc0910075 0xec3e9834305ca 0x1943d380eb0f56 0x1f2a081c0910f9e) (w 0xfd43e9411387ea 0x162431881178f96 0x3426587d70c8e 0x1f1403287a70f7e)))) (q (q (q (w 0x1c4025804f0206 0x1f3c036806f009a 0x45c3eb412d8122 0x1f1400686850d12) (w 0x1c4025804f0206 0x1f3c036806f009a 0x45e3df812d0122 0x19c08b82e30131)) (q (w 0x1f5a033c0910f9e 0x2443e7800d15fa 0x44a04cc0670f6e 0x1eac18286470d12) (w 0x1f1403287a70132 0x1c4025804f0206 0x1f4c036806f009a 0x1f3c00687d70076))) (q (q (w 0x162401a403b8122 0x2443e780650f4e 0x26143d940358076 0x1f5c291803509aa) (w 0x1edc04887cf001a 0x13c08187c500ce 0x1bc02680710096 0x16a01ac7bf00da)) (q (w 0x1eec04887cf0206 0x4143464035806a 0x18c426980e70c8e 0x2e401b80c88077) (w 0x17dc004803b0097 0x214201dc0330bc6 0x227442f881b15fa 0x160c184803a809b))))) (q (q (q (q (w 0xee07585f50bf2 0xd0c05a80b70575 0xdc62189d710d6 0x462027cb4d0292) (w 0xa7c4d940658152 0xd0c0f181b10572 0xdc02789d710d6 0x11c0a485f900ca)) (q (w 0x18c40668583152a 0x2e7a027c0eb0bea 0x5fc0f184510c76 0x13c2658105169a) (w 0x2a5400480470bc6 0x17e42c183e507ce 0x283c40d40678076 0x1b60da815102b2))) (q (q (w 0x33403680370099 0xec03385e30066 0xee31885f501d6 0x3ac2fa804b0065) (w 0x13c4d0825a8097 0x12fc26584d300ca 0x3342fb80090096 0x3ac2fc803b0bc6)) (q (w 0x214201dc6310bea 0x18c442e404b83b2 0x22406b8184809b 0x151465b404f810e) (w 0xb6258802c80cb 0xc444c8a6f0ef9 0x1e04032878b0056 0x20b2015c787005a)))) (q (q (q (w 0x321c4df402d9892 0x112032cabf0063 0xd435640678502 0x1be01a86ae80db) (w 0x1a8a02cc03500b1 0xd43594071806a 0xd435240918056 0xac35c40998056)) (q (w 0xd435e40b7806a 0xd444740b98056 0xac45640cd8056 0x40e015869a81cf) (w 0x1a7a082c02b0d2d 0xac35041138056 0x46601588cc822f 0x29aa096c02b1481))) (q (q (w 0xd41c1412f8056 0xac01a8062828b 0x5260158b0c80c7 0x48e01580350245) (w 0x5b601a802b06cd 0x5c601a802b0a5d 0x18601a802b00c1 0xba0c9c0350ba1)) (q (w 0x8a017c0350056 0xd404d40238056 0xd4390409b8056 0x69e01a878c8347) (w 0x2f20d6c02b089d 0xe6205ec0350056 0x520d8c02b006a 0x2bda00ac0350056)))))) (q (q (q (q (q (w 0x8b20ecc02b006a 0x2720efc0350056 0x223204ec02b006a 0x30a0f1c02b006a) (w 0xd401040c3806a 0xd40b140218056 0xac01a818282c7 0xd401581c88307)) (q (w 0xd4015820c8393 0xac01a80f483fb 0x6a601a81a881eb 0x34e015803501a5) (w 0x6ee01580350375 0xf601580350079 0xae01a802b021d 0x1b201ac035038d))) (q (q (w 0x39434e410f81ce 0x71e47b887681cb 0x2d2100c0b71561 0x176433440b585aa) (w 0x2e446f81da8417 0x18c449b885e841b 0x84648b880e841f 0x216c1408aff0fc5)) (q (w 0x34019885f07ea 0x4c2113c20f0152 0x12c411388351206 0x216c34482810ad2) (w 0x34019885f07ea 0x842098c20f0152 0x21140098647060a 0x216c2c486890262)))) (q (q (q (w 0x34019885f07ea 0x842009c20f0152 0x2a4006803301d6 0x1340098857041e) (w 0x18d402640138c6a 0x4c4b487f8809b 0x2a6026885910be 0x215c02281ab1069)) (q (w 0x215444e885b0bc6 0x217c05480130ff2 0x8fc3374013809a 0x86412f821a809b) (w 0x4c60e081a68153 0x43a08bc11703a9 0x332087c0bf018e 0x3443541a78db2))) (q (q (w 0x6ae44c805a801b 0x16601f80590e1d 0x15140e0c8cf0025 0x206c150887500b6) (w 0x334550806e83ab 0x14a4293833f0682 0xa4c48986ab02ca 0x4dc01885e31106)) (q (w 0x6f411e80370026 0x206c3b182a105ce 0xc60ea800d1116 0xa840088c870381) (w 0x75401888050076 0xdc11e40119036 0xc6008818d100a 0x124408e8aeb0fdd))))) (q (q (q (q (w 0x29e401dc0310026 0x222c43a805f10a2 0x3401880131082 0x4de00880eb0022) (w 0x4dc43e8c7900c9 0x43c17a83ac80cb 0x158c1d5814b0a96 0x4743b188831542)) (q (w 0x21d208ec841100a 0x214402589850bc6 0xc4420800d1116 0x31e408e8a7900ca) (w 0x46008803b026e 0x3400989b91115 0x34604403190a2 0x272018c031006e))) (q (q (w 0x1e4455083b1021e 0x21d456888e10077 0x6ac00984910ec6 0x31e444188050062) (w 0xc40088a950022 0x19600681c48097 0xa8c417898d0175 0x3ac43a87d91376)) (q (w 0x4c248804b00ca 0x4401884cf0356 0x24f440d403190d6 0x21d42a28045060a) (w 0x191c02d80130922 0x4434484d50b0e 0x29ca025c86b0062 0x19c0228a9501d6)))) (q (q (q (w 0x44018804b10d6 0x5640da400d801a 0xc649e88108023 0x11605281430251) (w 0x4401b89fb0025 0xde034811a8023 0x3ba025c0a30595 0xf7c2be896b136e)) (q (w 0x196037853680b7 0x216202dc4c900b5 0x19e2d585cf0052 0xa94073834900d9) (w 0x3144c780770582 0x8a4317406985fa 0xbf425484ab0566 0x6840734077818a))) (q (q (w 0x1b403b82bb1582 0x142428382fd0b8e 0x12ac1d880c50952 0x4c42e80c50e96) (w 0x1dc1d8806880ef 0x12a428485070e96 0x4c42e80c50956 0x18bc2ac864e80d3)) (q (w 0xd7c001838a80ef 0x3ae0bc897a8177 0x38c14a86e50d95 0x2bc08986d681df) (w 0x1c4c0ce80dd028e 0x66c4ee84bb0cb6 0x17940e18859101e 0x1b743a5879910c2))))))))) (q (q (q (q (q (q (q (q (w 0xbe415183310576 0x7442f801310ba 0x12d44e840af9046 0x215c42c84bb0a9a) (w 0x70c2f585e5101e 0x217c009885d05f2 0x2182089c823003a 0x1360578113009a)) (q (w 0x217c32d81c3101d 0x7442f40af803a 0x3ec07741138386 0xe245ac81f90146) (w 0xaec4ee84bb129e 0xd5402680bb0dba 0xbe40578113101e 0xa8c188801310ba))) (q (q (w 0x2182026c85b0662 0x84a026c04d1362 0x1b44038809108e6 0x294136868b0256) (w 0xc644c3819f02d2 0xe244a786dd0e96 0xa8c15d8147009a 0x4c42e82f90716)) (q (w 0x674106404d8662 0x218434e8854814b 0x217c0268353047e 0x253200ec311003a) (w 0x236c052404d8cfa 0x211442b85450ada 0x93c1818b8d13d6 0x2172052c2c30ff2)))) (q (q (q (w 0x5b2057c01305f2 0x9141da818b12b6 0x3be3a584ff0a32 0x217a089c49b0c5d) (w 0x51c032411b913a 0xaec05d843701f6 0xa8419782ed0716 0x72436940658f52)) (q (w 0x2ec07d80a30322 0x1ea4150838b0576 0x1c6c25080768147 0x2174178893700f6) (w 0x1de1a182a10026 0x7f40f581cd0ff1 0x14e427f85190cc6 0x2114047812109ae))) (q (q (w 0x1ea44a780cf11e2 0xbc4161874b0912 0x1a1c150801310ba 0x208c04a886106c2) (w 0x1cc253407b803a 0xf044a7803d00ca 0x1ec41a8067076a 0x1a1c04a886106c2)) (q (w 0x74411807710be 0x2174178885b0e96 0x2182032c2a10026 0x203c42d81c30cde) (w 0x2764255407380ca 0x3340ae812f0992 0x1de3a5845b0906 0xed40778b33167d))))) (q (q (q (q (w 0x1a1c009885d00ce 0x13240ae406790b6 0x19c41a807b8912 0x1dc3de85e910b2) (w 0x1c3f1836506c6 0x21840398a7f049e 0x19440786870386 0x7a442b406790b6)) (q (w 0x72c1df830f11f2 0x3c417084c705b6 0xd4c0098a7f00ce 0x19e032880f00e6) (w 0xec403680d30181 0x25143498b150886 0x1de3a587e3049e 0x1b408182a70781))) (q (q (w 0x2c5425584430762 0x1f440f9409592de 0x28dc41a885709fe 0x12f41d88ac5079a) (w 0x25405f80e10206 0x2dc364807701f2 0x23c53a8ad10172 0xd8c1b28067108a)) (q (w 0x70c430874b00e6 0x194407885b0d0e 0x158c0df819280cb 0x2c540c94067894e) (w 0x2bc0324073894a 0x1894255406590be 0x18bc15381d900ef 0x1b43b4818b025a)))) (q (q (q (w 0x193c28485070b96 0xd0c057874b126e 0x306485806580ca 0xe042df861300c9) (w 0x6a2060c0650182 0x185c05b8b2b00e6 0x1d2c1b1836502ee 0x21140328b27011e)) (q (w 0x13fc33485ab0702 0x34e19780c110be 0x34c070c67910c1 0x80430b40d386a6) (w 0xd941da83b702ee 0x16ac33c886106c6 0x217c1a9808f0cd2 0x25c41c0832f0182))) (q (q (w 0x34e422806501a6 0x281c10f88c910b1 0x194430823f064a 0x3be28c867906a6) (w 0x217c1a9832f01a6 0xd4c07740d38182 0x252077c0c110be 0x2b6c0db81bd014a)) (q (w 0x2960bb80b70172 0x2184085836306ca 0x3bc33486790b56 0x21141a9808f0e96) (w 0x34c060885f00ca 0x23c3a580a481df 0x77a052c065108a 0x3e662580c70aba)))))) (q (q (q (q (q (w 0x25bc52b802b0179 0x1da407c806700e6 0xbb421b81ed014a 0x42c1b18365047e) (w 0x21141a9808f0e96 0x34c060885f00ca 0x2bc1a980e101de 0x1bc59586168057)) (q (w 0x2940668b270702 0x23c3a581ed02ee 0x19442280af06a6 0x21841b283630216) (w 0x1132033c02b0cfa 0x1b1c066894514ae 0x170407c806f0326 0x23c3a5806703da))) (q (q (w 0x19240328845015e 0x21841b2836306c2 0x3aa015c02b0cfa 0xac08d406782ea) (w 0x2274032402b80ca 0x2cac2e0861080e7 0x7f2052c065108a 0x1d2c0f6819315a2)) (q (w 0x21145948073011e 0x217417c802b00ca 0x64a015c0a50026 0x12ac25380bf0376) (w 0xf61da803d15d6 0x23e43082c30421 0x1f8c12780ff1661 0xbe401580cf01d2)))) (q (q (q (w 0xf2052c01310ba 0x1d2c01ec2f903da 0x4c42e883500ca 0x31c3168a64815f) (w 0x2bc05ec2f90782 0x1cc009885d106a 0x18ac052866e80e7 0x203c039886111e2)) (q (w 0x132448e802b011e 0xaa047c02b00e6 0x215a039c0731132 0x1a2039c073011e) (w 0x29fc3f1824f030e 0xac026885f0686 0x2174032801d1046 0x94a034c0730026))) (q (q (w 0x19f442c8b830992 0xac3e6885f01ca 0x19400e882300e6 0x203c150801310ba) (w 0x1f2426287a8811f 0x39434e85cd06a6 0x23c3f184cd0236 0xac3078069101e)) (q (w 0x19400e882300e6 0x1f8c2668a2280cb 0x194300802b011e 0x2e7434a406980e6) (w 0x19403483710e46 0xac00e882300e6 0x4e42a801310ba 0x18ba00ec2a70205))))) (q (q (q (q (w 0x15140db802b825a 0x19612a83c100da 0x12a034c6291635 0x20438f404b814e) (w 0xb844f4810d016a 0x131c1f289e7146a 0x1e72039c0e9147a 0x2060fb830f1992)) (q (w 0x158c082839511f5 0xbe45c781bf054e 0xa9c089408f8a8a 0xbe459040a5828a) (w 0x61423680d6814f 0x2222057c8b70b52 0x6d441640338066 0x107c1d38458816b))) (q (q (w 0x34e0d382248183 0x3631880110019 0x20f2000c0010025 0x34434400b8016) (w 0x38600686328023 0x15a415081311435 0x15242a581b081d7 0x3ee006859281df)) (q (w 0x1fb207fc00d10e5 0x34427410b801a 0x44e006883e821b 0x206208dc00d1101) (w 0x3443d411d801a 0x4ae006875e8243 0xc3a097c00d1005 0x343b64131801a)))) (q (q (q (w 0x50e0068c0a826f 0x331a0a3c00d14f5 0x34101414b801a 0x576006841082b3) (w 0x29820b2c00d03dd 0x3401a4169801a 0x20e0068082806b 0x2fea016c00d0059)) (q (w 0x340404175801a 0x3a418182dc801b 0x2a45b289ea8103 0x4a054c1e90332) (w 0x13d4009418589f2 0x10c2c280a8830f 0x2a60c08ba28087 0x3fa0c6c2f90065))) (q (q (w 0x2424095419985f2 0xe626b80388337 0x43a0cfc01f03b1 0xbe40f6401b8036) (w 0x68600f81de821f 0x3ba0d3c4430375 0x10b400940ef8c56 0x6c621980128357)) (q (w 0x4a0dac4290025 0x143c00941bb8862 0x71628980128383 0x4a09cc1390025) (w 0x145400941338266 0x4ee09d80128393 0x3a009c4f70025 0x7c01d400f89c6))))))) (q (q (q (q (q (q (w 0xee02981a6803f 0xdf2029c62901dd 0x19a400982db0642 0x120c29f81950e6a) (w 0x1852077c1c10012 0x46a0cac6130882 0x48a0d3c1210b5a 0x48e31784ef055e)) (q (w 0x48e091842309d5 0x1b42ae812d0955 0xbdc1e0898f000e 0xbb419241cd818a) (w 0x75621b8a4b043e 0x24f2069c27501a5 0x766248811d02d2 0x2a4a0efc1b70e35))) (q (q (w 0x77c01541ed8746 0xf04150812b00da 0x16e43438669065e 0x5a40d381c10b6e) (w 0x16ac0ba82a102b2 0x4840ec811d0022 0x5760ae84a68057 0x70424884ff00b6)) (q (w 0x13fc03d815c83bf 0x29fc0e084910d0e 0x5640e181df048e 0x13ba0f7c02b0022) (w 0xac0a58ae3023e 0x7e409180b483f3 0x16dc2dc80330a46 0x5a40e181c10a32)))) (q (q (q (w 0x44090812b02b2 0x43424784ff0056 0x70c0ac412383de 0x3a403d41ef8056) (w 0x22fa03dc08900fe 0xd9401a80d30846 0xa9c152867506c6 0x91422d862f0f32)) (q (w 0x42a03fc54d0922 0x12440898a7f0d86 0x148c086868700f6 0xcc0e0851900fe) (w 0x56407f812103de 0x17b4008802b0246 0x444125407b8246 0x1fe29f85391746))) (q (q (w 0xa74043828903e2 0x1a1c03d86690056 0x1a52091c5ab0022 0x2429f817f0302) (w 0x17b401581230532 0x48e008868700f6 0x7cc2ba822b0a7d 0x1a1c01581230c4e)) (q (w 0x48e2d5807b0022 0xb840f881890011 0x124002810a8303 0x15a409b81e905a2) (w 0xb8c4c5812e800b 0x62655a810a8093 0xb7402481ef8606 0x12240898181000a))))) (q (q (q (q (w 0xa8c0f740058546 0x12407989ea8093 0x1243bf812e8093 0x57c05a82a3000a) (w 0x1ac176815502b6 0xac1978123090e 0x4434386690bda 0x11a002c5ab00f6)) (q (w 0x15fc10a82170606 0x285c09781370482 0xd2c1318261016a 0x19a40158569000a) (w 0x1ec2d580110d0e 0x41c0b7400582b2 0x1a1c17082d90262 0xa6413d80478912))) (q (q (w 0xa1c02340498512 0x1a1c14480490482 0xbb450b80b4808f 0x1a1c09780fb006e) (w 0x2d41518ab48093 0x2044b6810c81e7 0x2d415180f30216 0x121c03f40818a9a)) (q (w 0xcbc04082ed0296 0x16ac34380870cd2 0x484023804903ca 0x1ec343866901fe) (w 0xac00881590b56 0x70c3064049800a 0x140ac80490056 0x17e02f81128093)))) (q (q (q (w 0x29fc26b80ef021a 0x14e45d181090222 0x70c01986870a7e 0x124241808b0112) (w 0x16ac0ac86870cd2 0x3fc03d802b0022 0x4ec0094005800a 0x316c4e582da8057)) (q (w 0x13fc59781c08093 0x1fe0e0818680f7 0x1e62040ca2507b9 0x140d340878a46) (w 0x2260998184800b 0x4a045c1bb030d 0xa408940ef8266 0x277a014c0050242))) (q (q (w 0x3ce0898595000a 0x4bc2ca80051329 0x1a1c079848903d6 0x35a079c5190bb6) (w 0x12242f6862704b2 0x124427f815d0afa 0x145c17680ff0382 0x41e28c85db0d0e)) (q (w 0x5a4083893d0239 0x3cc0e084910b2a 0x16540b4862e820f 0x41c0e08491005a) (w 0x77c043810c805b 0x2d407980ff0382 0x44a016c02d020e 0x5240f3408793be)))))) (q (q (q (q (q (w 0x12ac625806d017e 0x17043ab80010922 0xbbc43b40f38b86 0x4264d88820820f) (w 0x3a088c9a910d9 0x3e117825d009e 0x2802027c9b9108d 0x210c42983c50a42)) (q (w 0xd6c41541239576 0x2d241c54137910a 0x566620886c82ab 0x61a0adc0d31191) (w 0x3c1928017086a 0x3e03582ed045e 0x8c200bc3030085 0x6ac0c280438272))) (q (q (w 0x57e099832682bb 0x2ada0b7cad10149 0x4943d8418186ae 0x76152801c824b) (w 0x19bc02e817902b5 0x24b441d405d8cda 0x6fc0db870500ba 0xad4532415b8ac2)) (q (w 0x18bc00588d302f3 0x5ec085400b82b6 0x2c06d819282b7 0x18140c5895b02da) (w 0x21e43ad83b50a8e 0xc4432482f9107a 0x2e2a3800a81b7 0x221406d849110f2)))) (q (q (q (w 0x6dc02e40db8622 0x61a0bdc561037e 0x14606d81c100a2 0xc4402884910015) (w 0xfc517400b8162 0x1bc2cb80cc80a3 0xf40d780fd1576 0x1d5c32480bd021e)) (q (w 0x2c06d883b10fe 0xa637c800b8052 0xa405889790d51 0x5ac4bd40298016) (w 0xc06640b18a4a 0x7441c7847502c6 0xaa41498a2f0ef6 0x19ba001c2f113ba))) (q (q (w 0xa443f80db9792 0x57c035400b8016 0x1c44285843705da 0x25c44dc8c4b0122) (w 0x19244268bdd1616 0x2c4457587ea8053 0x6bc23d897d077e 0x19b20afc3b50922)) (q (w 0x264387815f02e2 0x2abc336415f8962 0x20f41da802902be 0xd9463a8363140e) (w 0x314c005866f06a6 0xac09981f48053 0x6ac0d882ed00d6 0x185a015c1c100fe))))) (q (q (q (q (w 0x291a0afc03f0136 0x30c0af416b8922 0x61609c801282bf 0x69e2fc85f70012) (w 0x16430a41ab8382 0x6b404d85c300b3 0x6c606181ac835f 0x74653a8c4b016e)) (q (w 0x2dc04d80c30c25 0x5ac3368c4b0a4e 0xac0efc49111ae 0x7420f2ca07076a) (w 0x1a520e8c3b5091e 0x24065813101e2 0x32e2fc85f70092 0xec40af801d0781))) (q (q (w 0x77c0b582f90e1e 0x149c05c8099016e 0xac33681e511ae 0xd4c1b28363140e) (w 0xd6c014800b0032 0x2c40c840298cde 0x1b5c46982b70716 0x6a405f80710292)) (q (w 0x5ac0c6810f0d26 0x312c4d788770356 0x1d9c0a98853012e 0x2ea058c65f1086) (w 0x52407188d3056e 0xa840d48aeb0d6e 0x2074178804b0f52 0x312c53284b10ece)))) (q (q (q (w 0x3c653f87f08177 0x124405d81df95d6 0x299205dc1ab02d6 0x1b40ce812d0036) (w 0x170446983c3017a 0x151447d88f70b86 0x210c3b38877020e 0x2ec05841e5910a)) (q (w 0xe42058c65f1086 0x1b5c4698191056e 0x48c03881490136 0x43c34981a9017e) (w 0x19c0d5816b031a 0x54c42980971896 0x2c432f88430ece 0x6740de81dc80e3))) (q (q (w 0x52407188d3059a 0x2bac05f86b70d7e 0xd741af82a10352 0x12c43b3881d05e2) (w 0x12440ef8c4b14ca 0x2c403881ab02d6 0x210c00581e50ad2 0x1c6014865f110a)) (q (w 0x210c3b386490079 0x48c04d403d910a 0xf40b587a1024a 0x22143b381531896) (w 0x238a04dc8310cbe 0x20c453f81e10662 0x33205dc81d0163 0x58c139847501aa)))))))) (q (q (q (q (q (q (w 0xc7c4be84770fe2 0x47c1df84cd0636 0x70400984c70982 0x33c4ee82a90ece) (w 0x2c9206ac2f10976 0x15240a481170186 0x312c0be862f0096 0x5ac248800314ca)) (q (w 0xbc415489dd01aa 0x15a404d80bb0ece 0x20c432f88851086 0x30a001c02900e2) (w 0x6743b38023017a 0x234c47d88f70786 0xc43b81070a8a 0x20c432f88851086))) (q (q (w 0x2da001c02900e2 0xf40b581a90246 0x22143b381531896 0x20c41ab83590cbe) (w 0xc0a880290162 0x26940d5400380e2 0x2c019810d0286 0x26bc07f40238006)) (q (w 0x44c08680230053 0x26e40d540238006 0x8c1ad80b50052 0xcc089800b021a) (w 0x19bc01940238006 0x32c2fb814a8053 0x12e0018028807b 0x4e400482890649)))) (q (q (q (w 0x4c045834b0466 0xd2038c1c10056 0xf1c1e182a5054e 0x3fc2a288fb119e) (w 0x2d4503802b007a 0x51c1b2835b06c6 0x2c011804b06a6 0xe00180330226)) (q (w 0x802005c70902bd 0x1bb40c7402382ee 0x2c5400e82b300c6 0x1a4c06283b10342) (w 0x205c15380170fd6 0x7dc17c842512da 0x1d6c43c8bcd0a8e 0xa3459580228057))) (q (q (w 0x123c30986110202 0xae01583f30047 0x212c4268a5302f5 0x2ca2015c02b006b) (w 0x740cf80b900ce 0x289c01ec3b1054e 0x6fc0db8b250097 0x151c5f3856102ee)) (q (w 0x22140a98853031a 0xae015876710fe 0x1a5437d80cf00f1 0x165c53a83530172) (w 0xec42b483f30cde 0x24f408e81010abe 0x2acc097810d091e 0x484019811b02d2))))) (q (q (q (q (w 0x19ba015c3110056 0x6fc29686bb01a6 0x25b4468866d054a 0x274c43c887114ea) (w 0x12a011c0350046 0x5dc0ce81bf022a 0x6345f388f70ac2 0x22140a9885310ee)) (q (w 0x274c011876710fe 0x8e18883f30056 0x7f407c89b90325 0x21e42dc85b715a2) (w 0xf5a015c8eb091e 0x3e453a85970202 0x123c2d685c30b82 0x1417c802b11d6))) (q (q (w 0xae32480030046 0x221201acb971099 0xd4015887f0b5a 0x1c32011c0030046) (w 0xae056803f0df6 0xa4401ac18b00b9 0x6c15e404b8c26 0x2a841d8862b0a96)) (q (w 0x32240878b13037a 0x12e17c804b0ffe 0x12c0908ab3025d 0x31c0d0404b979a) (w 0x62c0ff8563033e 0x20042dc8547037a 0x165c0c1405d90f2 0xbbc302859b0b32)))) (q (q (q (w 0x21c417c866d0316 0xc444e9811b10f2 0x241c1db820080c7 0x165c1b2861112aa) (w 0x1b8437e40678cde 0x245c1d883d103b6 0x4542af88fb027e 0x21bc2b088f7036e)) (q (w 0x7dc4e984b100ce 0xc441f980630096 0x12e00180231132 0x7dc0a783650419) (w 0x245c337818b0b2e 0x274c438805d18ca 0x734316894280bb 0x862e085c30042))) (q (q (w 0x20540108b110fd1 0x21bc47d8917077e 0xbe447e805d0b5a 0x8c44c804b000a) (w 0x4fc015404b8006 0x226443b86110ad6 0x16b42a38be7076e 0x12c4025887f110a)) (q (w 0x8e00183f30046 0x3244d880170fb9 0x12e4d880b48057 0x314c06d85ad00cd) (w 0xbc15d405d87e6 0xcc45f3856100c7 0x16b42a381e1031a 0x17443f88851062)))))) (q (q (q (q (w 0x5ba011c0030046 0x21c42a2856b0b2e 0x2f744dc81010356 0x176011875b109a) (w 0x18ba033c1a503b5 0xec43088557003a 0x6c402a8c4b007e 0x165c05b80b90e12)) (q (w 0x23ac080848f14ea 0x81a03cc00307e6 0xec41ce856309ca 0x22e248862f003a) (w 0x1bc2ad85010959 0x4641e081ff017e 0x1bf41ea808b0c56 0x2aec06680990172))) (q (q (w 0x43c2b481ab0922 0x6f400f88e08133 0x286447b814f041a 0xd941b080991092) (w 0x19b433785970316 0xfcc03c82f90e8e 0x17602e80230006 0x7fc52b844700c9)) (q (w 0xf042a881ad020a 0x33405c801d0c5e 0x4042478a750b2e 0x10ec21340658372) (w 0x741d8839d0abe 0x123c568862f014a 0x33437180b90a8a 0x26e42cb8a7500f3)))) (q (q (q (w 0xedc17740998202 0x33405b806f0186 0x1660ca805880df 0x3fc09585950131) (w 0x26601189b90356 0x26e086848f02b5 0x17602e80990219 0x1041c28a710055)) (q (w 0xfc51786150fe6 0x1a9c38481b100aa 0x1d042958363016e 0x404336866f1056) (w 0xae08483f31362 0xfe033805500a1 0x165c53a8079104d 0x23ac4d881011372))) (q (q (w 0xc2ca802b0212 0x21da015c05d0046 0x189404b40418ec2 0x1d9c4b68ad1007a) (w 0x25ba01ec85302a6 0x1460d58505018e 0x6dc003824d09d9 0x14c36680e70252)) (q (w 0x30c06e84610796 0x5dc0128a990b86 0x5ac02881af0a42 0xc1f981ab01be) (w 0x10418888850ece 0x8c015885302a6 0xf 0x0))))))))
set_option maxRecDepth 65536 in
private def yy_delta2 : List (Nat × Nat) := [(0,2089050),(1,0xfe07e83c01c20c8),(2,15704457325),(3,0x7f03f41e00e106b02ec070037),(4,13825851550),(5,0xc201c409c04c0240078038004),(6,0x17c0b704c01ac0ce029),(7,0x1fc0fd07503701980c205d82d814609c),(8,1835128),(9,14765211738),(10,0x520128070028012),(11,0x1e00e706482dc152099),(12,1523770),(13,0x4c02100b0044015),(14,0xc68108066004),(15,0x710338114052022),(16,0x7903881b4032004),(17,0xfe07e83c01d40e1),(18,47834259382294),(19,0x1ac0be05b82a414c09b),(20,17046634558),(21,0x1fc0fd07803841ac07f),(22,0x3f41e20e106e81fc0f006b),(23,4630814741),(24,0x7002d80c4052),(25,17046683768),(26,0x1fc0e206c03580e807002c),(27,0x4001e20ec074038419a0a8),(28,0x3a01c20cf0648310152099),(29,0xba04d0248070030012),(30,0x7f03580fc06202700e005c02c),(31,0x2a0126038813809003601980b804e01d),(32,0xfe07301f80ae037),(33,0xf107582ec13605a),(34,0x11a01d0078036015),(35,0x7e83c41d80e106e032416e0af),(36,0x1ce0d706702f81700b7),(37,12483289208),(38,0xff07e83841760b7),(39,0x7003580fe05b),(40,0x3f41d60e707082ec0ae01d),(41,0x6302b81300700370160078038004),(44,0x1c409c04801800b0038004),(45,0x1e20e7070835c1920b7),(47,0x19007f03c019c0b6057),(48,59380540342290),(49,0x4501e00e0064025),(50,0xfe071033815c070004),(51,0x24c03601980b8050027),(52,6644080660),(53,13691617436),(54,0x18402600b0038004),(55,0x38819c09c02e0160078038004),(56,0xfd075838417605a),(57,0xe706b82ec16e099),(59,53881573244979),(61,0x7e83841ba014),(62,7315578957),(63,0x7e838419405a),(64,0x17c0b805b81fc0b6057),(65,0xe7070035c130096),(66,15772475550),(67,0x6401e00d8067),(68,0xdc06502ec13a05a),(69,0x31a06202f816c08c004),(70,0xff07e839c1c20bb),(71,0x31207903380b4044004),(72,0xc8813805c01e),(73,0x8003fc1e20bb),(74,0xc686100ae05201c0088028004),(77,0xd604c01fc0f001f),(78,56627600457732),(79,0x73032c1900c7),(80,6577414199),(81,0x3600f807803801b80b0038004),(83,8120582189),(84,0x5f82f4142098),(85,0x4001c20dc06c034013e099),(86,0x28c056027012008e045),(87,0x1fc0ec07582f01760aa),(89,0xe706b832416e0a9),(90,12483231802),(91,0xc2813805c01e),(92,0xc6013805c01e),(96,0x1d80dc0680334096045),(100,12483739775),(102,0xc4013805c01e),(104,0x1fe0fd075038417403a),(107,0xce05e02ec16e0aa),(108,59927142178848),(112,252),(114,0xff07e83ac1c20bb),(117,0xd6033816c0a404e01f00e006e004),(118,0xe606c035c17403a),(119,0x6e02ec13a05a),(120,0x1fc0e106b82dc0fc018),(121,0x1fe0ea03881b40d4044),(122,0xc281fc0b602e),(123,0x1fc0f107382dc15207e),(125,0x7483981900a8),(126,8523571231),(127,15436021862),(129,0x18d0210088024004),(130,0x1890210088024004),(133,10201530392),(134,14362280022),(135,8121098285),(136,17047486646),(137,13422755912),(139,0x33010805c0280138088024004),(140,0xc4818c024004),(141,16107110512),(142,12214796342),(144,15704457322),(149,983045),(150,0xc2814c044004),(151,11275272232),(152,12416516248),(153,0x5d827413605a),(154,0x6c035819c0b604f),(155,0xfe07802e80e003f),(157,0xc205d828813605a),(158,0xff07e83ac1c20b7),(162,0x33815c08e02e0110078024004),(163,0x7f02d80f003f),(167,69825901379663),(168,0x7f02e816c03f),(169,14362329171),(170,0x4001c20dc06800f8078038),(171,0x7803a81c006d),(172,0x7f038017403f),(174,0x1e20eb06e033417605a),(176,6577340493),(178,0x4001e20e106e0358140098),(180,15704457315),(181,745549),(182,0xb804c02200b0044004),(184,0xbe05a02b013805c01e),(185,0x8d01700b605202500e8038015),(186,1491001),(187,0x71036015c0a404f),(188,45084876103717),(192,0x7101e00ec07002f),(194,0x6e02ec13e05a),(195,14765604954),(196,83570937266226),(197,458787),(198,17046683705),(201,0x1f00ba05a02600b0038004),(203,88521290514584),(204,15435874361),(205,1490949),(207,0x450160088038012),(208,37936909549588),(209,0x3e01c00da06a02600b0038004),(211,0xeb073837017605a),(213,0x1fa0eb073838417605a),(214,0xe206c02b813803c01c),(215,0x38815c09c04c0240078038004),(217,0x5d02d80c405b),(218,0x67833419605a),(221,0x75833c19605a),(224,0x7e83841ba05a),(225,0x7f83f41e20b7),(226,0x7e837419a05a),(227,0x7f03980fc026),(228,0x7e837413a05a),(231,0xfe06b02d80b6036),(232,0x1fc0e205702480b803c004),(233,6912598057),(234,0x1fa0be05d81ac0c404d),(235,0x7f839c17e0b7),(236,0x7502d80f005b),(240,0x7f02e80fc033),(241,59380540866588),(246,0x7503301960c7),(249,16175128734),(253,7248511044),(255,3758391315),(260,0xe905f02dc152096),(261,0x2000fd078837019a0bc),(262,0x13806c02e014009c04401e),(270,0xeb05d82dc15e09a),(273,58830785044530),(277,0x5b829814209f),(280,16175161502),(282,0xf107483841b80d8),(285,0x17c0b7054829813e099),(292,0xf1073835c16e097),(312,0x7f02e816c07f),(327,66524480462884),(374,0x7e833017a0bb),(422,6577381435),(466,7181320251),(480,3758506013),(490,0x28c06602b0138090047),(491,0x7501a809c04c01700b003c01c),(507,0x5701c00dc06401f),(513,15034138707),(515,0x70835c19e0c9),(516,0x2000fd07603701980bb),(518,0x35819c0be05b82a413c09b),(549,7181361207),(601,45084540559397),(631,51683221266458),(652,0x7e83841ba0ac),(715,1040431),(751,0xbe05e02ec14209d),(770,876589),(815,0x7f03200fc045),(842,0xe705f02dc152096),(846,0x7f83f41c20be),(861,59380809392170),(878,8120655908),(884,17047486650),(893,3252551),(922,0x7e83c41da09c),(924,15033909299),(930,0xd705f02dc14c09f),(955,0x1ce0e106b830c16c09e),(957,0x7101e00ec06e029),(968,7584145453),(972,8523595835),(974,7181492262),(975,6174687261),(986,0x5b026c130097),(1004,0x6c035c16e09f),(1100,0x7383841ae0c9),(1127,6577414194),(1129,6577266724),(1131,745477),(1133,56631426211919),(1135,3252519),(1137,0xfe04c01f8078032),(1147,843814),(1149,843846),(1150,1884165),(1152,4563820564),(1155,8523489359),(1163,1040439),(1174,7248560201),(1185,6174687257),(1191,34088618967085),(1197,876621),(1206,6577381426),(1208,6174728260),(1210,7584186409),(1214,5369307206),(1215,14497276007),(1216,6912770089),(1219,4161232922),(1224,0xf007502d80da036),(1225,6577225769),(1226,7248601129),(1228,7181492294),(1236,15033876607),(1239,6912925769),(1240,1040443),(1244,8523571287),(1245,6912884786),(1254,0x6b02d80a6036),(1257,15705358435),(1259,12483739699),(1262,32439351566374),(1265,13758865594),(1275,58829375496247),(1281,69825095983174),(1283,0xfd07582f81760ad),(1291,483369),(1299,7181320242),(1301,58830784970802),(1303,7583957033),(1320,3959881757),(1323,753683),(1330,5503524884),(1338,8523538511),(1343,0x70835c16e099),(1355,0x1200108078038015),(1356,6308945990),(1370,4026941465),(1373,8523571279),(1384,671779),(1393,0x5f02ec15a09a),(1397,5503483929),(1410,7248355348),(1417,7248560169),(1418,3758465044),(1428,47832917016605),(1433,0x10007e83b01b803d),(1452,32989107314727),(1474,0xfe07801c007e037),(1477,4026736659),(1489,0x5e828413c098),(1560,0x6581b00d6062),(1570,15033909375),(1593,0xe605b01fc0cc03f),(1598,0xea05b01fc0d403f),(1600,0xbe05e02ec15e0ad),(1616,0x2000f107083701ae0c9),(1618,10805797016),(1619,0xe106c832414209b)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready2 : fits4 (runProg 6 (evenMask 217) (yy_bank1,get4 yy_bank1 0) yy_prog2).1 yy_delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank2 : Store4 := carry4 6 yy_s2178986 yy_delta2
set_option maxRecDepth 65536 in
private def yy_prog3 : Prog := (q (q (q (q (q (q (q (w 0x1a5202ac1670109 0x28bc004880706de 0x2a64067845d0bf2 0x6bc22d8521004a) (w 0x6ac028816b00aa 0x22143b3800307e6 0x2d641a08058804b 0x1d9c1f9803d051a)) (q (w 0x214c3c8854511b6 0x20740128877038e 0x54c0118003000e 0x634015888510a6) (w 0x7844b640078056 0x1bc02b800a804b 0x17040d6400b816e 0xfcc528803d835e))) (q (q (w 0x151401240518ece 0x1440b3808510ee 0x20c444288530006 0x96011802b000e) (w 0x2ca4154805312d9 0x20c43b38151103a 0x5c01087f080a3 0x5e01988850ece)) (q (w 0x14e22e845f1531 0x5c43b854511b5 0x1440298a2f100e 0x1d40bb85c30b82) (w 0x214c0a98003004a 0x634003802b110a 0xc44c80078056 0x2b44c08066802f)))) (q (q (q (w 0x151447d88f70c5e 0x237c37d889910e2 0x19bc5c283630172 0xc1f9866d0a52) (w 0x1c03884910962 0x8c0388abb0046 0x9409b866e804b 0xfc3174025910a)) (q (w 0x23dc248800b8016 0x19bc1b08c730a8a 0x2dc38480b911be 0x23f42cb8abb01fa) (w 0x156c57587e68057 0x22c08c81ff14fe 0x124437d84b107aa 0x151400588f6807f))) (q (q (w 0xfcc3368491007e 0x1c2405c88df019a 0x165c55d80fd016e 0x5c01582c311fa) (w 0x1c4001802507e6 0x282005c023000e 0x2074038802b8a8a 0x2c011801710ee)) (q (w 0x250c2828060807f 0xa9c07884910042 0x151424887670c5e 0x5c01f887700e2) (w 0x8c00380250016 0x26c444c80ec8017 0x2c00180070992 0x22644bf88768017))))) (q (q (q (q (w 0xc00384c90016 0x5e53f87e68017 0xa2005c2f90015 0x832012c00b028e) (w 0x3f455d80298b2e 0xb0c47b82a5007f 0x14c00f899280a7 0x12444dd8545054a)) (q (w 0x226407f811b00e2 0x8c00380250096 0xe00580330006 0x28ac15280290f39) (w 0x1e33685270a52 0x151c2b182b512d9 0x20344e68a65076a 0x19bc63e83611016))) (q (q (w 0x2074225887e8017 0x2e005801f90a6 0x73a011c1c10309 0x8c337802586c2) (w 0xc2f785ed0012 0x329c00940298192 0x3aa025c5390a7e 0x2034424849106c2)) (q (w 0x19b429185270e8e 0x1a1c025405382ea 0x704001800b0912 0x2e00f802900a6) (w 0x57200fc0030bc6 0x146433482ed004a 0x1a1c3378353140e 0x2e001800b0b9e)))) (q (q (q (w 0x1a1c0e0815d0811 0x10440e40258b9e 0x2e00f800b10a6 0x15141fb816100a1) (w 0x214c40e8877129e 0x5444eb827102a6 0x2e0ba801f0016 0x14e429f84cd032d)) (q (w 0x4cc09d800f090e 0x70401180130eee 0x233a007c0030d0e 0x12442558563056a) (w 0x202c40a83b50a8e 0x2c00789171132 0x131c26687b4803f 0x328404f8029897e))) (q (q (w 0x1a1c0e0807f0026 0x274063806c8083 0x2c4c05b85b90b6e 0x1c293852903a6) (w 0x205440984910cda 0x1044e989170e7a 0x1e001800b003e 0x207400580a1001d)) (q (w 0x3e003887f0a8e 0x3c020822310ed 0x1c40e887f0542 0x82a003c00b0006) (w 0x7b4014400f93c6 0x70403f8013001e 0x12444fb401f8d0e 0x32440e887f1062)))))) (q (q (q (q (q (w 0x1c0058003003e 0x7e00185e3000f 0xec440581790ac5 0x2e428c801d1942) (w 0xd941b1814f140e 0x1514337862f06a6 0x245c39e88130922 0x1c13880410d0e)) (q (w 0x1e001800b003e 0x1c40e802b10ed 0xc005801f0082 0x7040778734800f) (w 0x7e01181f28017 0xa60f4874503e5 0x8ac571851902c9 0x7a40f9823b004e))) (q (q (w 0x26e43fb40278d0e 0xec400d81a08057 0x16e42db818b0ac6 0x151c01581bd1626) (w 0xac4dc884a8057 0x19bc1a982f9004e 0x17b4024402b803e 0xac0148a7f0262)) (q (w 0x7ca014c66f06a6 0x61a013c02706de 0x15fc0f4857903da 0x26c400c402b8382) (w 0xc00380290033 0x61c0da840c8053 0x121c0aa83530026 0x121c025404185f2)))) (q (q (q (w 0x1a1c005866905da 0x3ec01b404b8382 0x144197804080a3 0x8c33482ed0096) (w 0xa400386870016 0x10600c81c10006 0x704343800b0811 0x14fc243801900a7)) (q (w 0x1040098a7f194a 0x1c00186870382 0x9141d8801a8027 0x13fc28c807b094e) (w 0x1244282879e8083 0x5ac302806c80ab 0x280a02bc0f500aa 0x165c02b4059828a))) (q (q (w 0x1b5c54b405791fa 0xf5c0488b1501b2 0x1540a7859700c2 0x15c437816b054e) (w 0x3f424889d30c5e 0x14643338c8080af 0x1cd433285de80bb 0xdb402e8543008e)) (q (w 0x1a1c24484070012 0xa402b40478fb2 0x11a009c2f90026 0x3a400640298992) (w 0x158c02a819e801b 0x289c15282a70c0a 0x7c0de84910a8e 0x4c07b880710fe))))) (q (q (q (q (w 0x20c200fc003000e 0x3dc403801f142e 0x7e00980070006 0x64c1e080c71201) (w 0x197c46981b702da 0x1d9c324804b1086 0x1da023c003031a 0x62c02bc2a7033e)) (q (w 0x11c2488a2b00aa 0x151c0c6895b0c0a 0x4c00f887710fe 0x2944096806c803f) (w 0x18bc0c5895b0c0a 0x151c3b3818d03c2 0x4c43f801f1062 0x7e00185e30027))) (q (q (w 0x1f9c42483030101 0x541604017802e 0x8d200ac0c51716 0x5c01b805109ae) (w 0xcbc17680150fce 0x15402083530cd2 0x664568816b0cde 0x9424885cf0d0e)) (q (w 0x334568808e802b 0x235c248805500da 0x165c07e8abb016e 0x146433482ed086e) (w 0x1a1c3378353140e 0x6401280150b9e 0xc0038013003e 0x199c11980ae802b)))) (q (q (q (w 0x2ccc15d40178a32 0x78c01782a709fe 0x15142b0855f00c2 0x1b3c20f81728033) (w 0xbb4244801d08b2 0x210c1d383b1094a 0x146446985630cd2 0x9140538b15037e)) (q (w 0x1542a280190346 0x9443b849102d6 0x183c32483110bc6 0x1d9c2e785950d0e) (w 0xc0098015031a 0x6403e81a2803f 0x3dc53f887710a6 0x285c47180a7100e))) (q (q (w 0x20c40f0833114a2 0x1a1c3078649003e 0x1d9c2e78595000e 0x4c00a8003031a) (w 0x9c589812e8027 0x159200ac169000a 0x44a00cc62f0966 0x5402d801f925a)) (q (w 0xc0b48005000e 0x2e8c29f40158026 0x121c4d7810d14fe 0x14c01181130cd2) (w 0x3fc343804b0016 0x33401c809a8017 0x884082858b01ae 0xec40cf812f043e))))))) (q (q (q (q (q (q (w 0x1aec09a82a7074e 0x88c5688019132a 0x44c24881210256 0x504002810d135e) (w 0x8e0b487350cca 0xbb400c80c10b31 0x44c24480230cd2 0x14343810d135e)) (q (w 0x12440b48121005a 0x64014801e8033 0x5a400a80ff0016 0x4840168005000e) (w 0x2e00980330006 0x1c0158a17025d 0x1a1c00780130006 0xcc0018121005a))) (q (q (w 0xe92007c013016a 0x2d4090800f0922 0x1fa007c0130016 0x3fc2a680051862) (w 0x328404340158242 0x543cc8523021a 0x2c05a800f01fe 0xc01680050d0e)) (q (w 0x1600980330242 0xa9433a836300b1 0x434291812b054e 0x2aa005c10b156a) (w 0x8c40b3800b09ae 0xcbc176848700be 0x178c07f86870cd2 0x2e08685cf004a)))) (q (q (q (w 0xc00285cf002d 0xb6c1028626801f 0x2a4115817f0412 0x29fc028853f1746) (w 0x19a417684870052 0x1c007800b0d0e 0xcc00285e30b9e 0x432005c0030026)) (q (w 0x2d407f8545069a 0x3c53f8188801f 0x2c05a82a30662 0x1c00980050bc6) (w 0xd443240038006 0xbe44368867021e 0x1ba400181570622 0xc00840058006))) (q (q (w 0xea002c005000f 0x29c575801b017e 0x18ac2a58549029a 0x7ec4968b050c52) (w 0x7140d3400b876a 0x29d401e814100d6 0x1d3c423804f03a2 0xd4c50383650b2e)) (q (w 0x2cc41b400f8cde 0x25d400587fb0027 0x8403987e48017 0xd84408800f0016) (w 0x1d3c002866f02b2 0x16001886d10ce 0x1bc01f80c70139 0x1e441b2836102e2))))) (q (q (q (q (w 0x19bc0a7866d00ca 0x165c0c5854511ee 0xbe447e886710c6 0x1c001886d000a) (w 0x31c2858970800b 0x1c4400e80950762 0x75404880b9016e 0xa94337835306c6)) (q (w 0x1d3c32482f912da 0x14b429584030a8e 0x25b2003c003108e 0x211c2a380070e72) (w 0x1e00188650006 0x1244be80130261 0x116c483846500e6 0xd8c1b081711022))) (q (q (w 0x12c4337835306ca 0x2e0038003188a 0xd8c0b884651331 0x2c431866f06ca) (w 0xc43280070962 0x1cc1248082800f 0x20444d888250017 0x148c4238005122e)) (q (w 0xb82007c0070006 0x6941a9820d001a 0x1e7433785970396 0x218c08889171456) (w 0x21944238491001e 0x1c29385230a52 0x13ba003c66d0006 0x21b2006c4a9008a)))) (q (q (q (w 0xc00880070006 0x36248800c800f 0xc43680031351 0x6ec0e48088801f) (w 0xdbc119800900d6 0x87417683270656 0x240e2815c8013 0x140038c450086)) (q (w 0xc436800f0006 0x334047806c800f 0x2c431859701ea 0x1d3c2938523108e) (w 0x1542488ad101fa 0x2094336800982d6 0x261c27387988017 0x32005c00b06b6))) (q (q (w 0x40c39c86cf0012 0xbc1d880a70dba 0x295c25484a7033e 0x124456880550016) (w 0x1c002874f01fa 0xc4368003001e 0x205a001c0030022 0x45a002c87913ee)) (q (w 0x6043bd831b024e 0x75c34e40078552 0x2e33d80928013 0x362488a2710f1) (w 0x2054063810f0145 0x34513819b0576 0x36198849113ae 0x16b40798063051d)))))) (q (q (q (q (w 0x275c0068991000a 0xbe419880010922 0x34434e83530bd6 0x1600185f5011a) (w 0xa9c4c880611025 0x124402a862f0542 0x144e980010016 0x44e981b30006)) (q (w 0x2772005c0050006 0x209c1988355000e 0x152c2a485451026 0x275c467854510e2) (w 0x2c2f288fd01ca 0x1400182f90002 0x274c4678000800b 0x13406882a30012))) (q (q (w 0x160018005027a 0x1400181d90001 0x17d44dd80fe800f 0x124408e82a1000e) (w 0x1e0018001000a 0x2d40b482a3119d 0x14003804d027a 0xaf2002c0030002)) (q (w 0x2b442a4801b00d2 0x1e315816b014e 0x124400082f90062 0x2600280030002) (w 0x1c56880570c5d 0x1244433810f00aa 0x1c0e18002800f 0xbe400480030002)))) (w 0x3840028011000a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready3 : (runProg 6 (evenMask 217) (yy_bank2,get4 yy_bank2 0) yy_prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  intro h32 h42 h44 h48 h50 h52 h58 h59 h61 h64 h111 h114 h119 h122 h123 h125 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u96 := (R u32 Z1587 32)
  have u106 := (R u42 Z2117 42)
  have u55 := (R u119 Z2806 119)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  let occ := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  by_cases h26 : occ 26
  · have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
    have u90 := (R u26 Z1269 26)
    have u145 := (R Z3477 u205 205)
    have u154 := (R Z3564 u207 207)
    have good : Claims4 f yy_s2178986 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4044,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z977 u52 52) u148 148),Z1831,(R u119 Z2850 119)⟩,⟨⟨(R u71 Z308 71),Z4162,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1150 71),Z2043,Z3296⟩,⟨(R (R Z551 u44 44) u140 140),(R u32 Z1394 32),(R u42 Z2334 42),Z3663⟩,⟨(R u71 Z720 71),(R u32 Z1589 32),Z2681,Z3959⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4080,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1008,Z1866,(R u119 Z2894 119)⟩,⟨Z368,(R u57 (R u26 Z1220 26) 57),(R u42 Z2124 42),Z3325⟩,⟨Z586,Z1457,Z2393,Z3817⟩,⟨(R u1 Z800 1),(R u65 Z1673 65),(R (R (R Z2726 u55 55) u61 61) u181 181),Z3978⟩⟩,⟨⟨⟨Z164,Z4111,Z164,Z164⟩,(R Z1054 u69 69),(R u6 Z1921 6),(R u122 Z3094 122)⟩,⟨(R u26 Z433 26),(R (R (R u26 Z1295 26) u58 58) u154 154),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3388⟩,⟨Z633,(R u32 (R u26 Z1493 26) 32),(R Z2486 u111 111),Z3911⟩,⟨Z872,Z1748,(R u50 Z2765 50),(R Z4000 u48 48)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4139,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1097 70),(R u7 Z1971 7),Z3200⟩,⟨Z495,(R (R Z1374 u89 89) u123 123),(R Z2275 u106 106),Z3506⟩,⟨(R u70 Z677 70),(R u32 Z1541 32),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3934⟩,⟨Z926,Z1783,(R Z2805 u114 114),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4063,(R u65 Z25 65),(R u65 Z25 65)⟩,Z986,Z1837,(R u119 Z2856 119)⟩,⟨⟨(R u71 Z312 71),Z4166,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u119 (R u71 Z1156 71) 119),Z2054,Z3307⟩,⟨Z560,Z1421,(R u42 Z2348 42),Z3689⟩,⟨(R Z735 u111 111),(R (R (R u32 Z1609 32) u64 64) u160 160),Z2691,(R Z3964 u48 48)⟩⟩,⟨⟨⟨Z88,Z4085,Z88,Z88⟩,(R Z1028 u5 5),Z1880,(R u57 Z2926 57)⟩,⟨(R u1 Z379 1),(R u57 Z1229 57),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3352⟩,⟨(R Z601 u5 5),(R Z1478 u125 125),Z2398,Z3868⟩,⟨(R Z814 u145 145),(R u42 Z1695 42),(R (R Z2751 u113 113) u125 125),Z3982⟩⟩,⟨⟨⟨Z190,Z4126,Z190,Z190⟩,(R u6 Z1063 6),(R u70 Z1935 70),Z3158⟩,⟨Z448,(R (R Z1344 u59 59) u155 155),Z2254,Z3425⟩,⟨(R u6 Z648 6),(R u26 Z1499 26),(R u57 (R u50 Z2496 50) 57),Z3920⟩,⟨(R (R Z897 u90 90) u114 114),Z1754,(R u50 Z2770 50),Z4006⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4144 u48 48),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1105,(R u119 (R u71 Z1994 71) 119),(R Z3208 u125 125)⟩,⟨Z510,(R u26 Z1378 26),Z2283,Z3522⟩,⟨(R u7 Z688 7),Z1549,Z2594,Z3938⟩,⟨Z933,Z1794,(R u119 Z2836 119),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4069 u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,Z994,Z1845,(R (R (R (R Z2880 u52 52) u55 55) u64 64) u184 184)⟩,⟨(R u7 (R u6 Z316 6) 7),(R u32 Z1178 32),(R u57 (R u42 Z2070 42) 57),(R Z3316 u96 96)⟩,⟨Z572,Z1428,Z2359,Z3746⟩,⟨(R Z761 u48 48),(R (R (R u32 Z1613 32) u64 64) u160 160),(R Z2695 u114 114),Z3970⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4089,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1037,Z1892,(R u122 (R u121 Z2973 121) 122)⟩,⟨(R u65 Z399 65),(R u57 Z1235 57),Z2170,Z3375⟩,⟨Z613,(R u32 (R u26 Z1482 26) 32),(R Z2406 u48 48),Z3899⟩,⟨Z845,(R u50 (R u42 Z1701 42) 50),Z2756,Z3988⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4130,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u6 Z1073 6),(R u70 Z1946 70),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z477,Z1353,Z2258,Z3446⟩,⟨(R u70 Z661 70),(R (R Z1533 u90 90) u96 96),(R u57 Z2503 57),(R Z3924 u48 48)⟩,⟨Z903,Z1768,Z2782,Z4010⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4154,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1118 7),Z2011,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z519,(R u32 Z1382 32),(R (R Z2301 u61 61) u173 173),Z3606⟩,⟨(R u7 Z700 7),Z1573,(R (R (R (R Z2619 u52 52) u55 55) u59 59) u179 179),Z3942⟩,⟨Z942,Z1798,(R u119 Z2840 119),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4074,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1001,Z1849,(R u119 Z2886 119)⟩,⟨(R u71 (R u70 Z342 70) 71),Z1196,(R u57 Z2078 57),Z3320⟩,⟨Z577,(R (R Z1450 u61 61) u157 157),Z2371,Z3756⟩,⟨(R Z789 u96 96),(R u1 Z1655 1),(R (R (R Z2721 u55 55) u61 61) u181 181),Z3974⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4107,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1045,(R u6 Z1912 6),(R u122 Z3090 122)⟩,⟨(R u26 Z424 26),(R (R (R u26 Z1291 26) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3382⟩,⟨Z622,(R u26 Z1487 26),(R Z2482 u111 111),Z3904⟩,⟨(R u26 Z856 26),(R Z1742 u114 114),(R u50 Z2760 50),Z3996⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4135,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1086 70),Z1952,(R u122 Z3196 122)⟩,⟨Z484,(R (R Z1370 u89 89) u123 123),Z2268,Z3498⟩,⟨(R u70 Z670 70),(R u32 Z1537 32),(R u50 Z2548 50),Z3930⟩,⟨Z916,Z1775,Z2793,Z4014⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4158,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1139 71),(R Z2033 u48 48),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨Z527,(R u32 (R u26 Z1388 26) 32),(R (R Z2326 u111 111) u125 125),Z3644⟩,⟨(R u7 Z706 7),Z1579,(R (R Z2644 u113 113) u123 123),Z3951⟩,⟨Z952,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u119 Z2845 119),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4045,(R u65 Z21 65),(R u65 Z21 65)⟩,Z981,Z1832,(R u119 Z2853 119)⟩,⟨⟨(R u71 Z309 71),Z4163,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u119 (R u71 Z1152 71) 119),Z2045,Z3298⟩,⟨(R (R Z552 u44 44) u140 140),Z1409,(R u42 Z2335 42),Z3665⟩,⟨(R u71 Z723 71),(R u32 Z1590 32),Z2682,Z3960⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4081,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1019,Z1869,Z2896⟩,⟨(R u1 Z370 1),(R u57 (R u26 Z1223 26) 57),(R u42 Z2126 42),Z3327⟩,⟨Z590,Z1468,Z2394,Z3823⟩,⟨(R u1 Z804 1),(R u65 Z1679 65),(R u119 Z2729 119),Z3979⟩⟩,⟨⟨⟨Z187,Z4112,Z187,Z187⟩,(R Z1056 u69 69),(R u6 Z1923 6),Z3095⟩,⟨(R u42 Z434 42),Z1322,(R (R Z2220 u105 105) u123 123),Z3390⟩,⟨(R u6 Z638 6),(R u32 (R u26 Z1494 26) 32),Z2487,Z3912⟩,⟨(R Z892 u90 90),Z1749,(R u50 Z2766 50),Z4003⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4141 u48 48),(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1100 70),(R u7 Z1973 7),(R u122 Z3201 122)⟩,⟨Z496,Z1375,Z2276,Z3517⟩,⟨(R u70 Z679 70),(R u32 Z1543 32),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3935⟩,⟨Z928,Z1784,(R u119 Z2833 119),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4065,(R u65 Z26 65),(R u65 Z26 65)⟩,Z988,Z1839,(R u119 Z2857 119)⟩,⟨⟨(R u71 Z313 71),Z4167,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1163,Z2060,(R Z3312 u96 96)⟩,⟨Z563,(R (R Z1423 u90 90) u96 96),(R Z2353 u48 48),Z3690⟩,⟨Z739,(R (R (R u32 Z1610 32) u64 64) u160 160),Z2692,Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4086,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1032,Z1883,(R u57 Z2927 57)⟩,⟨(R u1 Z386 1),(R u57 Z1231 57),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3353⟩,⟨(R Z602 u5 5),(R (R Z1479 u89 89) u125 125),Z2399,Z3896⟩,⟨(R u65 Z824 65),(R u50 Z1696 50),Z2753,Z3985⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4127,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1067 6),(R u70 Z1938 70),Z3178⟩,⟨(R (R Z472 u90 90) u106 106),(R (R Z1345 u59 59) u155 155),Z2255,Z3427⟩,⟨(R u6 Z650 6),Z1516,(R u57 (R u50 Z2497 50) 57),Z3921⟩,⟨Z898,Z1757,(R u50 Z2771 50),Z4007⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4145 u48 48),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1110,(R u71 Z1997 71),Z3211⟩,⟨Z512,(R u26 Z1379 26),(R (R Z2297 u61 61) u173 173),Z3524⟩,⟨(R u7 Z691 7),Z1560,(R (R (R (R Z2615 u52 52) u55 55) u59 59) u179 179),Z3939⟩,⟨Z935,Z1795,(R u119 Z2837 119),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4071,(R u65 Z33 65),(R u65 Z33 65)⟩,Z998,Z1846,(R (R (R (R Z2881 u52 52) u55 55) u64 64) u184 184)⟩,⟨(R u7 (R u6 Z317 6) 7),(R u32 Z1181 32),(R u57 (R u42 Z2072 42) 57),Z3317⟩,⟨Z574,Z1433,Z2363,Z3749⟩,⟨Z772,Z1640,(R Z2697 u114 114),Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4103,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1039,Z1895,(R u122 (R (R (R Z2998 u90 90) u106 106) u114 114) 122)⟩,⟨(R u65 Z405 65),(R u26 Z1274 26),Z2181,Z3376⟩,⟨Z616,(R u32 Z1483 32),Z2473,Z3900⟩,⟨(R u26 Z847 26),(R u42 Z1704 42),Z2757,Z3991⟩⟩,⟨⟨⟨(R u6 Z260 6),Z4131,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u6 Z1074 6),(R u70 Z1949 70),(R (R (R Z3182 u61 61) u64 64) u190 190)⟩,⟨Z478,Z1354,Z2259,Z3470⟩,⟨(R u70 Z664 70),Z1534,(R u57 Z2505 57),Z3927⟩,⟨Z905,Z1769,Z2783,Z4011⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4155,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1122 7),Z2014,(R (R (R (R Z3236 u55 55) u59 59) u64 64) u191 191)⟩,⟨Z521,Z1384,Z2311,Z3611⟩,⟨(R u7 Z701 7),Z1575,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3944⟩,⟨Z945,Z1799,(R u119 Z2841 119),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4075,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1002,Z1850,(R u119 Z2890 119)⟩,⟨(R u71 (R u70 Z343 70) 71),Z1202,(R u57 Z2080 57),Z3321⟩,⟨Z578,(R (R Z1451 u61 61) u157 157),(R Z2377 u106 106),Z3757⟩,⟨Z792,(R u1 Z1659 1),(R (R (R Z2722 u55 55) u61 61) u181 181),Z3975⟩⟩,⟨⟨⟨Z141,Z4108,Z141,Z141⟩,Z1048,(R u6 Z1915 6),(R u122 Z3091 122)⟩,⟨(R u42 Z425 42),(R (R (R u26 Z1292 26) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3384⟩,⟨Z625,(R u26 Z1488 26),(R Z2483 u111 111),Z3906⟩,⟨(R u50 Z858 50),(R (R Z1744 u106 106) u114 114),Z2761,Z3997⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4136,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1089 70),Z1958,(R u122 Z3197 122)⟩,⟨Z487,(R (R Z1371 u89 89) u123 123),Z2269,Z3500⟩,⟨(R u70 Z673 70),(R u32 Z1538 32),(R u50 Z2551 50),Z3931⟩,⟨Z919,Z1777,Z2794,Z4017⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4159,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1142 71),(R Z2035 u48 48),Z3292⟩,⟨Z528,(R u26 Z1390 26),(R (R Z2327 u105 105) u125 125),Z3645⟩,⟨(R Z709 u143 143),(R Z1581 u96 96),Z2678,Z3952⟩,⟨Z957,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u119 Z2846 119),(R Z4040 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4046,(R u65 Z22 65),(R u65 Z22 65)⟩,Z982,Z1833,(R u119 Z2854 119)⟩,⟨⟨(R u71 Z310 71),Z4164,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1153 71),Z2048,Z3302⟩,⟨(R (R Z553 u44 44) u140 140),Z1410,(R u42 Z2336 42),Z3668⟩,⟨(R u71 Z726 71),(R u32 Z1592 32),Z2683,Z3962⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4082 u48 48),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1025 u5 5),(R Z1874 u5 5),Z2897⟩,⟨(R u1 Z373 1),(R u57 (R u26 Z1225 26) 57),(R u42 Z2135 42),Z3328⟩,⟨Z596,(R (R Z1476 u89 89) u125 125),Z2395,Z3854⟩,⟨(R u1 Z806 1),(R (R Z1687 u105 105) u113 113),Z2736,Z3980⟩⟩,⟨⟨⟨Z188,Z4123,Z188,Z188⟩,Z1057,(R u6 Z1924 6),Z3096⟩,⟨(R u42 (R u26 Z437 26) 42),Z1334,(R (R Z2221 u111 111) u123 123),Z3422⟩,⟨(R u6 Z642 6),(R u32 Z1496 32),(R u57 (R u50 Z2490 50) 57),Z3916⟩,⟨(R (R Z895 u90 90) u114 114),Z1751,Z2767,Z4004⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4142 u48 48),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1102 70),(R u7 Z1976 7),(R u122 Z3202 122)⟩,⟨Z506,(R u32 (R u26 Z1376 26) 32),Z2278,Z3519⟩,⟨Z682,(R u32 Z1544 32),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3936⟩,⟨Z929,Z1786,(R u119 Z2834 119),(R Z4024 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4067,(R u65 Z27 65),(R u65 Z27 65)⟩,Z990,Z1841,(R u119 Z2858 119)⟩,⟨(R u71 (R Z314 u69 69) 71),(R u32 Z1172 32),Z2061,(R Z3314 u96 96)⟩,⟨Z569,(R (R Z1424 u90 90) u96 96),Z2357,Z3691⟩,⟨(R u32 Z745 32),(R (R (R u32 Z1611 32) u64 64) u160 160),Z2693,Z3968⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4087,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1034,Z1886,(R u57 Z2928 57)⟩,⟨(R Z391 u137 137),(R u57 Z1232 57),(R (R (R u42 Z2142 42) u58 58) u170 170),Z3372⟩,⟨(R Z605 u5 5),(R (R Z1480 u89 89) u125 125),Z2401,Z3897⟩,⟨(R u65 Z830 65),(R u42 Z1698 42),(R u50 Z2754 50),Z3986⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4128,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1069 6),(R u70 Z1940 70),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R (R Z473 u90 90) u106 106),(R (R Z1346 u59 59) u155 155),Z2256,Z3441⟩,⟨(R u6 Z651 6),Z1517,(R u57 Z2499 57),Z3922⟩,⟨Z900,Z1760,Z2777,Z4008⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4146 u48 48),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1113 7),(R u119 (R u71 Z2000 71) 119),(R (R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64) u191 191)⟩,⟨Z513,(R u32 Z1380 32),(R Z2298 u173 173),Z3547⟩,⟨(R u7 Z694 7),Z1571,(R (R (R (R Z2616 u52 52) u55 55) u59 59) u179 179),Z3940⟩,⟨Z937,Z1796,(R u119 Z2838 119),Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4072,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z999,Z1847,(R (R (R (R Z2884 u52 52) u55 55) u64 64) u184 184)⟩,⟨(R u7 (R u6 Z318 6) 7),Z1186,(R u57 (R u42 Z2074 42) 57),Z3318⟩,⟨Z575,Z1439,Z2365,Z3750⟩,⟨Z778,(R u1 Z1644 1),Z2700,Z3972⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4104,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1041,(R Z1901 u69 69),Z3052⟩,⟨(R (R Z417 u89 89) u105 105),(R u26 Z1277 26),Z2183,Z3378⟩,⟨Z618,(R u32 Z1484 32),Z2477,Z3901⟩,⟨(R u26 Z850 26),(R u50 (R u42 Z1707 42) 50),(R u50 Z2758 50),Z3992⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4132 u48 48),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1076 6),(R u70 Z1950 70),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z480,Z1356,Z2266,Z3471⟩,⟨(R u70 Z667 70),(R u32 Z1535 32),(R u57 Z2506 57),Z3928⟩,⟨Z907,Z1771,Z2787,Z4012⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4156,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1124 7),Z2017,(R (R (R (R Z3237 u55 55) u59 59) u61 61) u191 191)⟩,⟨Z522,(R u32 (R u26 Z1386 26) 32),(R (R (R Z2323 u105 105) u111 111) u125 125),Z3613⟩,⟨(R u7 Z703 7),Z1576,(R u119 Z2627 119),Z3946⟩,⟨Z947,Z1800,(R u119 Z2843 119),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4076,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1003,Z1851,(R u119 Z2891 119)⟩,⟨(R u71 (R u70 Z344 70) 71),(R Z1210 u96 96),(R u57 Z2081 57),Z3322⟩,⟨Z579,(R (R Z1453 u61 61) u157 157),(R Z2380 u106 106),Z3810⟩,⟨(R u1 Z795 1),(R Z1661 u161 161),(R (R Z2723 u55 55) u181 181),Z3976⟩⟩,⟨⟨⟨Z162,Z4109,Z162,Z162⟩,(R Z1051 u69 69),(R u6 Z1918 6),(R u122 Z3092 122)⟩,⟨(R u42 Z428 42),(R (R (R u26 Z1293 26) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3385⟩,⟨(R Z627 u69 69),Z1490,(R Z2484 u111 111),Z3909⟩,⟨(R u50 (R u26 Z860 26) 50),(R (R Z1745 u106 106) u114 114),Z2762,Z3998⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4137,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1091 70),(R u7 Z1965 7),Z3198⟩,⟨Z490,(R (R Z1372 u89 89) u123 123),(R Z2272 u106 106),Z3501⟩,⟨(R u70 Z674 70),(R u32 Z1539 32),(R u50 Z2560 50),Z3932⟩,⟨Z921,Z1778,(R Z2800 u114 114),Z4018⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4160,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1144 71),Z2038,Z3293⟩,⟨Z532,(R u26 Z1391 26),(R (R (R Z2328 u105 105) u111 111) u125 125),Z3651⟩,⟨(R u71 Z714 71),(R Z1584 u96 96),Z2679,Z3955⟩,⟨(R (R Z973 u52 52) u148 148),(R (R (R Z1825 u44 44) u52 52) u164 164),(R u119 Z2847 119),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4047,(R u65 Z23 65),(R u65 Z23 65)⟩,Z984,Z1835,(R u119 Z2855 119)⟩,⟨⟨(R u71 Z311 71),Z4165,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u119 (R u71 Z1155 71) 119),Z2051,Z3304⟩,⟨Z559,Z1411,(R u42 Z2346 42),Z3670⟩,⟨(R u71 Z729 71),(R u32 Z1601 32),Z2690,(R Z3963 u48 48)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4084,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1027 u5 5),(R Z1876 u5 5),Z2911⟩,⟨(R u1 Z376 1),(R u57 (R u26 Z1226 26) 57),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3351⟩,⟨Z599,(R (R Z1477 u89 89) u125 125),Z2396,Z3866⟩,⟨(R u1 Z811 1),Z1693,(R u119 Z2742 119),Z3981⟩⟩,⟨⟨⟨Z189,(R Z4124 u48 48),Z189,Z189⟩,(R u6 Z1060 6),(R u6 Z1925 6),(R Z3103 u123 123)⟩,⟨(R u42 (R u26 Z440 26) 42),Z1336,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3424⟩,⟨(R u6 Z644 6),(R u32 Z1497 32),(R u57 (R u50 Z2493 50) 57),Z3919⟩,⟨(R (R Z896 u90 90) u114 114),Z1752,Z2768,Z4005⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4143 u48 48),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1103 70),(R u71 Z1988 71),(R u122 Z3203 122)⟩,⟨Z507,(R u26 Z1377 26),Z2280,Z3521⟩,⟨Z686,Z1547,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3937⟩,⟨Z931,Z1789,(R u119 Z2835 119),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4068,(R u65 Z31 65),(R u65 Z31 65)⟩,Z992,Z1842,Z2859⟩,⟨Z315,(R u32 Z1174 32),(R u57 (R u42 Z2067 42) 57),(R Z3315 u96 96)⟩,⟨Z570,(R (R Z1427 u90 90) u96 96),Z2358,Z3696⟩,⟨(R u32 Z751 32),(R (R (R u32 Z1612 32) u64 64) u160 160),(R Z2694 u114 114),Z3969⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4088,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1035,Z1889,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u65 Z396 65),(R u57 Z1234 57),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3373⟩,⟨Z610,Z1481,(R Z2404 u48 48),Z3898⟩,⟨(R (R Z840 u89 89) u113 113),(R u50 Z1699 50),Z2755,Z3987⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4129,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1071 6),(R u70 Z1944 70),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z474,(R (R Z1347 u59 59) u155 155),Z2257,Z3445⟩,⟨(R u6 Z653 6),(R (R Z1528 u90 90) u96 96),(R u57 Z2502 57),(R Z3923 u48 48)⟩,⟨Z902,Z1763,Z2781,Z4009⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4153,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1116 7),(R u119 (R u71 Z2003 71) 119),(R (R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64) u191 191)⟩,⟨Z516,(R u32 Z1381 32),(R (R Z2299 u61 61) u173 173),Z3548⟩,⟨(R u7 Z695 7),Z1572,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3941⟩,⟨Z939,Z1797,(R u119 Z2839 119),Z4030⟩⟩⟩,⟨⟨⟨⟨Z35,Z4073,Z35,Z35⟩,Z1000,Z1848,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u7 (R u6 Z319 6) 7),Z1190,(R u57 Z2076 57),Z3319⟩,⟨Z576,(R Z1449 u157 157),Z2369,Z3752⟩,⟨(R Z786 u96 96),(R u1 Z1647 1),Z2707,Z3973⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4105 u48 48),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1043,Z1905,(R u122 Z3089 122)⟩,⟨Z421,(R u26 Z1286 26),Z2188,Z3380⟩,⟨Z619,(R u32 Z1485 32),Z2481,Z3902⟩,⟨(R u50 (R u26 Z854 26) 50),(R u50 (R u42 Z1710 42) 50),(R u50 Z2759 50),Z3995⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4134,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1077 6),(R u70 Z1951 70),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z481,Z1365,Z2267,Z3472⟩,⟨(R u70 Z668 70),(R u32 Z1536 32),(R u50 Z2547 50),Z3929⟩,⟨Z913,Z1774,Z2788,Z4013⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4157,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1127 7),Z2023,(R u119 Z3246 119)⟩,⟨Z526,(R u32 (R u26 Z1387 26) 32),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3642⟩,⟨(R u7 Z704 7),Z1578,(R u119 Z2639 119),Z3950⟩,⟨Z951,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u119 Z2844 119),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4078,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1004,Z1852,(R u119 Z2892 119)⟩,⟨(R u71 (R u70 Z345 70) 71),(R Z1213 u96 96),(R u42 Z2122 42),Z3323⟩,⟨Z580,(R (R Z1454 u61 61) u157 157),(R Z2381 u106 106),Z3813⟩,⟨(R u1 Z798 1),(R u65 Z1670 65),(R (R (R Z2724 u55 55) u61 61) u181 181),Z3977⟩⟩,⟨⟨⟨Z163,Z4110,Z163,Z163⟩,(R Z1053 u69 69),(R u6 Z1920 6),(R u122 Z3093 122)⟩,⟨(R u42 (R u26 Z431 26) 42),(R (R (R u26 Z1294 26) u58 58) u154 154),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3386⟩,⟨(R Z628 u69 69),(R u32 (R u26 Z1492 26) 32),(R Z2485 u111 111),Z3910⟩,⟨(R u50 (R u26 Z863 26) 50),Z1746,(R u50 Z2764 50),(R Z3999 u48 48)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4138,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1095 70),(R u7 Z1967 7),Z3199⟩,⟨Z493,(R Z1373 u123 123),(R Z2273 u106 106),Z3505⟩,⟨(R u70 Z676 70),(R u32 Z1540 32),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3933⟩,⟨Z925,Z1780,(R Z2801 u114 114),Z4020⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4161,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u119 (R u71 Z1146 71) 119),Z2042,Z3295⟩,⟨(R (R Z550 u44 44) u140 140),(R u32 Z1393 32),Z2329,Z3661⟩,⟨(R u71 Z717 71),(R Z1585 u96 96),Z2680,Z3956⟩,⟨(R (R Z975 u52 52) u148 148),Z1828,(R u119 Z2849 119),Z4043⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f yy_bank0 := spliceBase (depth:=6) (n:=217) (p:=yy_prog0) (a:=yy_delta0) baseGood baseGood yy_ready0
    have checked1 : Good4 f yy_bank1 := spliceBase (depth:=6) (n:=217) (p:=yy_prog1) (a:=yy_delta1) baseGood checked0 yy_ready1
    have checked2 : Good4 f yy_bank2 := spliceBase (depth:=6) (n:=217) (p:=yy_prog2) (a:=yy_delta2) baseGood checked1 yy_ready2
    exact refute (finish_target 6 217 checked2 yy_prog3 yy_ready3)
  · have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
    have u142 := (R Z3452 u207 207)
    have good : Claims4 f s2474881 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z1027 u5 5),Z2017,Z3415⟩,⟨(R u71 Z301 71),Z1322,Z2339,Z3904⟩,⟨(R (R Z551 u44 44) u140 140),(R u32 Z1538 32),(R (R (R Z2721 u55 55) u61 61) u181 181),Z3987⟩,⟨(R u32 Z745 32),Z1786,Z2897,Z4071⟩⟩,⟨⟨(R u6 (R u1 Z36 1) 6),(R u6 Z1067 6),(R u57 Z2078 57),Z3505⟩,⟨(R u71 (R u70 Z343 70) 71),(R u32 Z1381 32),Z2396,Z3928⟩,⟨(R Z601 u5 5),Z1578,Z2761,Z4009⟩,⟨(R (R Z840 u89 89) u113 113),Z1842,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z4103⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1124 7),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3611⟩,⟨(R u42 Z434 42),Z1433,(R u57 (R u50 Z2497 50) 57),(R Z3947 u26 26)⟩,⟨(R u6 Z648 6),(R u1 Z1653 1),Z2794,Z4029⟩,⟨Z919,Z1886,Z3292,(R Z4132 u48 48)⟩⟩,⟨⟨(R u70 Z271 70),(R u32 Z1181 32),Z2276,Z3752⟩,⟨Z501,(R u32 Z1485 32),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3971⟩,⟨(R u7 Z695 7),(R Z1742 u114 114),(R u119 Z2847 119),(R Z4049 u26 26)⟩,⟨(R (R Z975 u52 52) u148 148),(R u70 Z1944 70),Z3328,Z4156⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1037,Z2042,Z3443⟩,⟨(R u71 Z309 71),(R (R Z1344 u59 59) u155 155),Z2357,(R Z3908 u26 26)⟩,⟨Z563,(R u32 Z1543 32),(R (R Z2725 u61 61) u181 181),Z3995⟩,⟨Z778,Z1799,(R u57 Z2928 57),Z4075⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u6 Z1074 6),(R u42 Z2122 42),Z3521⟩,⟨(R u1 Z373 1),(R u32 Z1393 32),(R Z2404 u48 48),Z3932⟩,⟨Z613,(R Z1585 u96 96),(R u50 Z2766 50),Z4013⟩,⟨(R Z866 u26 26),Z1850,(R u122 Z3196 122),Z4108⟩⟩,⟨⟨Z164,(R u119 (R u71 Z1146 71) 119),(R (R Z2220 u105 105) u123 123),Z3661⟩,⟨Z459,(R (R Z1452 u61 61) u157 157),(R u57 Z2506 57),Z3952⟩,⟨(R Z656 u142 142),(R u65 Z1670 65),(R u119 Z2834 119),Z4033⟩,⟨Z928,(R Z1901 u69 69),Z3307,Z4137⟩⟩,⟨⟨(R u70 Z276 70),Z1202,(R (R Z2301 u61 61) u173 173),Z3810⟩,⟨Z507,(R u32 Z1497 32),(R (R Z2644 u113 113) u123 123),Z3975⟩,⟨(R u7 Z703 7),Z1749,(R u119 Z2857 119),(R (R Z4055 u26 26) u48 48)⟩,⟨Z992,Z1958,Z3372,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1045,Z2051,Z3472⟩,⟨(R u71 Z313 71),Z1354,Z2365,Z3916⟩,⟨Z578,Z1550,(R (R Z2751 u113 113) u125 125),(R Z3999 u48 48)⟩,⟨(R u1 Z795 1),(R (R (R Z1824 u44 44) u52 52) u164 164),(R u122 (R u121 Z2979 121) 122),Z4081⟩⟩,⟨⟨Z88,(R u70 Z1091 70),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3550⟩,⟨(R u1 Z385 1),Z1404,(R Z2482 u111 111),Z3936⟩,⟨Z625,(R u32 Z1601 32),(R u50 Z2771 50),Z4017⟩,⟨Z882,Z1863,(R Z3208 u125 125),Z4123⟩⟩,⟨⟨(R u6 Z255 6),(R u71 Z1153 71),Z2255,Z3670⟩,⟨Z478,Z1468,(R u50 Z2560 50),Z3960⟩,⟨(R u70 Z673 70),Z1693,(R u119 Z2838 119),(R Z4040 u48 48)⟩,⟨Z939,(R u6 Z1918 6),Z3317,(R Z4142 u48 48)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z1231 57),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3866⟩,⟨Z516,Z1516,Z2683,Z3979⟩,⟨(R u71 Z714 71),Z1760,(R (R (R (R Z2881 u52 52) u55 55) u64 64) u184 184),(R Z4060 u26 26)⟩,⟨Z1001,(R u7 Z1973 7),Z3378,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1057,(R u57 (R u42 Z2070 42) 57),Z3495⟩,⟨(R u7 (R u6 Z317 6) 7),(R (R Z1372 u89 89) u123 123),(R Z2381 u106 106),Z3922⟩,⟨Z586,Z1572,Z2757,Z4005⟩,⟨(R u1 Z804 1),Z1833,(R Z3103 u123 123),Z4086⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1113 7),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3559⟩,⟨(R (R Z417 u89 89) u105 105),(R Z1426 u96 96),(R Z2486 u111 111),Z3941⟩,⟨(R u6 Z638 6),(R (R (R u32 Z1612 32) u64 64) u160 160),Z2783,(R Z4024 u48 48)⟩,⟨Z905,(R Z1875 u5 5),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z4128⟩⟩,⟨⟨(R u6 Z261 6),(R u32 Z1168 32),Z2267,Z3696⟩,⟨Z487,(R (R Z1480 u89 89) u125 125),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3967⟩,⟨Z686,(R u42 Z1704 42),(R u119 Z2843 119),Z4045⟩,⟨Z952,(R u6 Z1925 6),Z3321,(R Z4146 u48 48)⟩⟩,⟨⟨(R u7 Z295 7),(R Z1237 u26 26),Z2329,Z3898⟩,⟨Z526,Z1534,(R Z2695 u114 114),(R Z3983 u26 26)⟩,⟨(R u71 Z729 71),Z1774,(R u119 Z2890 119),Z4065⟩,⟨Z1013,(R u71 Z1997 71),Z3385,Z1013⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1032,(R Z2033 u48 48),Z3417⟩,⟨(R u71 Z302 71),Z1333,(R u42 Z2346 42),Z3905⟩,⟨(R (R Z552 u44 44) u140 140),(R u32 Z1539 32),(R (R (R Z2722 u55 55) u61 61) u181 181),Z3988⟩,⟨(R u32 Z751 32),Z1789,Z2911,Z4072⟩⟩,⟨⟨(R u6 (R u1 Z40 1) 6),(R u6 Z1069 6),(R u57 Z2080 57),Z3506⟩,⟨(R u71 (R u70 Z344 70) 71),(R u32 Z1382 32),Z2398,Z3929⟩,⟨(R Z602 u5 5),Z1579,Z2762,Z4010⟩,⟨Z845,Z1847,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z4104⟩⟩,⟨⟨Z141,(R u7 Z1127 7),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3613⟩,⟨(R Z442 u26 26),(R Z1449 u157 157),(R u57 Z2499 57),(R Z3948 u26 26)⟩,⟨(R u6 Z650 6),(R u1 Z1655 1),(R Z2800 u114 114),Z4030⟩,⟨Z921,Z1889,Z3293,Z4134⟩⟩,⟨⟨(R u70 Z273 70),Z1186,Z2278,Z3754⟩,⟨Z503,Z1490,(R (R (R (R Z2619 u52 52) u55 55) u59 59) u179 179),Z3972⟩,⟨(R u7 Z697 7),(R (R Z1744 u106 106) u114 114),(R u119 Z2849 119),(R Z4051 u26 26)⟩,⟨(R (R Z976 u52 52) u148 148),(R u70 Z1949 70),Z3351,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1039,Z2045,Z3445⟩,⟨(R u71 Z310 71),(R (R Z1345 u59 59) u155 155),Z2358,Z3910⟩,⟨Z574,(R u32 Z1544 32),(R (R (R Z2726 u55 55) u61 61) u181 181),Z3996⟩,⟨(R Z786 u96 96),Z1800,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z4076⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u6 Z1076 6),(R u42 Z2124 42),Z3522⟩,⟨(R u1 Z376 1),(R u32 Z1394 32),(R Z2406 u48 48),Z3933⟩,⟨Z616,(R u32 Z1589 32),Z2767,Z4014⟩,⟨Z872,Z1851,Z3200,Z4110⟩⟩,⟨⟨Z187,(R u71 Z1148 71),(R (R Z2221 u111 111) u123 123),Z3663⟩,⟨(R Z472 u106 106),(R (R Z1453 u61 61) u157 157),(R u50 Z2547 50),Z3955⟩,⟨(R u70 Z661 70),(R u65 Z1673 65),(R u119 Z2835 119),Z4034⟩,⟨Z929,(R u6 Z1912 6),(R Z3312 u96 96),Z4138⟩⟩,⟨⟨(R u70 Z277 70),(R Z1210 u96 96),(R (R Z2302 u61 61) u173 173),Z3817⟩,⟨Z510,(R Z1506 u26 26),Z2679,Z3976⟩,⟨(R u7 Z704 7),Z1752,(R u119 Z2858 119),(R Z4057 u26 26)⟩,⟨Z994,(R u7 Z1965 7),Z3373,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1048,Z2054,Z3488⟩,⟨(R u71 (R Z314 u69 69) 71),Z1365,Z2369,Z3919⟩,⟨Z579,Z1552,Z2753,(R Z4000 u48 48)⟩,⟨(R u1 Z798 1),(R (R (R Z1825 u44 44) u52 52) u164 164),(R u122 (R (R Z2998 u106 106) u114 114) 122),(R Z4082 u48 48)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u70 Z1095 70),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3553⟩,⟨(R Z391 u137 137),Z1405,(R Z2483 u111 111),Z3937⟩,⟨(R Z627 u69 69),(R (R (R u32 Z1609 32) u64 64) u160 160),Z2777,Z4018⟩,⟨Z898,Z1866,Z3211,(R Z4124 u48 48)⟩⟩,⟨⟨(R u6 Z256 6),(R u119 (R u71 Z1155 71) 119),Z2256,Z3689⟩,⟨Z481,(R (R Z1476 u89 89) u125 125),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3962⟩,⟨(R u70 Z674 70),(R u50 Z1696 50),(R u119 Z2839 119),Z4042⟩,⟨Z942,(R u6 Z1920 6),Z3318,(R Z4143 u48 48)⟩⟩,⟨⟨(R u7 Z285 7),(R u57 Z1232 57),(R (R Z2326 u111 111) u125 125),Z3868⟩,⟨Z519,Z1517,Z2690,Z3980⟩,⟨(R u71 Z720 71),Z1763,(R (R (R Z2883 u55 55) u64 64) u184 184),(R Z4061 u26 26)⟩,⟨Z1002,(R u7 Z1976 7),Z3380,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u6 Z1060 6),(R u57 (R u42 Z2072 42) 57),Z3498⟩,⟨(R u7 (R u6 Z318 6) 7),(R (R Z1374 u89 89) u123 123),Z2393,(R Z3923 u48 48)⟩,⟨Z590,Z1573,(R u50 Z2758 50),Z4006⟩,⟨(R u1 Z806 1),Z1837,Z3158,Z4087⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1116 7),Z2170,Z3560⟩,⟨Z421,(R Z1427 u96 96),(R u57 (R u50 Z2490 50) 57),Z3942⟩,⟨(R u6 Z642 6),(R (R (R u32 Z1613 32) u64 64) u160 160),Z2787,Z4026⟩,⟨Z907,(R Z1876 u5 5),(R (R (R (R Z3236 u55 55) u59 59) u64 64) u191 191),Z4129⟩⟩,⟨⟨(R u6 Z262 6),(R u32 Z1172 32),(R Z2272 u106 106),Z3743⟩,⟨Z490,Z1481,Z2594,Z3968⟩,⟨(R u7 Z688 7),(R u50 Z1705 50),(R u119 Z2844 119),Z4046⟩,⟨Z954,(R u70 Z1935 70),Z3323,Z4153⟩⟩,⟨⟨(R u7 Z296 7),(R u122 Z1308 122),(R u42 Z2334 42),Z3900⟩,⟨Z527,(R u32 Z1535 32),(R Z2697 u114 114),(R Z3984 u26 26)⟩,⟨(R Z735 u111 111),Z1775,(R u119 Z2891 119),Z4067⟩,⟨Z1019,(R u119 (R u71 Z2000 71) 119),Z3386,Z1019⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1034,(R Z2035 u48 48),Z3427⟩,⟨(R u71 Z303 71),Z1334,(R u42 Z2348 42),Z3906⟩,⟨(R (R Z553 u44 44) u140 140),(R u32 Z1540 32),(R (R Z2723 u55 55) u181 181),Z3991⟩,⟨(R Z761 u48 48),Z1795,(R u57 Z2926 57),Z4073⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),(R u6 Z1071 6),(R u57 Z2081 57),Z3517⟩,⟨(R u71 (R u70 Z345 70) 71),Z1384,Z2399,Z3930⟩,⟨(R Z605 u5 5),(R Z1581 u96 96),(R u50 Z2764 50),Z4011⟩,⟨(R u50 Z849 50),Z1848,(R (R (R Z3183 u58 58) u61 61) u190 190),(R Z4105 u48 48)⟩⟩,⟨⟨Z161,(R u71 Z1142 71),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3642⟩,⟨Z450,(R (R Z1450 u61 61) u157 157),(R u57 Z2502 57),Z3950⟩,⟨(R u6 Z651 6),(R u1 Z1659 1),(R Z2801 u114 114),Z4031⟩,⟨Z925,Z1892,Z3298,Z4135⟩⟩,⟨⟨(R u70 Z274 70),Z1190,(R (R Z2297 u61 61) u173 173),Z3756⟩,⟨Z504,Z1491,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3973⟩,⟨(R u7 Z700 7),(R (R Z1745 u106 106) u114 114),(R u119 Z2850 119),(R Z4053 u26 26)⟩,⟨(R (R Z977 u52 52) u148 148),(R u70 Z1950 70),Z3352,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1041,Z2048,Z3446⟩,⟨(R u71 Z311 71),(R (R Z1346 u59 59) u155 155),Z2359,Z3911⟩,⟨Z575,Z1547,(R u119 Z2729 119),Z3997⟩,⟨(R Z789 u96 96),(R (R (R Z1820 u44 44) u52 52) u164 164),(R u122 (R u121 Z2973 121) 122),Z4078⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u6 Z1077 6),(R u42 Z2126 42),Z3524⟩,⟨(R u1 Z379 1),Z1395,(R Z2407 u48 48),Z3934⟩,⟨Z619,(R u32 Z1592 32),Z2768,Z4015⟩,⟨Z873,Z1852,(R u122 Z3202 122),Z4111⟩⟩,⟨⟨Z188,(R u71 Z1150 71),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3665⟩,⟨Z474,Z1457,(R u50 Z2548 50),Z3956⟩,⟨(R u70 Z667 70),(R u65 Z1679 65),(R u119 Z2836 119),Z4038⟩,⟨Z933,(R u6 Z1914 6),(R Z3313 u96 96),Z4139⟩⟩,⟨⟨(R u70 Z278 70),(R Z1213 u96 96),Z2311,Z3823⟩,⟨Z512,Z1512,Z2680,Z3977⟩,⟨(R u7 Z706 7),Z1754,Z2859,(R Z4058 u26 26)⟩,⟨Z998,(R u7 Z1967 7),Z3375,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1051 u69 69),Z2060,Z3489⟩,⟨Z315,(R (R Z1370 u89 89) u123 123),Z2371,Z3920⟩,⟨Z580,Z1560,(R u50 Z2754 50),Z4003⟩,⟨(R u1 Z800 1),Z1828,Z3052,Z4084⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u70 Z1100 70),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3555⟩,⟨(R u65 Z396 65),Z1409,(R Z2484 u111 111),Z3938⟩,⟨(R Z628 u69 69),(R (R (R u32 Z1610 32) u64 64) u160 160),Z2781,Z4020⟩,⟨Z900,Z1869,(R (R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64) u191 191),Z4126⟩⟩,⟨⟨(R u6 Z257 6),(R u119 (R u71 Z1156 71) 119),Z2258,Z3690⟩,⟨Z484,(R (R Z1477 u89 89) u125 125),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),(R Z3963 u48 48)⟩,⟨(R u70 Z677 70),(R u42 Z1698 42),(R u119 Z2840 119),Z4043⟩,⟨Z947,(R u6 Z1923 6),Z3319,(R Z4144 u48 48)⟩⟩,⟨⟨(R u7 Z286 7),(R u57 Z1234 57),(R (R Z2327 u105 105) u125 125),Z3896⟩,⟨Z521,(R Z1531 u96 96),Z2692,Z3981⟩,⟨(R u71 Z723 71),Z1768,(R (R (R (R Z2884 u52 52) u55 55) u64 64) u184 184),(R Z4062 u26 26)⟩,⟨Z1003,(R u71 Z1988 71),Z3382,Z4166⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u6 Z1063 6),(R u57 (R u42 Z2074 42) 57),Z3500⟩,⟨(R u7 (R u6 Z319 6) 7),Z1375,Z2394,(R Z3924 u48 48)⟩,⟨Z596,Z1575,(R u50 Z2759 50),Z4007⟩,⟨(R u65 Z824 65),Z1839,Z3178,Z4088⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1118 7),Z2181,Z3602⟩,⟨(R u42 Z425 42),Z1428,(R u57 (R u50 Z2493 50) 57),Z3944⟩,⟨(R u6 Z644 6),(R u1 Z1644 1),Z2788,Z4027⟩,⟨Z913,Z1880,(R u119 Z3246 119),Z4130⟩⟩,⟨⟨(R u6 Z263 6),Z1176,(R Z2273 u106 106),Z3749⟩,⟨Z493,(R u32 Z1483 32),(R (R (R (R Z2615 u52 52) u55 55) u59 59) u179 179),Z3969⟩,⟨(R u7 Z691 7),(R u50 (R u42 Z1707 42) 50),(R u119 Z2845 119),Z4047⟩,⟨Z957,(R u70 Z1938 70),Z3325,Z4154⟩⟩,⟨⟨(R u7 Z297 7),(R u122 Z1313 122),(R u42 Z2335 42),Z3901⟩,⟨Z528,(R u32 Z1536 32),Z2700,Z3985⟩,⟨Z739,Z1777,(R u119 Z2892 119),Z4068⟩,⟨Z1022,(R u119 (R u71 Z2003 71) 119),Z3388,Z1022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1035,(R Z2037 u48 48),Z3441⟩,⟨(R u71 Z308 71),Z1336,(R Z2353 u48 48),(R Z3907 u26 26)⟩,⟨Z560,(R u32 Z1541 32),(R (R (R Z2724 u55 55) u61 61) u181 181),Z3992⟩,⟨Z772,Z1798,(R u57 Z2927 57),Z4074⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u6 Z1073 6),(R u57 Z2083 57),Z3519⟩,⟨(R u1 Z370 1),Z1385,Z2401,Z3931⟩,⟨Z610,(R Z1584 u96 96),(R u50 Z2765 50),Z4012⟩,⟨(R u50 Z858 50),Z1849,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4107⟩⟩,⟨⟨Z163,(R u71 Z1144 71),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3645⟩,⟨Z453,(R (R Z1451 u61 61) u157 157),(R u57 Z2503 57),Z3951⟩,⟨(R u6 Z653 6),(R Z1661 u161 161),(R u119 Z2833 119),(R Z4032 u26 26)⟩,⟨Z926,Z1895,Z3304,Z4136⟩⟩,⟨⟨(R u70 Z275 70),Z1196,(R (R Z2299 u61 61) u173 173),Z3757⟩,⟨Z506,(R u32 Z1496 32),(R u119 Z2639 119),Z3974⟩,⟨(R u7 Z701 7),Z1746,(R u119 Z2855 119),(R Z4054 u26 26)⟩,⟨Z986,Z1952,Z3353,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1043,Z2049,Z3470⟩,⟨(R u71 Z312 71),(R (R Z1347 u59 59) u155 155),Z2363,Z3912⟩,⟨Z577,Z1549,(R u119 Z2742 119),Z3998⟩,⟨Z792,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u122 (R u121 Z2976 121) 122),Z4080⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u70 Z1089 70),(R u42 Z2135 42),Z3546⟩,⟨(R u1 Z382 1),Z1403,Z2473,Z3935⟩,⟨Z622,(R u32 Z1598 32),(R u50 Z2770 50),(R Z4016 u26 26)⟩,⟨Z876,Z1860,(R u122 Z3203 122),Z4112⟩⟩,⟨⟨Z190,(R u119 (R u71 Z1152 71) 119),Z2254,Z3668⟩,⟨Z477,Z1462,(R u50 Z2551 50),Z3959⟩,⟨(R u70 Z668 70),(R (R Z1687 u105 105) u113 113),(R u119 Z2837 119),Z4039⟩,⟨Z937,(R u6 Z1915 6),(R Z3316 u96 96),(R Z4141 u48 48)⟩⟩,⟨⟨(R u70 Z279 70),(R u57 Z1229 57),(R (R (R Z2323 u105 105) u111 111) u125 125),Z3854⟩,⟨Z513,Z1513,Z2681,Z3978⟩,⟨(R Z709 u143 143),Z1758,(R (R (R (R Z2880 u52 52) u55 55) u64 64) u184 184),(R Z4059 u26 26)⟩,⟨Z1000,(R u7 Z1971 7),Z3376,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1053 u69 69),(R u57 (R u42 Z2067 42) 57),Z3491⟩,⟨(R u7 (R u6 Z316 6) 7),(R (R Z1371 u89 89) u123 123),(R Z2380 u106 106),Z3921⟩,⟨Z581,Z1571,Z2755,Z4004⟩,⟨(R u1 Z802 1),Z1831,(R u122 Z3094 122),Z4085⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1105,(R (R (R u42 Z2142 42) u58 58) u170 170),Z3557⟩,⟨(R u65 Z405 65),Z1415,(R Z2485 u111 111),Z3940⟩,⟨Z633,(R (R (R u32 Z1611 32) u64 64) u160 160),Z2782,Z4022⟩,⟨Z902,(R Z1874 u5 5),(R (R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64) u191 191),Z4127⟩⟩,⟨⟨(R u6 Z259 6),Z1163,Z2266,Z3691⟩,⟨Z486,(R (R Z1479 u89 89) u125 125),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),(R Z3964 u48 48)⟩,⟨(R u70 Z679 70),(R u50 (R u42 Z1701 42) 50),(R u119 Z2841 119),Z4044⟩,⟨Z951,(R u6 Z1924 6),Z3320,(R Z4145 u48 48)⟩⟩,⟨⟨(R u7 Z287 7),(R u57 Z1235 57),(R (R (R Z2328 u105 105) u111 111) u125 125),Z3897⟩,⟨Z522,(R Z1533 u96 96),(R Z2694 u114 114),Z3982⟩,⟨(R u71 Z726 71),Z1769,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4063⟩,⟨Z1004,(R u119 (R u71 Z1994 71) 119),Z3384,Z4167⟩⟩⟩,⟨⟨⟨Z35,(R u6 Z1065 6),(R u57 Z2076 57),Z3501⟩,⟨(R u71 (R u70 Z342 70) 71),(R u32 Z1380 32),Z2395,Z3927⟩,⟨Z599,Z1576,(R u50 Z2760 50),Z4008⟩,⟨(R u65 Z830 65),Z1841,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z4089⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1122 7),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3606⟩,⟨(R u42 Z428 42),Z1429,(R u57 (R u50 Z2496 50) 57),Z3946⟩,⟨(R u6 Z647 6),(R u1 Z1647 1),Z2793,Z4028⟩,⟨Z916,Z1883,(R (R (R Z3260 u111 111) u123 123) u125 125),Z4131⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u32 Z1178 32),(R Z2275 u106 106),Z3750⟩,⟨Z495,(R u32 Z1484 32),(R (R (R (R Z2616 u52 52) u55 55) u59 59) u179 179),Z3970⟩,⟨(R u7 Z694 7),(R u50 (R u42 Z1710 42) 50),(R u119 Z2846 119),(R Z4048 u26 26)⟩,⟨Z963,(R u70 Z1940 70),Z3327,Z4155⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1316 u89 89),(R u42 Z2336 42),Z3902⟩,⟨(R (R Z550 u44 44) u140 140),(R u32 Z1537 32),Z2706,Z3986⟩,⟨(R u32 Z742 32),Z1780,Z2896,(R Z4069 u48 48)⟩,⟨(R Z1025 u5 5),Z2011,Z3390,(R Z1025 u5 5)⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
    have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
    exact refute (finish_target 6 217 checked1 prog2 ready2)
