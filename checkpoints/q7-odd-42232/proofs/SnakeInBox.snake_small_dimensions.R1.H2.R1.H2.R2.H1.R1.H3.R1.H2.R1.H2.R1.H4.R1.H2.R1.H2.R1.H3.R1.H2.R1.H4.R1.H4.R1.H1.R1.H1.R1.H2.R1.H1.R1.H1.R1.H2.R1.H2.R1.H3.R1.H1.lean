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
private def s2441550 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (node (lf 95119098552483) (lf 138551887888456) (lf 95119098552483) (lf 95119098552483)) (lf 8523341855) (lf 139103053766861)) (node (node (lf 385055) (lf 3227987) (lf 385055) (lf 385055)) (lf 129204361732267) (lf 118211393151171) (lf 132506789404841)) (node (node (lf 87421443301523) (lf 12080701492) (lf 87421443301523) (lf 87421443301523)) (lf 132503030849709) (lf 6241755205) (lf 62129856897071)) (node (node (lf 4093911069) (lf 117657945423896) (lf 4093911069) (lf 4093911069)) (lf 101717107875993) (lf 52232641470535) (lf 679987))) (node (node (node (lf 873787397950718084) (lf 3244303) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88858040197222780681601030) (lf 136353804124246) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4228358193) (lf 69825364451359)) (node (node (lf 401425) (lf 3187075) (lf 401425) (lf 401425)) (lf 4094042157) (lf 128106595147973) (lf 495455339820105802)) (node (node (lf 13745439023113) (lf 15436144742) (lf 13745439023113) (lf 13745439023113)) (lf 1482805) (lf 6376005711) (lf 132507192090799)) (node (node (lf 1302559) (lf 128654135607336) (lf 1302559) (lf 1302559)) (lf 34638576115739) (lf 123709622509769) (lf 141303956185273))) (node (node (node (lf 1237127) (lf 3195173) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 128658296356966) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13356277955) (lf 811043)) (node (node (lf 10134659219) (lf 12482723845) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 8560262142083443769480) (lf 62129722712109)) (node (node (lf 6789122479188201341064) (lf 12214255633) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 279253966913847318) (lf 1712209) (lf 9372026984762365821102)) (node (node (lf 12819095703) (lf 138550545711156) (lf 12819095703) (lf 12819095703)) (lf 4094124077) (lf 1794139) (lf 16980353213))) (node (node (node (lf 630813) (lf 3195187) (lf 630813) (lf 630813)) (lf 128104984289445) (lf 1630279) (lf 61029808136231)) (node (node (lf 6641530511650192507012) (lf 16107044869) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11745452199) (lf 129207314784459) (lf 132507057873069)) (node (node (lf 120407194837147) (lf 15704342545) (lf 120407194837147) (lf 120407194837147)) (lf 3825655833) (lf 8855446076609906966672) (lf 141303419347177)) (node (node (lf 2885984291) (lf 117660227125306) (lf 2885984291) (lf 2885984291)) (lf 103916399665309) (lf 120960977551514) (lf 141304359002353)))) (node (node (node (node (lf 548883) (lf 3350935) (lf 548883) (lf 548883)) (node (lf 810740302977712260) (lf 1835220) (lf 810740302977712260) (lf 810740302977712260)) (lf 69823216672815) (lf 123709890928797)) (node (node (lf 1433745) (lf 3342685) (lf 1433745) (lf 1433745)) (lf 102816082649251) (lf 7896134315035445444742) (lf 136905372803273)) (node (node (lf 118208171548823) (lf 12483354682) (lf 118208171548823) (lf 118208171548823)) (lf 1080961229026328720) (lf 14027432139) (lf 61030076833871)) (node (node (lf 6241624093) (lf 131951596797976) (lf 6241624093) (lf 6241624093)) (lf 136901614280873) (lf 51682885648406) (lf 2039989))) (node (node (node (lf 303109) (lf 3195157) (lf 303109) (lf 303109)) (node (lf 100616656707747) (lf 126458467762266) (lf 100616656707747) (lf 100616656707747)) (lf 34088887451696) (lf 141302345474265)) (node (node (lf 1450129) (lf 1106053) (lf 1450129) (lf 1450129)) (lf 7315365933) (lf 128107668906183) (lf 495454789460115498)) (node (node (lf 252219172996694036) (lf 16107233392) (lf 252219172996694036) (lf 252219172996694036)) (lf 270246767524986900) (lf 7449731147) (lf 140203907735759)) (node (node (lf 6375612447) (lf 139649252048936) (lf 6375612447) (lf 6375612447)) (lf 270248416591036442) (lf 119311441666201) (lf 8389492828))) (node (node (node (lf 79790579942186610048679940) (lf 3211559) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 139653412798566) (lf 26940786663433) (lf 26940786663433)) (lf 1613893) (lf 7181459523)) (node (node (lf 1220629) (lf 1736709) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 58829979623499) (lf 68726792478797)) (node (node (lf 7969822190145161576584) (lf 13422362641) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015642742935) (lf 12396576851988690042896) (lf 62129856946225)) (node (node (lf 2214830105) (lf 14228570166) (lf 2214830105) (lf 2214830105)) (lf 33539064504349) (lf 51133398278219) (lf 8523726942))) (node (node (node (lf 1679505) (lf 3195205) (lf 1679505) (lf 1679505)) (lf 6789194545579406164104) (lf 56630151028807) (lf 60480052314150)) (node (node (lf 1237015) (lf 16912449541) (lf 1237015) (lf 1237015)) (lf 16040452263) (lf 129207314768067) (lf 139104396091565)) (node (node (lf 102815008776339) (lf 16643981329) (lf 102815008776339) (lf 102815008776339)) (lf 3825639465) (lf 6107586627) (lf 141303419314385)) (node (node (lf 11208532131) (lf 128655343566906) (lf 11208532131) (lf 11208532131)) (lf 1135011022429913260) (lf 68725718605853) (lf 141304358904033)))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 1335429) (lf 1335429)) (node (lf 30239321546787) (lf 16644735096) (lf 30239321546787) (lf 30239321546787)) (lf 140200551866551) (lf 8265136760400524181660)) (node (node (lf 1695879) (lf 3342687) (lf 1695879) (lf 1695879)) (lf 837765199746654370) (lf 44535120453701) (lf 1117024664621465800)) (node (node (lf 118209782210711) (lf 1736839) (lf 118209782210711) (lf 118209782210711)) (lf 3557187619) (lf 14027432133) (lf 69826438291535)) (node (node (lf 14832345243) (lf 98967321215016) (lf 14832345243) (lf 14832345243)) (lf 1116994424628740248) (lf 14497276102) (lf 138555109834932))) (node (node (node (lf 1351813) (lf 3277079) (lf 1351813) (lf 1351813)) (node (lf 127005875314855) (lf 138553095848026) (lf 127005875314855) (lf 127005875314855)) (lf 1597507) (lf 1013430876934635680)) (node (node (lf 1812111379) (lf 10200743941) (lf 1812111379) (lf 1812111379)) (lf 15906218155) (lf 128106595131529) (lf 130857723322570)) (node (node (lf 88520954929301) (lf 16912539772) (lf 88520954929301) (lf 88520954929301)) (lf 12685058213) (lf 4058707078566841499718) (lf 131407411994799)) (node (node (lf 4228112407) (lf 14228553780) (lf 4228112407) (lf 4228112407)) (lf 105015911211163) (lf 123709622493337) (lf 68726725247036))) (node (node (node (lf 7379382255801213173892) (lf 3162411) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 252227970163572744) (lf 139653681234026) (lf 252227970163572744) (lf 252227970163572744)) (lf 11953832472922519257092) (lf 7248560196)) (node (node (lf 10182836931262867980292) (lf 14630469637) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4228243495) (lf 12175256455500821782594) (lf 7584194605)) (node (node (lf 50029725442067) (lf 14362001425) (lf 50029725442067) (lf 50029725442067)) (lf 855785096552431766) (lf 132505178595529) (lf 62129655382064)) (node (node (lf 123705863954585) (lf 126456051843126) (lf 123705863954585) (lf 123705863954585)) (lf 4094074925) (lf 423388948615282762) (lf 141304358887615))) (node (node (node (lf 1417373) (lf 3227975) (lf 1417373) (lf 1417373)) (lf 8560118009301034123400) (lf 98530627489893313900199942) (lf 131407143297191)) (node (node (lf 47832447000599) (lf 1187847) (lf 47832447000599) (lf 47832447000599)) (lf 3288719401) (lf 1679437) (lf 1135039063399170220)) (node (node (lf 837756402579759250) (lf 17046683665) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119897) (lf 121510599237781) (lf 9445818464107210014928)) (node (node (lf 1351717) (lf 139650460008506) (lf 1351717) (lf 1351717)) (lf 4228341815) (lf 1567320846287601692) (lf 1157564759124410608)))) (node (node (node (node (lf 1597575) (lf 3293453) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 15034138710) (lf 56628540153895) (lf 56628540153895)) (lf 140200551833759) (lf 52232909938767)) (node (node (lf 927837191354318982) (lf 3285391) (lf 927837191354318982) (lf 927837191354318982)) (lf 3020251173) (lf 40136872591368) (lf 1925227)) (node (node (lf 7896026205551489900678) (lf 14630838362) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3691405331) (lf 15906611405) (lf 110621361574202983892762670)) (node (node (lf 12684861589) (lf 117659019165736) (lf 12684861589) (lf 12684861589)) (lf 34638710399027) (lf 14430027926) (lf 17249018041))) (node (node (node (lf 188423) (lf 3277083) (lf 188423) (lf 188423)) (node (lf 127005875364007) (lf 16107962480) (lf 127005875364007) (lf 127005875364007)) (lf 6644342851) (lf 9445746396616225063072)) (node (node (lf 3422740499) (lf 12080021509) (lf 3422740499) (lf 3422740499)) (lf 12684992677) (lf 8560262142083443769540) (lf 130857655943338)) (node (node (lf 101715631349909) (lf 11274616849) (lf 101715631349909) (lf 101715631349909)) (lf 34638307581975) (lf 13893198023) (lf 140203773452463)) (node (node (lf 10805829783) (lf 126455917625396) (lf 10805829783) (lf 10805829783)) (lf 103366643761306) (lf 136904298930329) (lf 141304224653533))) (node (node (node (lf 630801) (lf 3178801) (lf 630801) (lf 630801)) (node (lf 101716705222823) (lf 138555109113976) (lf 101716705222823) (lf 101716705222823)) (lf 918844288368394372) (lf 7248314404)) (node (node (lf 99516339658901) (lf 15435874309) (lf 99516339658901) (lf 99516339658901)) (lf 11879702699) (lf 120410416455883) (lf 8389500973)) (node (node (lf 10404224882845128286226) (lf 1835025) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772813353) (lf 132506252353741) (lf 132507192074449)) (node (node (lf 1008894837821472912) (lf 138550679928886) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 8389107741) (lf 121510733373595) (lf 140754603065534))) (node (node (node (lf 253969) (lf 3342667) (lf 253969) (lf 253969)) (lf 58827831861283) (lf 127007083520195) (lf 1071984270166769830)) (node (node (lf 47832447049751) (lf 10201653272) (lf 47832447049751) (lf 47832447049751)) (lf 7583703085) (lf 7315497035) (lf 62129856929871)) (node (node (lf 1946378261) (lf 100065759117336) (lf 1946378261) (lf 1946378261)) (lf 66524279021593) (lf 14832803989) (lf 9445818464106941382832)) (node (node (lf 3020234789) (lf 126457259802696) (lf 3020234789) (lf 3020234789)) (lf 4228309039) (lf 123709890977949) (lf 1157563659344281824))))) (node (node (node (node (node (lf 548869) (lf 3227907) (lf 548869) (lf 548869)) (node (lf 99517145063587) (lf 139651399532616) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705591) (lf 139103053766813)) (node (node (lf 647199) (lf 3178845) (lf 647199) (lf 647199)) (lf 102815948431523) (lf 127007486173379) (lf 136904835915977)) (node (node (lf 100615582834835) (lf 12214255623) (lf 100615582834835) (lf 100615582834835)) (lf 132503030849705) (lf 7315497029) (lf 69826572574799)) (node (node (lf 6241394717) (lf 15033630744) (lf 6241394717) (lf 6241394717)) (lf 136901614297257) (lf 52232641470487) (lf 6577340466))) (node (node (node (lf 1089541) (lf 3260687) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 138552827412566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4228358177) (lf 69825364418639)) (node (node (lf 663569) (lf 3219847) (lf 663569) (lf 663569)) (lf 7315267629) (lf 119311039013063) (lf 495455339820105770)) (node (node (lf 18143619768329) (lf 15704342535) (lf 18143619768329) (lf 18143619768329)) (lf 33538661834789) (lf 7449747535) (lf 140203907735783)) (node (node (lf 2214846491) (lf 131952670539816) (lf 2214846491) (lf 2214846491)) (lf 279256166205636650) (lf 136904298930391) (lf 1153058409375531192))) (node (node (node (lf 1368199) (lf 3227941) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 131956831289446) (lf 1384489) (lf 1384489)) (lf 13624713411) (lf 7181492323)) (node (node (lf 10403094675) (lf 12483338298) (lf 10403094675) (lf 10403094675)) (lf 3288719403) (lf 8560262142083443753096) (lf 8389501035)) (node (node (lf 7969714099905612644488) (lf 12215001142) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015777091751) (lf 62127843434573) (lf 9372026984762097385646)) (node (node (lf 855771900802187414) (lf 139650057355316) (lf 855771900802187414) (lf 855771900802187414)) (lf 4094124061) (lf 52233044189267) (lf 1153060608667254972))) (node (node (node (lf 630829) (lf 3309875) (lf 630829) (lf 630829)) (lf 128105521160357) (lf 47833655337027) (lf 60480052543558)) (node (node (lf 7822122132367603810436) (lf 16107217008) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819226795) (lf 120410416439491) (lf 139104127639757)) (node (node (lf 102814874558611) (lf 15704662122) (lf 102814874558611) (lf 102814874558611)) (lf 8120639543) (lf 6107619411) (lf 132507057856721)) (node (node (lf 3422855203) (lf 119859250413626) (lf 3422855203) (lf 3422855203)) (lf 139100906021037) (lf 14698496154) (lf 141304359002337)))) (node (node (node (node (lf 548899) (lf 3178761) (lf 548899) (lf 548899)) (node (lf 810742502000967812) (lf 15436775526) (lf 810742502000967812) (lf 810742502000967812)) (lf 69823216672799) (lf 139103322218701)) (node (node (lf 1695889) (lf 3162463) (lf 1695889) (lf 1695889)) (lf 129204361715875) (lf 8486430125394151096454) (lf 136905372803241)) (node (node (lf 118209782161559) (lf 13422362631) (lf 118209782161559) (lf 118209782161559)) (lf 1080961229026295952) (lf 13758980293) (lf 61030076833839)) (node (node (lf 10805813403) (lf 136349643374616) (lf 10805813403) (lf 10805813403)) (lf 136901614280857) (lf 47834259308566) (lf 2072789))) (node (node (node (lf 565253) (lf 3227925) (lf 565253) (lf 565253)) (node (lf 127004935774371) (lf 128657491050586) (lf 127004935774371) (lf 127004935774371)) (lf 34088887451680) (lf 141302345474257)) (node (node (lf 1712273) (lf 1187845) (lf 1712273) (lf 1712273)) (lf 11879686315) (lf 128107132035269) (lf 131407546245323)) (node (node (lf 252215324504653832) (lf 16643981319) (lf 252215324504653832) (lf 252215324504653832)) (lf 252230719546621972) (lf 6375989319) (lf 140203907735727)) (node (node (lf 2080595991) (lf 100067638165556) (lf 2080595991) (lf 2080595991)) (lf 279255615845777434) (lf 136903762043033) (lf 8389492796))) (node (node (node (lf 79791760533807327459983364) (lf 3227943) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 252227970163589156) (lf 131957099724906) (lf 252227970163589156) (lf 252227970163589156)) (lf 4899512387) (lf 7181459491)) (node (node (lf 29138736029715) (lf 1736837) (lf 29138736029715) (lf 29138736029715)) (lf 3154468903) (lf 50033081278531) (lf 68726792478765)) (node (node (lf 7969822190145161560200) (lf 13422960712) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104465954168998) (lf 12396716465226540220432) (lf 62129789829200)) (node (node (lf 10625473221738958618640) (lf 117659958689846) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723570860085) (lf 51133398278171) (lf 8523726910))) (node (node (node (lf 1286277) (lf 3227973) (lf 1286277) (lf 1286277)) (lf 8560118009301034123428) (lf 56630687899719) (lf 131407277777095)) (node (node (lf 30238247673875) (lf 16912523388) (lf 30238247673875) (lf 30238247673875)) (lf 16040583343) (lf 981897982156300482) (lf 1135039063399416012)) (node (node (lf 120407194820755) (lf 16644186232) (lf 120407194820755) (lf 120407194820755)) (lf 3825639449) (lf 6107586579) (lf 141303419314353)) (node (node (lf 11476967587) (lf 131953878499386) (lf 11476967587) (lf 11476967587)) (lf 1135011022429913244) (lf 1567303803656044572) (lf 141304224751841)))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 1597573) (lf 1597573)) (node (lf 56627600613411) (lf 16913170556) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866543) (lf 9298167940976811344028)) (node (node (lf 1433759) (lf 3342701) (lf 1433759) (lf 1433759)) (lf 1053937981860438178) (lf 40136939708425) (lf 1117024664621465768)) (node (node (lf 6715326495144419672198) (lf 14362001415) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3557187603) (lf 14832771277) (lf 69826438291503)) (node (node (lf 10805813397) (lf 100066832859176) (lf 10805813397) (lf 10805813397)) (lf 1116994424628641944) (lf 14497276054) (lf 2039929))) (node (node (node (lf 1613957) (lf 3162395) (lf 1613957) (lf 1613957)) (node (lf 100617059360931) (lf 139652607492186) (lf 100617059360931) (lf 100617059360931)) (lf 4765294659) (lf 1153045214430691488)) (node (node (lf 3422724115) (lf 10201636888) (lf 3422724115) (lf 3422724115)) (lf 11879686309) (lf 128107668971721) (lf 130857723322538)) (node (node (lf 101715094462613) (lf 17046683655) (lf 101715094462613) (lf 101715094462613)) (lf 846777897163456660) (lf 14027448523) (lf 140203773485263)) (node (node (lf 6375596055) (lf 117659824472116) (lf 6375596055) (lf 6375596055)) (lf 104466222637226) (lf 119311307448473) (lf 17249050861))) (node (node (node (lf 7379454313395251101828) (lf 3195179) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121824421) (lf 136355548954736) (lf 97318121824421) (lf 97318121824421)) (lf 117111478853827) (lf 7248560164)) (node (node (lf 99516071190675) (lf 14630821978) (lf 99516071190675) (lf 99516071190675)) (lf 7449468967) (lf 12175328513094859710530) (lf 68727060930637)) (node (node (lf 50031738724379) (lf 14362484822) (lf 50031738724379) (lf 50031738724379)) (lf 104465886920854) (lf 132506252353743) (lf 132507192107241)) (node (node (lf 123705863938201) (lf 128655075131446) (lf 123705863938201) (lf 123705863938201)) (lf 4094074909) (lf 423388948615282714) (lf 17181958382))) (node (node (node (lf 1679517) (lf 3162443) (lf 1679517) (lf 1679517)) (lf 8560118009301034107016) (lf 98531217821735768159698950) (lf 130857454854342)) (node (node (lf 30238650327059) (lf 1105937) (lf 30238650327059) (lf 30238650327059)) (lf 7583703087) (lf 5436448843) (lf 1957999)) (node (node (lf 981871590655615122) (lf 17046839422) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825541145) (lf 14564368581) (lf 9445818464107210014896)) (node (node (lf 2751766563) (lf 14228717640) (lf 2751766563) (lf 2751766563)) (lf 4228341807) (lf 123709890978005) (lf 1157564759124410592)))) (node (node (node (node (lf 1335443) (lf 3326221) (lf 1335443) (lf 1335443)) (node (lf 56628003266595) (lf 126458199326806) (lf 56628003266595) (lf 56628003266595)) (lf 860289795624386718) (lf 69825364451415)) (node (node (lf 1187857) (lf 3309935) (lf 1187857) (lf 1187857)) (lf 4094009387) (lf 43985364631560) (lf 61030211084363)) (node (node (lf 7896026205551422750854) (lf 1835015) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3959840803) (lf 8707854109071898132676) (lf 132507192090855)) (node (node (lf 14832345237) (lf 119858042454056) (lf 14832345237) (lf 14832345237)) (lf 34638710399019) (lf 123709622509781) (lf 16712016089))) (node (node (node (lf 319495) (lf 3211553) (lf 319495) (lf 319495)) (node (lf 6715398561535624495238) (lf 16644833400) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5033746499) (lf 843875)) (node (node (lf 5570224147) (lf 12080685108) (lf 5570224147) (lf 5570224147)) (lf 15906218149) (lf 7969930299079227113608) (lf 1941613)) (node (node (lf 101715094446217) (lf 11275477032) (lf 101715094446217) (lf 101715094446217)) (lf 279253966913945638) (lf 16040714443) (lf 9372026984762366017742)) (node (node (lf 12819112095) (lf 128654940913716) (lf 12819112095) (lf 12819112095)) (lf 104466155389082) (lf 136903761928345) (lf 141304224522429))) (node (node (node (lf 237573) (lf 3211569) (lf 237573) (lf 237573)) (node (lf 97318121824393) (lf 139654620758136) (lf 97318121824393) (lf 97318121824393)) (lf 954873085387358340) (lf 1892455)) (node (node (lf 117108525703317) (lf 15436128358) (lf 117108525703317) (lf 117108525703317)) (lf 11879702695) (lf 129206509478091) (lf 110016824881924623630434348)) (node (node (lf 10404368998033204142098) (lf 1835153) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772813337) (lf 132506252353737) (lf 132507192074417)) (node (node (lf 1008894837687255184) (lf 139650191573046) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 68723570810925) (lf 14765744330) (lf 140754603065534))) (node (node (node (lf 385041) (lf 3178833) (lf 385041) (lf 385041)) (lf 10994520702001000833058) (lf 118211393167559) (lf 130857387475110)) (node (node (lf 84022336846697872777953286) (lf 11274616839) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 7583703081) (lf 5436448837) (lf 62129856929839)) (node (node (lf 4093878299) (lf 102264782405656) (lf 4093878299) (lf 4093878299)) (lf 101717107974313) (lf 14295802005) (lf 9445818463007429755056)) (node (node (lf 3557105701) (lf 128656283091016) (lf 3557105701) (lf 3557105701)) (lf 4228309023) (lf 121510733455565) (lf 3162371))))) (node (node (node (node (node (lf 286727) (lf 3260675) (lf 286727) (lf 286727)) (node (lf 99517413531813) (lf 14363033686) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705583) (lf 123709890928845)) (node (node (lf 9961593105864873607174) (lf 3195229) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129204227498147) (lf 127008023044291) (lf 136904835915945)) (node (node (lf 118207768879251) (lf 12214919222) (lf 118207768879251) (lf 118207768879251)) (lf 132503030833321) (lf 7315628109) (lf 69826572574767)) (node (node (lf 4093878293) (lf 126454038577176) (lf 4093878293) (lf 4093878293)) (lf 136901614297241) (lf 52232641372183) (lf 2072825))) (node (node (node (lf 73733) (lf 3293455) (lf 73733) (lf 73733)) (node (lf 88859811120685952352403462) (lf 139652339056726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 4228259873) (lf 69825364418591)) (node (node (lf 1187977) (lf 1105925) (lf 1187977) (lf 1187977)) (lf 4094009381) (lf 128107132035271) (lf 495455339819909162)) (node (node (lf 31337759301641) (lf 15704580202) (lf 31337759301641) (lf 31337759301641)) (lf 29140480991253) (lf 5302214727) (lf 132507192058063)) (node (node (lf 2214846487) (lf 136350717116456) (lf 2214846487) (lf 2214846487)) (lf 279256166205636634) (lf 123709622509721) (lf 2072701))) (node (node (node (lf 1630343) (lf 3309861) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 136354877866086) (lf 26940786663461) (lf 26940786663461)) (lf 13624729795) (lf 6913024067)) (node (node (lf 10403111059) (lf 13422362629) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 1663051) (lf 7315742797)) (node (node (lf 7969822190145161576596) (lf 12482723857) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015777091735) (lf 62127843434569) (lf 1974385)) (node (node (lf 1318945) (lf 102266795671606) (lf 1318945) (lf 1318945)) (lf 8389107771) (lf 52233044189259) (lf 2089087))) (node (node (node (lf 9887797121271134814212) (lf 3350935) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 101716705222793) (lf 56629748359235) (lf 60480052543526)) (node (node (lf 7822230220957683957892) (lf 16643981317) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040452267) (lf 129206509461699) (lf 139104127639725)) (node (node (lf 120407060603027) (lf 16107044881) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136297) (lf 5839151171) (lf 141303419347121)) (node (node (lf 2886000675) (lf 15033909306) (lf 2886000675) (lf 2886000675)) (lf 139100906021021) (lf 1810525) (lf 141304358969585)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211529) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 810742502202318980) (lf 15705210986) (lf 810742502202318980) (lf 810742502202318980)) (lf 105015911309487) (lf 139103322218653)) (node (node (lf 1302663) (lf 3277151) (lf 1302663) (lf 1302663)) (lf 129205167055019) (lf 8486466157489704943750) (lf 132506789159081)) (node (node (lf 118208171532435) (lf 13422878792) (lf 118208171532435) (lf 118208171532435)) (lf 3691421747) (lf 14832738507) (lf 69826438324303)) (node (node (lf 10537361557) (lf 138548666662936) (lf 10537361557) (lf 10537361557)) (lf 136901614182553) (lf 51682885550102) (lf 2072757))) (node (node (node (lf 1122437) (lf 3277077) (lf 1122437) (lf 1122437)) (node (lf 100617059377319) (lf 131956025983066) (lf 100617059377319) (lf 100617059377319)) (lf 34088618950688) (lf 141302345441441)) (node (node (lf 1204243) (lf 1089553) (lf 1204243) (lf 1204243)) (lf 11611234469) (lf 114912455598217) (lf 130307900137643)) (node (node (lf 252219172996694024) (lf 16644104312) (lf 252219172996694024) (lf 252219172996694024)) (lf 270245118056103956) (lf 7449731143) (lf 140203773485287)) (node (node (lf 4228112411) (lf 102266661453876) (lf 4228112411) (lf 4228112411)) (lf 105016045559979) (lf 123709622493385) (lf 8389361724))) (node (node (node (lf 110512261243017) (lf 3309863) (lf 110512261243017) (lf 110512261243017)) (node (lf 252224121671548936) (lf 136355146301546) (lf 252224121671548936) (lf 252224121671548936)) (lf 5167947843) (lf 7315677221)) (node (node (lf 29139004497941) (lf 14362001413) (lf 29139004497941) (lf 29139004497941)) (lf 4228243499) (lf 58829979639883) (lf 8389533805)) (node (node (lf 1269787) (lf 1736721) (lf 1269787) (lf 1269787)) (lf 104465954168982) (lf 114912858317001) (lf 62129789829168)) (node (node (lf 88521357631641) (lf 119858981978166) (lf 88521357631641) (lf 88521357631641)) (lf 68723570860077) (lf 52232909905995) (lf 8523595838))) (node (node (node (lf 1417349) (lf 3342661) (lf 1417349) (lf 1417349)) (lf 8560081976655523119240) (lf 56630687883331) (lf 131407277777063)) (node (node (lf 30238650343447) (lf 17046683653) (lf 30238650343447) (lf 30238650343447)) (lf 8781505959783715651750) (lf 1053955576194228418) (lf 1135039063399415980)) (node (node (lf 120409073901723) (lf 16912449553) (lf 120409073901723) (lf 120409073901723)) (lf 8120639541) (lf 12470404365078690807826) (lf 132506789224625)) (node (node (lf 11476983971) (lf 136351925076026) (lf 11476983971) (lf 11476983971)) (lf 1135011022027194524) (lf 1567320846287716380) (lf 141304224686305)))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 17047388286) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866527) (lf 9298154428528259072156)) (node (node (lf 1695903) (lf 3162479) (lf 1695903) (lf 1695903)) (lf 1053944579064422562) (lf 44535120437257) (lf 1117020816129196200)) (node (node (lf 7895918115861830975622) (lf 14362402902) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3959873587) (lf 14832738501) (lf 110620845065368920025317422)) (node (node (lf 12684894365) (lf 102265856147496) (lf 12684894365) (lf 12684894365)) (lf 1116994424494424216) (lf 118761685827734) (lf 17249018089))) (node (node (node (lf 1105927) (lf 3195163) (lf 1105927) (lf 1105927)) (node (lf 127005338427555) (lf 15436873830) (lf 127005338427555) (lf 127005338427555)) (lf 5033730115) (lf 1153045214430625952)) (node (node (lf 5570207763) (lf 11274616837) (lf 5570207763) (lf 5570207763)) (lf 12685025453) (lf 119311039013001) (lf 1071986469458493610)) (node (node (lf 119309428007063) (lf 17046757502) (lf 119309428007063) (lf 119309428007063)) (lf 1499191) (lf 14027448519) (lf 140203773485231)) (node (node (lf 6375858207) (lf 119858847760436) (lf 6375858207) (lf 6375858207)) (lf 104466222637210) (lf 136904298930377) (lf 17249050845))) (node (node (node (lf 237585) (lf 3260715) (lf 237585) (lf 237585)) (node (lf 101716168335525) (lf 138554572243056) (lf 101716168335525) (lf 101716168335525)) (lf 117111747289283) (lf 6577225764)) (node (node (lf 117108257235091) (lf 1835013) (lf 117108257235091) (lf 117108257235091)) (lf 7449600047) (lf 12175328519692063703115) (lf 68727060930605)) (node (node (lf 50031738740763) (lf 14630469649) (lf 50031738740763) (lf 50031738740763)) (lf 1515577) (lf 123709085556937) (lf 141303419363565)) (node (node (lf 725166411895472272) (lf 131953610063926) (lf 725166411895472272) (lf 725166411895472272)) (lf 8389107765) (lf 414381199000682522) (lf 140754603065534))) (node (node (node (lf 1679533) (lf 3195211) (lf 1679533) (lf 1679533)) (lf 1400875) (lf 113812943986883) (lf 130857454854310)) (node (node (lf 47830836371475) (lf 1187975) (lf 47830836371475) (lf 47830836371475)) (lf 3288703017) (lf 5167996997) (lf 62129856929895)) (node (node (lf 1286173) (lf 92369177608216) (lf 1286173) (lf 1286173)) (lf 8120639529) (lf 14832804037) (lf 8892402629997261095088)) (node (node (lf 3557072931) (lf 119860189937736) (lf 3557072931) (lf 3557072931)) (lf 4228341791) (lf 123709890977997) (lf 1157564759124345056)))) (node (node (node (node (lf 1597587) (lf 3162383) (lf 1597587) (lf 1597587)) (node (lf 56628540137507) (lf 128657222615126) (lf 56628540137507) (lf 56628540137507)) (lf 1144019321196232862) (lf 52232909938719)) (node (node (lf 139273) (lf 3342703) (lf 139273) (lf 139273)) (lf 7315234859) (lf 43985364615176) (lf 61030076801099)) (node (node (lf 1253401) (lf 1835143) (lf 1253401) (lf 1253401)) (lf 3959840787) (lf 1695823) (lf 140203907735787)) (node (node (lf 14832607389) (lf 15033761832) (lf 14832607389) (lf 14832607389)) (lf 33539064487963) (lf 119311441764553) (lf 16712016057))) (node (node (node (lf 581639) (lf 3277089) (lf 581639) (lf 581639)) (node (lf 8486285992611741450374) (lf 16913268860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5570617411) (lf 876643)) (node (node (lf 5570256915) (lf 12214255621) (lf 5570256915) (lf 5570256915)) (lf 15906349229) (lf 8560226109437932765320) (lf 7584194667)) (node (node (lf 119309428007061) (lf 12080021521) (lf 119309428007061) (lf 119309428007061)) (lf 279253966913945622) (lf 16040714439) (lf 9372026984762366017710)) (node (node (lf 10671579287) (lf 131953475846196) (lf 10671579287) (lf 10671579287)) (lf 1548349) (lf 9150562459341049888920) (lf 16980484317))) (node (node (node (lf 368645) (lf 3260721) (lf 368645) (lf 368645)) (node (lf 128104984289447) (lf 139654889193596) (lf 128104984289447) (lf 128104984289447)) (lf 954875284410613892) (lf 61029808365607)) (node (node (lf 117110136316053) (lf 15704342533) (lf 117110136316053) (lf 117110136316053)) (lf 12819243183) (lf 120410282221763) (lf 139104396091627)) (node (node (lf 87421711769747) (lf 15435874321) (lf 87421711769747) (lf 87421711769747)) (lf 66524279136309) (lf 8265082710607389065360) (lf 141303419363537)) (node (node (lf 1335331) (lf 109963645616186) (lf 1335331) (lf 1335331)) (lf 68723570810909) (lf 14765744282) (lf 17114710206))) (node (node (node (lf 647185) (lf 3211601) (lf 647185) (lf 647185)) (lf 10994736874783114616866) (lf 127007486189767) (lf 136905372803303)) (node (node (lf 84023517438318590189256710) (lf 11275395112) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 91882494582086001678942224) (lf 6241787981) (lf 69826572574823)) (node (node (lf 6241361947) (lf 109961363914776) (lf 6241361947) (lf 6241361947)) (lf 101717107974297) (lf 990910679573102740) (lf 811091)) (node (node (lf 3557138469) (lf 131954818023496) (lf 3557138469) (lf 3557138469)) (lf 8523341879) (lf 139103053766869) (lf 3187075))))) (node (node (node (node (node (lf 286739) (lf 3293443) (lf 286739) (lf 286739)) (node (lf 774711505958748292) (lf 14631469146) (lf 774711505958748292) (lf 774711505958748292)) (lf 69823216705567) (lf 139103322218709)) (node (node (lf 1302673) (lf 3277149) (lf 1302673) (lf 1302673)) (lf 129205167038635) (lf 127008023109831) (lf 128108608430249)) (node (node (lf 100615985504407) (lf 12482723847) (lf 100615985504407) (lf 100615985504407)) (lf 797232803100295312) (lf 3984911095072614334532) (lf 69826438324327)) (node (node (lf 6241361941) (lf 128653061865496) (lf 6241361941) (lf 6241361941)) (lf 101716973658265) (lf 51682885648454) (lf 2040021))) (node (node (node (lf 172037) (lf 3326223) (lf 172037) (lf 172037)) (node (lf 96218610196643) (lf 15034171482) (lf 96218610196643) (lf 96218610196643)) (lf 4094042145) (lf 12913148743045081579550)) (node (node (lf 1319057) (lf 1089543) (lf 1319057) (lf 1319057)) (lf 7315234853) (lf 114912455614601) (lf 486447590205374506)) (node (node (lf 18143619751945) (lf 16107044871) (lf 18143619751945) (lf 18143619751945)) (lf 270246767524986916) (lf 6375989323) (lf 132507192058031)) (node (node (lf 4228128799) (lf 138549740404776) (lf 4228128799) (lf 4228128799)) (lf 279256166205571098) (lf 136903762043081) (lf 68726792364093))) (node (node (node (lf 40134926082057) (lf 3162407) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174565) (lf 138553901154406) (lf 31338833174565) (lf 31338833174565)) (lf 111063963566275) (lf 6913024035)) (node (node (lf 84672462880915) (lf 13422862408) (lf 84672462880915) (lf 84672462880915)) (lf 4228259887) (lf 50032947060803) (lf 7315742765)) (node (node (lf 7969822186296669536392) (lf 12483436602) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107859607) (lf 62127843418185) (lf 62129856946257)) (node (node (lf 2214846489) (lf 109963377180726) (lf 2214846489) (lf 2214846489)) (lf 33539064504365) (lf 52233044189211) (lf 69826438225983))) (node (node (node (lf 1286289) (lf 3178821) (lf 1286289) (lf 1286289)) (lf 128105521225897) (lf 47834058006599) (lf 56631426072614)) (node (node (lf 7822230220957885309060) (lf 16644087928) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12819226791) (lf 129207314800843) (lf 139104396091597)) (node (node (lf 120409073885339) (lf 16107315312) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136281) (lf 5839151123) (lf 132507057660081)) (node (node (lf 3422871587) (lf 126456320278586) (lf 3422871587) (lf 3422871587)) (lf 851282596235411612) (lf 68725718605901) (lf 141304358969569)))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 16107864176) (lf 1368103) (lf 1368103)) (lf 105015911309471) (lf 9298167940976811344076)) (node (node (lf 1433735) (lf 3318163) (lf 1433735) (lf 1433735)) (lf 129205167022243) (lf 1646665) (lf 136904835670185)) (node (node (lf 118209782145171) (lf 1736711) (lf 118209782145171) (lf 118209782145171)) (lf 3959857203) (lf 15906480331) (lf 69826438324271)) (node (node (lf 12684861595) (lf 139648178307096) (lf 12684861595) (lf 12684861595)) (lf 1116994424628740264) (lf 423386199232135190) (lf 1745077))) (node (node (node (lf 1220741) (lf 3227927) (lf 1220741) (lf 1220741)) (node (lf 127005338443943) (lf 136354072559706) (lf 127005338443943) (lf 127005338443943)) (lf 32989107322912) (lf 1153045214430691536)) (node (node (lf 1543675923) (lf 1187973) (lf 1543675923) (lf 1543675923)) (lf 12684992683) (lf 128107668906181) (lf 131407411765419)) (node (node (lf 252219172996677640) (lf 16912449543) (lf 252219172996677640) (lf 252219172996677640)) (lf 270246767524872212) (lf 7449862223) (lf 131407411994831)) (node (node (lf 6375596059) (lf 109963242962996) (lf 6375596059) (lf 6375596059)) (lf 105016045559963) (lf 136904298930389) (lf 68726725247036))) (node (node (node (lf 6198790635083801870468) (lf 3326247) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 252227970163589128) (lf 138554169589866) (lf 252227970163589128) (lf 252227970163589128)) (lf 5167980613) (lf 7315431461)) (node (node (lf 10182728842672787832836) (lf 14362386518) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 7449468971) (lf 58829979607107) (lf 7584194637)) (node (node (lf 32437539397651) (lf 1736849) (lf 32437539397651) (lf 32437539397651)) (lf 101167352037526) (lf 123709085573321) (lf 62129789599792)) (node (node (lf 123705863954589) (lf 15033876534) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860061) (lf 52232909905947) (lf 69826371108926))) (node (node (node (lf 1679493) (lf 3162439) (lf 1679493) (lf 1679493)) (lf 8560118005452542083208) (lf 56630687948871) (lf 128108608413863)) (node (node (lf 47830836387863) (lf 17046741118) (lf 47830836387863) (lf 47830836387863)) (lf 1450033) (lf 1053962173398221003) (lf 1135037413930401964)) (node (node (lf 120409073868947) (lf 16912621692) (lf 120409073868947) (lf 120409073868947)) (lf 66524279119913) (lf 14832836821) (lf 141303419117745)) (node (node (lf 93469629776035) (lf 138550948364346) (lf 93469629776035) (lf 93469629776035)) (lf 1564735) (lf 12839492372788972978204) (lf 141303956250849)))) (node (node (node (node (lf 1335431) (lf 3260685) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 119861129461846) (lf 56628003282983) (lf 56628003282983)) (lf 140200551833775) (lf 9298167940976408625308)) (node (node (lf 1695919) (lf 3211631) (lf 1695919) (lf 1695919)) (lf 1417261) (lf 43985364631620) (lf 1117024664621220008)) (node (node (lf 7896026202252887867526) (lf 14630469639) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3691405347) (lf 15906480325) (lf 110621361578709332567638062)) (node (node (lf 14832378013) (lf 14228455464) (lf 14832378013) (lf 14832378013)) (lf 1531963) (lf 118761685827734) (lf 17249018073))) (node (node (node (lf 73735) (lf 3244315) (lf 73735) (lf 73735)) (node (lf 127005875298467) (lf 15705309290) (lf 127005875298467) (lf 127005875298467)) (lf 5570601027) (lf 1153045214162190496)) (node (node (lf 1812127763) (lf 11275378728) (lf 1812127763) (lf 1812127763)) (lf 15906250925) (lf 128107132035209) (lf 129758144315562)) (node (node (lf 88520954912905) (lf 10201735192) (lf 88520954912905) (lf 88520954912905)) (lf 30239992635415) (lf 16040730831) (lf 140203773452495)) (node (node (lf 10805829787) (lf 15033860148) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 123709622395033) (lf 17249050813))) (node (node (node (lf 368657) (lf 3309867) (lf 368657) (lf 368657)) (node (lf 128104447402149) (lf 139654083887216) (lf 128104447402149) (lf 128104447402149)) (lf 117111747322053) (lf 59380205125668)) (node (node (lf 99516339626131) (lf 1835141) (lf 99516339626131) (lf 99516339626131)) (lf 4058562945784431853606) (lf 12175328519692063694914) (lf 8389501005)) (node (node (lf 50031738707987) (lf 14630920282) (lf 50031738707987) (lf 50031738707987)) (lf 3825655861) (lf 132505178579145) (lf 141303419363561)) (node (node (lf 1008894837821505680) (lf 136351656640566) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8389107757) (lf 423388398255423514) (lf 17181958334))) (node (node (node (lf 918828892453732484) (lf 3293515) (lf 918828892453732484) (lf 918828892453732484)) (lf 58827831894059) (lf 118210990497987) (lf 127558852591782)) (node (node (lf 47832446984211) (lf 10200743943) (lf 47832446984211) (lf 47832446984211)) (lf 62125695672361) (lf 6241755211) (lf 69826572574827)) (node (node (lf 2214830107) (lf 98966247473176) (lf 2214830107) (lf 2214830107)) (lf 8120639513) (lf 121510330671253) (lf 9445818464107209818288)) (node (node (lf 29140078370853) (lf 15034024008) (lf 29140078370853) (lf 29140078370853)) (lf 8523341883) (lf 139103322218715) (lf 1157564758855909600)))) (node (node (node (node (lf 1597603) (lf 3211535) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 131955757547606) (lf 56628540203047) (lf 56628540203047)) (lf 1144019320927797406) (lf 69825364451407)) (node (node (lf 270353) (lf 3252619) (lf 270353) (lf 270353)) (lf 3288703013) (lf 114912455614661) (lf 61030076801067)) (node (node (lf 18143619768341) (lf 15435874311) (lf 18143619768341) (lf 18143619768341)) (lf 92484965266054652776169490) (lf 5436465223) (lf 132507192090831)) (node (node (lf 8117414157133615939732) (lf 126455112319016) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638576115755) (lf 119311441764505) (lf 141303956185305))) (node (node (node (lf 1122439) (lf 3178789) (lf 1122439) (lf 1122439)) (node (lf 8486322024707362447494) (lf 17047486590) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 3615931174303144902723) (lf 811075)) (node (node (lf 3025491222364862709779) (lf 12214902838) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 8707709976289488486564) (lf 8560262138234951729288) (lf 68727060930667)) (node (node (lf 101715631349897) (lf 12080783412) (lf 101715631349897) (lf 101715631349897)) (lf 252231819058266134) (lf 1071971074416656582) (lf 8855513644349823500462)) (node (node (lf 12819095707) (lf 136351522422836) (lf 12819095707) (lf 12819095707)) (lf 4094124085) (lf 9150593986187843141784) (lf 16980484285))) (node (node (node (lf 368669) (lf 3309873) (lf 368669) (lf 368669)) (lf 128105521160359) (lf 954875284611965060) (lf 56631493189671)) (node (node (lf 117110136348821) (lf 15704563818) (lf 117110136348821) (lf 117110136348821)) (lf 16040468655) (lf 129206375243971) (lf 132507057873101)) (node (node (lf 102815008792731) (lf 15436226662) (lf 102815008792731) (lf 102815008792731)) (lf 3825655849) (lf 8855378520966094717072) (lf 141303419363505)) (node (node (lf 2617548835) (lf 14228602938) (lf 2617548835) (lf 2617548835)) (lf 103916399665325) (lf 120960977551514) (lf 141304359002361))) (node (node (node (lf 385031) (lf 3342673) (lf 385031) (lf 385031)) (lf 102816082665643) (lf 127008023060679) (lf 132506789404873)) (node (node (lf 84023517546408279781031942) (lf 12080021511) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 97318524526761) (lf 7315529805) (lf 62129856897103)) (node (node (lf 2214830101) (lf 14228324376) (lf 2214830101) (lf 2214830101)) (lf 136901614297269) (lf 1761367) (lf 811059)) (node (node (lf 88253503491431971867082756) (lf 136352864600136) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8523341871) (lf 121510733455517) (lf 3195139))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x297e1b1836d1355 0x1ac2530c3751325 0x207c0424a638886 0x1ffc451881e94cb) (w 0x87c533c00d010a 0x138c2234a69843a 0x1642536c47514d7 0xf543d54a6f88fe)) (q (w 0x1f2a539c6cd14e3 0x139c2ed4a758806 0x1b94371807694ef 0x29e60f886528dc7) (w 0x1943fd88a11021 0x13a435b4a7b801a 0x29fe3fd800c94fb 0x2a0603288011025))) (q (q (w 0x7c40f74a83903e 0x2a1e17381ee950b 0x1ae415e850f00ed 0x180403b4a898d66) (w 0x2a3610c833a9517 0x2672547c0f10679 0x5bc2ee4a9183f6 0x2a5620a87dc9527)) (q (w 0x2a5e07c80f714d1 0x2a6639487e10fa5 0x1f4a54dc63d0d51 0xbac04c4a9d8fca) (w 0x2a863618a70953f 0x2a8e31e86c30d41 0x2a9611586850ced 0x2a9e31e86bd0d45)))) (q (q (q (w 0x262554c28f0d71 0x2a7a555c7390a7a 0x22844334a9f8a7a 0x18fc006486790e6) (w 0x192400c8010ffe 0x194a556c6d30daa 0xd641954aaf8c76 0xf2c1934ab1861a)) (q (w 0x226442a4ab3861e 0x147c24e48559072 0x2ad601580250932 0x158c30c846f0b0d) (w 0x21c644f8870956f 0x198a55cc47f0ced 0x2aee23785870a5e 0x2af601480270655))) (q (q (w 0x1952425c89f1095 0xac0148abf8c76 0x2b0e23486629583 0xd3a562c6fd0f95) (w 0xefc1d14ac786f6 0x2b2e2f985dc9593 0x164a566c4e90bc5 0x8c41a74acf8b36)) (q (w 0x2b4e242859895a3 0x1eb256ac7230fa9 0x1c0c3e44ad7878a 0x161c29687c895b3) (w 0x2b763668aae95b7 0x1f2a41ac8a31069 0x20ca56fc7cd0a5e 0x11fc2cb48339142))))) (q (q (q (q (w 0x2b8e374807695c3 0x1f22572c4610931 0xb9c04c4ae78a46 0x2bae1188ac695d3) (w 0x1f4a576c47f0ce5 0x10441da4aef8e6e 0x2bce118867495e3 0x2bd631d86fd0cc9)) (q (w 0x11ac57bc63b0ccd 0x2bee31d866295f3 0x1b9c5714afd8dfa 0x2bfe56088d895c7) (w 0x1ea2580c7110f91 0x11842cb4b038d9a 0x2c1e2c988cc960b 0x2322584c16f0bc5))) (q (q (w 0xf2c1d24b0b8f0e 0x2144048826961b 0x1662413c8911013 0x2c1c2d088c515ca) (w 0x2334015802511aa 0x2284445489181d2 0x2b962908ae69117 0x22e2573c23115fd)) (q (w 0x23a2583c8c90f1e 0x2c1c19783d50f16 0x2c1e01480271192 0xf14587c6cd0f55) (w 0x2c4e23586629623 0x2b9c5634b158c86 0xde41b888b51172 0x224407888bd160e)))) (q (q (q (w 0x22460748b0b11ca 0x1f3245ec2fb04a1 0x1c7454e4ae787fa 0x2c2e107834e960f) (w 0x1f2a58bc20f0ce9 0x1b0c46e4b1987fa 0x2c76107867a9637 0x165a58fc7250ce5)) (q (w 0x19fc33a4b2188f6 0x2c962cf85949647 0x18da593c47d0ce5 0x1cac3ed4b298b6e) (w 0x2a2e3018a8a8fb7 0x1de2595c047025d 0x145422e4b2d8e4e 0x2c7e2438b1e965f))) (q (q (w 0x2cc639382350ce9 0xfa2599c23104e1 0x11721f4c3eb00e2 0x21ca1f5c4430a16) (w 0x223c44d4b359142 0x2cde0428715104a 0x1eb259cc6bf0f51 0x1b0c3d44b3b87aa)) (q (w 0x2cfe2358586967b 0x2d0605580a70c69 0x24fa3fec7fd14fd 0x253a53fc78f1542) (w 0x166c4a74b438b5a 0x1925a3c953168b 0x8c41a94b499022 0x2d3634386729697)))))) (q (q (q (q (q (w 0x1f5a3dbc7b70fad 0x1f843eb4b4f8fc6 0x2d4e35d8aae96a3 0xdb418783bf064d) (w 0x2d5e20887d696ab 0x10aa5acc0e90b31 0x3341944b5b877e 0x2d7e107866496bb)) (q (w 0x13425b0c7071631 0x2d8e35486a309f2 0xcfa5b2c30d0679 0xa7c2174b6781e2) (w 0x11842c54b69854a 0x2db614f842896d7 0x2a0c0424b6f854a 0x1ffe45187fe9507))) (q (q (w 0x2dc60e480cd0251 0x18f45b9c6bd0ca1 0x2dde18a878296eb 0x199a5bcc6c30f55) (w 0x1b0c3d74b7b8432 0x2dfe227865096fb 0xcf25c0c7070cc9 0x1c1c3314b83862a)) (q (w 0x2e1e27685e2970b 0x194a5c4c4ed0bb5 0x8dc33b4b8b8c7a 0x2e3e11b867a971b) (w 0x1f325c8c6f30fa5 0x17f42ed4b9387de 0x2e5e37b87c8972b 0x1d325ccc6f30cc5)))) (q (q (q (w 0x3c42c44b9b85f6 0x46c1be814a973b 0x29404388f5022a 0x7ec1954b9f814e) (w 0x2e8e23084ba9743 0x2afa5d2c2fb049d 0x7ec1974ba783f6 0xddc0a489369753)) (q (w 0x2eae05380a506aa 0x19925d6c3bf0749 0x258a5d7c63b043a 0x2ece37b8bb18d62) (w 0x131434e86f31761 0x1a762e887830f92 0x19925d8c1fb064d 0x1aec3284bb58432))) (q (q (w 0x2ee61da8946976f 0x2aba5ddc1fb0ca9 0x42c5924bbd83f6 0x42c2cf8148964b) (w 0xd8c1bb8943126e 0x2efe05380a506aa 0xc9a5ccc4611731 0x190c3314bc1861a)) (q (w 0x52a5e2c6f51787 0x1d0c3584bc781ba 0x2f2e36689669793 0x1ea437986bb0eed) (w 0x2f3605580a90f92 0x258a5e7c78712d5 0x1c8c38e895f0c86 0x1ddc35d87a897a3))))) (q (q (q (q (w 0x2f5659d893e97a7 0x24dc08180dd173d 0xd8c1bb8bab1286 0x2e7e1e587ac81bb) (w 0x19425d5c5e50f59 0x1c743ee4bd78d9a 0x740b78b8697b3 0x2f7638387c897b7)) (q (w 0x134c325c64b0f05 0x1fec439839d001a 0x204457888a1128e 0x2dc5ce80651286) (w 0xaa4292843b029a 0x24dc27c83bd02f6 0x1ea43d685d10ba6 0x17944b786150b62))) (q (q (w 0x26c03388ab00d2 0x16242c3895b11e2 0x253a1cec9570ac6 0x256c1ce85258c0e) (w 0x259c0bd8aac873b 0x25bc5e687a90f5a 0x228c409894f0c0e 0x14b40d88085103e)) (q (w 0x1f342c3858905aa 0xe744b985d30f92 0x23c404d88ab0bca 0x256c4ab85630c52) (w 0x2f44589895e873b 0x162a3fdc6f30e46 0x2c0c4b3481388d6 0x207c3fd8bd2903f)))) (q (q (q (w 0x25bc4a580ab0152 0x18a42f285ad0c0e 0xe7430d897312b6 0x2084042439d92ae) (w 0xcf454b833a8ff7 0xce619c8668903f 0x2e2a1cec39d129d 0x11ac57d48218d7a)) (q (w 0x2ab61fb87ca90e7 0xe764ad839d168d 0x24fa5a3c7e30c6d 0x125412840dd81ba) (w 0xfbc1d08bb8973b 0x1a742e987cd029a 0x5cc06285928743 0x19c1fb8947076a))) (q (q (w 0x12142c8469d810e 0x1a761f7869c9773 0xe8630d85630741 0x19d25e6c6f30f95) (w 0x1e3c5ea4bd18456 0x3725e9c96f0bca 0x1fbc4b5836d177e 0x2ece3798bb281bb)) (q (w 0x1f4a5dfc63b0f05 0x256a5eac7e10e46 0x13aa5e9cbd30c0e 0x1bf45d9895f1772) (w 0x1a743e5808b00d2 0x259c4b983a112a6 0x1fb45a387bb0f72 0x2f4c30886150c6e))))))) (q (q (q (q (q (q (w 0x1a42f28957073a 0x19e05580a700ce 0xe7603385f712b5 0x1aca1d0c3ef0f95) (w 0x1cb43e946118de6 0x121408985988d3b 0x1b343a547bb803a 0x740628b86968f)) (q (w 0x19c2f9894e9767 0x2f4e2308b5880cf 0x29ba5efc6f31631 0x17943d44be18b3a) (w 0x2f962358afc97c7 0x2b5a5f3c63b17ad 0xbec3a84be98bca 0x1f7e3ef87d297d7))) (q (q (w 0xc9a5f6c41106a5 0x22644184bef861e 0x2fc604280fb1046 0x204444ac8a11129) (w 0x1f4a408c0650e2a 0x110c2764bf38ff2 0x2076450881c97eb 0x29025fbc30f0f05)) (q (w 0x16625fcc63b0c7a 0x10643eb4bfb8382 0xc3c18689c497fb 0x1cac20987d497ff) (w 0x2ba60218ae89803 0xc54601c3f10675 0x301e1e289e8980b 0xf9e039807507cd)))) (q (q (q (w 0x1da604c51f0b0d 0x2a7a305c60b0c1a 0x14f43ba460d881e 0x1f32605c4890a6a) (w 0x303e2058c0d8c4a 0xd4a608c46b0b19 0x100c1d24c13846e 0x8c41a54c15862a)) (q (w 0x196431f8450982f 0x22844374c198ca6 0x1bac03a86ec90df 0xecc0c78a888dd7) (w 0x18ec33246ed8776 0x30763be858a9837 0x283a60fc563140d 0x13942234c218d9a))) (q (q (w 0x309636e87909847 0x1eaa613c6cd0e99 0x30743314c29877a 0x30ae13a8aa6983b) (w 0x1f72616c28f0765 0x1cb43ee4c2f8de6 0x1342dd81489863 0x30d614983b29867)) (q (w 0x82a61bc1ed0765 0x6340724c3983d6 0x1af45064c3b8186 0x21a64518868987b) (w 0x21aa61fc28d0765 0x3a4582486b913e 0x31062308598960b 0xcfa3ffc7ff0019))))) (q (q (q (q (w 0x1afc3d54c4396b2 0x186c2b18586988b 0x1944478818988f 0x31260c383289033) (w 0x312e06683dd0651 0x313616a82d30675 0x3072627c3dd0f59 0xac41494c1d88d6)) (q (w 0x314e26d86b098a3 0x1eb240ec81d0109 0xa1c1d94c55830e 0x1b7c370807698af) (w 0x316e2b18a0498b3 0x281a62ec27f05d9 0x1340a54c5f8c36 0x318e2d0859098c3))) (q (q (w 0x1302632c35b151d 0x1cbc3584c67809a 0x139c3584c6989ce 0x31b6243867a98d7) (w 0x185c637c07507d9 0xaac1844c71833a 0xc5c0ff865298e7 0x2dac33c4c758efe)) (q (w 0xd0419e820f0f02 0xcc1f54b6b81e2 0x2fd62858bf487d7 0x82261dc02f1875) (w 0xc410342098062 0x82e018820a840f 0x116222fc03308bd 0xcc22e44598066)))) (q (q (q (w 0x8f6021823c88bb 0x75a120c0430481 0xc410641d7814e 0xc260548308841b) (w 0x46a073c02f01cd 0x10c11d411b8082 0x8fe021823e8477 0x46208bc041022d)) (q (w 0x10408a41198082 0x44e0208112822b 0x14254fc045153d 0x29c0ed4051807e) (w 0x13e01f804e83b7 0x7520ecc0a703b1 0x2a418541d5814e 0xc1e05483068617))) (q (q (w 0x38a072c02f01c9 0xbc07040e3805e 0x157e055855e81c3 0x15722b0c0ab0ac1) (w 0xfc029455d8156 0x116e019845a80a7 0x1222245c0450915 0x1142464489808a)) (q (w 0x2cbe0198b2e891b 0x30e2639c0a918e5 0x28c2a54c39855a 0x12601280488a97) (w 0x1522025c0250095 0xac22845498146 0x11ce01e847288a3 0x892238c03d08e1)))))) (q (q (q (q (q (w 0xec11042258076 0x88e01d82228443 0x3fa07dc03901f5 0xa40ff40ff8072) (w 0x34601380d083ff 0x72a067c027019d 0x28417e41cb813e 0x3f601c80fc85fb)) (q (w 0x30ca555c0451555 0x1143064c33871a 0x31de37a8b148c1b 0x1eea5b8c36b16e1) (w 0x11460547bb8032 0x29a601d8a689817 0x2daa54bc039152d 0x200c006436786ce))) (q (q (w 0x2016402800c9007 0x192006c8070019 0x20540324807902e 0x19640d8064902b) (w 0x21240bc8230109 0x218c18f4085904a 0xc7e430831e9037 0x211a2b6c8810ad9)) (q (w 0x228442848239142 0x20a64518828904b 0x214a420c8a31081 0x228c43a48479146) (w 0x214e451888490a3 0x203a18fc8a3063d 0x227c415480f913e 0x20be44f882e9057)))) (q (q (q (w 0x200a421c89f1085 0x227c2b64803913e 0x217644c885c8adb 0x201a402c8991009) (w 0x226440b48079132 0x21864478876902f 0x212006c88f0019 0x21944274085911e)) (q (w 0x1964328064909f 0x82020c0410041 0x229401040918122 0xd601a802090c7) (w 0x8201fc03f0041 0x11401040438086 0x2360468020808b 0x82047c08f0041))) (q (q (w 0x23d4010486591e6 0x21de48c802090eb 0x82440c9090041 0x2484010488591fa) (w 0x226647c8020911f 0x8244fc9010041 0x249401048a1921a 0x229649a80209147)) (q (w 0x82479c92d0041 0x24c401048f5923a 0x23f6482802091f3 0x82480c9110041) (w 0x24a40104905922a 0x5600a80988043 0x26200bc0170131 0x22a404c40198032))))) (q (q (q (q (w 0x12601b80488133 0x122025c0370095 0x2740254049813a 0x14601680508097) (w 0x14a027c02d009d 0xb646394053805a 0xc60188c389153 0xd2431c02310c5)) (q (w 0xb401f4035914e 0xfe4568864805b 0x262432c8af10e9 0x234c43b4099915e) (w 0x21de461888090eb 0x223a440c8b71109 0x22cc44c488591b6 0x226645d889e911f))) (q (q (w 0x228a44fc8c71141 0x23bc45248a191be 0x229647388f29147 0x23e2457c8d711e9) (w 0x22fc47e48b791d6 0x234e46589009187 0x82473c8cf1209 0xc3463a402191c6)) (q (w 0x23ce0fc8aae91d7 0xc541f8835f1519 0x1ac415886b891eb 0xfc41af842891f3) (w 0xc3c1b48bb091fb 0x24160fd8ab29203 0x242635888f90de1 0x243602280430cf5)))) (q (q (q (w 0x14a488c2ab0d65 0x115c25d4053814a 0x246620187cc922b 0x247636686c31495) (w 0x2284490c63d0ca1 0x24a657389c4924b 0x2fe4496c6c30ca1 0x24d64908a509263)) (q (w 0x29425b5c6f50d41 0x24d649a8c398d86 0x24a4639c3f70f99 0x2e063218b809253) (w 0x31d602280410b29 0x1ac263cc67f0ce5 0x31643594c7b98b2 0x8d433d4c7d851e))) (q (q (w 0xb9417481ee98ff 0x320e36189d29903 0xe92642cb791141 0x32264f48c8787e2) (w 0x10a2645c28f0dd9 0xcea646c3f1078a 0xefc4804c8f862a 0x26441ae89929203)) (q (w 0xd941b789aa9923 0xdb44c84c919922 0x20d45324c9386ea 0x325e31d8a0a992b) (w 0x23ca64cc82f0ff5 0x32540ac4c9b8d8e 0x5400b8874992b 0x27a24abc9570032)))))))) (q (q (q (q (q (q (q (w 0x18ec31e89e70e5a 0x327e1f889da993b 0x2052650c0b70bad 0x55c53d4ca39056) (w 0x329e074834c994b 0x2a0a654c63d0f05 0x2a02655c407080a 0x32b63298a650d8a)) (q (w 0xcf2657c6430f05 0xbec3a74cb18806 0x15a40aa8a669967 0x8645c04cb58ad6) (w 0x32e60fb8326996f 0x42c1a643c7878e 0x32f617d84289977 0x32fe10b821314cd))) (q (q (w 0x164a660c5690f05 0x247c5414cc38216 0x1bdc3a54cc592ba 0x332620387cc998f) (w 0x332e36d80651125 0x28f2666c56b1005 0xc3c1e34ccf8f16 0x1c6c33943c786de)) (q (w 0x334e0fd865899a3 0x32b266ac1fb17dd 0x1a8a656c63d0e1e 0x336631e8cd78d8a) (w 0x93a66dc0470939 0x540214cdd808e 0xa143594cdf8032 0x338e31e8a1c99c3)))) (q (q (q (w 0x21560ad885504f9 0xcf46268c9901f9 0x33960a683a49933 0x10e43c14ce7877a) (w 0xb24169824a8873 0x274050825099d3 0x8dc2438cde99d7 0x16a62d48ae099db)) (q (w 0x164a677c46115f5 0x7b41484cf181d2 0x33d605b80fe99e7 0x267267bc707146d) (w 0x1e2c5044cf99202 0x2006320880099f7 0x2bb267ec47f0cf5 0x1bdc4de4aed8cfe))) (q (q (w 0x18f44dd4cff9376 0x33e667c89b69a03 0x161a681c6231601 0x188c56d4d058a5a) (w 0x16ec34187a295b7 0x1a7e34f827c9a0f 0x2d2266ac36f19a9 0x1b645a44d099066)) (q (w 0x159c05b85889a17 0x94448812a9a1b 0x1c1c5224891804e 0x161c05d80fa9a1f) (w 0x328c06740fb8b1a 0x328e00b88a48b1b 0x221a688c0171101 0x56a689c5eb100e))))) (q (q (q (q (w 0x69c0964d15906a 0xb1c1274d178362 0x6ac05b815a9a33 0x282c37e8a0e9a37) (w 0x6400b88989a3b 0x157268fc93f002a 0x1b643d54d218a12 0x32c2692c3cd1a47)) (q (w 0x1b644794cb1862a 0x2b94296849a9a4f 0x1eac14e83a29a53 0x9d4359429d879a) (w 0x34b6024849a9a57 0x2d7618783c916b9 0x34be532884704f9 0x3122698c5051501))) (q (q (w 0x11ca699c30f0792 0x8646474d358012 0x63406180e09a6f 0x34ee119834a9a73) (w 0xdc01d81fb0499 0x34fe11c867a9a7b 0x20f2694c0471a51 0x134c2eb4d41902e)) (q (w 0x3516412827c9a87 0x11626a3c53909d9 0x29ba6a4c4410942 0x1ee42ed4d4b8b4e) (w 0xf2c58747b98d62 0xbdc36a874c961f 0x353e2b285869a9b 0x29226a0cd410395)))) (q (q (q (w 0x118c6a74d518c76 0x35561e58cd49aa7 0x21a454081f91831 0x110c28584589aaf) (w 0x191c10986649ab3 0xb24169824e9ab7 0x357e36a87aa9abb 0x21ac40a4d61879a)) (q (w 0x198c3be85869ac7 0x359e2d08a6e9acb 0x35a62a4806510fd 0x1f2a6b5c80b0095) (w 0xe42c54d6d8dee 0x7ec6754d6f807a 0x101438287ca99d7 0x28c050874e9ae3))) (q (q (w 0x7f40d78d2e9ae7 0x2d541d183a503ea 0x2b7c37b83bf061e 0xfdc3e68d710f96) (w 0x24e447d89a51346 0x7ec4104d2f9202 0x111429c84889aeb 0x209e41386269aef)) (q (w 0x269a6bcc2f30851 0x34be69789010f0a 0x32aa6bdc8331a35 0x283a6bec5e70bd2) (w 0xda44824d7f8f0e 0x9f26c0cd2f120b 0x33a6c1c1e10532 0x360c1d14d8586d6)))))) (q (q (q (q (q (w 0x360458789a29b0f 0x187c3e44d2f9a5e 0x362e38d86749b13 0x1026c6c61f1601) (w 0x12fa6c7c0170032 0xc4c1944d91809a 0x118c2c54d938196 0xb4419f44638aca)) (q (w 0x6d45324d95867a 0x44a6ccc52b1b2f 0x3b45344d9b837a 0x367e1688af49b3b) (w 0x1b343a584910ca1 0x1642248c6fd0c76 0x2a046cc4da18b36 0x14ac27d85489b47))) (q (q (w 0x1d2c40e887b0ca2 0x6d431d86cd1ae6 0x124401e87cb1b3e 0x124637e87c90a56) (w 0x198a6cfc03d1b45 0x124631d86fd0922 0x368e32083110f05 0x1da1edc3db1a45)) (q (w 0x17742f1819d0a1a 0x5c00a88ae9a47 0x13d42284da592b6 0x36a620883b29b4f) (w 0x194c6d5c77f064d 0xf5c27e8d689b5b 0x36be3d587a907b2 0xcf46ca83fb1039)))) (q (q (q (w 0xf640e4842e9b63 0x15246ab887c9b67 0xb2c0f2827a9aaf 0xed415783ba8597) (w 0x36de078898e9b6b 0x13026dcc4410919 0x59c2f04dbb8ab6 0x11b42378a669b7b)) (q (w 0x370634484c29b7f 0x370e03980710ddd 0x191419f80f71005 0x7f45c54dc58432) (w 0x7540dd87d69b8f 0x372e0df841a9b93 0x2b9a6e6c6cd0041 0xbec47e4dcf8c36))) (q (q (w 0x374617d824a91fb 0x2e9e4428ba71101 0x374e31f86410ff9 0x2e2a6eac1fb0ca5) (w 0x1c6c5764b8b83f6 0x37662b187829baf 0x1aca6edc3fd0675 0x31343e54ddd851a)) (q (w 0xf441934ddf8812 0xf2c3d54de183fa 0x37961e287aa9bc7 0x1d3256cc62315b1) (w 0x236a6f3c2f3189a 0x18f431d88a10e5a 0x37a60098011001e 0x10a26f5c7e30fa5))))) (q (q (q (q (w 0x13426f6c42d0302 0x1e2c4694def886a 0x3c00980111be3 0x113c27e84969be7) (w 0x102c076833c9beb 0x37e605881589bef 0x334c6fdc5010f51 0x6cc3e64dfd8dae)) (q (w 0x102e205833d1bff 0x2072700c5390cf5 0xef45d54e038e1a 0x249636189249c0b) (w 0x2a9a703c23b0cf5 0x1f8c3ea4e098dee 0x383659d88b69c17 0x3c00980110f16))) (q (q (w 0x2b7c4134e0f9196 0x166c2be4e118f9a 0x37d2709c033005e 0x200c532881508ce) (w 0x231c0fe84630ffe 0xbc011857d0b5a 0x233c45688a70066 0xfec0ef85e51c26)) (q (w 0x312c19e8d95067e 0x3c41ea8d93064e 0x22dc4698e13119e 0x441ab830d1be6) (w 0x383c2f2800f0026 0x15f245fc8bf11ae 0x2cea017c033005e 0x22dc01780338bca)))) (q (q (q (w 0x38562d88e0f9be6 0x22cc0098011001e 0xfc45ad48bf917e 0x119c2c34b5b86ae) (w 0x1fa43e944678c46 0xfec07c833c9c2f 0x232a70cc30d06ae 0xa4c1dc48bf917e)) (q (w 0x38761ea84289c37 0x71459d85e50c65 0x104c1dd4e1f8856 0xbac20f4e21851a) (w 0x38962d285929c47 0x198a713c2e10d65 0xa341dd4e298a56 0x38b634086749c57))) (q (q (w 0x235a717c71d0ff1 0x8bc33c48bf917e 0xf445b683269c63 0x38ce20983b296db) (w 0x232a65cc3d11971 0x22fe45f88bb0f1e 0x1fa471ac71d0fa5 0x38e63c788d29c6f)) (q (w 0x1f6271dc1c50c69 0x38e445d4e3d8fd2 0x38fe2d888d69177 0x390624c851f0a95) (w 0xc9a721c2c50851 0x390a722c1e703be 0xb9c11e4e4385a2 0x392620887dc9c8f))))))) (q (q (q (q (q (q (w 0x1f5a712c10b1c49 0xc22725c7dd0eae 0x6a43e64e4d85ba 0x1ccc3ee4e4f834e) (w 0x139c38f86b09ca3 0x1e3c1b688989ca7 0x3c4698787114a 0x383a72ac0130022)) (q (w 0x4c3c788991c7e 0x1f32707c011001e 0x10045414e3f8c36 0x38fc2f4846707fe) (w 0x22b445380230ac6 0x344c6538b709caf 0xbc2d688c71cae 0x29c41ed85e50dae))) (q (q (w 0x22fc45680231676 0x3c009878f1132 0x19944424ca78022 0x1f743798de90e5a) (w 0x329c477834b041e 0x2de4450888f117e 0x1e3c44c88cf07aa 0x329e0098011001e)) (q (w 0x1f4c53987e911c5 0x106420b80990e66 0x1b5c6894de9917e 0x2cec5388e3f07b6) (w 0x10ac0e48de911de 0x2de44508ca707de 0x233c3c588b707aa 0x226472a88ad0046)))) (q (q (q (w 0x44707888f0f1e 0x23be46b8013001e 0x329e2f286071c19 0x226446b88ef1c26) (w 0x4400780130f1e 0x37a6405804891df 0x152a477c8ef1195 0x186c2c44e0f95ca)) (q (w 0x2c2e0748b0a9caf 0x22fc207840d0131 0x396e17784289cb3 0x195272ec3110ff9) (w 0x1dd272fc44b0c7e 0x398e2a08e6185de 0x395a732c7070f95 0xba47134e578ac6))) (q (q (w 0x399e0b885dc9c4f 0xcba713ce270479 0xd4a734c3dd019a 0x18843e64e6b8222) (w 0x39be2f487ac9cdb 0x30bc3314e7187b2 0x39d63c783949ce7 0x39de17a81f90495)) (q (w 0x1e3c44c8e150729 0x4400788d30f0e 0x385646b88ef0026 0x329a73cc0e906a5) (w 0x329e0098011001e 0x2aec59f81b30109 0x21343ff856508c6 0x364c72282211092))))) (q (q (q (q (w 0xb4c3c588b707aa 0x231c2358af70cc6 0x384c01788cf0b5a 0x22b44538023194e) (w 0x90c31d8e55066a 0xdec44c8381111e 0x3c45f88ef1c2a 0x1662011c0130022)) (q (w 0x8c46b402f8916 0xf440fe832e8047 0x8e01188ca914f 0x2bca456c7870729) (w 0x1c6c45688c78d02 0x1b3436188e31142 0x22fc0098011001e 0x8c46d88ef14e2))) (q (q (w 0x1e2c45b48ad8642 0x234c08e88ad1197 0x22b600780130022 0x1eaa467c1bd0229) (w 0x22ea653c6d907ae 0x4c008800f115a 0x11c7208cda915b 0x1ac6f983ec9177)) (q (w 0x22b4459837d00da 0x22da036c8bf11de 0x1ac435d86dd14e2 0xbec471871b19b7) (w 0x13ac1a9820f0496 0xed40b98095020e 0x236c035806f00da 0x39545aa88770046)))) (q (q (q (w 0x22040fd8385114a 0x22cc1be88990702 0x4445f88ef115a 0x22da035c00f0026) (w 0x3c538806d9be6 0x235a037c0130022 0x41c0b681c303a2 0x22640fd8b5510ee)) (q (w 0x22941c0888106fa 0x3c00888ef070a 0x22fc45688b30026 0x238e3988ddc91af) (w 0x31a447188d70131 0x236c035806f0d76 0x22945aa88770046 0xe0444081fb070a))) (q (q (w 0x22b4459837d1132 0x4c00888bf11de 0x336c34b406b801e 0x19ec33a847d0a72) (w 0x1ac1a18e590e5e 0x2d5443b802311b6 0x22040fd8385114a 0x22cc1be88990702)) (q (w 0x4445f88ef115a 0x1b2011c00f0026 0x237c31e8dd50d86 0xe0444c88810046) (w 0x23bc45688b306fa 0x22fc0098011001e 0xe0c34587a2801f 0x4e088834c8023)))))) (q (q (q (q (q (w 0x8e0fa83110655 0xc3c4618bed10ed 0x3c0218041061a 0x1b60f98a7a80d7) (w 0x33a4332406f83f2 0xa8c5404099842e 0x22b665f8a650496 0x1b655788f300d9)) (q (w 0x22ce2c5852b0b11 0x22fe2ad867f0979 0x1bc03680991159 0xf543d8406d8c76) (w 0x189420087ce8133 0x1bf448688848f9f 0x1cb433d48ad8de6 0x236e2908d9691af))) (q (q (w 0x1f2246fc35d1781 0x3c45648ef8c36 0x29ee14a82be915b 0x50a66dc18f02e1) (w 0x143c2764d978b66 0x37ce28b84589bbb 0x384e0ce8191076d 0x1b8a70ac6f30d41)) (q (w 0x3c54446e3801e 0x1de00780769513 0x2b8a545c00f1515 0x3c62c4ae3801e) (w 0x1bb600786ec98b3 0x2432305c00f0c15 0x3c022490d801e 0x31d60078c74808b)))) (q (q (q (w 0x242021c00f0085 0x3c0204091801e 0x236007808c8083 0x23a63dc00f18f5) (w 0x3c645408f801e 0x31f60078c7c9917 0x33b266fc00f19bd 0x3c6c74ced801e)) (q (w 0x3e0078d229b1f 0x2a0a691c4331a9d 0x1bd44dd4d4f85f2 0xc341ab833a9c83) (w 0x2efe1868bbe9cab 0x5c00c8015111d 0x1bcc58e488f926e 0x2c762018a750676))) (q (q (w 0x11272cc64d1b55 0xa432c4e7b88f2 0x300c4ec4e7d8056 0xb245324c0393de) (w 0x39fe3e58adf1c9e 0x5c00a80191185 0x1b5c5bf49439286 0x3a0e11786749d03)) (q (w 0x16b43174e858d02 0x5f464a4e878ab6 0x32562eb85d1035a 0x3332744c31b0f05) (w 0x67403b4ccd8ad2 0x19343c14e8b8a32 0x1b4c1e78b489d1b 0x1f72747c7a90f5a))))) (q (q (q (q (w 0x1bb2748c4130e6a 0x2a1e35582bb150e 0x1da749c8091139 0x1ada74ac3df07c2) (w 0x391c1a64e97851e 0x1af43504e47869e 0x3a6e1e289c49d33 0x2ac053839d0c61)) (q (w 0x3a7622286b0873b 0x36e62608db90985 0x2ac05380670c61 0x19543bf832a9d3f) (w 0x3a8e74f895a9d43 0x2e82752c78f127d 0x30408d4ba186de 0x15f2753c14b0292))) (q (q (w 0x16c449b4ea98192 0x174434d87c89d57 0xf7462a832e9d5b 0x3abe2f387a898ab) (w 0xee2758c6c30ca5 0x97c1a64eb382de 0xa8c2144eb586a6 0xffc2008e029d6f)) (q (w 0x3ae63e687c91692 0xe7275dc28f10c9 0x1e2c2de4b45968a 0x253a5a1c7931686) (w 0xe745a28b430b62 0x2d0e26285da873b 0x251c1d982750d4a 0x258c3e58aad07de)))) (q (q (q (w 0x19cc12f8696968b 0x14945a0425f8cf6 0x2d0627485da8a4b 0x25aa75ec3fd151d) (w 0xe7629287eb073a 0x1496290852f0e95 0x25ba75fc3d70851 0x3b0635d839d0f56)) (q (w 0x22f275dc4e91d75 0x1f2a45ec04706e6 0x3b161ff8ec38e26 0x26c1ff840114c9) (w 0x14bc6824ec791e2 0x357e1eb8d5e9a0b 0x102638284090f95 0x3b261b0830d1d79))) (q (q (w 0x2f32765c5e50c69 0xbe43a64ecd87de 0xbcc6a746d58daa 0x3b3e1b183409a9f) (w 0x1622768ca731a3d 0x3b563e68ed38362 0x2ac05380670c69 0x1aec5388ea49daf)) (q (w 0x17a42f38a809d4b 0x3b6e0c38d129db3 0x21c045878f1da1 0xe744b7894f0112) (w 0x37d4689496792ce 0x17043d483d907ae 0x1acc27586bb1d82 0x22c034828f1552))))))))) (q (q (q (q (q (q (q (q (w 0xe744b7809b1156 0x186c59f406988d6 0x1a44324df58ac6 0x255c2ed8a9309d2) (w 0x224043808b1bea 0x3b5c3f4897300ce 0x33a462a881080d3 0xf6c69481fb1bfa)) (q (w 0x1e3c3408d1f1276 0x24dc4a9806912be 0x1dd474f85b10b36 0x22404388ab0116) (w 0x1a6405580a90136 0x1fa44b98745129e 0x25bc76b89670de6 0x25bc4a78ea5073a))) (q (q (w 0x3aac06e4069873a 0x1fbc4b5806906ee 0x1a676b894f12ce 0x25ba054c7e912cd) (w 0x258c4a7839d14fe 0x3aec1d9406980d2 0xfbc3d583bd168a 0x176c1ce896f0f96)) (q (w 0x258a06ec0671526 0xecc54086c91d76 0x22ac1de83d907ae 0x2cac17e48118136) (w 0x17c6d981870306 0x20443d685050bd6 0x21642ed8a9301ba 0x3b1c40e895710a6)))) (q (q (q (w 0x188c30d83ef07fe 0xddc3e487cb0f9e 0x22c75185b1126e 0x23c404d8089010e) (w 0x25bc0348067129e 0xe743c987f10e8a 0x18c2034ced70f8a 0x1a44a980878b36)) (q (w 0x19c4a780ab014e 0x2263c3894e80d3 0x1a64a78069179d 0x24dc49f85b1178d) (w 0x2941aa837706da 0x3b5a045c94f014e 0x1a603489730152 0x10a428282a31a25))) (q (q (w 0x24dc0e48ad71c7e 0x3a8c2d8842b0f56 0x3b5c3f48bca814b 0x10aa054c39d12de) (w 0x29c04340dd8306 0x19e4a780670156 0xfdc03380a512a5 0xf144a7809b1156)) (q (w 0xe744b78069128e 0x19e044896b0116 0x19c4b980a90f55 0x25bc0348947078a) (w 0xfbc1a94067873a 0x252c2d68e9e80d3 0x164a033c94f00ce 0x111424540878b3e))))) (q (q (q (q (w 0x22e37b8b9a8113 0x2d2204dc63b1769 0x10043e640a58da2 0x2a615082fc814f) (w 0x2ae15182a9085d 0x256a1cec1151c8d 0xc34632406780ce 0x219631d86509023)) (q (w 0x1c62455c7231645 0x77c32948f19d26 0xc3419f49378c82 0x10bc16382fc9277) (w 0x1b345de493f8856 0x252e1f88b82928f 0xcfa4a7c2290695 0xa3c359495381ee))) (q (q (w 0x257e1ea832892b7 0xd3a4b1c3fd1ca9 0xd2a4b3c10b06fa 0xdcc128496b8822) (w 0xd5c5e04373808e 0x25ce1d0834a92df 0x29fe4bf878b1319 0x2ba25a2c01719bd)) (q (w 0x8c45224ae980ce 0x5c4864b83934a 0x2f0603380150032 0x2f02467c0c5119d) (w 0x644424bc7964e 0x2f2e0338017002a 0x2f3e25f85350985 0x222632c0c51b35)))) (q (q (q (w 0xb8467940898a72 0x33a60d58cf499bf 0x3662679c4351b4d 0x28c46d4cf5807a) (w 0x34a63938e8491b7 0x32e25c2c6431709 0x18f474c4cb986d2 0x331646c8cc49b33)) (q (w 0x36fa65fc03b197d 0xa40374d9b807a 0x369e1b48cbc80df 0x184a6abc0a31aad) (w 0x1cf2307c60f00e6 0x1da309c73b012e 0x371a39dc067031a 0x1a64498473d8d8e))) (q (q (w 0x36ce1b08ebc9263 0x2c726c0c2431b01 0x1c7450f4b1d862a 0x36fe36186cd143a) (w 0x164a5a2c0671689 0xba45a24dc78222 0x3a163f387d29c8f 0x1644749c1c1153d)) (q (w 0x19c2d185930fa6 0x3a7e16e82709d33 0x3a8e35d86b11239 0x3a663f38e990fad) (w 0x5c00c8015116d 0xc343c14ea580ce 0x3aee3f387d69d57 0x284a75ec901134d)))))) (q (q (q (q (q (w 0x3b1e3c28ec18f0e 0x1cfa768c47b0b21 0x1cd43ea4ed785d6 0x3b7e39987d29dbb) (w 0xfb276ec4171db9 0x3b8614381998332 0x3b8e033828d0dd9 0x185a772c22d0695)) (q (w 0x178c2ed81910a2a 0x14242b04ee787d6 0xa241d94ee98a66 0x3bb63c38a089dd7) (w 0x39064de8e411371 0x3bbe03380151b1d 0x1ea43668b3b1379 0x1f5c74987d29de3))) (q (q (w 0x3140b84ef380ce 0x3bde36689ea9deb 0x185a77cc6cd1379 0x11142464efb80e2) (w 0x6440b84efd8972 0x265277fc5e30bb6 0x251c4f34f0183f6 0x13b2781c9eb132a)) (q (w 0xc544d54f058a1a 0x18f44964f07935a 0x3c2659c89ba925b 0x26b2785c23503dd) (w 0x14a459b4f0d98e6 0x1f343e485d105aa 0x3c4659e89ba9e1f 0x23a789c6b31375)))) (q (q (q (w 0x59c0b78077150e 0x3c5603384e909c2 0x2a8a78bc46b1709 0x9ea78cc5db098a) (w 0xeca78dcb49104a 0x1acc1758c810572 0x1dc44c828b1e2a 0x139c27084e91a3e)) (q (w 0x19c0b7816702da 0x1e243c389b09e3b 0x3c8611c86749e3f 0x31a791c5a30b21) (w 0x9ba792c10d02d6 0x2ab44d64f278456 0x3cae1fb89ac9e53 0x26f2796c2ab060d))) (q (q (w 0x83c60d4f2f8922 0x1e6c3ca862e9e63 0x406080808c9e67 0x1dc479ac5331a41) (w 0x10162028ec29e6f 0x9960338265009d 0x232761c1c1018d 0x9d415f4f39821a)) (q (w 0x3cf639487d29e77 0x17542e881af1bf1 0x1f4c3f489b69bf3 0x2d242e58d7a9e7f) (w 0xe9419e850502fa 0x32bc56b8de5053a 0x26ac1e2831506c6 0x347c20a8419135a))))) (q (q (q (q (w 0x1c8c39489bb1372 0x22e479f82eb0e3a 0xfbc78f89bf127a 0x7946a2429d9382) (w 0x5f435f8b491c86 0x323c1d283a30a0a 0xc5456b8de51ac2 0x20945a44d45878a)) (q (w 0x1a840c484f30596 0x1b543d5874b0d46 0x1afc59c86430cca 0x1ccc39b89bb1372) (w 0x35144d684151a3e 0x26f41f7893d1172 0x27041b182eb0de6 0x13ce78f89bf053a))) (q (q (w 0x26443668daf17d5 0x26bc23e86730d0e 0x1b5628e893d1172 0x112c0ff800d1089) (w 0x1b3432886530486 0x22e447f8f1f0d2e 0xc646af848f137a 0x83c19d877f062e)) (q (w 0x35ee4de86730cf6 0x207442188eb1bcd 0x125a79fcb49102a 0xcf27a0c547089e) (w 0x205407c884311d6 0x3743d84f439e7e 0xbe42144f4587b2 0x1b347a14f4787ae)))) (q (q (q (w 0x3d0e49e88b911fe 0x3a9a751cea31e89 0x1a5c1b389770b62 0x14c21681c50f22) (w 0x3d0c12182fb071e 0x26cc7a38f411d46 0x35ec23084870a72 0x347c28e86d5091e)) (q (w 0x35144d684150826 0x24f445c87f906c6 0xa744de89c107de 0x13cc3e98f1f137e) (w 0xd8c4df43679356 0x7fa279c9ab1e3e 0x200a36ac219043a 0x199c18b83190866))) (q (q (w 0x205442186d50676 0x19447a28ef10a02 0x3d1c31d86cd15ba 0x26ac1b389b909e6) (w 0xfbc49e88b911fe 0xd9e14e89bd1382 0x2704279cb111379 0xd9c20889ad053a)) (q (w 0x1f4c3f189b6853b 0x1b563c589b086cf 0x37944e04d7b853a 0x3bc60df85dc9d47) (w 0x164a7a1c7071375 0x1dd27a4cd1f0382 0x64c3184f4b85ba 0x17942be855b18b2))))))) (q (q (q (q (q (q (w 0x12443d48449137a 0x1e2c4e0863b0ca2 0x270c1f78e651376 0x3d3603386bb1af6) (w 0x26f457e84610b21 0x26ec78f87910dba 0x35ec4e183ef1cca 0x39944dd86b31e9a)) (q (w 0xbac6bd89c307de 0x33f44dc89b705c6 0x33f67a482eb05ce 0x33f47a4c5a1136d) (w 0x3d360b383b899fb 0x2ba431a84a30cf5 0x26e42ee81bf0316 0x26dc2fb87cb0dfa))) (q (q (w 0x33f44d98e3f136a 0x26f46bd89c307de 0x19c3d986dd0dc6 0x2b8c0c586348947) (w 0x1bdc4de85dd0ab6 0x1ecc25189bb0f96 0x38fc4da89b70bee 0x270c1f78cfd1366)) (q (w 0x1dc2251c0671af6 0x26f433f855b0fda 0x39943e589b90dee 0xb8c7788d1e9e9f) (w 0x128c7a789bb0d66 0xfbc71f89b50bee 0x26cc4db8d7b1386 0x128e78f879119fa)))) (q (q (q (w 0x3d466bd8ecd1385 0x3d444db85ad0945 0x26d42fb87908947 0x35ec4e183ef1c7e) (w 0x3d3c7894f539e3e 0x3c4e6bd89c307de 0x26f43718cc71375 0x18cc2a0855b0316)) (q (w 0x1ecc03386bb0c5e 0x347c17187911e26 0x3c7c7a985dd037e 0x270c1f78e3f136a) (w 0x26cc7a889b71af6 0x12e2663c4a319fa 0x156c74384450ec2 0x143c3758bf509da))) (q (q (w 0x3c741e289ac9e27 0x128c35d87ab1e26 0x17743c589c10bb6 0x26d44db8cc70be6) (w 0xfbc67e89b31c7e 0x26f2251cd7b1386 0x399437b89b91646 0xb8c25186b31376)) (q (w 0x1f2c0df8d1f15d2 0x3d4466385f30bba 0x26cc71f89b5136e 0x35ec4e183ef19fa) (w 0x299431085ea8947 0xa944038a81110e 0x1c3c3298e810312 0x18f45bc86c3167a))))) (q (q (q (q (w 0x2c8e56789b2910f 0xfbc56589b51c7e 0x6fc0e08d7b1386 0x2b40064cc7936e) (w 0x9f478588571132 0x19641d589b903e2 0x1dfc31f863b0c82 0xf346898e81089e)) (q (w 0x13a478a814d135a 0x62416089b50bba 0x1aec3d587a90bca 0xb8c37986b30d72) (w 0x24f43e588871376 0x2b7c3e688ff1172 0xf366bd89c307de 0x13ac4d984451b41))) (q (q (w 0x26dc1e685c11c7e 0xb8c35986b90a1e 0x221c4dd8cc71a3e 0x1f2c56f87cd0de6) (w 0x22e447f878b1382 0x35ec4e183ef127a 0x26c41e6c4a3135e 0x331e35f89ba8947)) (q (w 0x33f663c8887135d 0x2cf42f285db0a72 0x147449e88b911fe 0x26e43e686f30946) (w 0x1f2c37b89bd1cca 0x35ec4e183ef1382 0x16442cd87909e27 0x26cc4db84871e2b)))) (q (q (q (w 0x26e478989b51c7e 0x270c1f784a31cca 0x26da789cf1f1af6 0x26d471f89b31e2a) (w 0x26ec35884e70a72 0x1f2c37984a31e26 0x3c7c6bd89c307de 0x4c40c981d49e27)) (q (w 0x14d46f986310afa 0x164c2c88ed10902 0x38fc4d989b10b36 0x17941f784a3012a) (w 0x270c78986bb0f52 0x26d26f9c9c11af6 0x128c4db8df314ee 0x3c4c35d87a90bca))) (q (q (w 0x23fc67e4df39382 0x128c28e893d1172 0x39944dc86f30f9a 0x37cc4dd86f7137a) (w 0x270c1f789c10f96 0x38fc4da4cfd9af6 0x121c29c89b30bb6 0x26ec73289b919fa)) (q (w 0x1aec3d485e51be6 0x270c1f789c11e26 0x33f636a84a31af6 0x1f726f9c1bd1de9) (w 0x7408a4ef58e72 0x24c04b84891e27 0x3c7608783529e2b 0x177255cc6871571)))))) (q (q (q (q (q (w 0x3d462fc8f4f82c2 0x3d4e03384e100ee 0x3d5600f84e50525 0x3d5e29c844509d5) (w 0x3d66033871d18f5 0x5c00a801910ed 0xb941484f5b80ce 0x1da7aec6b70d62)) (q (w 0x181603386050c12 0x92e1258421064d 0x104c1d982e50fb9 0x3d860c88df29ebf) (w 0x3d8e2f185990bb6 0x3a4c33a4f658a76 0x3a4e033834f0cee 0x344603380191a21))) (q (q (w 0x3d9e03386e30d65 0x13a7b4c3f11a89 0x1a0c25e84b90b76 0x20a441d45bb80ce) (w 0xaf415d83329053 0x3a560338e949ed7 0x18cc31b85130abd 0x35161b18d449edb)) (q (w 0x3dbe5bd877f067d 0x328a7b8c3fd14ad 0x1f5a651c0670032 0xdac6c94f738fd2) (w 0xeec0c781729eeb 0x14f47778f5f05ca 0x43c08887dd0b22 0x3ac27bbcacf0b36)))) (q (q (q (w 0x17ec03b4eb18c7a 0x2ba27bcc0670bfe 0x1c8c455867308fa 0x5c02286789157) (w 0x19c5a280150032 0x1c9423e86789ef7 0x140c40a4f7d8cfe 0xc9c1958655030a)) (q (w 0xa1c0b380769eff 0x3e0603383b3076a 0x2a22371c0670dc5 0x19c03b4a8980ce) (w 0x2a7e0338a9e80ef 0x13a028c06700a1 0x19c555404f80ce 0x2a2e0338a8a9557))) (q (q (w 0x3162571c06715c5 0x19c3764c5980ce 0x182e033860a8ddb 0x62306c0670c19) (w 0x19c00a401980ce 0x5e0338016802b 0x322a63dc06718f5 0x19c63e4c8b80ce)) (q (w 0x33b60338cec98fb 0x3a6c7c0671b1d 0x19c745400f80ce 0x19e0338a869d17) (w 0x2a1e38f87210029 0xd7c18b82111bb5 0x3ade1548eb68423 0x2cde3e58adf166d))))) (q (q (q (q (w 0x272a7c1c237083d 0x13245414f8587fa 0xf941f180768993 0x3e263b486329f0f) (w 0x3512145c28b002d 0x17a45414d4587e2 0x299476c8e8e9f17 0x1f3456f8621103a)) (q (w 0x3a3a76ccd711ac2 0x101c6b08d7d103a 0x35f63818d889ac3 0x35866b88ed91ac2) (w 0x17a475b8a811cfd 0x379421584290bce 0x35c61e283f715ae 0x261a747c4171de9))) (q (q (w 0xd8c4bc4ed986ee 0xf8c62b4f8d86ee 0x387e1ea8e1e98af 0xa8c73f81831a61) (w 0x38742158a711676 0x138403b42a387aa 0x34c62ee85db02ce 0x38763b58761057d)) (q (w 0x1dd2701c70f1c05 0x81c1994f8f8606 0x75c31687d2840f 0x18b60a381410316) (w 0x3e4639b87391ddd 0x2f1a7c9c5350911 0x9327cac6750472 0x4aa126c379008e)))) (q (q (q (w 0xc227cbc379008e 0xc26138826f0566 0x3e6639587291b1d 0x1d327cdc7f90fad) (w 0x5c4734f9d8d7e 0x7527cfc019002a 0x1cdc6364fa1832a 0x121c00a80449f47)) (q (w 0xdec60b4fa5890a 0x3d762748f5c9f4f 0x3ea608886710b31 0xc1a7d5c8431029) (w 0x3eb63bc8771056e 0x3ebe39287271ddd 0x3ec6398872f1ddd 0x9427d9c10f0b31))) (q (q (w 0x228a7dacb6f05ea 0x1dda7dbc0150032 0x121433d4fb985ba 0x1c9439380169f77) (w 0x391c33b4fbd8cf6 0x10342078bc09f7f 0x50a306c4870c1a 0x10aa7e0c38100a6)) (q (w 0x10647354fc387aa 0x3f1e0888f909f8b 0x1ac27e4c4850089 0x1c8c7164fcb89d2) (w 0x3f3608383509c5b 0x24fa7e7c3810832 0x16747684fd190be 0x3f561e58c449fa7)))))))) (q (q (q (q (q (q (q (w 0x1f5c3e98419153d 0x3f5e08585a50b2e 0x2e6a1a4c3490cf5 0x10643ee4fd98d7e) (w 0x3f7608183949fb7 0x329265ec3751979 0x424777415382a6 0x16442c98487194b)) (q (w 0x2ca62ad8b289fbf 0x3bba793c2031e4d 0x3eda7f0c71f0e42 0x31408d4fb7802e) (w 0x6f41dd4fe3837a 0x3a547a64fe58382 0x1dc2708c7a9fcf 0x3fae534833a9fd3))) (q (q (w 0x250a7f6c4fd1a25 0x3fbe1aa835d069e 0x11721f2c3e500ed 0x1e543f84ff18f16) (w 0x3fce26c801f1fe2 0x29547facb75149d 0x99c13182be9fef 0x1dc0ea8147071e)) (q (w 0xec40b386310236 0x16443c7857b0962 0xfac22c85dd0b5a 0x176c26c85390a66) (w 0x25400f801b0ff2 0x247453842638822 0x176c29d87d29ff3 0x1772131c2631ff7)))) (q (q (q (w 0x2a32131c263075e 0xc3419d4ffd861a 0x176c26c8ff09fff 0x400e1f585daa003) (w 0x400413190058f0e 0x2dd45074263803e 0x20845275001941a 0x33f45488658a00f)) (q (w 0x35d44d34a91923a 0x402652a8a4f1382 0x2a46343878f1522 0x80415f825d03dd) (w 0x1e2c2248a910d26 0x11640b3807709ce 0xebc2ed801f09b2 0x2a4680185dd0762))) (q (q (w 0x12bc5488ff30c5d 0x176c26c853308b2 0x291a548c263003e 0x3fe452e8a4f1702) (w 0x7bc10787851e3e 0x3fcc3c4820c9fe7 0x1a3c74b85e10762 0xfac22d80750d06)) (q (w 0x2a44131801f08ba 0x3a5e4a389c284c7 0x98e548878704c5 0x7bc548c1f10ca9) (w 0x402e3328a349fe7 0x3fce1d884491fe5 0x3fca806c7e90c5d 0x19fc3468bf9047e))))) (q (q (q (q (w 0x176c53b84d908b2 0x177404b801f0822 0x343e6878a4c847f 0x29727f9cbf90ca9) (w 0x39945224935926a 0xa8c4dd500f949a 0xa449889611246 0x39945234ff39fe6)) (q (w 0x403c6498ff3149e 0x11243c7893507de 0x116433f868d0f16 0x7c2ed84d909ce) (w 0x8fe1319003047e 0x24c44dd81fb1341 0x3fce5fc82638caa 0x8fe8018787047d))) (q (q (w 0xfac03981710bbd 0x25400f801b08ba 0x190c332500f847e 0x5240c980e4a023) (w 0x31dc4d75013828e 0x40564dc89b31376 0x334a80bc01f08b1 0x292c52a89a30d86)) (q (w 0x378c6698994a033 0x1a1c80c8ff5123a 0xc3c5864ff58cfe 0x3fcc5dd89a6961b) (w 0x194280ccbf90d1a 0x1fe280dcff7123a 0xa743e98ff52032 0x12bc318878f0f0e)))) (q (q (q (w 0x5c40c5878b202e 0x177426c853b0a66 0x6c2248a770bb6 0xa76807823f012a) (w 0x5c27faccf913dd 0x12444f5500f831a 0x33e44f889e7202f 0x25c20e50199fea)) (q (w 0x8fc14e901d812a 0xa765fc8a90847f 0x2a4617d86f5184d 0x29745248a5114ae) (w 0xb8c3594c279352 0x1af452a501f85d6 0x5a810c91d149e 0x7ba811c413082a))) (q (q (w 0x31dc52a50258512 0x28045278a471446 0x40a65fa85daa04f 0x3bc400b901f047e) (w 0x110422d423f847e 0x144422f502b8942 0x3af44e045118956 0x1244529502d93de)) (q (w 0x40c648e87aaa05f 0x2dce5278b7314a9 0x1a4a80dcbf92035 0x403a819c3810cf6) (w 0xd5c4eb500f8186 0x2494450503586da 0x22845ba8020924b 0x3fe67fc8a3ca06f)))))) (q (q (q (q (q (w 0x381a81cc0150041 0x82415f503b8d0a 0x40fe1f482bea07b 0x1dae3b5868d0412) (w 0x75431683432065 0x6fc8078bf30c62 0x1e1c3e9876b0836 0x3140b280770f1e)) (q (w 0x24414a84af0962 0x14cc04b853908b2 0x2fd4285853b0886 0x17740df823f0bb6) (w 0xf546d3462da006 0x40ce3838a468ed7 0x1b0c5c55041949e 0x27a44f78995135a))) (q (q (w 0x378c4dd504399f2 0x411e0628114a08b 0x18b420e80972051 0x1204022462d9de2) (w 0x164c2c88eef021e 0x3d0e7a189b8a053 0x29645298fd5137d 0x40a27eac9ed149a)) (q (w 0x3c044d650498b36 0x18b2826ccf92097 0x242316d0030f16 0x1a42827cbf50886) (w 0x176a828c7f30eee 0x413e2ee816f209e 0x106a316c62d047e 0xd140a55053812e)))) (q (q (q (w 0xc3c5d643458286 0x282c63b8a0e975b 0x41565068a0513e6 0x415e4f486bf13d5) (w 0x2702448c8911161 0x2974458c9a71b02 0x1bf44f54d8193de 0x33fc4e1505993ce)) (q (w 0x22c645889ee99ff 0x319282dc7411781 0x41762cc85910b56 0x27645238cb7134d) (w 0x40bc522505f949e 0x18b2817ca5b14b2 0x646d25061a03e 0xf2c67285dca0c7))) (q (q (w 0x3a943c78cfd00d6 0x29dc7ad8019002a 0x18b48018ef107de 0x3bc420e9061047e) (w 0x3396801878b20c2 0x82830ca770029 0x1124359871d17ae 0x11446b8bcb0c76)) (q (w 0x23c77880910086 0x3a9469882871682 0x23c0488ef10f16 0x18b46728a931682) (w 0x3b344515065847e 0x34c414390650d66 0x18b411f8b411526 0x5c211fd00319ca))))) (q (q (q (q (w 0x2dca316c191037e 0x178a5b9d0210f52 0x2cbc00e862d8c5a 0x1ea2672c23f07d6) (w 0x2fd42f14ecda042 0x2492832c095037e 0x3a9400c8017002a 0x291c47a89a6924b)) (q (w 0x3392833c9ef13b2 0x19ea672c23f0aea 0xbac7dc50698462 0x291c69b89a69f73) (w 0x23269bc9ef13b2 0x41ae0e081bf018e 0x23a836ccf913c9 0x33e44ef506f83de))) (q (q (w 0x41ce17587d2a0e3 0x282a80ad0151379 0x3c244de50759cca 0x285283bcb9f1e13) (w 0x26c283aca0d20ea 0x41e64ef8a151a5e 0x415e83b90570f51 0x18b283bc5f900ed)) (q (w 0x2a32316c01d09d2 0x704777507b86ca 0x41fe1d885e2a0fb 0x1acc35b84e70e85) (w 0x8fa840d01f050e 0x420e11f8575165e 0x2764842c8111319 0x1f4a843ca231382)))) (q (q (q (w 0x274a844c591153e 0x422e52089a11ffa 0x2972846c68d08b1 0x14fa5ebca5717ae) (w 0x104c20a80190e52 0x424629f8018a11f 0x387415f8fb90eb6 0xebc03b8a7d053a)) (q (w 0x178c2fc816d0762 0x110428884491dce 0x19fc67290830886 0x424e11f851508be) (w 0xb8c16e829d057d 0xd141ca839c853b 0x103c0eb878d01ca 0x164420f801f003a))) (q (q (w 0x41941f1908f053a 0x420c22084430892 0x19fc25884af0a22 0x17dc28a845f0d1a) (w 0x339411f8a8b0c06 0xa1c35b40e5a126 0x424c54580e5053b 0x420c2218ce5047e)) (q (w 0x3942ba823e81cb 0xd165fc8b7281cb 0xe7607284492001 0x2dce221907f0d6d) (w 0x4084832c7a91479 0x17cc849c5fd211f 0x1794072839d212b 0x33948418b73047e))))))) (q (q (q (q (q (q (w 0xe762068e1a81cb 0x386e28a857508b9 0x1a2434187850689 0x14542f2844908be) (w 0x420c5b980e5047e 0x39611f857519ca 0x8fe52187071495 0x8fc37e86f71481)) (q (w 0x1eb459e8c06847f 0x291c57c8a22868b 0x14542ed4af99402 0x28da22ccd5908b2) (w 0x2cbc8014b739262 0x2702841c78f19cb 0xd4a84bc9a71776 0x34da84ccb451dde))) (q (q (w 0x269c4ec836507e2 0x2cba69bc9ef14b2 0x540b8509b8be6 0x427e2fe8b2ea13b) (w 0x27a2850c1fb1381 0x1c1c55650a387ee 0x429e1fb89eea14b 0x3b9c346878f2085)) (q (w 0x5ac00a504388b2 0x82414a8e1ca153 0xfa403b81710036 0x3a1c318878f0316) (w 0x12bc3468095012e 0x2fd4285853307d6 0x426c2ed85dd08b2 0x12ac3175043a086)))) (q (q (q (w 0x160c3c150ab895e 0x27bc20189d8a15b 0xd8c81a89aaa15f 0x40ce81987c8a163) (w 0x42ce2ed878b07d5 0x42ca85ac4031391 0x410e821909fa13e 0x27625ffcbff1e0d)) (q (w 0x33840464f0787e2 0x412c55f89e6a167 0x328c6aa8d1ea16f 0x42e600a8d111eb6) (w 0x356434a871b0d61 0xd2c7ee8040a177 0x5942ee4fdd86a6 0x23c1408077217b))) (q (q (w 0x389c7ee8d372172 0x13841f5828b0f1e 0x389e35886b309ce 0xd4c85cc09b1285) (w 0x391c7f08d111796 0x1bcc3908a870e3e 0x42cc03b4e279c4e 0x17747f0c16102d6)) (q (w 0x42fe2ed84e12167 0x42fc3ab90ab20d9 0x389c2ed83eb0f1e 0x410c07290bb0cfe) (w 0x389c34684589c4f 0xa2c3594e279c36 0x42fe1e583a8a087 0x389a860c3fd1389))))) (q (q (q (q (w 0x14ec5fa4e27a13e 0x43160db81d4a187 0x431e3ee90c30bb5 0x432681087ab1fed) (w 0x42aa865cde513c9 0x1a5c83690cd8fe2 0x39486390030f1e 0xe04823506d9c4e)) (q (w 0x411e116834b06a6 0x406a822d04513d1 0x433e22484590d0e 0x41b284cd0472131) (w 0x41b67138e1b219e 0x33e48258ef70cb1 0x11243c78c311b02 0x389c3498ce501ca))) (q (q (w 0x1a1c22c4ce5a0da 0x43463668a42a19f 0x434e71380e51f35 0x5c7ad8b0f0041) (w 0x43568308ea51a3e 0x279c5218b0f1371 0x306c5238c1b21af 0x196431d90d0a1b3)) (q (w 0x5ac04650d18caa 0x437614086b2a1b7 0x42bc56250df8e6a 0x434452a8a4714ba) (w 0xa2c11381ef03e2 0x59484c90d5011e 0xa0481f50af82c2 0x3f8281fd0d505fe)))) (q (q (q (w 0x434286ac0930e86 0x41b4224903f03e2 0x75c6cb503f9c4e 0x40fe81f8a3ca1a3) (w 0x1da870c20103dd 0x139c86a90af207e 0x1e3c2c885db0bba 0x3b9c22b90d31c36)) (q (w 0x128425780e50892 0x41b467290cf0d22 0x2f9c01044a19c4e 0x2f9e7528bcb002e) (w 0x2f9a672d043011d 0xd741944e1b802a 0x7ba81fc9d5137a 0x35445eb50af844e))) (q (q (w 0x354677b8a7097af 0x437c03b50d3935a 0x62c871d09d21ab 0x12ac2708631036e) (w 0x11642ed85dd095e 0x25e2872d09b14ee 0x11624bcc35d06e2 0x1284872909b219a)) (q (w 0x1ada250ce2720da 0x1282713c6b105ca 0x30402044a1a13e 0x2f0463f890c8183) (w 0x427e1f889c8a0db 0x7fa866c3f113a9 0x23c1484fab9f56 0x438c872c07102ca)))))) (q (q (q (q (q (w 0x2af445c50e38d66 0x274c63b89caa1cf 0x43a64e389d513a2 0x43ae00a816521a9) (w 0xea41d282cd04f9 0x1441c8826884fb 0x391c83787428753 0x35144ed506f8d66)) (q (w 0x43be6998d12a1db 0x7ba878c36d1385 0x1d6431a428b8516 0x17747f081b70eae) (w 0x43d655689e4a1e7 0x166287bc1bd0bbd 0xfdc4f350f9837a 0x327e64f89f0a1f7))) (q (q (w 0x102663ccc71379 0x34bc4de50fd818a 0x224487750ff93d6 0x295c8768a5ca1df) (w 0x296c4b888ed13e2 0x428c38390faa1db 0x60c21751018f9a 0x1afc56b89eaa207)) (q (w 0x44163d687a9180e 0x409a883c1071ddd 0xf544d65105a20a 0x2cec4d65109878a) (w 0x44363d683c52217 0x28f44ce8905136d 0x1a3c75d89e50f12 0x241607284a108b6)))) (q (q (q (w 0x443e4cf89011371 0x241625087871209 0x1282781cf031359 0x18ba482c9050f0a) (w 0x23d44ed51118f42 0x444e4f88a491352 0x2f267138a771791 0x27ac4f486fd1fb1)) (q (w 0x44564ca89e713e2 0x26e44c888f51355 0x34be88991151a5e 0x444e4c88bb51355) (w 0x178288ac7890941 0x4446888834d1be6 0x44446138d2f20bd 0x2cbc48280e51792))) (q (q (w 0x117403983eb0a22 0x1a0c3478689095e 0x406488a84a108b6 0x1a243478683222a) (w 0x241648284a108b6 0xd2a5e4ce971351 0x1e1c4824c278472 0x43dc08a49058942)) (q (w 0x12843c289049a5f 0x1ac471387428943 0x241638e8fe88e87 0x275a713d025002d) (w 0x32dc4e44e9787fa 0x40665058997141a 0x386a812cec51505 0x417e0478091011a))))) (q (q (q (q (w 0x43de00b82331c4d 0x288c5278f171401 0xeea78bca5d148e 0xf546225111851e) (w 0x27e45b089c6a22b 0x44661fe89d0a22f 0xa8a7b8cf7113a9 0x445452b511b8f8e)) (q (w 0x23482d511ba236 0x293a88ec08f0122 0x2e2e4d389c11716 0x8444086cd19a5) (w 0x269a440c899116e 0x95c17650a1a142 0x389c11a801684af 0x40de22490369c4f))) (q (q (w 0xecc1de83e32191 0x1a5c22b80770506 0x433c2ee81670892 0x400c2ee816f206e) (w 0x237a801c4a101ca 0x26ec4d089d303f6 0x19fc22c5037949a 0x2a4c4405003a006)) (q (w 0x433c25090830892 0x176c2858ff09103 0x42ea440c8811fe3 0xeea85dc67f0d02) (w 0xa3c00b90c982da 0x31a447190bb1102 0x220625080e52006 0x294452e911b2021)))) (q (q (q (w 0x23b44998a491386 0xff44e9500392e2 0x1f2c88c9011219f 0x400e8589003047e) (w 0x1774285816700ed 0x413c25050b18bb6 0x446e07290c6a09f 0x83c11490030f91)) (q (w 0x112449a823f21c2 0xecc1f1902f0d26 0x420c07290b10506 0x220488d84a1209e) (w 0x2fe41319096a007 0xa0c1d983e3212f 0x112422c90b10d1a 0x1284827908301ca))) (q (q (w 0x28da801d0031102 0x42c63d5904f8d86 0x5a5d3cba71131 0xae45d38c8b1902) (w 0x39422483b31526 0x5b42ed84e71102 0x128469882870bba 0x386a5d3d0832006)) (q (w 0xae4837816d1d22 0xecc143816d1526 0x139c1438ba7211a 0x17746988ff10a16) (w 0x128407284490bb6 0x3002440d0031102 0x40144404ba78fca 0x1c1c57389d29103)))))))))) (q (q (q (q (q (q (w 0x29861b18a609903 0x95e13f8257057d 0xbb27f8c9311375 0xb6c15f42ed845a) (w 0x4016078893aa007 0x41be4d881fb132d 0xa4c17082e50cf5 0x423688087c8a107)) (q (w 0x44063d685050f55 0x27a288dc3651391 0x3e24318511f8d86 0x28f44968a369f13) (w 0x448631e8a4e925b 0x220644084430bb5 0x2682640cc810f91 0x26ea891c92119a6))) (q (q (w 0xeca891d1231242 0x2e6c4d35125877a 0x34be1c28d2ea24f 0x41c2894c5751101) (w 0x443451e50718f1a 0x44b61a28a3ca257 0x26c2801c2e12005 0x44be4cb8a0d1aea)) (q (w 0x2972898c68308bd 0x2282899d10d21ea 0x14fa89ac0211672 0x44de39487d90ed2) (w 0x27ba89cc71d14c5 0xc048484f079e0e 0x154c29f43018eda 0x1db462e80188edb)))) (q (q (q (w 0xc062f1816d0602 0x27223b6cb3b1375 0x164262ec9970432 0x44ee3eb90918c52) (w 0x44f65098ad713bd 0x327a89fc7ad1425 0x400c11e514187ee 0x450e1ea89bea007)) (q (w 0xd2a8a2cff31425 0x18dc0ea901906fa 0xab480183010eae 0x24d48a28e950766) (w 0x14446a480e50892 0x178c0b6801f095e 0x3b9c2fc8077053a 0x117c34683eb08ba))) (q (q (w 0x406c89488810a2a 0x1dc1f58449053a 0x14548948ee70bf2 0x44a42f2913d1102) (w 0x1f6c00c43019102 0xa7480d91370fd2 0xfac2f1844902da 0x352418085f900ee)) (q (w 0x1454894845d1dce 0x179489e80e51102 0x1952180d1291102 0x1a343c68bf920de) (w 0x2a2c14e845f0892 0xfac44085150602 0xbfc12b47dba252 0x1a4c309853f0032))))) (q (q (q (q (w 0xf8c14e816d0fb6 0x2a2c2888d4901ca 0x145422e83010bc6 0x95e89483eb1102) (w 0x17dc22f868d20e1 0x220428a830104ae 0x1d0c800453fa252 0x95c0b880950a7e)) (q (w 0x178c301801d0892 0x220428a845d0602 0x1f5a12bd12907d6 0xc0407282570f6a) (w 0x95e18087851102 0xc062c885a50f75 0x17e403b829d1d99 0x117c33f8ee71426))) (q (q (w 0x145412b85e507d6 0x400222ed1291102 0x112422f853f8cfe 0x184c2f9892c8c27) (w 0x18da309c5150892 0x117c77384af0fe2 0x43d487644af8a22 0x114c34b91331f4e)) (q (w 0x42ec37984af0be6 0x5c40db861314c6 0x7422185e30322 0x1794072845d0942) (w 0x110e12b88810a2a 0xfac22f829d0a7d 0x2a2c12b85150892 0x41c444084430bfa)))) (q (q (q (w 0x145422f86870bee 0x95c44084430bfa 0x640b685e2853b 0x178c0b6892487d7) (w 0x17cc3fc44438892 0x22042f28443227a 0x1cdc3eb8e4b1dea 0xa7461887dd2186)) (q (w 0x4002221c0e504ae 0x30c472584430bfa 0x22040728449053a 0x15d489840e584ae) (w 0x220428a825701ca 0xa761b28ffc81cb 0x2702221c2b907d9 0x269c52c89d9053a))) (q (q (w 0xa8c527445d948e 0x12864b0892311ba 0x247c46c82a3148d 0x3d0c2508e6512ba) (w 0x3bea257cc930f96 0x138c00c451180ea 0x138e27180908a7f 0x184e00c8eef005d)) (q (w 0x16623ddc7211dc5 0x407c3dd47db8112 0x24962fa90769103 0x328a496d01f187d) (w 0x29b40484935802a 0x18d4259863294c7 0x36d400783b494db 0x30fe2868616801f)))))) (q (q (q (q (w 0x178c7bc8925033a 0x5bc5498db5076a 0x3ff62f28b429df7 0x293c800cbc514a9) (w 0x59c26e8076a007 0x26ea838c5dd0bb6 0xa7468f5077a116 0x250c5e58ca31a22)) (q (w 0x138e27185da853b 0x296a651cf790bb9 0x1ab41dc4e979d2e 0x126c27d854aa177) (w 0x6a409650ed8932 0x346610b8d18a253 0x44c61e5830f0745 0x1842894c1b32251))) (q (q (w 0x44ce1d187cb04ea 0x43b6404887f21d9 0xce623583391839 0x3bfa60ec1910bc5) (w 0x12a42c9513789ce 0x191433144a98b32 0x40e0818040a28b 0x277a8a3c4c50d41)) (q (w 0xddc4ba5149955a 0x179478c497586ea 0x2a844dc4f19967a 0x12ec09b857ca297) (w 0x6dc0c580e503aa 0x17cc7438f890ec2 0x4536565855b0b5a 0x452c8a7c7071e31)))) (q (q (w 0x29946818a1ca2a3 0x61c2be8a810b3a 0x1794224832f0192 0xf6c6fe83d503f6) (w 0x1db41318ec50802 0x237452089bb1342 0x1e448a889611246 0x12bc6498bf90d2a)) (q (w 0xb2c2688a9a84c7 0x1b1442388510866 0x14ac54dccf50caa 0xe5c1ff873d1baa) (w 0x27045c08b852142 0x429c4d390332082 0x98c4b68a47149e 0x98e5fc85c1095e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(6,14942159955973048942596),(7,120409275457690),(8,9445854494552153841833),(9,968378385838825631),(10,113261375897747),(11,113261375938718),(12,113262785314974),(16,1080970574069645424),(17,30789882634260),(22,106663500726409),(23,8486470661089399423126),(24,12080996517),(25,14832082997),(26,106663500726279),(31,106663500726289),(32,106663500767378),(33,106663836401810),(34,109414427410578),(36,145138219417609),(37,145140366901257),(39,11275534473),(40,13423018121),(41,13423149193),(50,15089778950057228369924),(51,586854610503392973041473765539),(52,100616455241791),(53,9408713264989821378611),(54,1148594558451811162241908863297452767048679428),(55,188186834760201105790816354310),(59,13691617436),(66,14942214005766452543494),(67,118211795427478),(68,126457461932231),(69,572019282331656233),(70,106663500832914),(71,106664373272722),(72,113812473921682),(76,68726725247029),(77,60480052191273),(82,117269973957713831009583108),(83,8523595807),(84,11216124833512066236456),(85,59927142178848),(96,106663500767381),(103,1243008891927830546),(104,1243022086335799314),(110,418868854232907805),(112,810733705035423890),(113,954848893111279762),(114,129758010237125),(115,954862087519273109),(125,84023812842954239150112792),(126,10256777031044749778962),(127,10256777044239291965458),(128,873787398823288983),(129,873798943896707223),(137,819742003801809042),(138,963857191877664914),(139,963870386017198226),(140,963870386419859607),(141,963870386419851410),(169,15121510078609214046209153087049875460),(204,1135011022027194517),(229,1297054836638056472),(234,88521290514584),(235,123156108132508),(236,123156108132504),(237,123156108116120),(255,10773132750418941878306),(259,56826302738952798155849876),(260,98967322140834),(261,98967590576290),(262,98967590600869),(264,69822679687203),(272,10846928735012546469922),(273,10847144907794660253730),(274,10847144912193109418018),(285,819750800968704162),(286,1035923583082487970),(287,1080992568865448047),(288,1035927981531652258),(293,19042647932984935764508708),(294,4464440851153048338457),(299,1062977620600905925),(303,74962256325246107747139769),(305,41875712484232922411774243311476269177),(306,101716705083529),(318,737844302162181460226912567322),(325,8670897547437199876254),(334,41210733333627540896196250862556954686),(337,314474551197998042843336196100),(357,1342104577746755623),(374,71938096854073946102120617),(382,11216124826914795126824),(384,69823768085960788761034910),(387,97318457409704),(388,72544109294885952004866184),(389,131953275027624),(399,118779101842672837326028818),(412,4058747614811375788087),(418,128655343722588),(420,8781690619464139595927),(435,1148557009173774388),(441,328789163828871193),(462,579413671530262612657850040474),(464,12818833518),(468,5030532812734094830307495147503768),(483,544967994061987881),(486,959379983146844212),(493,8389042221),(498,1139522868595876012),(499,112712626946228),(500,138551150198964),(501,8080601756871784095918),(514,69825901060143),(516,69826572116015),(517,571987942693027871),(540,45084607799346),(545,1135011022027137180),(552,1459208065542299714),(556,120409946628290),(557,116561655931074),(558,623996741686969793563887370302),(559,116561924391109),(561,47833655304214),(563,572004986935435337),(568,12027664488512367419458),(569,12027736550504854511682),(580,963883583378350274),(581,1035941177416278210),(582,1035945575865442498),(584,69827377897575),(592,76170960283963565030178869),(593,113262516928564),(596,128107534688406),(612,145655974592827369775372087065332959723524),(625,990912328437612690),(633,1080962875004510260),(648,1135030266232471725),(658,62129655504975),(671,986399931912011934),(676,1513254010252525640),(677,1513271052884099148),(686,1008921229322191048),(687,1080978823360118984),(688,1080987069898670284),(694,14647120165776417898514),(710,188180185188519328770460614660),(724,1040449724912705686),(733,75264155603631956639121576),(770,123709890928812),(773,139103322218668),(774,8523364145387923792055),(775,1135030266232520916),(776,129758144053359),(777,8486470661089399259294),(790,8670965130570749173946),(805,58829375422499),(846,140754603040999),(847,90069069184355891866329122),(874,16980017204),(881,139104127639708),(885,138554573168874),(886,1071985916682657962),(925,112161730027669),(926,7181082669),(929,76775645045663053291045066),(949,563012079989465129),(950,1053941277240672348),(987,140204712640701),(988,9482765995450090348746),(989,1085496715564769455),(999,69826371051551),(1005,1035946125419937942),(1007,140204713124078),(1021,14610172612439680614406),(1022,14351864145614343290884),(1023,14499438098204019703812),(1024,1769969080590188548),(1025,14647012050793696116740),(1026,14794586003383372529668),(1027,14794631044877875544068),(1028,15089787958356128956422),(1031,3252489),(1032,391847256133115929),(1033,463918595878494230),(1034,14610163604140780027908),(1035,14794640053176776130566),(1036,14942204997467551956996),(1037,122103647846613067556470802),(1038,14351918195407746891782),(1039,140210792108072183817460617516317384163332),(1040,7584178212),(1041,3186983),(1042,3186987),(1043,235235811468354868127023104006),(1044,2367765),(1045,3252501),(1047,3252503),(1049,3186971),(1050,3219739),(1056,3219749),(1057,3252517),(1059,3219755),(1061,3252519),(1063,3350823),(1064,3219787),(1065,3219805),(1066,17614096474918247351157474233877225490),(1070,3285297),(1072,3318091),(1073,106663500726277),(1074,7248601156),(1075,2711877),(1076,3219781),(1077,3252549),(1079,3187015),(1080,3252551),(1081,60480052453449),(1082,981891382267494490),(1083,873800593164091450),(1088,1085497268340482223),(1090,1035934577795940454),(1091,21104030009141026933412737755388100612),(1093,3187039),(1095,927837191354384408),(1096,10201006085),(1098,3187055),(1100,873797294629208116),(1103,900826588974825544),(1104,1053948976305422442),(1105,1144020968852832382),(1106,1116999371088609400),(1107,30789882716180),(1108,16107577515),(1109,77077913376038258524807326),(1110,7158066364011812626543),(1111,123158322757778),(1112,76171181910645516604006524),(1113,47834259382294),(1115,1135013769598091388),(1117,101553901260615070033190937),(1118,508946892819038233),(1119,72846304040963891955007624),(1121,873798394140835894),(1123,1085498367583641769),(1125,959373384130642044),(1127,117658147291287),(1129,116561252991122),(1131,1148547113099509926),(1133,14462675240287337824262),(1135,544968543952085028),(1137,1062978720179380399),(1139,963876983758012502),(1141,88255569576313871021703172),(1143,69826371084375),(1144,2555858464789129534723152861593606),(1145,59380540481577),(1146,56628808704041),(1148,130857655943341),(1150,508939747201572905),(1152,3959857193),(1154,9408924974309382127772),(1156,9298240007917838893258),(1158,1071983717927633042),(1160,1071986469458288813),(1162,65289853509026811628535944),(1164,69825297080375),(1166,131957099831405),(1168,7248633924),(1170,123709890977964),(1172,102266796236894),(1174,1062978717293699247),(1176,126452226678852),(1178,1117005968963780728),(1179,7248076835),(1181,252231819259592726),(1183,91882494631631095138156576),(1185,927841590474686518),(1187,563012082740928553),(1189,32439351566358),(1191,855785096552456355),(1193,3209985700644520247315),(1195,981897980142665818),(1197,1071986469458370723),(1199,562980743304069140),(1201,69822679785510),(1203,968374537346662553),(1205,1148520721666203814),(1207,32989040255012),(1209,828762947891224686),(1210,92369178271801),(1212,819738703185780789),(1327,100067638714425),(1328,100066833408057),(1329,8080606259921722556562),(1330,14462598659850004201478),(1331,1582191371073917402547305542893572),(1332,2089281327771555914135819929124868),(1333,986402131136774339),(1334,9445782428162291474592),(1335,127008090284233),(1336,8389492789),(1337,8389533749),(1338,69826370822199),(1339,129207382008015),(1340,11073847394),(1341,4787228079226556281432398798028962),(1342,1062978719374139562),(1343,10201563160),(1344,14499483139698522718212),(1345,1582216129875072045039775274549252),(1346,93469629767717),(1347,1085498917607686291),(1348,1071985916615409820),(1349,139103053766828),(1350,3800308533151081578537),(1351,3210012722792375926809),(1352,563012083009773609),(1353,120960977428627),(1354,140203705983135),(1355,2089303614319446410256819423412228),(1356,140204713058511),(1357,674379611239252326195127896323309872883532788862877466640),(1358,140204444623086),(1359,131404995747998),(1360,8389484597),(1361,68726859587658),(1362,1121523314097201315),(1363,62129789820970),(1364,1071985917487964323),(1365,1148549312122773662),(1366,8523726907),(1367,7248601124),(1368,247727119315271700),(1369,562982392772861988),(1370,5302198277),(1371,56630956449871),(1372,1040449724912836774),(1373,463924643528065103),(1374,30789882757125),(1375,6912770084),(1376,843781),(1377,495452590436900937),(1378,69826572509246),(1379,824258248953872534),(1380,279255616047169578),(1381,123709756711066),(1382,129207314702490),(1383,123709488275606),(1384,1040432681274646678),(1385,127008023011478),(1386,1153061708514517182),(1387,8389361723),(1388,69826572378191),(1389,69824827506767),(1390,68727060881444),(1391,8523472958),(1392,1040450275608436886),(1393,139104396091548),(1394,8523489359),(1395,8523595831),(1396,113262516822174),(1397,1040432131384615062),(1398,1085498367583903945),(1399,140754603008207),(1400,1148521271623344282),(1401,1071984270166646953),(1402,69826572509222),(1403,6912786470),(1404,9298194958725076189222),(1405,7382818886),(1406,69826572509254),(1407,1884165),(1408,69825901346895),(1409,8389533788),(1410,118761684787223),(1411,140204444623083),(1412,120410080764051),(1413,101167350997015),(1414,562984042241630234),(1415,68727060521013),(1416,8389533755),(1417,495452590436966473),(1418,495454789795766345),(1419,130857454854183),(1420,8523726903),(1421,128651249950725),(1422,8523287544602980450359),(1423,1085495069049020623),(1424,972895730905194646),(1425,8301994198856041676852),(1426,968391031162069145),(1427,1071984270166843593),(1428,9445818456958035034265),(1429,2693476858882863341588),(1430,77380144830941916288123055),(1431,121510263562434),(1432,1085495069048692899),(1433,70126220762173494508462216),(1434,3187019),(1435,2576143350272859703850055873200134),(1436,68727060914268),(1437,8389361717),(1438,8389484636),(1439,463922444504809545),(1440,129207382008003),(1441,14765744203),(1442,113261375971486),(1443,68727060938832),(1444,14315015698961427202052),(1445,1040435979809530006),(1446,1071983718397690025),(1447,140204712927422),(1448,140204713058494),(1449,15905644580),(1450,66524413337636),(1451,140754602647735),(1452,14430027799),(1453,32439284441120),(1454,265743167897444377),(1455,91816603738210),(1456,69826169856055),(1457,817073675336435017756311044138),(1458,279253966913970198),(1459,3209985700644520247321),(1460,30789345779744),(1461,4169450608248899780682),(1462,279253966779727917),(1463,34088618926117),(1464,29139004497942),(1465,1053968771675299908),(1466,7584178244),(1467,53881573171255),(1468,8389484604),(1469,463924642386993193),(1470,68726658138172),(1471,59380205199433),(1472,69826169856038),(1473,9150409311109021220904),(1474,69826169856070),(1475,8634062628077853753498),(1476,8634067138824441004226),(1477,9298212954429740515436),(1478,1044962120432017571),(1479,1071983718196240547),(1480,17181958255),(1481,12818833502),(1482,139102919499978),(1483,69826572542046),(1484,131404995027042),(1485,62129789829161),(1486,24483441382610166218039332),(1487,68725651234869),(1488,544964695325745172),(1489,7969930299079092404295),(1490,508937546970218504),(1491,1148554810351902895),(1492,270246767524913172),(1493,14832083004),(1494,34088820318234),(1495,60480052191267),(1496,270246767524986921),(1497,8634062628077853401235),(1498,495452590436704297),(1499,15905603652),(1500,127008090284227),(1501,53880633597993),(1502,59380540547113),(1503,56630352207925),(1504,1071983718733037726),(1505,60480321019974),(1506,62129588461638),(1507,8781695141206379839646),(1508,76773431130069503052750951),(1509,1035941175671111782),(1510,16040058942),(1511,8560262141533687939208),(1512,1071984270166532259),(1513,14428987415),(1514,140204713058535),(1515,9372081028507380990020),(1516,140203907702974),(1517,8634062628077853696147),(1518,69826169856094),(1519,16040058935),(1520,127008023158985),(1521,14832083052),(1522,572019281995948105),(1523,5111761500859913489560200610463812),(1524,14832083003),(1525,62129655382057),(1526,1148520721598955670),(1527,270248416993779748),(1528,1582161660512826952449269436645382),(1529,9408974521053518610656),(1530,128656686538949),(1531,53881573171253),(1532,15705358435),(1533,118210789105823),(1534,140754602614943),(1535,102266796671027),(1536,1153061708514156719),(1537,76169189644240363620548646),(1538,32439351566374),(1539,1053944575775555645),(1540,423386199232225359),(1541,596758434119163686108693807280),(1542,69824827342879),(1543,69824827285535),(1544,463922444504735766),(1545,1040435979809480854),(1546,571990141984759834),(1547,1040435979876753577),(1548,11953976590309819449348),(1549,7382818854),(1550,121510733365405),(1551,119860995219539),(1552,131955623436397),(1553,1058459725174702275),(1554,9150670558378034102452),(1555,1040435979876753583),(1556,12684599404),(1557,94015828377707),(1558,1058450378654703779),(1559,17114316911),(1560,140203505017022),(1561,9187383865151929393302),(1562,70729171056983362311127202),(1563,855787295844130979),(1564,1144042956669296749),(1565,116560313409685),(1566,128657088454765),(1567,9298167940976408617116),(1568,14429634631),(1569,7932991695211343527974),(1570,68727060914236),(1571,69825095983174),(1572,3431364644477501587485),(1573,4611938249146934468633),(1574,499930348655099951),(1575,68725651185693),(1576,1067481766225600674),(1577,1071986469458534605),(1578,562980743303954461),(1579,1139539911093215405),(1580,132507057873052),(1581,117661971996755),(1582,954863187835805735),(1583,981901275522916439),(1584,65289410679062857581273236),(1585,123709488177350),(1586,100065961246871),(1587,70125667467947571359850649),(1588,1062978720179642575),(1589,1071986469458632911),(1590,1071983719337287846),(1591,1135019818724262044),(1592,9298167940976408502452),(1593,8523595835),(1594,972895730032459922),(1595,508965588677877833),(1596,1085498367583789254),(1597,1085498367852232860),(1598,8892402629444485013660),(1599,1071983718196175011),(1600,1053942376886493278),(1601,1053942376752324662),(1602,8633950013894020800572),(1603,270248416926646298),(1604,70729023113665776215015450),(1605,1071985916682657955),(1606,562982392772878384),(1607,279255616248537126),(1608,819754099503210553),(1609,98967321780281),(1610,127961291594075644193300841144209903845382),(1611,15436775523),(1612,1237808428613900994150928904167164654137769990),(1613,58830784667689),(1614,1148549309102055482),(1615,1144016572148334655),(1616,3468397758508429402131),(1617,120410818838682),(1618,968387181260513431),(1619,1024045),(1620,7181320242),(1621,21103076649220553042591711637287256068),(1622,172881887604689214683500412041150859362308),(1623,58830784970802),(1624,571989592027619350),(1625,62129789599785),(1626,15121652085187000624538223610226065412),(1627,572015983460802601),(1628,29140413947945),(1629,968378385838825625),(1630,544997681480040489),(1631,2089281327771039405301756061679620),(1632,53882177216562),(1633,118761685704857),(1634,569483248557709473859642834972),(1635,8855491096657825472564),(1636,69825297080351),(1637,2515296122368746694291070814126084),(1638,14647124667723489001476),(1639,15034130556),(1640,1085496718383702214),(1641,59378191736873),(1642,544968544220520489),(1643,495454789460140074),(1644,60480320806954),(1645,851282594758877330),(1646,2693476862731758125081),(1647,102266125508775),(1648,1071986469458256035),(1649,128657222557782),(1650,589330793994095836804391616658),(1651,851265545885409330),(1652,1252047979033092119),(1653,30789882683409),(1654,69823399079013472785457310),(1655,13355565159),(1656,14497275927),(1657,178125917454405),(1658,14462675234789779685392),(1659,1053965466630742119),(1660,123157383282747),(1661,2072800),(1662,12819267636),(1663,9372026982009962094644),(1664,128654940856372),(1665,69825901289551),(1666,61028734484559),(1667,9445854489053589078169),(1668,10441199443482421362692),(1669,117270416679571600038821892),(1670,51682885197843),(1671,9150639029325103300719),(1672,7600842277073078861864),(1673,28110846062271158846357508),(1674,14499546182396724600850),(1675,283757564930498568),(1676,3800313036750172004360),(1677,1270064574820999191),(1678,1080990368634232943),(1679,927840490963058740),(1680,1008921229322182856),(1681,51682885541955),(1682,8389091373),(1683,68726389317673),(1684,132506654728361),(1685,130857723322411),(1686,9740241199025705254936),(1687,5050864751123136243077158024700050),(1688,1058466873409495212),(1689,418867204697006109),(1690,12027736550504854511635),(1691,76171477256712379035877500),(1692,98966449619093),(1693,855785096552505507),(1694,30789882683399),(1695,1071983718196240559),(1696,193132549993065123368197554182),(1697,6693457640906494178224127781388314),(1698,37783396483962196598063108),(1699,1053954476615459010),(1700,128106796474565),(1701,136904701567177),(1702,563012083210625065),(1703,2292105426830165765949484571869188),(1704,1080966173539385397),(1705,51682885574723),(1706,563016477834649641),(1707,267419532111523724274539134980),(1708,13624737989),(1709,60480052076579),(1710,499930348118155272),(1711,8389533741),(1712,314474553079723567647203311620),(1713,11990725945674023698436),(1714,495452590168531014),(1715,127008694264009),(1716,200569863221943472370722406404),(1717,213310087823369),(1718,69826572542014),(1719,5839142919),(1720,314474552267922711566639742980),(1721,7584202769),(1722,62129588052009),(1723,117661368910023),(1724,508940846780317743),(1725,140200551809076),(1726,69826572410959),(1727,16712073328),(1728,76776087785508279439130748),(1729,1342130966160039973),(1730,10182859463005369966610),(1731,737844302235972945069583220773),(1732,69826371084367),(1733,1085496718383702182),(1734,69825901322319),(1735,927837191354376338),(1736,70125667436420724566597785),(1737,270246767524782099),(1738,252231819058339862),(1739,64382716206256697879199880),(1740,62129789821002),(1741,2089303612203088261587729672962052),(1742,17115392637104586048578121610167451652),(1743,1927017100693637863179502787624964),(1744,123709488275654),(1745,5503361059),(1746,1008919579249197214),(1747,508940846780293161),(1748,1148521271623344298),(1749,445889352217042980),(1750,486421748863377444),(1751,37782916724511538575179780),(1752,963140926683791400864667795462),(1753,572004985123258393),(1754,104466155413658),(1755,9371630605862884007959),(1756,574473699433001613256558190728),(1757,72846340934460285912662152),(1758,990912328102273181),(1759,9408915955558946545750),(1760,75264524574546076341141640),(1761,138554371817629),(1762,540385514489069980027044382911599489368068),(1763,118761685704863),(1764,1153061703145193624),(1765,860289795624386715),(1766,8855310942778535420013),(1767,69825095983159),(1768,508937546970218532),(1769,1751954682080706564),(1770,59380205002793),(1771,1085496718316462281),(1772,53882177380402),(1773,571987942693027878),(1774,1067481768373346498),(1775,571987942693027887),(1776,30789882757165),(1777,68726724976693),(1778,8389492795),(1779,4169450580208131653679),(1780,213307940339721),(1781,140204713033953),(1782,34088618950685),(1783,12175256455500821782597),(1784,139101241360530),(1785,102265051635863),(1786,572013783632502857),(1787,4685725226541284319257),(1788,698225990808482368784529850389),(1789,68726725124165),(1790,68724644552745),(1791,69823149367319),(1792,1071983718800384166),(1793,117572721930475793989894150),(1794,14832607357),(1795,71939609554645283163668642),(1796,69826572541994),(1797,1148557009174143166),(1798,9298032800547564388405),(1799,1513279301301706828),(1800,314463973982547148126529126406),(1801,995399983804268701),(1802,1076419691750899786),(1803,140203907727585),(1804,47832447229983),(1805,623994323835438658393579176004),(1806,77682376290325531360313508),(1807,77379554463015679629393973),(1808,1148547110146531482),(1809,1144045709810909342),(1810,123709488029849),(1811,8523323606392395554974),(1812,495452590437032015),(1813,1058450378587496602),(1814,1148550411634155686),(1815,77682892884760977926349024),(1816,8781695141206178521257),(1817,1148521271623278762),(1818,140754603090155),(1819,140203907703009),(1820,106664775925906),(1821,1153045214430625825),(1822,1148550412104376510),(1823,69825095983166),(1824,8855491124149307170868),(1825,32989107314727),(1826,270246767524896803),(1827,131405465313438),(1828,140203705983159),(1829,140203907686590),(1830,131954214576300),(1831,8523096095),(1832,140203504820414),(1833,1085497268340744399),(1834,34088551882790),(1835,69825095983126),(1836,490946789235949621),(1837,97310940299320),(1838,117570471166459235906142212),(1839,4899495972),(1840,8892402629997261094961),(1841,8892402629997260054577),(1842,69826169856062),(1843,8117553783015782711442),(1844,4611938249145994944537),(1845,968378385771577503),(1846,69825095778335),(1847,68725584134173),(1848,8389353501),(1849,1148522365497131078),(1850,1117009817992757400),(1851,30789345812518),(1852,104465886920727),(1853,1040442028197167250),(1854,884741),(1855,118479416074478498493890566),(1856,68726054035529),(1857,1071984270166581417),(1858,140204444598497),(1859,9445818456959310536905),(1860,53881573171235),(1861,130306960498860),(1862,59928887050277),(1863,140203236188335),(1864,140203504656559),(1865,8560329686730864517286),(1866,112162871140533),(1867,1144050657008746559),(1868,140204444491991),(1869,837769594638147638),(1870,1071986469458469059),(1871,70124745022643199228035208),(1872,306275564543836180),(1873,1135006069392105524),(1874,1135020367473262716),(1875,534854781291855223646099546248),(1876,990910679573102613),(1877,53881573138485),(1878,38387416644909388329082962),(1879,68726725238861),(1880,8389484580),(1881,986391685037899923),(1882,1049443179064270998),(1883,59927544922157),(1884,2576130967244730079436896624230404),(1885,140204444491966),(1886,1134999473396080693),(1887,562984042040262701),(1888,16913473660),(1889,860274950338150547),(1890,8523669551),(1891,2039932),(1892,572004985123282969),(1893,1153045213624926301),(1894,1135039063197196380),(1895,544969643463589910),(1896,118761685901513),(1897,423386199232077855),(1898,572008835561701407),(1899,8855513644349823500479),(1900,1053925883809447993),(1901,28110846062271158376595460),(1902,1153061708111470767),(1903,140754603040975),(1904,76170997456719427486965909),(1905,1071985916682657967),(1906,855785096552505513),(1907,1135030266098254021),(1908,131956429430987),(1909,855787295844196515),(1910,2040032),(1911,113261375897751),(1912,120960977461407),(1913,140754602746007),(1914,140203236245679),(1915,1080966173539803194),(1916,1080962875004919860),(1917,1135027515372822675),(1918,4706088545755149215797724833194180),(1919,986399381552087186),(1920,837761893560393765),(1921,72544035516920154888839226),(1922,1053963822665654466),(1923,1135009372893577279),(1924,8855491096657825333300),(1925,1040427732599865507),(1926,837768495261007924),(1927,172882053737965714429857608114666477846534),(1928,1053941277240557620),(1929,963877533245440151),(1930,7896107292886314451095),(1931,76776087758510873212682364),(1932,120404912750699),(1933,1541606744826354489052078899593220),(1934,968378385771577491),(1935,2039860),(1936,1071984270166646959),(1937,136904298913990),(1938,986406526565646483),(1939,70126220762172394527023240),(1940,837768495261138996),(1941,837768495260753972),(1942,97318457401512),(1943,8855247873140889280564),(1944,11208081511),(1945,1121524415421186256),(1946,123159329726664),(1947,633898146676459638312316526792),(1948,968380583385489559),(1949,8707709976289488437291),(1950,140754603090127),(1951,10323059660070949794707048869685761505111411048452),(1952,62127574949958),(1953,8634112153374935605300),(1954,563009331210420253),(1955,563012079989489709),(1956,977399330129739828),(1957,72846562344937562891083951),(1958,986391685037899933),(1959,120960977199261),(1960,123709756268701),(1961,8670983144969795371167),(1962,7637866384454172639403),(1963,119860459299015),(1964,1148550411902861468),(1965,927843789497942074),(1966,71335294313373298058428578),(1967,140200350539951),(1968,121508518387863),(1969,986406529451737274),(1970,8818530073762952954042),(1971,1139541563380416668),(1972,37783101092860988099788804),(1973,1067454278904684692),(1974,77380107905920325006196896),(1975,31132422651478839040196630),(1976,1144046258962169919),(1977,140203907621054),(1978,32988905807891),(1979,631417430156646070257620312247),(1980,121510733455532),(1981,8781695141206715383966),(1982,1085494517682479270),(1983,65798996816653308357803874409194323972),(1984,8670956115124821655739),(1985,76775312801574203954585758),(1986,963870384338944063),(1987,139101912670395),(1988,8892380105951005048992),(1989,170156637581812646928428209682656945815556),(1990,100065759666233),(1991,72846562344937562890952873),(1992,1148549312122437783),(1993,963885232645791938),(1994,8781695141206379913374),(1995,4464440851152175808532),(1996,9408924976504311570578),(1997,9408974521053518495934),(1998,563012083211132976),(1999,963883581633183830),(2000,103914654646424),(2001,1148544913002586278),(2002,8523364145386782736542),(2003,1040435979809628329),(2004,8818584116956870533279),(2005,1541591888941272553707278082113540),(2006,77380144857964063808143528),(2007,1085498917339250839),(2008,1076489519061254295),(2009,118210789040275),(2010,279253966242783240),(2011,1144027566728003710),(2012,9445818463005819003055),(2013,1071983719337189542),(2014,8892371083904719020190),(2015,8818588629354134683806),(2016,534850550088384564190698979476),(2017,562984042040303648),(2018,1148536114761744543),(2019,9408915964910835785879),(2020,1040449724778561682),(2021,1071986469458632899),(2022,7010591510957521100953),(2023,9408663729243554046105),(2024,122105640121996824505810976),(2025,118211795869897),(2026,76171477301774763857182840),(2027,9445881507353757933721),(2028,563012083211132969),(2029,140203705950367),(2030,614076899398386931573699428514),(2031,1040450275608215705),(2032,589330793994154389098380648603),(2033,117659959255191),(2034,102815747006615),(2035,8080592741425252483229),(2036,8892402629446632571036),(2037,140209296483178105209543627164724060356612),(2038,28110846084789156983209988),(2039,510083890583760593311727296565),(2040,8634112153374801035316),(2041,8634112153377687183428),(2042,9298167921732807360636),(2043,1135039063197188164),(2044,1135039063198007349),(2045,1153061707105132751),(2046,14697603147),(2047,279253966913970214),(2048,9298239945237085347910),(2049,9298240005711365726278),(2050,3209985700644721573913),(2051,1135035757280239652),(2052,9298240005715124355196),(2053,1035951066980302886),(2054,9408924968811891458256),(2055,102265185853589),(2056,60480321019942),(2057,534854176828936405283429826696),(2058,72544183289049822015160372),(2059,8855274894738653503546),(2060,8634112170970813104255),(2061,1135039063198056516),(2062,139651869827258),(2063,129758144225455),(2064,138554573144173),(2065,1148531167496462499),(2066,21103583714416332946942206356913963012),(2067,76171182126845789596090492),(2068,7969961814379403165854),(2069,128107333345477),(2070,1135009372759720060),(2071,9372081032906099441784),(2072,131957099831356),(2074,136351656124469),(2075,74962034712087604405026876),(2076,72543150109230114912059504),(2077,616566079247609626062098907298),(2078,584364524697841972512619298978),(2079,594266231623147861246057267220),(2080,9298212981914779746415),(2081,8781713157804248031390),(2082,8633913994991197061226),(2083,64684541936385620895318171),(2084,68010010412641923806544030),(2085,837768498012176421),(2086,1008908583193346085),(2087,128657893859437),(2088,345768760504167616228319753175389152280752),(2089,932350138709885086),(2090,8855491124151589699784),(2091,8855491099960051474524),(2092,8855473085557985108026),(2093,76775645036653653402173598),(2094,1121514518004285595),(2095,76171182108811596387205188),(2096,8670960626969712246931),(2097,123159128162462),(2098,138553498370140),(2099,9298194943330705801340),(2100,1071983718196240553),(2101,873803341943267476),(2102,71939609590682877617750162),(2103,116560313516069),(2104,990912327632511148),(2105,140754602680495),(2106,1144042963649331262),(2107,579425458335611392959630000184),(2108,9372026969915737407656),(2109,4464575970687882510377),(2110,113262516879511),(2111,986399381887869099),(2112,5152326321881675633140641840980141),(2113,8634116666873188016290),(2114,76167935004414232421130293),(2115,76170222661939284124074046),(2116,9445881502405955674270),(2117,579425458335557315676288254005),(2118,1053968769125179486),(2119,1135039063198007388),(2120,1157548814125162694),(2121,72544183262032073816973404),(2122,8855491119204122927196),(2123,9298212981918336876612),(2124,64685132263725575039074459),(2125,1013431426891686082),(2126,7600896323567142273179),(2127,116560446873659),(2128,1135006073419169829),(2129,1053944575909773375),(2130,69826169856059),(2131,1135009369202589759),(2132,986401579770011795),(2133,9445782428162291474629),(2134,441404996123508759),(2135,788223404620939427),(2136,128657893859388),(2137,589330793994158900945016602783),(2138,954863185084014651),(2139,8486340042404406001722),(2140,62266395108709436738035753),(2141,8744815148463807750298),(2142,120960977182867),(2143,4611951759945816686618),(2144,837769594772381754),(2145,131407344656581),(2146,88521156288664),(2147,9408893440865653530814),(2148,986392784549527711),(2149,123157785583724),(2150,1080963973643755579),(2151,1053942376886517823),(2152,4543787174429062056369364139147400),(2153,1080966177230921786),(2154,9408902456310238666908),(2155,8855473085561541992550),(2156,76171182108807199548358694),(2157,986394981894971547),(2158,1071986469458272429),(2159,1148547663123570861),(2160,779216205366214819),(2161,2843669000842955968154902019452973492647215259),(2162,66195846798365096429199515),(2163,98959805005829),(2164,72544183289049822015176758),(2165,5172598827662191161713734290989203),(2166,2271823016320594566124354790293510),(2167,3083156543805996097342641612881936),(2168,1144013269855313977),(2169,40047780603589299160594266091798675615),(2170,123157785600110),(2171,7600900832114974679198),(2172,118210788843675),(2173,1035930177400258623),(2174,106663500800151),(2175,8855274923878597517424),(2176,8389238844),(2177,418867754452779037),(2178,623994323983120708371173818460),(2179,927842140230459543),(2180,102266662002749),(2181,837768495126773818),(2182,102266662002780),(2183,1035926881616838715),(2184,1058450378587398298),(2185,55012766376997380338499636),(2186,68727060914229),(2187,8486403093895949672520),(2188,1035927978377003071),(2189,954863184681312297),(2190,76775645036653652596768914),(2191,1053944575775580218),(2192,138554169589859),(2193,1053941280126369860),(2194,104466155388989),(2195,9297915686064317382764),(2196,427872753006354440),(2197,1135030263883399260),(2198,1135035763991724124),(2199,1053958873118212209),(2200,562984042241630250),(2201,71335293898969006360453170),(2202,72544183126891644503171164),(2203,8670956116773820416146),(2204,9408924974860211888323),(2205,9408852909018494582974),(2206,138552693702748),(2207,138552692932668),(2208,1144016572147818555),(2209,1116991672023973949),(2210,60480052314179),(2211,914291204744372322),(2212,116560715833454),(2213,1035926878731198566),(2214,72846377827950083404538054),(2215,986358145771987047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2441550,get4 s2441550 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2441550 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33d4219886908a1 0x12be3e486630f96 0x2a6a819c5f31d0d 0x33ac1fb8dd503f6) (w 0x265c39e82d10a56 0x1aa436382ca9537 0xc7c00484d10d42 0x170454d89b0863f)) (q (w 0x1f245c28c9317f2 0x1e2c5c08e650e0e 0x168431746a984c6 0x62c0ea4a9b8ab6) (w 0x454e2db9151836e 0x1aa48aac78b1415 0x1e2c50646a984c6 0xc7a131c2630d52))) (q (q (w 0x429a18fc851108e 0xe661cb839916f2 0x14ac2c0843d08e1 0x18c13d8cd8887b) (w 0x10f43c18399063e 0x33d43fd884710e2 0xc7e0da852b0076 0x170418f8f1912d9)) (q (w 0x86410b87c90642 0x2e143838c1b0426 0x2fe4247878d1cca 0x14040c48d9e863f) (w 0x2e147628e65054a 0x3ac44988b3d16f2 0x24e445a89a70733 0x10f40f387828d53)))) (q (q (q (w 0x1fec42688710442 0x14ac1ff81b5010a 0x306c5c28e6516c2 0x1e34354443d8e0e) (w 0x1a54383831f0f92 0x149c6f7431f84c6 0x1c3c1e2827a8d53 0x21e43548aa30d4e)) (q (w 0x62440c806510ae 0x2de415281f30a02 0x25747588931167a 0x17720f9c6c311b2) (w 0x1e345234cd982ce 0x2fe42e081f322af 0x3ae60c48eb883e7 0x2cf45bc81f90a02))) (q (q (w 0x247c4ae8eb11262 0x267c0f9915711b2 0xd020f9c263063e 0xc7e10c8667160a) (w 0x7cc131878f1419 0x11245db825683e7 0x2c1617a8ebe84c7 0x17725dbc4e10a35)) (q (w 0x18bc0ca85b7218a 0x1fb42ad87c314da 0x34c275fc6dd0bee 0xdbc67550c59516) (w 0x199a8acc93d22af 0x440a8adc03d0076 0xf6455f913f048a 0x349c5608d9f08a2))))) (q (q (q (q (w 0x37ec4324d9f929a 0x91c6cf4dfb8dae 0x21a42368451157e 0x198c2958cf5104e) (w 0x456c3e381b51836 0x30b2123c94d0c76 0x43c0208d8f081a 0x164c23d847713be)) (q (w 0x10ac2c883bd078a 0xc7c0d08e4f1392 0x17042bf85a1104e 0xc7e56f894d22b6) (w 0x3761ec80dd0f59 0x28143128a651502 0x2b7c4a6915b063e 0x123c2e0824706ea))) (q (q (w 0x3b146938ac10c76 0x2d0401f42479bf6 0xed4143816f124a 0x25141de83b3185a) (w 0x27c1f783f7085e 0x17d428d431f8142 0x10b2434c6df09c2 0xc7e050809f063e)) (q (w 0x3e026c7c5050ca1 0x1c4c60d4d9f9d2a 0x91c509513f842e 0x34c2123c69503e6) (w 0x28228aec7a90bca 0x21a2123c997048e 0x282a8afc6df01ca 0x315c5454247848e)))) (q (q (q (w 0x91c75f8a08a2c3 0x234a123c1f30d2a 0x36d4143816f14fa 0x5d462c807719c2) (w 0xfbc2008a651502 0x1f2458087cd0de6 0x284c4ef8dfb1a4e 0x456c560855b22be)) (q (w 0xc7c639913f0c76 0xdd40f98695048e 0xc1a18fc9971412 0x1ddc35982d9056a) (w 0x3e0462b83e4a2c7 0x13842ab851a87cb 0x155c300851aa2cb 0xf928b3c6dd09c2))) (q (q (w 0x31cc4ef87cd07de 0x17662ec83b887cb 0x198a1f2d16707c9 0x3941f251678a3e) (w 0x5468843e58dba 0x1a541f2831e9a23 0x91e505824703e6 0x410c2be80d50089)) (q (w 0x6dc072914d03aa 0x2d043b087570316 0x2b2c7438f8914ee 0x1ad218fc5ad0be6) (w 0xf967bc82870bb2 0x2a4c6988ce1115d 0xf9674a83e51682 0x17667bc82870d65)))))) (q (q (q (q (q (w 0x338444c82a3116d 0x17645a08a931a62 0xc7c3e586f307ca 0xf9634a81f3048e) (w 0x12bc55f81fb136d 0x3e0474a8a3d1bf6 0x123c1f283ef0f8e 0x1a540f98247063e)) (q (w 0x44fc31d915b1582 0xfbc7c043e586ea 0x456421684af9d2a 0x7cc1f2809f0142) (w 0x28421643e586ea 0xa8c4d645d9813e 0x17643c78cf91fea 0xdd431d915b1582))) (q (q (w 0x3fd43e390f49feb 0x7cc123831f07ca 0x91c18f899d0d2a 0x41321f2c69503e6) (w 0x3de46988aaf0f1e 0xc7c1f286bb0dc2 0xf9634a81f3048e 0x155c22b85fb0a35)) (q (w 0x28d27fac6df09c2 0x91c7fa83e5063e 0x1a521f2c69503e6 0xa1c892504d863e) (w 0x44962f28f790f5a 0xfbc6cf8c7313c9 0x61c197514d8f9a 0x1eb48b5c1fb22d3)))) (q (q (q (w 0x349c54083d9136e 0x10045328a3d1bf6 0x2b048ac915b0f9a 0x324c3e487110e26) (w 0x45364ce863b229a 0x91c7fa83e5209a 0x458a8acc69503e6 0x3e04064857d0966)) (q (w 0x1fcc89283d5065e 0x1f2437987cd07de 0x26e44f381fb06de 0x267c523878f19f2) (w 0x3fd4072904d22b2 0xf9434a81f3048e 0x42dc432910e99f3 0x1ab43c784491e9a))) (q (q (w 0x64c0ca85e10afa 0x1aec2d686390316 0x291c53889b88c73 0x3de431c878f229a) (w 0x1b843b0876318b2 0x3fd41f28cf90d76 0x1e2c34a81f3048e 0x3de469841f3848e)) (q (w 0x103c2068934848f 0x18e663989ec87cb 0x198a67cc1f31421 0x33e2826c71108de) (w 0x25bc4eb50b78f1e 0x1c7c83f86b4a21f 0x103c206893509ce 0x322c7e588a4a0ff))))) (q (q (q (q (w 0x5b46da8ca29f97 0x1c7c3908935224b 0x3f2e83f8efb1f96 0x450c480910f13da) (w 0x26fc0fd8cf914b2 0x33e60f990b7134a 0x2964522914f1499 0x33e60f98cf920ff)) (q (w 0x33e434a8ebf1475 0x5b40ea4ebf83e6 0x18bc0ca85b70bba 0x1fb42ad86350f86) (w 0x33e434a8a3b0bee 0x42945264cf983e6 0x33e4852c9ed148a 0x34c267cc1f31d7e))) (q (q (w 0x42de51d8ebf924a 0x41fc0f98cf90dc2 0x37944f6507f83e6 0x453635d8de4a21f) (w 0x41fc4f68a5919f2 0x3364852507f83e6 0x2a2c57186dd03e6 0x7ce83f8cf90dd2)) (q (w 0xc141438205057d 0x15644344cd987be 0x33e666c8ebe90d3 0x17945098b3b1361) (w 0x42964408016a0ff 0x33840f786f31e61 0x2a4c469914f8402 0x3afc1438a7d20fe)))) (q (q (q (w 0x33e650581f319f2 0x28d4143914f115d 0x41fe2888b411526 0x36927f3cfe700ed) (w 0x138435b515982da 0x41428b6cfe722c7 0x414627386af0aba 0x41448b7c1670bc5)) (q (w 0x1c7c8ac505180ee 0x138428985e30eee 0x7cc346907f20a2 0x45b41468cf90fe6) (w 0x41460f98cf920fe 0x1dc74a819b0665 0x45640398fe8a2b3 0x41443ad826104ce))) (q (q (w 0x9860f98cf920fe 0x13a4729888107d5 0x99c1308d3084cf 0x9860f98cf920fe) (w 0x41460b3819d0771 0x414682891630c2d 0x3b0e77d8ec30029 0x139c7618e0d1131)) (q (w 0x66c0b385e50bc6 0x178c0b788ae9c1b 0xa34706861709c2 0x34c41339051051e) (w 0x7cc67c907f04c2 0x2c4c295882684c3 0x1f1c0da83ff0cc6 0x2cec36b8d1301ba))))))) (q (q (q (q (q (q (w 0x33e631d8a7106da 0x226444f803f116e 0x4294442803510c6 0x34c40b6829719b2) (w 0x17cc5658a771526 0x3836133868d0b82 0x103c06a82410751 0x1ddc7dc8a871d86)) (q (w 0xae427387f30aba 0x5bc77d8eb30bc6 0xa1c03a8267115e 0x453c1238cd9060a) (w 0x4292828c247050e 0x176c442816d09ce 0x2cec2f28a930bba 0x33648288a471372))) (q (q (w 0x1a341308e0d048e 0x4572130c26703e6 0x1b841238a130d76 0x394c84e426184c2) (w 0x98489e4e0d82d6 0x31d40828592a0a3 0x42962f2910ca0ff 0x4372828c5e520a1)) (q (w 0x29dc0b58015150e 0x43ea8a7c5dd227b 0x1bcc10787cb1836 0x234c1428ce121c2) (w 0xafa8aecb41229e 0x399a8b1c201050a 0x45740f9516d811a 0x2ab2828d05104c2)))) (q (q (q (w 0x41828aecce10de6 0x43cc0b88a8721ba 0x1d42f98acb1682 0x2e7c4db4a8780e2) (w 0x2a1c2f2878f13ca 0x458a8b8c26120a2 0xc14038916d07d2 0x17743c7913d1682)) (q (w 0x98482881f322e2 0x111c5cc8c7aa27b 0x44f451e4b9989d2 0x41461309051150e) (w 0x16f289ec7212085 0x7c7ae516d83a6 0x44f689e80169ebb 0x234c7a791719ca6))) (q (q (w 0x21a44928077217a 0x2d227a7cf5d01ca 0x3d3c504517387b6 0x2c4a7a7c26120a2) (w 0x184c35988e70de6 0x227c04790e50c76 0x5840b29171110a 0x176c27084e700ee)) (q (w 0x45d67ae8f791946 0x9840f9868d1e9e 0x3d448b84f4fa0a2 0x41460c585dc9ea3) (w 0x28248bbc9250c6a 0x2abc1138a84a2f3 0x432c52388b71d4a 0x62c27386ad0c6a))))) (q (q (q (q (w 0x176c5a0816102ca 0x7cc8bc8f791946 0x1d8c3b086bb04c2 0x9867a78c590dc2) (w 0x2832542c09109d9 0x23241cc4f4f8d86 0xe665058a0d129a 0x284a865d0711141)) (q (w 0x27e21ccc2610732 0x1c344ae891f110e 0x1b0c78c8e7d0e0e 0x248c4b08cf8910f) (w 0x1e3c4dd83db11ba 0x17044438a4113f6 0xf2c4f44cf98d1a 0x33e40f951799376))) (q (q (w 0x194a1ccc39904c2 0x100c16586c70532 0x212c5b181e50442 0x6d43fd884710a2) (w 0xb442958cf508ca 0x33e65c08b851cca 0x291c5278a012082 0x17041cc892f12da)) (q (w 0x2fe40f9868d0486 0x42f4452426184c2 0xe6643480771ea2 0x42dc66cc6e119b1) (w 0x36d27a8c26103e6 0x1d640b686350376 0x229467091710eae 0x99c2f28a931476)))) (q (q (q (w 0x1f2a85bc9bf1676 0x42dc75f50bd85a2 0x1b848bb8c58a16f 0x42dc3b1c7610ec6) (w 0x98452c8f511476 0x453c8ae88a49ea3 0x29644f68be91682 0xe62452c2611ea2)) (q (w 0x22947ae80e5124a 0x1d8c1308f511476 0xea21ccc2611476 0x221c5264087810e) (w 0x1a341308a590732 0x21a4257426183e6 0x18ec50482630f9a 0x21a451a439984c2))) (q (q (w 0xfbc6cf86df01ca 0xe6613083990f9a 0x2772257c55922bd 0x277a3b1c68d18e6) (w 0xe661cc826118e6 0x21a604281831fa1 0x221e59d84011a26 0x22961ed83d506da)) (q (w 0x2b048ad894d1362 0x37ec7628b010f9a 0x18ec12187450b82 0x7cc1cc8a0b1426) (w 0x1bb21ccca1104c2 0x367e2be8f811dc2 0xdc4443c3d5110d 0xfbc6cf85b112fa)))))) (q (q (q (q (q (w 0x1f243e686f30e26 0x90c3a285c11602 0x28044a4890b118a 0x98c1ed85f3135e) (w 0x27e431d84af1bf6 0x27dc34689af1402 0x1a341cc82610f1e 0x9840f9876303e6)) (q (w 0x35646de8c588ec7 0xef449f48c584ae 0x4940918f81194e 0x6c404290ed10be) (w 0x26cc4bb846b1822 0x456c1f78243127a 0x25e444341258c76 0x36d4879909892f3))) (q (q (w 0x344c0ba80771732 0xef43d587ad0d76 0x1d142e089791f02 0x17cc53b84af0486) (w 0x126a4bcd15b07de 0x28c04e895108d6 0x4941ed8978813b 0x2c046fd8ac1013a)) (q (w 0xb5425787450c76 0x2b6a092c7c90f9a 0x344c4438c4b0f02 0xdc459d8a710a0a) (w 0x26e450d898507b6 0x4944ae891f11b2 0xb546cf859b0b62 0x1f243e686f307de)))) (q (q (q (w 0x12bc12187450b82 0x49634685f3118a 0x354c09080231005 0x161c87680bb0ff6) (w 0x11ac60883710802 0x166c2d88a23131a 0x1bcc38983ef1b3e 0x1d143e487cd1602)) (q (w 0x25b449788e90be6 0x2242c848879382 0x166c4bec5db12f3 0x221c5234c4b8be6) (w 0x17cc46284af024a 0x9840f9878f0d1a 0xe62092c7630732 0x22944db48878f1e))) (q (q (w 0x2b048ad8b011bf6 0xb543a285c10c76 0x28d43e487cd12b2 0x221c13081f30486) (w 0x17fc2f04125824a 0x17862748b9902ce 0xfbc6458efb116d 0x17843e487cd0de6)) (q (w 0x494523863b04c6 0x3c32092c39904c2 0x1f243e682d5114a 0x17863c78dfb1602) (w 0x18ec560915b013a 0x429c12187450b82 0x7cc3468c4b21f6 0x9843e687630732))))) (q (q (q (q (w 0x456c2f04763824a 0x43ec853863b1582 0x25643e682430b82 0x9841cc81f30e8a) (w 0x3f2a092c763024a 0x3a5c52c8a710d76 0x9843c789bf0f9a 0x98431c81250732)) (q (w 0x1c1c5064125824a 0x178650583998f92 0x194c31cc2a50f55 0x33dc3e447638db2) (w 0x17846258a351896 0x49413081f30d1a 0x221e5ee89fa8bc3 0x24fa452cbdd1439))) (q (q (w 0x1db41ea88c58306 0xdec42f8a811e86 0xd440428a6506aa 0x83c1f781b113a6) (w 0x2bdc3e68d53152e 0x1d8c04e8ec5170a 0xe46fd8d651582 0x22942358c1101d2)) (q (w 0x2fe412188871602 0x2cf475c8b78910f 0x27e45208e810ec6 0x221c4ae891f11b2) (w 0x4942f08f1717f2 0x1d140f9868d04c2 0x458c75988d2824b 0x43141f18305050e)))) (q (q (q (w 0x4272130c6dd04ce 0x1d643908635036e 0x63c03b82af1512 0x1f0c72982610bba) (w 0x1b742fb87ed095e 0xc3c4d942619412 0x1e2c13042af93c2 0xefc1b6842884c3)) (q (w 0x49413081f2895f 0x17862fb8a3a84c3 0x33e2443cf870f85 0x2296506894d0e0e) (w 0x27ec4a4890b0879 0x2a5c8ad88a4952f 0x1e2c34682430b82 0x4940f9826117f2))) (q (q (w 0x7cc3c5839883e7 0x4948aa812504c2 0x7ce17183b4824b 0x1dda130cf4d02ce) (w 0x3acc451439985b2 0x2296143826719c2 0x1c847db816d0771 0x316445282870e3e)) (q (w 0x3aca452c5f9124a 0x45c47db88a3051a 0x178c0cd8c3e952f 0x70414788a3018e) (w 0x2e660b683b50772 0x328c61fc2870771 0x2c225ccc16d1732 0x2a5c4518b0989ce)))))))) (q (q (q (q (q (q (q (w 0x22941338b9922e2 0x3f9c35685e2914b 0x31640c88b3b1386 0x297445285190dc2) (w 0x30e43d448a58bca 0x22944f84a9794ba 0x29742f28a9715ae 0x59c62c9170914b)) (q (w 0xa3c61683b9037e 0x2a5e5498b411146 0x270c5ccc78f1429 0x297461c8cf994e2) (w 0x18d451f4d9f824a 0x229454b8d9e9b7b 0x49450a48a5824a 0xc7c5439174952f))) (q (q (w 0x1aec61c8a97147e 0x297445289f11bca 0x381452e431f824a 0xeec0dd8dbc914b) (w 0x1acc0b687570eb2 0x2a4c451828f22e2 0xef45bc8a511682 0x3afc51f48a394ba)) (q (w 0x294445288a3057a 0x228e52e83bd16f2 0x228c54b878f07d1 0x28543c58125063e) (w 0x1e2c50a4125824a 0x228e3858f1a863f 0x229650784911425 0x2a1e2fa85550c5d)))) (q (q (q (w 0x2a5e50581251149 0x26e26cfc36d12ed 0x36f65218a4714e6 0x387c4ea83ef2131) (w 0xdb41ea8329061a 0x24b2702c491137a 0x1aec81082690572 0xbfc60d874b041e)) (q (w 0x381452a8ea50dfa 0x1cec0b881391b7a 0x30c0708591036e 0x1e3c56580c90326) (w 0x1504252854f096e 0x29b4543862f0afa 0x2a5c2d685f32156 0x1fc481786910d26))) (q (q (w 0x124451c40e1824a 0x4940708a35147a 0x4e614781ee81c3 0x17ba0c9c35d16c9) (w 0x344a17fc0651112 0x1eac3d483dd0a02 0x2e62252c9c303fa 0x2f5c56e84a501c2)) (q (w 0x292447689710b82 0x38452b8a5d0d9a 0x23e412340e1824a 0x12de21e8bdc894b) (w 0x1f222f7c5610975 0x249c5218a4b087a 0x2eda21ec23f12ca 0x74c6304a878aaa))))) (q (q (q (q (w 0x2a5e2db838701b2 0x44ca5ccc78d01c1 0x2f5e1fb83bf061e 0x31864de8bdd93d6) (w 0x27126dec36d1371 0x2f72702caad1632 0x283a543ca871f0e 0x1bf487a4bdd8f16)) (q (w 0x30ae61583b29c3f 0x3d3274bc16f0121 0x2d0c6cc4eb9851e 0x3b861438eb29687) (w 0x3c5e4d6837112f5 0x17dc78dc5fd1411 0x42048624f4d81c2 0x2f5c4ef4f519f02))) (q (q (w 0x3d4463086fd1e52 0x2a1c4de4bd78f16 0x2a1c37e9148950f 0x2a1e3c58bd71f0e) (w 0x1f0c5ee8f871c3d 0x1d0a3fbca870fee 0x1fdc2708bb70a9a 0x3845cc80e51e9a)) (q (w 0x28d23a1c1250d22 0x1d0c8aa47f78bee 0x12dc506474381c2 0x8fc21e8d7322b6) (w 0x26f45a189ba896f 0x10f6247843c950f 0x2f5e247878b096d 0x2f5c5218b431481)))) (q (q (q (w 0x1d0c5fc823f1e9a 0x49434982430d22 0x90c25b474381c2 0x2a2c3728bf90fee) (w 0x147c6b444b78bfa 0x1d2c57e81fd09f6 0x2b0455788651ae6 0x123c5ee87f78dfa)) (q (w 0x1aec37181750daa 0x1a440708b990e86 0x18ec21e4b43824a 0xd8c1fd881e887b) (w 0x207411084710626 0x21ec411886f0ffa 0xb1428f85490866 0x456c57e8af503ea))) (q (q (w 0x2abc432874d0e96 0x1fdc02a805b00c2 0x1aec121843d0c76 0x12dc5a1823f150e) (w 0x2e64349848f0e86 0x4554092869101c2 0x1e2c508405b81c2 0x16e070805b024b)) (q (w 0x38211fc1a50395 0x1d3202dc05b063e 0x3863808c1b058a 0x3d6221ece3700b5) (w 0x10225bc61709c2 0x544694743820a 0x3ae420a87f78032 0x6747c08e211ca6)))))) (q (q (q (q (q (w 0x277c25b80730322 0x408c3fb44b795ae 0x12dc50947f7882a 0x1e342f2843d00b6) (w 0x3b8453e88ae896f 0x1c74670828707be 0x459403b805b087a 0x207e25b80e50d2a)) (q (w 0x1c7403b84e10d61 0x21bc66c881e90df 0x13a4457481f80b6 0x3f9c358828f1526) (w 0x1c7440f807300e2 0x207e25b843d00b6 0x13a44578e0d0bb9 0x1c7467086b121be))) (q (q (w 0x12dc21e805b120a 0x43942ee443d903e 0x21bc859917090df 0x207c7ae8073096e) (w 0x1c402d871d0d66 0x1d843e9443d887a 0x10f602d871d087a 0x10f225bc7611c69)) (q (w 0x207e3c8843d8f1e 0x207c437c7e11c69 0x10546d2481f80b6 0xa1c35a8bd909ce) (w 0x1c741238e9104ce 0x99e02d881f0fd2 0x438a40fd0e502e1 0x429243dcfe122e2)))) (q (q (q (w 0x1f8451e843d04ce 0x21ea21ec05b0fd2 0x2d0453b85dd176e 0x39402d871d087a) (w 0x16c71a82670ed2 0x379453889ac84cf 0x99c25b805a887b 0x104c645808e84cf)) (q (w 0x3d6c6f18d1e896f 0xfbc72547699d4a 0x1f6e25487da90f7 0x35ec5868aa113d1) (w 0x17740a68e4b07de 0x270443d8bac920b 0x17740a6890513de 0x27948278de490f7))) (q (q (w 0x1fa4482c267147a 0xbf2543c05b0fc2 0x44b25a1d129008e 0x1f6c2f14b998bca) (w 0x3a923edc1c1037e 0x392c3958bb78832 0x105c3ea4bd78fa6 0x1e3c43d47d58e56)) (q (w 0x16c48282670be6 0x1cac2d0861290f7 0x1f4c3ed90891e7a 0x45b40b84bd98fae) (w 0x6fc8068635002a 0x1f4c72587590e56 0x2f641a285e51e7a 0x99c543890510f6))))) (q (q (q (q (w 0xd142f285dd00b6 0x2e44439475984ce 0x1d645238a011446 0x16c543890517b2) (w 0x16dc8288dc88eb3 0x21ee2ad8a6d201a 0xd1469b8f3d17ad 0x1d64346887b0bca)) (q (w 0x2a1c133805b120a 0x1cac3ed86128eb3 0x24163e98f3d1c96 0x176c778853f09d9) (w 0x1cac3e1878d07ce 0x3cf43e98e4b0ea6 0x427400c8b868ea7 0x128c0f88b54970f))) (q (q (w 0x7c14a87c1057e 0x2e1c0df85e309da 0x1cac30186011516 0x1ba479e87d31c96) (w 0x128e3a98a8b0f1a 0x647cf8873113d 0x18065e58017002a 0x41f2301c6f30e56)) (q (w 0x12a479e8e4b0e56 0x128c4f246e98fa6 0x1d6413387d30eb6 0x265a251c05b150e) (w 0x17dc3a9475b9202 0x16c54387590946 0x159c53444a384ce 0xcea3a9c7830aca)))) (q (q (q (w 0x2cf45094a87843a 0x199c19b8782970f 0x2e461ea9036866f 0x20625ebca71136d) (w 0x392c42b83ef0bb2 0x1a9c0f082cf04f6 0xe5c78c85db098a 0x3ac415281890d86)) (q (w 0xd8c59e85e516f2 0x2cf40158501139e 0x39243f482cf9262 0x1f8451e805b0eae) (w 0x2fe451b805b0fd2 0x16c3f484a304ce 0x1ba637489048eaf 0x105479e86030fa5))) (q (q (w 0x1d5c37484a31c96 0x5414e47e180b6 0x104c20884151e7a 0x1a3402d8e4b07de) (w 0xa7625187570fc2 0x28da3f0c4111c95 0x1e3c14e490584ce 0x28f43f082ce97b3)) (q (w 0x99c5fc878d00b6 0xb3e482829d0946 0x99e5ec82671419 0x140415281891a25) (w 0x257404e89488947 0x24c473e84a28fc3 0x284c5bc86c31d62 0x17043468b870fc2))))))) (q (q (q (q (q (q (w 0xa743c68bd90dd2 0x1ba6133805b0eae 0x1a5443d85e5170d 0xa743c68bd90dd2) (w 0x99c02d82cf0eae 0xe8c35d8d2a84cf 0x24d214ec3c51bca 0xb3e20c84171e7a)) (q (w 0x1d62374cc591ca5 0x28ea092c267024a 0x1d5e02d82670fd2 0x29da252c4e70949) (w 0x1d6627386e9183a 0x105449a87571e79 0x99c02d81250826 0x178a092c05b1c96))) (q (q (w 0x136403b42678a1a 0x42723abc165002a 0x23243dc1b70316 0x1ac2482c4151df6) (w 0x24c6273805b0e66 0x24c448485190bb5 0x16c2738733024a 0x2526807857c9263)) (q (w 0x2e1e2f98acb0b5a 0x39404a86910ff2 0x2f6609289310dd6 0x1fe260ed00714a9) (w 0x1345d14c61824a 0x33862f283449747 0x1bd4695cde513d5 0x35a63d58c070d42)))) (q (q (q (w 0x35ee3d583c513cd 0x33842ed84c51ad2 0x494498902117f2 0x1ea2498cbd91426) (w 0x1e3c3b44bd99dee 0x5400b80210d9a 0xd547e147698032 0xadc15d81c504d2)) (q (w 0x1bc431883ef15d2 0x12ac25887dd19fa 0x17cc5c3878f04ae 0x6fc3ee42578b5a) (w 0x95e56582570957 0x8040f7825d22c5 0x1e3c04683e904bb 0x3945c38f5302d6))) (q (q (w 0x2d0456586ab0d5e 0x2e1a258c5f30bb6 0x291c255863b04c6 0x176c27084b104ae) (w 0x16c63085f31596 0x24c409286910d26 0x6fc39f87dc84af 0x31845658b870126)) (q (w 0x16c12b86eb01ca 0x95e49881250d22 0x98e00a80171b99 0x1ea43d683c51ded) (w 0x3d6c1318de48963 0x1eac25188649263 0x27ac4a28ef715ba 0x31865888a0e8947))))) (q (q (q (q (w 0x369625885e51de1 0x2b0463084a30961 0x95c09285c10947 0x290c58889e69b93) (w 0x37260928dc91b9b 0x95e6e482571425 0x12a454f8f651ddd 0x176a6e4c2eb0fb6)) (q (w 0x383629d902117c6 0x36943b44e1f8e66 0x1f5c3e982eb1c3e 0x1da602d812504ae) (w 0x17043b484a31469 0x139c4844769824a 0x1f5c1758bb69b4b 0x1da63b48a3c976f))) (q (q (w 0x42ac53681b7170d 0x37325c3c5f31596 0x1da45c385c10946 0x284c092869104ae) (w 0x1a4412b8769170e 0x139c47c4257824a 0x1da63218b6a8947 0x2dae82190eb011d)) (q (w 0x2ecc2f1850d0bb9 0x14f47b24b87818a 0x37360e986309767 0x387e4928f530bb5) (w 0x27a2635c73318d5 0x27ac4ee89e118ee 0x16940894e5393ce 0x254049873e9d23)))) (q (q (q (w 0x3d361be81149d73 0x7c41d182ef1e75 0xc3c5aa83bf095e 0x250a79dc9e5136e) (w 0x18ec4dc4f5187e2 0x363e2808d8e9eb3 0x13848759043103d 0x2d0453b8ef10d66)) (q (w 0x1ed43d987b90bba 0x95c02d87d30fba 0xb0c0d188548f67 0x5e43dcc4290856) (w 0x1f5c1f78f3a903f 0x2a2c3da87bd0f82 0x1ef612b878d00b6 0x1f0677881bd1d69))) (q (q (w 0x336c1a987d10f85 0x1f0472380151dde 0x1dc12e808c8f83 0x2eb212ec16102d6) (w 0x97242acd1f1ea2 0x277c42a8ef10f6e 0x138435586af0f82 0x17745a085db029a)) (q (w 0x95c3c5878d0f7a 0x16c3d987350e66 0x1abe6848d1a84bb 0x1ccc39a887b0bb9) (w 0x1f8c2fb8a6d1bd6 0x49402d869104ba 0x976092869304ae 0x2f123d9c6f51b31)))))) (q (q (q (q (q (w 0x105c3ee47b788de 0x1f0604a90528f7b 0x1ece50787b31415 0x28da42ac82113d5) (w 0x1e2c092825d0f66 0x1f4c3da85db098a 0x95a3d9c05b04ae 0x366451c47b59e36)) (q (w 0x1ed42ed84c5146e 0x49412e87b30de6 0x1ed676b87d68f67 0x17dc3f185db0a76) (w 0x2a3c4c3487b9bd6 0x23d44d14a6d943a 0x14ec27648f593aa 0x97443d87b29517))) (q (q (w 0x976092805b04ae 0x28ea3d9c6cd221d 0x95c12e805b1bd6 0x336e07b833c978b) (w 0x293435e8de514b1 0x37245a78a3a9a13 0x494348825d00b6 0x436c2ee4d1b978a)) (q (w 0x366c57d4dc99682 0x40d41f88d7919b6 0x6f40ee8eb513ae 0x23942ee8ef11b92) (w 0x24d40d086f312d2 0xefc18787350e66 0x346c51085e1137e 0x49434989ed14a6)))) (q (q (q (w 0x9745e2805b148a 0x95e12b878d04ae 0x95c684887b1475 0x9744f68a5300b6) (w 0x3d842f14257824a 0x2ecc76b425d8bb6 0x291a2f0c7d30fae 0x176a5d9ca411546)) (q (w 0x28525e2c5f509b2 0x270a66dca0d0e0e 0x22412e4d099e86 0x277a68dc5930b22) (w 0x7c47584dc9a16a 0x3c6e3c482569d6b 0x26c20f4c1e90085 0x1a2c79dc9971202))) (q (q (w 0x1e1c12b8f1b13be 0x405c4f84f5d84ae 0x3d962488a149ec3 0x3f2e4f0887313b9) (w 0x3f4651c8491147d 0x1f6c76f82eb0c25 0x1e7c3eb85e10fa6 0x14242af47db9a36)) (q (w 0x5c81c4fe78a66 0x346c3cf85e0a00f 0x2442f745e184ae 0x146437845ef808a) (w 0x29745f28a22a02f 0x288a5f2ca551402 0x297281cca0110e6 0x295a828ca550dfa))))) (q (q (q (q (w 0x12445e45053a1fe 0x3c6c7ae90531b02 0x2f947b28a0e9793 0x2f24347879b1a36) (w 0x27925e4cf5d04ae 0x2f9651e8a391622 0x3b7476f84190c25 0x178468d879f0fae)) (q (w 0x105c69d45e184ae 0x3bcc7778c750f42 0x4442c8847b08ee 0x178425485a7021e) (w 0x2c447e545e184ae 0x1bcc81c86f3141e 0x268c48089bc8c27 0x1dac4d6479f93d6))) (q (q (w 0x1dae3cf8b11132a 0x2edc5de87332041 0x1a3c3b589a71382 0x1f9c1f787d30c26) (w 0x3d742f08be51d76 0x17865e482571e36 0x184e43986f31d09 0x2c444f089dd13ca)) (q (w 0x2f2412b8f5d141e 0x288c3098a3c8ed7 0x2f2412b876b1402 0x3c0c588879e8c27) (w 0x300a3b5c2570d1e 0x27644e083590432 0x184c347876b134e 0x17845ff8f5d04ae)))) (q (q (q (w 0x1f6c12b43599e36 0x3c0c5888a388c27 0x164477987e720ce 0x184c34784a90b4e) (w 0x95c5e485e106b2 0x95c3c38f1b1eba 0x3d745878a4286b3 0x26e41ac8a4713ce)) (q (w 0x22a1acc3591e36 0x1af45cd408b8d7a 0x95c3c283588b4f 0x7454585e284af) (w 0x17865cd899086b3 0x290a309c6bd1375 0x38a347c9eb11ea 0xa8a071c0c3031a))) (q (q (w 0xd5c151418d86d6 0x28f47e88a348ed7 0x1cc2868e668f3f 0x5400c8eff1516) (w 0xc541b08a8e8f43 0x427c4e48a050fb7 0xfdc15148f592fe 0x2f261fb818c976f)) (q (w 0x23d23edc3f10fb5 0x1fbc3d185a30b72 0x1e825f2ca0904ae 0x2a7479e84170832) (w 0x300e3f78ebb160e 0x243c4bf8bc91429 0x3c7c60188c9129a 0x95c3f787a30b72))))))))) (q (q (q (q (q (q (q (q (w 0x2f264ef8a0917ca 0xdfe1bf83831e75 0x277c1c5838d1e75 0x277c1bf89df11ea) (w 0x3a645db8a1486ff 0x277c1aa837f1e3e 0xdfe487894d1192 0x370426084412135)) (q (w 0x156c594862f027e 0xdfc5e4413f8fde 0x6e40ea437f9412 0x4fc31b862f032e) (w 0xe2e63089de827f 0x229450a437f86fe 0x23d63c489c0914b 0x1e8a1bfc37f1425))) (q (q (w 0x4fe3f7855b027e 0x27644d390a11561 0x2ca63e087dc9563 0x2ede2dc838d0f45) (w 0x9f21bfc78506fd 0x87c8084bc98162 0x1bfc5324be58e16 0x27c050842e9807)) (q (w 0x31d615e8e8a98c3 0xf3268dc4f51bdd 0x25c7aa43cd8f1e 0x1aa627a86a89a77) (w 0x33b26c0c3972281 0x18b45a04ced8472 0x37be18790be8c5b 0x22aa25bc735096d)))) (q (q (q (w 0x10447bb48ab8cfe 0x3a2e7e081449ccf 0x19a131c01904c5 0x8647b74067851e) (w 0x3c6e04990469e07 0x23aa180c4850601 0x2d147f748eb9cfa 0x31ae63590ea9e77)) (q (w 0x30622f7c02d0bdd 0x28473f4c199cfa 0x3b0e0b78ec29cff 0x1daa70dc0191c35) (w 0x28c6d7476b87fa 0x321e18a8c868147 0x32b26abce7d1aad 0x39f479f4cad8e1a))) (q (q (w 0x3e407b8fea9b5f 0x1cb47424f3f867a 0x3cee7778f3a9eab 0x4342635c16b18d5) (w 0x191c6e24f5d809a 0x1b440fe8aae9b8b 0x3dbe1bf8a109ecb 0x319a167c2cf0fad)) (q (w 0x162a633c5b70ab6 0x234a32fc93b0cbe 0x5c44f4f77802e 0x3dda44fc0150032) (w 0x27ba7bbc0150032 0x1aec5384fc19ec2 0x9bc16d82409fa3 0xa3c046424184e6))))) (q (q (q (q (w 0x7c1494feb89d2 0x66c7618feb09da 0x31c428886170772 0x5b42ee85e30a1a) (w 0x31c41304feb8126 0x22043708c591a62 0x3fbe5508a3684c3 0x3fac8318261147a)) (q (w 0x1e1478f87931ede 0x139c8b786e884c3 0x28f47f78f1e8dd3 0x9843c98f6f0dd2) (w 0x1bcc64542618f0a 0x3dbe3e687c907de 0x28e27f7c511202d 0x98651e826114e6))) (q (q (w 0x1ae23fbc4130fed 0x1cd414684b709d2 0x405e27483ea896f 0x4444823c093120a) (w 0x5bc710505382da 0x105482944b7896e 0x26da833cea51c43 0xbcc3a6426184c2)) (q (w 0x9863c28260a103 0x366a84dc4150fad 0x2c5452750ab87f2 0x42d67f18146a167) (w 0xa4a85bc46d2289 0x39244ea50bf9b6a 0x3bbc5f68942a18b 0x1e241304bed968a)))) (q (q (q (w 0x22964528a0a84c3 0x12dc00b902320a5 0x43448239062a1a3 0x28dc045899ca08f) (w 0x449c52a50e39472 0x43ae18c8802a1cb 0x28f2865ca932195 0xfb2879ca370d86)) (q (w 0xaec10650f5857a 0x449e15c820ca1ff 0x1114899cc650bc5 0x2d928a0c5910b26) (w 0x184c4de4b6586ae 0xd5c1af89908c27 0x3b962068ee486bf 0x1772897d12f141d))) (q (q (w 0x3194782c5e31e0a 0x453e5b289b0a28b 0x6328aec3fd0679 0x273c4c189b707fa) (w 0x235448d8959147a 0x450423d9144831b 0x1f328a0c5910b26 0x1db2640cc812232)) (q (w 0x9023b6c7a90d86 0x2a84509420b8416 0x3bba120cf1f141a 0x1b0c4dd4aa18222) (w 0x457e57389cea28b 0xc1a5d8c30d1761 0x1dee3bd877105be 0xee23ddc40d0f75)))))) (q (q (q (q (q (w 0x8b413841f383e6 0x1042cc422d8606 0x25845415163808a 0x282a541c8dd1246) (w 0x3cbc4e04cdb99b6 0x3faa797c9b91386 0x414c75c5165812a 0x414e04a8a95082a)) (q (w 0x45b66da89250bb9 0x405a8b7c16d081e 0x23280bc093012a 0x405c0b68efb2222) (w 0x45c6727842aa223 0x26164c284911311 0x347a7e0cfc113cd 0x3edc4a1888f1d92))) (q (q (w 0x41c40474ec99f3e 0x45d6549828904fe 0x421651190851381 0x45de15890f50771) (w 0xecc13681670885 0x25c1728e470776 0x2494838517b8126 0x344485c8bcaa0e3)) (q (w 0xaac15a83b2a173 0x21cc500517d860e 0x2ec28bfca23148e 0x270c4d483d506be) (w 0x1b0c8674bb193b6 0x460e2dc9150a303 0x2282842c3fd2109 0x5c00a8021222a)))) (q (q (q (w 0x42144ec51858032 0x20444c7508594ba 0x461e51289db1386 0x29544d3808b149d) (w 0x190c351408b94ba 0x462e1588eb2a313 0x291a4c2c9851319 0x2974820918d95f6)) (q (w 0x46463c288a4a31f 0x404e026838d2025 0x34c603a85f51a61 0x29728c9c5390971) (w 0x45bc7bb519594e6 0x461a8b7c2610f76 0xa1c37086b3179a 0x3b248888e1f07de))) (q (q (w 0x1a2c5db4ec98dd2 0xe848884bb78fde 0x2edc5098bb12172 0x220435986f31d92) (w 0x45bc75f82870dc2 0x1e243c282610dd2 0x1e1412046e9a322 0x2cec50942418dd2)) (q (w 0x3c7c3c2897d0bca 0x1ba612082610b46 0x1ba48c88689027d 0x98412085a30b26) (w 0x86472a413f86fe 0x347c5f68bcb1a22 0x90620a841307de 0x2fb47cf8811111d))))) (q (q (q (q (w 0x105420983ef1a3e 0x105420986008d13 0x1ba681087b08c03 0x40842ed85e50131) (w 0x3a6430087330a76 0x1f4c379837f1d76 0x3c7c3c282610fce 0x1a22300c13f1d8e)) (q (w 0x3bbc00a82412026 0x1ba2120c4150826 0x1ccc31785e507aa 0x18042da82410a9e) (w 0x3aec3f387d31d32 0x3c7c3c2826106fe 0x90609f8ec70f12 0x2edc3618bbd1a21))) (q (q (w 0x545e586891142 0x3cf458390230032 0x3c7c3c48ec70482 0x3aec1bf8413082a) (w 0x98409f8e990fce 0x19d429e8676827f 0x14ec29c86728483 0x19dc723867284c3)) (q (w 0x7b48648f7a86ff 0x283211ac675046a 0x1d0481d46018dee 0x41b439890628d13) (w 0x3efc83646e98912 0x322c39880168f63 0x1a0c3d88045111f 0x4fc8888b410dd2)))) (q (q (q (w 0xba43a04bb19df6 0x1ba274cc6770ce6 0x4fc88888e30032 0x1143d84ec99df6) (w 0x44444718019002e 0x2ec47fc47b19df6 0x423a7dfc7851e3e 0x3efc2f28fef1d92)) (q (w 0x110c7854ec98f0a 0x45d423c80450766 0x3bec5d8905b1d32 0x59c3c287891fd6) (w 0x4fc7648683001e 0x3a641448e7a9763 0x31c43d883b320b6 0x3b243418bb11fde))) (q (q (w 0x1e143c48efb1fd6 0x322c0484bb1827e 0x39ee549872f1682 0x304c1a5853b1a5d) (w 0x176a697c237171e 0x3b2604b80950a7e 0x33fa785cb19139d 0x4fc6978f0b14e2)) (q (w 0x34be51f8a3d2042 0xa0c1d983bd2161 0x146c2ef816700ee 0x2446978f930a72) (w 0x1bac764845b1526 0x4fc5d88e7b147a 0x31a48b08fee88b7 0x1e243c2845a9a5f))))))) (q (q (q (q (q (q (w 0x1794697908e88b7 0x2ec409f878508b6 0x34be8718a3e88b7 0x2a4c7648091154a) (w 0x1a0c5e3872f08fa 0x4fc04b809508b6 0x3b9c5314e7b9762 0x2a9459785ba9f27)) (q (w 0x1e1477d8f93003e 0x11f45e385371cf6 0x25409f845b0d06 0x389a22dcbb1012e) (w 0x458c7c085bb8886 0x176c5498b4109c2 0x2a962ee816702da 0x3f242c8879b1d31))) (q (q (w 0x45d41d984431c4e 0x59c0b68aa520b6 0x2a4c2ee87890f0a 0x41745c79162954b) (w 0x2a942438ec90a76 0x2a9654985db0bba 0x2ec600c801722c5 0x39ee77d911111c6)) (q (w 0x143430b90831c25 0x144488e8fc9088e 0x31c4775905a9c27 0x39ec70987891fd6) (w 0x3bec7738aa51fde 0x39ee09f845b0f0a 0x16ac089879b1719 0x31a42c885991c26)))) (q (q (q (w 0x3b9c73d8095090e 0x2a943c28efb1fde 0x29aa089c13f08b6 0x4474773845b8906) (w 0x31c41db4a6b827e 0x391c149816d0f12 0x19f433b86730e4e 0x2a963c28511027e)) (q (w 0x316448681671599 0x2b3677d87b10e36 0x5b41bf84450089 0x19da709c5db0bba) (w 0x1dd273dc043008a 0x185c16d85190a26 0x178c39381670cea 0x384c552844507d6))) (q (q (w 0x4fc33e8acd1cf6 0x70a289c7851df6 0x3a08bc11703b6 0x2cc400b81c382da) (w 0x4fc33e81db8a26 0x302c3c490f48a27 0xeec0b3867d22fa 0x24411581ed186e)) (q (w 0x9045e386730906 0x144c04a80970e4a 0x1e1477d813f0cfa 0x2c7c0ed45138226) (w 0x4fc089867d0a26 0x76e173867a8227 0x3662289c63d0d41 0xbac3a045198dee))))) (q (q (q (q (w 0x2ba454f86748e83 0x1e248b24aa586fe 0x44c09f8acd954a 0x458c3744c0b8f0a) (w 0x66c761808d0dd3 0x13a47f78617203e 0x44c2f185dd0a1a 0x3b2609f86830f0a)) (q (w 0x1ba45a08fef14f9 0x3b240b6816f0762 0x4fc34187850226 0x11140ed86888dd3) (w 0x144463884ed073a 0x1e142f185dd0a1a 0x44c60586e90e82 0x6320edc13f0f12))) (q (q (w 0x10343cd879d0296 0x59c61d905b03ae 0x14c3c481db02da 0x1ba451f81130d0a) (w 0x1e1409f8c0b0d06 0x6363c48fea8297 0x5c71390ff11c5 0x1e1409f8789031a)) (q (w 0x4fc60586850296 0x1d42888b8883b7 0x1e240c68e27041a 0x52c0ed801f027e) (w 0x1e1409f8c0b0d0a 0x6361338bda8297 0x31a42738fef0bb5 0x1444638839c83b7)))) (q (q (q (w 0x76c535816f1526 0x1e2404b8095083e 0x4fc089814b0f0a 0x99e14183b883b7) (w 0xe7629d8539171d 0x34bc286c72f1551 0x8dc1ce82410d0a 0x254089813f083e)) (q (w 0x52e0ed814b012e 0x3aca0edc4e70a19 0x144430b8293033a 0x4fc33e8acc833b) (w 0x14360a587850226 0x19cc2f184831d2d 0x19f4286872504c2 0x26da288c13f0296))) (q (q (w 0x31ba344c9cf1caa 0x3e0c12046e980e6 0x1444598850d012a 0x4fc0a5867d0226) (w 0x5bc0c68a928227 0x63620791108297 0x2a943d890f51f01 0x39544ed418d831a)) (q (w 0x143678f820f0f96 0x1f2c52b8da71351 0x19dc2448c330a23 0x2a2478f86f30a1a) (w 0x6ec77080e7077a 0x23476183ef0382 0xa1c04990172222 0x1e2475f8071031a)))))) (q (q (q (q (q (w 0x4fc08987851a62 0x643988908831b 0x2a9477d8e7b09d2 0x6342d585928a1b) (w 0x23476181c101ce 0x143404990172222 0x34c475f878900e2 0x6360898785027e)) (q (w 0x39c3ca85b90c6d 0x44440468ec30376 0x1e243c28093202e 0x2422286cebf00e2) (w 0x82535c90d09d2 0x6468882631736 0x29ac37987311d4a 0x5463a88e294d7))) (q (q (w 0x14345358a931dc2 0x1e146988ebf0abe 0x63434186850226 0xaec713418d827e) (w 0x1442286d1110f62 0xae437981ef0456 0x5b41dc83bd1512 0x3c7c28683ef154a)) (q (w 0x1e1409f8ebf00e2 0xae60c6828f0226 0x238a286d111111d 0x6ec00b8e270576) (w 0x3afc3ca879b1eda 0xae434187850a1a 0x636089813f031a 0xef415cc7ad0115)))) (q (q (q (w 0x8bc3758209057e 0x82613f878905b6 0x45ec135838d00a1 0x1e24221912f05be) (w 0x17e41d9813f0cea 0x44c3c2892504fe 0xfac0498aa50412 0x111423c85e5124a)) (q (w 0x3a640a580451c26 0x6340898785027e 0x10340dd8bc08413 0x5b45a244438e82) (w 0xae2286c34b184e 0x6343428f330bca 0x1e24374855f077a 0x4fc34181130f0a))) (q (q (w 0x110c286800e8573 0x7cc0dd905a8887 0x42d48a8450d801e 0x3db4221850d1876) (w 0x44c3ca879b0f3a 0x1a0c3428053031a 0x82415c813f0f12 0xae67e48f228413)) (q (w 0x63409f814b0412 0x5b42dd42098226 0x13b42ed85e30bf2 0x2a941d9801f0dd2) (w 0x5c14487890f0a 0x110e00f8f0502da 0x1794045c7a90115 0x83403a855f1e66))))) (q (q (q (q (w 0x389c22186850d06 0x1e248108f0502da 0x44c3c2818d027e 0x1aca0c6c209003e) (w 0x3afc104c2870dc2 0x1f2c8c344438e36 0xfbc207823b176e 0x111400786770a1b)) (q (w 0x1c9c00c83eb02da 0xad463a87730de6 0x41c415c87890fde 0x110c0a58e131cf6) (w 0x4fc0c6867d0226 0x5b428683b48a23 0xdfc33b86f30e4e 0x52c15c87890ce6))) (q (q (w 0x63433e81130886 0xeca286c511027e 0x19f4049827f154a 0xfac222850c84ff) (w 0x39ec838851104fe 0x63433e84430296 0x3c1213fc113027e 0x7c598801702da)) (q (w 0x63433e844304fe 0x176a0c6c113027e 0x139c39784a3124a 0x1343d6908484ff) (w 0xf5484244438462 0x16d426090130886 0x46c1188f1f08be 0x4022221c5e50462)))) (q (q (q (w 0x19cc29b84431d9a 0x24415c8483088e 0x178c2f285f502de 0x25412082610bb6) (w 0x4fc0c6878904fe 0x22a15cc1130f0a 0x2a4c045c5e52042 0x447409f86850f0a)) (q (w 0xae437580e508b6 0x634089827f0f0a 0x22c2ed42b9827e 0x1e1412082610456) (w 0x44c0c682b904fe 0x9fc0454241827e 0x90434281130f0a 0x3cca045c18d027e))) (q (q (w 0x90404585db0a66 0x283a045c18d0226 0x460c2ef42418c02 0xadc49286350c5e) (w 0x154c13087790ee2 0x22c33e87ef0e4a 0x22e089813f031a 0x44e17082e50ce9)) (q (w 0x63616f82db0ce9 0xeea13fc0151cf5 0xff44ec42b9a17e 0xb7e598801685b7) (w 0x19e2221c0930571 0x6413f445f8472 0x1f9c57784132046 0x9fe0458ebb027e)))))))) (q (q (q (q (q (q (w 0x9fc3428b9b1a21 0x5445080210d7e 0x1bcc8118ea50032 0x1f4c57787850826) (w 0x4fc7aa87e71d76 0x120c339427f8116 0x3bd400c44a38e6e 0x4fc73d84a3154a)) (q (w 0x1ea4509450d8116 0x98481085db0bca 0x22c39b87df03b6 0x76e2868017027e) (w 0x672286c4131de9 0x1cdc27384d90fbe 0x5bc54980150bc6 0x4fc045850d0036))) (q (q (w 0x116c3ef8ee6833b 0x22c09f87370122 0x4fc045850d20c6 0x2bba288c27f033a) (w 0x76c28880170f2a 0x22c09f850d033a 0x1ce411a419d84fe 0x31fa0edc0172046)) (q (w 0x7c00b84890e72 0x3cf43918f7a846b 0x67433e87e5174e 0x70a0cec08b027e) (w 0x22c0ce81c3882a 0x67639886b88117 0x9fe130844506fd 0xe0c288ce93182d)))) (q (q (q (w 0x12241bf45bb8462 0x1a0e3988e828c03 0x260a374c6cd1471 0x1d064e789e50fb6) (w 0x1f0420d8ae91d3d 0x1e6e7a88f5a8f2b 0x241444c8b091a3d 0x64016479d896e)) (q (w 0x1ccc25247b1802a 0x1f7e534893a8f83 0x2792447c8cf06a5 0xe745424899961a) (w 0x40f2492ceff0a7e 0x5b408b4295852a 0x15c40634117882a 0x5bc48281191526))) (q (q (w 0x1c8c54e4119803a 0x379488a89ac8ae3 0x29ae39b8b28920b 0x3c142f184450ce5) (w 0x37ca53ec7dd037e 0x9742768f0500e6 0x347c1ea8c8484bb 0x1b0c52c4a899d4a)) (q (w 0x3c644504acd949a 0x426c0ed80191d4a 0x52c379850d0ff2 0x76e3c38bf30e6e) (w 0x76a584d1351d49 0x2a8c75241db8f16 0x14fc13086009653 0x17cc56585db02da))))) (q (q (q (q (w 0x44945f646018a1a 0xcd472484110e6e 0x18040ed4b318a1a 0x1dd415e918a83b7) (w 0x14e433c823b060a 0x2440b785e30a66 0x180659e8b90857b 0x8ac3008e5513b1)) (q (w 0x19d43c78cfd041e 0xfbc2f28f79057a 0x9842ed42bd9ef6 0x10547bd84a3057a) (w 0x76c3918bd50fba 0x76e3c3850d1662 0x1fe215ec5fd0ff1 0xaf42ee44a38f16))) (q (q (w 0x116c00c909b02da 0x22825c4c50d0f0e 0x1cdc11a8b919652 0x5b43c58bf30de6) (w 0x176c2ee8a93098a 0x2c225d3c7870a1a 0x52c782816d046a 0x17942fe8bf30e6e)) (q (w 0x1e1c2868b89174e 0x24343798b289613 0x3802594c4e31142 0x2ca411a822b0e6e) (w 0x5b43c5853f098a 0x17cc56585db1526 0x1e1c34b850d1612 0x2e54375423583b6)))) (q (q (q (w 0x76c11a80e51ab2 0x1dc0f48e1c846b 0x243429c84d91f7a 0xebc1d8853f1782) (w 0x176c2ee8a9302ce 0x116e22d801883d3 0x2764511881114fd 0xe3c75386011023)) (q (w 0x14c3c7856f19fa 0x17941f78b310d02 0x2f540f485ff03ae 0x10543e987e90f0e) (w 0x1c8c28681db1c96 0x428446f41db846a 0x40dc5be89d91382 0x8d63008f1083d3))) (q (q (w 0x10545e04601947a 0x1cb425b84a51862 0x27ba0edc1db094b 0x29fe538890d975a) (w 0x424a584c6bd0e95 0x3c0442a4b298bca 0x3a0a42acde313d2 0xd148164b7d8e72)) (q (w 0x128e25187d29713 0x28da5cac7870e72 0xf32289d0210a26 0x25c77a83ef14fe) (w 0x2e9e3c585dd029a 0x106c1188e011781 0x17742ed87dd037e 0x29546cc8a4e97b7)))))) (q (q (q (q (q (w 0x40c45518c069817 0x30ee3798c339816 0x1e2c8108ba717b6 0x1a5c0ed85db098a) (w 0x1ce45f94ba78f0e 0x2e9c2f2909498df 0x31c65bc89e8974f 0x243463ac7a7161a)) (q (w 0x53467e8b8914fe 0xfbc3c585dd0f1e 0x1f4c3f4912c98ff 0x11147034c858e46) (w 0x106478285e3003e 0xa52698c095037e 0x321214ac01b07d2 0x392c3408c7f0bca))) (q (q (w 0x2e9e0ed8ba70f16 0x9842ee81bf1549 0x1c8c2894c7f8bb6 0x1e2c63f87dd0de6) (w 0x32165d385db098a 0x369e3e987870ff1 0x2bcc20dcb7d0835 0x2e9c0ed85e3037e)) (q (w 0x14e433c4b7d8fba 0x106c20b82311ef6 0x25453e441b8fba 0x76c20d8b7c94fb) (w 0x2e2220dcba714fa 0x17940ed841b0f1e 0x423a20dcc850bfa 0x17f42f2841b0e46)))) (q (q (q (w 0x1fa461d441b990a 0x131463f87d70fba 0x106c2f9878b0bb6 0x2f0220dcba703b6) (w 0x29dc2ee8b95037e 0xaf25becc310e5a 0xaf639687d30f0e 0xa1411d4b7d96fa)) (q (w 0x6fc20c86b31946 0x2ba417386810ec2 0x1d6424488d70ce6 0x30c43e9862d16fa) (w 0x76e20d872d03b6 0x6fc2448ae911ad 0x2b2c53b8b411862 0x76e20d81db0be6))) (q (q (w 0x1e2c00b873717e5 0x2a4c0b6853f22c6 0x17742ed87870a1a 0x19ac87c87a08837) (w 0x106c5ca8bdb0e6e 0x1e1c34b81db0bba 0x40842f290648837 0x106e594841a8cd7)) (q (w 0x11412e90230fb9 0x6f424384851556 0x2b3c5658da1018a 0x29f455287dc9713) (w 0x2e542438672972b 0x106e0ed8b890836 0x176c262878b0a25 0x106c37981db1712))))) (q (q (q (q (w 0x76c5c4866a8837 0x269a20dc41b0bfa 0x2762335c9c11baa 0x15bc2ee4b6596ca) (w 0x16642c8859f18ca 0x2cc454a8bc1090e 0x106c0ed87230a1a 0x33f444c890c9663)) (q (w 0x2e242ee814d0f1e 0x76c39187dd07de 0x226620d878b1662 0x121412e856f0b25) (w 0x9763ee8ae90cf6 0x121c5358fb31249 0x17ec12e8925812e 0x2cc420d87231132))) (q (q (w 0x1a04698425d83b6 0x1f7412e809314fa 0x252212ec41b0e46 0x2b3c565859b0382) (w 0x18b422c8b7d0be6 0x9740ed8c31094a 0x1d845b58bc083b7 0x177463f84e1037e)) (q (w 0x30c4316872d0bb6 0x1e3c895441b8eb2 0x21bc252841b0bca 0x97434e81db0fd2) (w 0x25746a28a4683b7 0x408c1d9425d91b2 0x290220dc0170512 0xca48a24459a296)))) (q (q (q (w 0x1b6440344a594be 0x16fc08e80cf105a 0x3240c380b50afa 0x256428287a7094a) (w 0x10f43c1910d21ce 0x1e3c5fc8bff14be 0x1fe43da87d2894b 0x25c0ed87870f16)) (q (w 0x1cac20987dc8b7f 0x1d8635d8a7e8eb3 0xb7467e87b58eea 0x1e3c3ac87dd07de) (w 0x25c69085dd029a 0x1e1c092878b0bb6 0x16fe2df872b03b6 0x13145f986f30a25))) (w 0x144e3c587870bb6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(6,14942159955973048942596),(7,120409275457690),(8,9445854494552153841833),(9,968378385838825631),(10,113261375897747),(11,113261375938718),(12,113262785314974),(16,1080970574069645424),(17,30789882634260),(22,106663500726409),(23,8486470661089399423126),(24,12080996517),(25,14832082997),(26,106663500726279),(31,106663500726289),(32,106663500767378),(33,106663836401810),(34,109414427410578),(36,145138219417609),(37,145140366901257),(39,11275534473),(40,13423018121),(41,13423149193),(45,1144050660432199899),(50,15089778950057228369924),(51,71637525696214962529476771),(52,100616455241791),(53,9408713264989821378611),(54,1148594558451811162241908863297452767048679428),(55,188186834760201105790816354310),(59,13691617436),(66,14942214005766452543494),(67,337595835308606151976038265856400452518038),(68,126457461932231),(69,136903896236219),(70,106663500832914),(71,106664373272722),(72,113812473921682),(76,68726725247029),(77,60480052191273),(78,117654656983057),(81,4612172451722599923716),(82,117269973957713831009583108),(83,8523595807),(84,11216124833512066236456),(85,59927142178848),(96,106663500767381),(103,1243008891927830546),(104,1243022086335799314),(110,68723637944349),(112,62129655570479),(113,116558635663509),(114,129758010237125),(115,954862087519273109),(125,84023812842954239150112792),(126,10256777031044749778962),(127,10256777044239291965458),(128,873787398823288983),(129,873798943896707223),(137,127558852403371),(138,963857191877664914),(139,42373686167677833061231783418585612434),(140,347129889383609491444794752017814523150483),(141,963870386419851410),(146,1117025214377279707),(156,1058448727910678691),(159,136904634491092),(165,1053962723153895571),(169,15121510078609214046209153087049875460),(198,127558852419759),(201,544969643463712790),(204,1135011022027194517),(206,1058472919582498986),(225,140202430914719),(229,1297054836638056472),(234,88521290514584),(235,123156108132508),(236,123156108132504),(237,1148544913271070920),(244,5111781309108582368489994311139388),(249,103366643802266),(255,10773132750418941878306),(259,56826302738952798155849876),(260,1085498367852109997),(261,4706088536082561941140490478174344),(262,98967590600869),(264,69822679687203),(272,10846928735012546469922),(273,10847144907794660253730),(274,10847144912193109418018),(278,72846340749794557503545480),(282,74962034712087604405182556),(285,819750800968704162),(286,1035923583082487970),(287,1297054836503805975),(288,1080992567657488495),(291,1058466323251028140),(293,19042647932984935764508708),(294,4464440851153048338457),(299,128108541468858),(302,76170812682993228564619319),(303,74962256325246107747139769),(304,127558852665547),(305,8855364992571938938989),(306,101716705083529),(307,846779545894019226),(318,737844302162181460226912567322),(319,1044962120767660190),(325,8670897547437199876254),(330,41875469095303471868480618598526943379),(334,8781708593721816604722),(337,314474551197998042843336196100),(343,963872586918969395),(348,8633932013241286017178),(350,631421964255730987266582733013),(357,1342104577746755623),(359,9445881519999886483576),(365,1135007170179334207),(367,8892375605648972603550),(374,71938096854073946102120617),(382,11216124826914795126824),(383,307037240588836579333829165060),(384,8523409190180558913694),(387,97318457409704),(388,72544109294885952004866184),(389,131953275027624),(399,17047724158),(411,3800470677032324751383),(412,4058747614811375788087),(418,128655343722588),(420,8781690619464139595927),(428,8818597629956185079955),(431,98967321255991),(435,1148557009173774388),(441,328789163828871193),(447,1044962120969011358),(453,131955623936125),(460,77380144857966262831407275),(462,1040445327000658083),(464,12818833518),(468,5030532812734094830307495147503768),(483,544967994061987881),(486,117111814348852),(493,8389042221),(498,9150512907099087233144),(499,112712626946228),(500,138551150198964),(501,8080601756871784095918),(514,69825901060143),(516,69826572116015),(517,571987942693027871),(525,9408767322481753350302),(540,45084607799346),(542,102266662002796),(545,8633932013240480686234),(552,1459208065542299714),(556,1053968768722509926),(557,8523382158137434161310),(558,623996741686969793563887370302),(559,8781695141206178586799),(561,47833655304214),(563,572004986935435337),(568,12027664488512367419458),(569,12027736550504854511682),(580,963883583378350274),(581,1035941177416278210),(582,1035945575865442498),(584,69827377897575),(592,76170960283963565030178869),(593,9408956502256828285141),(594,22655884878914223728870054139747343040211000991865),(596,128107534688406),(597,140203705753755),(599,544969643732148272),(600,131953878605916),(603,1148547112294113455),(612,145655974592827369775372087065332959723524),(625,990912328437612690),(633,1080962875004510260),(646,140203236221103),(648,8560329682882506596518),(649,77077876491553463345045717),(652,69826572542026),(658,62129655504975),(671,986399931912011934),(676,1513254010252525640),(677,1513271052884099148),(686,1008921229322191048),(687,1080978823360118984),(688,1080987069898670284),(694,14647120165776417898514),(696,140204444623079),(710,188180185188519328770460614660),(723,62129789820969),(724,1040449724912705686),(733,1121523866067722409),(735,631420150461123653355993366703),(748,4161208337),(752,6641584533402626654260),(759,4868332967303522188213834308927634),(768,623996741834732898438230638684),(769,631422266634755334415360524446),(770,123709890928812),(773,139103322218668),(774,8523364145387923792055),(775,1135030266232520916),(776,129758144053359),(777,1080992565509857332),(790,1058466322043101370),(796,68726724861989),(805,58829375422499),(815,255045572216926593486216929302),(821,9297969753449839820898),(833,1058473471284469929),(836,1008906384169222182),(839,8855473085561676562544),(846,140754603040999),(847,90069069184355891866329122),(852,1486240109874995269),(855,222852178285380721557119303684),(874,16980017204),(881,139104127639708),(884,131956428742765),(885,138554573168874),(886,1071985916682657962),(925,112161730027669),(926,7181082669),(928,1008908583327432791),(929,968380583385440407),(937,17115798337297092645843765364999192580),(939,66196178785715777160044691),(940,140203907309743),(941,116559507316789),(944,9298226468520043388954),(945,8389410861),(948,508966138702258250),(949,38388006706510021322129412),(950,128654941069404),(957,77380144848956864553386152),(970,574461911299320603914576052360),(973,7600896327966262542399),(974,5172638441743448239829991162134580),(975,1144052859925217504),(976,72241951784602169834324126),(984,927837191622869129),(985,1116994970558857329),(986,41875570517268914121104053985555685402),(987,508965588677877839),(988,144294678647088453969743795054987790475282),(989,1085496715363410095),(990,140203705950383),(992,9408897943915122516155),(999,69826371051551),(1002,1153061708514123951),(1005,47832715681817),(1007,140209296483163249626766870645082545061892),(1008,126458200129553),(1019,1148534467038011579),(1021,14610172612439680614406),(1022,14351864145614343290884),(1023,14499438098204019703812),(1024,1769969080590188548),(1025,14647012050793696116740),(1026,14794586003383372529668),(1027,14794631044877875544068),(1028,15089787958356128956422),(1031,3252489),(1032,76170222661923889081729077),(1033,463918595878494230),(1034,14610163604140780027908),(1035,14794640053176776130566),(1036,14942204997467551956996),(1037,122103647846613067556470802),(1038,14351918195407746891782),(1039,144294678647088453969743795054987723317266),(1040,7584178212),(1041,3186983),(1042,3186987),(1043,235235811468354868127023104006),(1044,2367765),(1045,3252501),(1047,3252503),(1049,3186971),(1050,3219739),(1056,3219749),(1057,3252517),(1059,3219755),(1061,3252519),(1063,3350823),(1064,3219787),(1065,3219805),(1066,72544183090866144609665077),(1070,3285297),(1072,3318091),(1073,106663500726277),(1074,7248601156),(1075,2711877),(1076,1248968329119399527176746130041626525287186438),(1077,3252549),(1079,140204713058539),(1080,3252551),(1081,60480052453449),(1082,981891382267494490),(1083,873800593164091450),(1085,77078356133926475786887387),(1088,1085497268340482223),(1090,1035934577795940454),(1091,9445872506202152861883),(1093,3187039),(1095,7896062248093343768728),(1096,10201006085),(1098,3187055),(1103,927851486079336520),(1104,1053948976305422442),(1105,151103151426616674620679737151574912401412),(1106,1144052859925217492),(1107,30789882716180),(1108,16107577515),(1109,9408924972109151068318),(1110,7158066364011812626543),(1111,123158322757778),(1112,76171181910645516604006524),(1113,47834259382294),(1115,1135013769598091388),(1117,101553901260615070033190937),(1118,508946892819038233),(1119,72846304040963891955007624),(1121,873798394140835894),(1122,752701397239825061232456826909),(1123,1085498367583641769),(1125,959373384130642044),(1127,117658147291287),(1129,116561252991122),(1131,1148547113099509926),(1133,14462675240287337824262),(1135,544968543952085028),(1137,1062978720179380399),(1139,963876983758012502),(1141,10773384958046126833704),(1143,69826371084375),(1144,2555858464789129534723152861593606),(1145,59380540481577),(1146,138555176222772),(1148,130857655943341),(1150,508939747201572905),(1152,3959857193),(1154,6862999512079940812907),(1156,9298240007917838893258),(1158,9297996750854187032602),(1160,1071986469458288813),(1162,65289853509026811628535944),(1164,69825297080375),(1166,131957099831405),(1168,7248633924),(1170,5172593874693108241112054520823966),(1172,102266796236894),(1174,1062978717293699247),(1176,72543150109236712787132541),(1178,1117005968963780728),(1179,7248076835),(1181,252231819259592726),(1183,91882494631631095138156576),(1185,927841590474686518),(1187,563012082740928553),(1189,32439351566358),(1191,855785096552456355),(1193,3209985700644520247315),(1195,981897980142665818),(1197,1071986469458370723),(1199,562980743304069140),(1201,69822679785510),(1203,968374537346662553),(1205,1148520721666203814),(1207,32989040255012),(1209,828762947891224686),(1210,92369178271801),(1212,1035946675981082824),(1214,8486493186235435770056),(1218,9298240003514221715480),(1327,100067638714425),(1328,100066833408057),(1329,8080606259921722556562),(1330,14462598659850004201478),(1331,1582191371073917402547305542893572),(1332,2089281327771555914135819929124868),(1334,579420621525194965370460889138),(1335,127008090284233),(1336,8389492789),(1337,8389533749),(1338,69826370822199),(1339,129207382008015),(1340,11073847394),(1341,4787228079226556281432398798028962),(1343,9297996742058094010394),(1344,14499483139698522718212),(1345,579387977797812130688010534940),(1346,8633995072433504403602),(1347,3800308533151081578531),(1348,5111746638325444362400963228844178),(1349,1076488967493869762),(1350,3800308533151081578537),(1351,3210012722792375926809),(1352,563012083009773609),(1353,120960977428627),(1354,140203705983135),(1355,8301940156211544694937),(1356,140204713058511),(1357,9445818456959310553289),(1358,140204444623086),(1359,131404995747998),(1360,968387181864665239),(1361,68726859587658),(1362,1044962120968954014),(1363,62129789820970),(1364,1071985917487964323),(1365,1148549312122773662),(1366,8523726907),(1367,7248601124),(1368,76169042061304768508633108),(1369,562982392772861988),(1370,5302198277),(1371,56630956449871),(1372,1040449724912836774),(1373,463924643528065103),(1374,30789882757125),(1375,6912770084),(1376,843781),(1377,495452590436900937),(1378,69826572509246),(1379,824258248953872534),(1380,279255616047169578),(1381,123709756711066),(1382,1135043461243666541),(1383,123709488275606),(1384,1040432681274646678),(1385,127008023011478),(1386,1153061708514517182),(1387,8389361723),(1388,69826572378191),(1389,69824827506767),(1390,68727060881444),(1391,8523472958),(1392,1040450275608436886),(1393,139104396091548),(1394,8523489359),(1395,8523595831),(1396,113262516822174),(1397,1040432131384615062),(1398,1085498367583903945),(1399,140754603008207),(1400,1148521271623344282),(1401,1071984270166646953),(1402,69826572509222),(1403,6912786470),(1404,9298194958725076189222),(1405,7382818886),(1406,69826572509254),(1407,1884165),(1408,69825901346895),(1409,8389533788),(1410,562984042040238121),(1411,140204444623083),(1412,62129789821008),(1413,101167350997015),(1414,562984042241630234),(1415,68727060521013),(1416,8389533755),(1417,495452590436966473),(1418,495454789795766345),(1419,130857454854183),(1420,8523726903),(1421,128651249950725),(1422,8523287544602980450359),(1423,1085495069049020623),(1424,972895730905194646),(1425,8301994198856041676852),(1426,968391031162069145),(1427,1071984270166843593),(1428,8855491120853524635861),(1429,2693476858882863341588),(1430,77380144830941916288123055),(1431,121510263562434),(1433,70126220762173494508462216),(1434,3187019),(1435,2576143350272859703850055873200134),(1436,68727060914268),(1437,8389361717),(1438,8389484636),(1439,463922444504809545),(1440,129207382008003),(1441,50512935704933084584118407525000536089),(1442,113261375971486),(1443,68727060938832),(1444,14315015698961427202052),(1445,1040435979809530006),(1446,1071983718397690025),(1447,140204712927422),(1448,140204713058494),(1449,15905644580),(1450,66524413337636),(1451,140754602647735),(1452,14430027799),(1453,32439284441120),(1454,265743167897444377),(1455,91816603738210),(1456,69826169856055),(1457,817073675336435017756311044138),(1458,9297978736455677550614),(1459,3209985700644520247321),(1460,30789345779744),(1461,347127563579462398456408937921504815071387),(1462,279253966779727917),(1463,34088618926117),(1464,29139004497942),(1465,1053968771675299908),(1466,7584178244),(1467,53881573171255),(1468,8389484604),(1469,463924642386993193),(1470,77077876496060911531548885),(1471,59380205199433),(1472,69826169856038),(1473,9150409311109021220904),(1474,69826169856070),(1475,1053962723153600659),(1477,9298212954429740515436),(1478,1044962120432017571),(1479,1071983718196240547),(1480,41875428461162039995373716490819584074),(1481,12818833502),(1483,69826572542046),(1484,1135035763992010938),(1485,62129789829161),(1486,24483441382610166218039332),(1487,68725651234869),(1488,544964695325745172),(1489,65289669010055927191248967),(1490,508937546970218504),(1492,270246767524913172),(1493,14832083004),(1494,34088820318234),(1495,60480052191267),(1496,968387181260554386),(1497,9298212981913638715466),(1498,495452590436704297),(1499,1121528813467279513),(1500,127008090284227),(1501,53880633597993),(1502,59380540547113),(1503,56630352207925),(1504,1071983718733037726),(1505,60480321019974),(1506,123709756661965),(1507,8781695141206379839646),(1508,6044420523312590522178867751460883),(1509,1035941175671111782),(1510,16040058942),(1511,8560262141533687939208),(1512,1071984270166532259),(1513,14428987415),(1514,140204713058535),(1515,123157382930540),(1516,1080966173539663930),(1518,16980508784),(1519,16040058935),(1520,127008023158985),(1521,14832083052),(1522,58830784749615),(1523,5111761500859913489560200610463812),(1524,14832083003),(1525,62129655382057),(1526,9408767321931125080118),(1527,270248416993779748),(1528,1582161660512826952449269436645382),(1529,9408974521053518610656),(1530,128656686538949),(1531,53881573171253),(1532,15705358435),(1533,118210789105823),(1534,140754602614943),(1535,102266796671027),(1536,1153061708514156719),(1537,970579147049783329211019296774),(1538,32439351566374),(1539,1053944575775555645),(1540,423386199232225359),(1541,9298240005711365783626),(1542,69824827342879),(1543,69824827285535),(1544,463922444504735766),(1545,1040435979809480854),(1546,571990141984759834),(1547,1040435979876753577),(1548,1459225657996804132),(1549,7382818854),(1550,1135039063197188132),(1551,119860995219539),(1552,131955623436397),(1553,1058459725174702275),(1554,9150670558378034102452),(1555,1040435979876753583),(1556,12684599404),(1557,7010609527551496667243),(1558,1058450378654703779),(1559,17114316911),(1560,140203505017022),(1561,9298240005715526533194),(1562,70729171056983362311127202),(1563,855787295844130979),(1564,1144042956669296749),(1565,9298240008467527450698),(1566,128657088454765),(1567,1058449279075852442),(1568,14429634631),(1569,7932991695211343527974),(1570,68727060914236),(1571,69825095983174),(1572,3431364644477501587485),(1573,8486515704233505497288),(1574,499930348655099951),(1575,68725651185693),(1576,1067481766225600674),(1577,1071986469458534605),(1578,562980743303954461),(1579,1139539911093215405),(1580,132507057873052),(1581,117661971996755),(1582,954863187835805735),(1583,981901275522916439),(1584,4026990609),(1585,123709488177350),(1586,100065961246871),(1587,72846340934452039373889689),(1588,1062978720179642575),(1589,77077728922101723442667667),(1590,1071983719337287846),(1591,77078319276470423988732079),(1592,1053944575775178810),(1593,8523595835),(1594,579412158048347010827637137434),(1595,508965588677877833),(1596,1085498367583789254),(1597,1085498367852232860),(1598,8892402629444485013660),(1600,1053968768856744030),(1601,1053942376752324662),(1603,32989308706842),(1604,70729023113665776215015450),(1605,1071985916682657955),(1606,562982392772878384),(1607,279255616248537126),(1608,819754099503210553),(1609,98967321780281),(1610,127961291594075644193300841144209903845382),(1611,15436775523),(1612,1237808428613900994150928904167164654137769990),(1613,58830784667689),(1614,1148549309102055482),(1615,1144016572148334655),(1616,3468397758508429402131),(1617,120410818838682),(1618,968387181260513431),(1619,1024045),(1620,7181320242),(1621,21103076649220553042591711637287256068),(1622,21103746045484012737152831666322980868),(1623,58830784970802),(1624,571989592027619350),(1625,62129789599785),(1626,15121652085187000624538223610226065412),(1627,572015983460802601),(1628,29140413947945),(1629,968378385838825625),(1630,544997681480040489),(1631,2089281327771039405301756061679620),(1632,53882177216562),(1633,118761685704857),(1634,569483248557709473859642834972),(1635,8855491096657825472564),(1636,69825297080351),(1637,2515296122368746694291070814126084),(1638,14647124667723489001476),(1639,15034130556),(1640,1085496718383702214),(1641,59378191736873),(1642,544968544220520489),(1643,495454789460140074),(1644,8892389092256921264297),(1645,1144042963649331311),(1646,2693476862731758125081),(1647,102266125508775),(1648,128657693032573),(1649,128657222557782),(1650,589330793994095836804391616658),(1651,851265545885409330),(1652,1252047979033092119),(1653,30789882683409),(1654,8523364145387386757278),(1655,13355565159),(1656,14497275927),(1657,178125917454405),(1658,14462675234789779685392),(1659,1053965466630742119),(1660,139646433468524),(1661,2072800),(1662,12819267636),(1663,9372026982009962094644),(1664,128654940856372),(1665,69825901289551),(1666,61028734484559),(1667,9445854489053589078169),(1668,9371999958213174616116),(1669,117270416679571600038821892),(1670,51682885197843),(1671,9150639029325103300719),(1672,927837192025522216),(1673,28110846062271158846357508),(1674,14499546182396724600850),(1675,283757564930498568),(1676,3800313036750172004360),(1677,1486237360290619461),(1678,1080990368634232943),(1679,927840490963058740),(1681,51682885541955),(1682,8389091373),(1683,68726389317673),(1684,132506654728361),(1685,1080966173539827820),(1686,9740241199025705254936),(1687,1144046262452748456),(1689,418867204697006109),(1690,12027736550504854511635),(1691,76171477256712379035877500),(1692,98966449619093),(1693,932356736383549611),(1694,30789882683399),(1695,1071983718196240559),(1696,193132549993065123368197554182),(1697,6693457640906494178224127781388314),(1698,37783396483962196598063108),(1699,1053954476615459010),(1700,128106796474565),(1701,136904701567177),(1702,563012083210625065),(1703,2292105426830165765949484571869188),(1704,1080966173539385397),(1705,51682885574723),(1706,563016477834649641),(1707,32643985853457485873356828),(1708,13624737989),(1709,60480052076579),(1710,499930348118155272),(1711,8389533741),(1712,314474553079723567647203311620),(1713,11990725945674023698436),(1714,495452590168531014),(1715,127008694264009),(1716,594281947880181792512215367754),(1717,213310087823369),(1718,69826572542014),(1719,5839142919),(1720,314474552267922711566639742980),(1721,7584202769),(1722,62129588052009),(1723,117661368910023),(1724,508940846780317743),(1725,1035930177266090086),(1726,69826572410959),(1727,16712073328),(1728,139650191056955),(1729,1342130966160039973),(1730,10182859463005369966610),(1731,737844302235972945069583220773),(1732,69826371084367),(1733,1085496718383702182),(1734,69825901322319),(1735,6577430605),(1736,70125667436420724566597785),(1737,270246767524782099),(1738,252231819058339862),(1739,64382716206256697879199880),(1740,62129789821002),(1741,2089303612203088261587729672962052),(1742,17115392637104586048578121610167451652),(1743,810731503931039768),(1744,123709488275654),(1745,5503361059),(1746,76171182144862937220243660),(1747,9408974516655337767125),(1748,1148521271623344298),(1749,445889352217042980),(1750,486421748863377444),(1751,1260139118661004613611700301475312683729420294),(1752,963140926683791400864667795462),(1753,572004985123258393),(1754,104466155413658),(1755,9371630605862884007959),(1756,574473699433001613256558190728),(1757,72846340934460285912662152),(1758,1035926878462722105),(1759,9408915955558946545750),(1760,75264524574546076341141640),(1761,138554371817629),(1762,65965028624154050296270066273388380164),(1763,118761685704863),(1764,954865387798782015),(1765,860289795624386715),(1766,8302025743848535466137),(1767,69825095983159),(1768,508937546970218532),(1769,1751954682080706564),(1770,59380205002793),(1771,1085496718316462281),(1772,53882177380402),(1773,571987942693027878),(1774,1067481768373346498),(1775,571987942693027887),(1776,30789882757165),(1777,68726724976693),(1778,8389492795),(1779,4169450580208131653679),(1780,213307940339721),(1781,140204713033953),(1782,34088618950685),(1783,562982392571445274),(1784,139101241360530),(1785,102265051635863),(1786,572013783632502857),(1787,4685725226541284319257),(1788,698225990808482368784529850389),(1789,8389451853),(1790,68724644552745),(1791,69823149367319),(1793,117572721930475793989894150),(1794,102266796236910),(1796,69826572541994),(1797,1148557009174143166),(1798,76171182149365987091800189),(1799,1513279301301706828),(1800,314463973982547148126529126406),(1802,1076419691750899786),(1803,140203907727585),(1804,47832447229983),(1805,76171182108818194262376516),(1807,1058469622188441759),(1808,77078319217912082282799263),(1809,1144045709810909342),(1810,123709488029849),(1811,8523323606392395554974),(1812,495452590437032015),(1813,1058450378587496602),(1814,1148550411634155686),(1815,77682892884760977926349024),(1816,8781695141206178521257),(1817,1148521271623278762),(1818,140754603090155),(1819,140203907703009),(1820,106664775925906),(1821,1153045214430625825),(1822,1148550412104376510),(1823,69825095983166),(1824,8855491124149307170868),(1825,32989107314727),(1826,270246767524896803),(1827,131405465313438),(1828,140203705983159),(1830,131954214576300),(1831,8523096095),(1832,140203504820414),(1833,72544183289049822015209530),(1834,34088551882790),(1835,69825095983126),(1836,490946789235949621),(1837,97310940299320),(1838,117570471166459235906142212),(1839,4899495972),(1840,8892402629997261094961),(1841,8892402629997260054577),(1842,69826169856062),(1843,77077323017168709748220087),(1844,4611938249145994944537),(1845,968378385771577503),(1846,69825095778335),(1847,68725584134173),(1848,8389353501),(1849,1148522365497131078),(1850,1117009817992757400),(1851,30789345812518),(1852,104465886920727),(1854,884741),(1855,14462819345029113585670),(1856,68726054035529),(1858,140204444598497),(1859,9445818456959310536905),(1860,53881573171235),(1861,65289373781066162262687892),(1862,59928887050277),(1863,140203236188335),(1864,68010084208624867069845650),(1865,8560329686730864517286),(1866,112162871140533),(1869,837769594638147638),(1870,1071986469458469059),(1872,306275564543836180),(1873,1135006069392105524),(1874,1135020367473262716),(1876,990910679573102613),(1877,53881573138485),(1878,38387416644909388329082962),(1879,68726725238861),(1880,8389484580),(1881,986391685037899923),(1882,11073986667),(1883,59927544922157),(1884,1080995317913796767),(1885,140204444491966),(1886,1134999473396080693),(1887,1058469622188564652),(1888,16913473660),(1890,8523669551),(1891,2039932),(1893,1153045213624926301),(1894,1135039063197196380),(1895,544969643463589910),(1896,118761685901513),(1897,423386199232077855),(1898,572008835561701407),(1899,8855513644349823500479),(1900,1053925883809447993),(1901,28110846062271158376595460),(1902,1153061708111470767),(1903,140754603040975),(1905,1071985916682657967),(1906,842274297670394025),(1908,131956429430987),(1910,2040032),(1911,113261375897751),(1912,120960977461407),(1913,140754602746007),(1914,140203236245679),(1915,1080966173539803194),(1916,1080962875004919860),(1917,1135027515372822675),(1918,4706088545755149215797724833194180),(1919,986399381552087186),(1921,3800344561948100468758),(1922,1053962723153952922),(1923,1135009372893577279),(1924,8855491096657825333300),(1925,123157517164654),(1926,837768495261007924),(1927,172882053737965714429857608114666477846534),(1929,963877533245440151),(1930,7896107292886314451095),(1931,6862999526923884249145),(1932,120404912750699),(1933,7896062248093947863195),(1934,968378385771577491),(1935,2039860),(1936,1071984270166646959),(1938,986406526565646483),(1939,70126220762172394527023240),(1940,837768495261138996),(1941,837768495260753972),(1942,97318457401512),(1943,9372081028507381432372),(1944,11208081511),(1946,123159329726664),(1947,633898146676459638312316526792),(1948,968380583385489559),(1949,7600842271573036965941),(1950,140754603090127),(1951,17115575208504905251154860536659836932),(1952,62127574949958),(1953,8634112153374935605300),(1954,563009331210420253),(1955,563012079989489709),(1956,977399330129739828),(1957,72846562344937562891083951),(1958,64684357468948181596430482),(1959,128657088553069),(1960,7600878309168632029243),(1961,8670983144969795371167),(1962,1148554809949610209),(1963,119860459299015),(1964,126455917600820),(1965,927843789497942074),(1966,4543787174429467893747834472808596),(1967,140200350539951),(1968,9372026955617991974970),(1969,986406529451737274),(1970,62129319616557),(1971,1139541563380416668),(1972,37783101092860988099788804),(1973,1067454278904684692),(1974,77380107905920325006196896),(1975,1058448727709048926),(1976,1144046258962169919),(1977,140203907621054),(1978,32988905807891),(1979,116562058395806),(1980,121510733455532),(1982,1085494517682479270),(1983,65798996816653308357803874409194323972),(1984,8670956115124821655739),(1986,963870384338944063),(1987,139101912670395),(1988,8892380105951005048992),(1989,170156637581812646928428209682656945815556),(1990,100065759666233),(1991,72846562344937562890952873),(1992,1148549312122437783),(1994,8781695141206379913374),(1995,4464440851152175808532),(1996,9408924976504311570578),(1997,9408974521053518495934),(1998,563012083211132976),(1999,963883581633183830),(2000,103914654646424),(2001,1148544913002586278),(2002,8523364145386782736542),(2003,1040435979809628329),(2004,8818584116956870533279),(2005,1541591888941272553707278082113540),(2006,77380144857964063808143528),(2007,1085498917339250839),(2008,1076489519061254295),(2010,279253966242783240),(2011,1144027566728003710),(2012,9445818463005819003055),(2013,1071983719337189542),(2016,9372081028507381481530),(2017,562984042040303648),(2018,1148536114761744543),(2019,9408915964910835785879),(2021,7896107285735126392890),(2022,7010591510957521100953),(2023,9408663729243554046105),(2024,15905824821),(2025,118211795869897),(2026,76171477301774763857182840),(2027,9445881507353757933721),(2028,563012083211132969),(2029,140203705950367),(2030,614076899398386931573699428514),(2031,1040450275608215705),(2032,589330793994154389098380648603),(2033,117659959255191),(2034,102815747006615),(2035,131955422748872),(2036,8892402629446632571036),(2038,28110846084789156983209988),(2040,8634112153374801035316),(2041,8634112153377687183428),(2042,8892389109851255054537),(2043,1135039063197188164),(2045,1153061707105132751),(2046,14697603147),(2047,279253966913970214),(2048,9298239945237085347910),(2049,9298240005711365726278),(2050,3209985700644721573913),(2051,8855365003568129228912),(2053,1035951066980302886),(2054,9408924968811891458256),(2055,102265185853589),(2056,60480321019942),(2058,72544183289049822015160372),(2060,8634112170970813104255),(2061,1135039063198056516),(2062,139651869827258),(2063,129758144225455),(2064,138554573144173),(2066,21103583714416332946942206356913963012),(2067,76171182126845789596090492),(2068,7969961814379403165854),(2069,128107333345477),(2070,1135009372759720060),(2071,9372081032906099441784),(2072,131957099831356),(2073,9445818456959243428041),(2074,136351656124469),(2076,9298122893429356478567),(2079,594266231623147861246057267220),(2080,9298212981914779746415),(2081,8781713157804248031390),(2082,8633913994991197061226),(2083,631425591033158303206929293486),(2084,68010010412641923806544030),(2085,837768498012176421),(2086,572013784102264911),(2087,128657893859437),(2088,9372081028500267327591),(2089,77078319240436128606019743),(2090,8855491124151589699784),(2091,8855491099960051474524),(2092,8855473085557985108026),(2095,76171182108811596387205188),(2096,8670960626969712246931),(2097,123159128162462),(2099,631425591033135778060691685500),(2100,1071983718196240553),(2101,873803341943267476),(2102,71939609590682877617750162),(2103,116560313516069),(2104,1013430325769363628),(2105,140754602680495),(2106,1144042963649331262),(2107,579425458335611392959630000184),(2108,9372026969915737407656),(2109,4464575970687882510377),(2110,113262516879511),(2111,972895730032459929),(2112,62129789829167),(2114,76776087668412490104111228),(2115,76170222661939284124074046),(2116,9445881502405955674270),(2117,579425458335557315676288254005),(2118,1053968769125179486),(2120,1157548814125162694),(2123,9298212981918336876612),(2124,64685132263725575039074459),(2125,140754602647711),(2126,7600896323567142273179),(2127,116560446873659),(2128,1135006073419169829),(2129,1053944575909773375),(2130,121508518592637),(2131,1135009369202589759),(2132,986401579770011795),(2133,17115575191172837748441315746412363780),(2134,441404996123508759),(2135,788223404620939427),(2136,128657893859388),(2137,76170960270454967923040329),(2139,60480052453443),(2141,8744815148463807750298),(2142,69826370723879),(2144,837769594772381754),(2145,131407344656581),(2146,9408920472356874223670),(2147,9408893440865653530814),(2149,70730278001239373198409834),(2150,1080963973643755579),(2151,1053942376886517823),(2152,77078319217912082282799267),(2153,1080966177230921786),(2154,9408902456310238666908),(2155,8855473085561541992550),(2156,76171182108807199548358694),(2157,986394981894971547),(2158,1071986469458272429),(2159,1148547663123570861),(2160,779216205366214819),(2162,9298239969427482067052),(2164,72544183289049822015176758),(2165,119988322814695694584037380),(2166,2271823016320594566124354790293510),(2167,3083156543805996097342641612881936),(2168,1144013269855313977),(2169,138554170409069),(2170,1135037410910306460),(2171,7600900832114974679198),(2173,1035930177400258623),(2174,106663500800151),(2176,8389238844),(2177,418867754452779037),(2178,623994323983120708371173818460),(2179,927842140230459543),(2180,102266662002749),(2181,837768495126773818),(2182,102266662002780),(2183,1116994970558857324),(2184,9298217479471321538719),(2185,55012766376997380338499636),(2186,68727060914229),(2187,8486403093895949672520),(2188,1035927978377003071),(2189,954863184681312297),(2191,1053944575775580218),(2192,138554169589859),(2193,1053941280126369860),(2195,103915929796773),(2196,427872753006354440),(2197,1135030263883399260),(2198,1135035763991724124),(2200,562984042241630250),(2201,986399381283602583),(2203,8670956116773820416146),(2204,9408924974860211888323),(2205,9408852909018494582974),(2206,8892393622246505341086),(2207,69825900961833),(2208,70730241094255822006304920),(2209,1116991672023973949),(2210,1053941277240696884),(2211,914291204744372322),(2212,116560715833454),(2214,15905824827),(2215,954862081210245142),(2216,10805797016),(2217,1013429226660176027),(2218,16980426854),(2219,66524010586129),(2220,66800678647564632935727268),(2221,6913015815),(2222,571987942693027862),(2223,123157517164638),(2227,495452590436917327),(2228,3431364644477501472797),(2229,3431364644477501513757),(2230,1013430325433819290),(2232,571991241563504671),(2233,117270416530940167951876100),(2234,990912327095541931),(2235,76171071234684674309849242),(2236,8633913994991197044797),(2238,855786745417285800),(2239,9298194958725076189294),(2240,8633895951455629451327),(2242,72544183180941437906690101),(2244,495455339820146730),(2246,1135033558256959558),(2247,9372081025208846090310),(2249,70125667467950870230540484),(2250,1144052852273848373)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2441550 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a22301c7290c05 0x6244514899802e 0x2de43618aa30d4e 0x363c22c8ac120ee) (w 0x2fe422e86010fc2 0x29c457c460194be 0x1aec67e81ef041e 0x18041828201057e)) (q (w 0x138c03b81dd052e 0xebc1d8889909b2 0x180c72487dd07de 0x2a4c1cb81db098a) (w 0x17740b6853f02ce 0x1e2c3c785db0b7e 0x40e2300c7870a26 0x176c2628bb3094a))) (q (q (w 0x12945af8352894b 0x1ca43d08bb3037a 0x13142ee87dd0de6 0x2fe43c585bf0bb6) (w 0x76c3c385130c02 0x29fc63a8344894b 0x12941f78cfd121a 0x18042ee814d0f1e)) (q (w 0xfc448644a58f16 0x18064ec89c113de 0x10a2301c90d1381 0x1292451ca7f0f4e) (w 0x228a252c5db1ab2 0x24341a28b0d1e2e 0x33f4377877505de 0xfbc2ee814d0f1e)))) (q (q (q (w 0x1f747248df300e2 0x31947cc84d90a66 0x167c06281bd1dde 0x494252897d0b32) (w 0x2242df85130f16 0x76c3c385db0bba 0x288c8598a00818b 0x21cc4fd44a5948e)) (q (w 0x129422c8b3d143a 0x12963ee86f308b3 0x11ac186875315ed 0x27644e087091c32) (w 0x25b45118a01149e 0x144e5fc8a4711d2 0x1cac394816d17d9 0x16fe19a8e491b6a))) (q (q (w 0x12960ed878f0949 0x76c22c876d0a25 0x179425284110f1e 0x3aca22cc0c50bfa) (w 0x14cc3ba82ab056a 0x5bc0a583590bc6 0x12962f2912a86b3 0x1d4e06285fd1479)) (q (w 0x816182820504e5 0x11640628ce10ea5 0x16642cf913284e7 0x3b5c54f90890a76) (w 0x2fcc82987d70822 0x9aa22cc7870ff2 0x16642c883a9026a 0x2ed4230820f134e))))) (q (q (q (q (w 0x1bcc3af86632022 0x190c3c387dd0fae 0x4d64ec81db148e 0xc1410780e9010d) (w 0xfbc22e8e550326 0x27043c38125026a 0x15b2043c9d903b6 0x194c7bf8783016a)) (q (w 0x21c0f8832b1cbe 0xa5c2e089d9061a 0x190c4b688e90afe 0xdb450081db148e) (w 0x10442df40879382 0x4d40438a4e826b 0x76c2fe827308b2 0x17943b680c51ef2))) (q (q (w 0x17f42f2912b018a 0x28ea043c78f018a 0x144a043c0870f0e 0x190c58986f31c92) (w 0x291c5008a4f1446 0x239a062c78b03b6 0x432c442802118ee 0xfb403b84d90836)) (q (w 0x44544dc4273a0e2 0x238476d441b9486 0xc343648c61207e 0x29c459d83d5222a) (w 0x116652f90e9202a 0x4cc289c5b10af9 0xd2c84c8353072a 0x104429d90c31c8e)))) (q (q (q (w 0xa5c22c41339c92 0x5bc0ed85c104e6 0x4cc062878b02ce 0x17cc56585db02da) (w 0x26ba139c787010e 0x31413989fd222a 0x17cc6ac857c84e7 0x1bfc23187de88b3)) (q (w 0x261c19c80f11eea 0x386422c85b114da 0xf5418683290192 0x28744fd8a4b1376) (w 0x9cc52088dd12c2 0x297c06281db21d2 0x2b2c2ed816d0266 0x3163c380870be6))) (q (q (w 0x403431a85b122a1 0x4ce3f48acb0be6 0x154c2768c010a7d 0x176c3f481330ab2) (w 0x9ce565816d0be6 0x21c139878f0189 0x15b61fd8a68818b 0x403c255ceb90955)) (q (w 0x176c56581db08b2 0xdb487744598be6 0x1b2436587e10b7f 0x190c8828d69198e) (w 0x106e72990270836 0x378c88286d321dd 0x292c4dd8ed91abe 0x106c729902712c2)))))) (q (q (q (q (q (w 0x76c2e084590b62 0x3142f985db098a 0x1f5a062c0870f16 0x1f4c395853f037e) (w 0x4cc2ac855309da 0x176c56580c50fd2 0x3163c780870be6 0x27b44eb83c5190d)) (q (w 0x294c3f48273059e 0x291452c8a2118ee 0x1e1c06289ff149a 0x2b2c0a6878b03b6) (w 0x176c0448da1010e 0x21e0ed80870be6 0x291a062c37d0699 0x1cd425141339af6))) (q (q (w 0xb3e3c3808704e7 0x411a20dc78b1b4d 0x1e2c167841b0e66 0x9744e84459810e) (w 0x2f2c5fe8a4313ce 0x347c1318de284bb 0x1ccc251cf5b1d4a 0x11643c580870836)) (q (w 0x21cc6df4753859e 0x1bcc66789e51bca 0x21c20d873304ba 0xb3c22c878b0ff2) (w 0x9764fb878703b6 0x1f5c31681c1005d 0x106c399875304ba 0x21c0ed87870ff2)))) (q (q (q (w 0xbe3c784590f16 0x419a12ec6f317e5 0x21c25b87c10f16 0x1c741048246859f) (w 0x28f23a9c08708b3 0x1db6043802f10de 0x1f7e80f86bb0879 0x5c7ad806b0539)) (q (w 0x18b467e87df002a 0x1d4c38e87dd07de 0x18b6043802f0eda 0x1d4c31690a514ed) (w 0x18b63b68087005e 0x21bc0df84a50bb9 0x21c01787530c5a 0x58462c8fe0894b))) (q (q (w 0x2d042ed85dd09c2 0x1c7425287dc8c5b 0xbe3c78087005e 0x1bfc1d983ef1e7d) (w 0x386c43982b50896 0x194c68881f104da 0x1ac31d835d128e 0x98c01f88630042)) (q (w 0x2f2c44f87b11f3e 0x1e745f68287168a 0x12dc1678a9321a2 0x2d0453b878b048e) (w 0xbc62580870be6 0x91e3c381db0d22 0x1d845b589311d49 0x29dc3ee83ef19fa))))) (q (q (q (q (w 0x21c5a084e1029a 0x17cc2ed8acb048e 0x128a131c02f0f16 0x29dc12382630e6a) (w 0xbc3c585f3010e 0x14142df42478f1e 0x3f2c2798b9f1bc6 0x1f74379917f21ae)) (q (w 0x387c14b81bf0b82 0x1e2c3f085b11c42 0x6dc31881db1896 0x13842af8acb048e) (w 0x21c2f98a770bb6 0xbc71b878f005e 0x388449a402f810e 0x1e1c25b87c10f16))) (q (q (w 0x28ea0edc02f010e 0x1eca123c787005e 0x1e2c52c8a5303b6 0x21c71b8787005e) (w 0x16cc2be402f848e 0x31144e0408781aa 0x12f20edc9bb137a 0x2872123c693009e)) (q (w 0x2d9c4d542638d4e 0x2ffc42a89b312ee 0x435c52342cf9922 0x1a848228c0a8947) (w 0x219c68d44a5a042 0x461468f44f399e6 0x1ec425d45bf9d4a 0x1a462868aab002e)))) (q (q (q (w 0x143400c80171721 0x3b5c7cd47538de6 0x1e2c5f9853b0ea6 0x177454984c502da) (w 0x400a3a9c7870bb6 0x40843358a471746 0x15043a5476197f2 0x293c37a90210ec2)) (q (w 0x1d4a3b0ca55148e 0x10447cd47539652 0x16cc00d81188edb 0x17ba08cc02f0b3a) (w 0x45d4719479d8032 0x1f7e5458bf28f67 0x1cc26e808d02e1 0x2a140b080188fc3))) (q (q (w 0x1f8653187e100ee 0x45e242ad1210949 0x1bcc42a90311546 0x1cc0b881bf0fba) (w 0x176c2ee878b098a 0xb3c5c548558ea6 0x19ec2d98687041e 0x15f429c839d04c2)) (q (w 0x215439d84ed1516 0x176c3a987e1003e 0x17743c58c6f2042 0xb3e0178be10f0e) (w 0x176c167816b0ead 0x1e1c2ee878b18de 0x1e2c0df8f9a859f 0x1f7a1cec5dd0f0e))))))) (q (q (q (q (q (q (w 0xb3c03a839d08b6 0x1e2c2ed878718de 0x2fe412e84a4859f 0x13143a98787059e) (w 0x1e2c7ea878b0bb6 0x28f212ec7530f0e 0x17f42f2875320ae 0x1114782425d84ba)) (q (w 0x39433942cf8a72 0x14e43c590c30dd6 0x406c2ed825d17ea 0x15d43c5825d0892) (w 0x2f0212ec78f04ba 0x143426c85550d22 0x18c409b84ba873b 0x13b42a7847d026f))) (q (q (w 0x176c286845b073a 0x17cc2be878f1a72 0x2b2c0b6802f0b5a 0x153c29c8136873b) (w 0x16fc6148f5e826f 0x5b41ce90210ec2 0x1e3c69c81370f16 0x16b42ed857d1596)) (q (w 0x4de017825d0be6 0x403c0df8c3b0fb9 0x2b2c2d6857d026e 0x176c262802f0f16) (w 0xafa09bc25d0be6 0x1bac1d883af14f2 0x5c215fcbf92042 0x98486382bf052a)))) (q (q (q (w 0x1dc3c7804d0616 0x18c4260818b03aa 0x25404b854f0a72 0x4dc22b8bf501ca) (w 0x2b2c3c585db0dd6 0xbc12e85f30b5a 0x4de3c78d3881cb 0x242437884e919c9)) (q (w 0x26fa12ec07300e2 0x12e214ad03514be 0x2df42c98257091a 0x17bc06d90d11be6) (w 0x29dc2d980870afa 0x3ba407284e11682 0xbc2ee878b0bb6 0x29dc0b69062810f))) (q (q (w 0x17743c380e504e6 0xc2e10790d8857f 0x80414286f303de 0x5840df80770fba) (w 0x12f4123802d002e 0xafc5be8257091a 0x3ba42708b4114ee 0x394139878b0bb6)) (q (w 0x34e42be859d0f0e 0xb601785dd010e 0x9cc016816b20c1 0xb62ee80e50f0e) (w 0x21e04984b702e1 0x2fca016c78f0059 0x3942fe87870e6a 0x4344710879c83df))))) (q (q (q (q (w 0x91e072802f0f82 0x44da15fcafb0945 0xdc4802439d812a 0x288c4c689c113b2) (w 0x1f047108014875f 0x2fcc37982be88b7 0xe742b084b908c2 0x17ec017824704ae)) (q (w 0xaf42b781ef0bfa 0x91e3c380e5005a 0x5425c8f250919 0x95c20d87330ac2) (w 0x15e4123801d08b6 0x17ec01781ef0ade 0x39401682bd0bfa 0x3524836402d8f1e))) (q (q (w 0x1cb453b8ef1154a 0x114c07282bd1862 0xe720f7c02f08ae 0x3bc47cd42478f82) (w 0x1e2c2ba827317ce 0x3943c381ef048e 0xbc01684530892 0x2a946a4867a83df)) (q (w 0x1346dc424795d2 0x31ac86f8ca2857b 0x29dc85485dc857f 0x1e1c0f7857504e6) (w 0x21a016c02d01ca 0x21e049873504ba 0x5c79d806b12bd 0x7be68f89351d4a)))) (q (q (q (w 0xd3469b8b470d1d 0x12fc026813b04bb 0x150412b86f3091a 0x18c461887dd159e) (w 0x38840e881bf037a 0x15f40648d3903de 0x2d0404387870b5a 0xbc3c585f314ee)) (q (w 0x7be072802d1596 0x5c02288d720bd 0xc2c8704257968a 0x9cc1ca825c84e7) (w 0x15ec3ee8d970de6 0x30c43188541095a 0x3bc40db81bd050a 0x95c7108e1f011a))) (q (q (w 0x1e1c2d681ef0892 0x17cc53b8b41010e 0xb4565802f0f16 0x4ca043c78f01ca) (w 0x1f7435d824710ca 0x42742248735057e 0x2a4c061816b0afa 0x29dc2d6808702ca)) (q (w 0x1384017878b1596 0x39401685f30bb6 0x21e18182ec805b 0x12d4105822704e1) (w 0xc0c0388dc30eea 0x3d741c781448187 0xe04026822c81cb 0x17943c5912c8267)))))) (q (q (q (q (q (w 0x7be21e866a836f 0x26fc5228bbd1349 0x49633f81248417 0x89e117804d04d9) (w 0x2fe40f786c32115 0x82e566820a83df 0x1dd20f7d03503dd 0x5c425a801d1bba)) (q (w 0xe440f780c30f2a 0x403c2be85b3147a 0x33f420b84131156 0x17743ee83ef05ba) (w 0xbc092878b0bb6 0x1cac04980970f0e 0x1d6401640c3805a 0x7be2d98d9082e3))) (q (q (w 0x30e0618171036d 0x3960eb85b301c9 0x5c6017859d2281 0x2452123c5512325) (w 0x13b402287b10aae 0x5b429f8247002e 0x95e2ed85dd1526 0x270212ec0191131)) (q (w 0x512139c2351562 0x3f4c1c780c90236 0x1544261804d04e6 0x1e2c2d981d704ba) (w 0x3de409a85ff0bca 0x49406185b304ae 0x75e016802f0f0e 0x52c0b782470bc5)))) (q (q (q (w 0xb3c3ae84b884af 0x105454a85e30fae 0x16cc12b81d702da 0x1e1c017802d024a) (w 0x9ce04c83ae83af 0x9ce1398b3b14b1 0x13c870820f0d11 0x138c29c8077097a)) (q (w 0xfbc1d8855109b2 0x1e2c72487dd04ba 0x5b454985db03ae 0x49406185dd02ce) (w 0xafe017802d0f0e 0x5b415f853b04b9 0x1e2c2ed85dd1526 0xfbc22e42bf8186))) (q (q (w 0x7a41de82350766 0x11d402282830416 0x7a602784bd08fa 0x9ac67e820f04e5) (w 0x43d415d82b10766 0x7a418287750d76 0x1794092825d0aa2 0x7a61c88f790bfe)) (q (w 0x1e2c017811904ad 0x2a540f44119805a 0x75c0b880c30f16 0xafc7bc81350232) (w 0x1e1c017802d024a 0x1ca408b825c83d3 0x4d40b8811903d2 0x75c15f85ff1ef2))))) (q (q (q (q (w 0xbc01681250f16 0x3bf208bc0c30f0e 0x1f5c3ee875d0e46 0x403c6f981bf0b26) (w 0x16cc2be824701b6 0x274c8bc8c888233 0x1bcc5ff86011e32 0x30c3c58dcb0fba)) (q (w 0x4d62ee8117029a 0x994183825b069d 0x154429c8775097a 0x1cc0388dc309da) (w 0x13c18287b483af 0x14e403b84bd03d3 0x75c84e855109b2 0xfbc20c8cfd0a7e))) (q (q (w 0x5343c580c30fba 0x34e42be859d119e 0x49408b85db0232 0x1774017802d0f0e) (w 0x29ec3f041d7826a 0x1d7c1ca822904aa 0x1f5c1a9834d0eaa 0x1ca43d0816b037e)) (q (w 0x1674467813503ae 0x177408c8d390afa 0x1e1c01781250bb6 0xb43c583e90186) (w 0xb3c2f140c3822e 0x45c0db80c28233 0x130402690968187 0x2dcc84341178b66)))) (q (q (q (w 0x45c86383ef026b 0x14e413085511fa6 0x1e2c09285db17ea 0x30c2248787005a) (w 0x5ae7248117805e 0x3f8c08d917706b1 0x1f742098eef1fa6 0x3924016878b005e)) (q (w 0x4d45e3802e8237 0x5c43ee83ef0826 0x15dc54a811b01ca 0x39240b585ff1ef2) (w 0x1e1c016878b024a 0xbc06184570892 0x52c0b6889881cb 0x430c39587290bc6))) (q (q (w 0x114c016878b01ca 0x180a072c02f0186 0x2f1c86383ef1fe6 0x4942d984c1009a) (w 0x3943c584490f0e 0x2542ee814d0a72 0x2fd40168551012e 0x46e01780c30bb6)) (q (w 0x15cc67e81e90981 0xfbc0a6845700ee 0xd544518ff0826b 0xbbc1838229069e) (w 0x370c0b287750122 0x2c9c896813500e2 0x45c86383ef0c06 0x15447e9811b119e)))))))) (q (q (q (q (q (q (q (w 0x2fd429c814d012e 0x1e1c09285db0bba 0x1e2c01784530892 0x2e6406180e5005a) (w 0x176a08bc0e50f16 0x39408b90c3036e 0x4352061c78f0186 0x378c4f240e598b2)) (q (w 0x1f7435d8cfd147a 0xbc7fa878b16d6 0x2d04016871d012e 0x30c25b80930bba) (w 0x17fc07241178f1e 0xb40618ff5022e 0x29dc83140e5805e 0xb438e862d01ca))) (q (q (w 0x116401640e58186 0x30c2f2878b2256 0x40ca061c78f01ca 0xbc01680c30fd2) (w 0x38c2017ca09005b 0x15b479f40c38d0e 0x3962b3878106c6 0x45e5068b791425)) (q (w 0x1a0a08dcde513bd 0xe45f841358d0a 0x347c5638d108297 0x5c61e08a8082d7) (w 0x353c54083c10851 0x3d341a941b78bb2 0x2e1c1a941d78696 0xb450741d783ae)))) (q (q (q (w 0xc5414e811683d3 0x284c4ef89c9078a 0xcf208bc3ef0f7a 0x1b2436583a50d5e) (w 0xc541b180dd0f56 0x277c50689c9078a 0x82e464894d1426 0x31211acb6f0ca5)) (q (w 0x1e344d840c5820e 0xbe4360874c848f 0x95e0168a0c84ab 0x1d2a12ec2ad0525) (w 0x427c10542658146 0x4044527420b93be 0x39448888bec84d7 0x8ea139c3350822))) (q (q (w 0x38bc3eb429d83da 0x545d842ad8fba 0x6fc08c85988563 0x2fe433142bf8382) (w 0xbb68a789c8859f 0x121c49284d91ec5 0x3ea47e242f9812a 0xd6634285ba8617)) (q (w 0x12221c7c4c51865 0x29cc4d64391888a 0x288c6a289ca873b 0x23344a889e1143e) (w 0x27246a28a0e8783 0xfa6464894d13be 0x143439c81171de9 0x45e016802f0fc6))))) (q (q (q (q (w 0x1bd43a587b70145 0x282c50786bf18ee 0x106e4648a13141a 0x31142f283bd0f65) (w 0x1fa420d44599672 0xbc3f18117005a 0x287422c8a2288b7 0x1f8c3f4845b143e)) (q (w 0x106c1e0445b805e 0xbc3f187e908b6 0x29621e0c117005a 0x1fa452987e308b2) (w 0x443c1e08a4d005e 0x293452c8a530d7e 0xbc3f187e90782 0x283c54889968783))) (q (q (w 0x284c0168a0d1416 0x1fa41dd8f1b005a 0xb9420b81170fc6 0x45e01783c10f7a) (w 0x105c049809703ad 0x24120ebc7bd05d2 0x284c0f48a0d0d7e 0xf0408b81d7005a)) (q (w 0x45e01787e30fd2 0xbc2cc8e910b21 0x293c8008a4683af 0x3bec0eb846108b2) (w 0x143404981170826 0x7a601787e90fc6 0x1bcc0f48bc31485 0x3bec0eb84610fba)))) (q (q (q (w 0x143404981170826 0x7a601787e90fc6 0x11840f482cf1481 0x3bec3ee86f303ae) (w 0x1f8c04984130a1a 0x284a0f4c117005e 0x170410542cf805a 0x1f8c0f4802d0417)) (q (w 0x40c416741e9805e 0x1ef41728da9077a 0xbc3f487e303d2 0xf041c78efe8783) (w 0x1ef437982e91e3a 0x1fa404981e9082e 0x45e08b802f0fc6 0xbc2ee81192121))) (q (q (w 0x294c22c8a4c8233 0x1f8c08b8a590fd2 0x294c35f910f005e 0x1f8c08b8a4d14b2) (w 0x1f4a08bc02f0fd2 0x3ff43b441e98e72 0x1f5a1e0c6bf1672 0x105c3eb441ba0e6)) (q (w 0x45e08b841a88b3 0xbc6f582eb0fad 0x117658b833a88b7 0x11d601787e3059d) (w 0x14ec29e913b0bb5 0x1fda246c4111c92 0x128e57787d7005a 0x1f5c252c5f71de1)))))) (q (q (q (q (q (w 0x128c3d044ad805e 0xbc6f5811715de 0x2a647bb44a3895a 0xbc01684a310f6) (w 0x11d416784ad022e 0x1bcc3e88c2a8947 0x1afc3d583bd1782 0x6400b88a10042)) (q (w 0x70c01787e9002a 0x3dda0e1c4a3022e 0x45c0e1873f152a 0x70e01787e9005a) (w 0x2ce4689850116e9 0x1afc1b18f451abe 0x23244a68a0f1392 0x39243f4802d0b82))) (q (q (w 0x1cdc01787dd07de 0x12d60518bea895b 0x128a25dc7a51d99 0xb450681c3095a) (w 0x1bd463b8264895b 0x23245058a0f0d7e 0x1fa40e1851d095a 0x2814251802d005e)) (q (w 0x3e720e1c257005a 0x9966a7881d0df6 0x12b62928c090e95 0x70c01686bf0235) (w 0xf1481844bd8946 0x1fa425e84bf93d6 0x12f625181c3005e 0x6400a80171141)))) (q (q (q (w 0x12f4603903089c7 0xbc3f484a30386 0x1236246802e8387 0x179425187e90975) (w 0x12340eb85390bb6 0x4640b682b102de 0x75e0e1802f022e 0x1bcc314838f0bb5)) (q (w 0xafc0de87dd0b26 0x1fa43d282f90562 0x279a08cc119005e 0x12fc35f8de50782) (w 0x75c01787e90232 0x95c0e184a3022e 0x2ce42f28ffa8233 0x70e016909b1eee))) (q (q (w 0x283a0ebc02d1eed 0x70c84d81d71e7a 0x45c251802d0232 0x1e9410541c384ae) (w 0x1e843e941d7805a 0x45c0eb820b97fa 0x45e25181c30232 0x1e943e98f3d1c19)) (q (w 0x45e08c81170946 0x45c08cc02d1421 0x68c0bb8d40822f 0x12dc7108f7682ef) (w 0xb41f441c3805a 0x1f8c3f481c31426 0x75e016802f022e 0x1ef212bc4b704e5))))) (q (q (q (q (w 0x2d140b542738e6a 0x2c4423a416b9dde 0x1f8c12b802d13be 0x75e017811703ae) (w 0x283a12bc019200d 0xb401787e903ae 0x1ccc3f48da483af 0x75c01787e3178a)) (q (w 0x129401741d7822e 0xb422d87d71eee 0x277a0e1c1c3057f 0xb3c01682f99622) (w 0x45c0eb82bf0386 0x1b8448887728387 0xb471a8a0e857f 0x3b7c08b81d70386))) (q (q (w 0x262a08bc11703ae 0x45c08c41c386c2 0xb43c28a12822f 0x451c2f14119822e) (w 0x3d544f489eb0d7e 0x327409f85710de6 0x22c01787e70fa6 0x37920ebc02d022e)) (q (w 0x372c08c81d72042 0x15c43f38ebb03d2 0x4fc7aa808b0f0a 0x82c016802f022e) (w 0x2bbc0f4808b1eaa 0xbc3f3802d027e 0x69419e402d822e 0x1fb4743402f834e)))) (q (q (q (w 0x4666528592822f 0x1e0c40a8ccd1a25 0x2de46c7832307ba 0x7d439e863d167a) (w 0x32c19541d79d62 0x9ba0f4c3710626 0x16a105c2030452 0x98427642cf805a)) (q (w 0xf4c5a4438f888a 0x9147d543c18ffa 0x2abc3a68937053e 0xfa62198470853f) (w 0x116e232846914cd 0x292238c2311571 0x2bf44f340a58d9e 0x6641da447593d6))) (q (q (w 0x3640a041999b6a 0x164a06cc107039a 0x63459641cd8b46 0x12366c08c8e831b) (w 0x1dea251c3fd1399 0x1b0c51544a58ab2 0x30e452e44b79462 0x12f664189d88977)) (q (w 0x430225fcc7113dd 0x281229ecc9f1b02 0x6fc711453f983e 0x27622a7c3b90766) (w 0xb429f45559d36 0x2b9c4e54557942a 0x1c6c7ab86b08ac3 0xf0c0b8456d99a2))))))) (q (q (q (q (q (q (w 0x15ac2b48d9c82e3 0xc343c181930676 0x133438486a08787 0x18dc0cb81d48adf) (w 0x4247d745718c5e 0x1022b9c5a915da 0x106084810505be 0x1e0a082c5a115c1)) (q (w 0x3d9a2bac5650c92 0x3dda2bbc071050e 0xc5c85545798f0e 0x15ee19f83410632) (w 0x138a1d0c3a106a5 0x1145a288d70c7a 0x16a600b8019002a 0x16ee2ad868d0981))) (q (q (w 0x822dfc16b1185 0x2f3433c45ef915a 0x1145a286810bf7 0x17f600b8019002a) (w 0x2b12300cbdf1781 0xef472d460387fa 0x17dc02d87c30ee6 0x15ac64c405b8fda)) (q (w 0xf0c71f840b066e 0x1974330805b12ae 0x64c3e586f30e22 0x1e3468f830d1caa) (w 0x138c30182570dba 0xff43008bcb1cca 0xfc431803506c6 0x1f1400c8017002a)))) (q (q (q (w 0xf0e8318579126a 0x38fc158c2b11f3d 0x347c1b6805b12ae 0x399427186dd0f1a) (w 0x24d43e285fd1796 0x230a02dd0630af2 0x2f3402d460180d2 0x5c5a280150c02)) (q (w 0x16e1e18eef0032 0x2f3433d8ac51795 0x16c0108045168a 0x1a400b80150032) (w 0x2d1400a83c31186 0x16e7778019002e 0xfbc1fe83531185 0x547778b450787))) (q (q (w 0x2f2a300c019002e 0x35b473282570bfa 0xa8c68f42578c02 0x2d141a8835506f6) (w 0xfc43180351dde 0x3a9400c8017002a 0x366c2c5435180b6 0x3c43c08319062e)) (q (w 0x3afc43a4601951e 0x418c66c82b11c7e 0xa8c68f825709c6 0x3a941a8894306c6) (w 0xfc431803500b6 0x24d400c8017002a 0x18040bb42578af2 0x102c21583a5104e))))) (q (q (q (q (w 0x21dc18a83c51ae2 0xd444a1836304ae 0x5401f8863006a 0x2b7c3e68019002e) (w 0x1f2c2fe8bcb0e26 0x15e449a805b1d4a 0x95e1b682a282ef 0x90c0bb816b083d)) (q (w 0x16c75282570f8a 0x218c01f8579126a 0x6400b8015006a 0x6400a87cb0bde) (w 0x10ec269405b802e 0x158c30d8c950b0e 0x2d141e1805a82ef 0x6400b80151dde))) (q (q (w 0x17a42f38d0a80b7 0xfc43187ad0f56 0x16c7db802d12ae 0xac600a80170032) (w 0x179c2ea84f90f51 0xf641da8b49029a 0x207415883bd07ae 0x2d1446b8bcb156e)) (q (w 0x11401f8863006a 0x158c00b8019002a 0x16c7db802d12ae 0x1c41f08c348563) (w 0x5468f82b902e6 0x2b545e54351802e 0x46144578caf0fd2 0xac4271835100d6)))) (q (q (q (w 0x545f683f907f6 0x158c1f78019002e 0x16c7db802d12ae 0x16a431d8bca8563) (w 0x5ac035878306a3 0x5c00a82b10f36 0x255c2b182430032 0x5ae02d8fb7005a)) (q (w 0x3bbc5a283531ea1 0x3dc32f42b187de 0x191c55b8a650ffe 0x218c01a87830c8a) (w 0xb44ab8563007e 0x1ac2bc893506da 0x2fb400c8017002a 0x1e0a1f0c05b1f6e))) (q (q (w 0x158c1f08bcb0b52 0x54035802d12ae 0x16c7db8019002e 0x21dc5f683f907f6) (w 0x5c00c80150562 0x347a158c05b1f6e 0x5ac45b82b10f1a 0x5ae00c8017002a)) (q (w 0x3bbc158cacf20c5 0x54469816b1f3e 0x37c20b5c019002e 0xf8600c8017002a) (w 0x10ee0fa8ccd0f05 0x179c1938e59102a 0x2cec1ea8a7101ba 0xd41b6806b16da)))))) (q (q (q (q (q (w 0x19922d4c03f10c6 0x10a417e8e430592 0x87c29787168bdf 0x10d433386630ba2) (w 0x1e0c18c87fd0866 0x210c0ff8ccd0caa 0x2a1a2fec63b112a 0x21dc5f685fd062e)) (q (w 0x18ec2f783c50f4e 0x138c42d88d71796 0x1b3440a8b491502 0x2d1436b8eb70d86) (w 0x11401f8863006a 0x5c00c85a90486 0xb44ab80dd002a 0xf84752805b1f6e))) (q (q (w 0x17be0b58579126a 0x2fb412188eb0f05 0x20544218de510ee 0x37401f87a90bce) (w 0x218c3d583d702d6 0x418c5678f9f0ac6 0x234c1f08ea50bde 0x3bbc00b8019002a)) (q (w 0x16c7db802d12ae 0x16c1a88fb68bdf 0x17bc1b185be86a3 0xf8475285a906a2) (w 0x24d400c8017002a 0xb44ab82430af2 0x16e0b5805b1f6e 0x366c3fe8d6b1a31)))) (q (q (q (w 0x356c19c80f101ee 0xcec0d886450cd2 0xd94332877f067e 0x38e468f416b8432) (w 0x5431d878300d6 0x234a035c019002e 0x1ac2b18f9f0562 0x255c00c8017002a)) (q (w 0x36ea035ceef005a 0x1c4c33242b18b5a 0xc4c4018cbf0ff6 0x19a219cc77f0622) (w 0xd4658087110a56 0x119444f85a120c5 0x3e7c53285970ffe 0x199c2c281b30e26))) (q (q (w 0xc6457383510f96 0x8441a08ddb0efe 0xd4777821907fa 0x54022803f10c6) (w 0x1ac7db80170032 0x24d402d8d1106ea 0x11c87643e18af2 0x347c15188ca8a57)) (q (w 0xfc43188d30f1e 0x6400b8015006a 0x24d402d8d1106ea 0x1a40358fb70af2) (w 0x3bbc5a283e11186 0xd600c8017002a 0x2f2a01fc3c30f95 0xfa034c0351782))))) (q (q (q (q (w 0x3bbc5a280690de6 0xfe00c8017002a 0x2f02034c2871d7d 0x1c8c5e0406b8de6) (w 0xfc7db80351796 0x1af40358b9a8787 0x235c27183c30042 0x2f2c5a2803f1f6e)) (q (w 0x6400a8045006a 0x5602d8d11002e 0x1af45cd86f904c9 0x5e5bc8b3d0312) (w 0x5200cc097083d 0x23bc4e540218832 0x3b7c00a403593b6 0x1f2416a87cc807f))) (q (q (w 0xec49d890280b7 0x6142c6406b8072 0x7d40038023064e 0x16dc02685ba84cb) (w 0x24642c18cb08787 0x138e1be8cba87c3 0x8ea2bcc7c914b5 0x13f45f545858d02)) (q (w 0x37ec38a87a90b1b 0x2024540889d0dae 0x11f463c45a994ca 0x16fe37988c68b77) (w 0x17be39387250029 0x17f611886811b15 0x2972300cf531ead 0x1dcc35d86dd19f2)))) (q (q (q (w 0x3342301c71b0d02 0x1dc428486298c02 0x18d2324c71b0d62 0x26232fc1cf22b2) (w 0x73c32f89c31d96 0x1aec36f8c590ece 0x297464689f10c92 0x296c17789db06c6)) (q (w 0x337c2848f868133 0x1acc35887710f86 0x94c04c86dd0c16 0xc14340871b04b2) (w 0x1dc204cc5fd0c06 0x19d2129c6df0ab2 0x26638d86810132 0xed212ccbe314b9))) (q (q (w 0x18d40e98fa122a2 0x297464689f104b2 0x154c3b886bb0dba 0x1dc04c8015083e) (w 0xc14181836304a6 0x1c6c52d860305de 0x2662fe89db0d02 0x31a403986810ad9)) (q (w 0x1ac212cc303002a 0x1c6c03982590c52 0x162a12cc3050d02 0x158c26185b71b6e) (w 0x12262308a250912 0x4342c9859b1429 0x19cc02180950912 0x96c358850b09be))))))))) (q (q (q (q (q (q (q (q (w 0x17f44ed86810456 0x9647f48a3300ee 0x1a0433a83050e36 0x314c00a40438e36) (w 0x1c6c12c80770086 0x1dbc3b28303060a 0xed46f289f08087 0x43652e81950316)) (q (w 0x270c0cf80df1429 0x29743d58a71077a 0x54316856c81bf 0x1c6c3ba862b0aa6) (w 0xa440af80de8317 0x18040e7822b0d72 0x58c08680de832b 0x5420f8483008a))) (q (q (w 0x316438d8673032a 0x1aec24689f10dc2 0x10c694822b0316 0xd8c3408d8b041e) (w 0x2f8c2fe89db0fda 0x1a04694818b0d76 0x2643f6804314ba 0x15643ba404594b6)) (q (w 0x26402180450dbe 0x10e51f86810e36 0x19ca022c36313b5 0x23c00a40998d56) (w 0x52046c08d0122 0x262047c72f0e62 0x12e2048c50f1eae 0x3cf204cc47908a6)))) (q (q (q (w 0x191466040df8fd2 0x62e14783b8821b 0x1eb476286d91f15 0x520cacdfb0f56) (w 0x1f5c0e7c4150826 0x1bf4477425995de 0xecc0df841e84b7 0xfbc60b42918772)) (q (w 0x3d94368829e8913 0x12362068e2a853f 0x2a02285c72f18d9 0x62226c7ff089a) (w 0x19041114019812a 0x459c3a5450f8c76 0x1c8400a456d8dfe 0x2bc06846018e3e))) (q (q (w 0x24fa068c12d025e 0x180e40e812f90b2 0x1442314c3811f99 0x232288c2310d02) (w 0xc1c3ba40d781ae 0x3b745fe80148c57 0xf0419746459dbe 0x199a1e0c023114e)) (q (w 0x191e323878303ce 0x1aa2324c6c31341 0x215c43080850c42 0x21232fc52704f6) (w 0x270a344c945120e 0x232347c9f1061e 0x38fc4d940c7818e 0x1a861fb89e28d23))))) (q (q (q (q (w 0x672355cdc91429 0xb8e1718d3f0722 0x52264c4cd0991 0x263a266c7330e6a) (w 0x105400a46af930a 0x1bae24286728d83 0x28fa38fc3fd1385 0x1c52390ca3519ee)) (q (w 0x1fea041c0810106 0x1dfc6e28d05189a 0x3c0c5bd80f90efa 0x2c820b5c36502d6) (w 0x1cbc5e3472b8b42 0x594046473b802a 0x1cee341873a82cb 0xfa39fc61b1f09))) (q (q (w 0x1f9c75d84150826 0x3b7420c803e8ea7 0x1d5638f89aa807f 0x416216dc2db14b9) (w 0x41423abc7c918e6 0x22f45004759985e 0x28023afca55134e 0x4523b0c9a7049a)) (q (w 0x6c0b941158036 0x7600e81728037 0x232056c0ad0119 0x34c046416f82de) (w 0x35606a808c81a7 0x232087c10f0119 0x574046416982d2 0x2360b1808c82bb)))) (q (q (q (w 0x399a0b1c72d0d61 0x181c08b4173805a 0x110e0b48442822f 0x15b22b7c6430add) (w 0x1594072456d8c76 0x18e031829e81cb 0xa7e2af85350b21 0x194c32881f50899)) (q (w 0x2134111444d9002 0x181e3f186448abf 0x18ba322c46108e9 0x1e1c4ef47658ab6) (w 0x10643948f5a8ecf 0x27143ea87d70fa6 0x1e3c88589ee8edf 0x277a3bdc9df0f16))) (q (q (w 0x1dec2f2862f0b5a 0x3d6c57785371ca6 0x1f5c3e9803f0832 0x1dbc2bf89e5138a) (w 0x27ba22cc9c508b2 0x14de3c5878f073a 0x1c143cac3ff0f95 0x1e762008c0c8f37)) (q (w 0x1b441e881fd1b59 0x27ac29b89de8f43 0x1ec66fd90248a6f 0x3e9c11886811d25) (w 0x1ed63c789de8f67 0x1f061b687b7935a 0x1ec2097c183025d 0x41343ce87d190d2)))))) (q (q (q (q (q (w 0x18ec3d683db1d8a 0x277c3c589ef07aa 0x1d144608945120e 0x14dc3e087b5135a) (w 0x1d9c4f6845913e2 0xcbc0c385ea8fab 0x27bc1ea8b3b032a 0x251448389df0f16)) (q (w 0x207428188831182 0x18ec89f8bbd0caa 0x26b44a289072096 0x41343ce87df8486) (w 0x1f043da87d50c76 0x1d9c4f6845913e2 0x2d2456d881c8fab 0x2cec1ed83ff030e))) (q (q (w 0x277c3c589ef04ae 0x1e046ea86550a06 0x241c193832f1b56 0x1f863ce88c1128a) (w 0x27bc3fbc78b13bd 0x1f84430d10910ab 0x1f864d689952096 0x277c3c58b7913dd)) (q (w 0x1f842fe89e910c2 0x11644f885370f82 0x279c4e2876713da 0x18b47ad44598faa) (w 0x11663da84588a6f 0x2072316ceb70f55 0x39523e0c52f0592 0x3aea3eac9c50a7a)))) (q (q (q (w 0x3a42c7403f807e 0x21860e081148b1f 0x218e1fd81c70859 0x1eac60c81891ac5) (w 0x23044a28ef717b2 0x1f842fe8c7090cf 0x27bc88487e913e2 0x1d9c4f6836d0f16)) (q (w 0x11646a8878f135a 0x1e2c3c789ef135a 0x27844e289e513be 0x1d40168f5688b3) (w 0x1acc1078cdf0faa 0x362c668871b0d62 0x2de453889e90d76 0x26b48848a7313d6))) (q (q (w 0xcd43c5878f13de 0x37f443347d593be 0x26b41ed89952096 0x11663ea84588fc3) (w 0x116622c8d6713c9 0x27b23eac5a113c9 0xe72433c76706c6 0x1f8c4f789df0f1e)) (q (w 0x164c77987e913d6 0xe763ea89e50b22 0x1d14322c6450b21 0x2d4c82147d593e2) (w 0x27a4145860103e2 0x43c7ad8233170a 0x164c23084770222 0xe744f88ed10b22))))) (q (q (q (q (w 0x27ac2d0845913ce 0x168422c839d0faa 0x1ed45ff4233938a 0x219c2c980e922ba) (w 0x27c42d08233066a 0x1dba119c9e5073a 0xc8c3d5428b8fd2 0xc8e31d878315ba)) (q (w 0xa2c4f5876f9dee 0x26b475587f713de 0x11644f3863b0f6a 0xb44f1856313ca) (w 0x23123dac23313c2 0x22246fd85eb07b6 0x1a2440487df10be 0xdb43ce87ad032a))) (q (q (w 0x241c6818ec52212 0x27c44f088c1128a 0x8cc3da8f610e8a 0xc8422c89e713da) (w 0x6563db88550ece 0x864121904b0495 0x27141908bff151a 0x8ce3b389ed06de)) (q (w 0x1d9c121865b0d25 0x1884053424b832a 0x27c46c687df014f 0xcd44f2824b0516) (w 0x278c4f6836f0466 0x1d9c0ca865b059e 0x318c4f242338642 0x96c23a89e108c2)))) (q (q (q (w 0x1d9c32d82cf13c6 0x92e0ca868d13d6 0x27844f785630edd 0x92c4f8839d0fee) (w 0x1d9c32d82cf13c6 0x8cc4ca868d13d6 0x27ba119c7b7032a 0x277c3c5878f0fc2)) (q (w 0x8cc4f386870cfe 0x434a0cac48f032a 0x8ce3c589ef0f1e 0x7a4064851312f5) (w 0x1dfc6e984490656 0x23044838dd519a6 0x3972125c76713da 0x1e9c19783270166))) (q (q (w 0x26548258e5f0496 0x1e2c4f788c1120e 0x6544ee878f135a 0x374c329424b8bca) (w 0x237c19587a7015e 0x3dc37589e084b7 0x33343c18dd3015a 0x8ac19f825b03ea)) (q (w 0x362c4e28bff041e 0x241c12586810bfa 0x20544f2876713da 0x1e3c4d683db1692) (w 0x27bc2f488c10bce 0x8cc38d89450f16 0x26542fe89c484b7 0x27a412d836f06ba))))))) (q (q (q (q (q (q (w 0x23044a2890703ae 0x1d9c4f6878f135a 0x277c119878b13de 0x2d241ee91688467) (w 0x2654825824b1bfa 0x26b41ed88c1128a 0x92e3c589ef0f1e 0x92c4f585fd0a79)) (q (w 0x27a41b68a7304ae 0x251448389e503ae 0x27c43c789ad1182 0x27bc11989e3005a) (w 0x277c3b389ed0f16 0x92e1fe82568467 0x39ca119c2330ef5 0x16440c9846107de))) (q (q (w 0x2784567859b01d2 0x26b418687830ac6 0x18ec3b389ed0f1e 0x27944ef823313ce) (w 0x354212dc02d13c6 0x1e2c4f7825b0516 0x27944ef878f135a 0xf7462487ac84b7)) (q (w 0xe763888ac28517 0x11661ae830d0815 0xcac01181fb0441 0x200c8848e4488eb) (w 0x11d405a84970896 0x383c40a884b1d8a 0x37ec248806510fe 0xf6c1ce87b108b2)))) (q (q (q (w 0x26b448389451182 0x6544ee8af70f1e 0x27bc12d89f10f06 0x18ec3b389ed0f16) (w 0x11d64ef823313ce 0x203c1b783711a59 0x19443f8e0f102a 0x6544ee8dfb0922)) (q (w 0x230411989e707b6 0x96c4f889ef128a 0x277c3c5878f135a 0x2afa289c76713da) (w 0x88440181fb0896 0x144c23a83110626 0x20544258ec515ee 0xe743d884591bf6))) (q (q (w 0xf6c0ca89dd0c76 0x2514460823313ce 0x96c4f889ef120e 0x277c3c5878f135a) (w 0x195223ac76713da 0x124c401851383ea 0x3a4094812d0196 0x2c942ca897b1e2e)) (q (w 0x119423589e10b36 0x11644e2847508c2 0x241c40a87b11c9e 0x37ec4f288c1128a) (w 0xe743c789ad07b6 0x96c4f8878b13de 0x277c11989e70c76 0x1d9c4f6819513ba))))) (q (q (q (q (w 0x3fa414085368253 0x36847e586f30d66 0x278c5a08a770916 0x31643d685e50bd2) (w 0x27a4094817507ba 0x279412d8f6103ae 0x27bc4d6823313ce 0x241c4ef878b0f1e)) (q (w 0x4a60ca88c1128a 0x1f420cace930695 0x1c4471442339d8a 0x121c2c8425b9602) (w 0x7222cc59b0503 0x6a00ed0fd037a 0x261a00ec01d037a 0x3c7c56641bd8d86))) (q (q (w 0x11d6324837506d2 0xdd41b488f51599 0x27ea23ac475134e 0x1b0c50e448b8d86) (w 0x14de3128ed48927 0x1b644b087b11481 0x1b6454146898d86 0x121c02046938d86)) (q (w 0xc5c3254041890a 0x44416f810e8c97 0x43a3b7c485090e 0x2902375c5ef0dd6) (w 0x1014413477b8d86 0x248c4b08a4113d2 0x5b48b644058d86 0x30c25387748f6b)))) (q (q (q (w 0x542f782dd045a 0x19fc60b8ad10382 0x1fca061c2311efa 0x1dd43b9855b1d1e) (w 0x19fc00a85ef0606 0x30c1c182311efa 0xc0e463891c845b 0x1a4c253c0e916e1)) (q (w 0xfbc1ff86231696 0x2cec28287cb0f92 0xdec8a28381037a 0x1aec11681a10186) (w 0x1c8c3d284bb0de6 0x124a061c91d0606 0x413a061c0c308e2 0x8b623f85950b42))) (q (q (w 0x2e3411681110dd5 0x8b648e867f08fe 0x1bae48e85ef18f1 0x19fc82782b11e9d) (w 0x1bac083804f123a 0x43f456542b18186 0x17cc31881b905be 0x158c7a784b70b5a)) (q (w 0x24742ad867f0f4a 0x1bae074858b209e 0x1ede6e08b2f0c5d 0x118423e84790dd5) (w 0xac611684930562 0x16d43f787870f6d 0xe8425d46eb8ab6 0x247437987230ce2)))))) (q (q (q (q (q (w 0x18c23dbc2b10f4a 0x10b425b81c50be6 0x39d41a647d19c7e 0x3d3c2d687d107de) (w 0x1dd43f482ef0976 0x1aec37587b70ee2 0x124c3d284750cfe 0x30c02782b1045a)) (q (w 0x122c827891d0ab6 0x1fbc1c28d068dd7 0x1794069910c870b 0x7442078631028a) (w 0xd341a7823715d2 0x413c2db855b0562 0x2eac31847b7923a 0x1f468a283d503a2))) (q (q (w 0x1f442f78f4b0029 0x16dc2ad867f0d76 0x33544f447d1923a 0xeda3eac3d50d86) (w 0xaac15a87d502d2 0x19c400a8775060e 0x1f4460983530472 0x2b343db837d228a)) (q (w 0x1bac827855b070a 0x192448e867f0d76 0x122c15887a50186 0x38fc78284b6870b) (w 0xfbc20c81bf0976 0xac41168493069a 0x17ec25d41bf8f4a 0xac61f784190686)))) (q (q (q (w 0x37421482f10d25 0x12fc63983f70c46 0xd1428287a70f4a 0x12ec3918fda85e3) (w 0x11d4324891d05e2 0x8b424987a50186 0xac422182f18342 0x19fc5c687a5037e)) (q (w 0x117c00a41bf923a 0x19fc1c281bf0bde 0xbc20dfc91d0916 0x413c45f8bf507d6) (w 0x474477804f096e 0x1c9c379837f0186 0x1c8c25d822d0926 0x247423c867f0ce6))) (q (q (w 0x2647a740c38f4a 0x6f4827855b0b6e 0x6fc48e867f0186 0x1c942dd40c38916) (w 0x247424580c3037f 0x12dc3da90a28187 0x1f2c477904f07de 0x12ec2f786f30d86)) (q (w 0x8b63d2891d0e46 0x44437986710741 0x12ec2f7822d0926 0xac63d2891d0e46) (w 0x8b424981110b31 0x8b6158891d0bde 0xac634082310cf1 0x44469f90491e9d))))) (q (q (q (q (w 0x1664116904f171e 0x14148b8869285e3 0x3741a28adf0f4e 0x247434087a508ea) (w 0x105c20684bb0cea 0x8b43d282c10472 0x166c7a7434387de 0xd1682781110b26)) (q (w 0xbc42438343002a 0xdfe0bf86928687 0x1f3409684ff2252 0x11c7cb849b15be) (w 0x1a040de8acd0c92 0x1dbc08583550cfa 0xd4c1a582c101d2 0x1e941a28ced002a))) (q (q (w 0x121c23080c3123a 0xdfa1a2c34305e2 0x4b468b84ff15ca 0x19240238f970936) (w 0x19f434081bd159a 0x3a43b7810b06aa 0x541a9834b0582 0x30c48e87a519da)) (q (w 0xd0c178848708c2 0x398c24d437f868a 0x12fa1c2c047049e 0x45141ea83f70886) (w 0x1e941c281bd09c6 0xd341aa891d0d76 0x30c0888353041e 0x304c1a28461045a)))) (q (q (q (w 0xd4c11886490cde 0x12141a1837f0222 0x1f7425d42f185e2 0x8b43d2834305e2) (w 0x1f4c3f4904e85e3 0xd161168343923a 0x1a4a116c22d0605 0x128456f87cb0e1e)) (q (w 0x2cec28287a501ba 0x17a456d86928607 0x31521bfc5050ac6 0x2cec282869303f6) (w 0x257c65c8eda870b 0xe142338ab50f02 0x141418183ff06fe 0xc0e3ce8b3b19d6))) (q (q (w 0xdfe8a2878f1e9d 0x8b432484750606 0x1e941a284bb0186 0x2a52061c2f10926) (w 0x10cc24e42f18e46 0x88c70782490936 0x2a0441187fd10fa 0x122a01dc03b1692)) (q (w 0xc6418b803b1ace 0x102c249842d1d9e 0x1a4c3ce8e4f0366 0x2c6c36b891d0e8a) (w 0x2b7c82783630cb6 0x30c25e8ae72302 0x10d424e403b8f4a 0x189c08285d50916)))))))) (q (q (q (q (q (w 0x72c09180f10926 0x1ff40ac80e90f4e 0xc5c7678429085a 0xb243c083150632) (w 0x20403f8ddf05a6 0x1f2c82783630076 0x12f4573918115be 0x222c41987a50186)) (q (w 0x21f4707883b1692 0x24743a28b1b1502 0x12f41b18eb70dae 0xee06191810f4a) (w 0xec03c807b0d25 0x30c8c086d715be 0x1fe17e842c8077 0xd8c8c080dd0075))) (q (q (w 0xee3d280c3097a 0xec25d87230685 0x2b3201dc91d0f4a 0x24743d2803b153a) (w 0x19d41078e54820b 0x41425d867d2302 0x1e248a280c3097a 0x1e9401d8acd123a)) (q (w 0x1bcc8c087ca8077 0x247401d87230976 0x1dec01dc7a50186 0x4162f48c4e8187) (w 0x1a220d9c6051d0d 0x2fe4061915b1636 0x3540a342498076 0x3d3c2cf85908607)))) (q (q (q (w 0x1e1c09f4343837a 0xe163c38f4e868b 0xf541d0c78f2289 0x10b21dbc7ad1e9e) (w 0x10040e387cd1686 0x2a043d88ec510b6 0x1b5c48e874512c2 0xddc1ce915b1636)) (q (w 0x1e941c28acd17f2 0xe821f5c0c30076 0x1e941c28acd06da 0x7240c38b2a8743) (w 0x1b6420083eb0466 0xe743e487070f9a 0x456c58d891d0e8a 0xec6308bf90186))) (q (q (w 0x5cc82743eb8f4e 0x1f3420086928887 0x1b5c2f485c300b6 0x117c4be84b688bf) (w 0x2fe422184bb073a 0x1e941db85e50186 0x1012221c48f0076 0x35c484683f722e2)) (q (w 0x30c8ad8b1b073a 0x447c01d8c6117f2 0x15043798530880b 0x18bc71e869308c2) (w 0xfbc1f983f50b22 0x172c82783a50fd2 0x12dc2f485c30b92 0x447c20284bb005a))))) (q (q (q (q (w 0x1b5c48e83a10886 0x17942bf87810f4a 0xede7a783b70f4e 0x377c06e8eb71505) (w 0x46041ce8b610816 0x1e040618bf90dae 0x2b3401d84bd06c6 0x1642202c7a5070a)) (q (w 0x2b3c3f484439de6 0x101425d8f4f209e 0xede3d2891d076e 0x1eb402483770465) (w 0x1fec87683d9101e 0x1e7436c8cbf0f62 0x199c25d82d3073a 0xb404e915b1626))) (q (q (w 0x158c2b28567096e 0x24743a2849308d6 0x2b340618bf91636 0x8ce01d87a5070a) (w 0x198a202c40122e1 0x413a22fc66705a6 0x8cc1db8f4f0b36 0x169477985928467)) (q (w 0x24743f481bd0686 0x87c25e4343a09e 0x68420c84690d26 0x5406e86630cca) (w 0x106c79e83ef0de6 0xd0c1bb8f730fa6 0x2b340618bf90dae 0x1fa43d2803b070a)))) (q (q (q (w 0x10aa1a1c91d209e 0xfbc1ec81c906ee 0x18743ec86930296 0x2cfc37983370172) (w 0x2c4c55d845f1026 0x124c2358783013a 0x12dc82787e90686 0x2fe436b891d005a)) (q (w 0x1e941c28acd0186 0x10fa1a1c2330076 0x21443ff84d50896 0x204c6238a650172) (w 0x191c22f8b850f3a 0x35bc3c18d03013a 0x2c6c36b849308d6 0x8cc01d80c317f2))) (w 0x2761a187a50976 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(6,14942159955973048942596),(7,120409275457690),(8,9445854494552153841833),(9,968378385838825631),(10,13825851550),(11,64636246876048781227011008452490215428),(12,139651869827254),(13,981874339568910491),(14,119857237680279),(16,1148531167496429742),(17,30789882634260),(22,2089179),(23,252231819058225183),(24,12080996517),(25,14832082997),(26,9371909859827650355254),(29,128658363621485),(31,9445881520549239988407),(32,72846340961481333786484887),(33,76775940216086230847529086),(34,1144014369366941753),(36,145138219417609),(37,145140366901257),(39,11275534473),(40,13423018121),(41,13423149193),(45,8523595823),(49,279807698138767307039261720580),(50,15089778950057228369924),(51,71637525696214962529476771),(52,1058469622188564651),(53,100059316658183),(54,1148594558451811162241908863297452767048679428),(55,188186834760201105790816354310),(59,13691617436),(63,752701396096108908766397005856),(65,13503521126143666995231),(66,14942214005766452543494),(67,72846562137745039782396073),(68,126457461932231),(69,136903896236219),(70,873801142919995547),(71,131407411994782),(72,8744815164409612288203),(76,70126220906305177406480579),(77,60480052191273),(78,1053959968938369097),(81,4612172451722599923716),(82,14315182367881767813124),(83,8523571231),(84,11216124833512066236456),(85,59927142178848),(86,13020446739),(96,106663500767381),(97,128651249950822),(98,855784546662342809),(99,873787398487720084),(103,1243008891927830546),(104,83417947822950443213070344),(105,873797844385079445),(106,959373384130699413),(107,873797844385112213),(108,55617340025842873998188680),(110,68723637944349),(111,140203907621071),(112,62129655570479),(113,116558635663509),(114,2454426603987143997079677082664964),(115,954862087519273109),(125,84023812842954239150112792),(126,10256777031044749778962),(127,10256777044239291965458),(128,873787398823288983),(129,873798943896707223),(130,68725584076829),(134,56630956286002),(135,968380584794800279),(137,127558852403371),(138,963859941059395735),(139,1139543211977121993),(140,972895730837864601),(141,116560715817068),(146,1117025214377189577),(148,1523770),(151,960675323839768947415509696541),(153,72846340826355751168843929),(154,1121525515335098537),(155,117108391477397),(156,1058448727910678691),(159,136904634491092),(165,193134968324319696343904960528),(169,15121510078609214046209153087049875460),(174,873787398823321755),(177,1148547663124029642),(178,986394981894955163),(180,873801142920011931),(181,2454426603986664278143271079821316),(183,986394983572717723),(184,14499483149046451929092),(185,9408852905719825391799),(187,30144887511564824690213226255147734679344860233734),(197,1058449279075770522),(198,9445818460808339390639),(201,544969643463712790),(202,1044962119492493478),(204,9298014799895232462997),(206,1058472919582498986),(217,9445818456958840676524),(219,534942657727371861212458492072659976765444),(222,1053925884077907992),(223,132506654990537),(225,1116976278525124663),(229,1297054836638056472),(230,136904298913942),(231,140201558532283),(234,88521290514584),(235,4612167932725648474116),(236,123156108132504),(237,9298240005715123470388),(244,544964694386090003),(247,70125556755956282309288089),(249,103366643802266),(255,10773132750418941878306),(258,72846340749793457857699976),(259,56826302738952798155849876),(260,1085498367852109997),(261,70124486763725866201800840),(262,98967590600869),(264,69822679687203),(272,10846928735012546469922),(273,10847144907794660253730),(274,10847144912193109418018),(275,574474001110883039772300050585),(278,8634116658626649104493),(282,486442639986982957),(285,819750800968704162),(286,1035923583082487970),(287,1297054836503805975),(288,1080992567657488495),(291,16980279348),(292,70726846483460410986184732),(293,314474553374709339941435916292),(294,4464440851153048338457),(297,77380144857965714686615757),(298,62129789820973),(299,314474553374740865138827509764),(300,140754603008187),(301,69825901379663),(302,1053937981793280162),(303,74962256325246107747139769),(304,127558852665547),(305,70730056140361996006146090),(306,1541601795182038897289613988200452),(307,846779545894019226),(309,9298212923639522451494),(313,140203504623791),(318,737844302162181460226912567322),(319,1044962120767660190),(320,127008090284239),(325,562980743304069149),(328,9371792768990950310058),(330,136351657132089),(334,819750801170038951),(335,8855410051111624212680),(337,314474551197998042843336196100),(342,9408974521053182951614),(343,963872586918969395),(344,8892402627246200119465),(348,8633932013241286017178),(350,4706088545755149215797724698714265),(351,9445818464107142906029),(357,1342104577746755623),(359,136355080093915),(365,1144052856032034879),(367,8892375605648972603550),(369,4827795387310923906688518142222511),(374,954863188640776214),(376,1148550411634303135),(380,116560715817073),(382,11216124826914795126824),(383,307037240588836579333829165060),(384,8523409190180558913694),(385,534854479429344209761427701896),(387,97318457409704),(388,72544109294885952004866184),(389,9408915964910835785887),(399,17047724158),(401,4612194984565821554741),(411,3800470677032324751383),(412,172880557788473843421422762808845055082500),(417,1148546556229427273),(418,16711991515),(420,8781690619464139595927),(424,69825901223974),(428,136904701305001),(431,98967321255991),(435,1148557009173774388),(441,328789163828871193),(447,128651249950772),(450,136904902156397),(453,131955623936125),(455,8634121188616904990919),(456,963883583579685063),(460,77380144857966262831407275),(462,572013784102199369),(464,1053959419182555193),(468,5030532812734094830307495147503768),(471,623986464046606615544415068198),(480,12629004737655845798162287412828487684),(481,8892344063958369771673),(483,544967994061987881),(486,117111814348852),(493,8389042221),(496,4685864853523499778103),(498,9150512907099087233144),(499,112712626946228),(500,12027664488512367419461),(501,4746398321807423042348208733224985),(514,69823015354399),(516,69826572116015),(517,571987942693027871),(540,45084607799346),(541,982954013232718636370347737092),(542,102266662002796),(545,1153061706836664471),(550,7971254385303482668233657216450564),(552,1459208065542299714),(556,1040455223410860239),(557,17115291237433247915540746219387142148),(558,71939646596686239668559922),(559,56631426072623),(561,47833655304214),(563,572004986935435337),(568,1040449724912951465),(569,12027736550504854511682),(570,1135035760232996921),(580,1040432681274646591),(581,1053952272356974664),(582,1058448729051619482),(584,69827377897575),(592,76170960283963565030178869),(593,981884782848458815),(594,633898146602654643769402818728),(595,83016684904473),(596,128107534688406),(597,9408920470160737034395),(598,4169459615996836462671),(599,544969643732148272),(600,131953878605916),(602,37783101313549465609904132),(603,1135035763588440154),(605,1144052859521712237),(606,1135035761172521014),(612,17780270328602092265278209970992627716),(614,140203773485214),(625,968378385771700377),(633,405366852450582597),(645,1058472920455176358),(646,140203236221103),(647,1324112719359836199),(648,1085494516138827945),(649,53880633597987),(652,69826572542026),(658,62129655504975),(661,18610774149698310685740261735707836422),(667,69824827506719),(670,139650460467263),(671,119861130461267),(676,1513254010252525640),(677,1513271052884099148),(679,9372022453122037629098),(682,1135009372893061174),(683,117661972283475),(686,1008921229322191048),(687,14905428604010761609250),(688,963870384339009622),(694,62129655570511),(695,486447590541058127),(696,9445746394416664527000),(697,1085494518219350169),(698,58829711106098),(699,1139541563380555949),(700,1144050652847915102),(701,17115575191170722128275004544134545412),(706,72846377854951337586122914),(710,508966137762521129),(711,680095226618593350),(723,62129789820969),(724,1393947677892929929026763587673617372406661124),(733,1085498367583838409),(735,1085494516071604335),(748,4161208337),(752,6641584533402626654260),(759,132507192058014),(766,1085496718316200105),(768,132507192090782),(769,152459461570622573969123243484194915090438),(770,123709890928812),(771,1148557008972816567),(773,139103322218668),(774,8523364145387923792055),(775,1135030266232520916),(776,129758144053359),(777,1080992565509857332),(788,7010586999661312336025),(789,596759038729728515202618851496),(790,562984042308763693),(796,68726724861989),(802,72544035652047386371416122),(803,56630352330787),(805,58829375463459),(815,172879228499638258845803380607088704225286),(821,9297969753449839820898),(833,1058473471284469929),(839,1144016572014116915),(840,7896017181305710559284),(841,579393721339162456438645964828),(846,140754603040999),(847,90069069184355891866329122),(848,981886981871714367),(852,1486240109874995269),(853,1144030866068389951),(855,9372081028507381202968),(864,1148531167496462510),(874,16980017204),(881,139104127639708),(884,131956428742765),(886,1071985916682657962),(911,1144013265626914868),(912,1144042963649429615),(917,1013428127551529110),(925,8671014676764122488990),(926,7181082669),(927,7896026188505233973311),(928,1008908583327432791),(929,968380583385440407),(937,1148554809949561019),(938,1144014372990345268),(939,1080990366889402462),(940,9298239981522109980775),(941,116559507316789),(943,76171181973689311363891225),(944,623982232289476911651101114393),(945,8389410861),(946,9445818456959310561481),(947,16711630906),(948,508966138702258250),(949,38388006706510021322129412),(950,77078319276470423518666935),(970,8523726895),(973,8523751471),(974,8523538463),(975,1144052859925217504),(976,62126165499949),(984,21104029989325219710870354255985819652),(985,8892371076209278623913),(988,144294678647088453969743795054987790475282),(989,1085496715363410095),(990,140203705950383),(992,117572131562575955409108998),(999,69826371051551),(1005,47832715681817),(1019,16980066362),(1021,14610172612439680614406),(1022,14351864145614343290884),(1023,14499438098204019703812),(1024,1769969080590188548),(1025,14647012050793696116740),(1026,14794586003383372529668),(1027,14794631044877875544068),(1028,15089787958356128956422),(1031,3252489),(1032,76170222661923889081729077),(1033,463918595878494230),(1034,14610163604140780027908),(1035,14794640053176776130566),(1036,14942204997467551956996),(1037,122103647846613067556470802),(1038,14351918195407746891782),(1039,144294678647088453969743795054987723317266),(1040,7584178212),(1041,3186983),(1042,3186987),(1043,235235811468354868127023104006),(1044,2367765),(1045,3252501),(1047,3252503),(1049,3186971),(1050,3219739),(1056,3219749),(1057,3252517),(1059,3219755),(1061,3252519),(1063,3350823),(1064,3219787),(1065,3219805),(1070,3285297),(1072,963875334557728919),(1073,252231818923991065),(1074,7248601156),(1077,3252549),(1079,140204713058539),(1080,3252551),(1081,60480052453449),(1088,1085497268340482223),(1091,9445872506202152861883),(1095,7896062248093343768728),(1096,10201006085),(1098,3187055),(1106,1144052859925217492),(1107,30789882716180),(1108,16107577515),(1112,76171181910645516604006524),(1113,47834259382294),(1117,101553901260615070033190937),(1122,752701397239825061232456826909),(1123,1085498367583641769),(1127,117658147291287),(1131,1148547113099509926),(1133,14462675240287337824262),(1135,544968543952085028),(1137,1062978720179380399),(1141,10773384958046126833704),(1143,69826371084375),(1144,2555858464789129534723152861593606),(1145,59380540481577),(1148,130857655943341),(1150,508939747201572905),(1152,3959857193),(1158,9297996750854187032602),(1164,69825297080375),(1166,131957099831405),(1168,7248633924),(1172,102266796236894),(1174,1062978717293699247),(1179,7248076835),(1181,252231819259592726),(1183,91882494631631095138156576),(1189,32439351566358),(1191,855785096552456355),(1193,3209985700644520247315),(1197,1071986469458370723),(1201,69822679785510),(1203,968374537346662553),(1205,1148520721666203814),(1207,32989040255012),(1209,828762947891224686),(1210,92369178271801),(1212,1035946675981082824),(1328,100066833408057),(1330,14462598659850004201478),(1335,127008090284233),(1336,8389492789),(1337,8389533749),(1338,69826370822199),(1344,14499483139698522718212),(1351,3210012722792375926809),(1354,140203705983135),(1355,8301940156211544694937),(1356,140204713058511),(1357,9445818456959310553289),(1360,968387181864665239),(1361,68726859587658),(1363,62129789820970),(1364,1071985917487964323),(1366,8523726907),(1367,7248601124),(1369,562982392772861988),(1371,56630956449871),(1374,30789882757125),(1375,6912770084),(1378,69826572509246),(1380,279255616047169578),(1381,123709756711066),(1382,1135043461243666541),(1383,123709488275606),(1384,1040432681274646678),(1385,127008023011478),(1386,1153061708514517182),(1387,8389361723),(1388,69826572378191),(1389,69824827506767),(1390,68727060881444),(1391,8523472958),(1393,139104396091548),(1394,8523489359),(1395,8523595831),(1396,113262516822174),(1397,1040432131384615062),(1398,1085498367583903945),(1399,140754603008207),(1400,1148521271623344282),(1401,1071984270166646953),(1402,69826572509222),(1403,6912786470),(1405,7382818886),(1406,69826572509254),(1407,1884165),(1409,8389533788),(1410,562984042040238121),(1411,140204444623083),(1412,62129789821008),(1413,101167350997015),(1414,562984042241630234),(1415,68727060521013),(1416,8389533755),(1417,495452590436966473),(1418,495454789795766345),(1420,8523726903),(1421,128651249950725),(1422,8523287544602980450359),(1423,1085495069049020623),(1425,8301994198856041676852),(1430,77380144830941916288123055),(1433,70126220762173494508462216),(1434,3187019),(1435,2576143350272859703850055873200134),(1437,8389361717),(1438,8389484636),(1439,463922444504809545),(1443,68727060938832),(1444,14315015698961427202052),(1445,1040435979809530006),(1446,1071983718397690025),(1447,140204712927422),(1448,140204713058494),(1450,66524413337636),(1451,140754602647735),(1452,14430027799),(1453,32439284441120),(1454,265743167897444377),(1456,69826169856055),(1457,817073675336435017756311044138),(1458,9297978736455677550614),(1460,30789345779744),(1462,279253966779727917),(1463,34088618926117),(1464,29139004497942),(1466,7584178244),(1467,53881573171255),(1468,8389484604),(1469,463924642386993193),(1471,59380205199433),(1472,69826169856038),(1473,9150409311109021220904),(1474,69826169856070),(1478,1044962120432017571),(1481,12818833502),(1483,69826572542046),(1485,62129789829161),(1486,24483441382610166218039332),(1488,544964695325745172),(1490,508937546970218504),(1492,270246767524913172),(1493,14832083004),(1494,34088820318234),(1495,60480052191267),(1498,495452590436704297),(1499,1121528813467279513),(1500,127008090284227),(1501,53880633597993),(1503,56630352207925),(1508,6044420523312590522178867751460883),(1510,16040058942),(1511,8560262141533687939208),(1512,1071984270166532259),(1513,14428987415),(1514,140204713058535),(1515,123157382930540),(1518,16980508784),(1520,127008023158985),(1522,58830784749615),(1524,14832083003),(1525,62129655382057),(1527,270248416993779748),(1531,53881573171253),(1532,15705358435),(1533,118210789105823),(1535,102266796671027),(1536,1153061708514156719),(1537,970579147049783329211019296774),(1538,32439351566374),(1543,69824827285535),(1544,463922444504735766),(1545,1040435979809480854),(1546,571990141984759834),(1547,1040435979876753577),(1548,1459225657996804132),(1549,7382818854),(1550,1135039063197188132),(1552,131955623436397),(1553,1058459725174702275),(1554,9150670558378034102452),(1555,1040435979876753583),(1556,12684599404),(1558,1058450378654703779),(1559,17114316911),(1560,140203505017022),(1563,855787295844130979),(1566,128657088454765),(1567,1058449279075852442),(1568,14429634631),(1569,7932991695211343527974),(1571,69825095983174),(1574,499930348655099951),(1576,1067481766225600674),(1577,1071986469458534605),(1578,562980743303954461),(1579,1139539911093215405),(1580,132507057873052),(1581,117661971996755),(1582,954863187835805735),(1583,981901275522916439),(1584,4026990609),(1586,100065961246871),(1587,72846340934452039373889689),(1593,8523595835),(1596,1085498367583789254),(1597,1085498367852232860),(1598,8892402629444485013660),(1600,1053968768856744030),(1603,32989308706842),(1605,1071985916682657955),(1609,98967321780281),(1610,127961291594075644193300841144209903845382),(1611,15436775523),(1612,1237808428613900994150928904167164654137769990),(1613,58830784667689),(1616,3468397758508429402131),(1619,1024045),(1620,7181320242),(1621,21103076649220553042591711637287256068),(1622,21103746045484012737152831666322980868),(1623,58830784970802),(1624,571989592027619350),(1625,62129789599785),(1626,15121652085187000624538223610226065412),(1627,572015983460802601),(1628,29140413947945),(1629,968378385838825625),(1630,544997681480040489),(1631,2089281327771039405301756061679620),(1633,118761685704857),(1634,569483248557709473859642834972),(1635,8855491096657825472564),(1636,69825297080351),(1637,2515296122368746694291070814126084),(1638,14647124667723489001476),(1640,1085496718383702214),(1641,59378191736873),(1642,544968544220520489),(1643,495454789460140074),(1644,8892389092256921264297),(1645,1144042963649331311),(1646,2693476862731758125081),(1647,102266125508775),(1649,128657222557782),(1651,851265545885409330),(1652,1252047979033092119),(1654,8523364145387386757278),(1655,13355565159),(1656,14497275927),(1658,14462675234789779685392),(1661,2072800),(1662,12819267636),(1663,9372026982009962094644),(1664,128654940856372),(1666,61028734484559),(1668,9371999958213174616116),(1670,51682885197843),(1671,9150639029325103300719),(1673,28110846062271158846357508),(1674,14499546182396724600850),(1676,3800313036750172004360),(1677,1486237360290619461),(1678,1080990368634232943),(1681,51682885541955),(1682,8389091373),(1683,68726389317673),(1684,132506654728361),(1685,1080966173539827820),(1687,1144046262452748456),(1689,418867204697006109),(1690,12027736550504854511635),(1693,932356736383549611),(1694,30789882683399),(1695,1071983718196240559),(1697,6693457640906494178224127781388314),(1699,1053954476615459010),(1701,136904701567177),(1702,563012083210625065),(1703,2292105426830165765949484571869188),(1705,51682885574723),(1706,563016477834649641),(1707,32643985853457485873356828),(1708,13624737989),(1709,60480052076579),(1710,499930348118155272),(1711,8389533741),(1712,314474553079723567647203311620),(1714,495452590168531014),(1715,127008694264009),(1718,69826572542014),(1719,5839142919),(1720,314474552267922711566639742980),(1721,7584202769),(1722,62129588052009),(1723,117661368910023),(1724,508940846780317743),(1726,69826572410959),(1727,16712073328),(1729,1342130966160039973),(1730,10182859463005369966610),(1731,737844302235972945069583220773),(1732,69826371084367),(1733,1085496718383702182),(1734,69825901322319),(1735,6577430605),(1737,270246767524782099),(1738,252231819058339862),(1740,62129789821002),(1741,2089303612203088261587729672962052),(1743,810731503931039768),(1744,123709488275654),(1745,5503361059),(1748,1148521271623344298),(1749,445889352217042980),(1750,486421748863377444),(1751,1260139118661004613611700301475312683729420294),(1752,963140926683791400864667795462),(1753,572004985123258393),(1754,104466155413658),(1756,574473699433001613256558190728),(1758,1035926878462722105),(1763,118761685704863),(1766,8302025743848535466137),(1767,69825095983159),(1768,508937546970218532),(1769,1751954682080706564),(1770,59380205002793),(1771,1085496718316462281),(1772,53882177380402),(1775,571987942693027887),(1776,30789882757165),(1777,68726724976693),(1778,8389492795),(1779,4169450580208131653679),(1780,213307940339721),(1781,140204713033953),(1782,34088618950685),(1783,562982392571445274),(1786,572013783632502857),(1787,4685725226541284319257),(1788,698225990808482368784529850389),(1789,8389451853),(1790,68724644552745),(1791,69823149367319),(1793,117572721930475793989894150),(1794,102266796236910),(1796,69826572541994),(1797,1148557009174143166),(1800,314463973982547148126529126406),(1802,1076419691750899786),(1803,140203907727585),(1809,1144045709810909342),(1810,123709488029849),(1811,8523323606392395554974),(1814,1148550411634155686),(1818,140754603090155),(1819,140203907703009),(1821,1153045214430625825),(1823,69825095983166),(1824,8855491124149307170868),(1825,32989107314727),(1826,270246767524896803),(1827,131405465313438),(1828,140203705983159),(1830,131954214576300),(1831,8523096095),(1835,69825095983126),(1836,490946789235949621),(1839,4899495972),(1840,8892402629997261094961),(1844,4611938249145994944537),(1845,968378385771577503),(1846,69825095778335),(1847,68725584134173),(1848,8389353501),(1851,30789345812518),(1852,104465886920727),(1854,884741),(1855,14462819345029113585670),(1856,68726054035529),(1858,140204444598497),(1859,9445818456959310536905),(1860,53881573171235),(1861,65289373781066162262687892),(1862,59928887050277),(1865,8560329686730864517286),(1866,112162871140533),(1870,1071986469458469059),(1872,306275564543836180),(1873,1135006069392105524),(1876,990910679573102613),(1878,38387416644909388329082962),(1879,68726725238861),(1880,8389484580),(1882,11073986667),(1883,59927544922157),(1884,1080995317913796767),(1885,140204444491966),(1886,1134999473396080693),(1888,16913473660),(1890,8523669551),(1891,2039932),(1895,544969643463589910),(1897,423386199232077855),(1905,1071985916682657967),(1906,842274297670394025),(1910,2040032),(1914,140203236245679),(1915,1080966173539803194),(1916,1080962875004919860),(1923,1135009372893577279),(1924,8855491096657825333300),(1925,123157517164654),(1926,837768495261007924),(1927,172882053737965714429857608114666477846534),(1929,963877533245440151),(1930,7896107292886314451095),(1935,2039860),(1936,1071984270166646959),(1939,70126220762172394527023240),(1940,837768495261138996),(1941,837768495260753972),(1942,97318457401512),(1943,9372081028507381432372),(1944,11208081511),(1946,123159329726664),(1947,633898146676459638312316526792),(1948,968380583385489559),(1950,140754603090127),(1951,17115575208504905251154860536659836932),(1952,62127574949958),(1953,8634112153374935605300),(1955,563012079989489709),(1956,977399330129739828),(1959,128657088553069),(1963,119860459299015),(1964,126455917600820),(1972,37783101092860988099788804),(1973,1067454278904684692),(1974,77380107905920325006196896),(1975,1058448727709048926),(1976,1144046258962169919),(1978,32988905807891),(1984,8670956115124821655739),(1987,139101912670395),(1988,8892380105951005048992),(1990,100065759666233),(1991,72846562344937562890952873),(1992,1148549312122437783),(1994,8781695141206379913374),(1995,4464440851152175808532),(1998,563012083211132976),(2001,1148544913002586278),(2002,8523364145386782736542),(2003,1040435979809628329),(2005,1541591888941272553707278082113540),(2006,77380144857964063808143528),(2008,1076489519061254295),(2010,279253966242783240),(2012,9445818463005819003055),(2013,1071983719337189542),(2016,9372081028507381481530),(2017,562984042040303648),(2019,9408915964910835785879),(2023,9408663729243554046105),(2024,15905824821),(2025,118211795869897),(2027,9445881507353757933721),(2028,563012083211132969),(2029,140203705950367),(2030,614076899398386931573699428514),(2031,1040450275608215705),(2034,102815747006615),(2035,131955422748872),(2038,28110846084789156983209988),(2043,1135039063197188164),(2047,279253966913970214),(2049,9298240005711365726278),(2053,1035951066980302886),(2056,60480321019942),(2060,8634112170970813104255),(2062,139651869827258),(2063,129758144225455),(2064,138554573144173),(2068,7969961814379403165854),(2069,128107333345477),(2070,1135009372759720060),(2071,9372081032906099441784),(2072,131957099831356),(2074,136351656124469),(2080,9298212981914779746415),(2081,8781713157804248031390),(2084,68010010412641923806544030),(2086,572013784102264911),(2087,128657893859437),(2088,9372081028500267327591),(2090,8855491124151589699784),(2100,1071983718196240553),(2101,873803341943267476),(2103,116560313516069),(2106,1144042963649331262),(2108,9372026969915737407656),(2109,4464575970687882510377),(2110,113262516879511),(2111,972895730032459929),(2112,62129789829167),(2114,76776087668412490104111228),(2115,76170222661939284124074046),(2124,64685132263725575039074459),(2128,1135006073419169829),(2131,1135009369202589759),(2134,441404996123508759),(2135,788223404620939427),(2136,128657893859388),(2139,60480052453443),(2141,8744815148463807750298),(2142,69826370723879),(2145,131407344656581),(2146,9408920472356874223670),(2150,1080963973643755579),(2151,1053942376886517823),(2157,986394981894971547),(2158,1071986469458272429),(2162,9298239969427482067052),(2165,119988322814695694584037380),(2166,2271823016320594566124354790293510),(2168,1144013269855313977),(2169,138554170409069),(2171,7600900832114974679198),(2173,1035930177400258623),(2176,8389238844),(2177,418867754452779037),(2179,927842140230459543),(2180,102266662002749),(2182,102266662002780),(2185,55012766376997380338499636),(2187,8486403093895949672520),(2188,1035927978377003071),(2189,954863184681312297),(2192,138554169589859),(2193,1053941280126369860),(2195,103915929796773),(2196,427872753006354440),(2200,562984042241630250),(2204,9408924974860211888323),(2206,8892393622246505341086),(2207,69825900961833),(2209,1116991672023973949),(2210,1053941277240696884),(2212,116560715833454),(2214,15905824827),(2216,10805797016),(2217,1013429226660176027),(2218,16980426854),(2219,66524010586129),(2221,6913015815),(2222,571987942693027862),(2223,123157517164638),(2229,3431364644477501513757),(2233,117270416530940167951876100),(2238,855786745417285800),(2240,8633895951455629451327),(2244,495455339820146730),(2246,1135033558256959558),(2247,9372081025208846090310),(2250,1144052852273848373)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2441550 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x330c1d083eb0379 0x413c413859b1902 0xf643d68f4f0bd2 0x15fc36b869300aa) (w 0x2fe41ce915b013a 0xd0c25d8ec50076 0xdfa04ec0c30f4a 0x27403c840104ae)) (q (w 0x30c5fc8b1b22b6 0x12ec01d8385159a 0x51a04ec3430f4a 0x130c22080d30206) (w 0x82c2ad85b718ce 0x12f48a28147809a 0x1e941aa836306da 0x82e04e848b123a))) (q (q (w 0x46048a28b610941 0x1e941c08387097a 0x17c09742338186 0x95c2008693103a) (w 0x1d141ea8b3b18c2 0x3b1458d86d7123a 0x2fe4061825b22b6 0x51c827412f8076)) (q (w 0x274245891d2302 0x8cc121812f228a 0x216c727807e825f 0x37475b8a810d26) (w 0x1b5c48e87450bb2 0x1fe0618ec51636 0x1541ec81c90c05 0x4bc34981bd00be)))) (q (q (q (w 0x456c12d807f0802 0x2fe436b891d0e8a 0x90c0618ec50076 0xddc10581bc80ff) (w 0x12e203fd04f00fe 0x198c23085db2186 0x10bc17787750de6 0x17a40c185ad096e)) (q (w 0xf643d68f4f0bca 0x156c0618bf90d76 0x274245891d209e 0xec03f87a508ea) (w 0x10b43798e60825f 0x9242008e4f0f96 0x1fc23a812f04b6 0xec5fc86bb0f4a))) (q (q (w 0x2474827855b0186 0x92203fc09d0916 0x96c25b80a71ce2 0x2fe43d2807f059e) (w 0xee3c980c30076 0x18ba03fc2ef0eed 0x1e3c8a28b3b0bca 0x187407785888187)) (q (w 0x16b406140ef8ac6 0x2474827855b0fd2 0xec25d809d0916 0x2b3204ecf4f0f4a) (w 0x3d3c3d2809d0f0e 0x4be36087d68187 0x28120dec7e704b1 0x4152105c5a30b5e))))) (q (q (q (q (w 0x1f4c39487530b5e 0x105420980150fce 0x16d40de85a31d76 0x18ec5bb89c8837b) (w 0x1f142ab81bd0ece 0x16bc50585a30b5e 0x1d9c6f28a128467 0x6f42d78f3d2042)) (q (w 0x106400a87e7007e 0x1e1475d8233082e 0x2ffc1f78a8e807f 0x16bc2dc897e8467) (w 0x9241ad82328493 0x16bc78f89c90416 0x520dec1bd1d76 0x82e20b841915de))) (q (q (w 0xfc75d87e7037a 0xbac83e403f8f12 0x8ce5398d7e837b 0x18cc88485e50f5d) (w 0x5406181bb082a 0xfc3f38729160e 0x283a01fce8505d6 0x1f9c3eb803f14e6)) (q (w 0x1e243c38ec71e3e 0x6ee3808c02807f 0x92652a8e09149d 0xd0e3e287550f95) (w 0x11c3e69129104d 0x1c3c3868aed135e 0x24f447f89bb19fe 0x270c4d5835f1322)))) (q (q (q (w 0x26cc37989b5005a 0x3c342788f8086b7 0x209c40e83bd1692 0x1c1465e8ded10c6) (w 0x22e447f82fb0e06 0x26d401689c3127a 0x37dc297882686ff 0x1a45ff8f0d189a)) (q (w 0x26dc2cd8c250d66 0x270c4d5893d11fe 0x26d44d986f3005a 0x11c7da837f137a) (w 0x25dc1ad8f49135e 0x26ac1af83430eaa 0xb44e18cfd1366 0x264478f89bf136a))) (q (q (w 0xcf40078bfe80d3 0x1a42c980e918ca 0xb43aa89b319fa 0x3e4d5835f136a) (w 0xbec3288ded0149 0x118c4d78125137a 0x11843ff86790866 0x303c2c58a65103a)) (q (w 0xc6410782d315b6 0x8441a0877f0f02 0x24f445c88ff1b66 0x270c1a186f30eaa) (w 0x26ac4bb80f1005a 0xd7c4c889b5001e 0x26c2007cf1f1356 0x1f8c12c4069959e)))))) (q (q (q (q (q (w 0xb2c36486a6824b 0x26ec42b8a810992 0x85446b808514ca 0x374582877f041e) (w 0x22e447f8a8f0682 0x9663ed80f1127a 0x1bcc165cfd91379 0x30c43ee87e91376)) (q (w 0x270c12c83ef0fae 0x22cc72b8461136e 0x3c42b1858b01de 0x108404e87aa84b3) (w 0x1c8c7ce89bc813b 0x26fc04e87dd0de6 0x2764dd83ef1382 0x541a0820f0a15))) (q (q (w 0x1cb46188a9507de 0x331c70a435b8a1a 0x6841788a950992 0x83c10a8fa3002a) (w 0xd0406e8b050efe 0xd6c4dd809d067a 0x143449e88b911fe 0x2764e082591366)) (q (w 0xb2e37987230595 0x2a5400a84870b31 0xb2e28689910596 0xb2c4dd8cfd1861) (w 0xb2c074809c8597 0x26441af82591366 0x3c36a89c11356 0x1a204ec9771e3e)))) (q (q (q (w 0x26b44db894b01d2 0x270412c89b3013a 0xd7c4bb800f0daa 0x175204ec9ab1322) (w 0x1ffc0ac85e7098e 0x205c53288391502 0xd043c08319042a 0x26dc03480e9067a)) (q (w 0x29c56f80dd160a 0x270c3aa82111ae2 0x270412c89b3013a 0x22e447f800f0daa) (w 0x26ac1af8991127a 0x30bc5da400f92ee 0xcfc1f7871f0efe 0xab2034c2190682))) (q (q (w 0x26ec2cb89af0b42 0x2ebc808846108b6 0xfe43ee86f30cd2 0x22e447f83ef0e3e) (w 0x3104333409d927a 0x86404e833b0efe 0x3b407580e90f4a 0x3bc2bd406980d2)) (q (w 0x26cc07885630b16 0x86449e88b900d2 0xd0407685a880d3 0xd4476280dd160a) (w 0x270c3aa8343196e 0x23fc03489b5005a 0x25dc1af893d1172 0x3c4dc89ab0432))))) (q (q (q (q (w 0x26ca034c9911e3e 0x118407480f10b32 0x41ec3bf86670682 0x1d544d5821912ee) (w 0x26ac1af8991005a 0x3c4dc8f1f137e 0x26e04d89aa813b 0x26e404d86f306cd)) (q (w 0x1a44e08991001e 0x199c5e9834080d3 0x38fc83d89b30efe 0x26d403489c30eaa) (w 0x3c4dc8219013a 0xd7c4c88f1f137e 0x2c2c126400f9356 0x3cb43ba40699f2e))) (q (q (w 0x1e1c045409b8226 0x3ae3438af2813b 0x44e30c861d0ff5 0x84606780071791) (w 0x29c40e8e031b11 0x9363438b32842b 0x1aca12cc0d7018d 0x127c2be42ad8e36)) (q (w 0x36e06d857c8597 0x3c7a178d051148d 0x3c472b435194e6 0xd6e087859481e3) (w 0xd7e20081c71f85 0xecc207840d0029 0xa44173867486cf 0x2852173c3b30a9e)))) (q (q (q (w 0x26c359437f8f0e 0xe1662f8a048137 0x1f243e5873f0945 0x309c883834c8743) (w 0x1a9c37d827a876f 0x215c40184351b32 0xfae31e8819102a 0xfcc37d827705ad)) (q (w 0x3a2213bc2f31c86 0x17942be42d78c82 0x105647180148827 0x10e220cc381119d) (w 0x104c59d441b886e 0x10862e587828827 0x27c1e5836d085d 0x1e1c4b4409f8142))) (q (q (w 0x30a04fc94d013e 0x108450340a18d32 0x1e1c505813f0c76 0x9d411980c3055a) (w 0x2cec35d9131161a 0x8ce1878a7107ee 0x2854156c03f1411 0x10ea210c7870466)) (q (w 0xc3c1b68b551cb2 0x235440a84378796 0x141451d85e91236 0xf2c6f187ad07b6) (w 0xb45138421013e 0x33340f08dee8873 0x110c567443b8b96 0x38dc21c443f8b36))))))) (q (q (q (q (q (q (w 0x378a220cde30186 0x1b3452940a18142 0x110e22084211bc6 0x344c5878927086d) (w 0x141455982a7102a 0x1eb4699809f1bc6 0x110c1b68abd0796 0x44c221bc30f0882)) (q (w 0x10ec74644419b06 0xf2c3d68de3061e 0x20b442b82108877 0xc3c1ed88071032) (w 0x378c2828027013e 0xcb41e587ad030e 0x378c06186990796 0x374c8b94211861e))) (q (q (w 0x8441b880cb1256 0x2fbc210809f0f06 0x61c6f18505004e 0xc3c1e5832d0f5a) (w 0x20b41ed88068423 0x1eb46f18505013e 0x84405a8d850796 0x1eb40c3802717de)) (q (w 0x84618783cb065a 0x5040a285b700a5 0x17a421d88148283 0x1eb42828029013e) (w 0x8446f182a70796 0x14050827c865b 0x215c689832d0b96 0x19343c182a71032)))) (q (q (q (w 0xf2c3d68de30a0a 0xc3c04f82110052 0x2040d68440800b 0x2de413e80bd02b6) (w 0x215c4038839061e 0x141404f80291032 0x378c15383cb0f5a 0x19343c185cb0422)) (q (w 0x44c458681e102fa 0x1eb4108830f07ee 0x34ca04fcde30796 0xf2c19087ad21e2) (w 0x10dc04f842114b6 0x286224857c813f 0x2062002c09f0009 0x1eb43d483d90dae))) (q (q (w 0x17a42f38818813f 0x311c50f409f813e 0x19ec7d8834e817b 0x6b63c3894c82fb) (w 0x6b60d6915712d1 0x24f4108c78f1299 0xb6418341ad835a 0x9f63598773057e)) (q (w 0x1eaa15fc0c30f51 0x1e144b642d98186 0xf2e1ea8c60865b 0x24f221bc6fd1ae5) (w 0xd4a21dc21106da 0x253220cc34b0832 0xf2c4b684418f16 0x846108893d0876))))) (q (q (q (q (w 0x4ba046c08d00ed 0x1fa470b8c010e52 0x110e1f78ffe8877 0x25b41ea835718c1) (w 0x24f41ac89410882 0x25a40d689390f12 0x12444b244638422 0x2594248896c88d3)) (q (w 0x1e8c345878508eb 0x256401f85a312e2 0x118c66281ad1272 0x15c03e805500b2) (w 0x8444b4807900f6 0x1fbc23a89708917 0x118c662803f0fd6 0x15c03e805500b2))) (q (q (w 0x8444b4807900f6 0xf2a23ac9590916 0x11d41c4893d06aa 0x6b449c821112d2) (w 0xcb61088969065a 0x16423184371989 0x1ec02b807d00aa 0x25c21c4c96500f2)) (q (w 0x8444b4803f1b9e 0x11a2196c32d12a2 0x25041c187a30fde 0x33140d68939065a) (w 0x1f402a805908c6 0x25b403c807b00ae 0x25a401f89710882 0x1a2c1c440558422)))) (q (q (q (w 0x8444b481ad1272 0x25a401f897100aa 0x16bc4a640558422 0x2564108896900aa) (w 0x25a4231834480ab 0x15602a89550422 0x1fd202bc7870559 0x16ac08487a3039a)) (q (w 0x22c70240598f0a 0x5402c80798742 0xdfc379871b0e5e 0x1647d2407b8f0e) (w 0x27646e78a2280b3 0x301203eca731462 0x1d9c58789d906ae 0x1e1c78f807d0116))) (q (q (w 0xdfc6bf80590f0a 0x1645db8eec80b3 0x1ec33a820f0456 0x15c09a8685071a) (w 0x3f443b8405986b2 0x31c07380730aba 0x31ec62c8f3680f7 0x164c3cb807b02ba)) (q (w 0x1e243c38f1f147a 0x3ce40e6871b1a96 0x1a146c5822b0f0a 0xc2203dc135002a) (w 0x6e41158f6d0f32 0x3bb42d181cd1e72 0x352c00a805100f6 0x4d43428485090e)))))) (q (q (q (q (q (w 0x1084408407b80b2 0x1f2073c7670a7a 0xdfc6bf80e7013a 0x83c4b189c880fb) (w 0x16403d807d1b16 0xd6478f837f0d0a 0x1663c280570f0e 0x15c3c3807906fd)) (q (w 0x16433986f306b2 0x168c50440578d0a 0x1e1c02c80570b22 0x2541b3829080af) (w 0x137c03b40598126 0xa3c143816902be 0x107417582e280f3 0xb7456a407ba03a))) (q (q (w 0x43aa03ec67f165a 0x18ec8ad4093862e 0x2763c3890e812b 0x1aa073c78f11fd) (w 0x1662035c90306ba 0x17bc7ca41358692 0x254238891e82bb 0x1a1c118867682bf)) (q (w 0x18c20d6c095123e 0x4b406481c50596 0x245c2d685f30256 0xe0447b8e3f1236) (w 0x2d2c56883ef06aa 0x247c48780370072 0x6e60af8913012a 0x246c6238acb122d)))) (q (q (q (w 0x243c01e811d119e 0x3a4c1db41cd9226 0x6e40e688f70702 0x1a1c0af81ad08fa) (w 0x57e04a891f0462 0x6b631881310af9 0x246c48b85b10be6 0x126c62384490a82)) (q (w 0xf408589130932 0x24ba0dcc90f006e 0x166c3c5857d0066 0x17f41164033921e) (w 0x24bc3f881cd94e2 0x245c2f9878b0c6a 0x7140198913188e 0x4b422485410192))) (q (q (w 0x246c24c849b0256 0x247c01b8039007a 0xdb43e2890f012a 0x274495815f1216) (w 0x2b42019c90f01ce 0xcc47b83810372 0x57c4858095123e 0x243c69e80e68067)) (q (w 0x24ac01988fb06ea 0x1ef400a4033813a 0x2b3c22c8fc70222 0x24cc04a891f121e) (w 0x35ba01bc91b0066 0x24cc01689170ac6 0x1ac01b89130066 0x243c073809d1256))))) (q (q (q (q (w 0xeac14d869e8067 0x2dc42b8783182a 0x14bc64c80850176 0x100c6588ddf0816) (w 0xcc18a8a751232 0x1a1c39d403780aa 0xcc235816a8073 0x21841a5403d80aa)) (q (w 0x3ee4183406b869e 0x15465f40958eee 0x2de02a8b48813b 0x2052073c0551501) (w 0x154032412d80aa 0x57e02a881880cb 0x2120b5c055100d 0x205a042c03300aa))) (q (q (w 0x20220dcc03300aa 0x2072108c03300aa 0x1fea116c0550066 0x2992156c03300aa) (w 0x1ff2165c03300aa 0xcc40142e38066 0xcc02a8cb48613 0xd160198804865b)) (q (w 0x3262006c0330019 0x344a1a5c03300aa 0xcc655435780aa 0xcc400438380aa) (w 0x1540198cac8713 0xe8602a8d9a871b 0x36c21e5c05519e9 0x236a201c0550066)))) (q (q (q (w 0xcc03644218066 0x154037406d80aa 0xcc73f406f8066 0x11060198ccc886f) (w 0x118e01980551929 0x11a601980551e1d 0x11c602a80331b5d 0x358223ac0551ed1)) (q (w 0x380a245c0550066 0x374a249c03300aa 0xcc15144998066 0x1540a942a380aa) (w 0xcc59b41538066 0xcc876449b80aa 0xcc413449d80aa 0x15417f449f80aa))) (q (q (w 0xcc02a8d4e85ff 0x154019876a8943 0x12f602a8cca8973 0x3cfa0a5c0550295) (w 0xcc0db44bf80aa 0x39602a80e4836f 0x5a263c0551f55 0x14aa00bc03300aa)) (q (w 0x75a26ac03300aa 0x5da0ebc0550066 0x95a0bbc0550066 0x23c212bc0550066) (w 0xce226fc0550066 0x16a219cc0550066 0x116a285c03300aa 0xf0222dc03300aa)))))))) (q (q (q (q (q (q (q (w 0x9921e0c0550066 0x154052426580aa 0x5c602a8170814b 0x197a031c05500c5) (w 0x1ec2295c03300aa 0x1f02298c0550066 0x11322a7c0550066 0x1322226c0550066)) (q (w 0x6ea264c0550066 0x8520ddc03300aa 0x384210ac03300aa 0x3fb22aec03300aa) (w 0x154089457b80aa 0x15412541138066 0xcc1f5424b8066 0x15404f43eb80aa))) (q (q (w 0xce019809280ab 0x2da049c22d016d 0x158c4da409f85c6 0xc2415645959366) (w 0x167e19b858a8b2f 0x16a636586c9016d 0x2d3c39a87330d81 0x6241ab45ab9bd6)) (q (w 0x16ba2dcc2a50b5f 0x3a540f945c38a02 0x1d341628b808b97 0xc26842c58dfa) (w 0xa6c27b85c501ce 0x46243d587a90312 0x21e416586fd0ed2 0xb1456281b50422)))) (q (q (q (w 0x14943e44003972e 0x28f2001c0030dfa 0xb8a14dca230b36 0x3c8400a40f581ea) (w 0x82162cb1f0bde 0xd1c0634021882e 0x105e42882ca868f 0x13de208888f15e1)) (q (w 0x171604b87290c55 0x1f0a2ecc75f1319 0x4040a145fb8dce 0x1e042cf410183a2) (w 0xab442582208287 0x180e3c38a068b3f 0x1dca30cc7030595 0x3eb2324c67d0e36))) (q (q (w 0x1f633f872300fa 0x10b20a3c68d028d 0x1534261464d8a9e 0xacc138454d88ae) (w 0x40c181426f84de 0x2f3c229826f0452 0x1341c0854d00ee 0x195422484128207)) (q (w 0xf541978dab0192 0x11f42a884c084e3 0xc0e41782ac8567 0x308a209c15f10bd) (w 0xd8c4ea44538902 0x43608684be8903 0x29c2006c00d0abd 0x13064db84bf8186))))) (q (q (q (q (w 0x26da2a6c18f0039 0x211c16545518f1e 0x197e2088c8a8abf 0x21fa14ec2e10539) (w 0x20f2170c54900ca 0x4e233cc1cb0372 0x16c16546858452 0x5e40ac4689814e)) (q (w 0x1f945ab468b8162 0x8424381348d27 0x1ce41858014826b 0x4d43ee430b8e6e) (w 0x3cf409741358616 0x41c0a4412f9802 0x3cb43bb414983a2 0x1d4252430b8d66))) (q (q (w 0x1a7e057833c894b 0x2722130c2610721 0x3634116439187fa 0x349c05b86c1814e) (w 0x282c4648997227e 0x2cec2f385e906fe 0x1b2601f813f140e 0x281429f8385167d)) (q (w 0x442da85a313e6 0x463f7803f06fe 0x1b2400884b91391 0x4fc46487a5114a) (w 0x4601f837f1416 0x2dbc557413f8f0e 0x4cc00a43859d6e 0xdc413841338206)))) (q (q (q (w 0x3b1a2d1c5ad03f6 0x1b2651a85b5827e 0x1bae03288890be1 0x2912380d155148d) (w 0xf5438046c98d92 0xda46d58dd48e0f 0x28d2383c70703f6 0x33c22589f90b46)) (q (w 0x4b4505882b0612 0xc441898655030e 0x1b641938dab065e 0xda40fd88d907aa) (w 0x1b2438387010a0a 0x2e345dc835a8b47 0x33721adc47f0cfe 0xf5c05b447f86f2))) (q (q (w 0x1d1c29187ab045a 0x1b24169847e8d93 0x1c62380c2fb0396 0xcc10c85d7099e) (w 0x68c01783410f02 0x20472781a50352 0x4b444a883b0e02 0x281c25a80b701ce)) (q (w 0x2fac27e85231192 0x37b421687a71736 0xdd417d84291e8e 0x28546188a0c8353) (w 0x1bfc38186f91416 0x8b46af80b689fb 0x13f616a83ef09fa 0x96012802904a1)))))) (q (q (q (q (q (w 0x28522c6c6d30b19 0x9427e8401185e 0xfbc1ba858d05f6 0x1c1e1ec910289fb) (w 0x15140238d190459 0x30c42d08a0b13e6 0xfbc50485e50c62 0xb445d245418a82)) (q (w 0x162428f8123045a 0x150429f8a050b0e 0x2dc65987c9142a 0x72c0e28f9d141a) (w 0x946a680e71076 0x1e9c21781a70b1a 0xbec38384fd1736 0x11fc2a4412386ea))) (q (q (w 0x21f4210852105a2 0x10bc0d381cb0246 0x2e6c07387a71076 0x9427e8d4d1966) (w 0xdd417d87070b1a 0x285472489de8247 0x148c2a487011c9e 0x2fac41d887d0de6)) (q (w 0xf1407389c91736 0x3d1c21681a90f4e 0x163438381230852 0x961ba82fb004a) (w 0x48e1ba82190681 0x10aa0d3c5a106b5 0xcea017c3fb005e 0x11020d4c21f07f2)))) (q (q (q (w 0x117c2cf421f9192 0x191c168c63b15ee 0x5406a81008683 0x13413682270456) (w 0x9b668284ac844f 0xd6e5a88a990041 0x3f417e885d1061 0x8fc1a2883c8843)) (q (w 0x1f6c0ef80f702fe 0x15d4602894b16b6 0x38d41ad8a2b139a 0x31cc5138a330fda) (w 0xefc1948b5511a2 0x180c517836d061e 0x8fe4f180051462 0x252c321858317ed))) (q (q (w 0x38d44e68a291456 0x28bc1b6835b17aa 0x1451887ed0c06 0x2c468a434593c6) (w 0x10ac5d6817f086e 0x28cc35086250852 0x278c18783bf0652 0x12b63018a2f06da)) (q (w 0x289a27ec85905f9 0x8fe11f84ad068a 0x28c45ad835b1399 0x145184345800a) (w 0x47c21044ad86b6 0x10a47218245015e 0xca4602894b16da 0xfc411f802f16aa))))) (q (q (q (q (w 0xdb41a284ad139a 0xc3c1cb8603145e 0x189a017ca2d077e 0xb240dc888d047e) (w 0x2b7c21584291c9e 0x28cc3508aad18e6 0x28bc1b68a2d005e 0xbe1df83970c06)) (q (w 0x6e42a186f91611 0x1ee40ad883902d6 0x7840d180b10586 0x2d5446883a3175a) (w 0x5fc017842916da 0xdb4215830f0652 0xbe1df8603145e 0x1a845198b4f144d))) (q (q (w 0x14518802f07de 0x1f8c5ab402f872e 0x47e2a683b2815f 0x16340adc9370445) (w 0xfec073884f0676 0x1c6426f8897113a 0xcea0d1c6cd1bce 0x281a11fc937062e)) (q (w 0x29c44da82458f1e 0xfec16543458d9a 0x16cc346813287f7 0x28bc1b689b48267) (w 0x96c29844218c06 0x91421044ad8c76 0x137e36b80e68843 0x5426d8d3b0119)))) (q (q (q (w 0x1e6146828700f2 0x377a046c78b140d 0x159c3c1451f861a 0x14fe2a683ba8a43) (w 0x7ec4da454186ce 0x15263c789b48a87 0x37922a6c3451461 0xa9c1ab45758186)) (q (w 0x1c1a153c1870a0a 0x37ec65385eb05fa 0x7ec13845838f5a 0x234412585488bd7) (w 0x27343018a2f0c4f 0x1a863c58a308c8f 0x1f21a2ca2d068a 0x1de203ec55b0fd2))) (q (q (w 0x1c8c3b881b3056e 0x28c43238a330fd2 0xd14503855b022e 0x19fc1a241b3940e) (w 0x15220d9ca070366 0x1e3c2a142b7805e 0xd161a28a068a87 0xafc5bc85c31241)) (q (w 0x28bc4688a2b0076 0x29c42a4403b8c06 0x170c35d809a8b87 0x28cc653803b0e36) (w 0x28c433f855b00fa 0x1f61a28a07022e 0x170a01dcca70075 0x28c403e85fd096e))))))) (q (q (q (q (q (q (w 0x281c0d98345022e 0x2de46c785b880fb 0x234451582bf1d62 0xd161ea85488367) (w 0x12de50381171462 0x24005881b0835 0x150c138865508a2 0x214435885f127e)) (q (w 0x96c20083f7055a 0x1c1c3f482c71466 0xd5c74380dd0306 0x1eb436c86d70bca) (w 0x234431d84b70f56 0x1f451485ad091e 0x28c42108745066a 0x167a004ca07022e))) (q (q (w 0x2e6c60d81a1126e 0x278c72486f3099a 0x384519856d1622 0x1e2c51886cd0922) (w 0xb1e5148a2d066a 0xb1c3c581b31461 0x28a450380090c76 0x128c562400980fa)) (q (w 0xb1e2c88a168367 0x3943c1830d0a91 0x199423082c708de 0x28bc2d688d10cc6) (w 0x1532163c63b0c06 0x28cc16386f31bd6 0x1eb20d9c9cd0366 0x1fa474385e5068a)))) (q (q (q (w 0x1522163c1171462 0xb1c51984a304ae 0x6cc51681171462 0x234403e8a290012) (w 0x265038603145e 0x18b406e910106ad 0x28bc3138a0680fb 0x45e50386a10c06)) (q (w 0x2faa0d9c2b7140d 0xbec66981fb173a 0xb1e3508a06856f 0x18021a2c345140d) (w 0x1a5422a877502d2 0x160c2ac82430a36 0x1e4429885900ee 0xb2c11682ef050e))) (q (q (w 0x1c1c61683b50766 0x1aec1f7840102ea 0x1eac2f2807d06ae 0x281c46883450f5a) (w 0x329c0d989e30076 0x3b1431d839d1bf6 0x180c210800913ea 0xb1c5148491145a)) (q (w 0x1e943c783ec868b 0x329c6fd835702ea 0x23441a283bd0f5a 0xf7c50382c71452) (w 0x21642c18ba9136a 0x61c165822d10a6 0x1eb403e83570802 0x3b142488345077a))))) (q (q (q (q (w 0x28a431d8dfb073a 0x329c0d989e311a2 0xb1c210800913ea 0xd5c8b5899a8013) (w 0x29c451685050bfa 0x26d453983d51676 0xec65380090f1e 0x281c46882c70842)) (q (w 0x1272004c117139a 0x11ac01dc22d1bd2 0x28bc1b6854880fb 0x2342a641178c06) (w 0x1eac15383288367 0x273446f830d1676 0x6cc51687e916ae 0x28c41ea802f13c6))) (q (q (w 0x28cc12289b5011a 0x234450381170012 0x265138603145e 0xcfa017c18f0035) (w 0x1194171831901e6 0x23610c8b7b06ca 0x64a08bc6cb0c71 0xc4c184418f96b2)) (q (w 0xdc003834a8367 0x1a7a003cadf062a 0x5a467640378166 0xd4c609813d068e) (w 0x1664242860d1976 0x3fa09ec10b1986 0x3fe1e98b711eea 0x8840f2800b16c5)))) (q (q (q (w 0x91628184bc83cb 0xa9e1d083130a41 0x2e8419381850149 0x4202163c1fb1baa) (w 0xdb46f043458df6 0xa4429d8366868f 0xd9649686b70d66 0x27b21b3c37f14b5)) (q (w 0xd642da439d8ece 0x1a221acc7891362 0xd6450443ed9b1a 0x106e629807686b3) (w 0x2822210ce791cad 0x1e1478f8ec1027e 0x238c8be8648827f 0xa8c35d80c307de))) (q (q (w 0x232450487ef0f56 0x29cc507836907aa 0x1a4c760837f132e 0x3b0478f8a73141e) (w 0x4fe09f83590f0a 0xd660f6853f186d 0x388a09fc787027d 0x3dc1c44455899a)) (q (w 0x238c048819c8947 0x3d5c35c4091851a 0x1e244d8419d853a 0x1e1c32d80118022) (w 0x19d214eceed1d8e 0x19f41298673033a 0x283a0cec71b0fde 0xa74505819d06a2)))))) (q (q (q (q (q (w 0x3b1c3c3813f0116 0x38fc502408b9dda 0x4402b808a827f 0x467768ec70f0e) (w 0x23243c481d71361 0x1e1c7638011141a 0x15e2af827a8023 0xdfa045c1eb04b9)) (q (w 0x443b3803f0466 0x467768f1f1d8e 0x10b456f80a70cf1 0x3a4568403f9bda) (w 0x7ae0168008833b 0x1852119c0111475 0x130c0cb85150266 0x16dc0a486370c5e))) (q (q (w 0x1a341c0802d0ab6 0x10340434133809a 0x84444e4087851a 0x1acc03c86b08293) (w 0x1bcc798835280f3 0xecc01783ba832f 0x1cdc1358a46805f 0x10441a9820f1c8e)) (q (w 0x3f94017425d8de6 0xa4c038801c84d7 0x944cb401d8572 0x2fe48054025941e) (w 0x13040cb8a4680e3 0xdec1a982311c92 0x65e21d8411069a 0x7615c801d023d)))) (q (q (q (w 0x1a8c4d08dd51375 0x10ec51e411f97f2 0xd4c1748e48853b 0x1a8c52042e98822) (w 0xef46d48c1b04ea 0x1f74379825d2062 0x8f40cb90210956 0x10441a9820f0572)) (q (w 0x1c20cbc2e917f2 0x12ac724843b0de6 0x65c0f683bb005e 0x10441a9820f005a) (w 0x1c600887f8805f 0x65e5078b9b132d 0x111c22491230f1e 0x36a4149807509de))) (q (q (w 0x5a48729031077a 0x1bcc3388737002a 0x8c401690211c92 0xd4c11c8c130572) (w 0x39220b4c02f0822 0xbe01781690e46 0x5a614e843b0981 0x5a40f6c78f1411)) (q (w 0xb9472441698876 0xbc20880970a82 0x943d4423d805a 0x1e3c1bd8a131422) (w 0xd644b581692042 0x1044017823d003a 0x3e42012c011005a 0x1bcc1ca811f020e))))) (q (q (q (q (w 0x30a427b425d8022 0xa4e4b583811f8e 0x3ae408a81730ed9 0x1f7412e83810526) (w 0xd644b581692042 0x8f400e826b04ea 0x1e440168411005e 0x1a8a012c011004a)) (q (w 0x293c89087dd0de6 0x741358275004a 0xb40b49021047a 0x166200ec02f0822) (w 0x5427285390e86 0x9654a895b051a 0x158c51a8b3f13ed 0xbe01680091432))) (q (q (w 0x447c681c313ad 0x1342db8db8822b 0x1a3415e41698d1a 0x8f602a889a8387) (w 0x5212ec45f0e2d 0x2f5a048c091163e 0x21bc51e826b83da 0x2702149ce370d76)) (q (w 0x269c50989010f1e 0x35544db429d93de 0xa740f689e5133a 0x21bc71b8e2d1476) (w 0x10e44db429d8022 0x7b481682b993ca 0x3d5c6688681057b 0xb414e8cdf00ea)))) (q (q (q (w 0x1c74359886f1c6e 0x19ca14ec29302c6 0x392411d426184c2 0x9843408d7711ae) (w 0xa744ad88e302c6 0x1f7211dc2930e3a 0x1c742dd82e5839e 0x235a11dc23b053a)) (q (w 0x3e940488e490b0a 0x256c471823b152a 0xa4c38e802d053a 0x16442ce8a088123) (w 0x24471b80110d2a 0xa7629985c48477 0xaf64378e370579 0x1c7435882090539))) (q (q (w 0x8ec15e81cf0526 0x171211dc71d0fba 0x1a5435a87750556 0x1c7423d85390a6a) (w 0xa7600880910526 0xaae38e82930d61 0x3d5c03a85090c55 0x8ec149802d0556)) (q (w 0x12a434a40758e3a 0xa7400a81c100ea 0x24438e87dd0476 0xa4c80f40758022) (w 0x3af44f7423b80ea 0x8ec77182bc853b 0x392203ac71d00ea 0xae451e423b8e3a))))))))) (q (q (q (q (q (q (q (q (w 0x7b671b886f03da 0x2ebc57b852d0e2d 0x1e0c0d48441043a 0x26bc7e989b08353) (w 0x131c3ee8e5f039e 0x226c0d483170066 0x3d6436b8055025a 0xf541ec83d71172)) (q (w 0xb400487c50d32 0x4b444d81a88557 0x1b6472c830d00aa 0x17a42f388d5136e) (w 0x1f1434c82ab0f5a 0x28d4016800917ae 0x28f40088295139e 0x2444378e370e8a))) (q (q (w 0x7b411d80750486 0x8ee3c781a98e3a 0x1dc0ec80d7033d 0x1e41d684db004a) (w 0x2a544ad86b30d62 0xb4437860f0fba 0x7b40d4807519b2 0x9638e8e370526)) (q (w 0xb94012913908a5 0x8ec38e829303da 0x356c0408716804b 0x42da036c30900da) (w 0xe8203ac46d04ba 0xe9c21482d10586 0xfbc1e282d7063a 0xcd472487dd13ca)))) (q (q (q (w 0x235401680090ac6 0x67e59d89b681af 0x1e3c71b886f147a 0xc2444a80748353) (w 0x256c09680b7015a 0xf6c46a863b1b46 0x1a642f485e70572 0xb400485630f8a)) (q (w 0x286455b89b7147a 0xa4c38e87450352 0x21bc0488025146a 0x1e3c01680091c6e) (w 0x28f43c7819e80eb 0x6a634681ee833f 0x187423581430681 0x18ec2b1802f13ee))) (q (q (w 0x2451a8a19156e 0xb943a0402f805a 0x90c55b85c701ae 0x2864004898301de) (w 0xc4404f40d7805a 0x1e3c13589b70db2 0xddc06b85d71a1a 0x90c01781a91306)) (q (w 0x23542f385e909ca 0x28642b1863b0f06 0x111451e8009146a 0x1ac4262819f005a) (w 0x1d411984312272 0x21bc1498091004a 0x1542017c71d1c6e 0x4b444d806d0626))))) (q (q (q (q (w 0x26741ba8d2700aa 0x18ec3c18ab7005e 0x17a42f388d5146a 0x67c50c8563147a) (w 0x1d1403a84310466 0xb400487c50d32 0x244012886f1c6e 0x42ba012ce371412)) (q (w 0x4434a402f8406 0x1d6008869680db 0x262a048c0111489 0x444df409f8022) (w 0x3be0088a1081af 0x28820a1c0110b79 0x444ff419f8022 0x7660088a588353))) (q (q (w 0x1fca0f6c0110f21 0x4452941ef8022 0x97600889d68477 0x2392135c0111499) (w 0x444d242938022 0xae600887f08557 0xe4a15ec0110729 0x4412f42c38022)) (q (w 0xb5e0088b8284bf 0xea2174c0111fb9 0x44817431d8022 0xd4600890348683) (w 0xb3a1acc0112285 0x441f242cf8022 0xe4e0088acc86ff 0x10a1cac0110af1)))) (q (q (q (w 0x4414a40438022 0x460088d0e852b 0xe9e4e0836d03b1 0xea60858c411709) (w 0x130c22480c310c9 0xb3c026855b0b6e 0xb3c58a89ae859f 0x34241d489b3136e)) (q (w 0x324c14a802d21e2 0xe9c1bb89771b7a 0x331c00142cf9376 0x1fa40994003937a) (w 0x2c544d781db0267 0x25dc47789c31376 0x270c00e910906ee 0x324c14a800911de))) (q (q (w 0xea64d983a71b7a 0xb4167800321e1 0xe4dd83a71b7a 0x199c59f861d0b3d) (w 0x26bc23587830636 0x1c2400e89ad0266 0xea46848e410e16 0x324c1218295066a)) (q (w 0x26ec321837712ee 0x16544d980091b7a 0xa544db8e250006 0x305a001c37712ee) (w 0x8c4126826f1c9a 0x1c4438983028267 0x3ee2358d6501f6 0x1f32126c5e30011)))))) (q (q (q (q (q (w 0x165401690f10912 0xb6649829506aa 0xd54016819d0b11 0xb62bf8c93052a) (w 0x220cec36d136d 0x176c004426f8bbe 0x1343438132859f 0xc0e0858ad08267)) (q (w 0x24218dc5ef118d 0x9402143a99b7a 0xeb6240823a8087 0xaca181c3810605) (w 0xa426342b38cfe 0xd861b088628777 0x7620a3c37d028d 0xdb43d043af875e))) (q (q (w 0x10e63b081d887cb 0x40a1afc36b06bd 0x39f422641038b66 0xd761ae851e888f) (w 0x18a000c00104c9 0x1384004405d80ba 0x996274800880c7 0x22226c4d90011)) (q (w 0x17cc004445389ce 0x12262fa80088903 0x22254c5f70011 0x137400444ab8bf2) (w 0x5b60b68008896f 0x220b3c1670011 0x17fc004416182c2 0x5960b28008898f)))) (q (q (q (w 0x220b7c16f0011 0x177400444d9a1b6 0x136e2e084ea8013 0x36200dc5c10035) (w 0x256c03c40d986fa 0x6188800080f3 0x19a202ec05f00b9 0xee01d8713217a)) (q (w 0x74e0e984ab0c61 0x1dd406a81010bdd 0xc1411382bb0402 0x11f4026855b0132) (w 0x13fc3a742018786 0x8dc0ca42bb8e9a 0x13768849030860b 0x13862b18b231361))) (q (q (w 0x26ec4e0910916f1 0x13a621d89b689cf 0xe06b86d50005 0xc6401b80f3017d) (w 0x9ec0aa83f50ad6 0x209411682e30442 0x7fc267883f1046 0x3664553856f1736)) (q (w 0x194c0ef80e100ba 0x26f472086131836 0x26ec4dc8f591172 0x1b5427484e6806f) (w 0xe0f58003006e 0x12d4228800b0775 0x26ca01bc12d10d6 0x2bdc6ec84611b42))))) (q (q (q (q (w 0x26c44db893703c6 0x1b347ac865303d6 0xc01289bd1382 0x5cc4d9405d9372) (w 0x23405c89ab1026 0x11041dd82e30f06 0xb2c01b844b00ba 0xf5c07380b7025a)) (q (w 0x19443d5856d2212 0x17a44db80e11362 0x7ac58186530bce 0x35c4dc8f591172) (w 0x944de89c10d9a 0x33f43eb40038006 0xe001805d8fc6 0x26da046c4e103d5))) (q (q (w 0x1f8c34e40038006 0x194424a80368173 0x16342f4826d17d6 0x22e44e08b030d9a) (w 0x1bcc6f540378ac6 0x2e44dd85a7017f 0xc0f5863f006e 0x2fc01b40f3936e)) (q (w 0x26dc4dd8d010b4e 0x197c4d540bf83d6 0x9b403781a3015a 0x10f43bf85e90e9a) (w 0xdc58186cd0b1a 0x1a6439680b91382 0x374412780f3017e 0x22e43e282fb1cee)))) (q (q (q (w 0x158c4db80030cb6 0x39244d5403783d6 0x350a037c08108e2 0x28c2c48d530356) (w 0x1c641658b470c3a 0x194073887900de 0x17a44d6826d1136 0x2c4436680550bce)) (q (w 0x2e44e08b031abe 0x22e43e286990e5a 0x158c4db80030cb6 0x348c07a406f83d6) (w 0x210c11681130b12 0x382a05fc563107e 0x9544e083ef0de6 0x2fc0ff811716de))) (q (q (w 0x32a4136834503c6 0x26ec3098b751042 0x1d144db88b900de 0x2702037c1eb0ac6) (w 0x34046af80bf8172 0xc36881f90ca6 0x8f44e040f3936e 0x1f1434c80b90e32)) (q (w 0xc32d88b903d6 0xc644d540f5936e 0x2c442f4801d07d6 0x22e43d28b0309ba) (w 0x44e0f589bb0e8a 0x13ec0898deb1381 0x3d44dd91231952 0x2fac49b86f305a6))))))) (q (q (q (q (q (q (w 0x158c4db8b9b04da 0x1bc079824303d6 0x184c36680be81e7 0x2fe3a289b70006) (w 0x3d654a850d0029 0x3cc46b89b3090e 0x26b439680bf041e 0x26dc05c89c11622)) (q (w 0x116407a41138006 0x26cc01b806e81eb 0x26b44d8811301ea 0x1cb405c89c11622) (w 0xda089c9b70006 0xde05f806f01e6 0x37ac07a84dd1381 0x3ce4db87450006))) (q (q (w 0x1d347ef82ef0639 0x1bcc39c8fc70ce2 0x2b3c2cd859101e6 0x2fc0018d671362) (w 0x26c208bc9b71366 0x45c2f086f301e6 0x20840f880371366 0xde05f81131376)) (q (w 0x3e44079cdeb1d45 0xd3c4b581c1135a 0xa546498231182e 0x26dc001803706aa) (w 0x3ca01bc0bf01ae 0x104401089ad0e6e 0x45a079c9b70006 0x30c44e089bb1d6a)))) (q (q (q (w 0x26dc001857f169e 0x15d45ea89c08227 0x26dc21d89ad004a 0xdc4de81558006) (w 0xa5407987d8806f 0x5544de80bf00de 0xc24289b30486 0x25ac4d641ab806e)) (q (w 0x1bc5888355052a 0x90c0aa89bd0cde 0xdc00184851366 0x11d417289ac83bf) (w 0x77c57982951356 0x120c0d587e31382 0xc01b89b71172 0xcea0d5c155137a))) (q (q (w 0xf5c1f7812d0066 0x179c2f487ab0fba 0x37ac05f89c10f52 0x83c11882951356) (w 0x22e40f581ab0cf6 0xc01b8431136e 0x45a05fc155137a 0xa5432981f100de)) (q (w 0x184c6808243137a 0xc0aa80bf0e5a 0x44c03789b2822f 0x847e7897706ee) (w 0x26f406b866d022e 0x1cdc00a824302aa 0x44e00180bf0e72 0x234352864b04f5))))) (q (q (q (q (w 0xcfc1fc80e90992 0x4b442b80330676 0xf641eb85e702be 0x27040ed8cc71e12) (w 0x26b40e787d70fc6 0x10c44db88b9180a 0x26ec3798155006e 0x540d081eb0e5a)) (q (w 0x26ac00187390e6e 0x19dc1078231052a 0x23608980bf0006 0x5544de824300dd) (w 0xc04684851366 0x3f3c4bb406f806e 0x19c4037829506ee 0x1ce439b8015011a))) (q (q (w 0x1be00180d7017e 0x264417d8f9d1381 0x1cb43098b9a811b 0x5544de80030de6) (w 0x26da05fc06f1322 0x3e4201405d80ba 0x2dc4d589b30066 0x1b2400e80f5025a)) (q (w 0x76c5f5910907ae 0x1bec2f385e91362 0x23466387a90df2 0xc45c81eb1376) (w 0x324c01b8431136e 0x264402e89c1017e 0x1bc0aa89bd01ae 0x4b401981a2811b)))) (q (q (q (w 0x179c2f483d70a46 0x1f143d487ab17d6 0xc32d88b903d6 0x270464980370862) (w 0x5544de80d71322 0x26ac046869900ba 0x55477c403380de 0x1d3202ec05d1382)) (q (w 0x264417d805d0066 0xce0378155137a 0x23400180f31861 0x34fc00a405d8066) (w 0x1aec0b1844509ca 0x2340198fdb00ba 0xce0018037017e 0x2e43c78c211425))) (q (q (w 0x1e340384037804a 0xcc01b80250d3a 0x17621c898c806f 0xdc81087e921e5) (w 0x82c56a902080df 0x283a01bc03700de 0x1e3401b406f987a 0x231c15540378066)) (q (w 0x1c606b835106d2 0x43a046c4410259 0x4440de82df1f76 0x2bac3408231203a) (w 0x7cc04540bf9f4e 0x1314167408b8772 0x9d47c383b281e7 0x15a07cc4f119ae)))))) (q (q (q (q (q (w 0x86c0f24057859a 0x190c5c08baf209a 0x45e3c583928227 0x3ba0d1cce70011) (w 0x11146a34117822e 0x76e0b683b48357 0x77e24484ab00ed 0xc1a0f2c05b0429)) (q (w 0x1ddc3b882b50d02 0x25e04b85530e4a 0x7e600a85ef1a7d 0x1f5a105c78b01dd) (w 0x37e3f480df0042 0x106210dc16f0011 0x845a7423d8762 0x309c550834c84ab))) (q (q (w 0xad625482ce84db 0xb964ec801d13dd 0xb3a177c16704dd 0x16945dc430780c6) (w 0xd1622982ce863b 0x77c167435183be 0x221c9c26111f2 0xfd603b83eb82ce)) (q (w 0x164a201c4530d61 0xeea020c5910082 0x194432c8641054a 0x31e06a80c68833) (w 0x824218c06300ed 0x10c435844398d62 0x100e3978402888b 0x41fa238c7050c31)))) (q (q (q (w 0x46218ec5a5063a 0x238c08c44758b4a 0x99435841198b4a 0x122463e816e8913) (w 0x9e41d544ab82ce 0xeae03186b684f3 0x1a9c351870d09a1 0x2aa403984da898b)) (q (w 0x278200fc01f18fa 0xfea039c2af074a 0x72425042af87f2 0xfe60da8ed28393) (w 0x7c44d4868513b5 0xcbc5d4868f061a 0x29721fdc3210652 0x15f225dc4bb14e2))) (q (q (w 0x21cc0484137826e 0xd8c4e740118022 0xb7420e44c98466 0x253c1a782690382) (w 0x8a403544cf8452 0x8a61ba89a880d7 0x133a268c3751339 0x38fc50c44cf8406)) (q (w 0x28fc3908f0a89b7 0x13863c085d489bb 0xa0c13380590035 0x1664778a188037) (w 0x722133d0cd13d5 0x726214842b038e 0x139652b83f713d5 0x127a273ce3b0855))))) (q (q (q (q (w 0x1f2c56f8e4f0592 0x10a42158a3f0f9a 0x15e02b8aa689d3 0xd0a275c7550d21) (w 0x13b4167434399fe 0xa0c00d83b30032 0x4ca00dc0771f0e 0xddc6cf41338702)) (q (w 0x2fdc2e780728507 0x278467183bf07ee 0x5b430040738c36 0x18c13784ab8956) (w 0x1643e3915e89df 0x7d4220405989b6 0x13ee6d182a689b7 0x29228ac6cf16fd))) (q (q (w 0x2adc086451f87a6 0x287c52189d504ce 0x99e1968c86821b 0x6ca1f9c3f31af1) (w 0x6d402b41b38622 0x2e5c6b686f70a4a 0x18f432981fd03ea 0xe5c3c58c3d1362)) (q (w 0x1e2c50a878d17ba 0x452202bc78b141a 0x1e2c5ee8a150dee 0x5c40e4405780ae) (w 0x1e2c02b8a0c8a43 0x5260a4871480af 0x5437190dd00ed 0x241a2806302ce)))) (q (q (q (w 0x68405384a9056a 0x12bc3c689bc8a4b 0x59c0c545398592 0x9947c380770436) (w 0x14ee25482b500c6 0xe24238453f8aee 0xf843ce878301ee 0x14fc4ef83151962)) (q (w 0x23243798a051c7e 0x90c03a40f786c6 0xcec3c1845d0a1e 0x150e18682468a83) (w 0x1d2405281810859 0x14541a5823f0392 0x15043be856b0882 0x8b4425853b0a86))) (q (q (w 0x1bcc2bb8525055a 0x27cc46487050e06 0x60637e8a0b0afe 0x11c40038f410a41) (w 0xc5458e840b08c2 0x3dc2bf818113be 0x27cc464870306c6 0x1bb2003c6fd1416)) (q (w 0x41e207bc28d081a 0x23e43c68d7720d2 0x6dc0a783a48303 0x17b4283414f82e2) (w 0x1842a386cf089e 0x18fc1c484d7029e 0x53e42988510efe 0x6da1a5c6e30889)))))))) (q (q (q (q (q (q (w 0x91a0a7c14f0a2a 0xd2c0ba814f06da 0x277c3ce84710302 0x1e945028e3f0a7e) (w 0x232438186f30d32 0x53e37e8a0b13e6 0x606052823501cd 0x7240c083d3048d)) (q (w 0x6061bb88c90a2a 0x33a420c84950255 0x17541f28e770ea2 0x29407384a11bf2) (w 0xddc42988350be2 0x6240bd85d48257 0x3d040e484d30256 0x190431f822508e6))) (q (q (w 0x25fc1bb81810efa 0x20c44258871027a 0x6e4156822d10a2 0x1a643d2852508e2) (w 0x27cc46487050e06 0x272429f83970afe 0x4ae37986fd1416 0x7240bdce2512fd)) (q (w 0x125a0b8c8c902e2 0x1454227863f08e6 0xab443881710a8e 0x1c1438186fd08e2) (w 0x2eb412341718afe 0x5ea0c0cc73035e 0x6040b8817b86ee 0x27240a7812b13be)))) (q (q (q (w 0xa52003c9f3000e 0x70403d412b8f1a 0x1a0a7cfa715d6 0x1e5ee80570f16) (w 0x540b8c16d0011 0x14fc398872f0303 0xb843a741af8952 0x1e00387ca836f)) (q (w 0x1184074825f0699 0x282c29f8c471cae 0x1bf450289df1392 0x282a0e4c3ef0de6) (w 0x452443988ef035e 0x8d63c589f3140a 0x8d212fc48d0029 0xff41fb878b0392))) (q (q (w 0x111c69a8f408393 0x25fc07f80a5016e 0x1e344d88e2507ca 0x15fc46489f31392) (w 0x3fc28a80b6814b 0x3894052897f0c76 0xb2c116883110e2 0x14ec6be81b9055a)) (q (w 0xf944f988c90afe 0x272462b878d1362 0xffc1fe81c90f16 0x15c09483ef0802) (w 0x285400383f717ba 0xbac82140078f16 0x5b400a816f0766 0xd1413283e3050e))))) (q (q (q (q (w 0x12a415a853b0012 0x1e2c00380ee814b 0x6e658c89c8800f 0x186c0f241c98482) (w 0x167a0f2c0b705fe 0x2ab41ce42358622 0x265c8378dd085c3 0x2724426822501d6)) (q (w 0x368c0538ae7010a 0xdb40d7861b0ac6 0x1e2c50289b11416 0x1bf438187050f1a) (w 0x2f7402b80070de6 0x1e6c2c084fa85d7 0x147c72242ff8f92 0x8b4163859f126e))) (q (q (w 0x282c17f86628697 0x23bc3e781af192e 0x2324502878d1362 0xbac5ee80570f16) (w 0xbae0f38220835f 0x7ec6d182251ba1 0x6bc10542ff86d2 0x6de15d81b6835f)) (q (w 0x27ac27285390935 0xaee3ce865b0d32 0xf844a584a30f05 0x1e2c123434d862a) (w 0xd3407589c8848f 0xc841b689df20f2 0x1c15d8471048e 0x23243ce80570de6)))) (q (q (q (w 0x6bc3c58a050f16 0x91c3c58d1c848f 0x91c3c59148848f 0x6520d7c20b035e) (w 0x28520cac6870462 0x6da0d7c78b035e 0x6de1798e4307a6 0x2a621680a90855)) (q (w 0x91e0038d67035d 0x29629d86e50149 0x6e63c58d1d0371 0xd2c1f48bbb05d5) (w 0x282c4d8866515fa 0xab4438884b192e 0x123c68e878d15fe 0x1e6c6be80a70afe))) (q (q (w 0x2f7412381b9066a 0x6bc05280070f16 0x347202bc31f00ae 0x1912052c78b1ace) (w 0x16840528aad1ace 0xc7c02b8007035e 0xa0a02bc12b000f 0x15c3c680a59c4a)) (q (w 0x1e1058007035e 0x15e1b58e25013d 0x3e1c214855900fd 0x2b8c03fc7c3077a) (w 0x1fb4254800902ce 0xa543e586f3027e 0xe443c580070f1a 0x1cc275412b8f16)))))) (q (q (q (q (q (w 0x2eb458e89aa80e7 0x24167814d1aee 0x24a403984a90252 0x1e3414a812b0a7a) (w 0x272a0d7c78b142a 0xff43e391171626 0x41d45fc90cf2232 0x28543c581af1902)) (q (w 0x12a40b841af8f16 0x1efc62882e68373 0x1fb40c6877117a2 0xff401a4247800e) (w 0x91c01ac6f30f96 0x6340df80150372 0x6bc2ad87ed0cfe 0xd47d64247800e))) (q (q (w 0x63400a81b9048e 0x19fc2ad87ed037e 0x24a201ac1af000e 0x1b9c1c7407380e6) (w 0x1bcc63c8771059e 0x1fb403984a91c0a 0x1c33f878d0ab6 0x2201ac035035e)) (q (w 0x18f45064073a2a2 0x18d48a98008831b 0x186c50242478c5e 0x1fb412342bb9902) (w 0x12a400381af0ab6 0x28543c580350576 0x1a0418540358f16 0x1f0c7c3855904a6)))) (q (q (q (w 0x1fb447182090c16 0x26c20d7c71b0dba 0x14f45ff89df1592 0x1c6c3598275035e) (w 0x94e3c686dd0f16 0x1fb425484ef110d 0x4ac50a42bb8dba 0x68c094412b8f16)) (q (w 0x1b743f684a90f86 0x1e2c5ff853d027e 0x4ac50a80070f1a 0x75201ac0350f16) (w 0x156431786350b4a 0xc040b3816f0036 0x1fb425481b90012 0x48424e401b800e))) (q (q (w 0x110405d80fd0046 0xab43c18461105e 0x1c3c31e830d031e 0x28344f989b105da) (w 0x2ee14a857f1192 0x3f66ef863d0935 0x29c3798aed0175 0xff43a287cb15be)) (q (w 0xd43c5801b1392 0x319200dc0070f1a 0x2ee2c885990b4a 0xad40048a9b0112) (w 0x41d2090c7ed0952 0x1e2c00d89c907fa 0x17ea00dc78b142a 0x6ac05d412b87ce))))) (q (q (q (w 0x12a415a80090256 0x9e205dc7ed0f1a 0xab43c1821f0b9e 0x28344ef870f062a) (w 0x4ac3bf80fc8257 0x38144948adf014e 0x27243a283630cb6 0x1e2c50a80bb0f16)) (q (w 0x6c29e8035000e 0x1e2c29e90748177 0x126a00dc0bb0036 0x6a05dc0a71bbe) (w 0x1fa07ec00704a6 0x1f2c37982090c16 0xff403fc6dd0fda 0x1e2c4e4878d052a))) (q (w 0x197410f83368257 0xcec156821d0cc2 0x2b7c0538ec522ba 0x2ffc4e480bb1c0a) (w 0x1d143c5812b0a7a 0x6c3c682950d32 0x1c01a80fd0242 0x6e105878b142a)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2804157329922995806232),(1,140203169054772),(2,8389091381),(3,139654957236449),(4,14765211738),(6,252559716987521837669936152580),(7,819754099503464500),(8,8634112124237407510601),(9,968378385838825631),(10,13825851550),(11,963155133665334898635909087236),(12,139651869827254),(13,139654957113526),(14,1148556459149582519),(15,72846562340419668203036763),(16,140201558532279),(17,30789882634260),(18,17114734827),(22,69822107455598608075137076),(23,815247751231381667),(24,12080996517),(25,17114234932),(27,1148544910854299700),(28,1058472919515340958),(29,2576143349365279944976336645505048),(30,36573806464475020149465092),(31,38386752359439857879466008),(32,8892375605649644118169),(33,1085496718316085374),(34,1144014369366941753),(36,145138219417609),(37,145140366901257),(39,11275534473),(40,13423018121),(41,13423149193),(42,1824026574669053956),(43,8302003207702550356021),(44,1008923976490016859),(45,8523595823),(46,76169706090039430430900260),(49,129206375243866),(50,1842014031989407748),(51,71637525696214962529476771),(52,455617247277708161600534552596),(53,7896035226495780937880),(54,128108541313192),(55,131957100544109),(56,8892402627244991643705),(57,120957084827738),(58,131957033337000),(59,13691617436),(60,1071986469458370715),(61,5152313940969350606445128260706462),(62,2271884917554094473300468853620760),(63,626470506330017327879241056312),(65,13503521126143666995231),(66,222656339492894),(67,72846562340409222574235817),(68,126457461932231),(69,1053945679448416410),(70,27506124898046812728033284),(71,131407411994782),(72,15436021862),(73,23576857594774246886965252),(74,633898146676459625115962146984),(75,77380144848956315938709693),(76,70126220906305177406480579),(77,596759038729742039199465996456),(78,255039224581425708654999519236),(79,10201530392),(80,990910679572709445),(81,4612172451722599923716),(82,8302003207706577412153),(83,8523571231),(84,91882494640638294527115296),(85,59927142178848),(86,13020446739),(87,1148557008301416631),(91,1747438439814627332),(92,1148557008972865761),(93,2576143350272859834463242905116722),(94,8855400995527347363910),(95,628946386260969099297092444329),(96,106663500767381),(97,15704498285),(98,855784546662342809),(99,7859186762798756733078),(103,1243008891927830546),(104,83417947822950443213070344),(105,873797844385079445),(106,959373384130699413),(107,12080578612),(108,6752323569931961704584),(109,8117540287062857719961),(110,68723637944349),(111,140203907621047),(112,62129655570479),(113,116558635663509),(114,299612622557024413706015268868),(115,1769956437951479812),(117,1071983718397567145),(119,1736824),(120,572007186294038553),(121,14764687435),(122,77077802691066919044948155),(123,1071985916481298607),(124,76471568695606915569041485),(125,314467903286721405686401712152),(127,84023517546420924634603545),(128,557138306830746684840423358600),(129,574468561166168297214259200153),(130,68725584076829),(134,39881505357650874651185853609734979588),(135,968380584794800279),(137,54836618169021272734979825874449530915),(138,12215058489),(139,15704457325),(140,584378731458011039397697773721),(141,116560715817068),(143,70730646760470012400336938),(145,4464575970687882436630),(146,1148557008704381115),(148,1523770),(150,1783467236833591300),(151,140754603090107),(153,8855477597407708258457),(154,140203236450487),(155,8117540287062857703576),(156,1058448727910678691),(158,1040449723973427353),(159,963886877013401662),(160,68008866511834724789567636),(161,977398781112287384),(163,72846082571938719637774489),(164,33854018603831621241389086),(165,23576045938027306682605586),(167,5152313940969350606442379280294057),(169,225328059175747842285173432324),(170,140203907252276),(173,10847171960179152715815),(174,8892375605648637223070),(175,1823999633479925764),(176,87421711769690),(177,1148547663124029642),(178,873787398689087578),(179,102814874558554),(180,4888630234908097343746165603377305),(181,1805985234970443780),(182,102815008776282),(183,873801142919979098),(184,120958829715546),(185,9408852905719825391799),(187,449193827980232606682378444897349695553554),(189,8302003223649697341497),(190,71032915189935411398230174),(192,990905180269953114),(197,1058449279075770522),(198,15705210979),(199,7932991730945941233717),(201,544969643463712790),(202,1040442027190706345),(203,1080980470076653676),(204,9298014799895232462997),(206,123157382897721),(207,14362280022),(211,8892371098751414640823),(212,13422755912),(214,557139516568452749234734833815),(215,9335137998015349661883),(217,1787965339506991108),(219,18777576698658747248059348010706198532),(220,1139534413333520474),(221,1765473183786131486),(222,131405465510039),(223,132506654990537),(225,4888630232188014249613249960288409),(228,1080992567657939071),(229,1297054836638056472),(230,8892371075658582827061),(231,140201558532283),(233,8302007725048556888154),(235,68726657818628),(236,16912449656),(237,855787295844065370),(239,123709890592858),(242,2576173061135702079093468272230404),(244,544964694386090003),(245,2089050),(246,16913170612),(247,141304291885280),(249,103366643802266),(252,8892371088304913178782),(255,10773132750418941878306),(256,40047699464044946055917370423402373273),(258,72846340749793457857699976),(259,56826302738952798155849876),(260,1085498367852109997),(262,98967590600869),(264,224855362748446),(266,1751970081216880686),(269,990898583200088154),(272,10846928735012546469922),(273,10847144907794660253730),(274,10847144912193109418018),(275,2587200901325506140908254995742686302023483545),(276,1144006672785547321),(278,213860246470686),(281,1835128),(282,193134968582668701063782391838),(285,16107110512),(286,64684431255918979614818459),(287,486422848375021603),(288,1080992567657488495),(290,307042983687591145357162283012),(291,9445746396615688134746),(292,9298240005711567224874),(293,4686036011199792324612),(294,13557252186),(298,1148557008301572279),(299,4686036011200262086660),(300,7158151941202839290006),(301,69825901379663),(302,12214796342),(303,8670897558983346995354),(304,8781695141207252492488),(305,70730056140361996006146090),(306,129206240960602),(307,1845904795555090739221564846522372),(309,15704457322),(310,8523364149236147355831),(311,120959836307546),(312,7969952775286391480356),(313,140203504623791),(315,4169446078807796023343),(318,77380144857966264643813544),(319,1044962120767660190),(320,127008090284239),(321,98966248038457),(325,562980743304069149),(328,9371792768990950310058),(329,983045),(330,12215287865),(333,1135026417404182614),(334,1135009371954053173),(335,8855410051111624212680),(337,4686035978764266414084),(339,2089330851720578241193169717018628),(341,11275272232),(342,217708537167902),(343,215509514051639),(344,8892402627246200119465),(345,8892371093803075444872),(347,4169450589554047623209),(348,141304291885296),(349,9335137998014946697306),(350,101716906541208),(351,15704498268),(353,101717040758936),(354,8892375605649576747166),(355,7869874541862125404700499891265540),(357,215509513912350),(359,14765604954),(360,31132717862433863353253918),(363,824250549083619368),(364,15704498236),(365,1144052856032034879),(367,8892375605648972603550),(368,102263105192046),(369,1751936541212688388),(370,9408974513349151113270),(371,76775349875214034392236202),(372,58639912838315223733813410),(375,990902981246558298),(376,9372081028507380973679),(380,116560715817073),(382,11216124826914795126824),(383,727942899017712830811434500137),(385,1040449723704877209),(386,1044962119492493475),(387,129207381893210),(388,1787965338231652356),(389,633898146676459639960509989032),(397,1085494516071604382),(398,1040455223410442393),(399,17047724158),(401,4612194984565821554741),(406,225330175238654026754770034692),(412,2576121058888343623599749249351684),(416,1144052859925217400),(417,76775645036626713622077492),(418,129207381909594),(419,66524010659885),(420,8781690619464139595927),(421,1349348908425576079228307528289954772904296452),(424,1058469621383135322),(427,3431499763460834820100),(428,98964436090941),(429,140204713058487),(430,572023676820955183),(431,572025875709812761),(432,30239791243289),(434,9372008968161745920170),(435,17046683768),(441,328789163828871193),(447,927846539149631608),(449,314460346836157933512206548996),(450,56629010038829),(452,216060678782980),(453,131955623936125),(454,314470321617782305734646792196),(456,116560447397951),(457,589330491652073075740572713050),(458,139646030692446),(460,77380144857966262831407275),(462,12483231802),(464,255041944849009797557095907332),(467,138550545711161),(468,126455917625401),(469,1062978718434410586),(470,131953610063929),(471,76170222661939284124074022),(475,8523323608043005337753),(477,22971509232241996432949276),(480,188186835313675489994321575940),(481,8892344063958369771673),(483,544967994061987881),(485,1765463285496799278),(486,117111814348852),(493,8389042221),(498,66528037216301),(501,120958829699162),(502,1765480879830581339),(505,508939747201581103),(506,990904080758308954),(508,47834259251231),(509,628944570363081593684238966804),(513,1062978720179544154),(514,69823015354399),(516,69826572116015),(517,571987942693027871),(521,1373639670742876164),(522,8707921675710759395486),(523,181974409265182),(525,8781713157804315213980),(528,7010586998009427091543),(536,1058457524406288474),(539,1765480877078749217),(540,72846562344939210748952666),(541,140203907621051),(542,102266662002796),(543,1153061707440644309),(544,1787979085415464964),(545,860218318844764198),(547,14499627259835474739218),(550,113813212455002),(552,1459208065542299714),(553,129206509461594),(554,1076489516377096350),(556,1040455223410860239),(557,255037713608641146354984435716),(558,71939646596686239668559922),(559,56631426072623),(561,1906771832616264286537480967405586),(563,572004986935435337),(564,2576143350272859847990536810676254),(568,1765480880501809182),(569,12027736550504854511682),(570,1013428127484199065),(575,4464440855001540378649),(576,123709890928730),(580,1071986469458436186),(581,4686036006804161781764),(582,1058448729051619482),(584,69827377897575),(585,1751970081485447198),(588,213861655527428),(589,38387527320874626991898654),(590,33852800970086374374096904),(591,3505286745255513014302),(594,77380144848956865694507176),(595,83016684904473),(596,139103322218586),(597,8892393622245230207066),(598,38388006922677856573292548),(599,544969643732148272),(600,131953878605916),(602,37783101313549465609904132),(603,112713566543962),(604,572025875844210692),(605,1144052859521712181),(606,307042983687591149205452980228),(607,15704498229),(608,128657894310013),(610,6693509638619974900721425469423658),(611,121510330343514),(612,15033876537),(614,140203773485214),(615,628929761796811337279447785608),(616,123156577591353),(618,277322145546947578873340215321),(620,873787398823305306),(621,14647124667724764323844),(622,1144042963649429686),(623,14499703851815465615364),(624,414381198463623194),(625,968378385771700377),(627,77379554481075707871461432),(628,76775054092245224097546296),(629,76774685571746597033435188),(631,72846488553451071154380890),(633,405366852450582597),(635,77076917053675704140742808),(638,14315177831297999798312),(645,20771439044072179928820782716179152900),(646,140203236221103),(647,1324112719359836199),(648,1085494516138827945),(649,53880633597987),(650,62128984268873),(652,69826572542026),(661,2576101250941131395784070798860322),(664,314474552710730131132458958852),(667,69824827506719),(670,139650460467263),(677,1513271052884099148),(679,1751961284318208030),(682,1135009372893061174),(683,117661972283475),(686,4685878365971850575902),(688,963870384339009622),(694,62129655570511),(696,9445746394416664527000),(697,1085494518219350169),(701,3431499766209613889540),(711,680095226618593350),(715,23576488659887275137712132),(721,1035883995629789225),(724,14315236411082597957636),(725,1148557008972816571),(727,3431499763461975801860),(735,1085494516071604335),(741,918837140468916378),(748,76171181973689313243660324),(757,7969952775286391480361),(759,132507192058014),(766,1085496718316200105),(768,132507192090782),(770,123709890928812),(771,1148557008972816567),(773,139103322218668),(776,129758144053359),(788,7010586999661312336025),(806,117572131562583103979651102),(821,9297969753449839820898),(833,1058473471284469929),(836,1765480879226576974),(837,1270046982769172501),(852,1486240109874995269),(853,1144030866068389951),(855,9372081028507381202968),(864,1751970080948445230),(884,131956428742765),(885,4575211406829709131780),(899,563001084470493213),(917,1013428127551529110),(926,7181082669),(929,968380583385440407),(938,1144014372990345268),(939,1080990366889402462),(940,9298239981522109980775),(941,116559507316789),(945,8389410861),(946,9445818456959310561481),(970,8523726895),(973,8523751471),(974,8523538463),(975,1144052859925217504),(985,8892371076209278623913),(989,1085496715363410095),(1019,16980066362),(1031,3252489),(1039,144294678647088453969743795054987723317266),(1040,7584178212),(1044,2367765),(1045,3252501),(1047,3252503),(1049,3186971),(1056,3219749),(1057,3252517),(1061,3252519),(1064,3219787),(1074,7248601156),(1077,3252549),(1080,3252551),(1081,60480052453449),(1088,1085497268340482223),(1091,9445872506202152861883),(1096,10201006085),(1098,3187055),(1106,1144052859925217492),(1107,30789882716180),(1108,16107577515),(1112,76171181910645516604006524),(1117,101553901260615070033190937),(1122,752701397239825061232456826909),(1123,1085498367583641769),(1127,117658147291287),(1131,1148547113099509926),(1135,544968543952085028),(1137,1062978720179380399),(1141,10773384958046126833704),(1143,69826371084375),(1145,59380540481577),(1150,508939747201572905),(1158,9297996750854187032602),(1172,102266796236894),(1179,7248076835),(1181,252231819259592726),(1183,91882494631631095138156576),(1189,32439351566358),(1193,3209985700644520247315),(1197,1071986469458370723),(1201,69822679785510),(1203,968374537346662553),(1205,1148520721666203814),(1207,32989040255012),(1209,828762947891224686),(1210,92369178271801),(1212,1035946675981082824),(1328,100066833408057),(1335,127008090284233),(1336,8389492789),(1337,8389533749),(1354,140203705983135),(1355,8301940156211544694937),(1357,9445818456959310553289),(1361,68726859587658),(1363,62129789820970),(1364,1071985917487964323),(1366,8523726907),(1367,7248601124),(1371,56630956449871),(1375,6912770084),(1378,69826572509246),(1380,279255616047169578),(1383,123709488275606),(1384,1040432681274646678),(1385,127008023011478),(1387,8389361723),(1388,69826572378191),(1389,69824827506767),(1390,68727060881444),(1391,8523472958),(1393,139104396091548),(1394,8523489359),(1395,8523595831),(1396,113262516822174),(1397,1040432131384615062),(1402,69826572509222),(1403,6912786470),(1405,7382818886),(1407,1884165),(1409,8389533788),(1416,8389533755),(1417,495452590436966473),(1434,3187019),(1437,8389361717),(1438,8389484636),(1439,463922444504809545),(1443,68727060938832),(1446,1071983718397690025),(1447,140204712927422),(1450,66524413337636),(1454,265743167897444377),(1458,9297978736455677550614),(1460,30789345779744),(1462,279253966779727917),(1464,29139004497942),(1466,7584178244),(1468,8389484604),(1474,69826169856070),(1481,12818833502),(1483,69826572542046),(1485,62129789829161),(1488,544964695325745172),(1492,270246767524913172),(1493,14832083004),(1494,34088820318234),(1495,60480052191267),(1498,495452590436704297),(1500,127008090284227),(1503,56630352207925),(1510,16040058942),(1512,1071984270166532259),(1514,140204713058535),(1515,123157382930540),(1520,127008023158985),(1522,58830784749615),(1524,14832083003),(1525,62129655382057),(1531,53881573171253),(1532,15705358435),(1533,118210789105823),(1535,102266796671027),(1538,32439351566374),(1544,463922444504735766),(1548,1459225657996804132),(1549,7382818854),(1550,1135039063197188132),(1552,131955623436397),(1559,17114316911),(1560,140203505017022),(1567,1058449279075852442),(1569,7932991695211343527974),(1578,562980743303954461),(1579,1139539911093215405),(1580,132507057873052),(1581,117661971996755),(1582,954863187835805735),(1593,8523595835),(1597,1085498367852232860),(1609,98967321780281),(1611,15436775523),(1613,58830784667689),(1616,3468397758508429402131),(1619,1024045),(1620,7181320242),(1623,58830784970802),(1628,29140413947945),(1629,968378385838825625),(1634,569483248557709473859642834972),(1636,69825297080351),(1640,1085496718383702214),(1641,59378191736873),(1642,544968544220520489),(1644,8892389092256921264297),(1645,1144042963649331311),(1654,8523364145387386757278),(1655,13355565159),(1656,14497275927),(1661,2072800),(1662,12819267636),(1664,128654940856372),(1668,9371999958213174616116),(1677,1486237360290619461),(1682,8389091373),(1683,68726389317673),(1684,132506654728361),(1685,1080966173539827820),(1687,1144046262452748456),(1707,32643985853457485873356828),(1708,13624737989),(1709,60480052076579),(1710,499930348118155272),(1715,127008694264009),(1718,69826572542014),(1722,62129588052009),(1723,117661368910023),(1726,69826572410959),(1731,737844302235972945069583220773),(1734,69825901322319),(1735,6577430605),(1737,270246767524782099),(1738,252231819058339862),(1745,5503361059),(1749,445889352217042980),(1750,486421748863377444),(1754,104466155413658),(1763,118761685704863),(1766,8302025743848535466137),(1767,69825095983159),(1768,508937546970218532),(1770,59380205002793),(1771,1085496718316462281),(1775,571987942693027887),(1778,8389492795),(1779,4169450580208131653679),(1781,140204713033953),(1786,572013783632502857),(1788,698225990808482368784529850389),(1789,8389451853),(1790,68724644552745),(1791,69823149367319),(1810,123709488029849),(1811,8523323606392395554974),(1823,69825095983166),(1828,140203705983159),(1831,8523096095),(1836,490946789235949621),(1839,4899495972),(1844,4611938249145994944537),(1845,968378385771577503),(1846,69825095778335),(1847,68725584134173),(1848,8389353501),(1851,30789345812518),(1854,884741),(1856,68726054035529),(1861,65289373781066162262687892),(1866,112162871140533),(1870,1071986469458469059),(1872,306275564543836180),(1876,990910679573102613),(1878,38387416644909388329082962),(1879,68726725238861),(1880,8389484580),(1883,59927544922157),(1890,8523669551),(1895,544969643463589910),(1905,1071985916682657967),(1906,842274297670394025),(1914,140203236245679),(1915,1080966173539803194),(1923,1135009372893577279),(1929,963877533245440151),(1930,7896107292886314451095),(1939,70126220762172394527023240),(1940,837768495261138996),(1941,837768495260753972),(1943,9372081028507381432372),(1946,123159329726664),(1948,968380583385489559),(1952,62127574949958),(1953,8634112153374935605300),(1964,126455917600820),(1973,1067454278904684692),(1975,1058448727709048926),(1976,1144046258962169919),(1987,139101912670395),(1988,8892380105951005048992),(1991,72846562344937562890952873),(2002,8523364145386782736542),(2003,1040435979809628329),(2013,1071983719337189542),(2016,9372081028507381481530),(2024,15905824821),(2025,118211795869897),(2027,9445881507353757933721),(2031,1040450275608215705),(2035,131955422748872),(2043,1135039063197188164),(2049,9298240005711365726278),(2056,60480321019942),(2060,8634112170970813104255),(2062,139651869827258),(2064,138554573144173),(2068,7969961814379403165854),(2069,128107333345477),(2072,131957099831356),(2080,9298212981914779746415),(2081,8781713157804248031390),(2084,68010010412641923806544030),(2100,1071983718196240553),(2101,873803341943267476),(2103,116560313516069),(2106,1144042963649331262),(2114,76776087668412490104111228),(2115,76170222661939284124074046),(2124,64685132263725575039074459),(2128,1135006073419169829),(2131,1135009369202589759),(2134,441404996123508759),(2136,128657893859388),(2141,8744815148463807750298),(2146,9408920472356874223670),(2150,1080963973643755579),(2158,1071986469458272429),(2171,7600900832114974679198),(2173,1035930177400258623),(2180,102266662002749),(2182,102266662002780),(2185,55012766376997380338499636),(2188,1035927978377003071),(2189,954863184681312297),(2192,138554169589859),(2195,103915929796773),(2206,8892393622246505341086),(2207,69825900961833),(2212,116560715833454),(2214,15905824827),(2216,10805797016),(2244,495455339820146730),(2246,1135033558256959558),(2247,9372081025208846090310),(2250,1144052852273848373)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2441550 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd625483eb15c5 0x40ac17484b70a35 0x43dc0fc80950cde 0x25c8938559094a) (w 0xd43e183e31f0e 0x12a40dc85ef118e 0x2563c687ed0f16 0x397c23984d512fd)) (q (w 0x21c4712899720de 0x1bcc38782ad118e 0x27cc05387cb15be 0x1d1409f857f034e) (w 0x8c421040978cb6 0x118c0a885d681fb 0x3ab434d870d03ca 0x37543e486c70d8a))) (q (q (w 0x158c30d80fd132e 0xfbc31e88c9140a 0x39ac16240fd87fe 0x3ab2090c6810462) (w 0x6cc0c382ad0c3e 0xf4c1938ba90f02 0x375472f86c5016e 0x854090899720de)) (q (w 0x3f40d389f30e7a 0x25c1f7840107fe 0x28344d8863d06da 0xe5c3c587a51192) (w 0xc6a04ac0950f1a 0xa0c6498ad1020e 0x16fc4cb409786aa 0x26c41df8cd52292)))) (q (q (q (w 0x2543c6878b13be 0x357204ac0070036 0x113484c40fd808e 0x139c1f78009059e) (w 0x2c4c4d741218ab2 0xdb41d489b31a12 0x15645fc82470242 0x3e1c2ac82468243)) (q (w 0x12a43f680350f86 0x1b603684a48257 0x4ac03683bd0241 0xd40dc87c31f0e) (w 0x1e3404a801b0fda 0x3422090c4a9000e 0x5341fb8aad175a 0x12a43c680090252))) (q (q (w 0x48609080950257 0x12a43f68035110d 0x454431a85590256 0x12a409080091c4a) (w 0x25400d80070fda 0x28146fa89f2806b 0x23bc50241219416 0xd43c5809519b6)) (q (w 0x3e425380b68257 0x11841f782150b32 0x1cf45c290751d8a 0x26c466d8e2512fe) (w 0x1e2c4648a0d1416 0x6c01a809517f2 0x452201ac12b0f1a 0xd404a878b19b6))))) (q (q (q (q (w 0x277a01ac78b142a 0x26c40d785fd0eb6 0x24fa04ac78b0f1a 0x71472f824316d2) (w 0x2a6c31a89f300da 0xc4c0d98177140a 0x156427888c90e8a 0x1e0c26d832680db)) (q (w 0x1f0c1de8f8700da 0x21644288c570c16 0x8b416582ad07de 0x29c6c68ec500fe) (w 0x1a643f683970576 0x282c64b88c90dba 0x1e344d8836d012a 0x173c40f406d8f16))) (q (q (w 0xe8c19481f5016a 0x31cc5fb8385175a 0xfdc18783bf16aa 0x282c64b806d13be) (w 0x26c41b68699012a 0x2d52036c78b0f1a 0x1fe18783bf1b0e 0x1c00d806d0069)) (q (w 0x33ec3c580ef063e 0x2dd468d8518800f 0xa475088b88037 0x1572013c02b004e) (w 0x18ec05d40298816 0x32015c3fd0f06 0xfcc47e83a502ae 0x1cdc0104035862a)))) (q (q (q (w 0x2832010cdeb169e 0x1c05c806d9952 0x7d413340958f16 0x1d2c46f82770a8a) (w 0x1bcc0378a0f13e6 0x155c3e98bd51ace 0x28344e483bf012a 0x7ac3e2878b1192)) (q (w 0x2ffc019836d0fc6 0x2e409287f70f1a 0xc346574095800e 0x155c50689c91416) (w 0x1c01987c50f16 0x272205ac0950f1a 0x1bcc5058cef031e 0x2d45a787d307de))) (q (q (w 0x1c01987e30f16 0x301205ac0950f1a 0x279c1df83f1006a 0x190431f863b13a2) (w 0x2bfc2ab810d0f06 0x2fec6778a0a806b 0x2d3c3e984550de6 0x942d58bff006a)) (q (w 0x7ac3e2878b016a 0x1c019836d0fc6 0x2eb201ac0950f1a 0x3848088937065a) (w 0x1bc50783ef0a3a 0x2d3c12a8a0d1416 0x7ac3c5878315fe 0x2fe46f586f306b6)))))) (q (q (q (q (q (w 0x2bc3fb830f0042 0x1e3401980350c0e 0xf444b74007800e 0x1c077402183fa) (w 0x175a003ccfb0f16 0x158c5fb403582b2 0x256079851880df 0x14aa057c499016d)) (q (w 0x7841668299073e 0x35b45cb8aa71952 0x1bdc4108b750a32 0x26f45df8a42816b) (w 0xd140c040b993aa 0x3e62f2800881e7 0xc22086c5ad0985 0x86a092c12d1cbe))) (q (q (w 0x7b2095c2cf04ca 0x92c4e5414d800e 0x1a045e8831c82a3 0x10e45ff41578e36) (w 0x1f2c2ae86f30816 0x270c0e9875518b2 0xa542d0855b0afe 0x1cc31841779356)) (q (w 0x59c62c84aa80e7 0xe9a0c7c0090303 0xdbc73441a3800e 0x162c168814b03f6) (w 0xc3418983a10a62 0xf6c3c18da30a6e 0x144a0a5cec504b6 0x2dc43682e308a2)))) (q (q (q (w 0x6ae2b2856700ca 0x18943e681b11821 0x202c1b88048835f 0x8b424e809d0516) (w 0x2bdc3c081af0a62 0x11ac0a585650ace 0x126762825b07b6 0x152c2258465092d)) (q (w 0x19405b887f05c6 0x1eb425580f880cb 0x5d408283dd18b2 0x368c1898064813b) (w 0xdac04f40658f06 0x6c60038a3c81f3 0xb2c2388ae5168d 0x119c16a81488373))) (q (q (w 0x158c71f88ef0a6e 0x363c1528356838b 0x26a0eac1890ca6 0x26e38d855b0cfe) (w 0xb044718f2b0935 0x166c22c8dc7002a 0x26c4d781c51366 0x26f44e1865b014e)) (q (w 0x37421c8f2a83cb 0x7b600389c102ea 0x44341de84ab0769 0xf340f683570f5a) (w 0x1b5c38d81e50806 0x53435d80c30d86 0x270c65389bd1172 0x1a220f2c0071382))))) (q (q (q (q (w 0x26cc2b1861b15b6 0x124c47741a7834e 0x7c4dd41ed838a 0x103410a8fbb05d2) (w 0x17bc00a82c10472 0x26cc2cd84591b8e 0x2dc0d389af03da 0x196c2f380a701ce)) (q (w 0x442465389bd1172 0x7e00381891382 0x8240ed83510029 0x340438d8cfd1dc6) (w 0xef4884801f03aa 0x5340f287a90f56 0x26f44e188b91382 0x1a9a00fc9b7000e))) (q (q (w 0x1e0c26281a78b92 0x2cd400581e303c2 0x363c0c480b70776 0x30c15f8eb116f2) (w 0x90c2fe89bb1a02 0x22e44e08ca7003e 0x2e00389bd1386 0x1d4412884951aad)) (q (w 0x7e15282f70cb2 0x2dc3cd80a70459 0x6246be85e7003e 0x76e58186cd0f56) (w 0x796653857b17d5 0x7e605380e70371 0x27042f38ca70f36 0x3ca105c0071172)))) (q (q (q (w 0x26ec67e83b3051a 0x6241059109012a 0x2c0c2f287ab077a 0x270c4e0800b0d9a) (w 0x3a0405b400b800e 0xb0424d822d0c7a 0x3742b98475135e 0x26dc053845915be)) (q (w 0x13ac3aa800f194e 0x22e44e0865b029a 0x1c4de800b1386 0x10e426380f2812b) (w 0x1c541608ddf17fe 0x1b0c36b80b7112a 0x53432d86bb0186 0x316403c420b8de6))) (q (q (w 0x59c0ea821f9a02 0x1eac2f291090012 0x374379820b0f52 0x1d5465387cb15be) (w 0x22e44e089bd012a 0x1c00589ab1386 0x1eac0c481e4812b 0x1b3458181db03cb)) (q (w 0x22e44e08991012a 0x88a04ac0071386 0x3b3c19e82d303ce 0x166c426859301d2) (w 0x329c27587cb00aa 0x22e44e0865b136e 0x1c3aa89ab1386 0x254121800b029a))))))) (q (q (q (q (q (q (w 0x363c1dd865283cf 0x26b40048167043e 0x1ea411f8de50bca 0x1f2c56f86f30416) (w 0x22e44e080dd194e 0x82e00389bd1356 0x130c22b81d300ed 0x156c340804d0402)) (q (w 0x1d5410541d38b5a 0x90c00589c303ce 0x1f1c65041e7812a 0x134c287833b067e) (w 0xab442883891096 0x1dfc31f840b0372 0x3ac4329874d0efa 0x102436682a50542))) (q (q (w 0x179c0fc8b030bce 0x1eac0c484091afa 0x1da0dccb030d9a 0x59c0b7807900ce) (w 0x24079806304ca 0x44243e586f3059e 0x1eac0dc83fd0686 0x1d143668b030bca)) (q (w 0x26ac04a824303ce 0x270445c89c30016 0x624197400b800e 0x156c0864067830e) (w 0x19c37540958cfe 0x852086c00711d2 0x2dc0c3c4930f2a 0x1c05388e9097a)))) (q (q (q (w 0xffc30f859683cf 0x138421585d3086a 0x5e40bf87810622 0x2ea419386550166) (w 0x4340f383d31cb2 0x2ce00380a711d2 0x1c6c33d8e9d05d1 0x293c1f7820f0272)) (q (w 0x1b1c75b8e77041a 0x1c4d386bb052e 0x20dc0588308821b 0x190431f8df90baa) (w 0x13e432a8ea10efa 0x18603085030a0a 0x1c75b810d05b5 0xe5c03080b30163))) (q (q (w 0x29544d390a1053a 0x186003800b11d2 0xc9c34587810bad 0x2662086c1fb1752) (w 0x56413685d70ac6 0x72c08e8d93057a 0x14a40868993127e 0xb2c28e861f0f92)) (q (w 0x29c12583ef07fe 0x20ec41983d50546 0x57c07380b710be 0x1b640028105004e) (w 0x18600580610dae 0x280430d8dd71445 0x140427a844f0ba2 0x4f4511410d800e))))) (q (q (q (q (w 0x32c60c898d038a 0x2dc09682e310d6 0xa74015834713b2 0x2e846d68185021a) (w 0x448431e86410c7e 0x19ac32c877d0efe 0x23a452a89a72142 0x1c030800b0cb6)) (q (w 0x43605381868057 0x36ac06480a10cad 0xa5c0fe88a70c0a 0x184538802a8143) (w 0x16b4501402b8016 0x19540d98a3f0896 0xf541388e59064e 0x37f4082812d03f6))) (q (q (w 0x29744d483db11da 0xac52e8a71000e 0xae003800b029a 0x158c0f683f91c7d) (w 0x72c41480ce80c3 0x32e4197842f0626 0x17e02f81f705ea 0x21642fe8215149d)) (q (w 0x10ac49f82db07fe 0x90c0f383d30306 0x2762067c00714aa 0x1b1c0108a4f0bfa) (w 0x3ab42344021800e 0x33a09ec5630c36 0x231c4ec40cf8a0a 0x1c3e48ae70de6)))) (q (q (q (w 0x140c27f849682f3 0x26340748b7103ce 0x1644020859308c2 0x288c14d8d671402) (w 0x29c01080cf027a 0x1c52a86810cb6 0xac005814d147a 0x11842c74021800e)) (q (w 0xb6c11882b106a6 0x23bc71f86f307de 0x33e00385630c36 0x2762050c3d10141) (w 0xb041ae80150222 0x4e44f7413d800e 0x7c41df822b2242 0x7a46c980ad0f06))) (q (q (w 0xb2c22383130ad6 0x3a45b880a1027a 0x187c0208593131a 0x166c22c8bb902f2) (w 0x28f400380a70d02 0x29540678a23000e 0x2c0a68021000e 0x16c0a440218056)) (q (w 0x186c4778adb0a6e 0x14a401a40a18ac6 0x20c38a8563015a 0x16c49485611ede) (w 0x186c0a840358f92 0x5ac44d8839006a 0x30c36b85fd02be 0x16b404c8a710cb6)))))) (q (q (q (q (q (w 0x1a041ed81050ab6 0x16e12589c6806b 0x73402d81c502a1 0x53401381d7006a) (w 0x164a01ac0050cb6 0x1a0c5e88fa51e72 0x1a045dc871b19a2 0xd42cd84bf00b7)) (q (w 0x14b405e4035829a 0xd4c00a87c90222 0xb2c118851d0c3e 0xffc7b888e301ce) (w 0x40c435d86d707de 0xf5453882a3014e 0xf6c08288e113d6 0x2f8479a86b0815b))) (q (q (w 0x17f438d877100b2 0x7bc5eb84c10d76 0x140568681006a 0x84015800b029a) (w 0x10c25d4021800e 0x8452b80070016 0x19c1ab40218056 0x4ec18280d48057)) (q (w 0x26404a857d009e 0xd633f85ad0ab6 0x112432a809b2241 0x25ca01ac007006a) (w 0x1a4066820f071a 0x23a415e898d00ba 0x1c50090a1134e 0xcac18983c0809f)))) (q (q (q (w 0x13c2d8857d0192 0x293c32a86c50892 0x397c474814d2242 0x13e00390a11402) (w 0x1c6c244895b0435 0x53401a804e80b3 0xd600386bb2142 0xc3457390ad0325)) (q (w 0xd4027c9d905b6 0x1aec05880592242 0x2c14e814d0902 0x316201ac0070f3a) (w 0x19ac890805907d6 0x2c511829d006a 0xd6003814d0902 0x30c02c80050251))) (q (q (w 0x1760a684810d76 0x29c2034cdfd0b5d 0x2c01a805d80ba 0x4dc0988f88806b) (w 0x5b46ac82df0afa 0x120410d8009059e 0x266003829c812b 0x164c242809500ba)) (q (w 0x359c22c859b0b22 0xd60a6800b006a 0x1760038021147a 0x19fc79a83990615) (w 0x1c6c35986b104fa 0x17453886bb0186 0x84005803503de 0x1b5c0154035800e))))) (q (q (q (q (w 0xf5453887ad0db2 0x295447089a303f6 0x1c010800b006a 0x288c463804e806b) (w 0x2db417e404f800e 0x1014164854f10b2 0xefc5568c73095e 0x1c4f790a7061e)) (q (w 0x12040b8831a80bb 0x2b40039084815b 0x126a056c1d317c2 0x276416d863d06ba) (w 0x288c463804f0f3a 0x252027c0070cb6 0x11642cd85931772 0x5c42f780ad009e))) (q (q (w 0x90c02e814d0902 0x28f40058021006a 0x1204039404f800e 0x1ce0e985ad0ab6) (w 0xe4c02dc59b00b5 0x442403982d90e36 0x53204ac681029a 0x984177407380e6)) (q (w 0x12fc02c805b18b2 0x2540b885ef00e6 0x1a040a6800b0902 0x1e4263800880b7) (w 0x42ea039c71b0872 0x131c1778167077a 0x1cc35d8c590f56 0x16c00289e5097e)))) (q (q (q (w 0x84005814d009e 0x100c20a4035806a 0x27ac35d8171009f 0x120400287ab2062) (w 0x2c1ea814d0042 0xd451c800714aa 0x1eac03487a8806b 0x16402186bb1352)) (q (w 0x75c1ed89f114a2 0x2c0a68481000a 0x23b452b8a5d0042 0xd451f8007006a) (w 0x1e0418682fe8043 0x12c0f48389058e 0x8b4165880f1096 0xbec05382ad04a2))) (q (q (w 0x23a44d390a10f36 0x35f4247800b0cb6 0x2c53980070042 0x3ac16d40358042) (w 0x1c4778e3f0de6 0x1645378a2280b3 0x1c01a814d0b5a 0xd6010800b14e6)) (q (w 0xff442580010449 0x374401f82ad0d9e 0xf943cd80a7056e 0x42842ec811d05f6) (w 0x35f4005865b134e 0xd450080210e8a 0x173405a4001800e 0x1c5278519172e)))))))) (q (q (q (q (q (q (q (w 0xb6c2309068807f 0x23bc71f85870de6 0x16600385630c36 0x3fc2308f4101cd) (w 0x371c4c6808f0cf6 0x23a44ec82310606 0x64a02dc0071446 0xa6c02d83fd19e2)) (q (w 0xb2c41780591446 0xf943cd80a7055a 0x5345008001007e 0x8401a8d7d0016) (w 0x1b4c7574001800e 0x84539800a806b 0x1c51e8001007f 0x6010800b14e6))) (q (q (w 0x1dfc2248ea91741 0x269c0a6866b19a6 0x7c0574059800e 0x28040c280cb089e) (w 0x16b45d08adb131a 0x1df43bf829b0b62 0x19ac6698dad00b2 0x5c4527804f0d76)) (q (w 0x269c85088b11aea 0x843a288e90016 0x1c0a680010902 0x3fdc2798518803f) (w 0x1660038745149e 0x1fa01cc1710071 0x16e00389ef214e 0x1e7404288570072)))) (q (q (q (w 0x2b6402c86990f36 0x2c5008d671446 0x53400084810042 0x105a01cc007003e) (w 0xb3429386a9036a 0x92428c8b971ada 0x1c3a28a4f1fee 0x1ae411e826e80b3)) (q (w 0x2764118867b1aee 0x13c35d815b12c6 0x215c02d8171011e 0x1e6c3ce8085109a) (w 0x16434c865b0afe 0x1c24782430902 0x4dc14f81ac80d3 0xb3c00480631ab2))) (q (q (w 0x1204511829b0b26 0x2b640344073800e 0x7c01c848f00e6 0x1643a2800b029a) (w 0x1c51e80210002 0x2c0109195007e 0xf2466a4001800e 0x1fa421f8a228017)) (q (w 0x10ec4f7806f000e 0x1c012912103d6 0x2fdc18682e4803f 0x7c0d840218f06) (w 0x4019814d14aa 0x10ec4f4401f800e 0x942604039804a 0xfe00f80011472))))) (q (q (q (q (w 0x158c3c1830d2189 0xf545388a1f1cb2 0x292c4f5872d01ea 0x1401381d70072) (w 0x40a6803303d6 0x30c200fc03f003e 0x19d403a847d039e 0x2646e8820f11ae)) (q (w 0x42846ba8a4f0e5a 0x1c3a28033134e 0x19d410783ae8073 0x2d3423c847d044e) (w 0x16b43438be101d6 0x110c4ec403f800e 0x235c10782311862 0x252c4ec4059800e))) (q (q (w 0x2b3c09a89ef01d2 0xfc02c8d7701ea 0x1cb435980311152 0x53435d902102c6) (w 0x82018c0070066 0x3bd423a4021800e 0x2d741d2898d07de 0x1c0f581530792)) (q (w 0x24ec6ca800c807f 0xfc4f7801d13b2 0x3a45008515025a 0x288c22c8acf17c2) (w 0x158c2b585690882 0x1cf40fa80210f02 0x196c8908a4f0ca6 0x36003824303d6)))) (q (q (q (w 0x27641f7830d08b9 0x1cb434380eb1862 0xc3c564403f800e 0x421c24180c680d3) (w 0x39240e78aa90762 0x30c41f7806913de 0x1ae42c5827501d2 0x7ac5118d770ac6)) (q (w 0x1c230872d0066 0x3a47838b6480d3 0x1a456780f5026a 0x343968059007e) (w 0xcc0a680390062 0x7c01387450002 0x83c621400d800e 0x3451e402791ae))) (q (q (w 0xe0427b400d800e 0x32018c23112d6 0x4019801f14e6 0xa9c059849e8003) (w 0x356c64d86bd036a 0x463c52787c90f96 0x96c76288e92082 0x2afc281863b14ba)) (q (w 0x12f2006c007148e 0x1c474800b078e 0x17c09382508017 0xf4417a80ab114e) (w 0x7e10888930db6 0x29c24084ab0011 0x1d1400589ef003e 0x96c76286bb1382)))))) (q (q (q (q (q (w 0x428455f85030c76 0x1c34c8a47134e 0x6d419c834a8017 0x2bd45da87c90866) (w 0x29541788afb158a 0x3b1412d800d0016 0x23a40a6866b157e 0x297485089a71382)) (q (w 0x1c0008a470c76 0x1f2c1cd852a8017 0x219447987ab1546 0x1f2408f82170426) (w 0x26ec4c88f431836 0x30c00089c31372 0x22d40eb89a0801b 0x340618bf91baa))) (q (q (w 0x142a006c00b0002 0x3ca41fb840501ba 0x3434c83972212 0x3b144c88d271172) (w 0x47ac89b904b6 0x1da00fc00b1386 0x17a425584ef1b6a 0x31643d683ef0bca)) (q (w 0x14c40ba83d901ba 0x264469388b90f3a 0xe64d689c304b6 0x371c7e987bb0029) (w 0x1884285403f8b36 0x444c57380dd02ee 0xfc4d58755001e 0x264469388b90d32)))) (q (q (q (w 0x3e4e1825b1d8a 0x1663608e71016d 0x1642408979059d 0xe44d9859b001e) (w 0x349c762801f135a 0x3d644dc89911bf6 0x53479788b91386 0x1c006800b0002)) (q (w 0x267c2d18b3a801f 0x8b427e8706803f 0x26643ce8b3b0a62 0x6ac0a5403987b6) (w 0x2602024c63b0092 0x3154256804906be 0xe40fd85eb0b62 0x96c762874507b6))) (q (q (w 0x17aa01ccdfb0c76 0x101425640498b36 0x1244ca809d07aa 0x140a6801f0072) (w 0x7e00083db15fe 0xaa01cca731485 0x268c0fd8b3b00b2 0xe42488ec51bf6)) (q (w 0xf6c57f800d003e 0x36005800f0002 0x28945018ab700c9 0x166c2d6878106ae) (w 0x2cec138832700ce 0x7ec6fe8add07aa 0x3452489a90c76 0x40a68aff07b6))))) (q (q (q (q (w 0xa9a005c00f0016 0xab442588ef0226 0xa6c2c8400d84b6 0xf2c428800d1446) (w 0x1f243e58461036a 0x23a48208a4f231e 0x360038a4714ba 0xb4418680e50f05)) (q (w 0x3e31d82a715ee 0x2abc32a81850489 0x7d40118347064e 0x1c31d88e90622) (w 0x3b143ce800e803f 0x2802011c63b04b6 0x2764168845b007e 0x1e0c02d830d0626))) (q (q (w 0xab4042844110ae 0x3b144e088e9014e 0x1c34c863b04b6 0x12040c7805c8057) (w 0x7c0118a230056 0x1a644e088e90e8a 0x8d41a5401f800e 0x2bd43e481b507fa)) (q (w 0x7c52a82f1158a 0x534762825b001a 0x2704474800b0486 0x4523863b14ba) (w 0xe0c736400d800e 0x18ec12d8dfb0a62 0xf3c737401f9a4a 0x175a015c01f0047)))) (q (q (q (w 0x20c0ac86890996 0xc4c0d9803f8f92 0x1430d85630f06 0x39c1ea8e5916f2) (w 0x20e402a889b025a 0x29c436b810502d6 0x187c01f404987b6 0x1e0c66283130366)) (q (w 0x95c220840507fe 0x2de4002827103ea 0x4b407383d51cb2 0x5ac41c80551136) (w 0x236453886d7020a 0x12450d859b07b6 0x26e446c8745029a 0x180421c403f8002))) (q (q (w 0xfc1ab817102ea 0x290435d86d70bca 0xf6c5388b3b13ce 0xf5446c800516f2) (w 0x452480011372 0x23143d6403f801a 0x12b404283d910be 0x12631d825b1d8a)) (q (w 0x100406e84130151 0x18ec3b180491c9e 0x90c02dcec51bf6 0x117c110405d8e8a) (w 0xc340d9846d15ee 0x18ec2b18da30f06 0x196300808680bf 0x276c1fd8dc72092))))))) (q (q (q (q (q (q (w 0x11043c1830d064a 0x28942cd827103ea 0x154096884d00be 0x18ec3b18243020a) (w 0x1b5c00289f107aa 0x27c42f2818f14e2 0x270c00284bb1676 0x53401f8aff00ba)) (q (w 0x1c006800b0002 0x62404685ae807f 0x2b743d58d8f03ea 0xf6c3668b030646) (w 0x16c52b405d8c76 0x3cbc57f803900ba 0x2c121800d007e 0x12fa005c0070002))) (q (q (w 0xe40038a47004a 0x82006c007148e 0x18ec0f58a230ac6 0x3421f8007004a) (w 0x1fa40a680010066 0x4bc21e40398016 0x943f480390186 0x1b3419140398016)) (q (w 0x1744f5403f8172 0x1f72034c00515fe 0xaf40838073899a 0x2764208896b06a6) (w 0x3744810820f0432 0x269c850866b0132 0x1c52a863b0066 0x11bc0db800e80ff)))) (q (q (q (w 0x21cc332918d0342 0x10443ee8c2f099a 0x368c4f7830d13b2 0x158c5fb87830042) (w 0x2bfc31d81eb1446 0x1c1218a5507ca 0x7741968bf6801f 0x9cc81489ef121a)) (q (w 0x7040c989d902e6 0x117c3ac86ff07de 0x3a4230900315f6 0x3c2cd8acf0b22) (w 0x18ec0f58a5500fe 0xcc006803915fe 0x1c0a680010016 0x6cc22589fc801f))) (q (q (w 0x2afc13883270b5a 0xfa010c3d503f6 0x166c0b9827109b6 0x4b4010805f143e) (w 0x154538884d0dae 0x41402e806907b6 0x3401c8aff001e 0x53400581eb0066)) (q (w 0x114c126400b8002 0x12b42008256801b 0x19a007c63b0ec6 0xf743d6805b03f6) (w 0x1c51e8745001e 0x457f8a3f136e 0x2c0008a350016 0x3c005879e801f))))) (q (q (q (q (w 0x28da007c0070002 0x457f8a3d03ae 0x3c01280330016 0x17451c4021800e) (w 0x8457f800f0066 0x2c51e80010016 0x40058a35000e 0x2e36c84de8003)) (q (w 0x1bc2007c007134d 0x1c3774021800e 0xfe00386168073 0x270202ec0071425) (w 0x1c0ec405f800e 0x1a600389d880cf 0x408203fc0070571 0x1c1a04083800e))) (q (q (w 0x21e00388a4810b 0x3072046c0071e5d 0x1c2aa408f800e 0x2660038198812b) (w 0x7204ec0070d5d 0x1c7e0401d800e 0x2a60008232800f 0xa4c055c4b904b9)) (q (w 0x1eaa056c36700ce 0x220482440af822e 0x1aec08b860112b6 0x166c0568dc714e2) (w 0x141ce80a9029a 0x2b6000806701ae 0x5c40c0834504bd 0x19c1ac80ae8163)))) (q (q (q (w 0x120405840af8002 0x2d659f81a88167 0x158c30d80910eca 0x184205cc19f0166) (w 0x18141ca86e1050e 0x2e42d680b4817b 0xd9c30d8091017a 0x2d60cf80b30ac6)) (q (w 0x1a340e18dcd0205 0x82420d40b98ab6 0x2f46ac80da817b 0x180403280150d62) (w 0x1e43ae863080cb 0x41c0e88e8b0132 0x3f440a68065081e 0x26600583ec80cb))) (q (q (w 0x26205ecbab00cd 0x186c53887ad0bd2 0xe74054814d0166 0x2bc056819f0122) (w 0x19c06b8359000a 0x2ac00083670526 0xd9c06b80670526 0x34a415e40918002)) (q (w 0x371c1bf826d002a 0x2662cd84591c4a 0x45c36180a10165 0x53404c819f14e2) (w 0x1d14002839d0152 0x403380d706ce 0xa4c05580910cb6 0x4033836701ae)))))) (q (q (q (q (q (w 0x244539823a8123 0x24600080d700ce 0x4033800501ad 0x26421d839c8133) (w 0x24600080910152 0x2662d48eaf016d 0x1664088913d021d 0xd14167808904ca)) (q (w 0x2a62ad81688113 0x4a055c405093d 0x6740484013881e 0x29414a40ad8466) (w 0x35a052c0ad0122 0xa5405680a500ae 0x6bc07d40578122 0x2be1b68090814b))) (q (q (w 0x1a3408186090171 0xea054c5b10152 0x11ac0d780a50c46 0x1d140a680a9135e) (w 0x26e40568295066a 0x2bc4e180571366 0x2441ba8c93023a 0x19201dc0910506)) (q (w 0x141ce80b5017a 0x2a42d8806706b2 0x35c1b482ab029a 0x15c0488295015a) (w 0x2a40d480110076 0xd9c0568295029a 0xda41558057033e 0x3e401d80d70122)))) (q (q (q (w 0x1601d80d70122 0x9404884c10345 0x1bc0cf4011800a 0xdac321809f1fae) (w 0xdb41d4826b073a 0x55400e80110fd2 0xa5400281eb004a 0xa5404b80058122)) (q (w 0x103c17040118122 0xb5c04f83670c52 0x1bcc39185ef0556 0x35c038836906d6) (w 0xa54002865b0022 0x3b40dd40058122 0x4610e8baf067e 0x77a01dc6251991))) (q (q (w 0x3b940794057850e 0x35f401a809280cb 0x262407889d480df 0x101c7364071943e) (w 0x77c18383f48123 0x25e1b680008127 0x140428005011a 0x21404b8002810b)) (q (w 0x19c5398002811b 0x21404680050476 0x2f945d7827a8007 0x21637a86bf2312) (w 0x26ea033ca7300cd 0x2c4400d89ad00ca 0x8440a688790902 0xb43cd879d0c36))))) (q (q (q (q (w 0xa0c18189b315b2 0xd5414a89b71926 0xcc4de89c30002 0xc002809700be) (w 0x8ec03380d68003 0xc84000c001000a 0x27c43a2805a8007 0x1600389e71182)) (q (w 0x28d446a801f147d 0x2003c7ad0bd2 0xfdc51f401b8f1e 0x27941e2857f09d2) (w 0x6c44f283c5000e 0x1ea42d787aa800f 0x43a00fc63b0ec6 0x180423d84772086))) (q (q (w 0x16846e385910b26 0xb45f48088805b 0xac6fd801f0d76 0x1d5c1e280aa805b) (w 0xac00f80c3005a 0x2bfc762825b0252 0x1c2bf863b1bf6 0x6c50a801b1416)) (q (w 0x7e00d805c800f 0xc540144007800e 0x12b2014c9c90d56 0x349c09180dd1bfe) (w 0x279c46089c5000a 0xac01440058a7a 0x6c2bf8aff1d8a 0x282c003801f000a)))) (q (q (q (w 0x1600d8a150036 0xf141fb84050ab9 0xa61fb80dc800f 0xac003803b095a) (w 0x1d8c762801b13be 0xd5a003c63b15fe 0x34946f28e3f0dae 0x43ec50d8ad70052)) (q (w 0x1400388d913ce 0x1400d8a14800b 0x454431a4005803e 0xa63958ae8800f) (w 0xae061801b0235 0x7c002802d804a 0x41bd806a800b 0x6c002838a8067))) (q (q (w 0x30c08d4005803e 0x17bc7c780148077 0x17c069810080bf 0xf0c79382b308f2) (w 0x19fc2db8387009a 0xe202fc0010ab6 0x13410284c30a2e 0x42ad85b7070e)) (q (w 0x277c2458a0e8073 0xdec0ca404d942a 0xc541d140658002 0x1acc86689d504ea) (w 0x1aec77b87a70d9a 0x1c6c340839280cf 0x2ba4069906a80d7 0x42718967046e))))))))) (q (q (q (q (q (q (q (w 0x58482181648113 0x136400a408d8912 0x23403b90dd050a 0x2fa400440778912) (w 0x1ac4359806300ee 0x14094871b0806 0x203bc129229a 0x6c1c5408d829e)) (q (w 0x281203bc077012f 0x27e4f98a15038a 0x522052c6cd1cf9 0x31cc214852f0592) (w 0x2443d3914907ee 0x1a64002865b15ae 0x6c4ef8de50e8a 0x9400d8a1500ee))) (q (q (w 0x6c464804c8123 0x19a026c09100ee 0x1cb42588d2b006e 0x6c17c40378006) (w 0x14048804d006e 0x295a002c01b0076 0x29c037403780e2 0x16002801e809b)) (q (w 0x3eec02884cf021d 0xdec1188aeb0606 0x1e3c02e40678002 0xb4c23f81ca80df) (w 0x64463d40718102 0x282203bc24d059e 0xdd400740818036 0x2460bd8004801f)))) (q (q (q (w 0x242054c37712fd 0x1f2048c0810036 0x96c4f98a050f3a 0x282c50a8ec50c76) (w 0x2043a2811d028e 0x4048801b0486 0x1f4054800480fb 0xdd44cb407d8036)) (q (w 0x1f400d80050123 0x1a61b1806880fb 0x1400d83631391 0x349404c407d80fa) (w 0x28144f9809f00c2 0x1d144ef88c90046 0x2011c07d0cb6 0x2b4c0444061817e))) (q (q (w 0x25d465d901d0216 0x1f4002835500c2 0x1f428884d080c3 0x19ca044c00506aa) (w 0x5140698479179a 0xedc0e8810707de 0x16dc0df815d060a 0x2a600083550cfe)) (q (w 0x34a03bc45300ed 0x50462c82370912 0x74408380d9069e 0x1c6c03b83b700f6) (w 0x2a402980230076 0x25d400d800f0452 0x1f403085110112 0x3e000800506aa))))) (q (q (q (q (w 0x1322029c2590001 0xe2030c005001e 0x1a0454b805f18b2 0x55c01540398002) (w 0x14530811500d2 0x8c035803a8057 0x454034801b0072 0x114030802b14c2)) (q (w 0x3e002800f00fa 0x25fa011d11b132d 0x21a015c99706f2 0xea022c01b001e) (w 0x6c02e803b811a 0x3c02283030266 0x1eac1b18094808b 0x1a400783ad0d9a))) (q (q (w 0x272022c005008a 0xd540ca405f86ee 0x11408a800f00be 0x5f40474061800a) (w 0x9a401d8f1503e2 0xb74030805100ce 0x40740de81c1083a 0x17c1188fa715d6)) (q (w 0x11408a800f06aa 0x3e000801b000a 0x14007801b0121 0xee04080df001f) (w 0x1e3c01d838b00b9 0xb4007403b8002 0x25c002803b00d2 0x16002803b00d2)))) (q (q (q (w 0x76a007c0a511c1 0x23244cb8a150046 0x1b7c2f284ee8047 0xef474a87ad2162) (w 0x52016c001000a 0x6041da840f001a 0x1b7c1d5400d800a 0xee147818b1d2a)) (q (w 0x99435680530871 0x1234016800c808b 0x112028c0050302 0x1f2c12681c10de6) (w 0x7cc1da83ef083e 0x140c0802d0772 0x40c0803a805b 0x116002802d0077))) (q (q (w 0x17600083870f65 0x9bc07980630b95 0x466c818103be 0x1062d2804080bf) (w 0x18673e818d03a9 0x1e3c033c7ab057e 0x4002805f0186 0x1a6000806f0102)) (q (w 0x29c65383630091 0x12657f89c91416 0xe40a382430e8a 0x1a450a80010f1e) (w 0xe600080810f1e 0x1e3c712805d0241 0x104502405d8002 0x1e3c4e483fd1c7e)))))) (q (q (q (q (q (w 0x17402480010d02 0x43c782430e8a 0x2043c78039142a 0x4037800100d2) (w 0x57420780c48073 0x12602284dc8083 0x12b2020c67f0081 0x15c1dc405d87b2)) (q (w 0x106020800080af 0x1ea435d809b0185 0x30c03087aa80d3 0x142f280b100d7) (w 0x604246800c80df 0x1bc3d682bf077a 0x4062006c01b000a 0x1be00285e5031e))) (q (q (w 0xef40c08057031d 0x1bc02bc7ad057e 0x30c030406f800a 0x17940c7806a80c3) (w 0x1bc034806b800a 0x6c0068a150036 0x162034c0810072 0x265c5058d27227e)) (q (w 0xa202cc5e71192 0x259c65d810b0026 0x172014c00106fa 0x4fc50583d70802) (w 0x1be02c88c90f5a 0x10400d8029142a 0x1a40408039000a 0x12c6ae87ca8053)))) (q (q (q (w 0x203488c899f0936 0x29c1ec800b095a 0x29843d682a9023a 0x1ea40618aff0d32) (w 0x373c502404180b2 0x1042b9804b9392 0x6c50a848f0e8a 0xa601c80690052)) (q (w 0x42c0098ced0b31 0x2dc086809f12ce 0x164464865b194e 0xdf400285e90bce) (w 0x1ba020c0010036 0x27a034c01b1c4a 0x1a432d8b3d1c4a 0x6c50a801b0082))) (q (q (w 0x20401c8745001a 0x1ac02b400d8052 0x72c3264029800a 0xff4573883d0f96) (w 0x329c053816b016e 0x17a42f388c91392 0x29c02e4041823a 0x17657f80579416)) (q (w 0x6471f81191409 0x1c6c03c83b507de 0xef435d82a900ba 0x1043d687a9057e) (w 0x298404080050052 0x285400d8039001a 0x63a006c01f0036 0x10ec040401983be))))) (q (q (q (q (w 0x360068029800a 0x201cc37b0001 0x80c00040418662 0x1a61ef800080bb) (w 0x7fa035c3330001 0x3dac000406f8006 0x1e67d3800080ef 0x203dcaeb0001)) (q (w 0xc1dd407d818a 0xe00180d08113 0x2046c2070001 0x13c0414001805e) (w 0x1a41b2402f8d76 0x1aec0418093050e 0x6c043404f83d6 0x23e00681eb0107))) (q (q (w 0x10402e807505cd 0x543a18e270512 0x164c14084850212 0x38940478d670b22) (w 0x1694006800503d6 0x389404040418102 0x6c0068c2080eb 0x224157823e812b)) (q (w 0x194c3b1856d01ce 0x272464b8a0b06c6 0x179c2f488c9141e 0x26e3d48097801a) (w 0x1d4020801b0486 0x1254051409d812a 0x194462e856d049e 0x325c50582fb17d6)))) (q (q (q (w 0x1ea404b88c9141e 0x3404a809d14c2 0x27603a80410036 0x285404fc50d1fbd) (w 0x23244e483630372 0x1d404085a5000a 0x3404e8a0f0486 0x8a051c0410036)) (q (w 0x2740518a0f013e 0x1400d804100ea 0x8e04085a5001a 0x21a020c00d141d) (w 0x1ca03ac01b001a 0x1ce00e841100fa 0x23a03ec00500ea 0x90c00d807d0136))) (q (q (w 0xf46ab407d812a 0x282c4e487510dfe 0xbec0cb88c9140a 0x1ea404b85e70bd2) (w 0x23c020807500e6 0x254011800d000a 0x1f2a01ec01b00fa 0x17940798a150482)) (q (w 0x1034207802f0f52 0x7ac006807907de 0x3601e80050036 0x196203ac01b0081) (w 0x11c4280884100de 0x329c3e5879d0b5e 0xd8c3d4823f0f56 0x281450a89c90722))))))) (q (q (q (q (q (q (w 0x6c0f580231192 0x1d404a800d0486 0x265c0f287a8801b 0x1d4006801b1192) (w 0x2812006c0750d9a 0x1f600d80758046 0xf601e8b9300f1 0x244040c1db132d)) (q (w 0x1f430d88c9007a 0x2854006801b0082 0xf600280730036 0x379c24c850f12a5) (w 0xf5c1b188eb0f06 0x18742c440738f56 0xabc21681cb034a 0x2e6c17d8beb0a46))) (q (q (w 0x8c62d811d00e6 0x212c42180e7016e 0xf5c0b5883d025a 0x232402080350f56) (w 0x27241b187a90bd2 0x25400d8075007a 0x16a006c01f001a 0x1724131402386ee)) (q (w 0x78c0f087830ac6 0x179c32987630112 0x8c505403d8bd2 0x3457f897f142a) (w 0x21c3a2801b0486 0x179409540238036 0x133472489c88083 0x8b40f181a10022)))) (q (q (q (w 0x15b405b80e70112 0x194c2f480e10ec6 0x282c1bb80351606 0x25fc5078c21192e) (w 0x90c00680051192 0x6c011802503d6 0x30c01e82be8023 0x1421d8a08804b)) (q (w 0x16e00d8023007b 0xf5c0af88570109 0x283c5058a0d1392 0x1ea40c485e71192) (w 0x30c00e805b2062 0x6c01181eb0022 0x122008c005072e 0x30fa011ca3f00a2))) (q (q (w 0x604011809300d2 0x16450a4023800a 0xaa402b8a148093 0x8c02487a90f5a) (w 0x20c00d801115fe 0x1eac57f81d48047 0x8c5fc80c30f52 0x6c02487a880af)) (q (w 0x8c061801100ae 0xa014c0290047 0x1254165882b038e 0x384073812d096a) (w 0xf5c2b6886517d6 0x283c4bf8a0b132e 0x1ea43d585e70bd2 0x6c4ba8aff1842))))) (q (q (q (q (w 0x8c0f58011001a 0x17c02240118052 0x4402185fd000a 0x3a0404481248047) (w 0x1dfc18b831913e6 0x329c06e80bb1bae 0x8c4e483910096 0x17f402181151122)) (q (w 0x1a643a2865b0486 0x8e00680110036 0x6451f80510059 0x1438d82090076) (w 0x109421b40198022 0x22ec001864f06e6 0x2c096887d1056 0x126a005c6d7008e))) (q (q (w 0x108c21387cb00e2 0x4b441d882b0006 0x1ea43d585e701ce 0x27cc0238e710016) (w 0x329c0538a051bae 0x25fc50a89970142 0x8c4ba88910032 0x196c00686990036)) (q (w 0x19a001c7450022 0x2e00180c30036 0x2854506810d016d 0x62400585e707ae) (w 0x6c3d58e7d057e 0x132001c0030186 0x1f2c50a400b8f36 0x5424383490de6)))) (q (q (q (w 0x1e4772801307de 0x6c002803900f6 0x13c37440138022 0x3eec0b74019800a) (w 0x8bc146800103e6 0xef42f280f30e62 0x1400c87ab0f52 0x6e44e440018022)) (q (w 0x3c0008a15141e 0x45412180030036 0x2852000c013001a 0xc00980010392) (w 0x15c450440018036 0x1940be81430a6a 0x1e42078ee5002a 0x8c4002800d0072))) (q (q (w 0xef4045806a8027 0x3c4c06080132062 0x1e401988cf081e 0x34002803900f6) (w 0x17411581388027 0x8e2f280f2802b 0x18c1328053007d 0x4ac12681c103be)) (q (w 0xef414883b5050e 0x238c0b680230f5a 0x1fc00986bb005e 0x54001801b0002) (w 0x1ea2014c0050022 0x4400a80290082 0x2c50a4029800a 0xdc3d58e7107ae)))))) (q (q (q (q (w 0x4c00780291842 0xc00d800100fe 0xafa005c00d0022 0xc005903100c2) (w 0x63401240138036 0x90c000800b0026 0x1cc407b40018036 0x643d485e501e6)) (q (w 0x10c2005c0050022 0x4ac046824d0336 0xef4148818b050e 0x238c0b680230f5a) (w 0x4400286bb005e 0x34001800b0586 0x1dc01040138002 0xb3c07188e300c6))) (q (q (w 0x14006800901e6 0xb0c00987a90bca 0x4400d80030016 0x283a005c001001a) (w 0x4e0158a150102 0x3400d800f0016 0x1a005c0010006 0x9fc276400780fe)) (q (w 0x3f9c28485330966 0x1fc16780070c66 0x34bc0b8800922a2 0x17940018001000a) (w 0x34008800b057e 0x6c00780010026 0xf4000c00d0006 0x23ac01340038036)))) (q (q (q (w 0x392428689c91f4a 0x54121872d152a 0x1cc4e44007800a 0x1c62d8a050062) (w 0x2dc1de80050486 0x4b442180e71092 0xddc0f5803507ae 0x1eac1ec88c912fe)) (q (w 0x3f425a4007801a 0x2fac5cd85230e32 0x39c44b8007132e 0xf641eb8377006a) (w 0x23244bf8a0f0f56 0x1f1432d86991842 0x4400d800103d6 0x69a003c003001a))) (q (q (w 0x23ac037806d03c2 0x283c41089c9031a 0x3c02a8845141a 0x1eac00e87a907ae) (w 0xc000800503d6 0x2600380c30036 0x2417d8361002d 0x28344e483d70132)) (q (w 0x179c007897f141e 0x743d587a90312 0x6c00180070186 0x34002800103d6) (w 0xd80ef003e 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h42 h44 h48 h50 h52 h58 h59 h61 h64 h111 h114 h122 h123 h125 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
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
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2441550 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3320,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z872,Z4111,Z872,Z872⟩,(R u32 Z1544 32),Z2363⟩,⟨⟨(R u7 Z295 7),Z3701,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1034,Z1783,Z2680⟩,⟨⟨Z501,Z3948,Z501,Z501⟩,Z1193,(R u6 Z1923 6),Z2813⟩,⟨⟨(R u6 Z647 6),Z4022,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1409,Z2181,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3385,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z919,Z4129,Z919,Z919⟩,(R u32 Z1589 32),Z2398⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3866,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1071 6),Z1828,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z529,Z3968,Z529,Z529⟩,Z1269,(R u7 Z1967 7),Z2836⟩,⟨⟨Z686,Z4043,Z686,Z686⟩,Z1440,Z2254,Z3096⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3489,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z950,Z4153,Z950,Z950⟩,(R u65 Z1670 65),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u65 Z396 65),Z3911,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1110,Z1850,Z2757⟩,⟨⟨Z574,Z3985,Z574,Z574⟩,(R (R Z1347 u59 59) u155 155),Z2011,Z2856⟩,⟨⟨(R u71 Z729 71),Z4061,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1483 32),Z2276,(R u122 Z3203 122)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3555,(R u6 Z262 6),(R u6 Z262 6)⟩,Z990,Z1746,Z2613⟩,⟨⟨Z468,Z3931,Z468,Z468⟩,(R u71 Z1148 71),Z1886,Z2783⟩,⟨⟨Z610,Z4005,Z610,Z610⟩,(R u32 Z1381 32),Z2061,Z2896⟩,⟨⟨(R u1 Z798 1),Z4080,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1513,(R (R Z2327 u105 105) u125 125),Z3292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3328,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z895 u114 114),(R (R Z4115 u42 42) u48 48),(R Z895 u114 114),(R Z895 u114 114)⟩,Z1552,Z2368⟩,⟨⟨(R u71 Z302 71),Z3749,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1041,Z1794,Z2690⟩,⟨⟨Z507,Z3952,Z507,Z507⟩,(R Z1213 u96 96),(R u70 Z1935 70),Z2818⟩,⟨⟨(R u6 Z653 6),Z4028,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1416,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3413,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z926,Z4134,Z926,Z926⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2473⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3898,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1077 6),Z1833,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3972,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1974 7),Z2840⟩,⟨⟨(R u7 Z695 7),Z4047,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1453 u61 61) u157 157),Z2258,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z162,Z3500,Z162,Z162⟩,⟨Z957,Z4157,Z957,Z957⟩,Z1693,(R u57 Z2505 57)⟩,⟨⟨Z421,(R Z3917 u42 42),Z421,Z421⟩,(R u7 Z1120 7),Z1860,Z2761⟩,⟨⟨Z578,Z3991,Z578,Z578⟩,Z1365,(R Z2033 u48 48),Z2863⟩,⟨⟨(R u32 Z751 32),(R Z4066 u42 42),(R u32 Z751 32),(R u32 Z751 32)⟩,Z1487,Z2281,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3633,(R u70 Z273 70),(R u70 Z273 70)⟩,Z998,Z1752,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z474,Z3935,Z474,Z474⟩,(R u71 Z1155 71),Z1895,Z2794⟩,⟨⟨Z618,Z4009,Z618,Z618⟩,(R u32 Z1386 32),(R u57 Z2081 57),Z2902⟩,⟨⟨(R u65 Z821 65),Z4085,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1529 u96 96),Z2339,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z900,(R Z4120 u42 42),Z900,Z900⟩,Z1573,Z2377⟩,⟨⟨(R u71 Z310 71),Z3757,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1051 u69 69),Z1800,(R Z2694 u114 114)⟩,⟨⟨Z519,(R Z3958 u42 42),Z519,Z519⟩,(R u57 Z1225 57),(R u70 Z1944 70),Z2823⟩,⟨⟨(R u70 Z668 70),Z4032,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1424 u96 96),(R (R (R Z2217 u105 105) u111 111) u123 123),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3427,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z933,Z4138,Z933,Z933⟩,Z1640,(R Z2483 u111 111)⟩,⟨⟨(R u1 Z373 1),Z3903,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1093 70),Z1841,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z554,Z3976,Z554,Z554⟩,(R u122 Z1313 122),(R Z1979 u167 167),Z2845⟩,⟨⟨(R u7 Z703 7),(R Z4052 u42 42),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1468,Z2262,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z189,Z3517,Z189,Z189⟩,⟨(R (R Z977 u52 52) u148 148),Z4161,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R Z1715 u42 42),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R Z446 u42 42),Z3921,(R Z446 u42 42),(R Z446 u42 42)⟩,(R u7 Z1127 7),(R Z1874 u5 5),(R u50 Z2766 50)⟩,⟨⟨Z587,Z3995,Z587,Z587⟩,(R Z1373 u123 123),Z2043,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z772,Z4071,Z772,Z772⟩,(R u32 Z1492 32),(R (R Z2297 u61 61) u173 173),Z3246⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3645,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1002,Z1768,Z2639⟩,⟨⟨Z484,Z3940,Z484,Z484⟩,(R u32 Z1168 32),Z1905,(R Z2805 u114 114)⟩,⟨⟨(R Z627 u69 69),Z4013,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1391,Z2156,Z2906⟩,⟨⟨Z845,Z4089,Z845,Z845⟩,(R u32 Z1535 32),(R (R Z2355 u42 42) u48 48),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3378,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,(R Z4124 u48 48),Z907,Z907⟩,Z1579,Z2393⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3823,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1063 6),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2700⟩,⟨⟨Z525,Z3962,Z525,Z525⟩,(R u57 Z1232 57),(R u70 Z1951 70),Z2832⟩,⟨⟨(R u70 Z676 70),Z4038,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1429,(R (R (R Z2222 u105 105) u111 111) u123 123),(R u122 Z3091 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3446,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z942,(R Z4143 u48 48),Z942,Z942⟩,(R u1 Z1650 1),Z2487⟩,⟨⟨(R u1 Z382 1),Z3907,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1100 70),Z1846,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z565,Z3981,Z565,Z565⟩,Z1339,(R u71 Z1997 71),Z2850⟩,⟨⟨(R u71 Z717 71),Z4057,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1479 u89 89) u125 125),Z2268,Z3198⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3545,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z982,Z4165,Z982,Z982⟩,(R Z1742 u114 114),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z459,Z3927,Z459,Z459⟩,(R u71 Z1139 71),Z1880,(R u50 Z2771 50)⟩,⟨⟨(R Z601 u5 5),(R Z3999 u48 48),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1377,Z2051,Z2891⟩,⟨⟨(R Z790 u96 96),Z4075,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1497 32),Z2311,(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3670,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1022,Z1775,(R Z2645 u123 123)⟩,⟨⟨Z493,Z3944,Z493,Z493⟩,(R u32 Z1178 32),(R u6 Z1915 6),Z2809⟩,⟨⟨(R u6 Z638 6),Z4017,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1395,(R u122 Z2162 122),Z2910⟩,⟨⟨(R u50 Z858 50),Z4107,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u32 Z1539 32),Z2359,(R Z3316 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3321,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z873,Z4112,Z873,Z873⟩,Z1547,Z2365⟩,⟨⟨(R u7 Z296 7),Z3742,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1035,Z1784,Z2681⟩,⟨⟨Z503,Z3949,Z503,Z503⟩,Z1196,(R u6 Z1924 6),Z2814⟩,⟨⟨(R u6 Z648 6),(R Z4024 u48 48),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1410,Z2183,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨Z35,Z3386,Z35,Z35⟩,⟨Z921,Z4130,Z921,Z921⟩,(R u32 Z1590 32),Z2399⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3868,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1073 6),Z1830,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z532,Z3969,Z532,Z532⟩,Z1274,(R u7 Z1968 7),Z2837⟩,⟨⟨(R u7 Z688 7),Z4044,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1450 u61 61) u157 157),Z2255,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3491,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,Z4154,Z951,Z951⟩,(R u65 Z1673 65),(R u57 Z2499 57)⟩,⟨⟨(R u65 Z399 65),Z3912,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1113 7),Z1851,(R u50 Z2758 50)⟩,⟨⟨Z575,Z3986,Z575,Z575⟩,Z1353,Z2014,Z2857⟩,⟨⟨(R Z735 u111 111),Z4062,(R Z735 u111 111),(R Z735 u111 111)⟩,(R u32 Z1484 32),Z2277,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3560,(R u6 Z263 6),(R u6 Z263 6)⟩,Z992,Z1748,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z469,Z3932,Z469,Z469⟩,(R u71 Z1150 71),Z1889,Z2787⟩,⟨⟨Z612,Z4006,Z612,Z612⟩,(R u32 Z1382 32),(R u57 Z2076 57),Z2897⟩,⟨⟨(R u1 Z800 1),Z4081,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1516,(R (R (R Z2328 u105 105) u111 111) u125 125),Z3293⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3351,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z896 u114 114),(R Z4117 u42 42),(R Z896 u114 114),(R Z896 u114 114)⟩,Z1553,Z2369⟩,⟨⟨(R u71 Z303 71),Z3750,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1043,Z1795,Z2691⟩,⟨⟨Z510,Z3955,Z510,Z510⟩,(R Z1214 u96 96),(R u70 Z1938 70),Z2819⟩,⟨⟨(R u70 Z661 70),Z4029,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1417,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u122 (R u121 Z2978 121) 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3415,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z928,Z4135,Z928,Z928⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),Z2475⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3900,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1086 70),Z1837,Z2729⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3973,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1976 7),Z2841⟩,⟨⟨(R u7 Z697 7),Z4048,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1454 u61 61) u157 157),Z2259,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z163,Z3501,Z163,Z163⟩,⟨(R (R Z973 u52 52) u148 148),Z4158,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u50 Z1696 50),(R u57 Z2506 57)⟩,⟨⟨Z424,(R Z3918 u42 42),Z424,Z424⟩,(R u7 Z1122 7),Z1863,Z2762⟩,⟨⟨Z579,Z3992,Z579,Z579⟩,(R (R Z1370 u89 89) u123 123),(R Z2035 u48 48),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z761 u48 48),Z4067,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1488,Z2283,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3635,(R u70 Z274 70),(R u70 Z274 70)⟩,Z999,Z1754,Z2626⟩,⟨⟨Z477,Z3936,Z477,Z477⟩,(R u71 Z1156 71),(R Z1900 u69 69),(R Z2800 u114 114)⟩,⟨⟨Z619,Z4010,Z619,Z619⟩,(R u32 Z1387 32),(R u57 Z2083 57),Z2903⟩,⟨⟨(R u65 Z824 65),Z4086,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1530 u96 96),(R (R Z2351 u42 42) u48 48),Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z902,(R Z4121 u42 42),Z902,Z902⟩,Z1575,Z2378⟩,⟨⟨(R u71 Z311 71),Z3817,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1053 u69 69),Z1803,(R Z2695 u114 114)⟩,⟨⟨Z521,Z3959,Z521,Z521⟩,(R u57 Z1226 57),(R u70 Z1946 70),Z2824⟩,⟨⟨(R u70 Z670 70),Z4033,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1426 u96 96),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3052⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3441,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z935,Z4139,Z935,Z935⟩,(R u1 Z1644 1),(R Z2484 u111 111)⟩,⟨⟨(R u1 Z376 1),Z3904,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1095 70),Z1842,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z556,Z3977,Z556,Z556⟩,(R Z1316 u89 89),(R u71 Z1988 71),Z2846⟩,⟨⟨(R u7 Z704 7),Z4053,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1476 u89 89) u125 125),Z2264,(R u122 Z3195 122)⟩⟩,⟨⟨⟨Z190,Z3519,Z190,Z190⟩,⟨Z978,Z4162,Z978,Z978⟩,Z1721,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z450,Z3922,Z450,Z450⟩,(R u7 Z1129 7),(R Z1875 u5 5),Z2767⟩,⟨⟨Z590,Z3996,Z590,Z590⟩,(R (R Z1374 u89 89) u123 123),Z2045,Z2886⟩,⟨⟨Z778,Z4072,Z778,Z778⟩,(R u32 Z1493 32),(R (R Z2299 u61 61) u173 173),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3661,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1003,Z1772,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z486,Z3941,Z486,Z486⟩,(R u32 Z1172 32),(R u6 Z1909 6),Z2806⟩,⟨⟨(R Z628 u69 69),Z4014,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1392 32),(R u122 Z2157 122),Z2907⟩,⟨⟨(R u50 Z849 50),(R Z4102 u42 42),(R u50 Z849 50),(R u50 Z849 50)⟩,(R u32 Z1536 32),Z2356,(R Z3313 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3380,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z911,Z4126,Z911,Z911⟩,(R Z1581 u96 96),Z2394⟩,⟨⟨Z315,Z3824,Z315,Z315⟩,(R u6 Z1065 6),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2703⟩,⟨⟨Z526,(R Z3963 u48 48),Z526,Z526⟩,(R u57 Z1234 57),Z1952,Z2833⟩,⟨⟨(R u70 Z677 70),Z4039,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1430,Z2250,(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3470,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z945,(R Z4144 u48 48),Z945,Z945⟩,(R u1 Z1653 1),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u1 Z383 1),Z3908,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1102 70),Z1847,Z2753⟩,⟨⟨Z567,Z3982,Z567,Z567⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z2000 71),Z2853⟩,⟨⟨(R u71 Z720 71),Z4058,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1480 u89 89) u125 125),Z2269,Z3200⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3546,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z983,Z4166,Z983,Z983⟩,(R Z1743 u114 114),Z2594⟩,⟨⟨Z460,Z3928,Z460,Z460⟩,(R u71 Z1142 71),Z1881,Z2777⟩,⟨⟨(R Z602 u5 5),(R Z4000 u48 48),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1378,Z2054,Z2892⟩,⟨⟨(R Z791 u96 96),Z4076,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1499,(R (R (R Z2323 u105 105) u111 111) u125 125),(R (R Z3262 u111 111) u123 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3689,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1025 u5 5),Z1777,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z495,Z3945,Z495,Z495⟩,(R u32 Z1181 32),(R u6 Z1918 6),Z2810⟩,⟨⟨(R u6 Z641 6),Z4018,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1403,(R u122 Z2163 122),Z2911⟩,⟨⟨(R u50 Z860 50),Z4108,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u32 Z1540 32),Z2360,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3323,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z882,(R Z4113 u42 42),Z882,Z882⟩,Z1549,Z2366⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3743,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1037,Z1786,Z2682⟩,⟨⟨Z504,Z3950,Z504,Z504⟩,Z1202,(R u6 Z1925 6),Z2815⟩,⟨⟨(R u6 Z650 6),Z4026,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1411,Z2188,(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3388,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z924,Z4131,Z924,Z924⟩,(R u32 Z1595 32),Z2401⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3896,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1074 6),Z1831,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z535,Z3970,Z535,Z535⟩,Z1277,(R u7 Z1971 7),Z2838⟩,⟨⟨(R u7 Z691 7),Z4045,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1451 u61 61) u157 157),Z2256,Z3158⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3495,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,Z4155,Z952,Z952⟩,(R u65 Z1679 65),(R u57 Z2502 57)⟩,⟨⟨(R u65 Z405 65),Z3915,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1116 7),Z1852,(R u50 Z2759 50)⟩,⟨⟨Z576,Z3987,Z576,Z576⟩,Z1354,Z2017,Z2859⟩,⟨⟨Z739,Z4063,Z739,Z739⟩,(R u32 Z1485 32),Z2278,Z3211⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3613,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z994,Z1749,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z472,Z3933,Z472,Z472⟩,(R u71 Z1152 71),Z1890,Z2788⟩,⟨⟨Z613,Z4007,Z613,Z613⟩,Z1384,(R u57 Z2078 57),Z2900⟩,⟨⟨(R u1 Z804 1),(R Z4082 u48 48),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1517,Z2329,Z3295⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3352,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z897 u114 114),(R Z4118 u42 42),(R Z897 u114 114),(R Z897 u114 114)⟩,Z1571,Z2371⟩,⟨⟨(R u71 Z308 71),Z3754,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1045,Z1798,Z2692⟩,⟨⟨Z513,Z3956,Z513,Z513⟩,(R u57 Z1220 57),(R u70 Z1940 70),Z2820⟩,⟨⟨(R u70 Z664 70),Z4030,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1421,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3417,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z929,Z4136,Z929,Z929⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),Z2480⟩,⟨⟨Z368,Z3901,Z368,Z368⟩,(R u70 Z1089 70),Z1838,Z2736⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3974,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1977 7),Z2843⟩,⟨⟨(R u7 Z700 7),Z4049,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1456,Z2260,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z187,Z3505,Z187,Z187⟩,⟨(R (R Z975 u52 52) u148 148),Z4159,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u50 Z1699 50),(R u50 Z2548 50)⟩,⟨⟨Z433,Z3919,Z433,Z433⟩,(R u7 Z1124 7),Z1866,(R u50 Z2764 50)⟩,⟨⟨Z580,(R Z3993 u42 42),Z580,Z580⟩,(R (R Z1371 u89 89) u123 123),Z2038,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z766,Z4068,Z766,Z766⟩,Z1490,Z2287,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3641,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1000,Z1760,Z2627⟩,⟨⟨Z480,Z3937,Z480,Z480⟩,Z1158,(R Z1901 u69 69),(R Z2801 u114 114)⟩,⟨⟨Z622,Z4011,Z622,Z622⟩,(R u32 Z1388 32),(R Z2086 u42 42),Z2904⟩,⟨⟨(R u65 Z830 65),Z4087,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1533 u96 96),(R (R Z2352 u42 42) u48 48),Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z903,(R Z4122 u42 42),Z903,Z903⟩,Z1576,Z2380⟩,⟨⟨(R u71 Z312 71),Z3818,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1056 u69 69),Z1812,(R Z2697 u114 114)⟩,⟨⟨Z522,Z3960,Z522,Z522⟩,(R u57 Z1229 57),(R u70 Z1949 70),Z2829⟩,⟨⟨(R u70 Z673 70),Z4034,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1427 u96 96),(R (R Z2220 u105 105) u123 123),(R u122 Z3089 122)⟩⟩,⟨⟨⟨Z88,Z3443,Z88,Z88⟩,⟨Z937,(R Z4141 u48 48),Z937,Z937⟩,(R u1 Z1647 1),(R Z2485 u111 111)⟩,⟨⟨(R u1 Z377 1),Z3905,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1097 70),Z1843,(R Z2750 u125 125)⟩,⟨⟨Z563,Z3978,Z563,Z563⟩,Z1322,(R u71 Z1991 71),Z2847⟩,⟨⟨(R u7 Z706 7),Z4054,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1477 u89 89) u125 125),Z2266,(R u122 Z3196 122)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3522,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z979,Z4163,Z979,Z979⟩,Z1724,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z451,(R Z3923 u48 48),Z451,Z451⟩,(R u7 Z1130 7),(R Z1876 u5 5),Z2768⟩,⟨⟨Z596,Z3997,Z596,Z596⟩,Z1375,Z2048,Z2887⟩,⟨⟨(R Z786 u96 96),Z4073,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1494 32),(R (R Z2301 u61 61) u173 173),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3663,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1004,Z1773,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z487,Z3942,Z487,Z487⟩,(R u32 Z1174 32),(R u6 Z1912 6),Z2807⟩,⟨⟨Z633,Z4015,Z633,Z633⟩,(R u32 Z1393 32),(R u122 Z2160 122),Z2908⟩,⟨⟨(R u50 Z854 50),Z4104,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u32 Z1537 32),Z2357,(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3382,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z913,Z4127,Z913,Z913⟩,(R Z1584 u96 96),Z2395⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3825,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1067 6),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2712⟩,⟨⟨Z527,(R Z3964 u48 48),Z527,Z527⟩,(R u57 Z1235 57),Z1958,Z2834⟩,⟨⟨(R u70 Z679 70),(R Z4040 u48 48),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1434,Z2251,(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3472,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z947,(R Z4145 u48 48),Z947,Z947⟩,(R u1 Z1655 1),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u1 Z386 1),Z3909,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1103 70),Z1848,(R u50 Z2754 50)⟩,⟨⟨Z569,Z3983,Z569,Z569⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z2003 71),Z2854⟩,⟨⟨(R u71 Z723 71),Z4059,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1481,Z2273,(R u122 Z3201 122)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3548,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z984,Z4167,Z984,Z984⟩,(R Z1744 u114 114),Z2607⟩,⟨⟨Z463,Z3929,Z463,Z463⟩,(R u71 Z1144 71),Z1883,Z2781⟩,⟨⟨Z607,Z4003,Z607,Z607⟩,Z1379,Z2059,Z2893⟩,⟨⟨Z792,Z4078,Z792,Z792⟩,Z1500,(R (R (R Z2325 u105 105) u111 111) u125 125),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3690,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1027 u5 5),Z1778,Z2678⟩,⟨⟨Z496,Z3946,Z496,Z496⟩,Z1186,(R u6 Z1920 6),Z2811⟩,⟨⟨(R u6 Z642 6),Z4020,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1404,(R Z2165 u105 105),(R u57 Z2926 57)⟩,⟨⟨(R u50 Z863 50),Z4109,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u32 Z1541 32),Z2361,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3325,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z894 u114 114),(R Z4114 u42 42),(R Z894 u114 114),(R Z894 u114 114)⟩,Z1550,Z2367⟩,⟨⟨(R u71 Z301 71),Z3746,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1039,Z1789,Z2683⟩,⟨⟨Z506,Z3951,Z506,Z506⟩,(R Z1210 u96 96),(R Z1926 u166 166),Z2817⟩,⟨⟨(R u6 Z651 6),Z4027,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1415,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u122 (R u121 Z2975 121) 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3390,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z925,(R Z4132 u48 48),Z925,Z925⟩,(R u32 Z1601 32),(R Z2404 u48 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3897,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1076 6),Z1832,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z538,Z3971,Z538,Z538⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1973 7),Z2839⟩,⟨⟨(R u7 Z694 7),Z4046,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1452 u61 61) u157 157),Z2257,Z3178⟩⟩,⟨⟨⟨Z161,Z3498,Z161,Z161⟩,⟨Z953,Z4156,Z953,Z953⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2503 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3916,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1118 7),Z1857,(R u50 Z2760 50)⟩,⟨⟨Z577,Z3988,Z577,Z577⟩,Z1356,Z2023,Z2862⟩,⟨⟨(R u32 Z745 32),Z4065,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1486,Z2280,Z3231⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3632,(R u70 Z271 70),(R u70 Z271 70)⟩,Z995,Z1751,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z473,Z3934,Z473,Z473⟩,(R u71 Z1153 71),Z1892,Z2793⟩,⟨⟨Z616,Z4008,Z616,Z616⟩,Z1385,(R u57 Z2080 57),Z2901⟩,⟨⟨(R u1 Z806 1),Z4084,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1528 u96 96),Z2337,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,(R Z4119 u42 42),Z898,Z898⟩,Z1572,Z2376⟩,⟨⟨(R u71 Z309 71),Z3756,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1048,Z1799,Z2693⟩,⟨⟨Z516,(R Z3957 u42 42),Z516,Z516⟩,(R u57 Z1223 57),(R u70 Z1941 70),Z2821⟩,⟨⟨(R u70 Z667 70),Z4031,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1423 u96 96),(R (R Z2196 u59 59) u171 171),(R u122 (R u121 Z2982 121) 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3425,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z931,Z4137,Z931,Z931⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),(R Z2482 u111 111)⟩,⟨⟨(R u1 Z370 1),Z3902,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1091 70),Z1839,Z2742⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3975,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1978 7),Z2844⟩,⟨⟨(R u7 Z701 7),Z4051,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1457,Z2261,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨Z188,Z3506,Z188,Z188⟩,⟨(R (R Z976 u52 52) u148 148),Z4160,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u50 Z1705 50),(R u50 Z2560 50)⟩,⟨⟨(R Z443 u42 42),Z3920,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u7 Z1126 7),Z1869,(R u50 Z2765 50)⟩,⟨⟨Z586,(R Z3994 u42 42),Z586,Z586⟩,(R (R Z1372 u89 89) u123 123),Z2042,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z769,(R Z4069 u48 48),Z769,Z769⟩,Z1491,Z2289,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3642,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1001,Z1763,Z2630⟩,⟨⟨Z481,Z3938,Z481,Z481⟩,Z1163,(R Z1902 u69 69),(R Z2804 u114 114)⟩,⟨⟨Z625,Z4012,Z625,Z625⟩,Z1390,(R u122 Z2155 122),Z2905⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4088,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1534,(R Z2353 u48 48),Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3376,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z905,Z4123,Z905,Z905⟩,Z1578,Z2381⟩,⟨⟨(R u71 Z313 71),Z3820,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1057,(R (R (R Z1820 u44 44) u52 52) u164 164),(R Z2699 u114 114)⟩,⟨⟨Z524,Z3961,Z524,Z524⟩,(R u57 Z1231 57),(R u70 Z1950 70),Z2830⟩,⟨⟨(R u70 Z674 70),(R Z4037 u42 42),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1428,(R (R Z2221 u111 111) u123 123),(R u122 Z3090 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3445,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z939,(R Z4142 u48 48),Z939,Z939⟩,(R u1 Z1649 1),(R Z2486 u111 111)⟩,⟨⟨(R u1 Z379 1),Z3906,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1099 70),Z1844,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z564,Z3980,Z564,Z564⟩,Z1336,(R u71 Z1994 71),Z2849⟩,⟨⟨(R u71 Z714 71),(R Z4055 u48 48),(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1478 u125 125),Z2267,(R u122 Z3197 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3524,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z981,Z4164,Z981,Z981⟩,Z1730,(R (R (R u50 Z2566 50) u58 58) u178 178)⟩,⟨⟨Z453,(R Z3924 u48 48),Z453,Z453⟩,(R Z1132 u151 151),(R Z1878 u5 5),(R u50 Z2770 50)⟩,⟨⟨Z599,Z3998,Z599,Z599⟩,(R u32 Z1376 32),Z2049,Z2890⟩,⟨⟨(R Z789 u96 96),Z4074,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1496 32),(R (R Z2302 u61 61) u173 173),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3668,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1019,Z1774,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z490,Z3943,Z490,Z490⟩,Z1176,(R u6 Z1914 6),Z2808⟩,⟨⟨(R u6 Z635 6),Z4016,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1394 32),Z2161,Z2909⟩,⟨⟨Z856,(R Z4105 u48 48),Z856,Z856⟩,(R u32 Z1538 32),Z2358,(R Z3315 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3384,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z916,Z4128,Z916,Z916⟩,(R Z1585 u96 96),Z2396⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3854,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1069 6),Z1826,Z2713⟩,⟨⟨Z528,Z3967,Z528,Z528⟩,Z1237,(R u7 Z1965 7),Z2835⟩,⟨⟨Z682,Z4042,Z682,Z682⟩,Z1439,Z2253,Z3095⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3488,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z949,(R Z4146 u48 48),Z949,Z949⟩,(R Z1661 u161 161),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R Z391 u137 137),Z3910,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1105,Z1849,Z2755⟩,⟨⟨Z570,Z3984,Z570,Z570⟩,(R (R Z1346 u59 59) u155 155),(R Z2005 u111 111),Z2855⟩,⟨⟨(R u71 Z726 71),Z4060,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1482 32),Z2274,(R u122 Z3202 122)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3550,(R u6 Z261 6),(R u6 Z261 6)⟩,Z986,(R Z1745 u114 114),Z2610⟩,⟨⟨Z466,Z3930,Z466,Z466⟩,(R u71 Z1146 71),Z1884,Z2782⟩,⟨⟨Z609,Z4004,Z609,Z609⟩,(R u32 Z1380 32),Z2060,Z2894⟩,⟨⟨(R u1 Z795 1),(R Z4079 u42 42),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1512,(R (R Z2326 u111 111) u125 125),Z3291⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3696,(R u7 Z293 7),(R u7 Z293 7)⟩,Z1032,Z1780,Z2679⟩,⟨⟨Z500,Z3947,Z500,Z500⟩,Z1190,(R u6 Z1921 6),Z2812⟩,⟨⟨(R u6 Z644 6),(R Z4021 u42 42),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1405,Z2170,(R u57 Z2927 57)⟩,⟨⟨Z866,Z4110,Z866,Z866⟩,(R u32 Z1543 32),Z2362,Z3319⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
