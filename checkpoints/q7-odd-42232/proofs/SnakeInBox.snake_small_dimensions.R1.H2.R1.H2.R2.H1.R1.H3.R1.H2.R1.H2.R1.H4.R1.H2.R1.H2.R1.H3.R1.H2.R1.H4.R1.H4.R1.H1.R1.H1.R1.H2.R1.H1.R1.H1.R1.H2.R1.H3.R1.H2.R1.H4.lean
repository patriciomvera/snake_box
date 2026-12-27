import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2314786 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 17047027838) (lf 286739) (lf 286739)) (lf 7449468967) (lf 122609976533143) (lf 141304359002361)) (node (node (lf 927837191354318982) (lf 16913465468) (lf 927837191354318982) (lf 927837191354318982)) (lf 8389107757) (lf 69825364418591) (lf 3342661)) (node (lf 837756402579759250) (lf 118211393167559) (lf 13355938164705535475754) (lf 3473779)) (node (lf 127004935774371) (lf 15906611405) (lf 140203773485287) (lf 14630469639))) (node (node (node (lf 565253) (lf 126456320278586) (lf 565253) (lf 565253)) (lf 132503030833321) (lf 1558297154224209946) (lf 3416479)) (node (lf 10134659219) (lf 140200551866543) (lf 1585318752055590944) (lf 3342673)) (node (lf 14832378013) (lf 114912455614601) (lf 7315742797) (lf 3441023)) (node (lf 1044931881915941000) (lf 16040714443) (lf 1657386792661942320) (lf 1376401))) (node (node (node (lf 6198790635083801870468) (lf 119860995244116) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12752183462) (lf 51133398294557) (lf 3211535)) (node (lf 1237015) (lf 6644359235) (lf 195720318058532) (lf 3375457)) (node (lf 14966579355) (lf 58829979639883) (lf 1135039063399416012) (lf 14227767301)) (node (lf 1053937981860438178) (lf 1080978823360118928) (lf 140754200363224) (lf 16107044881))) (node (node (node (lf 253969) (lf 131956025983066) (lf 253969) (lf 253969)) (lf 105015911211163) (lf 1135028616360984732) (lf 3195179)) (node (lf 1269787) (lf 117111478853827) (lf 136904835915945) (lf 3359083)) (node (lf 3422904355) (lf 5436448843) (lf 61030076833871) (lf 17046741118)) (node (lf 15906218155) (lf 186922681532436) (lf 140754468700348) (lf 15704719466)))) (node (node (node (node (lf 1335429) (lf 14362787926) (lf 1335429) (lf 1335429)) (lf 16040468655) (lf 119311441666201) (lf 141304291885304)) (node (lf 663569) (lf 138551150084252) (lf 140202699612319) (lf 3408201)) (node (lf 2214830107) (lf 127008023044291) (lf 13355938164155175485482) (lf 3449251)) (node (lf 100617059360931) (lf 5436465223) (lf 140203773485231) (lf 15704580202))) (node (node (node (lf 1613957) (lf 138550948364346) (lf 1613957) (lf 1613957)) (lf 417827) (lf 14832853147) (lf 3547567)) (node (lf 1237139) (lf 860289795624386718) (lf 876643) (lf 3473749)) (node (lf 1302559) (lf 119310502109321) (lf 7584194605) (lf 57349)) (node (lf 58827831894059) (lf 8781650092566125297862) (lf 141303419363561) (lf 12483436602))) (node (node (node (lf 368657) (lf 16644735060) (lf 368657) (lf 368657)) (lf 104465886920854) (lf 8389369933) (lf 3277077)) (node (lf 118209782161559) (lf 13624713411) (lf 1612345298024710182) (lf 3490145)) (node (lf 8191210140627843104918) (lf 12175328519692063703115) (lf 1135039063399170220) (lf 14630469637)) (node (lf 3020251173) (lf 1794261) (lf 140754200363224) (lf 16912449553))) (node (node (node (lf 647175) (lf 128658296356966) (lf 647175) (lf 647175)) (lf 104466155389082) (lf 8523604059) (lf 3309873)) (node (lf 50031738740763) (lf 954875284410613892) (lf 132506789159081) (lf 3506539)) (node (lf 11476983971) (lf 6241755205) (lf 69826438291535) (lf 1245319)) (node (lf 12684992677) (lf 990910679573102740) (lf 210015244632126) (lf 17046896766)))) (node (node (node (node (lf 1597575) (lf 16107618416) (lf 1597575) (lf 1597575)) (lf 12819226791) (lf 136903762026649) (lf 3162371)) (node (lf 1712273) (lf 8523341883) (lf 1004422578034032798) (lf 3162443)) (node (lf 6241361941) (lf 1646665) (lf 1071986469458493610) (lf 3391869)) (node (lf 6715398561535624495238) (lf 7449731147) (lf 9372026984762366017710) (lf 2031751))) (node (node (node (lf 581639) (lf 119860189937736) (lf 581639) (lf 581639)) (lf 417813) (lf 999920078253801626) (lf 3227913)) (node (lf 5704425491) (lf 516145) (lf 6913024067) (lf 3424599)) (node (lf 2080595991) (lf 7969930299079227113608) (lf 8389500973) (lf 1376261)) (node (lf 102815948431523) (lf 5436448841) (lf 9445818464107210014896) (lf 14228267092))) (node (node (node (lf 1417361) (lf 126458199326806) (lf 1417361) (lf 1417361)) (lf 11584834534455804051498) (lf 139103053766861) (lf 3244315)) (node (lf 7895918115861830975622) (lf 1663171) (lf 130857454854310) (lf 3424613)) (node (lf 88521290514576) (lf 129207314784459) (lf 62129856929871) (lf 15704563818)) (node (lf 7315267629) (lf 1761475) (lf 208915598639164) (lf 1376408))) (node (node (node (lf 1433745) (lf 139653412798566) (lf 1433745) (lf 1433745)) (lf 4094124077) (lf 6376054815) (lf 3391803)) (node (lf 10404369013426501148690) (lf 47834058006599) (lf 1080992019110232232) (lf 3408241)) (node (lf 368677) (lf 13758980293) (lf 140203907735787) (lf 12482723847)) (node (lf 1433647) (lf 188022797295638) (lf 141304358887647) (lf 14228455508)))) (node (node (node (node (lf 873787397950718084) (lf 109963645616186) (lf 873787397950718084) (lf 873787397950718084)) (lf 7583703087) (lf 51133398212635) (lf 3227907)) (node (lf 3422724115) (lf 69823216705567) (lf 6376104017) (lf 3342667)) (node (lf 10537361557) (lf 1477224663142154248) (lf 7584194667) (lf 3506557)) (node (lf 128104447402121) (lf 14027448519) (lf 9372022478413690945710) (lf 17046757502))) (node (node (node (lf 1630343) (lf 16644636744) (lf 1630343) (lf 1630343)) (lf 499749) (lf 8389369947) (lf 3260685)) (node (lf 117108525703317) (lf 1441185969645944864) (lf 195720318304324) (lf 3391835)) (node (lf 12819112095) (lf 8560262142083443753096) (lf 139104127639757) (lf 12482723845)) (node (lf 129204361715875) (lf 101553901283135817486237712) (lf 9445818463007429755056) (lf 14630920282))) (node (node (node (lf 1417373) (lf 138552827412566) (lf 1417373) (lf 1417373)) (lf 11584834533905444192282) (lf 1135028616763703500) (lf 3162407)) (node (lf 7969714099905612644488) (lf 5167980613) (lf 136905372803303) (lf 3408231)) (node (lf 2617548835) (lf 981897982156300482) (lf 62129856897071) (lf 2031749)) (node (lf 90673421238059478307651620) (lf 981902380739608722) (lf 141304224653501) (lf 14228324436))) (node (node (node (lf 1695879) (lf 139653681234026) (lf 1695879) (lf 1695879)) (lf 499741) (lf 69825364451415) (lf 3522881)) (node (lf 120409073885339) (lf 56630687948871) (lf 61030211084331) (lf 3506545)) (node (lf 1368103) (lf 14832771277) (lf 132507192058063) (lf 14227767303)) (node (lf 3154468903) (lf 14564384967) (lf 140754603065566) (lf 15704850538))))) (node (node (node (node (node (lf 548883) (lf 12483739706) (lf 548883) (lf 548883)) (lf 7449600047) (lf 999917878962077846) (lf 141304359002353)) (node (node (lf 139273) (lf 17047683198) (lf 139273) (lf 139273)) (lf 139100906021037) (lf 122610245099727) (lf 3211591)) (node (lf 981871590655615122) (lf 127007486189767) (lf 109411845445267746617638954) (lf 3506547)) (node (lf 100617059377319) (lf 8707854109071898132676) (lf 131407411994831) (lf 14630838362))) (node (node (node (lf 1122437) (lf 128655343566906) (lf 1122437) (lf 1122437)) (lf 797232803100295312) (lf 14967087323) (lf 3449251)) (node (lf 10403094675) (lf 140200551866527) (lf 193520355377184) (lf 3375445)) (node (lf 14832345237) (lf 119310502125705) (lf 7315742765) (lf 3473791)) (node (lf 1400875) (lf 14966972615) (lf 1657386792527724592) (lf 1490961))) (node (node (node (lf 7379382255801213173892) (lf 126458065109076) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12752183446) (lf 6241820749) (lf 3244303)) (node (lf 1252017190627065862) (lf 6644392003) (lf 1892455) (lf 3408225)) (node (lf 12819095703) (lf 58829979607107) (lf 1135039063399415980) (lf 14228168788)) (node (lf 1053944579064430763) (lf 1080978823360086160) (lf 17181909224) (lf 16107315312))) (node (node (node (lf 385041) (lf 16644784218) (lf 385041) (lf 385041)) (lf 104466222637226) (lf 1826911) (lf 3244331)) (node (lf 50029859676187) (lf 117111747322053) (lf 128108608430249) (lf 3391851)) (node (lf 6644129827) (lf 5167996997) (lf 61030076833839) (lf 139271)) (node (lf 11879686309) (lf 1531274456545656852) (lf 139104060407996) (lf 16107372656)))) (node (node (node (node (lf 1597573) (lf 14631223386) (lf 1597573) (lf 1597573)) (lf 11745452199) (lf 136903762043033) (lf 141304291885296)) (node (lf 1187977) (lf 1564735) (lf 140202699579599) (lf 3424585)) (node (lf 1946378261) (lf 127008023109831) (lf 131407546245323) (lf 3187075)) (node (lf 127005338427555) (lf 6376005711) (lf 140203773452495) (lf 16107044871))) (node (node (node (lf 73735) (lf 139650460008506) (lf 73735) (lf 73735)) (lf 417811) (lf 14967070923) (lf 3383707)) (node (lf 1269907) (lf 1144019321196232862) (lf 811075) (lf 3490133)) (node (lf 2214846491) (lf 128106595131529) (lf 68727060930637) (lf 1187973)) (node (lf 58827831861283) (lf 1712209) (lf 141303419347177) (lf 13422362641))) (node (node (node (lf 630801) (lf 138552693194836) (lf 630801) (lf 630801)) (lf 1531963) (lf 8389369885) (lf 3211543)) (node (lf 100615985488019) (lf 1614019) (lf 131407277777063) (lf 3514795)) (node (lf 1318945) (lf 120410416455883) (lf 1957999) (lf 14630821978)) (node (lf 7315234859) (lf 1745091) (lf 2072701) (lf 16912621692))) (node (node (node (lf 385055) (lf 131956831289446) (lf 385055) (lf 385055)) (lf 1548349) (lf 6376087583) (lf 3391797)) (node (lf 50031738707987) (lf 1630279) (lf 136904835670185) (lf 3211631)) (node (lf 93469629776035) (lf 7315497029) (lf 69826438291503) (lf 1376263)) (node (lf 15906218149) (lf 1761367) (lf 210015244501054) (lf 1491112)))) (node (node (node (node (lf 1335443) (lf 2031798) (lf 1335443) (lf 1335443)) (lf 16040452263) (lf 136903761928345) (lf 3187075)) (node (lf 1204243) (lf 8523341871) (lf 1144036915530088606) (lf 3195211)) (node (lf 6241624093) (lf 44535120453701) (lf 129758144315562) (lf 3416479)) (node (lf 8486285992611741450374) (lf 6375989319) (lf 8855513644349823500462) (lf 16912449543))) (node (node (node (lf 1122439) (lf 126457259802696) (lf 1122439) (lf 1122439)) (lf 4094058533) (lf 1810525) (lf 3178765)) (node (lf 5704491029) (lf 516129) (lf 6913024035) (lf 3473751)) (node (lf 4228112411) (lf 8560226109437932765320) (lf 139104396091627) (lf 1376389)) (node (lf 129204227498147) (lf 62127843418185) (lf 8892402629997261095088) (lf 14362001425))) (node (node (node (lf 1679505) (lf 128657222615126) (lf 1679505) (lf 1679505)) (lf 11584834534455804051482) (lf 139103053766813) (lf 3277083)) (node (lf 7896026205551422750854) (lf 1613893) (lf 127558852591782) (lf 3457381)) (node (lf 88521290481808) (lf 129206509461699) (lf 62129856929839) (lf 16107044869)) (node (lf 4094009381) (lf 1761427) (lf 1711436585126035516) (lf 1491096))) (node (node (node (lf 1695889) (lf 131957099724906) (lf 1695889) (lf 1695889)) (lf 8389107771) (lf 8523604047) (lf 3440955)) (node (lf 102815008792731) (lf 56630151028807) (lf 1117024664621220008) (lf 3441009)) (node (lf 95119098552483) (lf 14832738507) (lf 132507192090831) (lf 12483354682)) (node (lf 3288719403) (lf 188022327394326) (lf 141304358887615) (lf 14362673238)))) (node (node (node (node (lf 73733) (lf 116560715481146) (lf 73733) (lf 73733)) (lf 7583703085) (lf 1558297154291458122) (lf 3260675)) (node (lf 1812127763) (lf 105015911309487) (lf 6376005665) (lf 3440973)) (node (lf 12684861595) (lf 1477224663142137864) (lf 68727060930667) (lf 3359103)) (node (lf 792726454291169416) (lf 14966989007) (lf 1974385) (lf 1245201))) (node (node (node (lf 1122313) (lf 138551887888456) (lf 1122313) (lf 1122313)) (lf 303125) (lf 6241869853) (lf 3293453)) (node (lf 702645114753925252) (lf 4765294659) (lf 195720318304292) (lf 3440987)) (node (lf 14966595743) (lf 1663051) (lf 139104127639725) (lf 12483338298)) (node (lf 129205167055019) (lf 114912858317001) (lf 811059) (lf 15435874321))) (node (node (node (lf 1679517) (lf 139652339056726) (lf 1679517) (lf 1679517)) (lf 105016045559979) (lf 995415378645057692) (lf 3211559)) (node (lf 972861642219094152) (lf 5704851525) (lf 132506789404873) (lf 3424615)) (node (lf 2885984291) (lf 1053955576194228418) (lf 69826572574799) (lf 16912449541)) (node (lf 11879686315) (lf 1744981) (lf 141304224522429) (lf 14362542166))) (node (node (node (lf 1433759) (lf 16644964464) (lf 1433759) (lf 1433759)) (lf 1024061) (lf 69825364451407) (lf 3547567)) (node (lf 102815008776339) (lf 98530627489893313900199942) (lf 59930565173291) (lf 3359091)) (node (lf 56628003266595) (lf 15906513101) (lf 132507192058031) (lf 14228185172)) (node (lf 4228243499) (lf 14564384919) (lf 140754603065534) (lf 16107503728))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13423263816) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702695) (lf 136903762043093) (lf 141304358969585)) (node (node (lf 270353) (lf 139654889193596) (lf 270353) (lf 270353)) (lf 139100906021021) (lf 140202699612375) (lf 3342663)) (node (lf 981886983818403986) (lf 127008023060679) (lf 13355938164705535279146) (lf 3539315)) (node (lf 127005338443943) (lf 1695823) (lf 131407411994799) (lf 15435874311))) (node (node (node (lf 1220741) (lf 131953878499386) (lf 1220741) (lf 1220741)) (lf 1080961229026328720) (lf 122610379350171) (lf 3482023)) (node (lf 1220755) (lf 140200551833775) (lf 193520221159456) (lf 3391829)) (node (lf 14832607389) (lf 128106595147913) (lf 8389533805) (lf 3506559)) (node (lf 58827026571307) (lf 16040714439) (lf 132507192107241) (lf 1491089))) (node (node (node (lf 7379454313395251101828) (lf 128657088397396) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12282282134) (lf 8389369941) (lf 3260687)) (node (lf 100615582834835) (lf 11880144576919061954627) (lf 1612349146651181126) (lf 3440993)) (node (lf 14966579351) (lf 12175256455500821782594) (lf 1080994218401956012) (lf 14362001413)) (node (lf 1417261) (lf 1080978823225868432) (lf 17181909208) (lf 2031633))) (node (node (node (lf 647185) (lf 138553095848026) (lf 647185) (lf 647185)) (lf 104466222637210) (lf 6376087639) (lf 3309867)) (node (lf 50031738724379) (lf 918844288368394372) (lf 136905372803273) (lf 3441003)) (node (lf 11208532131) (lf 5436448837) (lf 69826438324303) (lf 1187975)) (node (lf 12685025453) (lf 1531274456545656852) (lf 2089087) (lf 2031768)))) (node (node (node (node (lf 1204359) (lf 15436529766) (lf 1204359) (lf 1204359)) (lf 12819226795) (lf 136903762026697) (lf 141304291852528)) (node (lf 1319057) (lf 4228341807) (lf 140202699579551) (lf 3457353)) (node (lf 4093911069) (lf 7896134315035445444742) (lf 130857723322570) (lf 3219847)) (node (lf 127005875298467) (lf 5302214727) (lf 140203773452463) (lf 16107233392))) (node (node (node (lf 188423) (lf 116561655005256) (lf 188423) (lf 188423)) (lf 3959840803) (lf 14967070875) (lf 3178761)) (node (lf 1220629) (lf 1144019320927797406) (lf 811043) (lf 3359063)) (node (lf 2214846487) (lf 119311039013001) (lf 68727060930605) (lf 1245189)) (node (lf 10994520702001000833058) (lf 5436465225) (lf 132507057856721) (lf 13422960712))) (node (node (node (lf 9887797121271134814212) (lf 139652204838996) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 33539064422427) (lf 68725718556701) (lf 3277079)) (node (lf 118209782145171) (lf 13624729795) (lf 128108608413863) (lf 3375461)) (node (lf 270367) (lf 129206509478091) (lf 62129856929895) (lf 15435874309)) (node (lf 3288703013) (lf 1745043) (lf 208915598770268) (lf 17046683665))) (node (node (node (lf 9961593105864873607174) (lf 16644882534) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 499771) (lf 6376054863) (lf 3424565)) (node (lf 10404224882845128286226) (lf 47833655337027) (lf 1117024664621465800) (lf 3285391)) (node (lf 1351717) (lf 7315628109) (lf 110620845065368920025317422) (lf 1376391)) (node (lf 15906349229) (lf 188022797295686) (lf 1720444884026638398) (lf 12483625018)))) (node (node (node (node (lf 1597587) (lf 16912924796) (lf 1597587) (lf 1597587)) (lf 16040583343) (lf 977398781112287384) (lf 3195139)) (node (lf 1543675923) (lf 8523341855) (lf 1144036915530023070) (lf 3244363)) (node (lf 85837127663781805736280084) (lf 1477224663142154308) (lf 130857655943338) (lf 3441021)) (node (lf 8486322024707362447494) (lf 7449731143) (lf 9372026984762365821102) (lf 16912539772))) (node (node (node (lf 1237127) (lf 128656283091016) (lf 1237127) (lf 1237127)) (lf 4094058517) (lf 6241869909) (lf 3195149)) (node (lf 10182981046450943836164) (lf 4228259873) (lf 7315677253) (lf 3490135)) (node (lf 6375858207) (lf 8560262138234951729288) (lf 132507057873101) (lf 1490949)) (node (lf 129205167038635) (lf 7583965261) (lf 9445818464107209818288) (lf 14362484822))) (node (node (node (lf 1286277) (lf 131955757547606) (lf 1286277) (lf 1286277)) (lf 11584834534455803985946) (lf 139103053717709) (lf 3440925)) (node (lf 119307280507017) (lf 5167947843) (lf 1071984270166769830) (lf 3506533)) (node (lf 88521156264080) (lf 129207314800843) (lf 69826572574823) (lf 16107217008)) (node (lf 7315234853) (lf 1794243) (lf 1711436585126035516) (lf 12483493946))) (node (node (node (lf 1302663) (lf 16644915306) (lf 1302663) (lf 1302663)) (lf 68723570860061) (lf 8523603999) (lf 3522875)) (node (lf 120407194837147) (lf 56630687899719) (lf 1925227) (lf 3457393)) (node (lf 94569074278532) (lf 15906480331) (lf 132507192090799) (lf 13422362631)) (node (lf 3288719399) (lf 1540282755446259734) (lf 141304358756543) (lf 14631108698)))) (node (node (node (node (lf 172037) (lf 117660227125306) (lf 172037) (lf 172037)) (lf 11216124826914795126800) (lf 1558297154291458074) (lf 3326211)) (node (lf 3422740499) (lf 105015911309471) (lf 193520355475536) (lf 3178833)) (node (lf 14832345243) (lf 128106595147973) (lf 62129722712109) (lf 3383707)) (node (lf 1044928033423917192) (lf 13893198023) (lf 1657386792662171728) (lf 1245329))) (node (node (node (lf 1188959098322862084) (lf 139651399532616) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1387141673934684180) (lf 51133398294605) (lf 3326221)) (node (lf 954846693886673028) (lf 5033730115) (lf 195719646969892) (lf 3490139)) (node (lf 10671579287) (lf 58829979623499) (lf 139104396091597) (lf 13422362629)) (node (lf 129205167022243) (lf 132505178579145) (lf 24831082546) (lf 15436226662))) (node (node (node (lf 1679533) (lf 126458467762266) (lf 1679533) (lf 1679533)) (lf 105016045559963) (lf 1135028616763703452) (lf 3227943)) (node (lf 972865490711134344) (lf 5704884293) (lf 132506789404841) (lf 3457383)) (node (lf 2886000675) (lf 1053962173398212802) (lf 69826572574767) (lf 16912523388)) (node (lf 11611234469) (lf 186923151433796) (lf 140754468831452) (lf 14630977626))) (node (node (node (lf 1695903) (lf 138554572243056) (lf 1695903) (lf 1695903)) (lf 8389107757) (lf 69825364451359) (lf 3391811)) (node (lf 120409073901723) (lf 98531217785703672605851654) (lf 59930564976683) (lf 3391859)) (node (lf 1324083581831888902) (lf 14832738501) (lf 140203907735759) (lf 14362001415)) (node (lf 7449468971) (lf 122610110881991) (lf 140754602934462) (lf 2031784))))) (node (node (node (node (node (lf 1204357) (lf 14228570196) (lf 1204357) (lf 1204357)) (lf 12819243183) (lf 136903762043081) (lf 141304224751857)) (node (lf 401425) (lf 103916332482716) (lf 140202699612367) (lf 3375433)) (node (lf 1286173) (lf 127007486173379) (lf 13355929156955920744490) (lf 3252619)) (node (lf 127005875314855) (lf 5436465227) (lf 140203773485263) (lf 15436144742))) (node (node (node (lf 1351813) (lf 16644522042) (lf 1351813) (lf 1351813)) (lf 483379) (lf 14832853195) (lf 3514795)) (node (lf 10403111059) (lf 140200551833759) (lf 843875) (lf 3424597)) (node (lf 8117414157133615939732) (lf 128107668906181) (lf 7584194637) (lf 3539327)) (node (lf 58827831877675) (lf 16040845519) (lf 141303419363565) (lf 12482723857))) (node (node (node (lf 237585) (lf 131955623329876) (lf 237585) (lf 237585)) (lf 104465886920854) (lf 6241820701) (lf 3326223)) (node (lf 100615985504407) (lf 13356277955) (lf 1612349146651181094) (lf 3473761)) (node (lf 14966841503) (lf 12175328513094859710530) (lf 1135037413930401964) (lf 14362386518)) (node (lf 3288703019) (lf 1761493) (lf 16712007896) (lf 2031761))) (node (node (node (lf 385031) (lf 139652607492186) (lf 385031) (lf 385031)) (lf 103366643761306) (lf 6376087631) (lf 3440941)) (node (lf 50029859659795) (lf 954873085387358340) (lf 136905372803241) (lf 3457387)) (node (lf 11476967587) (lf 7315529805) (lf 69826438324271) (lf 1245191)) (node (lf 15906250925) (lf 14564368533) (lf 210015244632158) (lf 16912679036)))) (node (node (node (node (lf 1335431) (lf 15704965226) (lf 1335431) (lf 1335431)) (lf 16040452267) (lf 119311307448473) (lf 141304157634800)) (node (lf 1450129) (lf 4228341791) (lf 1144036915530088654) (lf 3490121)) (node (lf 4093878293) (lf 8486466157489704943750) (lf 130857723322538) (lf 3375485)) (node (lf 127005875364007) (lf 6375989323) (lf 9372026984762366017742) (lf 2031623))) (node (node (node (lf 319495) (lf 117661166649416) (lf 319495) (lf 319495)) (lf 3959840787) (lf 14698504347) (lf 3211529)) (node (lf 46731190509587) (lf 4228358193) (lf 7181492323) (lf 3408215)) (node (lf 4228128799) (lf 8560262142083443769540) (lf 8389501005) (lf 1245317)) (node (lf 10994736874783114616866) (lf 7583965263) (lf 9445818464107210014928) (lf 14227767313))) (node (node (node (lf 1286289) (lf 119861129461846) (lf 1286289) (lf 1286289)) (lf 94902964506261946789871642) (lf 139103053766869) (lf 3195163)) (node (lf 118209782210711) (lf 1630403) (lf 130857454854342) (lf 3391845)) (node (lf 270365) (lf 129206375243971) (lf 69826572574827) (lf 15436128358)) (node (lf 4094042157) (lf 1794263) (lf 208915598770236) (lf 17046839422))) (node (node (node (lf 1302673) (lf 138553901154406) (lf 1302673) (lf 1302673)) (lf 8389107771) (lf 8523604055) (lf 3359035)) (node (lf 10404368998033204142098) (lf 56629748359235) (lf 1117024664621465768) (lf 3375473)) (node (lf 303139) (lf 100344827939109294114947140) (lf 132507192090855) (lf 1491079)) (node (lf 8707709976289488486564) (lf 1540282755446259734) (lf 1720444884026638398) (lf 13423149128)))) (node (node (node (node (lf 1597603) (lf 17047142526) (lf 1597603) (lf 1597603)) (lf 1450033) (lf 1794139) (lf 3219847)) (node (lf 1812111379) (lf 69823216705583) (lf 1144036915261587614) (lf 3260747)) (node (lf 10805813403) (lf 1477220814650114056) (lf 1941613) (lf 3473789)) (node (lf 8486322024707295297670) (lf 7449862223) (lf 9372026984762097385646) (lf 17046683655))) (node (node (node (lf 1368199) (lf 131954818023496) (lf 1368199) (lf 1368199)) (lf 3422855189) (lf 6241869901) (lf 3244301)) (node (lf 117108257235091) (lf 401441) (lf 7315677221) (lf 3359067)) (node (lf 10805829783) (lf 8560262142083443769480) (lf 132507057873069) (lf 1491077)) (node (lf 102816082649251) (lf 7583965257) (lf 9445818464106941382832) (lf 14630469649))) (node (node (node (lf 1417349) (lf 16644751446) (lf 1417349) (lf 1417349)) (lf 11584825526706189451290) (lf 139103053717661) (lf 3490077)) (node (lf 720660063086346376) (lf 5704818755) (lf 130857387475110) (lf 3359079)) (node (lf 1335331) (lf 129207314768067) (lf 62129856897103) (lf 2031621)) (node (lf 7315365933) (lf 1794195) (lf 141304224653533) (lf 13423018056))) (node (node (node (lf 1433735) (lf 138554169589866) (lf 1433735) (lf 1433735)) (lf 499757) (lf 52232909938767) (lf 3350935)) (node (lf 102814874558611) (lf 56630687883331) (lf 61030211084363) (lf 3482023)) (node (lf 94569275629700) (lf 14027432133) (lf 140203907735783) (lf 13422878792)) (node (lf 4228259887) (lf 14967054551) (lf 140203773386943) (lf 15436415078)))) (node (node (node (node (lf 303109) (lf 119859250413626) (lf 303109) (lf 303109)) (lf 132503030849705) (lf 12765570287955624935450) (lf 3350935)) (node (lf 3422773267) (lf 140200551866551) (lf 193520355475488) (lf 3211601)) (node (lf 10805813397) (lf 119311039013063) (lf 8389501035) (lf 3408255)) (node (lf 1044931881915957384) (lf 14966972619) (lf 1657386792662171696) (lf 1376273))) (node (node (node (lf 110512261243017) (lf 117661971955796) (lf 110512261243017) (lf 110512261243017)) (lf 105015642742935) (lf 68725718605909) (lf 3162383)) (node (lf 954848892909928580) (lf 5033746499) (lf 1603340847549022244) (lf 3318163)) (node (lf 12819095707) (lf 58829174300739) (lf 139104396091565) (lf 13422862408)) (node (lf 837765199746654370) (lf 941365585509941392) (lf 141303956185305) (lf 15704662122))) (node (node (node (lf 918828892453732484) (lf 128657491050586) (lf 918828892453732484) (lf 918828892453732484)) (lf 103916399583387) (lf 1135028616763637916) (lf 3162411)) (node (lf 972865490711117960) (lf 97926090784102505085681668) (lf 136904835915977) (lf 3506535)) (node (lf 3422871587) (lf 1679437) (lf 69826438324327) (lf 17046683653)) (node (lf 12684992683) (lf 186923151433748) (lf 140754468831420) (lf 15436284006))) (node (node (node (lf 1695919) (lf 139654083887216) (lf 1695919) (lf 1695919)) (lf 8389107741) (lf 69825364418639) (lf 3178821)) (node (lf 120409073868947) (lf 127007083520195) (lf 13355938164705535475786) (lf 3424627)) (node (lf 100616656707747) (lf 15906480325) (lf 140203907735727) (lf 14362402902)) (node (lf 4228243495) (lf 14967038151) (lf 140203706269886) (lf 16912810108))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1432443c18109a5 0x188c38a48898592 0x1b2446c5cd1117 0x1c34320488f8c82) (w 0x2246002806d0c2a 0x1494449c27b0b9d 0x14ec29c805e912b 0x226636b84c4912f)) (q (w 0x1a7631f870b0d39 0x18ca44dc16d0975 0x227602686110e16 0x1844002489f800a) (w 0x22862a684c68c23 0x18d602686170c69 0xdd402f46418c82 0x228e287851503da))) (q (q (w 0x17a452c285112d 0xf5400c48a788a2 0x5c444e48a987ae 0x18ac44c489d800a) (w 0x22ae31586a29133 0x185400248ad87ba 0x22c645586ac915f 0x12e4459c6250da5)) (q (w 0xa8c24685fe916b 0x22e637b86dc916f 0x15f445dc6030bf1 0xa8c1508080917b) (w 0x23061ba85dc917f 0x1422461c1b704d1 0x18142fc48c58952 0x232610a8080918f)))) (q (q (q (w 0x1c3c370c71d0dc1 0x12a428f84fe9197 0x233e2b78514919b 0x23460c084e109a5) (w 0x234e25485190a01 0x20246ac1bd0a29 0x232246bc58d074a 0x7cc0d648c9874a)) (q (w 0x1854255800491b3 0xdcc46048db8c2e 0x237625384ba9183 0x1b5a46fc2db0979) (w 0x15dc2db48e18e3a 0x11dc17c83ec91c7 0x239618284d288ef 0x1ac4473c7090e41))) (q (q (w 0x1a3e313868e91d3 0x1972337c62b0cdd 0x129c25e465d8e0e 0x23b617984c491d7) (w 0x1c6a477c4390ba1 0x1c4c35248f18e3a 0x1aa247ac68911e7 0xf8447bc6d30dee)) (q (w 0x23ee31386aa91f3 0xf8247ec4690bd5 0x171247fc021003a 0x10142e34901880a) (w 0x241638987109207 0xf92483c5770bf5 0x9bc2e843e5888a 0x18ac377859e9213))))) (q (q (q (q (w 0xe542f3490b8e36 0x149446e490d87da 0x193e386864e921f 0x17a488c4e50b81) (w 0x1c4c367453f8a7e 0x24561db87529227 0x1312335c7130cd5 0x13642e0491785d6)) (q (w 0x22ae455871a9233 0x1aac2e886270e31 0x246e31186c48c4f 0x1b0248ec2110101) (w 0x24862f3891f91e2 0x122c491c58b0bf1 0x249e23785ea924b 0x1342494c29f04c9))) (q (q (w 0x1554263492b830e 0x23fc3a0492d894e 0x24c625384c8925f 0x1554499c4a70989) (w 0x24de44586a6926b 0x189e222862711fd 0x23aa29fc53d0a7d 0x12f2475c021003e)) (q (w 0x17a438d862b0d9a 0x51c10882aa9273 0x24f647886cc9277 0x173249fc5690bcd) (w 0x1c4c36149418a4a 0x23ac3a649438d4a 0x251e36988ea928b 0x94a4a4c3b70945)))) (q (q (q (w 0x187c323494b84e6 0x741f2461f80da 0xbd426243e58042 0x182a4a6c4af0c8f) (w 0x52c06e494f89ce 0x17a4312872292a3 0x1d3447585550da6 0x13644a2495389c2)) (q (w 0x255e47086cc92ab 0x1d0447f88ab124d 0x246c24e48ab8822 0x1ab248dc3b70d4e) (w 0x22c41f649598e3a 0x1aa4312894692b7 0x1c24358494791fe 0x257e47483ec92bb))) (q (q (w 0xbd44b0c46f124e 0x24564aa891492c7 0x24ba4aac571118d 0x245418d492f8822) (w 0x188431286890da6 0x251248ac6a50d52 0x102c2e3494589be 0x1c3a4b3c72d12cb)) (q (w 0x9ec313496991e2 0x11bc15984a28c4f 0x1d4c3af83b71156 0x189c3ad86070c02) (w 0x1cf435286210d86 0x1044209892f0e82 0x1cb44b387450b8e 0x168415889528c4f)))))) (q (q (q (q (q (w 0x18043af8555076e 0x1bc438a88950eb6 0x1b3c36886210c46 0x1d3439e875311d6) (w 0x1cc427084eb09ce 0x23fa158c7570c4e 0x104c3a0873d122a 0x1714010801b0822)) (q (w 0x912313c5c30e5a 0x189a455c4c902f2 0x12f2158c7570562 0x189e35486250da6) (w 0x133a48ac18d0489 0x1bdc346492f8af2 0x254e0bf82448d1b 0x229a4b3c303099d))) (q (q (w 0x151c2dc48a788a6 0x25ae02880530122 0xba24b6c57b0b6d 0xc2c497437d86fa) (w 0x25be4608358925f 0x25c62bd818b09a1 0x14fa4b9c187033d 0x25d62f085df08ae)) (q (w 0x25de164837105d1 0x227a348c70b0d21 0x3940758343067a 0x69c0d5841d0836) (w 0x25e647b83dc8357 0x1eb24bdc2db0972 0x2234368497d8666 0x260616d897f8972)))) (q (q (q (w 0x1f0a4c1c27b0ba1 0x147c2e649858b72 0x262617a83ec930f 0x224a308c6130c21) (w 0x12e2309c6210e22 0xb6c25c48f991f2 0x2636209879c9317 0x238a319c6330099)) (q (w 0x238e048808f0c06 0x23c04584e90341 0x2646208879c931f 0xb6c3d889938f8e) (w 0x12a425c898f0f5a 0x263e367816d0f7e 0x145c2dc84e70f8d 0x263e048808f131e))) (q (q (w 0x22c0d085bf0f8d 0x263e0b6898f011e 0x23c04584eb0341 0x167444c86ee932b) (w 0x1ed444cc2f5076e 0x1eb416d87b1080a 0x5b425c87c7132a 0x113c24849958d9e)) (q (w 0x14642a68994932f 0x1efc254898f0f86 0x238c2a385b2931f 0x23c02980510aee) (w 0x190403648e38122 0x22ba4cac14f0c83 0x185230bc61705ae 0x146425c46158e1a))))) (q (q (q (q (w 0x6824ccc4a9115f 0x263c3de87c709c2 0x263e0b6808f0116 0x17724cdc5dd0f95) (w 0x147c2e7499d8c02 0x145c28c8984933f 0x1e824c2c091011e 0xb7425c498f931e)) (q (w 0x17324d0c4a90a42 0x269628f89a3888a 0x131a4d3c2d90971 0xbd426449a98abe) (w 0x23c04581a09357 0x26be1db85a2935b 0x1b424d8c3b70b39 0x22843de488b9116))) (q (q (w 0x5e427384e10f86 0x23c045819b0342 0x26d6445899e9367 0x1b643e389b30f41) (w 0x12a40b6898f0c42 0x11bc2f3498f8f7e 0x13124dbc54f1367 0x26ee17a89b98abe)) (q (w 0x1c6c31586cd0975 0x18a63148678937b 0x177a33cc6030bb9 0xa4447e49bf8c06) (w 0x270625484ba91fb 0x26f62a789bd0bcd 0x135a4e1c18d09a5 0x26ec3de49c5831a)))) (q (q (q (w 0x181c3e549bb89b2 0x17e24c2c51f130a 0x131423189c78a96 0x12a435686d707da) (w 0x272617a86050f7e 0x16fc26c85990b69 0x1cc0388517130a 0x272e3df8091011e)) (q (w 0x26f24e6c9910f61 0xcca4dec4a90a32 0xf5c08049cf85d6 0x274e2a785e693a3) (w 0x2756047808b12e5 0xb6c4ebc98d0f59 0x189435489d987ba 0x12724edc4330da6))) (q (q (w 0x277e1db89dd88ca 0x103422787ad0f72 0x188436189db0f62 0x177421987c30d9e) (w 0x16fc02880530a8a 0x276e16d83dc8d9f 0x13643d689c90f79 0x1b3431586cf09ca)) (q (w 0x1eb446f89cc8d9f 0x12ec28c87c309ca 0x263c3df84a90d9e 0x273622283dc8d9f) (w 0x1aa44c887b105b6 0x147c25d86d30c4a 0x12a44c786cf0f96 0x268c3d846258f7e))))))) (q (q (q (q (q (q (w 0x18943d6840d0da7 0x12ec36886230e2a 0x12a436787cb0a3e 0x26ea312c98f0f7e) (w 0x272c3d684bb12ae 0x11bc4de87c309ca 0x1efc25486250f9e 0x152c2d94625931e)) (q (w 0x14430385e70a8e 0x151e048808f00a6 0x151c2db854b1365 0x12ec366862b0e36) (w 0x11bc4de87c3130a 0x263c2548091011e 0x151e3e787bf0c4a 0x1b3e28c89850f85))) (q (q (w 0x103419982cb05d1 0x131417582f50f5a 0x238c2db87bd0a96 0x22c029872b0c0a) (w 0x1b5c2a38091011e 0x1b3c25d86cd0c56 0x1efc254898f0c4a 0x15c429985b48d9f)) (q (w 0x2fa4c2c091011e 0x26ee027872b014a 0x116a4dec3370f59 0x108e029804f0846) (w 0x1ab431586c1093d 0x256e4ad83de8d5b 0x22c61f688b107b9 0x1bf24e5c2f505b6)))) (q (q (q (w 0x16f24f0c6af0e26 0x94a37dc62b0df6 0x32406e49e384da 0x1666299859893cb) (w 0x279e16d89790981 0x1c844f4c7090db5 0x27b61db849c93d7 0x1a8a4f7c4070b8d)) (q (w 0x145c25c49f191c2 0x27d627587a093e7 0x1b6c31187210bcd 0x1b6e2aa85e68c47) (w 0x23c2db85d70b65 0x9943d449f78122 0x16e430387c693f3 0x27ee2998091011e))) (q (q (w 0x10724fec4e70f41 0x180448049ff81c2 0x153425784c49403 0x108c50087c69407) (w 0x13c029848508be 0x1bc22784949403 0x2792502c42300e6 0x1b0a4f2c08d0116)) (q (w 0x127c2e88a07920a 0x125421282649413 0x17ac14582910f52 0x1744387862b0e36) (w 0x144027828904f6 0x118c219807300de 0x28163e78a050f96 0x18242da4a019402))))) (q (q (q (q (w 0x282e4b485e68c13 0x260a506c9690ba1 0x18ae38d862b0e1e 0x1bba507c5250f85) (w 0x284e38d8a118e3a 0x15542f38a158b3a 0x23843874a17876e 0x1cc03789969433)) (q (w 0x17324cbca010846 0x16d2500c6210e22 0x1b0250dc7bf0ae2 0x23c4b54a1d92b2) (w 0x27f44c885c092d7 0x1f1a50fc4230f8e 0x287e5028a1f0c0a 0x2886029804f08bd))) (q (q (w 0x1eb420689f50b8d 0x1884361849d076e 0x118c21989090e22 0x1f1c2118a1f0f86) (w 0x117a211c9970f96 0x108c3d48929084a 0x14c028804f0512 0x108e3d28a05132e)) (q (w 0x1402212c5250971 0xcc43d6445f9196 0x1c4628d85cc8c43 0x13123d4c6cb0d91) (w 0x1acc465c6f70dba 0x281617a899787da 0x13c029899308b5 0x190e321806c9327)))) (q (q (q (w 0xf66009801707b1 0xbd450fc95f0bcd 0xbd44994a238aaa 0x289e14885e8944b) (w 0x28a617a83b70629 0xfb237ac6f70de9 0xa444fc4a2b85d6 0x60426849f98516)) (q (w 0x1e72517c4e1145b 0x1e8206cc0c101b2 0x28ce2e38a3189c2 0x1ef42aa86231269) (w 0xcda519c2eb1466 0x2440458a3593ea 0x249c07089f8946f 0x1b2c35c8725083a))) (q (q (w 0x127436186c90e26 0x28cc51b87ad076e 0x264c21983c70f6a 0x11a430387c30bb6) (w 0x28843dc86010f9e 0x179c47386fe8d93 0x129c2aa88e78b7a 0x27dc2cc85b893f3)) (q (w 0x244047807100e6 0x1b244c985c48b33 0x16d429987be8b73 0x244047854b0abe) (w 0xce4170830e8d93 0x22c3b28073066e 0x22e435949938122 0x180c2bb85f893ef)))))) (q (q (q (q (q (w 0x116c2dc87c69443 0xc522dcc04f00a6 0x262a519c3b705b6 0x17e24c5c4a70a4a) (w 0x43424f4a378b02 0x1a2e384868a821b 0x1e72465c8cb0e45 0x28e63da87a513ca)) (q (w 0x1e7251dc6010b89 0x1ed43e38a390816 0x104c4f387ac9473 0x1efc4c785190f3a) (w 0x113c3d884330f86 0x1c942f3498f8b72 0x151a4f3c6b50d96 0x28e4312898f11c6))) (q (q (w 0x189638486d08a8f 0x13c029899108c1 0xbac4de45478a8e 0x1ac436083ed13da) (w 0x1c8438d87090e3a 0x1f0c2a7846f0bce 0x170430086070f9e 0x28e4048808b0866)) (q (w 0x151e2a385c68da3 0x151a471c8f70971 0x11bc4f645479462 0x28da47bc7c30f9e) (w 0x1b0c47b898f8c02 0xb6c1ee86a50e26 0x108c219844f0f62 0x13642a38a390b72)))) (q (q (q (w 0x1bc24c8c4df0f5a 0x28c62ce89bd9402 0x16e402783c908c1 0x26464c88a3d80a6) (w 0x22361ee888d0d4d 0x1c243534a3f85b6 0x28fe2928a3e8d4f 0x25f2520c40d0b8d)) (q (w 0x1b041f689ed05d6 0x1c6c384871d0d62 0x1ac6048808b0e42 0xa2c4bec18d0481) (w 0x1ac42f587a51487 0x1f3c23789fb0f86 0xba451c89910866 0x22a4227805307aa))) (q (q (w 0x16e451e872b0eca 0x108c51e898f0a8e 0x17e43e745478a8e 0x1882358c54b0aaa) (w 0x24404582eb05ea 0xb6c45689c88c43 0x10cc36884e50f5a 0x1ec451c85470f7a)) (q (w 0x1efc2dc8a3d089e 0x13944e587ac8da3 0x10cc3e7859908de 0x181c51c85470f7a) (w 0x16e451e844f0f62 0x261436786d08b33 0x28f451c86070b32 0x1b3e30085f88b33))))) (q (q (q (q (w 0x1b044c688f70f59 0x15542f3871b0e3a 0x16643e7846f0f86 0x28e42a387bd0866) (w 0x131417a89d68da3 0x1ef43588a39094e 0x1b4430084230a8e 0x1b462cc87c3147a)) (q (w 0x1b6438986a513b1 0x10cc22787b10da2 0xf72368ca3d0b72 0x1c6e16d831511ea) (w 0x28d2454c3b705ea 0x272c3d6899705d6 0x244045846f0aaa 0xf5417448ad894e))) (q (q (w 0xfcc05680d891eb 0x1bdc35286b307be 0x131436c86dd0e26 0x180435888f50c42) (w 0x1cac02988ad0f9e 0x129c3d8808d0116 0x28f422784230866 0x1ef43688a390b72)) (q (w 0x3662cc87c30a8e 0xf72211c29f0491 0xa2c2ff45478c4e 0x1914376864c8b33) (w 0xfb22dcc06d0186 0x12e2313c5bd13c2 0x20c2352c4c512ae 0xd6a358c863081a)))) (q (q (q (w 0x22d438042c98592 0x18fe385863e8da3 0x1b7625384a910d1 0x22b621882d106b5) (w 0x17f245ac7910101 0x23de15388f5891a 0x26163b988030102 0x23d604088bf11e9)) (q (w 0xd401b84230edd 0x170a4c2c98511ea 0xfac51c498f8b4a 0xefc1bc85dc9323) (w 0x1b442de43798b5a 0x1fc4368c2db0b5b 0x200a4e4c6dd0fde 0x27664e489d7844e))) (q (q (w 0x16d428b8533078e 0x2024f0c2a9040e 0x278415289fb8eda 0x136427284e706f2) (w 0x17ec2fc848b091a 0x18142e186051322 0x2616113898486f3 0x18144f0c4e70b85)) (q (w 0xde44c78678946b 0x494143498f8c0a 0xf1c22d4a39931e 0x263c0928a3900ba) (w 0x101c488498f879e 0x206c4ed88189223 0x276615289d89473 0x122c24683c713f6)))))))) (q (q (q (q (q (q (q (w 0x139c2d285f90bf6 0x145c4c889190b82 0x24444c789bf0a66 0x1b443bd49fb8c0a) (w 0x26140408a3d8eee 0x2916246848b0dba 0x27662bf89d90bf5 0x291445e89851391)) (q (w 0x13642e149c993b2 0x145c4c889c913b3 0x24444c789bf0a66 0x27264fd84050c0a) (w 0x22f251ec6dd1479 0x27844e44a458916 0x28f447a49c98c0a 0xa842fd4a3d930a))) (q (q (w 0x272451e8a478afe 0x291430289111322 0x16f436587029393 0x1aae16d83dd0d56) (w 0x261447a87770ef6 0x26fc219898f148e 0x26444e485170bba 0x1b7452286051222)) (q (w 0x291c3b688f49223 0x10142e089fb09ce 0x291430289911222 0x1444008896e91eb) (w 0x17ec1bc825b117e 0x18142998571137e 0x24721bcca451322 0xff426a88bf806e)))) (q (q (q (w 0x246426c85fb091a 0x264430285771442 0xde447a43fd948a 0x12721bcc3cf07fa) (w 0x1bf42de43fd8626 0x23d6253897a8dfb 0x208a1dfc37b077d 0x146c2ce491184de)) (q (w 0x170248ec3b70a9a 0x17d449d496f8c0a 0x24ee2018243048a 0x47c0a881390485) (w 0xc9449d85c4930b 0x24ee064898501ba 0x261602d805d050d 0x263e22b845500bd))) (q (q (w 0xc341cc83a50b65 0x112c08685d09393 0x1512086c7150d8a 0x9224fdc05b00b2) (w 0x61c1204a3d831a 0x150402e8542948b 0x98c08d88a28a83 0x2414378454384d2)) (q (w 0x131a451c59f0b9e 0x284436b4a49894e 0x228a508c59d0daf 0x5e40cd48a38a4a) (w 0x6f41314a4b842e 0xee434e806c949b 0x293e2af85e68d3b 0x101c2e44a5188d2))))) (q (q (q (q (w 0x16042ff4a5389d6 0x295e4b485ce94ab 0x37252cc4390b99 0x98a52dc03f0826) (w 0xfc06b4a5d82d2 0x29860b3817494bf 0x298e0518119017d 0x13ac532c4130b91)) (q (w 0x29a628c884494cf 0x18bc30ac6150009 0x29b648286ae94d7 0x28561db8a151365) (w 0x173a537c4391081 0x11e41f64a718a36 0x13435f863a94e7 0x1afe23185fc8c77))) (q (q (w 0x1b253ac34d0a19 0x6d4131463f8c7e 0x14d429b805e94ef 0x29e60a082648a6b) (w 0x1b8a08ec11d04c9 0x1c2433646e38e26 0x29ee01f80de8cdb 0x128a373c6f70dcd)) (q (w 0x160c28646f7923e 0xc4c2ce4a7d86aa 0x2a061aa851294ff 0x1184541c05d0511) (w 0xa44bb4a85824a 0xb261b882c892ef 0x5d21b8c02514c5 0xa41724175804e)))) (q (q (q (w 0xba601482e885cb 0x65a0c9c0370325 0x2340a84197806e 0x5de013817682a3) (w 0x34a112c08f0449 0xdc0c840d3806a 0x65601b81948323 0x2322068c03501a1)) (q (w 0x71c46c48c98072 0x10e019804291b3 0x1020aac08d02a9 0x2340a940418066) (w 0x88e047822282a7 0x2f205fc025017d 0x9405d40bd804a 0xf0604883c08177))) (q (q (w 0x1121e2c0910789 0xa417340458066 0xc3601c830c85cf 0xf0a187c039061d) (w 0xa41be43c38122 0xdf627089d48053 0xefa4eac40b13c9 0x77453043bf8122)) (q (w 0xee604483b893cb 0xb7a01ec01b0079 0xc417e42df8042 0xbee01882fa85fb) (w 0x30a0bec02f02f9 0x7405a40c3805a 0x876043821c816b 0x253246bc03911ad)))))) (q (q (q (q (q (w 0xe44e4494d8a9a 0x1a9625386a49393 0x1230cc6190009 0x1874002461b8c36) (w 0x187631c804c800b 0x13231bc6370099 0x1914036404d8c7a 0x18e632a811480db)) (q (w 0x76208ac6570229 0x19f416241d98cce 0xdbe34d836e858b 0x16f231ec7010b79) (w 0x1c0c2de46458dfe 0x16f638285bc8cab 0x1af232bc6cb0d69 0x1b2c08a46678d96))) (q (q (w 0x19d633d8674822b 0x19c233dc71d0d6d 0x1c4c35c46718e26 0xb1638982c48cfb) (w 0x191234dc7130df9 0x1c2c32c46458e12 0x197e385865e8cb3 0x1a4a330c70d0cc1)) (q (w 0x1c1c31846938e1a 0x186638386188c63 0x186a34bc6ed0d2d 0x1bb430e461b8dda) (w 0x1b6376806c8c3b 0x132002c6770009 0xd400c404d8cee 0x1e603c8018806b)))) (q (q (q (w 0x62019c0330031 0xe400c4037806e 0x1d603a80188073 0x6203bc0770031) (w 0x1e0c00c46778eca 0x1ade3b980188d6b 0x6235cc76d0031 0x1da400c46bd8f0e)) (q (w 0x1bb63bb80188d97 0x6237ec7890031 0x1e4400c46ff8f32 0x1c0e3ca80188e03) (w 0x62382c76f0031 0x1dfc00c47078ef6 0x663c680188e13 0x202006c00d0101))) (q (q (w 0x44040400f801e 0x20c015803c8023 0x10e0118042807b 0x112020c0230081) (w 0x9c4f240458046 0xce01180328103 0x1ad2041c72b0ced 0x1cec35b46778e96)) (q (w 0x1ade39986b88d6b 0x1b2a35cc74f0d79 0x1cfc37646bd8e5e 0x1bb63a886fc8d97) (w 0x1c0237ec7610dfd 0x1d7438146ff8eb2 0x1c0e39b87048e03 0x1c22382c7430e0d))))) (q (q (q (q (w 0x1d5400c47078e8e 0x14340f085148033 0x1c2e26f85c68e13 0x1c3628687090a91) (w 0x1c4e01c803709ad 0x90a38ec05b0201 0x22c022472b819a 0x16a42d5850c808b)) (q (w 0x1e403a84968e77 0x124c03e848e8e87 0x124e03d8496891f 0x1d2e292851f10e5) (w 0x12e23a7c4a90971 0x21e23a8c6dd0a3e 0x153427f47558e9e 0x1d9628f88788ebb))) (q (q (w 0xa442f547558eaa 0x217a3b6c8030ed3 0x12bc4d4476f8872 0x1f7c48e87d68ee7) (w 0x136c26747778fc6 0x145438481be8ef7 0x143a3bfc07f073e 0x135a3c1c1bd0a6a)) (q (w 0x84c0b547878316 0x147c4074789841e 0xed41d786408f1b 0x150e0de85428f23) (w 0x1e561cd83a3066d 0x219a3ccc43910c5 0x213a4d4c85b08ca 0x26a44f2c46908de)))) (q (q (q (w 0x298647887689353 0x20fa531c64f111d 0x2142543c84108ca 0x186434a4a89894e) (w 0x129c4214a8b868e 0x2a3e16e83dc951b 0x143424a918886 0xe3454ac2fd1527)) (q (w 0x2c454a4a978062 0xc41ee83df05b6 0x2a5625684ab094e 0x1c7a54cc5170bb9) (w 0x1c7c3b44a9b8d36 0x2a7e26f85c2953b 0x129c16d87f70fde 0x2a74479869b07ba))) (q (q (w 0x26a43fa8801086a 0x2a5a550c7f1044e 0xbf2551c4a7095a 0x28e41ee831105ae) (w 0x2a9640d881f086a 0x4b404d810901d9 0xb742aa83b88213 0x28e41ee8aa50622)) (q (w 0x42420e86bb0d4e 0x1b434286a10ca6 0xe2409682030c3e 0x127424f85eb0bce) (w 0x1b0c38f83ed07e2 0x10d43d387710d5e 0x1942084c81b103e 0x3b411486518c32))))))) (q (q (q (q (q (q (w 0xfc455181310d36 0x298c0764aa587da 0x127c09783910406 0x1c9436085eb0bce) (w 0x2c4552865712b2 0x106c18882d70166 0x28e41ee83df083a 0x10d408488f30cfa)) (q (w 0x1dc43d3881f103a 0x2a8440d882b0e72 0x4be3fe85fd1352 0x10d420d838d1529) (w 0x191433e88ff07da 0x1c8438f86a712ba 0x17ac4004a63844e 0x26a43f987f514c6))) (q (q (w 0x2c45524a638fe2 0x106c18882d70166 0x28e41ee83df083a 0x1c84479867d12ba) (w 0x207421a85eb0212 0x20ac39c8771103e 0x1a6a084c9a91036 0x298c0844a39844e)) (q (w 0x298e20985c48213 0xf7416d87d10fde 0x1fdc2c087f89543 0x2a82553c4a70952) (w 0x1b3c553865511f6 0x1fd421a82270ffe 0x19da550c7fd0fe2 0x1ee4008800d001e)))) (q (q (q (w 0x42455087ec8cef 0x128a084c12f0516 0x1702097c089010a 0xedc18c47b989be) (w 0x2a9e32580c29543 0x1f44554c4110b89 0x2ab6075889e9557 0xa5e14c82970c81)) (q (w 0x424555caab0ff9 0xc32084c48f0496 0x1c7c2f34aaf874a 0x12bc2af88e69563) (w 0x2ace50e89ec91cf 0x27b255ac12508b5 0x94255bc5551242 0x2ae633986bb0356))) (q (q (w 0xf7255dc7a90939 0x1a443194abd9286 0x21cc1db8834957f 0x2b0e06482429583) (w 0x10dc1d8c3b10939 0x2b1e1d5849c958b 0x1eee3dd87850c81 0x1f44564c40b0b89)) (q (w 0x276a566c7fd1597 0x110c1d84acf886a 0x223c04d861495a3 0x111c221863495a7) (w 0x426566810895ab 0x133a566c6750e4d 0x10f45474ad78ade 0x3ac1c38a8a887b))))) (q (q (q (q (w 0x107420d849d05ba 0xf7425584ad0952 0x1a9c322867d0f52 0x10d4390871f0e4a) (w 0x2a3e44b85de9517 0x2b6608483c90fe1 0x167256dc5210a01 0xda56ec527076a)) (q (w 0x2a9a56fc011001a 0xf7c1f88ad50136 0x1f442e2840b0fe6 0x8ec11c829104a6) (w 0x1a9c398879f044e 0x1c7c338872112ba 0x2b443f742398bce 0x171432984130c3a))) (q (q (w 0x8f43e8809701de 0x89c148826d04a6 0x1c8433687310f3e 0x1c943d4871f0ce2) (w 0x8e62f384170472 0x2b86223814f093d 0x179c39287a90472 0x1fe429987fa8473)) (q (w 0x145c0e381a70b3e 0x2b8c148825095c7 0x71413888a70bba 0x1ccc3d082270472) (w 0x1c8c37a871f0ce2 0xfc43f942398bce 0x1f4409885c50816 0x9c6113826d04a6)))) (q (q (q (w 0x1c7c33882390532 0x8e62f3872112ba 0x58c1ca82c115a5 0x1fcc32283ed07e2) (w 0x1f4413885c50816 0x19c4129825103fa 0x17ac390871f12ba 0x89c11c829104da)) (q (w 0x8e63b587310f3e 0x8e42378acb0fe5 0x9c620987b88473 0x130214cc4a910a5) (w 0x1a9c4ed439585b6 0x1e744ea87b48f73 0x12a443a49d58f4a 0x200411c87fc95a7))) (q (q (w 0x6fa084cad90212 0x11bc36d423982d2 0x42608487fe95b3 0x236a571c46f07e1) (w 0xb6c18b48db895a 0x11fc4af893e95cb 0x243623f890c95cf 0xf7a574c8b90c79)) (q (w 0x2cc1ef4aeb8162 0x1b432980ef15db 0x105c575879f0ed6 0x7f412987150d4e) (w 0x9cc113866f04a2 0x17ac23984750bd2 0x1114484870f11e2 0x19be40081090522)))))) (q (q (q (q (q (w 0x6ba577c09b07e1 0xf1c42b44fb89f6 0xeb42514af188de 0x2bce2af886c875b) (w 0x173a04ac09507e1 0xf1c3f94af59116 0xec257cc46f15ef 0x3c37f43b18892)) (q (w 0x19bc55587f095f7 0x4c404d80ee8cdf 0x1343b180049557 0x17aa002c3470d32) (w 0x10e4234890912d2 0x2bf63fa82910ec7 0x422537c44514dd 0x426400866f15fa))) (q (q (w 0x173a337c4451211 0xf418c4afd8a62 0x2c0656a888e95ff 0xc40158aa10ee9) (w 0x2c0e0c482409543 0x2c1621d80e50839 0x167a583c44715d9 0x129c3224b098a52)) (q (w 0x128c06089509617 0x104c385495187e2 0x1a0e34182fa8e17 0x1a6a586c0c107e1) (w 0x2c3e38587f7094e 0x1fbc1db895115ed 0x1f442088b0f008a 0x1c7c392895d0f52)))) (q (q (q (w 0x1fec11385eb0e42 0x1ff43ff82910c0e 0xf243fa41098212 0x42657c810892a3) (w 0x4c40b18615154d 0x2bbc1f886450582 0x2a9e4ae822707da 0x36c06e811f02a1)) (q (w 0x2be61e787f295ef 0x1c843b58731154e 0x1c7c338825104a6 0xa442f5822704da) (w 0x2a9c54587f4954f 0x1dac39882270bd6 0x2be43fa4a8b8522 0x2a2c234846f154f))) (q (q (w 0x2a82084c1090fe2 0x2a2e1fa86b30d1a 0x1e42550c9590d0d 0x10e448447918112) (w 0x2424503849c95f3 0x24fa588c439161f 0xbce2b482f31196 0x232e1e383c91351)) (q (w 0x24fe43083cf10a9 0x2542589c3b70fdd 0x254608482910ec6 0xa443b18927154d) (w 0x1114484870f11e2 0x42608489510fe2 0x21c227dc16309f5 0xbb41f64763894e))))) (q (q (q (q (w 0x2a86550831492a3 0xc52553c6310c6d 0x4244004b1585ea 0x2c6650385cc962f) (w 0x171a58dc52d0b9d 0x1343504b1d89b2 0x2c7e257869a8d43 0xfca590c54f0bd1)) (q (w 0x1bea591c031005a 0xb6c4cc4b258952 0x22404385a0964f 0x2cae37a859c9653) (w 0x2664596c93d13a5 0x2cc64ae8988965f 0x2cce166839d0619 0x106a59ac1ed050d))) (q (q (w 0xfca59bc70f0cf6 0x2cac38b4b3992ba 0x156c1788a1e9657 0x2cee2b784d0943f) (w 0x2cf600780110069 0xcd2450c4af1141 0x61c0ce4b3f807e 0xe4c09a888e9683)) (q (w 0x122c2c585fe9687 0x24b436b859e968b 0x155429281ff03ee 0x44c0e7863483ef) (w 0x17342e781f71686 0x22cc47887170bd2 0xecc18984b90d9a 0x129c292859d0b3e)))) (q (q (q (w 0x2d0a0e7c0310aaa 0xb6408981f70c6a 0x17342e785e903a6 0x23c446e84b911d6) (w 0x1bc43778625120a 0x155425385250de6 0xabc2e743138062 0x22cc47887170bd2)) (q (w 0x167c0e788eb0d9a 0x73e2aa85250626 0x1ecc23483cf0f6d 0x12e20e7c2f5039e) (w 0x1c8c31286f514fe 0x14940e785e70e42 0x1c7a0e7c555094e 0x184e29283138c26))) (q (q (w 0xe4c15d846f05f5 0x1c5c24c85cc8daf 0x1a1436b84b91166 0x1494594859d0c3e) (w 0x17a40fb8135094e 0x179c1c981cf0062 0x191209ac5550c26 0x241446e85cf0466)) (q (w 0x4d437986f10c4a 0x167a09ac4a70a4a 0x241437985cf055e 0x4d426286d913d2) (w 0x129c2aa86130bd2 0x8a434d41358a4a 0xa0457e41cf895a 0x8ce0b7889c83ef))))))))) (q (q (q (q (q (q (q (q (w 0xa0625682290c89 0x98a157c36305bd 0x244c3784613853e 0x7e40ae81ac8daf) (w 0x9940ef826883f3 0x29fe163830e913b 0x263c02f837f0bb9 0x22421bfc283050a)) (q (w 0xce257ec2f705f2 0x27dc2644b4389ca 0x27025a4c3f3168f 0x9f42ea49c182e2) (w 0x11bc3b64b4b8a62 0x2d360a880d68edb 0x265a5a7c13b02a1 0x52c24f4b51895e))) (q (q (w 0x2d5637d870e96a7 0x227a5abc5250031 0x171a5acc2dd05ae 0x2d762098b5b89d6) (w 0x91a5afc4df0619 0x1a6c35783f10182 0x2d8e2c085fa96c3 0x542559cab31311)) (q (w 0x4de06f80db026e 0x227a5b2c1350d71 0x260a5b3c4ab095a 0x2d9400c4b69888a) (w 0x684102822496cb 0x15c0118027033a 0x12ac2568610840b 0x3040a580d696d7)))) (q (q (q (w 0x1a6c25a83dc96db 0x12d648285cd11e6 0x173a5b7c1bb0a1d 0x11fc50f4b7184e6) (w 0x2dce15e8344943f 0x2dd617a84a70c4d 0x107414580e104c9 0x18fa5bbc4690bd6)) (q (w 0x137c5b24b798aca 0x2a6654c84b896cb 0xeb25bdc20f04d1 0x13842e343ad88da) (w 0x2dfe23185f896fb 0x11fe23f82f107d9 0x2e060dd82a104d1 0x9a2553caa70079))) (q (q (w 0x13742684b838376 0x2e1e0c284d4970b 0xf7a5c4c3b70b41 0x10fc2e84b8b887e) (w 0x10ae2158358971b 0x17fa5c7c2110325 0x16a42fe4b91853e 0x81c1124b938bfe)) (q (w 0x161c24385fe972b 0x2d062708b40972f 0x2e6639b8023004e 0x237c5cdc23b07c1) (w 0x13ac39f82db173b 0x1ae425388f31226 0x2c00380091732 0x181c5b48700973f))))) (q (q (q (q (w 0x2c00480070b86 0x2e8e35f83f09743 0x1c00580c90d79 0x2e9639b82430012) (w 0x1d1c5d186050409 0x1cdc12180c1174a 0xd542b9850c9747 0x2e7c5d08204974b)) (q (w 0x1c00586b70eb2 0x4e40a842058012 0x2d225cfc23f01ae 0x3240bc874705ea) (w 0x1cdc12182410182 0x139c5ca4ba1894e 0x8c013819b033a 0x8fc5a6402780ae))) (q (q (w 0x9401182a7004e 0x1b2a02bc73700aa 0x15c5d18ba109d6 0x1ccc3978b990d72) (w 0x24003800b0eb2 0x1d1a02bc2050d5e 0x90c06080c915c6 0x2e7c013472f8e6e)) (q (w 0x15401280230e66 0x1d6439780278e6e 0x15c3b082050d5e 0x2c00480070d7a) (w 0x1c00586bc80af 0x2e8439f42058012 0x2e8c5cc84eb0d72 0x1c39787610e66)))) (q (q (q (w 0x814013800b0012 0x15c38a895d0eb2 0x8c2088136804f 0x1c35e8055004a) (w 0x1c1437f800b0012 0x2c0048007004e 0x2623283f0800f 0x17aa005c6030bf9)) (q (w 0xa7c2fd402388f2 0x9e2198a98804b 0x17a202ac47907e1 0x257457140578abe) (w 0x8162b885fa826f 0xfb2397c0cf0491 0x1cde17a873388ca 0x224a39fc4dd1255))) (q (q (w 0x11e44e947478e2a 0x1d8609e80d08eb3 0x2dba54cc6030bf5 0x108c35a4b998b0a) (w 0xdc01a82270e06 0xb5c1194b9f800e 0x9ec2ea423385ba 0x2e8e237849c9743)) (q (w 0x120624082950bd9 0x6fa5d3c58109ad 0x79411241dd83ba 0x2eae23c85e69753) (w 0x225a452c0071149 0x1c02f4897800e 0x229e00388a680bf 0x25d229fc0070a7d)))))) (q (q (q (q (q (w 0x1c29a4975800e 0x263e003898e8a6b 0xe2389c0070e25 0x1c01b4039800e) (w 0x1e60038078806f 0x1d201ac0070069 0x1c3a14075800e 0x1de00380768e87)) (q (w 0x1e0a2a1c0070a85 0x1c56f4783800e 0x2a3e0038a8e95bf 0xdfa59ec0071679) (w 0xaec1f64007800e 0x2eb610d864086ff 0x131c4f486f31361 0x2ebe28b84a70a96))) (q (q (w 0x144027829f050d 0x5a421585149763 0x17ec5d88197002e 0x138403880730d9e) (w 0x14c2a285490bc2 0x3642df84e700a2 0x1eb427387c3175e 0x5e427087bd09d6)) (q (w 0x29605280bc832f 0x904122814301a1 0xed42218ba2817b 0x4400686bc8857) (w 0x194a35ec79d001e 0xf7a34bc3470d2e 0x2ebe0598ae11286 0x2ece010801f0981)))) (q (q (q (w 0x3c00680110e05 0x14bc4d347038f4a 0x6160c284d0934f 0x17842ee82850a7d) (w 0x3b4116869a976b 0x223c329861911b6 0x42c101806d0c86 0x17ac1c88133012e)) (q (w 0x2ede33e841b083a 0x227a5dcc6670e49 0x25641f64bbb8456 0x2efe0de8512977b) (w 0x2e3e1228b8f0485 0x14325e0c51909fd 0xba25e1c30f059a 0x14c1f686210596))) (q (q (w 0x188654d80228597 0x23c28b851f1435 0x11144c04a1b8122 0x167436b84b89303) (w 0x1c4236bc3b705b6 0x13942e34bc5888a 0x2f262378622978f 0x25fa446c51b1119)) (q (w 0x1a7c1dc4bcb8a4a 0x1a8635083b8979b 0x99a5e7c51f0975 0xadc4d74bd181fe) (w 0xe2c1cb859c856f 0x2564478890c8717 0x24360b48268872f 0x86c2cf4bd3855a))))) (q (q (q (q (w 0x8645d6452d8a5a 0x37405080be975b 0x234045804f01be 0x9fc22685d0809f) (w 0x113650086ae8143 0xf2c1ac88d50105 0x1cc02983c9079a 0x280623c89888107)) (q (w 0x17725eac201111d 0x5940ba4bd78a66 0x1b220b2c1a1033e 0x6862aa87c30c0e) (w 0x1b26390895d07e1 0x18ca5ecc7230bd1 0xdf43e34bdb8a52 0xb2a5eec7a50f42))) (q (q (w 0x1eb423783db131a 0x10344fa89928597 0x1ed43de82cb0f62 0x1c844ae89890f5a) (w 0x26443da846f0bda 0xb2e5ee87bd0f8e 0x19dc4c6c4690bcd 0x26460bb816a8cef)) (q (w 0x26cc3da83cf0ced 0x19de038806f00e6 0x275457180c10485 0xa2c33b872112ba) (w 0xb2e3e382cb0f4a 0x11d433bc2950bd5 0x9f613e86349327 0x171a4eac295124d)))) (q (q (q (w 0xcda4fac41113fa 0x104c2728b4314fe 0x1ec422289cb0f5a 0x6843e187cb13ea) (w 0x22c03984c30aaa 0x11bc1f582cb0122 0x11341f640738f8e 0x2c72226c46f088a)) (q (w 0xdf43d049f58822 0x1e943e380730f7a 0x1c5c36940738f3a 0x12ec2e388b3080a) (w 0x16cc4d6851702da 0x6843e187cb09ce 0xdf43de8555094e 0x1f1c03987b50f42))) (q (q (w 0x23c3d282cb0a96 0x27ac2f640738122 0x17a40ff8a488343 0x12b40ac84ba83ff) (w 0xb2e11c850e82b3 0xdf616d84451795 0x23c2db857112d5 0x24603987cf0122)) (q (w 0x1f0a369c8950f85 0x1cc3e785251436 0xf40588a6a8f4b 0x25ae0bf82408f6b) (w 0x143a4d6c8f307b9 0x245c1984a1b837a 0xf9e1f389ba8663 0x180430286d30f95))))))) (q (q (q (q (q (q (w 0x181450787ca8da7 0x1f1c03987cf0c02 0x245c3d2899a922f 0x1e963e380d90a2e) (w 0x2a40698bb10481 0x170c06b840b032e 0x234045806f0b8a 0x3642ee85e10f3a)) (q (w 0x1e8403987cf0f8e 0x1bc1f385c480df 0x111451f406f8f8e 0x104c3d887ad011b) (w 0x3663e3879d0822 0x1f0c06c804f0f39 0x1f0c06c85c4809f 0x65e03787cb0f8e))) (q (q (w 0x1bc0cb89fd0121 0x1814027406f8f8e 0x1f1c03786010f96 0x2602027c0730f9e) (w 0x1b4c0374091894e 0x65e3e380730f9e 0x152c0cd80830595 0x24742ce816d0f7e)) (q (w 0x1eb43de83b711ba 0x1c42e384eb09c2 0x15243d2808f0116 0x1f0c06c805100a6) (w 0x1bc30087cb0c0a 0x1f1c02780730f9e 0x1c5c37a87150c4a 0x2c02027c7a1032e)))) (q (q (q (w 0x4c05d40518ab2 0x1be14f824080a7 0x2652038c91f1745 0x2ef43434073829a) (w 0xbd4045c3150107 0x2b8c42c408f88de 0x3c56f40bb910a 0x65e02788be81b3)) (q (w 0xb2e3fe818710d9 0x34008800f0e25 0x29c3b043e7809e 0x1d864b383e68da7) (w 0x3c00680110d71 0xe6419c46b9809e 0x59c0ee479d866a 0x776105823882cf))) (q (q (w 0xaba0e5c1cb09f5 0x12bc4dc4239857a 0x13ee1d3877e855f 0x2a5a161c2c31545) (w 0x12a45e0477f857e 0x1e963a687ba8f43 0x2bf2084c5e50211 0x7c11947ad8062)) (q (w 0x8ce5778aa4803f 0x116622c805b08b9 0x11762c7807f0b21 0x1d422c7c5231381) (w 0x2c8c119459189ea 0x1d4653785cc8467 0x84c06cc04f01b1 0x1eee16983348f63))))) (q (q (q (q (w 0x1d2a3dec1431191 0x1c023dfc5170a1a 0x13c0078011001a 0x1f1e3d683ec8f87) (w 0x164a3e5c9f107b9 0x2a844c447cf842a 0x22fe17a82db076e 0x17e248bc5890bf5)) (q (w 0x245a48ec48b0b0e 0xfc06d4917854a 0x259e0a88153023e 0x280a4c0c1830481) (w 0x129c5e5499595d2 0x12e24cdc843108e 0x3459e49b9894e 0x149441249bb809e))) (q (q (w 0x118602c84609383 0x17324f8c1430551 0xbd435249fd96aa 0xbd41574a0f85b6) (w 0x2a5e1ab830c94d7 0x452551c9690ed1 0x2bc58282750936 0x185446c834501d6)) (q (w 0x1e4444786610d26 0x56c0e483af03e6 0x12ec2ce859f05ae 0x147c2548bcb1342) (w 0x1bd438a86250e32 0x234c466870f0cf6 0x11144c387170dce 0x45613e888e815f)))) (q (q (q (w 0x17ba0e4ca0b130d 0x134213ac69b0e3e 0x11144bf427d831e 0x25a45b845ef8952) (w 0x68c280497f944e 0xb6c55e89ec9417 0x2b7e51584ce954b 0x43c17c85310d41)) (q (w 0x17342e88ba305ba 0x1ea41ee83df07da 0x1c94353895d120a 0x11bc4e587210e3e) (w 0x1a9c1ee4531888a 0x17e2574c7150d43 0xb6418a4afd8afa 0x16342ff42d98766))) (q (q (w 0x2c0600a80d08767 0x239258ec0cd0491 0x138426848e589c6 0x5c1a981c09687) (w 0xe74166835886a7 0x22e43918ad89747 0x3400886b495b3 0x2c2235ac04f001e)) (q (w 0x83c0df4b098436 0x24b20dfc5130a1a 0x29220d0c5550342 0xfca5d8c5ed13d6) (w 0x51c53c43f39542 0x134c3de84d094f3 0x10c23dec04f048a 0x97402f88a706a2)))))) (q (q (q (q (q (w 0x2a8602782850506 0x2f0602788970a1d 0xccc19784130081 0x922197c04f09be) (w 0x22d25eec5fb0f62 0x22d602784870912 0x2bee027801115f5 0x13525e7c4a9179d)) (q (w 0x34008800f0072 0x13525efc04f01b2 0x136c2bc8be18606 0x229602788a497c7) (w 0x17a44bc04f112d 0x13c464405f809e 0x10e02780429193 0x235a020c04f0081))) (q (q (w 0x13c45348d7809e 0x14fe027853e914f 0x14d24bac04f12e9 0x13c4c74535809e) (w 0x24ee027893a931f 0x32008c04f0021 0x13c007400d809e 0x150e0278542801f)) (q (w 0x2a3a3c1c04f0f05 0x13c59e4a8f809e 0x1e0278006967b 0x98a027c04f1769) (w 0x17c09f82830362 0x11e45024bb58206 0x17fc1d184d697cb 0x147c22f4be78b16)))) (q (q (q (w 0x13a22fc4a9133e 0x149452c4be98c06 0x2fb6141898e97d7 0x2fbe3018be912ea) (w 0x1e1c5f8c18d0559 0xdd42a44bf389ae 0x235428788a503da 0x190619e864097eb)) (q (w 0x2fde142828300bd 0xc325fcc58d0bf5 0x7842ef4bfb89c6 0x6e60dc800e83c3) (w 0x2abe2688aaf09a5 0x188e2af86230ee5 0x70a3b9c2a50765 0x2af44ee4bfd83be))) (q (q (w 0x290255ec43505b6 0xa0c53b4a4189d6 0x145438481dc94ef 0x30060c3824497ff) (w 0x291c2fd857d1375 0x2de62b38b789807 0x26ea602c9210941 0x902603c58b0b1a)) (q (w 0xc32604c18f054a 0x241452c43998732 0x6740f182249817 0x183c2fe4c0d833e) (w 0x340078706981f 0x3401c47078022 0x98a608c3090616 0x79c1114a0b9416))))) (q (q (q (q (w 0x26ea609c5b70b5e 0x3a60ac5850b06 0x305e1d38147042a 0x135a60cc2070b69) (w 0x1ec426943098612 0x1cbe153872e9837 0x2c7460383090069 0x301a184c72f0492)) (q (w 0x15dc5c240cf819e 0x2c7606382468e5f 0x162c5f04b85854e 0x42603c4e317c3) (w 0x2a6260ec2a5054e 0x10043c34a998afe 0xc260c782490612 0x9a453c81df0381))) (q (q (w 0x39455644018282 0x307e0a78aa6955b 0x26b2610c43f1119 0x12bc4ca4c2385b6) (w 0xc543478654932b 0x12a42d6431585ea 0x4f41344c258a32 0xa1402f4c278286)) (q (w 0xddc18e83a89853 0x30ae1e482e905ce 0x178a616c29f1025 0x178a617c43104ba) (w 0xd2e617834b17ee 0x214c618c4451119 0x2642619c83f10aa 0x137c2758261032a)))) (q (q (q (w 0x25dc173805d0862 0x30b414f807f05d2 0x6561e48017090e 0x1d52616c88d10e9) (w 0x1aa447888b30bd6 0x2cbc4234c358d46 0x21da61bc84d108a 0x30e643e8885165e)) (q (w 0x1d4c42a85310bd5 0x30ee43f87c110d6 0x30f636a88fb1399 0x213261fc74b0981) (w 0x1b3461e88f11366 0x5b44408c33187e 0x152c22e84cb02d6 0xd2c2188c2b04c2))) (q (q (w 0x25dc00b83cf177e 0x30b21a5c2d3032a 0xa2c5f98c3b088a 0x2fce61c8c3700fa) (w 0x2fcc616c60d0bb9 0xf3c1a58463074e 0x25dc1738bbf063a 0xd2e0ca801705a6)) (q (w 0x2fce2f5893d0971 0xd2a619c46f10ad 0x11741d4434b8792 0x30c4424445d977e) (w 0x27344264c3190ea 0x30c6618887a986f 0xa2c61a8bf3186d 0x2fce36e84630e96)))))))) (q (q (q (q (q (q (q (w 0x146425c893d136d 0x21f4442885910ee 0x21cc2af8bb0986b 0x6843fb4c3990d6) (w 0x5ac0bc88011872 0x30d42f1817704b6 0x118c24186dd17e6 0xc7426f84eb08ba)) (q (w 0xb9c02e8377177e 0xa2c16982e912ee 0x6561a58195002e 0xd2e43582f5106d) (w 0x21fc435862310e5 0xd2c2af8b5088bb 0x215443f886b10e6 0x21fc23788548907))) (q (q (w 0x2fce237885096a3 0x30d6442846f10b1 0x18220cac3c90329 0x30aa304c5e30446) (w 0x21b261cc4870afa 0x220c5ec88b9098e 0x1b74145816b02f2 0x5b449c888297b3)) (q (w 0x30ac130854b17b2 0x2efc36e828b0862 0x30e416982e709b6 0x24e600b819512ee) (w 0x220c43a862310d9 0x118c12d816b02f2 0x5dc1d3807f0c12 0x136c2748c391272)))) (q (q (q (w 0xb9c02e8377177e 0x65400b82e912ee 0x182427282e68c13 0x21d20cac195002e) (w 0x24f42c8460995e6 0x21d4436888100ae 0xf240ca49399106 0x24f62438430832b)) (q (w 0x25dc02d81010556 0x1f400b801305d2 0x210a0cac19500fe 0x2fa579c845095e) (w 0x47e06d80dd023e 0x6524a5c2271295 0x26ac41e41958792 0x15a4d5c85b10e2))) (q (q (w 0x2c5c4134bd991e2 0x30e658b88289857 0x209208cc1190201 0x2c5c4158821026a) (w 0xa940074c3b9872 0x8340b54c3d854e 0x10c261fc00f032e 0x30fc620c147027e)) (q (w 0x310e00b82e6987f 0x30f40bb84eb1025 0x31141e78496988b 0x17400981010862) (w 0x25dc620805b187e 0x654621801705d2 0x854106850e987f 0x2d442aa8bf29887))))) (q (q (q (q (w 0x21ca622c5eb0bd2 0x23c43fb813500ae 0x21ba623c4bd0d9a 0x311c366887717b2) (w 0x139440086dd097a 0x1e1c0b6893909d6 0x65c10a82a102d6 0x10c407e8261001e)) (q (w 0x12f65df828b185e 0x51c007829b1025 0x21dc28c887c9273 0x13ac4c84bd98e96) (w 0x3c0cb81b71272 0x17418e84bd028e 0xb4c174897705ce 0x65661f8195002e))) (q (q (w 0x12f615082a3001d 0x65249cc1b702d5 0xb1c17341958792 0x1d5444242c7863a) (w 0x1d5609a887a863b 0x221443887650121 0x21f261fc84d107a 0x1da457c877115e)) (q (w 0x37a623c3d507ae 0x46605380d10232 0x1772618cc311101 0x6546234c498bea) (w 0x313617a86269897 0x221443f84a906f9 0x313e4268879107a 0x44006871d05d1)))) (q (q (q (w 0x11144bc85908e3b 0x1c1437684d712f3 0x340cb87c30bee 0x314649e84310022) (w 0x314e1ea83d700f1 0x314c169871d18a1 0x310416382ab12ee 0x31242184c5192ee)) (q (w 0x25dc6208c530e3a 0x6546258c510556 0x1c0a155c9771882 0x25dc620829f18a6) (w 0xf5c1ea86fe8e3b 0x13941ea82e69893 0x1bf2628c1951892 0xf54173870116ca))) (q (q (w 0x1c746248c5107ae 0x1bf662582ab032a 0xf541e783d70e85 0x30bc2ee85f5032a) (w 0xaae15589770dfa 0x1bf643b855f10dd 0xaa2155c3c90555 0x89c4f1471d80fe)) (q (w 0x2d964f582ae93c7 0x30be413822704a5 0x312e41085551049 0xea2628c59507cd) (w 0x29c44234c55878a 0x315e2e88445108a 0x6fa62cc2150a19 0x25dc00882e900ba)))))) (q (q (q (q (q (w 0x25dc6208c5918a6 0x22043aa886c98b3 0xf2462c47559106 0x1d262cc1950556) (w 0x3457d4c5b87ae 0x10c4130851295f7 0x854444807698bb 0x139426f85969113)) (q (w 0xb9c03c86ff18bf 0x14342fb83a70022 0x31041eb8c5d1112 0x3164155819512ee) (w 0xf5401441958792 0x23ec1ee88488557 0xaac0ca45f78daa 0x85460c41958792))) (q (q (w 0x30661528afa9113 0x2a060d98a81001d 0x66a62ccb171055 0x10944424c5d8066) (w 0x13a43fe442590fe 0x21d44cc887a98c3 0x157c43945f78bee 0x153c434499990d6)) (q (w 0x24424ccc9990aaa 0x22d2631c5d1130e 0x113c0144c659532 0x311c58187ea98cf) (w 0x2e4c17384e9116a 0x208a581c1950792 0x157c5134c698522 0x31b62748c2a98d7)))) (q (q (q (w 0x221418e888b130d 0x364124431d90f2 0x178a59ec00d167a 0x31a44934c6f930a) (w 0x31b41734c6990a6 0x144a581cb030792 0x6e42874c6d8366 0x93e338824e98e3)) (q (w 0xb22639c60f0bf5 0x4d442142c98742 0x4d44084c75908e 0x2cf64c08b3c98ef) (w 0xb4c63cc3c91861 0x82c1f34c7b9606 0x12242f88ba70a1e 0x31f652a8a7d16c6))) (q (q (w 0x165a63fc9091049 0x5cc0b54c8180f6 0x10963b184249907 0x1d8e40685551021) (w 0x3216286820f0a25 0x10c263acc751095 0x40608081b9074e 0x30ae2c084e31855)) (q (w 0x30ac2cb8489181d 0x32140df810100fa 0x16c02e850d0a26 0xa417482e712ee) (w 0x65463d83c907ae 0x1e1c38941019606 0x31bc17441bf87ce 0x40608083c918ce))))) (q (q (q (q (w 0x311a581c445107d 0x262441647898f12 0x2032615c843107e 0x20241db8805162a) (w 0x7ec0d74b15900a 0x16720d7c25704a6 0x10c20e8c5a103a2 0x179a0fdc5ff0592)) (q (w 0x4f421842578ec6 0x1d8e61988828593 0x2082164c1450591 0x111440d4c6f8522) (w 0x1a3c37c4c7b9052 0x321605380348df3 0x2112084c1091049 0x2062643c877139a))) (q (q (w 0x31c4dd4c898522 0x21f4514883a9917 0x2422514c86f10b2 0x11144374aa39546) (w 0x323e222887c991b 0x210a581cb0310b1 0x11143ff4c91991a 0x260a64ac7f11927)) (q (w 0x32663ff8c9795d2 0x325464c899b1095 0xb4c17384e509d6 0x17724cdc3c90202) (w 0x40430083c90052 0x137c1e482e68053 0xa608080291336 0x139427584df1875)))) (q (q (q (w 0x266e014810105ce 0x124a61dc18f0481 0x2c5c401449380fe 0x266e1e4899a992b) (w 0x1fb264cc46f0fe5 0x32762708c9b962e 0x326a64fcae310a1 0x178c4c282e509d6)) (q (w 0x404014899b18ce 0x406244800e8053 0x402172c939001d 0x97c0db81fb127a) (w 0x24e64da85908203 0x7ee07e848903f5 0x9a24cdc4451089 0x9ec53849b5837a))) (q (q (w 0x10b426585fe9943 0x406080826902d6 0x40452e8be705c9 0x323c423410183f6) (w 0x1e403a8c5085cb 0x2efc37f4be780ee 0xa41698c7918a3 0xb9c26d897707ae)) (q (w 0x40435b4c798792 0xf5c014819518fa 0x138c0bb82c712ee 0xf24174805d05ce) (w 0xb9c26d8c79185a 0x9ec49c41018792 0x3144169888110ea 0xa41e4897707ae))))))) (q (q (q (q (q (q (w 0x5fc40942c78202 0x1bc409493989de 0x40401486ff1272 0x31841638c2d07ae) (w 0xb9a080c3c905ce 0x234c3f142c789be 0x23ec2a58c871273 0x1b3436a85ff0dc2)) (q (w 0x12e406f81a3085a 0xa240a8826304ca 0xf241eb80bf17b2 0xb4c0fd899d0dba) (w 0x16c1638029032a 0xcac19382e900ba 0x4041e482e709ca 0x7ee1eb86b6832b))) (q (q (w 0x24e24cecc990c45 0x68c2f3871f0dc6 0x26740bc816b1932 0x20043fc89990fee) (w 0x2fc0a880df1273 0xb2408f8938933b 0xf3c0ca81fb133a 0x16c4bb82c707ae)) (q (w 0x5dc272832b064e 0x17408082e709d6 0x1ada0cac3c905d2 0x25dc2758195177e) (w 0xf241eb810105ce 0x6c40b540298052 0xe8c1d384d68203 0x274c2a7890a832b)))) (q (q (q (w 0xb1e07e826883f7 0x144a164c9990bcd 0x1814523425f84be 0xe6c1d385b485d3) (w 0x21ec596874e864f 0x63c3f5432b90ea 0x197632e817c8b6b 0x21d443d85190655)) (q (w 0x12a42a786d68657 0x21da485c5190d6f 0xba400849398952 0x1d3c3fc4977890e) (w 0x20ec35b884a933b 0x111440346b790ee 0x2cb61d3859493a7 0x1ade5ec86b710f9))) (q (q (w 0x20b2014c3d50051 0x1dc2c94c2d876e 0x31e6214889c98a3 0xa61e482ab0051) (w 0xaae41e8b8910fd 0x2e2643682af10e9 0x118263ec1e90511 0x15d45b7405d80ba)) (q (w 0xa7414d800e88c3 0x20ec17a88589933 0x32962438afc9947 0x329e15082a30e05) (w 0x260a654c4451059 0xa7c6534a6d94da 0x9cc1138250994f 0x2bfe3188afe9957))))) (q (q (q (q (w 0xe4c37989e9055d 0x12c426242af8716 0x32b606280348727 0x1672657c6e70e45) (w 0x2dca658c8731582 0x74c089838d157e 0x16444cf88cd06d2 0x1c8431281c9179e)) (q (w 0x179c38f86e3120a 0x7261c78b728227 0x74e56a814f0949 0xe3e16e852f0971) (w 0xa616989f30051 0x1646018802f0991 0x98c07c81b500bd 0x29dc61448cd84ca))) (q (q (w 0xef41c148cd919a 0x27ce1c484c4877b 0x14bc1c7888b1345 0xee40a684a09117) (w 0x27ac5c443b9911e 0x1f143ab81130bce 0x128643688750abe 0x1c121dcc69f0771)) (q (w 0x6cc0f7469f888a 0x15d4638417382e6 0x1bfa0d9cba5001e 0x5ce0da8bd102e6) (w 0x308c36c871f03fd 0x284319863f0ad6 0x222c2228ae903ee 0xb6c253847308ea)))) (q (q (q (w 0x21b43e2878f0eae 0x22043fe84e91072 0xf820f7caf11092 0xbbc16241ff846e) (w 0xd2434d822b0c32 0x5bc31986370d22 0x237c1c781f70142 0xb6c2538913120a)) (q (w 0xbbe1e78856858b 0xe3e41c83499312 0xe3a348c769104d 0x129c17982c50d5e) (w 0x21b441c88811092 0x105c3ab878f0f8a 0x13d40f787fd09d2 0x89c32242c58792))) (q (q (w 0x222e3b4838f8e42 0x44c5b249a3894e 0x1eac41a855f0bce 0x128444041138e7a) (w 0x7be20b81ef058a 0xb1604480850949 0x5ca250c46f105d 0x88429983d50506)) (q (w 0x8861e78c3282e7 0x17740de85a90a1d 0x5cc45383d70dfe 0xd220b9c53307aa) (w 0x1a441a4c72112ba 0x21b411081ef02e6 0x5ce3fe84e91072 0x1d8a0f7cc8900ad)))))) (q (q (q (q (q (w 0xd245274221879e 0x20e443a886d0442 0x5ce3fe84e902e6 0x10c21a4c9d10861) (w 0x89c37d45a98676 0x5ce0b988828d23 0x274642a813510b1 0x2afe42381351095)) (q (w 0x5aa578c1730ea9 0xa41984b65837a 0x16741d584a70aaa 0x1c8c31289e90dea) (w 0x177c57840298e42 0x225c22985e08663 0x5cc578860d0662 0x2fdc22885dc8663))) (q (q (w 0x89c54d8a269713 0x15542538827174b 0x2f3c4528b88979f 0x21b443d83310c1a) (w 0x66a198caf102e6 0x8845274af182fe 0x13b4277803f0052 0x21d428c886d1332)) (q (w 0xa60b9887b0662 0x8ac46e8ae1003d 0x1c9447386250f52 0x30cc19582c90e42) (w 0xa420784091092 0x21b443d88750a32 0x13b4198878f0f8a 0x28e4558402982e6)))) (q (q (q (w 0x11445fb85de82e7 0x237400f84b88443 0xcc645285e08657 0xcaa558c89708a6) (w 0x2a4c17d432b894e 0xa601487e485f7 0x220a549c0b1003d 0x7d42cf40298052)) (q (w 0x22e437a85591492 0x2e26006870483eb 0x30f25e7c4850bf1 0x17e25e8c5fb194a) (w 0x150c03b4c238ae2 0x19bc4224c298542 0x318c63d8b710a3e 0x15fc15387c29867))) (q (q (w 0x17ea631c5f91726 0x32ce2bf8c71854a 0x19e2631cca518c5 0x20b22d2c5f90b4a) (w 0x32d6421883f144a 0x208440e89891031 0x266e4cd8876996f 0x204a65cc29f1725)) (q (w 0x262441c4cbb854a 0x32f63fe885709d2 0xa9465fcca515f5 0x330e4098cc1854e) (w 0x1c52662c57f0bf5 0x1ee622285d10f72 0x9bc3dc8c611071 0xf244408849104e))))) (q (q (q (q (w 0x308e3018c2298c3 0xa463086031985 0x330c6328b929987 0x204a630c02918c2) (w 0x31960148c611972 0x118623085ab148d 0x224c38a895d1979 0x220443a851f10da)) (q (w 0x22d4230848508c6 0x11860148c6118ca 0x17f415082a3197d 0xa8454c4c658c06) (w 0x118463288b51533 0x17ea230c02918c2 0x250463f4c619982 0x16c1c0834898cb))) (q (q (w 0x340078b5698ff 0x4e40a180dc96af 0x1c361aa870c9973 0x1d7265ec3550e11) (w 0xa9c607475d895e 0x1f403d8592981f 0x90c4b58034997f 0x1782661c5dd0be6)) (q (w 0x3d408d8b3d0be6 0x330c44b850b0862 0xa9c2ff40f58b0e 0x331e15285fe9987) (w 0x314238ec07d0e39 0x31461eb83d518a6 0x2064411894d1039 0xd6a664c821104a)))) (q (q (q (w 0x12bc3484ccb8742 0x228a666c7f70ff2 0x17fa451c2190ab2 0x11144fe4c199832) (w 0x204c6618c18999f 0x2ffc0b3819a9833 0xd5465e82250a2a 0x1f9401f8c1900fe)) (q (w 0x118427684ef0052 0x66e37086ee82cf 0xf7c370c0b31525 0x1b3435188dd1527) (w 0x1e3c21985f70d22 0x21d428c84a70f8a 0x16a22fbc84910f6 0x1b9c4f1875d01c2))) (q (q (w 0x89c2de863d0cea 0x16641e485f70b53 0x21b441384a70052 0x21ec0b388750a32) (w 0x303c409416788c2 0x16242c38afb08c2 0x31b22ccc1670052 0x109e45384270a76)) (q (w 0x1bfc21380f51025 0xa42cc83d507ae 0x13be0b3846109de 0x5fc6418bfd03c1) (w 0xf242fb882683c3 0x163c56a8aea8b33 0x1a8c17c87ad111e 0x2654146828f0d9a)))))))))) (q (q (q (q (q (w 0x129c11385a90d22 0x215c0ab85990a32 0xf241e78c511092 0x1e3c3ab84ef10ea) (w 0x209c43d886d0f8a 0x283a0b3c16708c2 0x201c40a88050f1a 0x11862a587f3101a)) (q (w 0x9bc36587b90e09 0x30f460e86b5001a 0x13942308c63054e 0x17f465283cf09ce) (w 0x59c30285f90afe 0x157c42644618792 0x147c4bf44ef908a 0x206c422884d09de))) (q (q (w 0x11bc4e545999096 0x16f616d89788b53 0x16f62de89110f71 0x23c42de81ef1069) (w 0x30fc2cc8c330e1e 0x30e40b3846109ca 0x7be0b3846109ce 0x21bc28f82db0bdd)) (q (w 0x7bc43488431066 0x208a0f7c16709ca 0x2f243234599962e 0x44a2f7c81d0b7b) (w 0x25fc2f741138942 0xf1c089851f0abe 0x59c27281ef0dba 0x139c2308599082e)))) (q (q (q (w 0x59c2738c5902ce 0x59c2738c3908c2 0x59c27387f708c2 0x206463d85a88227) (w 0x20fa0f7c81d1036 0x9bc14889630f72 0x32a42508aa288c3 0x25542738c9a8b33)) (q (w 0x2a8a089c11302ce 0xec52545a997e6 0xc6449889af02da 0x1a2c4f486f5121e) (w 0x2dc438a87170c4a 0x20b41db852505ea 0x2ba463245ef908e 0xb9641b82e505b6))) (q (q (w 0x20bc41f85250121 0x75402845f790aa 0x238446f84b9144a 0x11c434486871226) (w 0x22fc514871b08da 0x20ec16d82f5076e 0x21f43e487930eb6 0x20f2028c859094e)) (q (w 0x2622323c84d05b6 0x19d64ae883f08de 0x1bfe4cc854d10f1 0x17f42fc871d0f9d) (w 0x1eb6028884a8e37 0x32023dcc3810a91 0x155444247cf80fa 0x17bc40d482390fa))))) (q (q (q (q (w 0x2446348870e8bdf 0x25e629284a716e2 0x14944bc80911031 0x2462fb85ef05ca) (w 0x1fb2172c4f10f5a 0x17be27587fb12f2 0xb9617284eb0ffe 0x17de0b38113079e)) (q (w 0x1eb617a8ad91269 0xc622fbc3c90bed 0x2c45b346f98df2 0x21bc6488a3e932b) (w 0x13ac4198a299086 0x44c43581670fee 0xd22089c3c90bee 0xec5b645f79882))) (q (q (w 0x292e57184a3015a 0x21545a8834b0c4d 0x2ba41f5893e95d3 0x129c4128227082e) (w 0x326c27584e710d6 0x2b6465a493f82ce 0x12840b94ad9907e 0x2e9440e41739032)) (q (w 0x5cc16d83b7011e 0x23e253855515b2 0x89c16d83b70629 0x20ac42d883d109a) (w 0xc6a5b3c4a7011e 0x25743d483e11496 0x1c943ef86a70d16 0xb6c1db87690e42)))) (w 0x21c44288bf31066 0x24fc5b388211086 0xf3c0b38c9b09d6 0x127f))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,17613853160288775911932482322849480708),(3,9445872493556225515707),(4,188022595969046),(5,1148557009375445182),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(15,25692219484141622464217094),(17,1720444882751512638),(18,1153061708312830135),(19,13135234841080605941828),(20,1144050660432199899),(25,106663500726409),(26,106663500767378),(27,106663836401810),(28,109414427410578),(30,2162697),(32,11275534473),(33,13423018121),(34,13423149193),(38,15089778950057228369924),(39,1153060609002799291),(40,623994323835474690485777129557),(41,89620667891861),(42,1540300897656692758),(43,1720444883825385534),(46,138553297895597),(47,13691617436),(54,14794640053176776130566),(55,140200283398310),(56,1724948482445992016),(57,193141617416390632146481496068),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,1400997),(65,180875971715142),(69,3468379743010341568580),(70,68727060734025),(71,569517103424944618555873042535),(72,5111761496024431599058763998273639),(74,1540282755445858323),(80,208915598581789),(82,14228324501),(87,2535581008154745324392071835992068),(90,1243039678521843730),(93,12618716999275512823830),(94,963870936712544402),(95,116558702747794),(97,152834129715218),(103,9408915964910835785879),(104,963857191877664914),(105,963870386419851410),(108,113261375971486),(122,347130055942801724891836584930615290568850),(128,842268249215500451),(132,1080966176425631856),(134,230905831211037),(137,9298208478321528496314),(138,20770769650273719131777556246398287876),(140,534854781365543119649422631048),(142,995399983871516829),(143,7969948287086235893896),(151,23623090193),(154,69827377897575),(155,231455721185302),(168,10805821596),(169,10805821592),(170,10805805208),(172,195720317820963),(178,1044931882117308552),(179,9150634525731852083386),(185,64684910884751501729480776),(186,11544076450),(187,11544101029),(190,161631296610338),(194,1071984270166581417),(200,819750800968704162),(201,1035923583082487970),(202,127008559980710),(203,113262516822174),(205,3023211),(208,4685981958111276548134),(213,57491281268285738268900803298793144324),(215,6369414459848786694579663816376346),(217,8892393622247377756318),(220,1058459173606678686),(223,71939609590682877617750162),(228,12175278980096028401733),(229,1342132618984276011),(231,3416099),(232,1657386792661942317),(233,973127259486741788130101297156),(236,126941195826498353548836900),(238,102266125508775),(240,5192923326923729491455222891225251),(247,623986465153501350651434426426),(250,1914091971288031279),(251,25502392365),(252,1342104577746755623),(253,4685981960860928294960),(255,1531270607113969701),(258,1153061708514549950),(270,1369155862660497452),(272,9445872506202220093627),(273,97318457409704),(274,131953275027628),(281,567647814427707089190583905157264754040836),(284,1459212463790161989),(295,126032804361338648038555674),(299,14094393462680718401630),(303,8707921659766699942043),(312,1153058409308299417),(314,4685968444563615367218),(318,1071984270166646959),(320,3448867),(331,21103076649220553042591711637287256068),(332,128657222557782),(341,111230547431509198713503792),(343,38387564223372725196677199),(344,5),(347,1657386792527667233),(353,3652793136153727483908),(354,23623073809),(355,986392784549527711),(356,14094393464882962882654),(357,136351724134502),(364,1477242805352472646),(367,11953868503918762827842),(370,5111783786803931461773282489352295),(371,116561655931074),(372,1148554810351902895),(375,16644792406),(377,4685936919366223913033),(381,1744480366323456663760408087150596),(382,12027736546106405347394),(388,631421359645211193615417008303),(390,963883583378350274),(391,1035945575865442498),(393,25703719020),(394,31133455808772301266649138),(398,9372081025201866506308),(403,9445818463006825767088),(405,881445952768732451262758518790),(407,75264155603631956639121576),(408,9445872506752915439803),(420,67103500542403732950991004),(421,8855473093253559672903),(425,7637866384454172639403),(439,126941195970631135958483012),(440,14228349077),(444,1148557009912471767),(446,563012082405646409),(447,1540282755446251587),(453,1657386792527847503),(455,25703497787),(457,1612349146650951747),(458,1603340846676647972),(459,227057674674255),(460,963885232645791938),(470,1585314902892421152),(472,1585335794620014665),(473,1148544913472209071),(476,533621239635708683153523776462564964302854),(478,72846488485888830205403332),(479,130306155331784),(480,131955422773452),(481,131955422773448),(482,131955422757064),(492,119861130461347),(498,186925366026245),(499,1071983718733037726),(505,3210093796932524212246),(510,12986931216838931570757),(512,70730388551099426396192927),(529,1148520721598955670),(530,107603770026730503929839684),(531,1139539913173852323),(533,12987079847172446527565),(542,186923084324941),(550,4686036004055114489926),(556,138553297944788),(558,76775645036653097337471014),(559,563010433741979690),(560,64685353340895792762265659),(571,1540287703517159503),(575,1540300897388191817),(576,1720444884026581023),(577,628946084140262229470769709150),(583,139652943790294),(585,139652943757487),(592,963880279943667784),(602,1878069770264944690),(606,1148531167496462499),(631,9371999948312939389012),(637,1058468521871622306),(662,1657393389933281325),(664,7768477352751632656509890348580868),(666,132507057873052),(671,139104396091548),(672,138554573168874),(673,1071985916682657955),(675,441403346721996836),(711,23891632173),(712,196819494387719),(716,64685353669659666548326459),(722,77380661434357071566586076),(724,69521130406330604232343611),(726,59380205125682),(730,127005338435751),(732,23575750718060684598444038),(734,4685968447312663076937),(759,75264487757615273289424999),(763,67103500542403733286764700),(772,1117021365884412015),(776,14351864145614343290884),(777,1148521271623344298),(778,14499438098204019703812),(779,118780098034396914232901636),(780,14647012050793696116740),(781,14794586003383372529668),(782,14794631044877875544068),(783,15089787958356128956422),(784,4685914397519326462002),(785,572015983461122086),(786,3449189),(787,441404446367858738),(788,3547457),(789,25703719004),(792,3252489),(793,14315015698961427202052),(794,14499483139698522718212),(795,14610163604140780027908),(796,126940605530679197676290068),(797,14942204997467551956996),(798,28454961202),(799,14351918195407746891782),(800,145655974592827369775372087065332959723524),(801,14610172612439680614406),(802,28253634610),(803,1144030867007455301),(807,3219739),(808,10441154401987918348292),(810,28723396658),(811,3514711),(812,3186983),(814,218256145440802),(815,3186987),(816,3219755),(819,3514715),(821,3416373),(822,3449141),(823,208915598581819),(824,3416379),(826,127247338675736215229726793),(827,210015244501023),(828,1148557009375559900),(829,3383643),(830,3416411),(833,14462634706242028232770),(837,3449161),(838,3481929),(839,3514697),(840,27716763707),(841,3219787),(843,10441334570166161858626),(845,27985199154),(846,2271830445472209030955562512285702),(847,7822293274650800529501),(848,231453372358724),(850,495455339551440964),(851,3449173),(853,441403346722037810),(854,188572553150496),(856,981904030073307208),(858,927843789497942074),(859,76171182126835893051318396),(860,1035941175671111782),(862,113261375897752),(863,140754602672223),(868,210562785665046),(869,900826588974825544),(871,1148557009912447198),(872,486442641530626098),(873,117658147291287),(875,4169459615997574684745),(877,1720444884228038750),(878,15705358435),(880,3136257261247286870022),(881,3416427),(883,3481963),(886,1053948976305422442),(890,3481969),(891,210562785607712),(892,1661872247864344584),(893,27716763698),(894,9298212981914779746415),(895,76775645036653097404719207),(896,1135013769598091388),(897,113261912899742),(898,954869784503271508),(899,963883581633183830),(900,130857655943341),(901,136904701452441),(902,76171182144862937220243660),(904,1711436585461702748),(905,1071983717927633042),(909,633902377990606257510365479094),(910,113812272791734),(917,118210252169363),(919,1148550411634155686),(921,188022595969094),(923,1540287703517159497),(925,1157557611157856458),(927,1085498367583641769),(929,9371950409822120460434),(931,28186746988),(933,131957099831405),(935,195720318378052),(936,1711487719396319340),(938,1144052860462170342),(940,14093884491596361850967),(942,13355951675504417628234),(944,8781695141206379839646),(945,139654621479007),(946,1144042956669296749),(948,210015244501051),(950,1720477324451766359),(951,1053962167961600093),(953,1148544913472151727),(955,111230030877639140317306987),(957,1085498367583789254),(959,30830375736082308503060484),(961,8892402629444485013660),(963,1071983718196175011),(964,131406337794212),(966,128655075287149),(968,279798931323641768027426439172),(970,8560293671679284551816),(972,136354072600669),(974,8560262141533687939208),(976,1630365194897940554),(978,569483248557709473859642834972),(980,3514721),(982,572019281995948105),(984,131405465313438),(986,25692108790162532430036996),(988,1135039063399309484),(989,8560262138234951237701),(990,1044962119962255526),(991,1080994766009639021),(993,1135020367473262716),(995,56826586140753352908173121921944256516),(997,197368511897668),(999,1144046262788341919),(1041,9372081028500267327591),(1091,1044962120431902883),(1092,9445818463005819003055),(1093,69825565802555),(1094,4612194984015327567940),(1095,14462598659850004201478),(1096,1582191371073917402547305542893572),(1097,25502392428),(1098,25502392433),(1099,139104127639708),(1100,34156213174254881469030473),(1101,195724143591522),(1102,104466155413658),(1103,1541626551262151142884897198227460),(1104,1612350796187099174),(1105,563012082740985903),(1106,1139541013624758459),(1107,139103053766828),(1108,4169428082003351871561),(1109,13208692997978132856902),(1110,70730351792736862132076698),(1111,107603696185707707914534980),(1112,3468402264857574424644),(1113,3481957),(1114,1148554259388391598),(1115,1148548761293119647),(1116,3481959),(1117,1148557009375576286),(1118,1148557009375445199),(1119,4169428083102863499337),(1120,140754468577483),(1121,855786745282977946),(1122,1630363545428901930),(1123,1148554810352320734),(1124,131404995747998),(1125,17047396447),(1126,9335110967619680190651),(1127,1085496718316355754),(1128,1121523314097201315),(1129,1630365194897940522),(1130,1071985917487964323),(1131,1148549312122773662),(1132,1342104578082299938),(1133,1769969080590188548),(1134,195720318345252),(1135,1603335349118509092),(1136,3383655),(1137,187473981096004),(1138,1040449724912836774),(1139,572015983461122098),(1140,3137879),(1141,23891599365),(1142,13208364209366475857993),(1143,208915598630972),(1144,3383679),(1145,3416405),(1146,486445390779555913),(1147,1153061706769293471),(1148,486442641530585108),(1149,3514709),(1150,210015244476475),(1151,22817710085),(1152,140754200223957),(1153,136904768676053),(1154,3416445),(1155,1153061708514517182),(1156,208915598639163),(1157,572019282264367177),(1158,855786744746107034),(1159,1603350194404778020),(1160,25569280059),(1161,3416421),(1162,127005875265686),(1163,1153061708111470767),(1164,1153058409979633880),(1165,1535789601649295433),(1166,1153061708111732943),(1167,3137889),(1168,194072326029406),(1169,1153061707843354831),(1170,1153061707843297487),(1171,210015244443710),(1172,1148521271623344282),(1173,1071984270166646953),(1174,1612358493171146790),(1175,1085495069049020623),(1176,196819494158374),(1177,196819964190790),(1178,1612358493171146822),(1179,3121493),(1180,138554169589859),(1181,5050896936657500187238431068463253),(1182,9408830389920309264538),(1183,76775386764217276029370554),(1184,208915598811228),(1185,2892117),(1186,1603418372179566597),(1187,6912909317),(1188,1585329197550215200),(1189,1414199006632304666),(1190,13208377722364716834889),(1191,9482770506747238752425),(1192,1540282755446284355),(1193,100616656674966),(1194,1148554810352296158),(1195,2941285),(1196,3383639),(1197,3468402264857574424596),(1198,3449175),(1199,210562785665094),(1200,69824827408446),(1201,572013783363952702),(1202,136904768675993),(1203,7969898756287166136470),(1204,3137917),(1205,104465886945443),(1206,77380144830941916288123055),(1207,1148554810352271576),(1208,1085495069048692899),(1209,8560329682332281020552),(1210,1153060609002741948),(1211,631424684560150017519197315230),(1212,68727060881467),(1213,486442642000486473),(1214,127006345191587),(1215,572025879535648827),(1216,104465886994601),(1217,25502392412),(1218,13758865594),(1219,208915598762076),(1220,1540287703718486089),(1221,13134644792563941941321),(1222,210015244632155),(1223,139103053717676),(1224,774712605671735459),(1225,25636626463),(1226,2008169023539407898886287000649732),(1227,4058747620860099223622),(1228,1080992568865448047),(1229,1135035763185762397),(1230,1603410121479520324),(1231,208915598762044),(1232,195720251088973),(1233,69825901346875),(1234,208915598762069),(1235,1603350193397932105),(1236,139652608213087),(1237,886441843404343959966637113382),(1238,229254349103172),(1239,1657386792527667248),(1240,1657386792662171721),(1241,210015244632151),(1242,1058450378587398298),(1243,1720444884228071511),(1244,195720318345284),(1245,113261375897751),(1246,202868284817500),(1247,1148557009375559868),(1248,1080966173539803194),(1249,1044962120432017571),(1250,1071983718196240547),(1251,140754602934383),(1252,596758434119163686108693807280),(1253,3800452668132514504777),(1254,186925366026308),(1255,8560226109437798056007),(1256,9298239994716450775126),(1257,116560447381597),(1258,210015244443679),(1259,12483739699),(1260,140754200436967),(1261,186923151433801),(1262,1585317652476911696),(1263,12987016785233059700809),(1264,140754200436905),(1265,172627486793754),(1266,119861129764959),(1267,188574767890526),(1268,3449191),(1269,3137895),(1270,1585329197550370889),(1271,136904768676041),(1272,860289795624386711),(1273,13208364209366475874383),(1274,1121528813870293145),(1275,2941271),(1276,572019281996005426),(1277,131957302050973),(1278,563009333626634290),(1279,1558330689530331227),(1280,12618144960200965808201),(1281,1612350796187099206),(1282,4058747620860099223625),(1283,3121505),(1284,563001636642324512),(1285,896326019355865019238262333538),(1286,210564866080828),(1287,4058770141606545367113),(1288,1616854396015837264),(1289,3137905),(1290,4685981961960506974281),(1291,4685981960860659859529),(1292,3121511),(1293,1071986469458370723),(1294,2892119),(1295,572019280922140745),(1296,1148557009375518942),(1297,4685981958111276752969),(1298,1612349146651091017),(1299,210015244632123),(1300,9298194957619725910089),(1301,188029843783767),(1302,1071984270166532259),(1303,1121527164602491043),(1304,4612194985665668808784),(1305,1477242805889343558),(1306,140204444623017),(1307,1153061708111864030),(1308,27985199163),(1309,140204713124056),(1310,1040435979809480854),(1311,563012082002993225),(1312,136903493492905),(1313,127005875265599),(1314,127006345191593),(1315,1153061708514156719),(1316,196819964190758),(1318,1058450378654703779),(1319,1720444883825385566),(1320,1720444883825385563),(1321,1153058408234557609),(1322,1148547113099706558),(1323,210564866211900),(1324,208915598770267),(1325,9187383865151929393302),(1326,855787295844130979),(1327,7416352313939464470676),(1328,227057674731579),(1329,140754200109209),(1330,1153058409375408281),(1331,1153058407294771353),(1332,1053958868621434964),(1333,13208440772759500021833),(1334,23019364444),(1335,119860995530845),(1336,1711436585461702716),(1337,1540300897656692806),(1338,1071986469458534605),(1339,1139539911093215405),(1340,122608164495519),(1341,7969898756287098986644),(1342,1062978720179642575),(1343,1035945575865442501),(1344,71335294313361752313847966),(1345,138552223965340),(1346,138553297895613),(1347,981902380738797652),(1348,126458199302230),(1349,60450460368278315520409607),(1350,126458065084500),(1351,1153060608599883932),(1352,22817710157),(1353,102762089250996946368331782),(1354,102762347536947974538584068),(1355,71032472540147332377280711),(1356,1148557009375158447),(1357,25703497778),(1358,228706942173243),(1359,140754200355017),(1360,76473229060259465408258235),(1361,572025878461775931),(1362,508958441114083401),(1363,2804103272981692751876),(1364,140754200207513),(1365,1270064574820999191),(1366,15121510078609214046209153087049875460),(1367,8560329699376322068646),(1368,9445872506752915431611),(1369,4169428083103199060041),(1370,995415378645057725),(1371,4685981958111276793929),(1372,4683302148164768178864988335905138314336845828),(1373,235851553144912),(1374,409875400551432265),(1375,9298239993616939147348),(1376,1080992566852010065),(1377,118210252169369),(1378,1585318751988457545),(1379,193528073011292),(1380,140754200223897),(1381,140754200223912),(1382,3137851),(1383,186923084324937),(1384,1585318751585804361),(1385,16644915299),(1386,14499559723433250127876),(1387,1085496718383702214),(1388,4665484111257146049489637166866516),(1389,13355938164155175510058),(1390,202317723713613),(1391,12618644930687499223127),(1392,193520355418141),(1393,188025011888150),(1394,1477227411921223688),(1395,572013783364001862),(1396,628946083992616211584568279090),(1397,186923151433747),(1398,186923151433757),(1399,1540282755445907475),(1400,6752301057431852834952),(1401,1053968770869780564),(1402,196271215050812),(1403,972864391199506568),(1404,208915598630971),(1405,136353267695774),(1406,1153061708514443471),(1407,1788109377342349382),(1408,963877533245440151),(1409,1135024768069378134),(1410,1558297154224087069),(1411,22817710109),(1412,202317723713581),(1413,28253675570),(1414,188026622558295),(1415,563001636642488379),(1416,563001636575379515),(1417,109962437992529),(1418,99140403674553782354452548),(1419,17047027771),(1420,194072191795292),(1421,1711436585461317677),(1422,855784545655709849),(1423,229255355883570),(1424,1720444884228071486),(1425,22951944199),(1426,27716837426),(1427,1603343596932210761),(1428,202317723713553),(1429,1715933587817988176),(1430,9372026984762365960366),(1431,572019282264440900),(1432,1896072074280755273),(1433,117661368910023),(1434,130304812990620),(1435,1715923141249425482),(1436,231453036691478),(1437,1085496718383702182),(1438,927845989125267614),(1439,70125667436420724566597785),(1440,9187518980837935972488),(1441,1121527164602491046),(1442,1148544913002586302),(1443,1544791303614152742),(1444,3800470679781103681558),(1445,208915598639149),(1446,5829873772956795175048),(1447,14966595740),(1448,1144046261109653599),(1449,193524851785820),(1450,25569280050),(1451,72543150109230114643353709),(1452,1724175665335251888982071854546948),(1453,136903694819497),(1454,136902687924377),(1455,75264229494198190269325506),(1456,57430728687677284016644146),(1457,1153061708111863998),(1458,1058448727910678691),(1460,25502392405),(1461,1751954682080706564),(1463,1071986469458370735),(1464,208915598770235),(1465,12175256455500821782597),(1466,463922444504735794),(1467,115465181766875636000587867),(1468,117572721930475793989894150),(1469,1076464777096978586),(1470,136904701575337),(1471,140754603065439),(1472,1148547110146531482),(1473,1058450378587496602),(1474,1148518521434792089),(1475,8781695141206178521257),(1476,64080669371927710689116244),(1477,1531292598890307604),(1478,1711436583985127484),(1479,1035928530884771990),(1480,1148548761762881719),(1481,1148550411768807614),(1482,131954214576300),(1483,1148547112294277310),(1484,1062978720179380399),(1485,186922681532453),(1486,13135613058236281331780),(1487,1148524568480202803),(1488,208915598770268),(1489,119860459299015),(1490,69826371141691),(1491,1148547113099509926),(1492,131954080358574),(1493,1720444884026613847),(1494,2292105426830165765949484571869188),(1495,51683221217309),(1496,4685968447312394436646),(1497,23891640325),(1498,626463553862685261213461602450),(1499,4650225346454036132294450151119633031211565060),(1500,3137883),(1501,1541626553378140289119067767357444),(1502,227055460081734),(1503,1062978718233223331),(1504,1139541563380416668),(1505,71939794188745597435625671),(1506,1711436585461702741),(1507,136905372664009),(1509,563012082405703748),(1510,14462751801482010001480),(1511,1153061708313092311),(1512,77380661380312225830854819),(1513,628930063954438724548272832666),(1514,118478825850720236066701318),(1515,1153060609002922204),(1516,138554573144173),(1517,117269973957713831009583108),(1518,77380661222659848177696918),(1519,8781695141206715383966),(1520,9408884439712907468966),(1521,1085494517682479270),(1522,38387453520385336194818121),(1523,76775645036653652596768914),(1524,1148557009375428795),(1525,208915598811227),(1526,1139532216055341243),(1527,1148557009375371451),(1528,76775312801574203954585758),(1529,1035945570563047519),(1530,72544330885506665060581539),(1531,139101912670395),(1532,1153061707843092655),(1533,70428452352197786550681769),(1536,127005875314838),(1537,77380661380285835404099735),(1538,4685968442364458041376),(1539,9408879922918737649830),(1540,140203236188335),(1541,229256563884123),(1542,8855482086162989105288),(1544,8523364145386782736542),(1545,77380144857964063808143528),(1546,1076489519061254295),(1547,131406606360739),(1549,8818588629354134683806),(1550,1148531167764930743),(1551,2804103275730471821316),(1552,4612194984015260459076),(1553,1148557009375551710),(1554,62129588174898),(1555,102815747006615),(1556,77077802709064273244840082),(1557,103371644043211582743494740),(1558,954873079749312593),(1559,11585672273255928922138),(1560,9298276037814302441540),(1561,14020660531782445645949),(1562,1144052858179518559),(1563,12544930000984536490052),(1565,127006345191599),(1566,1148531167496429731),(1568,990912328102305951),(1569,129758144225455),(1570,115461787800176899405111358),(1571,14698274978),(1572,16644792482),(1573,8855473085557985108026),(1574,3800470683630535516210),(1575,76776087785534669865943166),(1576,8855513644349823606946),(1577,14698537122),(1578,594283158134536328401124917446),(1579,14020606488586916700220),(1581,120409543688351),(1582,58639396266423068233318546),(1583,76775977100566077822804142),(1584,77380661411839073765253303),(1586,1711499812279394396),(1587,1139532216458059970),(1588,14094366432287129591914),(1589,1720444883825385531),(1591,1035930177400258623),(1592,1153061708312797359),(1593,9408974521053518610622),(1594,9298240003518248247380),(1595,1080963974650896487),(1596,995415926924337325),(1597,1135023666812919866),(1598,138551150026908),(1599,71637046152936537535758494),(1602,106663500800151),(1603,12544921005885680861252),(1604,900822188578897983),(1605,927842140230459543),(1606,1135033556780425301),(1607,1135039055009652821),(1608,1135033564162474077),(1609,138549740150869),(1610,139650460467368),(1611,68725651447876),(1612,927846539149631651),(1613,17047175336),(1614,1144051210188021946),(1615,12618608891987896352790),(1616,208915598811243),(1617,9298122893429356421191),(1618,1153061708514418895),(1619,140201558532283),(1621,1414199006632304682),(1622,873798943896707223),(1623,3137899),(1624,111230030895653536008077418),(1625,1153061708514123951),(1627,103371644043204984734203962),(1628,972882533544042632),(1629,140204377104559),(1630,1071985918628978861),(1631,1080995317913796767),(1632,77380661411839072489955511),(1634,1153061708514181295),(1635,1148548761762848943),(1636,886437612311621326649788153914),(1637,1076488967493869762),(1638,1860115304400879675),(1639,563009333626576946)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2314786,get4 s2314786 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2314786 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x292e43584a715d1 0x275c525808f102d 0x3360668b8e95d3 0xa9c61e89bb171d) (w 0x171406b841496cf 0x4e41eb8b6d817e 0x114c5b382a913e2 0xde445e80450b4a)) (q (w 0x18042fe821509ca 0x44c0b3893f0d9e 0x8542c386bc8b4b 0x1b624f8c5fd054e) (w 0x2f40bc84c71472 0xf5c36e83cf0fee 0x16942788a6313e2 0x24fc367854b0c02))) (q (q (w 0x2f63f6811302ce 0x1b3c2ee850b0861 0x2f43f545a58c02 0x2ea40f48c5c817b) (w 0x2a3c54080d9001a 0x8542c383d5112e 0x31424f8c8a708a6 0x85445389f103c2)) (q (w 0x17f415384e70d9e 0x7860b381130c02 0x26140f680f50a89 0x17742f083d707aa) (w 0x44c30086cf03c2 0x289207ac16709ce 0x20dc42382db0f96 0x22a440241e190aa)))) (q (q (q (w 0x20340f088071012 0xaa409f85a50866 0x139c1e780f50e36 0x8542a580bd09d6) (w 0x24fc36786010bfa 0x2f61e4811302ce 0x21c207ac46f1545 0x44e410886f0b52)) (q (w 0x212c42680f5107d 0x59e25386aa81eb 0x1f9c0f0cb551305 0x3d607a881a8b4b) (w 0x1692230c4610b31 0x2bac3e34599844e 0xa54353895d0502 0x179c49387150ad6))) (q (q (w 0x20a423785311306 0x1ce43d3881d1056 0x11840f7453181ea 0x30ac20987d883df) (w 0x11bc3b4872112ba 0x17a230c84d1606 0x118407a45a583d2 0x166429840f59036)) (q (w 0x11140f78413094e 0x129c5aa40f581ea 0x89c222898303df 0x171a230c82b109a) (w 0x166c05e846101ea 0x221461a89a281eb 0x44a07ac0f51052 0x3d61e780f51922))))) (q (q (q (q (w 0x333a089c4130b8d 0x2f42e14461844e 0x3d607a860b0b33 0x3d607a86050b31) (w 0x1f620f0c44503c1 0x1fc404885998226 0x243c11b83de8b53 0x18940f08227104a)) (q (w 0x11144c187150d4e 0x129c07a80bd0b52 0x1f7c089883283c3 0x2f40f0886b1452) (w 0x1420f0c3cf01ea 0x8de437840b0826 0x3d405e85c70fce 0x213207ac1e11096))) (q (q (w 0x1c742ff41e1957e 0x2bcc4888c568b53 0x193406146ab84de 0x1ce625786fa8e37) (w 0x2f43e5c6010b85 0x181c2e1493f81ea 0x3d607a80bd1347 0x292a4f8c5190dad)) (q (w 0x2142525c825044e 0xdd42a24a81811e 0x289c56689e28a8b 0x23844554a278522) (w 0x28cc1f986870182 0x213457484a705b6 0xedc42d887105ea 0x2f43f48113107a)))) (q (q (q (w 0xfce49f80f510fe 0x1f542aa84a71749 0xfcc07a87df0fc6 0x171a455c0bd0226) (w 0x25443da4abf882a 0x257414083e10636 0x1c843dac6a70d16 0x20cc62283b705b6)) (q (w 0x1e144218c6f17e6 0x292c540808f0e9a 0x24fc07a83f31156 0x25c0d740f5879e) (w 0x22040f7866e87e7 0x3d4424822710da 0x2a0f7c0f5104e 0x204c455c6031982))) (q (q (w 0x31ac441493f81ea 0x12bc34d871f127e 0x3d44368875044e 0x11bc527495183de) (w 0x3d44a888269497 0x2aac577865092a3 0x12c42598c2f15c2 0x191433887a915c6)) (q (w 0x1c8438f872512ba 0x89c13682910ed2 0x212442b88830ec6 0x2b363ab878f10da) (w 0x7bc4a88c23082e 0x15ac2f641ef81ea 0x7bc413456b8526 0x146419541ef81ea)))))) (q (q (q (q (q (w 0x21ec43687c50f1e 0x2ba62ab888e92a3 0x5ee2ac817b098d 0x11c4579c14d093d) (w 0x53424d87c696cf 0x5fc1528c0c8937 0x1ff401f8c4912d6 0x105c56687e51026)) (q (w 0x2f60f780f5017a 0x24220f7c3af0939 0x1f1e113844516aa 0x18cc447817b0c21) (w 0xd8c5b94bc98c6a 0xd4e03f835296e7 0x1bfa0e4c3630391 0x162461446ff8986))) (q (q (w 0x1db6125876c97e7 0x2d5a4eec43513b9 0x12cc0bd4b578022 0x2ebe2238bae82f7) (w 0x2fd2200c07b0801 0x16341844bf5837a 0x6e00d8c1e8613 0x2b9a08cc13d0231)) (q (w 0x2ed40824ae785f2 0x24ee209893a820b 0x2eda24dc0850935 0xdd45d14bb5803a) (w 0xf9c10685151886 0x17e4246819709ae 0x16045e78b63124a 0x1bfe2cd86fe976f)))) (q (q (q (w 0xc22200c1470801 0x21400d4309854a 0x33600980cc8037 0x3112082c0130209) (w 0x24fc5664bcf8bca 0x24fe20b80f5104e 0x1a2448988f31739 0x24fc43d82db1466)) (q (w 0x20e417a88491102 0x21b442b8827017a 0x212441387c701ea 0x5c446e40bd81ea) (w 0x2b5457648dd8a52 0x24fe54888dd0c6a 0x3d443684a70179 0x3d614789e2817b))) (q (q (w 0x89c2e58b551865 0x2f4460e8b88973b 0x1fc25c4c571122e 0x2e244034bd194ce) (w 0x1f1c30285710bf6 0x2e265ce84870912 0x118c4268a9b0ed1 0x2e2454dc7c7044e)) (q (w 0x17ec15288029713 0x122430286b50afe 0x2e2463d8531090e 0xf02298c5cb0b36) (w 0xcd419c8bc306f6 0x299c01f82d30be2 0x2442d685ef0826 0x211c2e587f10a4a))))) (q (q (q (q (w 0x89c29886ab0fb2 0x24654d87c7090e 0x1a9c1bdcaeb0655 0x27042e887150c4a) (w 0x2ebc13d87a70ee2 0x14c4048881b18f6 0x25ba048c4630b96 0x2782298c4e50826)) (q (w 0x1aae3f885ef8c0e 0x212a4e0c5ef162d 0x3332355c0910d56 0x13942e14a9b97ae) (w 0x10542e24b898c0a 0x2e263028b89173b 0x2f0e42c8c4d1075 0x1b343f782db1339))) (q (q (w 0x17745eb8a9b0a2e 0x10cc4e587ee933b 0x1aac5e18605133a 0x1fcc2318091044e) (w 0x2e242988bc30bde 0x2f4048822708c6 0x17bc44588848d57 0x24423186ab162e)) (q (w 0x139453246ab817a 0x9e4898026933b 0x206435782db1396 0x181c3ea899d196e) (w 0x1aac40e88291036 0x1aae05e809108c6 0x2e744cec4eb0b85 0x2a6e2a6884494cb)))) (q (q (q (w 0x2e263008a650fe1 0x14642ce8bbd0ddd 0x3c38246ef8a9a 0x201c48b800d177b) (w 0xbd4377884507aa 0x20fc5e88c2d105a 0x2e243008489090e 0x1bbe048884b08c6)) (q (w 0x104c5c4cb5b0fe1 0x1c8433a8bc3905a 0x1bbc42687690fb2 0x1f4233ac463108e) (w 0x2443f3860114ca 0x22fc40246ef817a 0x180440887eb14ce 0x8dc2e34a65902a))) (q (q (w 0x9c35742e585ca 0x20dc16d89891396 0x4400786ca804f 0x60c5b046cb801a) (w 0x9c45f86cb054a 0x180453185c309e2 0xb961138a6505ca 0x20bc532c54d13e1)) (q (w 0x202448b8a6310a6 0x215442c86010e0e 0x121c24486ef05ca 0x1aac33a809108c6) (w 0x15545d242e5817a 0x296a377c7e90fc6 0x1e5424b81450276 0x2d86209803f09d6))))))) (q (q (q (q (q (q (w 0x222c43f88bf1079 0x2154540885a974b 0x2c5c3778b61174a 0x1aac33a846305ca) (w 0x27dc66442e5817a 0x200c5318917196e 0x121c24486010d6a 0x326a33ac82908c6)) (q (w 0x20ac412808f16c2 0x1aac17287d50cea 0x3312047c0bd0122 0x445de40918c0a) (w 0xa9440642e5801a 0x299c41946758122 0x1a4436687f7164e 0x1ad648b880c8d57))) (q (q (w 0x180435c86ab10d2 0x20843ef87c710de 0x1ae4421867510d6 0x21c233ac489090e) (w 0x208423186751116 0x16c2047c0bd011e 0x2a521dfc5b7077e 0x1a9c4ae83ed0712)) (q (w 0x1d344c18715161e 0x118c4378c8d1042 0xe2625388511086 0x180435c86b50db9) (w 0x19422d8c4870912 0xb045778aab02c6 0x2b8c1f6825304a2 0x1c8438f895d0ce2)))) (q (q (q (w 0x21c46378769175e 0x20841c4826d0b62 0x1e14421874d10a2 0x105c04785bb094e) (w 0x1722047c0bd08c6 0x3184409416389ce 0xb0645a857f0c06 0x223c1478131185d)) (q (w 0x1b3417c83f1127e 0x189c33988fb0cae 0x1d5c32286550df6 0x215c436878f0f8a) (w 0x7c4413826d044e 0xb0443d8463116a 0x105c56687c71102 0x23c4248827017a))) (q (q (w 0x23e047886d094e 0x2cf205eca0713d9 0x1c82160c99d0bea 0x5e40d04137826e) (w 0x31dc40a43898516 0x1a7c28f89fc8b63 0x340088b9f0dda 0x255425e82a30dba)) (q (w 0x16de30282e90bfa 0x2c8c09786170771 0x1ea454889cd11fe 0x1c5438c86a712ba) (w 0xee623784451306 0x26cc2ddc969133d 0x13be277884504f6 0x18dc1a2852309fd))))) (q (q (q (q (w 0xfb417b86190d2a 0xa8c2db87c28b93 0x16de30282e90bfa 0x272c35e85310d95) (w 0xb9400787070d3e 0x25dc3e1800d0d72 0x32942db84630912 0x14c604782e90c0a)) (q (w 0x20f42dbc413178d 0x1a9c61b82db0fd2 0x213422289830e2a 0xf5c2a187048c2f) (w 0x249c4d9828b0a96 0x6f414e82c68ca3 0x145c1eb869f0366 0x1c7c48288931306))) (q (q (w 0x13bc40383d50ca2 0x185c047883f1086 0x126c24f41b38a62 0xf94575856b093a) (w 0x257414088f10f52 0x1c5438787190d4e 0x126e23784451306 0x179c145854b0a85)) (q (w 0xa4c1dc44ef8bd6 0x2734575892705b6 0x1a9c14088f1072e 0x32444c187150e1e) (w 0x14c430b859b0936 0x276c41743b98366 0x1a9c3ed85b70c2f 0xee458189830e2a)))) (q (q (q (w 0x16dc41d41b38366 0x30d442c87e71396 0x1c0464c82428773 0x257405d80c107aa) (w 0xf5438040bb87ae 0x1c84525887709de 0x23c40a83d70176 0x216461a886f110a)) (q (w 0x314a05dc5310366 0x235403c465191aa 0x19d61aa857307aa 0x8ac4ae86e30b91) (w 0x239c390871f0452 0x19d437e88770bce 0x105c1dc844307ae 0x1d6c4428385011e))) (q (q (w 0x21bc25387c90f26 0x212c42c8c35175e 0x2ee05d85310366 0x177a0d9ca8504c9) (w 0x11442298bf70a7e 0x2ec1c2c607009e 0x1743dc40bb811e 0x8ee11d890e8773)) (q (w 0x1a9c2128a93121d 0x14942ea87150c4a 0x1f3443f844504f6 0x1096438884d0f2e) (w 0x1fda24dc49b13a1 0x1f7c419853194ce 0x126c4358a290b93 0x1096305842518ea)))))) (q (q (q (q (q (w 0x191446e8a911775 0x1c8431286a70502 0x18ca24dc4a70bce 0x15ac240863f1612) (w 0x1b1437987210856 0x1206253899705f2 0x2ebc4cb82f70935 0x21f42538885186a)) (q (w 0x1224160449b9046 0x21144168b91172e 0x131c45082f50a96 0xa7c03781791262) (w 0x1c544f487f1100e 0x19d6253883f112a 0x19461aa85870ca1 0x6ec5f983570a29))) (q (q (w 0x19d442346ab8b12 0x1fea33ac08f1086 0x104c2e386b589d6 0xb6c3f188370d73) (w 0x2d5a377c6a7139a 0x62380c2a10546 0x3f41eb89b507aa 0x2d5c2c48b6e8e0b)) (q (w 0x145c32887010e0a 0x1c544d285d510e6 0x1bbe647827b0dde 0x1a9c312823b07bd) (w 0x2d743ed423b888a 0x1c161ea8c5a8e03 0x1bbc292823b0e8d 0x171c27587f68477)))) (q (q (q (w 0xb6c41986ef8826 0x1c5435389cd0fbe 0x21ac13d85250baa 0x19d4047823b1922) (w 0x26d4382423b8176 0x3fc5c045d581fa 0x8dc59f46758d56 0x1ffc17584eb0fce)) (q (w 0x21dc4578a0305a6 0x1894437887d094e 0xa8c2ea423793d2 0x194433a87c30d57) (w 0x23840fc88a08e0b 0x23e40e486a30a06 0x1a4c0598baf160e 0x129c44787910cc2))) (q (q (w 0xcaa0e4c3af0a9a 0x7e400084c712ae 0x1a641a28503035a 0x18ec02682f70cca) (w 0x11c45d78661932e 0x86c10c83af0392 0x1bcc56e859f0b3a 0x2f6411b854d0dca)) (q (w 0x129c028870510ee 0x1d6c3c987c910fa 0x8ec42c886f1096 0x2ec047824b082e) (w 0x1e4c3e4849a80a3 0x2164437884b0eb6 0x14605d8051084a 0x2534416899d0fe1))))) (q (q (q (q (w 0x8de4f4883f108a 0x30b2110c2210bb9 0x1fc4379859d133a 0x211c422854d046e) (w 0x1f8a11bc6011086 0x12e416d883714ce 0x1f4211dc6250ff6 0x2012212c99d14c6)) (q (w 0x20d4450817900de 0x180425c82db084a 0x21a459385c8884b 0x18944f4823b084a) (w 0x1b3a11dc6dd0c02 0x10962318a0f0a96 0x9e3008027106e 0x21ac013899d0ff5))) (q (q (w 0x722013c6dd0c02 0x167c2ce821b0432 0x1f843b3849b8a9a 0x16722e4c8ff0f36) (w 0x1e6c3f0854d0392 0x7d42c888eb11ba 0x1a8c35488e11166 0x20d22e4cb670b92)) (q (w 0x1cf43ba87ab0936 0x22a45b385c914ce 0xb40178b488937 0x126433047058062) (w 0x167c2ce821b075e 0x1c143d588350a9a 0x22fa330c4470886 0x8642cf4425884a)))) (q (q (q (w 0x20d4330854d0e0f 0x180424d899d0e7a 0x16742a687f88937 0x172653185c88cc3) (w 0x8640d680010655 0x7e426386d91226 0x1a6433283450a06 0x86c17b804d0c76)) (q (w 0x15342cf89970e62 0x1c1424c84470ff2 0x19841d783b50112 0x7e42e487ee83f3) (w 0x7e630084250936 0x2c52195c6011339 0x1b542fd868f053e 0x27c416d8b270a96))) (q (q (w 0x1fdc300832b1066 0x1bcc01381f910d2 0x92c11d86c50dca 0x1fca013c2370dba) (w 0x214c532882f133a 0x1804013885110aa 0x2ec20b82370dba 0x18041108ab10a2e)) (q (w 0x2532013c051011e 0x1462a683b71422 0x1fc40fcc4eb0b31 0x2134423855515b2) (w 0x88605d80271086 0x8de27581130fc5 0x25744c4823b906e 0x8de05d82368657)))))))) (q (q (q (q (q (q (q (w 0x237c18b81d5154d 0x1acc489868d0972 0xfb416d8ad10d5e 0x1b1411b834b106e) (w 0x129c3e087530656 0x8845a88baf10d6 0x2ec3fd80bb004e 0x5e412287d283ab)) (q (w 0x155406089e91492 0x25745ae87e915c6 0x244c479893e846f 0x4bc3968480862f) (w 0x1fa42378555175e 0x9c11b86c516ba 0x129c11081d50e0a 0xcae17a8a32846f))) (q (q (w 0x3040bc82451009 0xcac41e8ae3125a 0x1096345895d13d2 0x24fc4d58bd51449) (w 0x1a1c48988f311c2 0xcac23684710d12 0x1d7c3e6883d117e 0x1202195c4a70e0a)) (q (w 0x2ebc45f812f0e7a 0x1b14195846f0aaa 0x1c140138237084a 0x8de253822103aa) (w 0x2b8c06082450fd5 0x27a4496817912ba 0x1b1409784808657 0x15545d7832b084b)))) (q (q (q (w 0x8dc4a3880108de 0x129c11080270e0a 0x2d743ef423783aa 0xb6c3da432b9066) (w 0x17b415a85a08903 0x86c29489ae856b 0xad42ae855b0f4a 0x1c8421584a3029a)) (q (w 0xedc24086c50de6 0x2ebc3c2874d0656 0x128a195c87108de 0xcac3fb4481829a) (w 0x88401381d5046e 0x1fcc380882e83ab 0x18bc01e423783aa 0x1a2c18d83dd15aa))) (q (q (w 0xcae16d83b70d4e 0x1bcc36282b50945 0x74c5d642b58e42 0xad423a8473111e) (w 0x1b1437985a10432 0x149c294832b03a7 0x155411b83b70dae 0x214442d8855094e)) (q (w 0x7543a287b30efa 0x9e11080bb004e 0x14ac1da84491461 0x112c2248bac8177) (w 0x88615185fc83ab 0xbdc1c942378912 0xedc5d685a08657 0x126644e81c08727))))) (q (q (q (q (w 0x126e3468aff0c85 0x3644dd84230e05 0x7860f088428847 0x293a281c239097d) (w 0xa2c5d8452b8d92 0x172627585c08b33 0xa22317c0c912a5 0x7ac0bb466183da)) (q (w 0x7a60f4817683d7 0x20344088a651009 0x178c1c18bf68d0f 0x1b74343880e8d93) (w 0x1c0614d89808d0f 0x1c1628b85d91415 0x2d6a396c687100d 0x33408f4747880e))) (q (q (w 0x1ed62758964819b 0xcdc19a83770781 0xdde4c18814866f 0x1f4a3dcc9830fcd) (w 0x266a411c4e712ca 0x173e2e885cf0a3e 0x67a445c4e712c9 0x15220c1c21f0306)) (q (w 0x9a10fc05b00b2 0x16c44064027879e 0x4d43f145b1902e 0x274442848af8fbe) (w 0x9140cb824291c3 0x6dc1ea807691f3 0x251e134893f87ae 0x88c0ed81e504c5)))) (q (q (q (w 0x88e52b85ea83b7 0x1402471c4a711c5 0x26ec47c494d895e 0x134a4a9c70111f3) (w 0x134a4abc30d006e 0x229a1d2c4d1074a 0xe74267496998f2 0x23444ab49778742)) (q (w 0x133a4abc4e1061a 0x255a4c0c4d30f62 0x1b5a4d5c3d707aa 0x201c402880f0952) (w 0x26ae4d5802693a3 0xd442f1825f0861 0x67a12fc8cd0a72 0x165410485c70646))) (q (q (w 0x2f9c468818109a2 0x13841eb825f07aa 0x8264b480271356 0x135c0df8169058d) (w 0x10bc0f586c88647 0xc8c2ca89470f12 0xf5418682e717ce 0x97c1eb82090786)) (q (w 0xb1c5ef48cd804e 0x62e268818b02d2 0x1e24131828302ed 0x2f9c0c58595127e) (w 0x97c46684df07aa 0x826104802707ae 0x211212fc9d11021 0x25a410442c78a9e)))))) (q (q (q (q (q (w 0x1f0c04680188413 0x161400782e50d96 0x6fa046c30d037e 0x161400748cd9836) (w 0x137c46680390a86 0x9c2ea83d5011a 0xe0c2d249ab87ae 0x1e2407c842f04c6)) (q (w 0xc8c2ca8947127e 0xf540138be705ce 0x8244d5854107ae 0xf5418643c38786) (w 0x16521e1c3c3085f 0x169626984cf0426 0x24fc07c8c7d04c5 0x62c2ca8789128e))) (q (q (w 0x137c2d282ff17ce 0xf5c01389ab0786 0x4404643c38412 0xf5c01385d51732) (w 0x10a446185948f13 0x9c1ea8be70646 0xee41eb8789085e 0x2332217c2090786)) (q (w 0x2e64008800f0072 0x16522eac3d70baa 0x2f9c0c5842916f6 0x137c2ea85a505fe) (w 0x9c1e183b9085e 0x1e2104c20907ae 0xf5c2c183d50a86 0x25f446887ea8773)))) (q (q (q (w 0x9c217c0790787 0x170a2d2c20907ae 0x17561d28a5d0bb2 0x138426682410fd5) (w 0xe641ce86c90baa 0xf5c03c82e70b4a 0x9a2d2c0270412 0x6343f543c38786)) (q (w 0x98c63e81010302 0x10c407c805f0362 0xf0c1cc839d0706 0xf5417383d700f2) (w 0x9c10483b90a82 0x6ca080c3d50b4a 0x40608089690852 0xc0c1eb83d5085d))) (q (q (w 0xf3c10480270202 0x233462f808c8203 0x9c62380390e26 0x26dc41a41b387aa) (w 0x134a104c82f106e 0xf54173c0370072 0xe661eb802709b2 0xa2402d81251159)) (q (w 0x15bc07e889d04ca 0xe644b8818b001e 0xa261c2802709b2 0x201c222844d0c2d) (w 0x20542e787150d4e 0x111416d831c8733 0xe64426883d110a 0x13640ed89c90a2e))))) (q (q (q (q (w 0x63452e826b05d6 0xc1c03c85430302 0x15e41d28761099e 0x1364144807d00fe) (w 0x4041c283d7004e 0x9141564101879e 0x311c01a803700ea 0x225a01bc3d707aa)) (q (w 0x6f42f1826701f2 0x17a20edcaa1084e 0x146425484ff195e 0x205c408880f0a9e) (w 0x2fdc22884310676 0x3264145816904ce 0xa26080803703b6 0xa2218ec2150b29))) (q (q (w 0xc74268819701fa 0x404013803703b6 0xa2627087ea83b7 0x9c01b8c9903b6) (w 0x232426840378202 0xb9a0edc981032e 0x6ca1ccc3d507ae 0xf541eb83cf00ea)) (q (w 0xf5c5f341b3806e 0x6ce01381b307aa 0xdde40a89d306ed 0xdc1dcc60b0b85) (w 0x132c0f4816a8787 0x23407e826717ea 0x4c01b81bd079e 0x137c27081b3002e)))) (q (q (q (w 0x321a046c0270786 0x189435382db164e 0x88c38a8b510942 0x5a4133826b0b9e) (w 0x1fc40df84d701fa 0x313c35b83cf061a 0xa2c046831d17b2 0x4040d980170026)) (q (w 0x9c1e184df09c2 0x2366298037806e 0x2fdc0d8c1b104cd 0x27120d9c451114e) (w 0x10c218ec3a1073a 0x7ac2f141b38366 0x98412e842902d6 0xe94270831d0366))) (q (q (w 0x1fc03e82ad031a 0x4040468027006e 0x7ae2c188d48367 0x23c41ee82db0411) (w 0x173438a870f0d4e 0x313c3f886b7088a 0x137c1e781eb17b2 0x63418e83a509c2)) (q (w 0x1f40808027055a 0x6cc046803700fe 0x2361aa81ea806f 0x9c01b84d90731) (w 0x88c23788088367 0x9ac1e78817102a 0x3e464c851704ce 0x6f43c1808d0a1e))))))) (q (q (q (q (q (q (w 0x9c080828b0ade 0x2360d98037070a 0x22b40f5c05b1505 0x24141bb4209950a) (w 0x152c40b85e90e3e 0x824133816909a2 0x76c07e808d0516 0xdc1c2802709b2)) (q (w 0x2360d981011932 0x23403e8bf10749 0x136408081b312e2 0x20d201bc027006e) (w 0x211a046c8370a9e 0x6345e94101858e 0x1fc03e8c53085a 0x6ce01b8027032a))) (q (q (w 0x1e1a12ec49904d1 0x76c10a84df061a 0x6de00781b704d2 0xdc1ea83cf0e85) (w 0x2d7c191426187ae 0x51c4da85950316 0xf3c21681b700f6 0x6cc1eb8261002e)) (q (w 0x133a0d9c037004e 0x20520dbc3a3074e 0x179c38f89050b9e 0x21e422f8884855b) (w 0x9ac0d1854b055a 0x9a44da818b147a 0x3f40a3814514f2 0x6dc1308971001e)))) (q (q (q (w 0x9c0d984d9070a 0x179a01bc03708c6 0xc1c26741b3941a 0xecc00841b78b16) (w 0x9c17381b703b6 0x2a1413341b7806e 0xdc45a642618862 0x25dc55f826101f2)) (q (w 0x1d8402281690d9e 0xc2c06983a50302 0x9c01b858b099e 0x1fba130c1b7001e) (w 0xa841d942ad947e 0xc1e25489f0858f 0x642a585810dda 0x441f382e50d96))) (q (q (w 0x9c01b82c718a6 0xc8e01384df07ae 0x1f8c3f884450559 0xab6022811f0ffe) (w 0x1b3c2df83cf01a6 0xc8c007858b1246 0xf5c13084e109be 0x34e01b8027058e)) (q (w 0x9c623801105cd 0x98601b80d3090e 0x3c25e858d0315 0x62c1eb82608317) (w 0xdc0698487004e 0x1e1a069c0270512 0x5c007830d0b1a 0x108c2c6827c8317))))) (q (q (q (q (w 0xdc01381b7090e 0x302421141b781a6 0x9c0db8323090e 0x1ba0dbc03701a6) (w 0xf5c0db4261831a 0xdc01380d304c2 0x6de2bb8bde81a7 0x136430282e9194a)) (q (w 0x34e01b802701a6 0x2954300820904c9 0x122415180fd046e 0x9c01b80d300fa) (w 0xba62c2851481a7 0xc8e4bb82cd1301 0x61c1b8c7bd1489 0xe162c1870c86ef))) (q (q (w 0x6da1cec5850309 0x10342e441b789b2 0x108e27387ea8787 0x128a213c4f10b85) (w 0x10442e34429943a 0x26bc23881d4885b 0x1bc41d684a3094a 0x203a0eac3b70d86)) (q (w 0x122400843ad8a9a 0x29fc19b442f890e 0x117e0c38c0c889b 0x2fe224ccb130b39) (w 0x26f424c44a1854a 0x16162bb88c68a83 0x16a22d2c60513b1 0xb3426745a98b16)))) (q (q (q (w 0x21d428f88808b93 0x17562c58afa8b9f 0x126230bc58d0309 0x66c2ce44998dea) (w 0x21ec028886c8337 0x1ade41c885710ea 0x1ada003c0070bc1 0x1ade43a887b0a32)) (q (w 0x2cd20f6c1ed0a89 0x15162ee85e113f6 0x22044498b310e29 0x215c41c886d0b9e) (w 0x1d0e0a68bac8e1b 0x1e1e4298a251069 0x21a23c4cb911025 0xbd404147878f0e))) (q (q (w 0x2064512881c8107 0x1aae3558afa8f7b 0xd961b483650939 0x1a420c2c4e30309) (w 0xe345b943698952 0xda61b488268d23 0x21ba453ca191261 0xfc0c148ad9266)) (q (w 0xa940c482489187 0x232666388128313 0x13b2466c18717c1 0x121c2428c470316) (w 0x16d426844ed8912 0x1adc27686170b6b 0x1a443a744ed890a 0x163435b45058a0a)))))) (q (q (q (q (q (w 0x311a276c48509da 0x30b442346918316 0x24fe2718b868d6f 0x13b42c681850ff9) (w 0x19940d68504830b 0x4026863b0d32 0x1b8c4a8858f1342 0x15343e287571226)) (q (w 0x13b643d851910da 0x3040bc82491025 0x1abc36c83f11142 0x105c4cb84ed0a0b) (w 0x121442b8baf03e2 0x12bc1e4884908c6 0x92c43d886d0a9a 0x61443a808f0542))) (q (q (w 0x128a0c2c3c9090a 0xedc17889af0e86 0x251e27086168e87 0xf240c280270fe2) (w 0x275c28c86d092a3 0x1ffa4b4c7ef0952 0x2c9c459871716e2 0x25c63f78bd90fda)) (q (w 0x25c430084a112d1 0x180440a4969928e 0x26865ae87d292e3 0x25a426f85b50582) (w 0x122406989510b1a 0x6141e48027090e 0x9c4a387f88583 0xb060c282c10792)))) (q (q (q (w 0x9c16089470ff5 0x185a0c2c1850792 0xb060c287fd09ba 0x121416084630e19) (w 0xf2404781851532 0x1a722dac4850582 0xfb424e8b6705f2 0x1a9c4ae87a91522)) (q (w 0x11144d287150e32 0x215c43688491102 0x2a643c787c510ea 0xf242cd81f108c6) (w 0xc4424282c1030a 0x2d9c08a45b58b6a 0x23a08ac44515c2 0x12141e482c10b6a))) (q (q (w 0xefc18f896c8583 0x844103891909aa 0x9c048860509b2 0xf240c2857f0582) (w 0x24142824185890e 0x212442b887b178a 0x1a42160c8751102 0x1214244848709c6)) (q (w 0x6140c7858909a2 0xf2404788130ffa 0x63e0c28675090a 0xd943c881151635) (w 0x2b844e68b67093a 0x23fc412882918f6 0x145426f8a96822b 0x84410681db174e))))) (q (q (q (q (w 0x16242448487090a 0xe72106c3c9004e 0x9c3f8831f89c2 0xe760c2818f0792) (w 0x9c106897116c5 0xefe0c2818f0792 0x260426f8aa51031 0x7bc08a45b5904a)) (q (w 0x257447989050d8a 0x16d417583ed0d5e 0x1e9c412881d18f6 0xb42dc41158ee2) (w 0xeac515832e83df 0x27b424e82d3100a 0x1a9c4ae87a9139a 0x111448487150e32))) (q (q (w 0x20441e48027063e 0x2d8c300839d022a 0x63c013820d0122 0x12240f881850cea) (w 0xf242318485090e 0x2462428809077e 0x2441e48c09004d 0x2b1c1994091831e)) (q (w 0x61604888b4822b 0x2d3c05f80d70d79 0x15144dd800d08a6 0x2e9c0db80d30066) (w 0xe41e4802701b2 0x244007842f001a 0x61430084870912 0x1ea426f8114817f)))) (q (q (q (w 0x223438c86cb05a6 0x1f0c34f8711147e 0x2e9c00c86ed017e 0xe40c28027036e) (w 0x364006800f0066 0x122404882e5085e 0xce1e48463090e 0x189a01cc3c91091)) (q (w 0x32ec1d940918952 0x15fc45d40bf8066 0x23cc58384ec822b 0x153412589970a0a) (w 0x61643684af10f6 0x72458388fb0dd1 0x16742cf821b175a 0x223c18b86f115ba))) (q (q (w 0x14640c2847108da 0x1f143c787570496 0x616436887b0a9a 0x105c33a82a110ea) (w 0x23c01c80bf03e2 0x45405f83eb0792 0x2dcc3ae40398066 0x1c5c30f86e70d32)) (q (w 0x2f1428d846d08e2 0xfac43d82c11862 0x21d442487c50f1e 0x15fc46441159102) (w 0x23c33a82a1022a 0xfac01c80bf10da 0x7c401983c9082e 0x2fe1758a328073))))))))) (q (q (q (q (q (q (q (q (w 0x62a01cc03905dd 0x1fc62384d109be 0xf24013858d00f6 0xe401383b30422) (w 0xe61e780330792 0x1b2c37683070031 0x3e1728011001e 0x2124008c2db1071)) (q (w 0x4560c083a48033 0xe620c5c00d001d 0xfb20c7c4e3145a 0x61c60341c988da) (w 0x1a3c05f89c4841b 0x300436a80c5006a 0x8341ea8839164e 0x1f945c28afb0b16))) (q (q (w 0x130c01c87fd0596 0x204c43a83c91092 0x2fe0198a2110f6 0x83610d851d0b3d) (w 0x1ba0e4c2f90391 0x1bcc4f488a102f2 0x61428c82190b3e 0xa7c436887510ae)) (q (w 0x152c424841710f6 0x23c0198b911156 0x2fe1e48813017e 0x17e401c82370ba9) (w 0x61605f860f0066 0x82407e82a304c9 0x15dc3c4420981fa 0x1c3c1b48033030a)))) (q (q (q (w 0x220422288751306 0x61605f83c91092 0x183c2be820915f5 0x204c5c8829f0bfa) (w 0xcc1e48185011e 0x1aaa05fc0bf0072 0x61605f80390ca2 0x29542c082a707cd)) (q (w 0x8460568a5e8413 0x32f439d81dd09a1 0x204a11bc355119e 0xf2404780390412) (w 0xb0605f81850066 0x89c13680e1049d 0x175c519893d0d12 0xa2c41383c91092))) (q (q (w 0x15241aa85150346 0x135c17583031072 0x145463f887b03ba 0xd5453e8cbd046e) (w 0x16042fc82c100fa 0x2fc0c2808f14aa 0x23e1e780330792 0x17742f081ed1881)) (q (w 0xc3413887d2817f 0xf3c153892307aa 0x17f401386cf11ae 0xf2404780330c02) (w 0x3c26f84d2830b 0xe4006c00d01b2 0x152c30089231442 0x9c01986cf0b02))))) (q (q (q (q (w 0x3e0c283c9011e 0x211c35b819b0f41 0x114c5b640d9908a 0x11409c81430a8a) (w 0x1d40c288d101a6 0x3c51083d707aa 0x1b3c2c086010bfa 0xf2404780270066)) (q (w 0x114463383c1065e 0xf5c03a88d1017e 0x248c2fe8a2107aa 0xcc36785810c02) (w 0x6141e4808f004e 0x32007c3cf001e 0x18142a5858b11ae 0xe401985fd0bfe))) (q (q (w 0x3604783c9004e 0x10c42fb81170231 0x1740e18990817f 0x16fc0228245017e) (w 0x63418e83a51686 0xf541eb83e700f2 0x17cc00780270066 0x34c01c800d0552)) (q (w 0x1d8202ec3c9011e 0x17cc02e80bf89be 0x23c1e480270072 0x137c0ed405d801a) (w 0x17e40db854b0316 0x9c01c80331246 0x36006808f0792 0x3600683cf00b9)))) (q (q (q (w 0xc3426785bf0559 0x50c1ea83d712ae 0xf2401380330bfe 0x1814006807d001e) (w 0x15043ff405d811e 0x466166830c822f 0x97a08bcbd9022d 0x1d44be854b17b2)) (q (w 0x1742f983d507ae 0x181400683c9004e 0x1faa02ec00f011e 0xcc2ff818f054e) (w 0xf24013805d001a 0x2d743f54139811e 0x1740c5c7d3030b 0x2ce438a418f811e))) (q (q (w 0x3043f987ff1866 0xddc4e18a3d05d6 0x4e42f98399031e 0x34c013805d09be) (w 0x176047800f0792 0xf5c4ab81170ff5 0x342a5807d07aa 0x1742fc8577001e)) (q (w 0xf2404780270066 0x3644ab8c92822f 0x310419d83d507ae 0x152c03e81170866) (w 0x9c2fc857717b2 0x34019805d0bfa 0x2a7c1e4808f001e 0x23c1e4802700ba)))))) (q (q (q (q (q (w 0x16a4013400d879e 0x133a02ec3c901a6 0xf5402e830d0512 0xcc013800d0b02) (w 0xe1202ec3c9011e 0xa9c1aa8a7d18fe 0x1faa06cca550412 0x137c2688c5b0302)) (q (w 0x36415483d500ba 0x29542c0800f0b0a 0xe40198027001a 0xf3c1e4808f01a6) (w 0x3e14f85fc801b 0x1fe43f78625164d 0x178a019cb710e2a 0x9a01cc9750b4e))) (q (q (w 0x6c252405d96fa 0x23cc34686c30636 0x26a4559408f8d52 0x238442d40d990b6) (w 0x29bc21a8864822f 0x218400488548273 0x4e609c83de831f 0x21d2014c00d0051)) (q (w 0x66e43d886d1142 0x125a0e1c38108b5 0xbf20f6c491001a 0xfc41f685b90006) (w 0x7b2001c61f0d0a 0x25dc1ad4209828a 0x93e0608c00846f 0x300427080d51819)))) (q (q (q (w 0xdda12fcb7d030e 0xbac3dd42ad89c2 0x272c5ae88368583 0xb3621a846510d6) (w 0x112172c4e10b85 0x10d442542ef864a 0x1fa217eca6f10ca 0x32408f430d96ba)) (q (w 0x219c21a83dc862f 0x213435384c3004e 0x20045a08816863f 0xf8201dc03b02da) (w 0x149c2948b07132a 0x21c401d839511be 0x1d7c1db831f0636 0x1a2c35387cd0f2e))) (q (q (w 0x191c43f8625109a 0x17bc442403b8622 0xec40083dd088a 0xc44323884d0d4e) (w 0xc7e2938bda8077 0x296201dc03b1105 0x2082192c439017a 0x202a1aac825126a)) (q (w 0x9bc2e9435b88d2 0xe0616d883a86d3 0xe16432851f10bd 0x20521cac7651109) (w 0x604557439d8f1a 0xb9e1ea83d705ce 0xf541cc818d155d 0x216421c884e874b))))) (q (q (q (q (w 0x221423488648767 0xf062348aa2877f 0x203440b85551319 0x10be55d872487cf) (w 0x119440b800d1015 0x26425a445b88de 0x8d45b5869a88db 0x43c1b5863308da)) (q (w 0x2e342e683dd03ae 0x1f32087c90511e6 0x13fa0ebc7b7001a 0x1cda11ac3410ac2) (w 0x219c42d89a90852 0x219417e8a3e86d7 0x2ed42f3446d9082 0x121e4fd81c2890b))) (q (q (w 0x102c2e084e10fdd 0x24dc4c144898fae 0x125e1c083dc8923 0x12d642684451109) (w 0x13b62e2894f0b8d 0x2f02282c4df13dd 0x272a28ec059036a 0x2b5a2a0c43508ca)) (q (w 0x23e4381454989b2 0x1636293808e8ac3 0x279a2d3c4791445 0x265a2d4c05508f2) (w 0x225c2f145b588c6 0x79e0f382248b83 0x134e55782cf09a5 0x21422e9c94313b5)))) (q (q (q (w 0xedc55e45d58db6 0x183e16d87d68bef 0x1c742fd83a70bf9 0x187e54d88468c2f) (w 0x1eaa328c2a70ac1 0x1e6c3cf87c514ce 0x205c5d588088ceb 0xedc21c8a308d0b)) (q (w 0x179c10185ea8d13 0x1a7633d870e8d23 0x158234fc1dd0a29 0x1aae15282a7119a) (w 0x8a35ecb0b0e41 0x152365c47912be 0x64236ac02311d2 0xc0c3bd46db89ba))) (q (q (w 0x1ba623c88648607 0x15ee2bd85790ac1 0x1bb60c384dd1675 0x1582285c50b099d) (w 0x1d603a807900ee 0x202a03bc54f10f5 0xf5403a4079886a 0x2e8c285470387ae)) (q (w 0x1a7c5d3450b86ea 0x16a43ed469f8b02 0x1f82386c7e90fba 0x1c763f487118a9e) (w 0x1cee21c8b3714b1 0x30aa3b2c1bd04cd 0x4e64ae86a70272 0x1cac3b8c3d100e9))))))) (q (q (q (q (q (q (w 0x1e2656487dc8e57 0x1e3606984691352 0x26a43c68ac90fd1 0x299c343478d81a6) (w 0x162c45e85870fa6 0x17f410a82a30ac2 0x11643c685f9001e 0x1f6210ac46301a6)) (q (w 0x2104232883f1592 0x1f6210ac0d3042a 0xfec121468794ce 0xa7c2f5884c87f7) (w 0x1cdc41f83fb0516 0x1b14360895d11e2 0x34c42085c5093a 0x277c50e898887f7))) (q (q (w 0x20b4420883f0f1b 0x210c1fd88068f4f 0x1a1c35b882d0866 0x12342b043fb842a) (w 0x1eee2fe8bf90d0f 0x1eea1fdc2e507f5 0x249465387bb924a 0x244c479837a8f87)) (q (w 0x1f8c55287d686f7 0x22864f68854911b 0x22455c9cb0ba6 0x167c0fe89590b72) (w 0x14a413b81d90d9a 0x220ecc6f311ba 0x192c36f80c30cae 0x7620fec6351792)))) (q (q (q (w 0x7c0fe88dd0c4a 0x129c57583dd05ae 0xebc5b383b5175a 0xa7c15541d993ba) (w 0x1e4412185590ad6 0x1bd400488dd0182 0x1aa447889591166 0xebc5d681d90d46)) (q (w 0x2ebc5b389dd076a 0x90c14f883c83b3 0x2416b80c1090a 0x257447883df07ba) (w 0x1b1436186c10d4e 0x20c4402882f03b2 0x1eac3ba873d106e 0xfec10a84331156))) (q (q (w 0x17dc41941d981a6 0x76442e886b10a2 0x267417283fb01a6 0x854219888c83b3) (w 0x76456483fb14a6 0x76606984590bde 0x127407683870d2d 0x106c21581fd96ce)) (q (w 0xf74575837f083a 0x1a9c4ae867d0f52 0x2ebc390871f0e4a 0x133c1b98ba2842b) (w 0x1a14270854b0a1a 0x205c407821507ce 0x92c408880b1012 0x26a42eb86070866))))) (q (q (q (q (w 0x34c22c81d90c02 0xab44214277900e 0x2dda155c8470f4e 0x277c10a86c30cfa) (w 0x2174428883310e2 0x2eaa1f3c9a90496 0x20f410a83fb8aaa 0x2acc41842159566)) (q (w 0x247c2ea4215842a 0x85442d882f1142 0x8564d4824b07ce 0x181c43082cd10a9) (w 0x854069845903b2 0x1c045ae82ab04be 0x176c303843304ee 0x11640ec86011352))) (q (q (w 0xe24121421581a6 0x20f429580c1048a 0x247c3ac42779566 0x20cc43889df0557) (w 0x228213bc27710ba 0x20bc1648389923e 0xf9e27a89a910b6 0x21ac52588e91401)) (q (w 0x9dc430887f106e 0x2d7412f89a907ce 0x180430384330e02 0x854069845903b2) (w 0x2034559881084bf 0x2d744d483e7100a 0x76430086070866 0x97c10a80d308b2)))) (q (q (q (w 0x201415589ec84ef 0x20444058809102e 0xe261c4882e8557 0x26a430384330555) (w 0x34c22c81d90c02 0x85412f82770e16 0x29142aa87de842b 0x8c14587d30fc6)) (q (w 0xff4119425f9756 0xfb420e841b06fe 0x1ea447f8b0707ba 0x1c94353895d0cfa) (w 0x92c12f87210e3e 0x1f644d487dd0fb6 0x181c21982150fd2 0x34c22c81d90c02))) (q (q (w 0x1bd456e8392842b 0x179c0a6814f0e46 0x129c2aa82f3180a 0x20b435b8b7d1086) (w 0x11a43ec87b50816 0x1d044208847109a 0x181c21987790f5e 0x34c22c81d90c02)) (q (w 0x8ac17d425f842a 0x73c322838d057e 0x1cf441984a7126a 0x1c844f489ed0eea) (w 0x19f420d87250f52 0x276c41b42778e3e 0x1c8435382770557 0x21ac552883284ef)))))) (q (q (q (q (q (w 0xa2c277872a85e7 0x9dc2f582c904ae 0x1a8415a425787d6 0x21742aa83b705b6) (w 0x95e12b88611062 0x20f401d86c513d9 0x95e069825710fe 0x151c47a81710b19)) (q (w 0x276c1db8171894e 0x20f443882778c8e 0x23c1ee42b590fe 0x1b5c2948527011f) (w 0x15541db82db094e 0x2184418885d05f7 0x2df412b82b508d2 0x181c21987b50816))) (q (q (w 0x34c22c81d90c02 0x1f7215ac25f042a 0x1d1c446437f88d2 0xad430087e906fe) (w 0x764303821504be 0x766069843308b2 0x20dc41d81351065 0x8563538ace826b)) (q (w 0x2adc3518a611049 0x6ac46c425f93b6 0xd1c28c81fb11a6 0xe3430c86630d2a) (w 0x107420d8b29013e 0x1c8c33e86e30dea 0x16442f3815f0e3e 0x24b42aa89350c8a)))) (q (q (q (w 0xb5c16e802113d2 0xc3c19b42b5894e 0x296c00a896700fa 0x104c01f84eb023e) (w 0x237416c8634823f 0x155c489868d111e 0x265c35786b30ab2 0xdac39b814d029e)) (q (w 0x129c1e488671352 0xedc3e687970ebe 0x20f443882f510fe 0x219a16cc85b061a) (w 0x9c06c830f886a 0x20f443882d9109a 0x13a06cc87f061a 0xb665fb860708aa))) (q (q (w 0x1dc219bc29b1705 0xdd41ac436b87a6 0xf3c1bfc50f0a2a 0xe8428943e787a2) (w 0xec41e43fd8a1e 0x185416a86348077 0x155c4f9859c85ab 0x116627183b88857)) (q (w 0x151e2b985750ac1 0x2aba2b5ca0713bd 0x13741b84573802e 0x13844b24371830e) (w 0x16361d381ec8aeb 0x177a2eac0c10b51 0x10722ebc5dd156a 0x4dc4db45db9772))))) (q (q (q (q (w 0x245c47b8560826f 0x10bc3b445ef923a 0x17840e185de885f 0x183e30787d88387) (w 0x3082331c51f0ff1 0x1fd43ff87f905b6 0x1a163fd87ef0fe2 0x20aa01ac0cb0069)) (q (w 0x15fc46340cb844e 0x17e234bc56103da 0x1fca350c5fb028e 0x1b363fc87ef14d6) (w 0x25d2395c2270fd9 0x9a16cc60705b2 0x268c26c87598792 0x108e21189a28ebf))) (q (q (w 0x1fbc3f989890fed 0x214431188528ee3 0x228623488408f4f 0x1fdc395c72b16e9) (w 0x136427387f308f2 0x25643b848ab9346 0x10cc16d83dd0d46 0x181c455804f1352)) (q (w 0x13643af84e509ce 0x139c3fa88011346 0x181c565875f1346 0x32da027c9a309ce) (w 0x1a8c478895911fa 0x1fba3b8c43513b6 0x139402788ab89ce 0x1394455404f9346)))) (q (q (q (w 0x51460144e59346 0x516007829f0486 0x22f432848ab8846 0x22d650284631726) (w 0x152c2fc84630e55 0x1cae65987f7116a 0x15c428683730bad 0x181c36e8bd70a66)) (q (w 0x1d7e3af89a309b2 0x175a395c72b0fe5 0x1caa2ebc5df130a 0x139c30384230ebe) (w 0xde41ed89a309b2 0x181c45584e5009e 0xb643f8404f809e 0xbd45a3898885b3))) (q (q (w 0x2c36e85b486f3 0x1a84153854b0ae2 0x89c32a45b585ea 0x1d7e32b84a70e57) (w 0x1a5c45e84631312 0x181c21189c10b6a 0x139c26c84e50fe6 0x136427387f71346)) (q (w 0x268c27387ed1346 0x13c4d184e705b2 0x139c48087f085b3 0x181c16c804f1346) (w 0x13ec1d189c4809f 0x28dc0a381ed0c2e 0x190216ccb630b02 0x60447244238682)))))))) (q (q (q (q (q (q (w 0xc3e187884c89cb 0x13ee3f38bd90d11 0x121e2a284870bad 0x202c3f1848909f6) (w 0x16142a583cf078e 0xfdc5db87c30bf2 0xdac4928c3d0b8a 0x30f418589c48913)) (q (w 0x12242f987d30617 0xfe45be448986d6 0x1a121fcc36b11a2 0x17c40df44fb94aa) (w 0xf4c1e883ff091a 0xf1c1e784fa837f 0x6fc1fc86050c02 0x6fe24487bb168a))) (q (q (w 0xfe61b5817f0fa1 0xffe2c385890ac1 0xf9a1fcc3f90481 0x1f4a0dcc36b0372) (w 0x1ce43f043e787f2 0x275c3f389830e1e 0x1c543dc43f985fa 0xf7227dc2fd0913)) (q (w 0x161e3ec85458c1e 0x13ec30082fd0d4e 0x1bd43bb44fb8c02 0x1f843f389830e2e) (w 0x6fc27d87d30bde 0x16261e783c705fa 0x1fda2dac48b15f9 0xfdc4aa89e107f2)))) (q (q (q (w 0x16d461e84bd0b8a 0x6fc1f384fb0b12 0xfde1b583cf078e 0x129c4eb86d10fad) (w 0x175c28b87d90fbe 0x6fc1e783f709f6 0x247439643f9878e 0xf9c27d83f9097a)) (q (w 0xf1c1e7804f06d6 0x121a0dfc1bf07ee 0x6fc14f83f98bde 0xf9c27d83f7009e) (w 0x12420dfc3cf078e 0xbf42a2804f05fa 0x1f6402787e7009e 0x22321f3c3c7079e))) (q (q (w 0x1f643ee843508d2 0x6fc1e383cf0fd2 0xf4c18b41bf87ce 0x11218bc40b078e) (w 0x6fc1b583170c5e 0xa140538102862f 0x2f74107861304d2 0x17ec1d38cbf0b26)) (q (w 0x21c2053c29f001e 0xc8a028c83d00a2 0xe842ca8ccb00f6 0xc8c2e482368647) (w 0x3401b8c9a846f 0x8dc27083238792 0xf24013800d06ea 0xdc64e4375809e))))) (q (q (q (q (w 0xf4e00683c9004e 0x178c1e98985046d 0x9c006803706ea 0xd2211bc04f0792) (w 0xd26006807b0926 0x4540c085951685 0xdc1e783490732 0xf2401384e1001a)) (q (w 0xdc11b8c9b009e 0x326a08ac00d0792 0x124c03a8b2d145e 0x46c21883cf07aa) (w 0xdc08a89fb0bc6 0xf240138237001a 0x61c3e94115809e 0x4561eb8114846f))) (q (q (w 0x326a1a4cb2118d1 0xf24006803716ba 0x21fc3238c2486eb 0x2152065c8790196) (w 0xc1c0b943999216 0xe3a0b9c54f0952 0x20945a887690952 0x10ba0b9c0cb02e6)) (q (w 0x20fc35b881b08de 0x31a40388852871f 0x32c1c781731582 0xf240068037079e) (w 0x4541ba8433009e 0x20bc1cc885280e3 0x1a6c25487e08197 0x1f5a08ac3490e3e)))) (q (q (q (w 0x1f843ec854f060e 0x1f8c14881150e8e 0x3402783c9006e 0xdc3ea832300e2) (w 0x456038800d0792 0x275a0b9c00d0fd1 0x13840b9811506ee 0x9c00680370646)) (q (w 0x1f52038c0710792 0x12a428f87d908c2 0x30cc38788f118d2 0x5cc00680370fce) (w 0x78c0ba411580e2 0x4520b9cb4112e6 0x13841734115879e 0x4543858027079e))) (q (q (w 0x10445be4115804e 0xd2622d880882eb 0x8de08a8175046d 0x15cc3e984e102e5) (w 0x10c20284e1046e 0x4540ba8b7d081a 0x8de57a84c082e7 0x14643c805110fd)) (q (w 0xdd6038800d0771 0x4d42de8a1510d5 0x2f6436e80511332 0x1441e3811680a3) (w 0xdd4275800d00e2 0x214a028c173022a 0x4d643488350b7a 0x4542af842d0fc1)))))) (q (q (q (q (q (w 0x13c21bac05109ce 0x11ac582405180a2 0x197c31f804d11b2 0x25ea1bbc67f0d02) (w 0x51c0ed438f886a 0x32448a836a8733 0x8ea1e9c8110773 0x1fec0ba884713b6)) (q (w 0x10e44c187150d4e 0x34430860110fa 0x1c5435382aa8477 0xb943fd42ab9306) (w 0x4c438d423b8476 0x19c4571861b04a6 0x20dc176895d0502 0x2d744b087210e3e))) (q (q (w 0x89c13682910ed2 0x218401b88250212 0xf840588b51086a 0x21fc3c5875307ba) (w 0xf4c42a83db0476 0xb6c38588368213 0x2e40a841098212 0x90c06e80db1972)) (q (w 0x1c4c521892682a3 0x16a44ae854b0e42 0xf2443042538012 0x30406283cb04a6) (w 0x2044385804502a2 0x424423841102ea 0x8ec43f83d310aa 0x4260608054818b)))) (q (q (q (w 0x1a445b38aef0b71 0xdc4308435083a 0x20dc3b4847f104a 0x1e2c4238ae30e16) (w 0x23c443f88550f82 0x1b0c351867b12b2 0x8ec5a880c511e6 0xf240c7403787a6)) (q (w 0x1c2c02281510182 0x31435189591022 0xdc0ba841107a6 0x178422b8a8e806f) (w 0x22944c785dc818b 0x227a062c0c50506 0x107420d810b057a 0x3421c8860831f))) (q (q (w 0x8ec53687368477 0x34300886110fa 0x1ae441b803710d6 0xf2c03a423b9552) (w 0xa44390882509de 0x1cdc4b1848312ba 0x20dc5a883c910c2 0xf3443f886b07d6)) (q (w 0x8ee11d86b9006e 0x8ee11d83c710a9 0x8a129c00d10c1 0x11406642ed8d7a) (w 0x1ae415540cd8192 0x2184423887d087e 0x28ec01b823b004e 0x1b145a980de8557))))) (q (q (w 0x28044ad895d015a 0x114066885505ea 0x10d435c883710d6 0x9c4308469108e) (w 0xaac43f80370476 0x95c42a43d39022 0x11a41e982cd04be 0x21ac155887f086a)) (w 0x218442386b9106e 0x95e01b823b004e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,56826565858343750437265464274842681350),(2,17613853160288775911932482322849480708),(3,9445872497405590020283),(4,188022595969046),(5,1148557009375445182),(6,2089179),(7,1153061707239088311),(8,136352864313413),(12,136353670561861),(13,41784394915849),(15,25692219484141622464217094),(17,1720444882751512638),(18,1153061708312830135),(19,136904634491092),(20,136355080093915),(25,579416390875207720961011523643),(26,873798943896756375),(27,1121528264113987696),(28,9335138000213634621628),(29,1896155095328424062),(30,2162697),(32,11275534473),(33,13423018121),(34,13423149193),(38,15089778950057228369924),(39,16980582641),(40,75264487762136468056400072),(41,89620667891861),(42,1540300897656692758),(43,1720444883825385534),(46,1121516718235746473),(47,13691617436),(54,14794640053176776130566),(55,140200283398310),(56,139104932937947),(57,193141617416390632146481496068),(58,13020446866),(59,1117024657506951275),(60,119858982002773),(64,1400997),(65,1481740908562669641),(69,3468379743010341568580),(70,8855491107653075984456),(71,27808430157958758173016108),(72,481936843014193202),(74,1540282755445858323),(80,208915598581789),(82,14228324501),(83,5192928284428276754220142040670391),(87,2535581008154745324392071835992068),(90,1243039678521843730),(93,68727060938829),(94,1715933586744115273),(95,9187550532425754198174),(97,152834129715218),(98,1153060608600088763),(101,72544183216984526496120917),(102,569517707998588941208586092697),(103,9408915964910835785879),(104,963857191877664914),(105,136903896236219),(108,76775977105068028719341694),(122,172627285237786),(128,8855491114250145751124),(130,9335034398176925941915),(132,1540314094212178007),(134,230905831211037),(135,8458074317541219453230128996335620),(137,136904768561305),(138,1121524964774281385),(139,9372081028507381710934),(140,963883583579685063),(142,995399983871516829),(143,5050914272049253707273175647330454),(151,23623090193),(154,579425459516293063129869140066),(155,572019282264383510),(156,8539518434438431452284538772504596),(162,1153061708514156727),(168,7969952807178739040392),(169,10805821592),(170,10805805208),(172,195720317820963),(177,1153058409979510953),(178,1044931882117308552),(179,463921344858890290),(184,844309262747477117839887376452),(185,1121524965579645097),(186,1121523315103834265),(187,11544101029),(189,1612350795918204963),(190,161631296610338),(193,8892375579258613211272),(194,136902688030873),(196,1148518522038804630),(197,16711753910),(199,31606021167544139082433723561211394754600914436100),(200,819750800968704162),(201,1035923583082487970),(202,127008559980710),(203,113262516822174),(205,13208985781440727531558),(208,4685981958111276548134),(213,57491281268285738268900803298793144324),(215,6369414459848786694579663816376346),(216,846779545894019226),(217,4686036005155095937084),(219,77078208564475834859372702),(220,1071985918360535198),(223,136903627702424),(225,9445872496306011209884),(228,188023401275471),(229,1342132618984276011),(231,3416099),(232,1657386792661942317),(233,571695480213794361871858718149395248889860),(234,69122391361823174935488746847427674116),(235,8456454161),(236,1121517817478733993),(237,1044962120968954014),(238,102266125508775),(240,9372081028507381694548),(243,131957301584046),(244,12684951717),(245,16913113277),(246,122609909481630),(247,2877899257575767162896),(250,1914091971288031279),(251,25502392365),(252,1121512868938063956),(253,4685981960860928294960),(254,3925075450285259298399631540656125106509275154),(255,1531270607113969701),(258,1153061708514549950),(260,122609909481623),(262,1657386792662163501),(264,7416352313939464470549),(266,231453305249865),(270,1369155862660497452),(271,138554573168797),(272,1153061707239088287),(273,4686036004055584063548),(274,131953275027628),(281,567647814427707089190583905157264754040836),(282,109411771653785653128945743),(283,563009331613106212),(284,1459212463790161989),(285,1121528262906028144),(295,127005875314711),(297,140203839586394),(299,1121528263107354736),(302,8633932013241286017178),(304,1148544911123341475),(312,1153058409308299417),(314,4685968444563615367218),(315,5152256986355121358120581514043465),(318,1071984270166646959),(320,3448867),(324,136904835915958),(331,21103076649220553042591711637287256068),(332,128657222557782),(342,136904701305001),(343,38387564223372725196677199),(344,5),(346,8539208914063286591853024137355333),(347,1657386792527667233),(352,8560262138230789955653),(353,3652793136153727483908),(354,23623073809),(355,1148544913472184495),(356,14094393464882962882654),(357,136351724134502),(362,7971157823259966379557825250639876),(364,9445881512852390068410),(367,11953868503918762827842),(370,140754200354985),(371,8560329702126040711337),(372,1058472919582498986),(374,4685936915517463314482),(375,128106460676233),(377,72544035579927663752216661),(381,4685981958111142518857),(382,138553096568925),(385,1085498367583838409),(387,508967238213738569),(388,9408879931715770310831),(389,77077802691061419875950755),(390,1144051208040030334),(391,1144034166347645021),(393,25703719020),(394,31133455808772301266649138),(395,136903627702455),(398,1040445327000658083),(399,14315182367881767813124),(401,16711901352),(402,4612194984565217648713),(403,9445818463006825767088),(405,1612349146651091011),(407,75264155603631956639121576),(408,9445872506752915439803),(411,1058448729051619482),(420,14362787935),(421,8855473093253559672903),(425,932356736383549611),(426,108207716328594869120974906),(429,119858982281311),(434,193520355352645),(436,1711436585126035515),(437,1761442),(439,126941195970631135958483012),(440,132506654793897),(442,75264266333618397846036583),(443,31608596902251279906180149597785447089935535357956),(444,3800470683630535516198),(445,1032474637561580401334595747846),(446,563012082405646409),(447,8781708644858772078762),(448,1135017065582338117),(450,1135035763588440154),(452,115763502629136401791942742),(453,1657386792527847503),(455,486442641933377609),(457,500914421684320078174888386807470143619076),(458,1144052859521712237),(459,227057674674255),(460,1044962122109927615),(462,138554170065005),(466,8560329702126040711351),(470,1053942375947034727),(472,1585335794620014665),(473,1135026967226851414),(476,127008022913177),(478,72846488485888830205403332),(479,1144052858447954015),(480,572025878327550011),(481,1153058408100339881),(482,131955422757064),(492,119861130461347),(498,186925366026245),(505,52178243255081260601996605983754985491),(508,5192928284428276682154301262872759),(509,14093884491596093415511),(510,129758144356522),(511,140203773485214),(512,1053964920901877919),(529,17780270328602092265278209970992627716),(530,571695480213794367312541464811427097264132),(531,9445854494003337691304),(532,188572553052192),(533,111234383782268798545707087),(534,136904768659609),(535,572008835897229371),(542,186923084324941),(550,4868352778575833903359497019629704),(556,76776087826070366322237609),(558,76775645036653097337471014),(559,72544109506560082629173384),(566,9298140914424197365833),(571,1540287703517159503),(576,193520355377183),(578,69293757475222517943071197891028713478),(580,230914354511964),(583,139652943790294),(587,12544920987188077494357),(588,15680633274945153908844),(589,8620222175534992613418860854509574),(592,1153061707843035311),(602,1144052858045317213),(617,1044962121505898662),(626,1040449724912836771),(630,1144052860529082537),(631,14094370921041806483550),(641,881511234947517659560595226660),(642,136904701567177),(645,8744815164409612288203),(654,1139541563380555949),(661,4685954936513512529942),(662,1657393389933281325),(664,9445854488503833010278),(666,132507057873052),(671,139104396091548),(672,463920795237392457),(673,1071985916682657955),(674,12544740843204861722709),(675,132507192090782),(676,1121528814138876102),(688,13825851550),(693,14056927941508213694537),(697,8560329699376321839267),(698,1121523315238051993),(701,132507192058014),(706,1148554810352263390),(707,1531340434961530972),(710,131406606549150),(711,23891632173),(712,196819494387719),(716,7047228253789777281062),(722,140204444623079),(723,4685981958111075426377),(724,572017631923200022),(726,59380205125682),(728,1144052859925217462),(730,1153061708514386127),(731,136905372541081),(733,210564866203708),(736,1139539913106489500),(743,138555110015085),(745,194069977014345),(746,680113370104029271),(747,9445872506202018709690),(749,1724930340504166426),(763,508956791511097417),(772,1117021365884412015),(776,14351864145614343290884),(777,1148521271623344298),(778,14499438098204019703812),(780,14647012050793696116740),(781,14794586003383372529668),(782,14794631044877875544068),(783,8855491114249071943764),(784,4685914397519326462002),(785,572015983461122086),(786,3449189),(787,441404446367858738),(788,3547457),(789,25703719004),(791,968374536541331609),(792,3252489),(793,14315015698961427202052),(794,14499483139698522718212),(795,14610163604140780027908),(796,126940605530679197676290068),(797,14942204997467551956996),(798,28454961202),(799,14351918195407746891782),(801,14610172612439680614406),(802,28253634610),(807,3219739),(808,1148531167496429742),(810,28723396658),(811,3514711),(812,3186983),(814,218256145440802),(816,138554371448988),(817,128654135763053),(819,3514715),(821,3416373),(822,3449141),(823,208915598581819),(824,3416379),(826,17180459025),(827,210015244501023),(828,1148557009375559900),(829,3383643),(830,3416411),(833,14462634706242028232770),(835,1148540514956066990),(837,3449161),(838,3481929),(839,3514697),(840,210015244501039),(841,3219787),(845,27985199154),(846,3121499),(847,77077692010589831262847148),(848,140754603065503),(850,495455339551440964),(851,3449173),(853,77077581330124838779936937),(854,188572553150496),(856,981904030073307208),(858,1121528264248598640),(859,1080980472223924305),(860,1121528262100721776),(862,25703538738),(863,140754602672223),(868,76473265944734366996922555),(869,572007186294161470),(870,108207494895616089901752423),(871,1148557009912447198),(873,117658147291287),(874,572007186294095894),(875,4169459615997574684745),(877,72846377854951337586122914),(878,15705358435),(880,3136257261247286870022),(881,3416427),(883,3481963),(884,9298140867695691423831),(886,1085496718316200105),(887,1121522764542582886),(890,3481969),(891,210562785607712),(892,1661872247864344584),(893,27716763698),(894,9298212981914779746415),(895,1144042955796766823),(896,102816619552937),(897,1794210),(898,7342868654175400082033177663463522),(899,1657386792662171695),(900,130857655943341),(901,136904701452441),(902,9371927891821164609558),(904,1053925884212158575),(910,1144042958414028911),(917,28723396667),(919,1148550411634155686),(921,188022595969094),(923,1540287703517159497),(925,563009333358190666),(927,1085498367583641769),(929,33618462743591284841326870570996812620742279610372),(931,136903627710633),(933,131957099831405),(935,195720318378052),(936,1711487719396319340),(938,1144052860462170342),(940,16711991515),(942,13355951675504417628234),(943,23019184187),(944,8781695141206379839646),(945,139654621479007),(946,1058449279075770522),(948,210015244501051),(950,1720475121737195579),(951,1053962167961600093),(952,4665484107629852081801239139622985),(953,1148544913472151727),(957,1085498367583789254),(959,30830375736082308503060484),(961,8892402629444485013660),(963,108207494967681382668419178),(964,1153058408435998810),(966,34155954856781406968406089),(968,279798931323641768027426439172),(970,8560293671679284551816),(972,136354072600669),(974,8560262141533687939208),(976,1630365194897940554),(978,569483248557709473859642834972),(979,70730646913569858668642342),(980,3514721),(982,572019281995948105),(984,131405465313438),(986,1121514518205505689),(990,108206756962795046262595642),(991,1080994766009639021),(995,68726054101051),(997,140204713124072),(999,1144046262788341919),(1041,1121528812796297385),(1091,1044962120431902883),(1092,9445818463005819003055),(1093,1121528812796190873),(1095,14462598659850004201478),(1096,1582191371073917402547305542893572),(1097,25502392428),(1098,25502392433),(1099,139104127639708),(1100,34156213174254881469030473),(1101,195724143591522),(1102,104466155413658),(1104,981901275522916436),(1105,563012082740985903),(1106,1139541013624758459),(1107,209463877877798),(1108,4169428082003351871561),(1110,13209003790334295916614),(1111,1080990364607701117),(1112,3468402264857574424644),(1113,3481957),(1115,1148548761293119647),(1116,3481959),(1118,1148557009375445199),(1119,4169428083102863499337),(1120,140754468577483),(1121,72846340826355751168843929),(1122,1630363545428901930),(1125,17047396447),(1127,1085496718316355754),(1129,1630365194897940522),(1130,1071985917487964323),(1133,1769969080590188548),(1134,195720653889581),(1137,187473981136964),(1139,572015983461122098),(1140,3137879),(1141,23891599365),(1142,13208364209366475857993),(1143,208915598630972),(1144,3383679),(1145,3416405),(1146,486445390779555913),(1149,3514709),(1150,210015244476475),(1151,22817710085),(1152,140754200223957),(1153,136904768676053),(1154,3416445),(1155,1153061708514517182),(1156,208915598639163),(1158,855786744746107034),(1159,1603350194404778020),(1160,25569280059),(1161,3416421),(1165,1535789601649295433),(1168,194072326029406),(1169,1153061707843354831),(1171,210015244443710),(1172,1148521271623344282),(1173,1071984270166646953),(1174,1612358493171146790),(1175,1085495069049020623),(1176,196819494158374),(1177,196819964190790),(1178,1612358493171146822),(1179,3121493),(1180,138554169589859),(1181,616564567426117206536262721685),(1183,8781690621113876734121),(1184,208915598811228),(1185,2892117),(1186,1603418372179566597),(1188,1585329197550215200),(1189,1414199006632304666),(1190,13355938164705535516714),(1193,927844339857825950),(1196,3383639),(1198,3449175),(1201,572013783363952702),(1202,136904768675993),(1205,104465886945443),(1206,77380144830941916288123055),(1207,1148554810352271576),(1209,8560329682332281020552),(1210,1153060609002741948),(1211,127558852665547),(1212,68727060881467),(1215,572025879535648827),(1217,25502392412),(1219,208915598762076),(1220,1540287703718486089),(1221,13134644792563941941321),(1223,139103053717676),(1224,774712605671735459),(1225,25636626463),(1227,4058747620860099223622),(1228,1080992568865448047),(1229,1135035763185762397),(1230,140754200109225),(1231,208915598762044),(1232,136902688030889),(1235,1603350193397932105),(1236,139652608213087),(1238,229254349103172),(1239,1657386792527667248),(1240,1657386792662171721),(1241,210015244632151),(1242,1058450378587398298),(1243,1720444884228071511),(1244,195720318345284),(1247,1148557009375559868),(1249,1044962120432017571),(1251,140754602934383),(1253,3800452668132514504777),(1254,186925366026308),(1255,8560226109437798056007),(1258,210015244443679),(1261,186923151433801),(1262,1585317102452645968),(1263,12987016785233059700809),(1264,140754200436905),(1265,172627486793754),(1266,119861129764959),(1268,3449191),(1269,3137895),(1270,1585329197550370889),(1271,136904768676041),(1274,1121528813870293145),(1276,572019281996005426),(1277,131957302050973),(1278,563009333626634290),(1279,1558330689530331227),(1281,1612350796187099206),(1284,563001636642324512),(1289,3137905),(1291,4685981960860659859529),(1293,1071986469458370723),(1294,2892119),(1295,572019280922140745),(1296,1148557009375518942),(1298,1612349146651091017),(1299,69826370822170),(1304,4612194985665668808784),(1305,1477242805889343558),(1306,140204444623017),(1308,27985199163),(1310,1040435979809480854),(1311,563012082002993225),(1312,136903493492905),(1314,127006345191593),(1315,1153061708514156719),(1316,196819964190758),(1317,1720444883825385559),(1318,1058450378654703779),(1319,1720444883825385566),(1320,1720444883825385563),(1321,1153058408234557609),(1322,1148547113099706558),(1324,208915598770267),(1326,855787295844130979),(1329,140754200109209),(1330,4169446102449913503817),(1332,1053958868621434964),(1334,23019364444),(1335,119860995530845),(1336,1711436585461702716),(1337,1540300897656692806),(1338,1071986469458534605),(1339,1139539911093215405),(1341,7969898756287098986644),(1347,981902380738797652),(1348,126458199302230),(1349,60450460368278315520409607),(1350,126458065084500),(1351,1153060608599883932),(1352,22817710157),(1354,102762347536947974538584068),(1358,228706942173243),(1359,140754200355017),(1361,572025878461775931),(1362,508958441114083401),(1364,140754200207513),(1365,1270064574820999191),(1366,15121510078609214046209153087049875460),(1371,4685981958111276793929),(1372,4683302148164768178864988335905138314336845828),(1374,409875400551432265),(1376,1080992566852010065),(1377,118210252169369),(1378,1585318751988457545),(1379,193528073011292),(1380,140754200223897),(1383,186923084324937),(1385,16644915299),(1386,14499559723433250127876),(1389,13355938164155175510058),(1390,202317723713613),(1391,12618644930687499223127),(1392,193520355418141),(1393,188025011888150),(1394,1477227411921223688),(1395,69825901289551),(1396,970579147049783329211019296774),(1397,186923151433747),(1398,186923151433757),(1399,1540282755445907475),(1400,6752301057431852834952),(1401,193520355475487),(1403,972864391199506568),(1404,208915598630971),(1408,963877533245440151),(1410,1558297154224087069),(1411,22817710109),(1414,188026622558295),(1416,563001636575379515),(1419,17047027771),(1420,194072191795292),(1422,855784545655709849),(1423,229255355883570),(1426,27716837426),(1429,1715933587817988176),(1431,572019282264440900),(1432,1896072074280755273),(1433,117661368910023),(1437,1085496718383702182),(1444,3800470679781103681558),(1445,208915598639149),(1448,1144046261109653599),(1450,25569280050),(1452,1724175665335251888982071854546948),(1453,136903694819497),(1454,136902687924377),(1458,1058448727910678691),(1459,193520221216799),(1460,25502392405),(1464,208915598770235),(1467,115465181766875636000587867),(1468,117572721930475793989894150),(1470,136904701575337),(1471,140754603065439),(1474,1148518521434792089),(1476,1121515068699779156),(1477,1531292598890307604),(1478,1711436583985127484),(1479,1035928530884771990),(1480,1148548761762881719),(1482,131954214576300),(1484,1062978720179380399),(1485,186922681532453),(1486,9445854479708478570648),(1488,208915598770268),(1489,119860459299015),(1491,1148547113099509926),(1492,131954080358574),(1493,1720444884026613847),(1494,2292105426830165765949484571869188),(1495,6308929565),(1497,23891640325),(1499,1153061708111864023),(1503,1062978718233223331),(1504,1139541563380416668),(1505,1121512865716142152),(1506,1711436585461702741),(1508,267897727120140612170597113742653769388235147372969988),(1509,563012082405703748),(1510,14462751801482010001480),(1511,14094393462682865885246),(1515,1153060609002922204),(1516,138554573144173),(1521,1085494517682479270),(1522,38387453520385336194818121),(1524,1148557009375428795),(1525,208915598811227),(1526,1139532216055341243),(1527,1148557009375371451),(1531,139101912670395),(1533,70428452352197786550681769),(1536,127005875314838),(1541,229256563884123),(1542,8855482086162989105288),(1544,8523364145386782736542),(1545,77380144857964063808143528),(1546,1076489519061254295),(1547,131406606360739),(1555,102815747006615),(1557,103371644043211582743494740),(1559,11585672273255928922138),(1565,127006345191599),(1573,8855473085557985108026),(1575,76776087785534669865943166),(1578,594283158134536328401124917446),(1586,1711499812279394396),(1592,1153061708312797359),(1593,9408974521053518610622),(1602,106663500800151),(1604,900822188578897983),(1605,927842140230459543),(1610,139650460467368),(1611,68725651447876),(1612,927846539149631651),(1613,17047175336),(1615,12618608891987896352790),(1616,208915598811243),(1617,9298122893429356421191),(1619,140201558532283),(1621,1414199006632304682),(1622,873798943896707223),(1623,3137899),(1624,111230030895653536008077418),(1625,1153061708514123951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2314786 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95c205854110a9 0x8ec423802710c2 0xdc43586b9106e 0x8ee384869e806f) (w 0xfac232825316a1 0x35e09180d684a7 0x1f8a091c2210ac1 0x1da46254221806e)) (q (w 0x10e43f342578bce 0x119442c425f93be 0x284c4d842ab90ca 0xf4e21a8af2859b) (w 0x100c246848b0371 0xc0420484028373 0x34600980d087ab 0x40a009c0130205))) (q (q (w 0x24c03a4015802a 0x2a605480748127 0x1d2051c0a300e9 0x2ac03a4103879a) (w 0x3fe07f80748157 0x1d205bc0b700e9 0x3dc03a40fb81f6 0x3de1e5810280eb)) (q (w 0x1d82081c5810a19 0xf3c17343cd8b02 0xe961e783a485cf 0xa211ac4af0469) (w 0x160411d402980a2 0x8ee2548a6480a3 0x2a521ebc4a70855 0x3405343e791fe)))) (q (q (q (w 0x3361dc80cc814f 0x63a06cc04f01b1 0x16445e4418f803a 0x10261db887c87ef) (w 0x17ea215c18d01ed 0xdf442144318c02 0xb5222dc83310de 0x236c25d84b902de)) (q (w 0x23cc0878b8a85ab 0x26b437889ae821f 0x118616d85290436 0x207c39b83c71039) (w 0x257440c898b1036 0x209444a87150c4a 0x1f5223fc8211052 0x11fe3f6847f16ba))) (q (q (w 0x3032241c46904ad 0x13ac19a844d00fe 0x20843de803f0826 0x206410a881a866b) (w 0x5e419a87b5078e 0x15541aa892d05d6 0x120c39089e9104a 0x20ac3ac881f009e)) (q (w 0x1d6423f42159042 0x20742fb881a866b 0x2d745648aa91032 0x209419a82150c02) (w 0x206210ac759103e 0x11a444585b70ee2 0x1d6440f8a351056 0x10b440d4335842a))))) (q (q (q (q (w 0x85610a84e7066a 0xf7219ac4351151 0xfec39086a7056a 0x1cda1aac469086a) (w 0x1f52226c4650d5a 0x1cda10ac7ed042a 0x10e4226447f943a 0x33620580cc8907)) (q (w 0x168c2ae863f063d 0xe4e1db8bad0726 0x342240c4750901 0xab43f640d18286) (w 0xb6210ac803042a 0xbac39942d9976e 0x123613d8b8c890f 0x23b223ec47d0ced))) (q (q (w 0xd9c03944918ad2 0x52039c49d093e 0x4a1b3cc85027a 0x1f821b3c367027a) (w 0x198c3ff44938a3e 0x130628f8834897b 0x214a27dc51f1089 0x221c1b545418a3e)) (q (w 0x15a658b82148abf 0x6da087c43f021d 0x241c2d782a70736 0x181425085770b0a) (w 0x222c3a541b789b2 0x139c21684928943 0x2a8c22284fb0e96 0x1cfc1ce44fb88de)))) (q (q (q (w 0x1d2c32286dd0aee 0x341c288ef0e2a 0x128424945858b96 0x9cc11385848943) (w 0x13ec25085408b0b 0x12862e58585072a 0x12f227dc51f10d1 0x16ca250c5cb0942)) (q (w 0x81c0c1893f0642 0x30040a185610af6 0x61c5f184db148a 0x172c25e85170e96) (w 0x10e453683ec8307 0x60e0c184c08643 0xe122c2c5cb0b9d 0x24144c18439074a))) (q (q (w 0x60c18889b30e3e 0x172c2bb83950a96 0x60e3a5858509b2 0x60c2a083b90925) (w 0x13740c384d48307 0x60c39f874a874b 0x172c1ce85cb097a 0x1a1a25ec4fb0307)) (q (w 0x2dc06d448b8916 0xe1435f8320816f 0x172c0068605053e 0x85425e82f50e96) (w 0xc841c244a18942 0xe5409a846f06ea 0x1b742e5851f0942 0xbd41f583110306)))))) (q (q (q (q (q (w 0x172c1ce8663097a 0x60e1888316826b 0x172c1ce81350a82 0x132410084c4826b) (w 0x172c09a85ce8403 0x173c2db8492826b 0x172c3a581350982 0x20041e386cc826b)) (q (w 0x224c38a89e90fee 0x16dc30284e7026a 0x104455489f50b8e 0xe165098baa86eb) (w 0x32642b08c271479 0x3dc5df81bd063a 0x1384495431d9732 0xe762ac8ae8872b))) (q (q (w 0x243c3a786e11715 0x1fd438a86250d4e 0x29c43cf876b0fe2 0x124e13d87f90a36) (w 0x17e42fd82a10915 0x9242c586508943 0x27ac49644bd89ae 0x41f943fb87f6)) (q (w 0x138c4b943f3816a 0x10141e78a6e8983 0x1b0c4828bea89ab 0x305c1cf851489f7) (w 0x2e3c0de8c9907aa 0x20021eac0c91586 0x21fc37f887109c2 0x21f42a688768a37)))) (q (q (q (w 0x15343fb454190de 0x13ac3fc84df09d6 0x153441a45858d6a 0xf1c42845899066) (w 0x10e438c87a913be 0x1b7442e845b14b2 0x116e2a0858917b2 0x257439b83c710a5)) (q (w 0x29641be87150c3e 0x150422d854d10be 0xa436e8bd90b12 0x21c2014c5850442) (w 0xee43f5437d8dfe 0x1ea44ef87d10fe6 0x1fbc21c8a590e32 0x161411087ff0fea))) (q (q (w 0x116e0148bd909c2 0xa42c2c4e10ff1 0x16562a787fa8b27 0x146c014859309c2) (w 0x1f82014c45b001a 0x24222dc7df0a9a 0x116c43988550696 0x122c10a8463044e)) (q (w 0xa7c367860118e2 0x21521a5c54b0862 0xde641b886b06f2 0x1f444ce84e10695) (w 0x210a1a5c0290c02 0xedc42e8851157a 0x217c19a885288b7 0x162422d854d0c3e))))) (q (q (q (q (w 0x1fc222dc02900e2 0x116c27083b7157a 0x164e22d84e10fde 0xa6441f8519071d) (w 0x1fd42c9882f10a6 0xdc554845b09c2 0x31c4245834b14c6 0xa430086cf00e2)) (q (w 0xa24014c54b0a36 0xa6630f88428513 0x203401483ad0441 0x2af2014c0290512) (w 0x153c42f42899582 0x16144cc434b90c2 0x266427085950052 0xee440740298052))) (q (q (w 0xe3e4cc87110a9e 0x214c38582890119 0x26640808711071e 0x10b4038834b0a9e) (w 0xa262f2871d0052 0x104c046899b147d 0x1c442a7828910ee 0x1fe44cc8b7d07b6)) (q (w 0x5d43fc408d8a9e 0x153c388808d0202 0xa62046c2211332 0x4060068a6f147e) (w 0xa264c18ca10edd 0xa66110854d0fbd 0xdf4014842d0201 0x16221a5c08d0442)))) (q (q (q (w 0x8843fb834b16ba 0xdf214cc8690532 0x40604682210202 0x124c0808b5d1069) (w 0xdf4006854d0fc2 0x1f84216808d0442 0xa64110854d0052 0x150401487ca8203)) (q (w 0x234110837d0202 0x1c542e687e68203 0x1fa214cc5870d4e 0xa42e3840b011a) (w 0x2f6417e82988697 0x101c1a5800d0c02 0x240c4b285c30b8e 0xe8c36742998052))) (q (q (w 0xdf60468c4e8697 0xdf40388abd10cd 0x216c11083b7109a 0xdf6046883d0532) (w 0x4041c7c1750fd1 0x234400837d011a 0x10b41ca87d086fb 0xeb62a580290202)) (q (w 0x1fd43ff856b1789 0x116e17e87f10fe6 0x116c4228a3f10ed 0x3411082fd0fde) (w 0xa641d6839506fa 0xa43e5854b0202 0x5d43ed43ad86fa 0x5d43fa445b8fe6))))))) (q (q (q (q (q (q (w 0x1ea412f87dc8927 0x1f5c144800d0e32 0x8841be87cb001a 0xa43e588150052) (w 0x277a12fc37d075a 0x13ee21c828989f6 0x124c17e8a3f1081 0xa43e5825f09f6)) (q (w 0x884080837d001a 0x1f2c40a83ad100a 0x97e014837d075a 0x116c1d6ca3f107d) (w 0x97c41783b310b2 0xa641be87cb001a 0x97e01482210202 0xa6641783ad10b1))) (q (q (w 0x10c21becb5d0fcd 0x20021ccc6cf0732 0x236046825f061a 0x2343e5870b0fcd) (w 0x23612f81010052 0x1fc03d81ed058d 0xeb638587d0858f 0x29121d9c25f0202)) (q (w 0xecc4d084318d56 0x1164014810104be 0x40404685cb0766 0x1dfc20d402984be) (w 0xa7414d8560811b 0x168212fc2630203 0x7ac12f4385870a 0x144c1d083588767)))) (q (q (q (w 0x4fc00943598a1e 0xd641fe83b28027 0x4fe1e580f7037a 0xd621d9c94910fd) (w 0x322c1214359802e 0xcc42ee44599876 0x141c2a981ac8663 0x199430c82bd0f42)) (q (w 0x116e254863b0c6e 0x124e256822d0df5 0x12721e9c46b07a5 0x19ba1d7c3af08ce) (w 0x10442764467920a 0x17943cf879b095b 0x119c3d787c50b96 0x119c57c81d688cf))) (q (q (w 0x1ac0774467920a 0x141e20887e889f7 0x146e3c787571121 0x32ac4a584fb0395) (w 0x2c434d80ef0266 0x2845b88671044e 0xfcc0d7843f120a 0x18ec32986490cca)) (q (w 0x89c0fb81cf0c3a 0xdb400e84670ce2 0x9cc2e8811116e2 0x19ac139823d120a) (w 0x24145b8813509ea 0x12dc34d40a1844e 0x24145b880a1044e 0x2c616983e88143))))) (q (q (q (q (w 0xedc4ee82e710cd 0x13c06c887f09c2 0x216c41e884d1002 0x221425a898281b3) (w 0xec362871501b2 0x1fa201dc7e90816 0xeca01dc03b0826 0x219c4d48737143a)) (q (w 0xee283803a81b3 0xec400804f09d9 0x200401d8b7c81df 0xc3413b883c8223) (w 0x174187811110e2 0x21fc01d8801109a 0x1761e3803b81de 0x1acc2ac85570935))) (q (q (w 0x36439b8997029a 0x1e5c3e688671352 0x216c17a887f076e 0x129c186883d0792) (w 0x21c401d80ef1002 0x200401d838f00ba 0x135c60a82448077 0x111458c82c480bb)) (q (w 0x21c044838481b3 0x11bc0eb40878aaa 0x119409740ef88ca 0x1d603a805e8223) (w 0x1f143cf81750f35 0x1ebc29280d8825f 0x1f142d287c1025e 0x1f2c3e440d98f9a)))) (q (q (q (w 0x1f1427087cd01b2 0x1bdc49340d98f3e 0x4be042808901de 0x2df43e2840b0f35) (w 0x2912099c79f0f8a 0x1ecc06c812f0516 0x3663cf87a30266 0x12c0448435011d)) (q (w 0x1e7a047c2db0092 0x1eaa097c7c50e8e 0x9c3db812f011e 0xf1c06c87c50f5e) (w 0x47e586811e811f 0xcd436287ab12ba 0x2243cd80ef13ba 0x1e9404787b30f3e))) (q (q (w 0x12403280470096 0x13c3e0806100c6 0x36401387b70f5e 0x21c3d2412f8f8a) (w 0x194023804b01b2 0x1ecc03080630092 0x1f1402787c1011e 0x1eac23f8110810f)) (q (w 0x21c3e686010786 0x3643d287c50f3e 0x12403280470096 0x23c3d9806100c6) (w 0xf243db4087825e 0x13b4043c12f010e 0x1e7c3db800d0822 0x120c3d541118f8a)))))) (q (q (q (q (q (w 0x1e7c042811116ba 0x12c06c87a50f8a 0x18c0248065008e 0x1f2404787b300c2) (w 0x181408f4111810e 0x1b143d5867512ba 0x22407789dd089a 0x1e9404787b3010a)) (q (w 0x12403280470096 0x10fc3cf806100c6 0x1f1406c80270f6e 0x4443d780870f92) (w 0xb041f640ef8f36 0x13ac209803f139a 0x1b143d586a712ba 0x21404489dd089a))) (q (q (w 0x11c02587a50f3e 0x184031804900ca 0x1ebc04387c9087e 0x1edc07787cd08f2) (w 0x3643cd8111004e 0x11e04787b30f8a 0x126267834b0731 0x1f743f384650641)) (q (w 0xdac024800d0fb6 0x133c17584d10302 0x22c2025c4e10b02 0x2164155884b0702) (w 0x2fac418406185fa 0x257448286c513da 0x20c2031c3ed0d5e 0x2502032c2db08ca)))) (q (q (q (w 0x1941ee86a70e2a 0x133c175800d00c6 0xa2441640638b02 0xa6400680631082) (w 0x160426782eb00c2 0x124385800d05fa 0x13440c0836b02ea 0x13842c085a50442)) (q (w 0x1a641a3404b8096 0x18e374885880c3 0x196430804f10c5 0x3ec079834f00bd) (w 0x20fa042c1bd036a 0x81c4834087886a 0xd1a044c4db12da 0x23e15e86930a3e))) (q (q (w 0xb401884a71691 0x229c5f540d9805e 0x18143c087930f16 0xbc018800d0c02) (w 0x1354276876a81df 0x24c436c89051306 0x3643be802f0062 0x3ce077804f0f26)) (q (w 0x1de43a38a330ee9 0x1b7c347876b078e 0x1e5c079878b125a 0x1df4017803101de) (w 0x122a017c78f01b2 0x2b943bc40ef9966 0xbc01580311202 0x1dd406c877d0f1e))))) (q (q (q (q (w 0xbc06c877d14a6 0x164436f868f0f1e 0x1daa015c4a70ed6 0xac3c2802f96fa) (w 0x364205876681b3 0x1bac4cf856c81b3 0x4340fb863504f6 0x1b1439083b11366)) (q (w 0xfd4357895d120a 0xb4394803108de 0x13c3c9806900ce 0x3643be802b0f16) (w 0x16943cb4067808e 0xac3c2878b00ce 0x1e042328a8a80cf 0x1df40168031001a))) (q (q (w 0x1a6033831101b2 0xb4018846f1515 0x1a43cb80670622 0xba016c0d90efa) (w 0xac3c287670826 0x157a015c02d0eea 0x1e3a016c4e3060a 0xe7c1bf402b8056)) (q (w 0x344120402f8a2a 0xdcc1ac4031848a 0x11c0d54067977e 0x11c31940698056) (w 0x366023863481a3 0x132079c0470c6d 0x11c31d404d808e 0x446023861c821b)))) (q (q (q (w 0x1b6015804700d9 0x47e023802b0c7d 0x4be01580470c85 0x4ce0158047111d) (w 0x18620d5c02b0c21 0xac55c41af8056 0xac30a41cb808e 0x7de015861a83af)) (q (w 0xa5a103c02b0f21 0x2b52139c0470056 0x11c00f4277808e 0xac057401f8056) (w 0x11c5bc40af808e 0x11c55642898056 0xac37042978056 0x11c5d64299808e))) (q (q (w 0xac21242c18056 0x11c01581d2858b 0xb9e02383f683a7 0x7520f7c04703dd) (w 0x1d0a0eac0470056 0x2d62186c0470056 0xa187c02b008e 0x1212001c02b008e)) (q (w 0xdea190c02b008e 0xc7a1a5c02b008e 0x11c0c7431f808e 0xac16a418f8056) (w 0x11c1c942d5808e 0xac21143598056 0x11c1bb4373808e 0x11c1ce43778056)))))))) (q (q (q (q (q (q (q (w 0x11c039437b8056 0x11c08740738056 0xac22d410f8056 0x11c28d402b808e) (w 0xdfe08f80d0808f 0x21aa1c2c1ab01a1 0x194a1c7c04f094e 0x1a9c1f3439383ee)) (q (w 0x1821ccc3af0e42 0x34431404d809a 0x18642b876308ca 0x91412181790b31) (w 0x1de03b8874873b 0xece2b0829d04b9 0x1d7203bc02900ed 0x27a437184c5071a))) (q (q (w 0xabc2f387210e3e 0xb02157c4af0aaa 0xa9432843c3829a 0x3dc0c08572854b) (w 0xf1c0c684d287cf 0xb8c1de43f381ee 0x21521dec4550a7a 0xb3452843f584a6)) (q (w 0xa3e1478372859b 0x1e1a1fbc28d06e5 0x11fc4ef44238a32 0x11361458962884b) (w 0xdca129c25306f1 0x4ba0d4c1a9034e 0x1ec0f643738cba 0x10a44c4437980fe)))) (q (q (q (w 0x116e1ed846c8853 0x2b2442e88a9109d 0x2d74418806505ca 0x26a448d44678fba) (w 0xbec42e857507ba 0xb6c23386010076 0x1f740328b5d1062 0x20c222dc45b05f7)) (q (w 0x116e3ee845b16ba 0x116c43085b70fb9 0x119e16d8c9688b7 0xbec432845b1062) (w 0x116e06c837a85f7 0x269c512814d029e 0x756253852503aa 0x11b641886b116b5))) (q (q (w 0x75423fc3c7109d 0x237423688610e92 0x1c54482862513d2 0x149417d88411742) (w 0x5d43ee41d590c2 0xbec42081d510ba 0x11b43d6885c83ab 0x213c01d87dd02ea)) (q (w 0x75443283c70c02 0x75617d884110c2 0x754273842d0fb9 0x1f720eac2fb1082) (w 0xbec42081d51552 0x213c238898883ab 0x1bd44d782c1078e 0x1d2436286c712ba))))) (q (q (q (q (w 0x18c409742fb8a4a 0x20c18c814d007a 0x20e1db82f50946 0x18b44d7803d0df1) (w 0x20c238811f0582 0xbec1e3884f05ea 0x21743a485590aae 0x112423683b702ea)) (q (w 0x219429281d50896 0x139c4308aa90c02 0x11fa041c7dd085a 0x219429280831132) (w 0x129c2368aa90c02 0x139c430817510ba 0x11fa041c7dd085a 0x11b4041803b0f5a))) (q (q (w 0x139c430817510ba 0x752041c7dd085a 0x213a097c08305fa 0x85411383150f12) (w 0xedc11d885f0662 0x19425381d50866 0x4bc041884105b6 0x18c401e831a8477)) (q (w 0x14a40e980f30d16 0x180401d85550dae 0xedc22384430476 0x1d24275883105b6) (w 0x129c041884103aa 0xf6097806510ba 0x1eb442789650fb9 0x217411d86010076)))) (q (q (q (w 0xf60978065007a 0xf44188b5d0fb9 0xf63fa880b055a 0x634032c1bd1321) (w 0x20e18e80f70a76 0x109a097c11b066d 0x22460941d394c6 0x372044c4db0aee)) (q (w 0x1e5410481ed0276 0xb8c1dd833881bb 0x6740f1819e8277 0x5fc65680b6833b) (w 0x17c3ce82e1033a 0x8e205bc03f0276 0x253456e859f06ee 0x28a09dc54d0eba))) (q (q (w 0x48453d40a3802a 0xa4431040b98172 0x2fdc08281b0833f 0x41622a898f089e) (w 0x20ca0d8c4570a7d 0x3c40441d5876e 0x3401e846508c6 0x7b627587f283c7)) (q (w 0x271c2928b2b06d1 0xfd40f6882f076e 0xf421c846508c6 0x78e0f18215001a) (w 0x78c0f6c4e70fe5 0x78e006803d08ca 0x78c01d846f03d9 0x45c27087f283db)))))) (q (q (q (q (q (w 0x7b401d846f0b96 0x3401e411783c6 0x78e23784650076 0x1fca08bc1170b85) (w 0x78c42841ed83c6 0x9c37681728477 0x45c2e5860b0792 0x5ce1a48323001a)) (q (w 0x3541ca85f3048d 0x2df4218845f0086 0x13843028773030e 0x5cc4d4834905c3) (w 0x942171c463022e 0x8ac37d42fb8516 0x132215dc2bb03ae 0x4cc15d823b06e6))) (q (q (w 0x23ac1c5816f08d6 0x27a437a89b9121e 0x1c5c38788a30c4a 0x149444a827b0e2a) (w 0x26a430284a70442 0x8ec0b9803d022e 0x46c1b3411785c6 0x45e08b81ec82e7)) (q (w 0x7b603d82a304b9 0x12c43b8029060d 0x21f441d884b0ffe 0x12c0ba87fe8097) (w 0x22b446e845a8097 0x1b14562886f0eb6 0x1acc4ae89131172 0x1cdc0a7814d0d5e)))) (q (q (q (w 0xaac42c8ca30852 0x21bc204800d007a 0xf1c41d887d0096 0x125c1c081708557) (w 0x212c17e84091076 0x20ec43e800d0556 0x12e3f3804b10de 0x12e0258a350ffd)) (q (w 0x1ffa0b8c29f0a85 0x12e02587e716ba 0x27b2155c1d70d05 0x12b215dc2fd077e) (w 0xb8e3f387ff0096 0xaea144c28901a1 0x21f442582fd0ba6 0xb94376860a8577))) (q (q (w 0x1ffc08ac027022a 0xc5640a804b05c6 0x1bf45f2831710b1 0xf441d888510de) (w 0x205449c804b062a 0xc663ff8815055a 0xb8c41d83150575 0xbac2a442bb8096)) (q (w 0xbf44e588b110de 0x12c442885900c6 0xb8c42583811076 0xaec18b8319062a) (w 0x26c0f7404b902a 0x11f43488055083a 0x1a8c47889590cf6 0x42c20e405587ba))))) (q (q (q (q (w 0x1c84353844107be 0x133a031c71f0cfa 0xdf4025409b8a96 0x3ec132404b8ffe) (w 0xf7c16b83208577 0x2574479872107ba 0x69c1c242e38d5e 0xe720d3c343067a)) (q (w 0x10d40b343158182 0x18aa18cc7d70fb2 0x11142334321888a 0x20120c5c18b100a) (w 0x42c076432393b6 0x2c941a34339812e 0x3b415e83630456 0x17c19c810707c6))) (q (q (w 0x4cc44e864f0d26 0xa2c1c880e103d6 0x11f420d841d16ee 0x23c433d85eb0d22) (w 0x1c5438781b30d4e 0x11142e5898304f6 0x45458b41b388d2 0xf6c2e580d3042a)) (q (w 0x6cc10a41158316 0x45401e84691546 0x51208ac4450076 0x38c01541458c0a) (w 0x11ac20e806901ce 0x1fe44a680af02b6 0x12ec5e581cd0fee 0x19ec1da89450b3e)))) (q (q (q (w 0x28c431286f50dce 0x4d438a87170e1e 0x111401486dd1306 0x454302800d007a) (w 0x6e42f884028057 0xf5449d80db05de 0x102c0648b5d0056 0x2b24302803712ca)) (q (w 0x18bc1b5402b822a 0xf6c01580cd00d3 0x122435385448057 0x11142e5840707b6) (w 0x24dc24640af8056 0xf422283db0a8a 0x33608a802b001a 0xac0668b5b0fa1))) (q (q (w 0x18142e2402b815e 0xb9a066c115015f 0x2a24428812b11ba 0x10741d78365057a) (w 0x2bac58380090836 0x19ec3d483e507ba 0x1894353895d13d2 0x282438a870f0e32)) (q (w 0x90c0608445171a 0x23fc57782c281b7 0x36a071ca8907da 0x38c3e38215053e) (w 0x2574353822113da 0x106c38c87a90e2a 0x2e34387867b083a 0xac08b8445019a))))))) (q (q (q (q (q (q (w 0x9ec08a800d007a 0x5144848214819b 0x1a9c38a8beb006e 0x3401e844513b6) (w 0x2f401b40db822a 0xf42228605171a 0x174205ec115001a 0x51410a84a71222)) (q (w 0x20cc08a8445006e 0x38e066841301b6 0x7bc325808f03e9 0x106c1b1812d0186) (w 0xf741f881c9012a 0x1a9c4ae81390cf6 0x282438a87170e1e 0xf6c2e580e3171a))) (q (q (w 0x454006803d088a 0x36c4178833022e 0x9ec01580cd0826 0x10544ce87d0811f) (w 0xac04783db019a 0x1f7c29281f4819b 0x25c09583f103de 0x127c3ed8221075e)) (q (w 0x19ec3d483df083a 0x1c3c38c86a712ba 0x18145b487150e2e 0xac08b808f019a) (w 0x454006803d088a 0x137c218832e8057 0x25741f687d705d6 0xedc35383dd05a6)))) (q (q (q (w 0xeac08a87150056 0x1ea408b87db093a 0x1052047c4450e32 0x13644b78a350112) (w 0x45404782210c0a 0x1ea424e83ab0056 0x11141ed81170e32 0x173428b81b68113)) (q (w 0xf45f58220811f 0xac044808f001a 0xdaa044c445022a 0x28f41b5408f8616) (w 0x25e2c580cf054a 0x23e04b808f0bfd 0x25e08a802b0112 0x25c066c3090915))) (q (q (w 0x22601581150112 0x1fba04bc5ff0229 0x11144f682a7017e 0xdc01583b9022e) (w 0x1ea404481150c0a 0x18141708c650e32 0x2e440158773088a 0xa944918115012e)) (q (w 0x25e0158115012e 0x9ec0c380bd0fdd 0x15845c2870b0bfa 0x1dcc04b858b054a) (w 0x2241dc8117022a 0x132c5c240978056 0xee42f8858d0b86 0x22404b85fb017b))))) (q (q (q (q (w 0x37a05fc1150056 0xf7c24f80ad0296 0x1c5438c86a70f52 0x133c3df85bf0ea2) (w 0x11422c83a3073e 0x2f408b800d088a 0x45405f8605012e 0x2241dc83db0e16)) (q (w 0x25c05e83950056 0x2f608a802b0112 0x16941728033006d 0x85413882d9026a) (w 0x25c05e829f0bea 0xae08a802b0112 0x291c2da848b0245 0xae015818a8067))) (q (q (w 0x1f6c1d589cf07d9 0x251439e4089893a 0x2f60098266812f 0xf8a05fca4d037a) (w 0x46200ec021003a 0x6bc34a40cf92ee 0x37e4748a7281b7 0x3b2071c5cb09d9)) (q (w 0x53c50440e78456 0x2dc461856081db 0x21bc3008ac8816f 0x14c208ac8430056) (w 0x8ec43782f30c02 0x210c08a84350056 0xa9208ac00d10ba 0x15dc48383a50746)))) (q (q (q (w 0x243412441199442 0x96c2ef41238802 0x14cc45e839f0a22 0xa8c15085610afa) (w 0x4b65f68be88257 0xa9409cc3271179 0x263c0f281b11026 0x2c141fb841a8317)) (q (w 0x1cac32286670396 0x158409482270eae 0x12bc09c88131966 0x1afc436820510ea) (w 0x7140f2818b120e 0x9ac21981b1131e 0x4b4413800d10c6 0x4e632281ca825b))) (q (q (w 0x1faa0c5c2350275 0x1f4c015880702ea 0x1cdc1e388088363 0x202c5f5871512ba) (w 0x6c440685b1001a 0xac40385cb0b36 0x34c64a41b1900a 0x2af440541b3801a)) (q (w 0x2ada0d9c8090366 0x2034013807906b6 0xac40a804f1022 0xd620dbc817100e) (w 0x1bd43d481b98902 0x1c8c3928443088e 0x20243b68a1f085e 0x201c1db87350692)))))) (q (q (q (q (q (w 0x34c40183cf102e 0x2054300804f1022 0x201c015870b100a 0x12744a18322838b) (w 0xedc0e2807906b6 0x13c408870b100a 0xac40a8601102e 0x6144024079900e)) (q (w 0x20543008079036e 0x6ca03cc8070056 0x20540278811076e 0x203417288070056) (w 0x20141a48809117e 0x1e42e284130816 0xac40a804f1022 0x6165548079900e))) (q (q (w 0x20220d9c42d00f1 0x18041e388170f5a 0x201440681b1102a 0x139c5208b7d1022) (w 0x6cc03c84110fd6 0x204c03cc7d3030a 0x1f3c1d087b0830b 0x48a0d8c5130a1e)) (q (w 0x15f42c682090282 0x22f41524123853e 0x5cc131400b8016 0x98c0b982488367) (w 0x6de1078213066e 0x98c134828506cd 0x103c27480b6838b 0xd341a98074816f)))) (q (q (q (w 0x6ec0da80850ac2 0x2160b9826880eb 0x6545fd417384be 0xf2c0c084d109ae) (w 0x180c483419581ee 0x5060a081ec836b 0x7261d387cf0929 0x41201ec03d10c5)) (q (w 0x6ec245410588ae 0xff20e5c6131722 0x6ba0e6c36b037a 0x4ac2fd41e58456) (w 0xd12095c5710c06 0x3645e640db81b6 0x8262a98706840b 0x83e1a1833d0709))) (q (q (w 0x209a109c03b1105 0x14c07b425b842a 0x1804007807880a7 0x9c624c872284bf) (w 0x12ec0b68af101ed 0x10c13882ad0dba 0x167c10b87210c4a 0x85e39186f50052)) (q (w 0xa86206805307d1 0x84c2f682170441 0x25ac07b42a38052 0x1fcc1388baa854b) (w 0xa8c1458221054a 0x26a403c8aa90542 0xa428b89fb078e 0x105c19885dd000e))))) (q (q (q (q (w 0x1e109804f0866 0x26a416482ad0fe5 0xa41098bab0426 0x4c05142a1882e) (w 0xa74169826707d2 0x14043828b2f0346 0x84c0ba84110dba 0x176402789fb0052)) (q (w 0x32c410b83c71352 0x1c8c13886e30dea 0x105c1e382a10e3e 0x2cba009c04f0052) (w 0x59402985bf0162 0xe0a029c2130086 0x13fc597833b05a6 0xeac02981750dba))) (q (q (w 0x32c42ce89a91752 0x1b8c37a83c70e02 0x84c38f872304e2 0x2fdc141804f0052) (w 0xa82029c5e3050a 0x13c0098053078e 0x4e0278221082e 0x882029c2ad0105)) (q (w 0x1b140dc4083809e 0x29cc359895d0dea 0x20cc21d8437076e 0x28e2aa855b0e9a) (w 0x28e05180df0bcd 0xedc41983150b51 0x179c39186f50b3a 0x10440cc81508163)))) (q (q (q (w 0x30412287df085a 0xc3206fc95d07e2 0x1fdc06f86c50de6 0x1d34419843b086e) (w 0x28e05180b10aaa 0x28c4178a1710a1 0x14c1e380831352 0x84c21984170026)) (q (w 0x8f2003c25f000e 0x8a40b780a3816a 0x1964324817d0002 0x86406881111492) (w 0x27a43368b310e8a 0xedc2d081d10e42 0x2c62f387230dea 0x2c442880df0fed))) (q (q (w 0x2c62f3872107b6 0x1914140822b0355 0x20cc18f84a70656 0x10ec058873d105e) (w 0xdb42f3872113d2 0x11f406f87208163 0x10ec29487f70f4a 0x15542ad855d10a2)) (q (w 0xf1c4d480830162 0x97c109841700a6 0x145c2f1826b06da 0x29a003c433000e) (w 0x98a053c04f0c02 0x29043fc40b1817a 0x2c40d185011962 0xa403885e30a2e))))))))) (q (q (q (q (q (q (q (q (w 0x1bbc1794071809e 0x10d43ef804b009e 0x8ca058c4690056 0x276c20e841b05ae) (w 0x257433e843507ba 0x1c8438f80630d4e 0x26a40658bab0562 0x13c014824b007a)) (q (w 0x6fa05ac02b0096 0x22205ec0b50772 0x25743d483dd05a6 0x2eac39087250d4e) (w 0xa402087f3086a 0x106015804b009e 0x3004044c0c10e19 0x137c28289a90082))) (q (q (w 0xa401e80bd0e16 0x106015804b009e 0x13ac4f783550fb5 0x2d205ec03b16ba) (w 0x2c411080bd062e 0x2d601d803d009e 0x1b8c37a81590315 0x7d410d86250cfa)) (q (w 0x2cbc390871f0e46 0x293c166862303f6 0x211c422884314d2 0xec23480b50e82) (w 0x2d60278029007a 0x2e442458009107d 0x34c01e84c70a96 0x210c03781790e02)))) (q (q (q (w 0xa7c12180c1148a 0xa7c5228843094e 0x782065c04b0056 0x27a4065860b05ca) (w 0xbf42e6871512ba 0xac423852501a6 0xacc2f540cb8096 0x260c504870f11e2)) (q (w 0x51401d88a104f6 0xac06580d305fa 0x7e461540cb8096 0x15542f3872112ba) (w 0x228402788471086 0x37c4b287d881bf 0x3243ec40df8b7e 0x20b41ce8a25107e))) (q (q (w 0x1c844f480df16b6 0x22842aa83310bce 0x764069803b016a 0x210c065804f108e) (w 0xcc405340df855a 0x68417941458c02 0x5e414584350442 0x54601e82450486)) (q (w 0x10d45e786d50711 0x15542d4882e8317 0x21520ccc435156e 0x5e40cc838f04a6) (w 0xbcc0c5828b0482 0x304027803d086a 0x2d6c18b89a902a2 0x37c069803b009e))))) (q (q (q (q (w 0x32c0ec82ad028a 0x29dc11281648317 0x54406a8c0d047e 0xec0278701082a) (w 0xcc40c585bf01be 0x51406989a9016a 0x35606581d9055a 0xeec1a683290d91)) (q (w 0xa0c5fb8ba902ca 0x10d401e41518bc6 0x2b407081268333 0x22940cc83df083a) (w 0x1a9c33e8151112e 0x254c0a987210e3e 0x90c145829d179e 0x37c01d804f0e02))) (q (q (w 0xcc40c585bf007a 0x51406989a9016a 0x3545ae81d9055a 0x2f442840ad8196) (w 0x2f601d86d510aa 0x1b242b0834f0069 0x2294194832d02a2 0x994112816517ee)) (q (w 0x2f4145896b14ee 0x37c0278701007a 0x2d4198818b0b7e 0x76415680d3028a) (w 0x2d7405686d30182 0x59201ac0cb01aa 0x592056c2831752 0x17042f1805903ce)))) (q (q (q (w 0x1d1c4b28043015a 0xcc40c585bf006a 0x7641568145016a 0x34c38080cb009e) (w 0x100c0e4802e806b 0x3264309823f0602 0xf440de8b65149a 0x14ec452817706d6)) (q (w 0x6dc0a28596805f 0x6f450d8c9900ce 0xbc02781cd06d6 0x1414027803501a6) (w 0xaaa017c317080e 0x27c499838d057e 0x19f400e841d0836 0x1c7c35389e90c8a))) (q (q (w 0x10d405885e70e42 0x11a41b581570fe2 0xa436e80a70076 0xc5c1888505005e) (w 0x13c01a80d3007a 0xd543f9401d87d6 0xff44528266805f 0x327c01787f08087)) (q (w 0x2c0439086b912ba 0x13c4145829d179e 0x2a4060804f006a 0x180401d801d07b2) (w 0x64a033c0d3007a 0x34c0e282410376 0x74c58040ad806a 0x13c01a829d00ce)))))) (q (q (q (q (q (w 0x34c00e83d90152 0x34c00e83d9015a 0x34c00e83d9171e 0x22942864067806a) (w 0x16a40a1854b04ca 0x3043ed86d31602 0x116429c8c54815b 0x17460a823f0a1a)) (q (w 0xb3c16880ad018e 0x10cc093405d8152 0xcec168841b0156 0x16c14283c50752) (w 0x225c53a805e80b7 0x8c38f867d00b6 0x2bdc3ed80a502a6 0xa2c14e81970a3a))) (q (q (w 0x91412184cb099a 0xec4d4848f00ba 0x13c01e86010b7e 0x137c02280d307b2) (w 0x23042864023806a 0x70a02dcbf7114a 0x137c5ce405f823a 0x29600e80670046)) (q (w 0x90402f84cb00b5 0x48406b405f8662 0x160c02e805b0386 0xa7c2b0803b091e) (w 0x29402f829d0536 0xf6402280230662 0xd401e806709be 0x8e069801d009e)))) (q (q (q (w 0x133c17586cb0fe5 0xa7c0ed803b0b06 0xd401e828b053a 0x116069801d0046) (w 0x20fc0438aa5105d 0xbac04d405b90aa 0x25744788a730bce 0x90a02fc6c50d82)) (q (w 0xf42f2848f00ba 0x17606983d9009e 0x552024c5810091 0x2a41328149050a) (w 0x133c3b082ff01f6 0x114121406784fa 0x1c2c033854b0112 0x12401d848f00ba))) (q (q (w 0x34c00e83d9008a 0x5cc12140458046 0x34c0c9807f0376 0x2e3a024c241006a) (w 0x26a402d86d50182 0x124145829f0076 0x13c01a80d3007a 0x44c01a87d08093)) (q (w 0x8c02283d90092 0xf62011c0d3003a 0x1804007404581a6 0x106020803a801f) (w 0x17ec00781410b19 0x1140208601053e 0x3e011801d01a6 0x29c01d802f0161))))) (q (q (q (q (w 0xd4069803d001e 0x1fc400e80230106 0xd43f8400f806a 0x3e007804b0056) (w 0x2fa00ec3131755 0xc7410f80f70cc2 0x3c3f9801d00ee 0x762cd85cb007a)) (q (w 0x3c28b831d0269 0x3c1e3801c8047 0xab401d82210046 0x10b415687d0803b) (w 0x76007801d09b2 0x45c011c4ef01ed 0x23c41e3800f0076 0xf428b8a590e1e))) (q (q (w 0x172c007813f001e 0x23c452787de805f 0x10e401d89870e1e 0xdd423487e1007a) (w 0x7401e800f005e 0x2aa4457402f8076 0xec007802f0c16 0x1fda00ec01d0b96)) (q (w 0xec22e87a707f6 0x1fda017c04b009e 0xcec28a854b073a 0x1d9411f80e10842) (w 0x1c7c452867d149a 0xf1c01784ef0362 0x6340b4817f1196 0xf401d800f02f2)))) (q (q (q (w 0xbe00e804b009e 0x13c2f189fb00e1 0xd636e800f020a 0x192020c4ef0591) (w 0x4142f180350a76 0x1bd438f86e3001e 0x4ec59740358e46 0x14641578209059a)) (q (w 0x1cc42aa88dd0ff2 0x55c00783db0ff6 0x1c8c37a86e30cfa 0x7a45b2871f1226) (w 0xf40278041006a 0xbc00e804b0076 0xec01e84690fee 0xa42118012806b))) (q (q (w 0x4e025804f001e 0x6f400389ff0085 0x1c7c4f4867d0026 0x326455480370e42) (w 0x123c12080310082 0xd41e38a411352 0x414027803d0076 0xbc007801d0096)) (q (w 0xec2ea8244800f 0xa41e382ad0fe6 0x13c01e800700a6 0xbc007801d0096) (w 0x1c07b800e800f 0x5a40428a5c800f 0x1c14f801380de 0x1e003829f0486))))))) (q (q (q (q (q (q (w 0x3da00ec29f0485 0x3c1e4800f000e 0xd8c0fe400780f2 0x142c174400f857a) (w 0x175a014c1bb1732 0x1c2b4402f800e 0x1062fb87ee806b 0x10e28081a909fd)) (q (w 0x1f6a022c14f0785 0x12612b87211662 0x1f62029c02b0fb1 0x3401e405b886a) (w 0xac0b187f080bb 0x196302804f0096 0x102c2098a871855 0x1abc013802b00ca))) (q (q (w 0x854027804b0142 0xf0410987d9000e 0xbf40038215007a 0x13c025802b004e) (w 0x10444f087d080cb 0x19e0328605015e 0x28454e4071806a 0x45c00382150107)) (q (w 0x21420280e2810b 0x194033803b00e2 0x212032c04f0096 0xec027804b1046) (w 0x85458b8065055a 0x13e03285a5000e 0xc607b842b0061 0x1c643d489df0fdd)))) (q (q (q (w 0x12c21c8c650fe6 0xc455480370c02 0x1c006803d009e 0x3ca018c035075a) (w 0x75c1bd80bb0a5a 0x191425884b3035e 0x25c07480eb044e 0x18943c68b05083a)) (q (w 0x19ec38b86f50e2a 0x1c10a89090e1e 0x13c01b87f30872 0x18043fb804b022e) (w 0x2aa401a800d007a 0xc601887d1085a 0xf43008b110095 0x1960038215001a))) (q (q (w 0x10ec24082f106b1 0x1bd43d486cb086e 0xf243918725007a 0xec1488769085e) (w 0x214441983b700ca 0x2aa40ba874d0476 0x1f7a033c007042a 0xc45208067055a)) (q (w 0xc4156804f10d6 0x11a402487d680cf 0x126003803b009e 0x124038c3c90079) (w 0x19c01882ad1482 0x1f5c3af87368093 0x124006803d0fb6 0x85403380311482))))) (q (q (q (q (w 0x25e40254049800e 0x19c00382150c02 0xd62024c0491552 0x124456e80e901ca) (w 0x15544178a89144e 0x1cdc64482ec810b 0x27a437a88eb010a 0x1c84391862512ba)) (q (w 0xf2401e89e50ed2 0xab452080490076 0x85411380670062 0xc60278221000e) (w 0x17ac36583990c41 0x1f8c3ed829100be 0x2a7c300803b1352 0x85426f8227009e))) (q (q (w 0x14c0258417000e 0x1c2c3ec870b0062 0xc4385805b0062 0x14e15680348093) (w 0x126024803d001a 0x1fec3f985f70fad 0x13c01a800d007a 0x124018841516fa)) (q (w 0xb9402087f2806b 0x12c006803d0c02 0x14c02780370056 0x1fc201ac049006a) (w 0x1adc029806505ca 0x20fc0f18049009e 0xc6201ac031006a 0x12c30087df133a)))) (q (q (q (w 0x9c01e82270056 0xd43e88007042a 0x10601887d90062 0x26a43b486bd0fbd) (w 0x9c11380410076 0xc40038215006a 0x277446e82068083 0x1b0c45981f516ce)) (q (w 0x145c253834b0c7a 0x1804531802f0e7a 0xcd45d783550426 0x1c10a822703c6) (w 0x10d40278041006e 0xc401a8027007a 0x1fca017c02b0096 0x59c020882f16ba))) (q (q (w 0x1c10a8227005e 0xd4013803d086a 0x2d740ea402f8062 0x45401d8b17085e) (w 0x1c10a802f0476 0x10d40278041006e 0xc401a8027007a 0xbd45468626805f)) (q (w 0x20fc5438bc31086 0xd40138041005e 0x1c10a8031044e 0x20b42038b88805f) (w 0xf1c0174031805e 0xc601781830062 0xbc15683b90fa1 0xde066808e806b)))))) (q (q (q (q (q (w 0xfe201dc317005d 0xbc02780070c02 0xd4013802b0096 0x2d6c58b803107b6) (w 0x854017803b080e 0x1f94003c079000e 0x3ac072820e804f 0x1c3ab882710ea)) (q (w 0xbe0038c728057 0xc628780750a19 0xd9a01ac22b041d 0x6cc12e81c100b2) (w 0xa7c00e801304ba 0x82c0374013801a 0x1fc14f800d02e6 0x46c00a401d8026))) (q (q (w 0x82c13182690156 0x1ec00e82490312 0x4e14f800d0026 0x106a00ac13514b1) (w 0xf403088810f32 0x2f0200ec007001a 0x15c4092828703be 0x26fc3018bd70256)) (q (w 0x3c25c403b8a66 0x13d4003885700c2 0x18941258535020e 0x7438c87a90e2a) (w 0x19ec030841d013e 0x27f401e8a590e1e 0x220428b800d0f32 0x122a007c0070076)))) (q (q (q (w 0x204c5c881cb025e 0x1c29a8571001e 0xa44978560801f 0x22dc01985ab0053) (w 0x3400784a710da 0x215a019c0070ae2 0x1c2b8806115be 0x2bbc1d881fc8083)) (q (w 0x107402084db1072 0xcc42b8061003a 0x3c25384ab10da 0x1c644ae867b0f52) (w 0x29643cc87150e1e 0x3401e84f51102 0x14d408385170076 0x1ff2007c0070496))) (q (q (w 0x204c019c00700d2 0x1932020c007004e 0xfc406182f703ee 0x1abc0a6822f07da) (w 0x1c5438786450926 0x9bc2538c0b1412 0x1e6442b806114b2 0x1d5c440882710da)) (q (w 0xec28b800f0082 0x126003800d007a 0x142c59d81dd119d 0x3c02482d90b56) (w 0x1ff2007c00d0a6e 0x2422024c0070e5e 0x209c3cc801d0d3a 0xdac003800d1102))))) (q (q (q (q (w 0x143c01d804902d2 0x3c081833b0ae2 0x12e06784ce8093 0x329c5d181eb0575) (w 0x136c3bd83cd05fe 0x40c01d800d0606 0x1245cc85711436 0x1a742e8404f801e)) (q (w 0x9ac4408799003a 0x13745d381911252 0x34027804b1666 0x2e64081833b0076) (w 0x15c40248a1b0062 0x2e9a018c007001e 0x30440148b910db6 0x2e6401888b70916))) (q (q (w 0x15c400680491436 0x1c3fe400f801e 0xc600388808053 0x1c40980690fc9) (w 0x12e003886c8093 0x2bbc32a86670839 0x1272027c3f1013a 0x302c39d86c306c2)) (q (w 0x9fc07640538a5e 0x103c06e8b9080b3 0x20e412d84e9007e 0x191439b8227030a) (w 0x129c2e8871512ba 0x220442b827b0f32 0x3c020804b0ae2 0x1c006803d0076)))) (q (q (q (w 0x16e00387fd004e 0x11dc24e8b4b0409 0x1a9c4ac86c30e2a 0xcca02fc6a311e6) (w 0x43c01f86af090e 0x1d5c24e83ab0fca 0x13400e4065800e 0x241433e84771696)) (q (w 0x19436286c312ba 0x13a402f83dd05ae 0x14c02c89cb1072 0x21b442b80611092) (w 0xf42cd87571102 0x76003800d05fa 0x14c169805f07b9 0x212400e89cb00b2))) (q (q (w 0x2204436885700c2 0x16c17e80290eae 0xf401d800f0082 0x1c27a859b001a) (w 0x25434881ee801b 0x23c41cb83df07e2 0x1c3c0a686a712ba 0x11142e88a090e2a)) (q (w 0x215c030827b001f 0x2204424800d0426 0xc84424401d800e 0x2b0c3f2403b800e) (w 0x17ac409828b000e 0x1c00682130076 0x1361e7803c8077 0x166109805388d2)))))))) (q (q (q (q (q (q (w 0x220400e803b001a 0x1c279401d800e 0x16e00388488077 0x20e202fc00710ad) (w 0x1c43d4065800e 0x1d6003887480cf 0xb2a03cc0070c19 0x1c617407b800e)) (q (w 0x216003875480ff 0x42043c0070b9d 0x1c00c4011800e 0x226003819a8033) (w 0x11a047c00715a5 0x1c0304047800e 0x256003812c80c3 0x234a003c0070c11))) (q (q (w 0x12c03a8a4f195e 0x91204bc99900ce 0x2e54522409b8192 0x138c0c384c1033a) (w 0x15ec39f403f807e 0x2962bc83028143 0x652053c3c707cd 0x8418740a9878e)) (q (w 0x2ae5d982d48043 0xdda056c5550589 0x11e402a40af838e 0x2c6381803c80ab) (w 0xf205ac3510079 0x114401e40bb86ae 0x2fe07e803c817b 0xf2061c0f90079)))) (q (q (q (w 0x3fc01e40c988a6 0x32e20b835c807b 0xb8a066c6030231 0x11bc05640cf88f2) (w 0x56c0f980ae815b 0x8d456e859f0472 0x1bcc25d84ff11a6 0x27a4489867d0dc6)) (q (w 0x2be50186a50db2 0x2a069c43b0581 0x34a06ac60301de 0x270c1b540d3886e) (w 0x146403340d7860a 0x8b414b40dd80ea 0x37e33e869b083a 0x38e17b82d71161))) (q (q (w 0x19f406f83430835 0x16bc26e802881bf 0xde40a385610736 0x180c51081b50aee) (w 0x6145c2802681db 0x152c25484c702f2 0x1b642bf857d0ac2 0xaa077c5770096)) (q (w 0x1d2015c25b045a 0x7b2077c0dd01de 0x2640c780e102ae 0xf7c1ee841d04b6) (w 0x23cc33e869b01be 0x3bc02e80750562 0x1842bf857d0ac2 0x148c29084a907d6))))) (q (q (q (q (w 0x17421a807501ba 0x19427480288133 0x16bc076804b1396 0x1a841bc85610736) (w 0x180c28b83eb0bf2 0x2b1a076c05d086a 0xaa406f88890d86 0x12842fd86a104b6)) (q (w 0x145c076805f01aa 0x148c29084a90562 0x2dfc02e84350c06 0x3540c240df8c06) (w 0x37406f809900be 0x19e204cc075010e 0x26402d8975012a 0x37404385170c06))) (q (q (w 0x37e38f88fc8133 0x9d2076c21304b6 0x3b4338825109f2 0x96c14884a9044e) (w 0x19f458240ed8426 0x3a4072837e81df 0x15942b384f7083e 0x1074015827481cb)) (q (w 0x4cc07484208057 0x39421d80d901f3 0x11a42b2856709ee 0x93407640e58cfa) (w 0x92c25485090842 0x148c07286e30cfa 0x11a415880750a42 0x952076c0990426)))) (q (q (q (w 0x10cc20c85e304d6 0x39407684fd0056 0xac428b86710cfa 0x1d429185210952) (w 0xa441258469010e 0x84c06f80990426 0x1cfc014402b8132 0x152c06e80df830a)) (q (w 0x39604c8213000e 0x4cc094857b01bd 0x3b6158843b01b2 0xac4076892100e5) (w 0x1d406e85230a42 0x3b604c821308d2 0xa540a6821d0571 0x36413586690266))) (q (q (w 0x10cc21d85e3021a 0x5341bf40fb8562 0x3ec03940fd829e 0x1c9439387a90c52) (w 0x145c076804b149e 0x148c29085190562 0x84c234808700ea 0x106a039c0e50132)) (q (w 0x179c38f867d0682 0x28a076c07508d2 0x6b4000822902b6 0x43413586490cca) (w 0x10cc21d85e30222 0x19b4371850901da 0xd042f387210e3e 0x12a4158851700e6)))))) (q (q (q (w 0x11a403a85230a42 0x21c01580990426 0x39c322400181ca 0x1912039c06b0842) (w 0x12a40398281006a 0x10ec08886530876 0x19f439080750562 0x11a414985ed0e3e)) (q (w 0x5e404d40358426 0x1ce512805f1492 0x2dc14280b90bc5 0x12c0398065081e) (w 0x9c0c280290142 0x27a412d805b00fa 0x11a414985ed0e42 0x27fc1d940738426))) (q (w 0x31c123802902fe 0x7c42b0825b0202 0x19f401a8185004e 0x11a414985ed0e3e) (w 0x39400080730426 0x148c29085170056 0x21c03a809901ba 0xc05b00e2))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15704367188),(1,846781817947980022985718611998),(2,17613853160288775911932482322849480708),(3,128658296529007),(4,188022595969046),(5,1148557009375445175),(6,17114734827),(7,4686035996358533095484),(8,13422469189),(9,140203437547703),(10,208922913775707),(12,14228717637),(13,41784394915849),(14,138554640261332),(15,382843903960907794),(16,3136257265096450080786),(17,14094370935337068257374),(18,1153061708312830135),(19,152),(20,168),(22,127008023060649),(23,1148556459552653502),(24,2064508),(25,14429905049),(27,140203236450487),(28,9335138000213634621628),(29,131957033337000),(30,873801142919979098),(31,8855477597407708258457),(32,215),(33,60149798141751235799932432834730622980),(34,4169315483214024024068),(35,2877989338365145890834),(36,1761449),(37,1884262),(38,1761370),(39,103366773562278190124818451),(40,9408897950511454011578),(41,14429446239),(42,38386789383549439405834308),(43,1720444883825385534),(44,17047412831),(45,1736788),(46,2089050),(47,1753174),(48,1753183),(49,1724930340437008413),(50,1638472),(51,1966192),(52,118209782292633),(54,220457316237342),(55,140200283398310),(56,1744986),(58,1917034),(59,131957099847791),(60,17249059056),(61,12282290278),(63,1414232541736960026),(64,1400997),(65,69827377741883),(66,139654890127590),(68,1612420623699329062),(69,3468379743010341568580),(70,57491179856237720010607245752063377412),(71,1917027),(72,481936843014193202),(73,13020446739),(74,77380661434357070761205949),(75,8855491124145750261802),(76,17114677357),(82,132506654990537),(83,1044962121438789801),(84,1071983719874207913),(85,14500744182779632386066),(86,1039908020563920274645999386628),(87,153825908923971415574941053860268370083844),(88,1327194),(90,129206375243866),(93,129206240960602),(94,139103053652058),(95,102815008776282),(97,102814874558554),(98,1153060608600088763),(100,139103053258842),(101,1053955576127045723),(102,9408979020804250853545),(103,12655038442301070958677),(104,1747438439814627332),(105,34155585908381434494828548),(106,1148557009375387831),(107,1044962121573015735),(108,1769956437951479812),(109,222852783929093840212819329028),(110,16108044397),(111,16175186151),(113,3800452668132514504771),(119,1878052727767392285),(121,1783467236833591300),(122,172627285237786),(123,1745058),(124,970649566351532557253931917358),(126,2878034374362090708996),(128,113262516986039),(130,1139532216055324835),(132,1540314094212178007),(134,1823999633479925764),(143,213860246470686),(145,631422266634773353762209095863),(153,215509513912350),(155,572019282264383510),(156,17780412352524943700879271995273265156),(157,18482006821439823091943128905249836893707829378044272576839684),(172,195720317820963),(184,9408911463508352622755),(189,1612350795918204963),(190,161631296610338),(194,182),(207,4685914397519326437426),(211,2170443155347414701820859834843140),(213,1751936541212688388),(231,3416099),(235,1769950939722170372),(242,1787965339372634116),(247,351306061715791890),(250,1914091971288031279),(253,4685981960860928294960),(255,1531270607113969701),(256,1612345298024710191),(258,277323052425806766473933455364),(259,34155142983842989261160452),(260,1657386792527945775),(262,1657386792662163501),(263,264946674236677399775751061508),(264,7416352313939464470549),(265,2080894),(273,4686036004055584063548),(282,13355929156956256428111),(283,563009331613106212),(295,127005875314711),(301,1523770),(304,1148544911123341475),(313,314460346836157933512206548996),(314,4685968444563615367218),(315,1769965786551910404),(320,3448867),(324,314470321617926425320769159172),(327,2170443155347562347837641692774404),(331,225328059175747842285173432324),(332,46733874995221),(344,5),(346,8539208914063286591853024137355333),(347,1657386792527667233),(352,34155032438489284604035076),(355,1148544912935313583),(367,11953868503918762827842),(371,3991987215282628121533946897725072046939062276),(381,11585415498807734845482),(387,508967238213738569),(399,1747458785141817348),(402,4612194984565217648713),(408,1153060608600146107),(412,1270046982769172501),(428,7464241205068825641104891594375172),(434,193520355352645),(437,1761442),(439,126941195970631135958483012),(440,132506654793897),(445,1765473183786131486),(457,1274554980711415812),(471,1585329197416144975),(478,9335137985918976737481),(489,193520154091551),(491,13578415989046484197455),(505,1044962121438789815),(510,129758144356522),(511,140203773485214),(530,4169428082003620323401),(532,3800452665383265574944),(542,186923084324941),(550,860257354729054281),(560,508957341132595245),(571,1540287703517159503),(574,210015244476447),(606,77077544288008006911967382),(626,1040449724912836771),(631,14094370921041806483550),(641,881511234947517659560595226660),(661,4685954936513512529942),(671,139104396091548),(675,132507192090782),(701,132507192058014),(711,23891632173),(723,4685981958111075426377),(726,59380205125682),(733,210564866203708),(749,1724930340504166426),(784,4685914397519326462002),(785,572015983461122086),(786,3449189),(796,126940605530679197676290068),(798,28454961202),(802,28253634610),(810,28723396658),(811,3514711),(819,3514715),(824,3416379),(828,1148557009375559900),(830,3416411),(838,3481929),(840,210015244501039),(845,27985199154),(851,3449173),(862,25703538738),(869,572007186294161470),(878,15705358435),(881,3416427),(883,3481963),(886,1085496718316200105),(890,3481969),(893,27716763698),(917,28723396667),(923,1540287703517159497),(935,195720318378052),(946,1058449279075770522),(961,8892402629444485013660),(980,3514721),(1098,25502392433),(1101,195724143591522),(1113,3481957),(1122,1630363545428901930),(1125,17047396447),(1129,1630365194897940522),(1130,1071985917487964323),(1134,195720653889581),(1137,187473981136964),(1139,572015983461122098),(1144,3383679),(1145,3416405),(1146,486445390779555913),(1149,3514709),(1150,210015244476475),(1154,3416445),(1159,1603350194404778020),(1161,3416421),(1173,1071984270166646953),(1174,1612358493171146790),(1177,196819964190790),(1178,1612358493171146822),(1190,13355938164705535516714),(1198,3449175),(1201,572013783363952702),(1205,104465886945443),(1210,1153060609002741948),(1212,68727060881467),(1215,572025879535648827),(1217,25502392412),(1220,1540287703718486089),(1225,25636626463),(1227,4058747620860099223622),(1239,1657386792527667248),(1240,1657386792662171721),(1242,1058450378587398298),(1243,1720444884228071511),(1258,210015244443679),(1265,172627486793754),(1268,3449191),(1276,572019281996005426),(1278,563009333626634290),(1305,1477242805889343558),(1308,27985199163),(1310,1040435979809480854),(1314,127006345191593),(1317,1720444883825385559),(1319,1720444883825385566),(1320,1720444883825385563),(1322,1148547113099706558),(1351,1153060608599883932),(1352,22817710157),(1365,1270064574820999191),(1378,1585318751988457545),(1383,186923084324937),(1389,13355938164155175510058),(1390,202317723713613),(1392,193520355418141),(1393,188025011888150),(1395,69825901289551),(1397,186923151433747),(1398,186923151433757),(1399,1540282755445907475),(1410,1558297154224087069),(1411,22817710109),(1419,17047027771),(1422,855784545655709849),(1423,229255355883570),(1431,572019282264440900),(1433,117661368910023),(1437,1085496718383702182),(1450,25569280050),(1477,1531292598890307604),(1485,186922681532453),(1491,1148547113099509926),(1493,1720444884026613847),(1495,6308929565),(1503,1062978718233223331),(1509,563012082405703748),(1527,1148557009375371451),(1531,139101912670395),(1536,127005875314838),(1612,927846539149631651),(1613,17047175336)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2314786 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x9d2015c033004d 0xa4427c82130952 0xe3413940358426 0x1b9447d88c5160e) (w 0x244322872b04ea 0x84c25482b100be 0x61429185210056 0x4c412c4073806a)) (q (w 0xfc406c82730266 0x19cc47d8657160e 0xac02f86450e56 0xd403985650ace) (w 0x148c29084a90562 0x411381850426 0x182015c0750132 0x84c015803580a6))) (q (q (w 0x152c06f402b8132 0x179a039c5e900a7 0x1c844ea8ae10512 0x17c03086450d8a) (w 0x148425482b10082 0x1d404c82130a46 0xcfc462407d8002 0x34433281ab035a)) (q (w 0x1a9c3718b07021a 0x11cc2f387210e3e 0x11a457040878aca 0x1a9c31c86c301e2) (w 0x2c1c059827911e6 0x4cc068865304ee 0x21c07e811f00da 0x8a411582950526)))) (q (q (q (w 0x1b610980750562 0x15e02b80730095 0xf7c223802107c1 0x15c39086a70462) (w 0x148403682290456 0x26410980dd0a46 0x1f4015800100ea 0x11a42ed85e68003)) (q (w 0x2c09180248057 0x4c0c240258c06 0x2fdc131401384b6 0x15e1af8adb0346) (w 0xdaa036c06111cd 0x129c0254073802e 0xf7c060821080fb 0xc92043c43507e2))) (q (q (w 0xc4032806700c2 0x26605d850c8123 0x30c04c87830079 0x26621f89fc807b) (w 0xac427f81a70a01 0x2ba04dc4f50002 0x1d4000804b0a9a 0x1da050c6dd0562)) (q (w 0x28e23c8bab09de 0xfcc01d81091801 0x3dc051872112ba 0x169c02540af80e2) (w 0x17c0338065015e 0x226c0b540af80e2 0x234c01481a302fe 0x403a808f00ee))))) (q (q (q (q (w 0x1b8c390862500ce 0x89c0cf40b38e3e 0x84c02f825b011e 0xf405f8546816f) (w 0xdc4226804a807b 0x614057802912d6 0x3dc1e3806500be 0xd6403340af8426)) (q (w 0x278c56284dd01d2 0x3bc37a87a9014e 0x1c94178804b0ce2 0x1b2c4b1871f0e46) (w 0x96c1488b1711fa 0x1c4158806500be 0x2bc10983c71196 0x17c05980a2814f))) (q (q (w 0xef45fb80388147 0x29426d80cb09a2 0x41400b818d0146 0xf1c038818501ee) (w 0x19fc2814017814e 0x5fc0b581ab02da 0x13fc01481a30686 0x8ac31286e30a02)) (q (w 0x293c47387210e3e 0x61400b804b000e 0xf6c0008075011e 0xac403880f702ae) (w 0x5e05383111196 0x326421080e11369 0x2efc1fe81850676 0x1e438f85330cfa)))) (q (q (q (w 0x5c06284ef037a 0x84c46580f700e2 0x2cec01f8184802f 0x129c02584e30302) (w 0x89c58b8621004e 0x96c05b805f0522 0x29c03883c701ee 0x3f200bc213002e)) (q (w 0x244c2ac855711ba 0x10a43578997086e 0x1cdc17a84a7084a 0x1ec0374039876e) (w 0x15c16f406f830a 0x15e48986e30e9e 0x1bc4044820902f9 0x19fc32d80570db2))) (q (q (w 0x6140d581d7053e 0x129c15882290456 0x19c025854d0002 0x56409d405780ea) (w 0x7d435d8089041a 0x1b6437888b30dce 0x2c7c31e86450b5a 0x153417c82f700ae)) (q (w 0xac400080750142 0x12c253805d00ce 0xbac25e818480af 0x257400483ed0182) (w 0x1544022408980ba 0x2b1425189af1362 0x60404486c50de6 0x403a83b70052)))))) (q (q (q (q (q (w 0x17c033806100ca 0x3dc02e82c70562 0x1161e3801717de 0x18403280390095) (w 0x114158805f00ce 0xf1c00b8bef00ba 0x60401d84ce808b 0x235201dcba70b02)) (q (w 0x12c2c0803b1666 0x19c03080650072 0x17402282b100be 0x3dc1e3801717de) (w 0x3dc13081848073 0xf6c02f8057002e 0xc441e3801717de 0x4f412140398072))) (q (q (w 0xa7c0b889b507fe 0x5c07b8039030a 0x2ac2a880f88073 0x4158809b041e) (w 0xa3c210403b80ea 0xac401d80eb13c6 0x10a01dc075160a 0xbea022c06b0aa6)) (q (w 0x2a40b58a550346 0x145202bc58101ee 0x2e9c27180811666 0x89c0c3892b00ae) (w 0xea02bc581078e 0x163c582804502de 0x19c433e86e30976 0x1d400082b11226)))) (q (q (q (w 0x1bc415b84a28077 0x4047803b0d86 0x93c1f7403b876e 0x2e9c33982eb12ba) (w 0x19c032803b00ae 0x17c03080cd007e 0xf1c014807b004e 0x9b402e84c3030a)) (q (w 0x11600b803904b6 0x34c16083630835 0x1b642d683d70b46 0x1954333869b0de2) (w 0xbe44994057894e 0xc7c06c811f06f6 0x15e10380570a4e 0x15a035c0e901e9))) (q (q (w 0x15e253869b0db2 0x1fc17b8add052d 0xa34100855902f6 0x2c1403588dd00ae) (w 0x1bc433386731166 0x1954322863d0db2 0xf1c02f80610d36 0x89c02e82b100ce)) (q (w 0x5c01c825b04da 0x15e022804b094e 0x16b42c7836501b1 0x1ac02185630266) (w 0x1b94459810708ee 0x14fc35786c30ce6 0x19e434d86450c7a 0x1d4231805f012a))))) (q (q (q (q (w 0x2c06a89750002 0x61402b8603001a 0x89c022804b094e 0x17401c82b104b6) (w 0x8a40f2400b802e 0x9c01f8028802f 0xe3420d4039830a 0x1104576404588f6)) (q (w 0x1a6c0ff84be80af 0xa203fc91311e6 0x16c1838065005a 0x26dc02f80770016) (w 0xb6033821300ea 0x2b8434d809d0041 0x16c02f8061026e 0x8423a8ae08103))) (q (q (w 0x1cc2728093008e 0xb5c0ad83870102 0x12ec10682090b3a 0x16c18380650e9e) (w 0xa437184ff0a02 0x1c9431286f50f52 0xb4390871f0e46 0x40058067011e)) (q (w 0x86109807500ee 0x57410d87a90101 0x7ec597871f0e4a 0x1845258623012e) (w 0x12bc000806700be 0x8402080750096 0x2a3a010c00b0426 0xcc406480bd17ee)))) (q (q (q (w 0xc16d8054805b 0x16c21a805f019e 0x17c030808a8007 0xedc26b806905d6) (w 0x44014807b004e 0x19c0c2803900ca 0x152c2aa80558096 0x2c02d80670426)) (q (w 0xa44016825a80e7 0x84c234802100f2 0x179c03982130bd2 0x16a03bc0730426) (w 0x156261800b00aa 0x2c201ac0350425 0x2062c18101147a 0x2bbc55584ab0725))) (q (q (w 0x20412d89e31472 0x30433882b1030a 0xa44040825a8113 0x30402a8089030a) (w 0x17c5708ae30502 0x2c02d80210426 0x1ea4390895d0e3e 0x10401a80770e4a)) (q (w 0x2b3c01c8064806b 0x1a9c005805b006a 0x27e201ac0770e42 0x237454880f3002e) (w 0x2ebc05686250d4e 0x17c030899705ee 0x16c03382b10426 0x12c25380730016))))))) (q (q (q (q (q (q (w 0x15602c8017806a 0xb601080790059 0x5c01680491935 0x42c15f8004802f) (w 0x2b7446e815f008a 0x24b449a83e30836 0x27a415a867d0dea 0xac04f86250d4e)) (q (w 0x27e4390871f0e46 0x15400b84350bce 0xac401084f50426 0x1cc005805b00ce) (w 0x1072002c0350096 0x5e33e83df0672 0x12ea010c04100c1 0x1a6c03f822b003e))) (q (q (w 0x179a00fcbaf1226 0x1400f871f00a6 0x4109800b00b6 0x36a00fc021011e) (w 0x253427f82f702c2 0x25743718a9107da 0x274390871f0d4e 0x1b42958a4b15ce)) (q (w 0x134158805f00c2 0x1d4005800100b6 0x7c003804b011e 0x1594001401f8426) (w 0x11a44c985e70d22 0x19f4567808c8007 0x1c8438f86a70502 0x33c1f6804f0006)))) (q (q (q (w 0x130c013803300be 0x10d410984690562 0xe005805b030a 0x8140b081a5008d) (w 0x25341e9849d05ae 0x1ea454883dd046a 0x18c04f86a70dc6 0xac390871f0e4a)) (q (w 0x1c52888e711ea 0x11a403a82b10096 0x42cd8003086a 0x84c03a808f000a) (w 0xe005805b003e 0xf4a003c8f3002d 0x1d9405840178f52 0x2efc058401f97ee))) (q (q (w 0x14cc01e801f016a 0x860268060803f 0x1bb402586bd0bd5 0xa4411380210052) (w 0x84c0c2801f04b6 0x1a00fc003000a 0xf7416b81cf0726 0x1e4798aeb11e6)) (q (w 0x1c36182b3093d 0x10d4234847d0bd6 0x5c00340218496 0x92c010871f0e4a) (w 0x1a6a003c43508d2 0x89c376871f00fa 0x1c12d8b1711fa 0x61402d82130562))))) (q (q (q (q (w 0x2c0028003003e 0x149c19d836e8007 0x1294175801b00a2 0x1a343618a330636) (w 0x118435488f30d4e 0x1940088acf076e 0x34033805d086a 0x1ac02b8042800b)) (q (w 0x1bec33986e50d46 0x1e11382b10c8a 0x19c03280050075 0x9c0668061007e) (w 0x614014825b006e 0x2c02d84c300de 0x10f2002c00300ba 0x4629382dd11c6))) (q (q (w 0x23cc1ef82310d35 0x12c253805b086a 0xc005805d000a 0x237402782e6802f) (w 0x52c04386a91166 0x38c5d7849f00ca 0xac402f80611312 0xf4c0258011094e)) (q (w 0x1b640348435075e 0x9c00b86af0d86 0x16c03381850052 0x14001805d0016) (w 0x1c10181388023 0x96c0f7822704da 0x9423b804f0012 0xac406a805f00c2)))) (q (q (q (w 0x1402584a7086a 0x4400680750002 0x5c36183d30d5e 0x2c02d800300ba) (w 0x160188003830a 0x17a003c2270025 0x84c0188061001e 0x35c0c240098006)) (q (w 0x2e02d84db0012 0x194567804d0011 0x1c54353827b0016 0xc402d84451306) (w 0x1a402f40098006 0x12c52581850052 0x7403a82130012 0x260c013870f11e2))) (q (q (w 0xc018805b088a 0x17400380988013 0x74000808f0012 0x26001803100b6) (w 0x1c5411b86a71735 0x9ec01c88950032 0x24033852500b6 0x16a005c0030062)) (q (w 0xc018805d1716 0x1894353890f0532 0x14945e585cd0e2a 0x17421f804b094e) (w 0x19c001803100b6 0xc004800b010a 0x2e001802e8013 0x1c2001c0030121)))))) (q (q (q (w 0x1c7c48289830872 0x16ec525400f8046 0x20c12d800f00ea 0x17c109800504f6) (w 0x104025800900c2 0x540038b548013 0x1e02e86dd000a 0x96a006c009001a)) (q (w 0x84c58e829d12fe 0x15ec03d80270002 0x37c2a5856f0aee 0x61400684c3000a) (w 0x12c4bc825a8003 0x36002800100ce 0xffa003c0070011 0xa7c121800b018e))) (q (q (w 0x1c013800d0002 0x20a003c1850012 0x9c034821300c2 0x260028029030a) (w 0x1403385250005 0xa40c2802700d2 0x1c01c800900ba 0x88a001c25b0002)) (q (w 0x84c145852500c2 0x1a4001806f148a 0x19c0c28029004e 0x1c261800504f6) (w 0x2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h26 h28 h32 h44 h48 h50 h52 h58 h59 h61 h64 h90 h105 h114 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u92 := (R u28 Z1375 28)
  have u27 := (R u32 (R u28 (R u26 Z1376 26) 28) 32)
  have u20 := (R u32 (R u28 (R u26 Z1386 26) 28) 32)
  have u12 := (R u32 (R u28 (R u26 Z1387 26) 28) 32)
  have u60 := (R u32 (R u28 (R u26 Z1388 26) 28) 32)
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314786 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4047 u20 20),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1129 7),Z2214,Z3291⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4165 u60 60),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u26 Z1499 26),Z2401,Z3641⟩,⟨(R Z627 u69 69),Z1777,(R Z2722 u61 61),Z3839⟩,⟨Z928,(R u70 Z1951 70),Z2843,Z3961⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4084,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1202,(R (R Z2302 u41 41) u61 61),Z3331⟩,⟨(R u65 Z396 65),Z1575,(R (R u48 Z2459 48) u64 64),Z3696⟩,⟨(R u70 Z674 70),Z1832,(R u50 Z2759 50),Z3883⟩,⟨(R Z1003 u92 92),(R u71 Z2000 71),(R (R Z2884 u52 52) u64 64),(R Z3982 u20 20)⟩⟩,⟨⟨⟨Z188,Z4114,Z188,Z188⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),Z2336,Z3384⟩,⟨Z474,(R u1 Z1656 1),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3758⟩,⟨(R u71 Z727 71),Z1866,(R Z2800 u114 114),Z3917⟩,⟨(R Z1053 u69 69),(R Z2061 u112 112),(R (R Z3099 u122 122) u123 123),Z4007⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4136,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1468,(R Z2381 u112 112),Z3519⟩,⟨Z580,Z1721,Z2682,Z3801⟩,⟨(R u1 Z809 1),(R u6 Z1909 6),Z2818,Z3938⟩,⟨(R u70 Z1093 70),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R Z3207 u122 122) u125 125),(R Z4027 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4067 u27 27),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1146 71),Z2258,(R (R Z3313 u96 96) u112 112)⟩,⟨(R u7 (R u6 Z319 6) 7),(R (R Z1533 u90 90) u96 96),Z2424,Z3653⟩,⟨(R u6 Z635 6),Z1786,(R Z2726 u61 61),Z3861⟩,⟨Z935,(R u7 Z1965 7),Z2847,Z3970⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4088,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u57 (R u26 Z1225 26) 57),(R u105 Z2309 105),Z3339⟩,⟨(R u105 (R u65 Z409 65) 105),(R Z1581 u96 96),(R u57 (R u50 Z2493 50) 57),Z3712⟩,⟨Z686,Z1840,(R u50 Z2766 50),Z3895⟩,⟨Z1019,Z2005,Z2890,Z3988⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4120 u60 60),(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R Z1374 u89 89) u123 123),(R u48 Z2343 48),Z3417⟩,⟨Z510,(R u65 Z1673 65),(R (R Z2618 u52 52) u59 59),Z3762⟩,⟨Z735,(R Z1876 u5 5),(R Z2805 u114 114),Z3921⟩,⟨(R u6 Z1063 6),(R u121 (R u105 Z2096 105) 121),(R (R Z3103 u92 92) u123 123),Z4011⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4153,(R u7 Z294 7),(R u7 Z294 7)⟩,(R (R Z1480 u89 89) u125 125),(R u48 Z2385 48),Z3550⟩,⟨Z596,(R Z1744 u114 114),Z2692,Z3808⟩,⟨(R u65 Z830 65),(R u6 Z1923 6),Z2823,(R Z3944 u12 12)⟩,⟨(R u70 Z1100 70),(R Z2169 u122 122),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4031 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4073 u27 27),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1153 71),Z2265,Z3317⟩,⟨(R u71 (R u70 Z345 70) 71),(R u32 Z1538 32),(R Z2430 u112 112),Z3661⟩,⟨(R u6 Z651 6),Z1799,(R Z2750 u125 125),Z3874⟩,⟨Z945,(R u7 Z1974 7),Z2854,(R Z3974 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4104,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u28 (R u26 Z1272 26) 28),(R Z2326 u125 125),Z3353⟩,⟨(R u26 Z431 26),(R u32 (R u28 Z1592 28) 32),(R u57 Z2502 57),Z3719⟩,⟨(R u7 Z697 7),Z1847,(R u50 Z2771 50),(R Z3905 u20 20)⟩,⟨Z1035,(R u48 Z2022 48),Z2907,Z3994⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4126,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1450 u61 61),Z2363,Z3445⟩,⟨Z522,(R u105 (R u65 Z1684 65) 105),(R (R Z2642 u113 113) u123 123),Z3778⟩,⟨(R (R Z789 u96 96) u112 112),Z1886,Z2809,Z3930⟩,⟨(R u6 Z1073 6),(R u121 (R u105 Z2104 105) 121),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R Z4015 u12 12) u20 20)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4157,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u26 Z1486 26),(R u48 Z2389 48),Z3591⟩,⟨(R Z606 u5 5),Z1751,(R Z2696 u114 114),Z3827⟩,⟨(R u50 (R u26 Z863 26) 50),(R u70 Z1938 70),Z2834,Z3951⟩,⟨Z1110,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3245,(R Z4037 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4078,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u32 Z1172 32),Z2285,Z3321⟩,⟨(R u1 Z376 1),Z1550,(R u48 Z2437 48),Z3670⟩,⟨(R u70 Z664 70),(R (R Z1824 u44 44) u52 52),(R u50 Z2754 50),Z3878⟩,⟨Z987,(R u71 Z1991 71),Z2858,Z3978⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4110 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u28 (R u26 Z1280 26) 28),(R u48 Z2332 48),Z3376⟩,⟨Z460,(R (R u32 Z1611 32) u64 64),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3735⟩,⟨(R u71 Z720 71),Z1851,Z2787,Z3911⟩,⟨Z1043,Z2034,Z2911,Z3998⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4130,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1454 u61 61),(R Z2376 u112 112),Z3498⟩,⟨Z575,(R u50 Z1705 50),Z2678,Z3786⟩,⟨(R u1 Z795 1),(R Z1900 u69 69),Z2813,(R Z3934 u60 60)⟩,⟨Z1079,(R u105 Z2112 105),Z3199,(R Z4021 u12 12)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4161,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u32 (R u26 Z1493 26) 32),Z2394,Z3619⟩,⟨Z616,Z1763,Z2704,Z3831⟩,⟨Z898,(R u70 Z1946 70),Z2838,Z3957⟩,⟨(R u7 Z1122 7),(R u105 Z2198 105),(R (R Z3258 u123 123) u125 125),(R Z4043 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4063 u27 27),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1130 7),(R Z2221 u123 123),Z3292⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4166 u60 60),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1516,Z2419,Z3644⟩,⟨(R Z628 u69 69),Z1778,Z2723,Z3840⟩,⟨Z929,Z1952,Z2844,Z3962⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4085,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1210 u96 96),(R u105 Z2303 105),Z3333⟩,⟨(R u65 Z399 65),Z1576,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3707⟩,⟨(R u70 Z677 70),Z1834,(R u50 Z2760 50),Z3884⟩,⟨Z1004,(R u71 Z2002 71),(R (R Z2885 u52 52) u64 64),(R Z3985 u27 27)⟩⟩,⟨⟨⟨Z189,Z4117,Z189,Z189⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),(R u48 Z2340 48),Z3385⟩,⟨(R (R Z495 u12 12) u27 27),(R u1 Z1659 1),Z2594,Z3759⟩,⟨(R u71 Z729 71),Z1869,(R Z2801 u114 114),Z3918⟩,⟨(R Z1054 u69 69),(R Z2062 u112 112),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4008⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4137 u60 60),(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1476 u89 89) u125 125),Z2382,Z3521⟩,⟨Z584,Z1730,Z2683,Z3803⟩,⟨(R u1 Z811 1),(R u6 Z1912 6),Z2819,Z3939⟩,⟨(R u70 Z1095 70),(R (R Z2142 u41 41) u58 58),(R (R Z3209 u122 122) u125 125),(R Z4028 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4068 u27 27),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1148 71),Z2259,(R (R Z3314 u96 96) u112 112)⟩,⟨(R u71 (R u70 Z342 70) 71),Z1534,Z2425,Z3654⟩,⟨(R u6 Z638 6),Z1789,Z2729,Z3866⟩,⟨Z937,(R u7 Z1967 7),Z2849,Z3971⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4089,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 (R u26 Z1226 26) 57),(R u105 Z2313 105),Z3341⟩,⟨(R u105 (R u65 Z412 65) 105),(R Z1584 u96 96),(R u57 (R u50 Z2496 50) 57),Z3713⟩,⟨(R u7 Z688 7),Z1841,Z2767,Z3902⟩,⟨Z1022,Z2011,Z2896,Z3991⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4121,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1428,(R u48 Z2345 48),Z3424⟩,⟨Z512,(R u105 (R u65 Z1675 65) 105),Z2627,Z3763⟩,⟨Z739,Z1880,Z2806,Z3922⟩,⟨(R u6 Z1067 6),(R u121 (R u105 Z2098 105) 121),Z3158,Z4012⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4154,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1481,(R u48 Z2386 48),Z3564⟩,⟨Z599,Z1746,Z2693,Z3820⟩,⟨(R (R Z840 u89 89) u113 113),(R u6 Z1924 6),Z2824,(R Z3945 u20 20)⟩,⟨(R u70 Z1102 70),Z2170,(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R Z4033 u20 20) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4074 u27 27) u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1155 71),Z2269,Z3318⟩,⟨Z368,(R u32 Z1543 32),(R Z2431 u112 112),Z3663⟩,⟨(R u6 Z653 6),Z1800,(R (R Z2751 u113 113) u125 125),Z3875⟩,⟨Z947,(R u7 Z1976 7),Z2855,Z3975⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4107,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u26 Z1274 26),Z2329,Z3372⟩,⟨(R u26 Z440 26),(R u32 (R u28 Z1593 28) 32),(R u57 Z2503 57),Z3721⟩,⟨(R u7 Z700 7),Z1848,Z2781,(R Z3906 u20 20)⟩,⟨Z1037,Z2023,Z2908,Z3995⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4127,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1451 u61 61),Z2365,Z3446⟩,⟨Z526,Z1693,(R (R Z2644 u113 113) u123 123),Z3780⟩,⟨(R (R Z790 u96 96) u112 112),Z1890,Z2810,Z3931⟩,⟨(R u6 Z1074 6),(R u121 (R u105 Z2106 105) 121),(R (R Z3182 u61 61) u64 64),(R (R Z4017 u12 12) u27 27)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4158,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u26 Z1488 26),(R u48 Z2390 48),Z3593⟩,⟨Z609,Z1752,(R Z2699 u114 114),Z3828⟩,⟨Z872,(R u70 Z1940 70),Z2835,Z3952⟩,⟨(R u7 Z1113 7),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3246,(R Z4038 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4079,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u32 Z1178 32),(R (R Z2297 u41 41) u61 61),Z3323⟩,⟨(R u1 Z379 1),Z1571,(R u48 Z2444 48),Z3674⟩,⟨(R u70 Z667 70),(R (R Z1825 u44 44) u52 52),Z2755,Z3880⟩,⟨(R Z998 u92 92),(R u71 Z1993 71),Z2859,(R Z3979 u12 12)⟩⟩,⟨⟨⟨Z141,Z4111,Z141,Z141⟩,(R u28 (R u26 Z1283 26) 28),(R u48 Z2333 48),Z3378⟩,⟨(R Z468 u90 90),(R u1 Z1644 1),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3737⟩,⟨(R u71 Z721 71),Z1852,Z2788,Z3912⟩,⟨Z1045,Z2038,(R u57 Z2927 57),Z4003⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4131,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1456,(R Z2377 u112 112),Z3500⟩,⟨(R Z577 u92 92),(R u50 Z1707 50),Z2679,Z3787⟩,⟨(R u1 Z798 1),(R Z1901 u69 69),Z2814,Z3935⟩,⟨(R u70 Z1086 70),Z2117,Z3200,(R Z4022 u12 12)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4162 u60 60),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u32 (R u26 Z1494 26) 32),Z2396,Z3620⟩,⟨Z618,Z1768,Z2707,Z3833⟩,⟨Z911,(R u70 Z1947 70),Z2839,Z3958⟩,⟨(R u7 Z1124 7),(R u105 Z2200 105),(R (R Z3259 u123 123) u125 125),(R Z4044 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4065 u27 27),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1142 71),Z2252,Z3295⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4167,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1517,Z2420,Z3651⟩,⟨(R Z631 u69 69),Z1780,(R Z2724 u61 61),Z3841⟩,⟨Z931,Z1958,Z2845,Z3967⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4086,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1213 u96 96),Z2306,Z3335⟩,⟨(R u105 (R u65 Z403 65) 105),Z1578,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3708⟩,⟨(R u70 Z679 70),Z1835,(R u50 Z2764 50),Z3885⟩,⟨Z1008,(R u71 Z2003 71),Z2886,(R Z3986 u27 27)⟩⟩,⟨⟨⟨Z190,Z4118,Z190,Z190⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),(R u48 Z2341 48),Z3386⟩,⟨Z503,(R Z1661 u41 41),(R (R Z2615 u52 52) u59 59),Z3760⟩,⟨(R u71 Z730 71),(R Z1874 u5 5),(R Z2802 u114 114),Z3919⟩,⟨Z1057,(R Z2063 u112 112),(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z4009 u60 60)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4138,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1477 u89 89) u125 125),(R u48 Z2383 48),Z3524⟩,⟨Z590,(R Z1742 u114 114),Z2690,Z3805⟩,⟨(R u65 Z821 65),(R u6 Z1918 6),Z2820,Z3942⟩,⟨(R u70 Z1097 70),(R (R Z2143 u44 44) u58 58),Z3211,(R (R Z4029 u12 12) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4071 u27 27),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1150 71),Z2263,(R (R Z3315 u96 96) u112 112)⟩,⟨(R u71 (R u70 Z343 70) 71),(R u32 Z1536 32),Z2427,Z3656⟩,⟨(R u6 Z647 6),Z1794,(R (R Z2747 u113 113) u125 125),Z3868⟩,⟨Z939,(R u7 Z1971 7),Z2850,Z3972⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4102,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1234 57),(R u105 Z2315 105),Z3351⟩,⟨Z421,(R Z1585 u96 96),(R u57 (R u50 Z2497 50) 57),Z3716⟩,⟨(R u7 Z691 7),Z1843,Z2768,(R Z3903 u12 12)⟩,⟨(R Z1025 u5 5),(R u48 Z2016 48),Z2897,Z3992⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4122,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1436,Z2348,Z3427⟩,⟨Z516,(R u65 Z1679 65),Z2630,Z3775⟩,⟨(R u48 (R u32 Z749 32) 48),Z1881,Z2807,Z3927⟩,⟨(R u6 Z1069 6),(R u121 (R u105 Z2100 105) 121),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4013⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4155 u60 60),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u32 (R u26 Z1482 26) 32),(R u48 Z2387 48),Z3566⟩,⟨(R Z601 u5 5),Z1748,(R Z2694 u114 114),Z3823⟩,⟨Z845,(R u6 Z1925 6),Z2829,(R Z3946 u20 20)⟩,⟨(R u70 Z1103 70),(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z3236 u59 59) u64 64),(R Z4034 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4075 u27 27),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1156 71),(R Z2271 u112 112),Z3319⟩,⟨(R u1 Z370 1),(R u32 Z1544 32),(R Z2432 u112 112),Z3665⟩,⟨Z656,(R (R Z1820 u44 44) u52 52),(R (R Z2752 u113 113) u125 125),Z3876⟩,⟨Z949,(R u7 Z1977 7),Z2856,Z3976⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4108,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u26 Z1275 26),(R u48 Z2330 48),Z3373⟩,⟨(R Z443 u12 12),(R u32 Z1595 32),(R u50 Z2547 50),Z3722⟩,⟨(R u7 Z706 7),Z1849,Z2782,(R Z3909 u27 27)⟩,⟨Z1039,(R u48 Z2025 48),Z2909,Z3996⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4128,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1452 u61 61),Z2372,Z3454⟩,⟨Z562,(R u50 Z1699 50),(R Z2645 u123 123),Z3782⟩,⟨(R (R Z791 u96 96) u112 112),Z1892,Z2811,Z3932⟩,⟨(R u6 Z1076 6),(R u121 (R u105 Z2107 105) 121),(R (R Z3184 u58 58) u64 64),(R Z4018 u12 12)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4159 u60 60),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1491,(R u48 Z2392 48),Z3596⟩,⟨Z610,Z1754,Z2700,Z3829⟩,⟨(R (R Z896 u90 90) u114 114),(R u70 Z1941 70),Z2836,Z3955⟩,⟨(R u7 Z1116 7),(R (R Z2195 u44 44) u59 59),Z3247,(R Z4039 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4080,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1186 u20 20),(R (R Z2299 u41 41) u61 61),Z3327⟩,⟨(R u1 Z382 1),Z1572,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3689⟩,⟨(R u70 Z668 70),Z1828,Z2757,Z3881⟩,⟨(R Z1001 u92 92),(R u71 Z1997 71),(R (R Z2880 u52 52) u64 64),(R Z3980 u12 12)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4112,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R (R u26 Z1294 26) u58 58),Z2334,Z3380⟩,⟨(R Z471 u90 90),(R u1 Z1647 1),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3739⟩,⟨(R u71 Z723 71),Z1860,Z2793,Z3915⟩,⟨Z1048,Z2049,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z4004⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4134,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1457,(R Z2378 u112 112),Z3501⟩,⟨(R Z578 u92 92),(R u50 Z1710 50),Z2680,Z3789⟩,⟨(R u1 Z804 1),(R Z1904 u69 69),Z2815,Z3936⟩,⟨(R u70 Z1089 70),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R Z3205 u122 122) u125 125),(R Z4023 u12 12)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4163,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u32 Z1496 32),Z2398,Z3623⟩,⟨Z622,Z1769,Z2710,Z3835⟩,⟨(R (R Z919 u20 20) u27 27),(R u70 Z1949 70),Z2840,Z3959⟩,⟨(R u7 Z1126 7),Z2201,(R (R Z3260 u123 123) u125 125),(R (R Z4045 u20 20) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4066 u27 27),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1144 71),Z2257,Z3301⟩,⟨(R u7 (R u6 Z318 6) 7),(R (R Z1528 u90 90) u96 96),Z2422,Z3652⟩,⟨Z633,Z1784,(R Z2725 u61 61),Z3854⟩,⟨Z933,(R u7 Z1962 7),Z2846,Z3968⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4087 u60 60),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u57 (R u26 Z1223 26) 57),(R u105 Z2307 105),Z3337⟩,⟨(R u65 Z405 65),Z1579,(R u57 (R u50 Z2490 50) 57),Z3710⟩,⟨Z682,Z1839,(R u50 Z2765 50),Z3886⟩,⟨Z1013,(R u71 Z2004 71),Z2887,Z3987⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4119,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z1373 u92 92) u123 123),(R u48 Z2342 48),Z3390⟩,⟨Z506,(R u65 Z1670 65),(R (R Z2616 u52 52) u59 59),Z3761⟩,⟨(R u71 Z732 71),(R Z1875 u5 5),(R Z2804 u114 114),Z3920⟩,⟨(R u6 Z1060 6),(R u121 (R u105 Z2093 105) 121),(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z4010 u60 60)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z4139,(R u7 Z293 7),(R u7 Z293 7)⟩,(R (R Z1479 u89 89) u125 125),(R u48 Z2384 48),Z3530⟩,⟨Z593,(R Z1743 u114 114),Z2691,Z3806⟩,⟨(R u65 Z824 65),(R u6 Z1921 6),Z2821,(R Z3943 u12 12)⟩,⟨(R u70 Z1099 70),(R u105 Z2147 105),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4030 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4072 u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1152 71),Z2264,(R (R Z3316 u96 96) u112 112)⟩,⟨(R u71 (R u70 Z344 70) 71),(R u32 Z1537 32),(R Z2429 u112 112),Z3658⟩,⟨(R u6 Z650 6),Z1798,(R (R Z2748 u113 113) u125 125),Z3873⟩,⟨Z942,(R u7 Z1973 7),Z2853,(R Z3973 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4103,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1235 57),(R u105 Z2320 105),Z3352⟩,⟨Z428,(R u32 Z1589 32),(R u57 Z2499 57),Z3718⟩,⟨(R u7 Z694 7),Z1846,(R u50 Z2770 50),(R Z3904 u12 12)⟩,⟨(R Z1027 u5 5),(R u48 Z2019 48),Z2906,Z3993⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4123,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1449,Z2361,Z3443⟩,⟨Z519,(R u105 (R u65 Z1681 65) 105),(R (R Z2641 u113 113) u123 123),Z3776⟩,⟨(R u48 (R u32 Z755 32) 48),Z1884,Z2808,Z3928⟩,⟨(R u6 Z1071 6),(R u121 (R u105 Z2102 105) 121),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4014⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4156,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u32 Z1485 32),(R u48 Z2388 48),Z3589⟩,⟨(R Z602 u5 5),Z1749,(R Z2695 u114 114),Z3826⟩,⟨(R u50 (R u26 Z854 26) 50),Z1926,Z2833,(R Z3950 u27 27)⟩,⟨Z1105,(R (R Z2192 u41 41) u44 44),(R (R Z3237 u59 59) u61 61),(R Z4036 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4076 u27 27),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1163,Z2276,Z3320⟩,⟨(R u1 Z373 1),Z1549,(R Z2433 u112 112),Z3666⟩,⟨(R u70 Z661 70),(R (R Z1823 u44 44) u52 52),Z2753,Z3877⟩,⟨Z950,(R u7 Z1978 7),Z2857,Z3977⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4109,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u26 Z1277 26),(R u48 Z2331 48),Z3375⟩,⟨Z451,(R u32 (R u28 Z1604 28) 32),(R u50 Z2548 50),Z3733⟩,⟨(R u71 Z717 71),Z1850,Z2783,(R Z3910 u27 27)⟩,⟨Z1041,(R u48 Z2028 48),Z2910,Z3997⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4129 u60 60),(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1453 u61 61),Z2374,Z3456⟩,⟨(R Z574 u92 92),(R u50 Z1701 50),(R (R Z2646 u113 113) u123 123),Z3784⟩,⟨Z792,Z1895,Z2812,(R Z3933 u60 60)⟩,⟨(R u6 Z1077 6),(R u121 (R u105 Z2109 105) 121),Z3198,(R Z4020 u12 12)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4160,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u32 (R u26 Z1492 26) 32),Z2393,Z3613⟩,⟨Z612,Z1760,Z2703,Z3830⟩,⟨(R (R Z897 u90 90) u114 114),(R u70 Z1944 70),Z2837,Z3956⟩,⟨(R u7 Z1118 7),(R u105 Z2197 105),Z3257,(R Z4042 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4081,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1196,(R Z2300 u61 61),Z3328⟩,⟨(R u1 Z385 1),Z1573,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3690⟩,⟨(R u70 Z670 70),Z1830,(R u50 Z2758 50),Z3882⟩,⟨(R Z1002 u92 92),(R u71 Z1999 71),(R (R Z2881 u52 52) u64 64),(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z187,Z4113,Z187,Z187⟩,Z1365,Z2335,Z3382⟩,⟨(R Z472 u90 90),(R u1 Z1653 1),(R (R u50 Z2566 50) u58 58),Z3756⟩,⟨(R u71 Z726 71),Z1864,Z2794,Z3916⟩,⟨(R Z1051 u69 69),(R Z2059 u112 112),Z3095,Z4006⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4135,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1462,(R Z2379 u112 112),Z3517⟩,⟨(R Z579 u92 92),Z1715,Z2681,Z3791⟩,⟨(R u1 Z806 1),Z1905,Z2817,Z3937⟩,⟨(R u70 Z1091 70),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R Z3206 u122 122) u125 125),(R Z4026 u12 12)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4164,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u32 Z1497 32),Z2399,Z3632⟩,⟨Z625,Z1775,(R Z2721 u61 61),Z3837⟩,⟨Z926,(R u70 Z1950 70),Z2841,Z3960⟩,⟨(R u7 Z1127 7),(R u105 Z2207 105),(R (R Z3263 u123 123) u125 125),(R Z4046 u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
