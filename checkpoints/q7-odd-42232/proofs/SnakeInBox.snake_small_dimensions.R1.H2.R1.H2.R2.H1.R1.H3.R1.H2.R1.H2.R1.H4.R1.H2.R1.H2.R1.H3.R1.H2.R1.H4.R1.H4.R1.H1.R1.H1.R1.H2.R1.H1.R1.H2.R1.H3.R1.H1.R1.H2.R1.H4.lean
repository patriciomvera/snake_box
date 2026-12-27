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
private def s2455997 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 128658296356966) (lf 286727) (lf 286727)) (lf 3288703013) (lf 119311307448473) (lf 3359035)) (node (lf 1302663) (lf 12282282134) (lf 1892455) (lf 3473785)) (node (lf 155033153011739) (lf 106115691323553) (lf 17248936113) (lf 1572871)) (node (lf 93469629776035) (lf 1053955576194228418) (lf 3514795) (lf 126455112319016))) (node (node (lf 565253) (lf 7449485359) (lf 1567305453124812828) (lf 3424585)) (node (lf 10403094675) (lf 1414164371881812010) (lf 136904835915977) (lf 3473791)) (node (lf 12684861595) (lf 1459208065542299652) (lf 25233924152) (lf 16912539772)) (node (lf 56627600613411) (lf 15906480325) (lf 3178773) (lf 12886392886))) (node (node (lf 79791760533807327459983364) (lf 106114751783081) (lf 8265136760400524181660) (lf 3318163)) (node (lf 1237015) (lf 106115557187741) (lf 7315742765) (lf 12482723845)) (node (lf 10805829783) (lf 127007486189767) (lf 1794235) (lf 1785873)) (node (lf 127005338427555) (lf 16040845519) (lf 3277089) (lf 136351925076026))) (node (node (lf 1417373) (lf 103915996881045) (lf 123710025113761) (lf 3506535)) (node (lf 31337759301641) (lf 4228309039) (lf 7449927727) (lf 16643981317)) (node (lf 123708011454623) (lf 119311039013061) (lf 141304224555201) (lf 109961363914776)) (node (lf 1044928033423917192) (lf 121510599237829) (lf 3309873) (lf 138551887888456)))) (node (node (node (node (lf 1597573) (lf 138554169589866) (lf 1597573) (lf 1597573)) (lf 7315234853) (lf 136904298930329) (lf 3277117)) (node (lf 1695903) (lf 31339772813337) (lf 196819494158374) (lf 3219847)) (node (lf 981871590655615122) (lf 869299194305052832) (lf 15906513073) (lf 1736711)) (node (lf 3557072931) (lf 6241787981) (lf 3178765) (lf 100067638165556))) (node (node (lf 1613957) (lf 7449600047) (lf 139103322218715) (lf 3195211)) (node (lf 1243008891927830532) (lf 1548349) (lf 16712016041) (lf 1089543)) (node (lf 12684861589) (lf 117111747322053) (lf 141303956185305) (lf 11275477032)) (node (lf 56628540137507) (lf 5436465227) (lf 3162391) (lf 123157516910646))) (node (node (lf 7379454313395251101828) (lf 11879686313) (lf 123710025195727) (lf 3490145)) (node (lf 10256632915856673923078) (lf 106115557138589) (lf 8389500973) (lf 13422362629)) (node (lf 12819095707) (lf 1646665) (lf 208915598770268) (lf 15436226662)) (node (lf 8486285992611741450374) (lf 53331750395977) (lf 3227943) (lf 1786048))) (node (node (lf 253969) (lf 103366241058964) (lf 9445746397716005191888) (lf 3342701)) (node (lf 10330428900450345598984) (lf 106115691405487) (lf 16040943791) (lf 1105937)) (node (lf 123708011454617) (lf 7969930299079227113608) (lf 17248821441) (lf 126454038577176)) (node (lf 58827026554915) (lf 120960776315076) (lf 3473717) (lf 15705210986)))) (node (node (node (lf 1335443) (lf 12685025453) (lf 1117012018828214424) (lf 3350935)) (node (lf 270353) (lf 66524279136281) (lf 130857454854342) (lf 3441021)) (node (lf 2214830101) (lf 1153027620231053472) (lf 1153052362330144976) (lf 15033171975)) (node (lf 3557138469) (lf 7315628109) (lf 3293453) (lf 14228553780))) (node (node (lf 581639) (lf 11745452199) (lf 121510733455517) (lf 3359063)) (node (lf 117110136283283) (lf 68723570860077) (lf 1925227) (lf 10200743941)) (node (lf 1302559) (lf 954875284611965060) (lf 16712007896) (lf 12215001142)) (node (lf 88859811120685952352403462) (lf 7449731143) (lf 3375385) (lf 138550679928886))) (node (node (lf 368669) (lf 1482805) (lf 1843297) (lf 3424613)) (node (lf 100615985488019) (lf 9298023808194401697964) (lf 16980484301) (lf 1785861)) (node (lf 1318945) (lf 12101424440460528091144) (lf 1153060608667254972) (lf 16644186232)) (node (lf 10920724719606218145828) (lf 14027448525) (lf 3457321) (lf 16644571256))) (node (node (lf 385031) (lf 31339772698647) (lf 9445746397715736690848) (lf 3309935)) (node (lf 119307817394327) (lf 105015911309471) (lf 131407411994799) (lf 11274616839)) (node (lf 1335331) (lf 8560262142083443753096) (lf 3195139) (lf 98967321215016)) (node (lf 129204361715875) (lf 120960574849172) (lf 3408183) (lf 15436824678)))) (node (node (node (lf 1089541) (lf 15906349229) (lf 999920078253801626) (lf 3227973)) (node (lf 1319057) (lf 66524279021593) (lf 130857387475110) (lf 3359103)) (node (lf 6241361941) (lf 13624729795) (lf 1153052362061512880) (lf 15704580202)) (node (lf 99517413531813) (lf 14027432133) (lf 3244303) (lf 128654940913716))) (node (node (lf 1630343) (lf 16040583343) (lf 139103322218701) (lf 3490135)) (node (lf 117110136348821) (lf 11658617006051033448476) (lf 1071986469458493610) (lf 12080021509)) (node (lf 2080595991) (lf 6912811079) (lf 2072795) (lf 13422362641)) (node (lf 100617059377319) (lf 13893198023) (lf 3162395) (lf 14631256122))) (node (node (lf 1417361) (lf 1387141674337476628) (lf 1585320401323032608) (lf 3359079)) (node (lf 13745439023113) (lf 1564735) (lf 7449960551) (lf 15435874309)) (node (lf 10625756950164884652048) (lf 114912455614661) (lf 25636487230) (lf 98966247473176)) (node (lf 10920724719606218129416) (lf 14027432137) (lf 3195179) (lf 123158724870216))) (node (node (lf 9961593105864873607174) (lf 1396149973036613654) (lf 23891640356) (lf 3375481)) (node (lf 972861642219094152) (lf 860289795624386718) (lf 16040960177) (lf 12214255623)) (node (lf 1306066984232058915) (lf 120410282221763) (lf 3350935) (lf 109962437656616)) (node (lf 1053944579064422562) (lf 123709622493385) (lf 3178809) (lf 126458870415456))))) (node (node (node (node (node (lf 141839281733636) (lf 136354877866086) (lf 141839281733636) (lf 141839281733636)) (lf 4094042157) (lf 136903762026649) (lf 3391803)) (node (lf 1433735) (lf 104465886920854) (lf 61029808136231) (lf 3506553)) (node (lf 120407194837147) (lf 106115557105825) (lf 17248919785) (lf 1572999)) (node (lf 1351717) (lf 1679437) (lf 3547567) (lf 128654135607336))) (node (node (lf 1122437) (lf 4228243499) (lf 1567320846287601692) (lf 3457353)) (node (lf 10403111059) (lf 1414164371881811994) (lf 136904835915945) (lf 3506559)) (node (lf 10805813397) (lf 112713432342723) (lf 25233924152) (lf 10200743953)) (node (lf 56628003282983) (lf 15906611405) (lf 3195157) (lf 109963377180726))) (node (node (lf 110512261243017) (lf 11879702697) (lf 9298167940976811278492) (lf 3375457)) (node (lf 2080579607) (lf 139101174472891) (lf 68726792478797) (lf 12483338298)) (node (lf 12819112095) (lf 127007486173379) (lf 138554170359994) (lf 1786001)) (node (lf 127005875298467) (lf 8781650092566125297862) (lf 3359011) (lf 138550948364346))) (node (node (lf 1679517) (lf 12617949348) (lf 123709890961569) (lf 3539303)) (node (lf 18143619751945) (lf 4228309023) (lf 13503516619794991923246) (lf 16644087928)) (node (lf 106113677893785) (lf 128107132035269) (lf 17249018081) (lf 14228324376)) (node (lf 1044931881915957384) (lf 121510599237781) (lf 3375413) (lf 1786068)))) (node (node (node (node (lf 1204359) (lf 138555109113976) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 136903761928345) (lf 3162431)) (node (lf 1695919) (lf 66524279136309) (lf 1612349146650951718) (lf 3375485)) (node (lf 1286173) (lf 1153027620231151792) (lf 17248886993) (lf 1736839)) (node (lf 29140078370853) (lf 7315529805) (lf 3195149) (lf 102266661453876))) (node (node (lf 73735) (lf 11879702699) (lf 123709890977949) (lf 3178833)) (node (lf 1243022086335799300) (lf 33539064504365) (lf 15638012073) (lf 1106053)) (node (lf 14832345237) (lf 918844288368394372) (lf 140754200363224) (lf 12080021521)) (node (lf 56628540203047) (lf 5436465223) (lf 3211543) (lf 126456051843126))) (node (node (lf 237585) (lf 12953460909) (lf 123710025195679) (lf 3514795)) (node (lf 87421443301523) (lf 139101174472885) (lf 13429788191944845393964) (lf 13422862408)) (node (lf 12819095703) (lf 44535120453701) (lf 208915598770236) (lf 15704342545)) (node (lf 8486322024707295297670) (lf 12396576851988690042896) (lf 3375401) (lf 15033958496))) (node (node (lf 385041) (lf 103366241058964) (lf 8302034753247350751392) (lf 3162479)) (node (lf 10330428900450345582600) (lf 106115691405471) (lf 16040911055) (lf 1187975)) (node (lf 7084274890716363292816) (lf 8560226109437932765320) (lf 1157563659344150720) (lf 128653061865496)) (node (lf 58827831861283) (lf 990910679573102740) (lf 3506485) (lf 16644735096)))) (node (node (node (lf 1597587) (lf 15906250925) (lf 1117015867454455960) (lf 3547567)) (node (lf 401425) (lf 31339638497305) (lf 130857454854310) (lf 3473789)) (node (lf 4093911069) (lf 1153027620096835744) (lf 1153052362330144944) (lf 15435874311)) (node (lf 95119098552483) (lf 14027432139) (lf 3326221) (lf 14631206964))) (node (node (lf 1122439) (lf 12819226795) (lf 123709890928845) (lf 3408215)) (node (lf 99516339658901) (lf 68723570860061) (lf 61030211084331) (lf 10201636888)) (node (lf 2214846491) (lf 1630279) (lf 140754200363224) (lf 12482723857)) (node (lf 96218610196643) (lf 14027448519) (lf 3408153) (lf 12886425658))) (node (node (lf 630829) (lf 33538930286629) (lf 193520556802128) (lf 3457381)) (node (lf 711652314142883974) (lf 9298023808194401697948) (lf 16980484269) (lf 1785989)) (node (lf 53328528793625) (lf 1477220814650114056) (lf 3129454) (lf 16912449553)) (node (lf 10920688686960707141640) (lf 14027448521) (lf 3506473) (lf 16913006716))) (node (node (lf 647175) (lf 1396149973103861798) (lf 9445746396616225063072) (lf 3342703)) (node (lf 720660063086346376) (lf 864796144299327662) (lf 1076488969238724782) (lf 11275395112)) (node (lf 2617548835) (lf 1663051) (lf 3219847) (lf 100066832859176)) (node (lf 837765199746654370) (lf 990910679573102740) (lf 3424567) (lf 15705260138)))) (node (node (node (lf 73733) (lf 8707709976289488486564) (lf 1810525) (lf 3342661)) (node (lf 1450129) (lf 11511308765289750265880) (lf 16712016103) (lf 3383707)) (node (lf 6241624093) (lf 111063963566275) (lf 1153051262549885104) (lf 16643981319)) (node (lf 774711505958748292) (lf 14832771277) (lf 3260687) (lf 136351522422836))) (node (node (lf 1122313) (lf 8781505959783715651750) (lf 139103322218653) (lf 3195229)) (node (lf 6641530511650192507012) (lf 11658900734477227884572) (lf 1941613) (lf 12080685108)) (node (lf 4228112411) (lf 6912860231) (lf 2072763) (lf 13422960712)) (node (lf 127005338443943) (lf 16040714443) (lf 3277083) (lf 123157785346106))) (node (node (lf 1679505) (lf 1387139475112755220) (lf 123710025179345) (lf 3408231)) (node (lf 31337759301653) (lf 4228341815) (lf 7449960527) (lf 15436128358)) (node (lf 106113677910173) (lf 128106595147973) (lf 17249050873) (lf 100065759117336)) (node (lf 97318121824421) (lf 15101206733) (lf 3309867) (lf 126457259802696))) (node (node (lf 1302673) (lf 105015642742935) (lf 23891312676) (lf 3408249)) (node (lf 972865490711134344) (lf 106115691421873) (lf 17248936169) (lf 12214919222)) (node (lf 11208532131) (lf 129206375243971) (lf 3416479) (lf 14228455464)) (node (lf 1417261) (lf 136904298930389) (lf 3211577) (lf 128657893703776))))) (node (node (node (node (node (lf 1204357) (lf 138553901154406) (lf 1204357) (lf 1204357)) (lf 7315267629) (lf 136904298930377) (lf 3440955)) (node (lf 1695879) (lf 104465886920854) (lf 196819964190790) (lf 3539321)) (node (lf 120409073885339) (lf 141300197728433) (lf 15906709713) (lf 13422362631)) (node (lf 29139809902627) (lf 5167996997) (lf 3383707) (lf 136350717116456))) (node (node (lf 1220741) (lf 4228243495) (lf 123709890978005) (lf 3490121)) (node (lf 1220629) (lf 1414163272302936090) (lf 128108608430249) (lf 57349)) (node (lf 12684894365) (lf 117111478853827) (lf 25233924152) (lf 10201735192)) (node (lf 56628540153895) (lf 8707854109071898132676) (lf 3227925) (lf 14228570166))) (node (node (lf 6198790635083801870468) (lf 12953460911) (lf 9298154428528259072156) (lf 3408225)) (node (lf 3691192343) (lf 103916399665309) (lf 68726792478765) (lf 1572869)) (node (lf 14966595743) (lf 927851487757353094) (lf 2072701) (lf 15033171985)) (node (lf 127005875364007) (lf 1712209) (lf 3424547) (lf 13423345736))) (node (node (lf 1679533) (lf 12617949332) (lf 123709890896033) (lf 3391851)) (node (lf 10330320810210796666888) (lf 11732412989545260630046) (lf 16040943847) (lf 16912449541)) (node (lf 123705863938201) (lf 128107668906181) (lf 17249018049) (lf 14630977560)) (node (lf 1044931881915941000) (lf 119311307415701) (lf 3391797) (lf 15034122336)))) (node (node (node (lf 1335431) (lf 11611234469) (lf 1117015867454554312) (lf 3244351)) (node (lf 927837191354318982) (lf 31339772715033) (lf 131407277777063) (lf 3391869)) (node (lf 1946378261) (lf 1153027620231151776) (lf 17248886961) (lf 1785863)) (node (lf 3020234789) (lf 6241755205) (lf 3244301) (lf 12886376500))) (node (node (lf 188423) (lf 11879702695) (lf 121510733455565) (lf 3211601)) (node (lf 99516071190675) (lf 33539064504349) (lf 136904835670185) (lf 1089553)) (node (lf 14832607389) (lf 954873085387358340) (lf 17181909224) (lf 12080783412)) (node (lf 88858040197222780681601030) (lf 7449747535) (lf 3227927) (lf 128655075131446))) (node (node (lf 368657) (lf 12953460905) (lf 123160269275294) (lf 3375461)) (node (lf 100615582834835) (lf 139101174472877) (lf 15906726093) (lf 1736709)) (node (lf 14966579351) (lf 40136939708425) (lf 208915598639164) (lf 15704662122)) (node (lf 1384489) (lf 12396644407632502292496) (lf 3408169) (lf 15436611686))) (node (node (lf 647185) (lf 1499191) (lf 9445746397716005191840) (lf 3211631)) (node (lf 88520954929301) (lf 106115691372719) (lf 16040911023) (lf 10200743943)) (node (lf 8264866511433774596240) (lf 8560262138234951729288) (lf 3162371) (lf 136349643374616)) (node (lf 10994736874783114616866) (lf 120960776315028) (lf 3522869) (lf 16913170556)))) (node (node (node (lf 1597603) (lf 12684992677) (lf 14967087323) (lf 3178821)) (node (lf 663569) (lf 66524279119913) (lf 1071984270166769830) (lf 3506557)) (node (lf 6241394717) (lf 13356277955) (lf 1071986469257216176) (lf 15436144742)) (node (lf 99517145063587) (lf 13758980293) (lf 3162383) (lf 123157382692916))) (node (node (lf 1237127) (lf 12819226791) (lf 139103322218709) (lf 3424599)) (node (lf 117108525703317) (lf 68723570810925) (lf 1630363545496281162) (lf 11274616837)) (node (lf 2214846487) (lf 5302198343) (lf 140754200363224) (lf 1572881)) (node (lf 100616656707747) (lf 14966989007) (lf 3424537) (lf 109963645616186))) (node (node (lf 9887797121271134814212) (lf 33538661720085) (lf 193520556802080) (lf 3506533)) (node (lf 819742003734659206) (lf 9298023808194401632412) (lf 1135037413930401964) (lf 15033171973)) (node (lf 53328528777241) (lf 1477224663142154248) (lf 25636487230) (lf 16912621692)) (node (lf 10920724715757726105608) (lf 15101206735) (lf 3522857) (lf 14228717640))) (node (node (lf 385055) (lf 1396149973103861782) (lf 7315431461) (lf 3482023)) (node (lf 7969714099905612644488) (lf 864796144299327646) (lf 17248936173) (lf 12080021511)) (node (lf 2885984291) (lf 181424653697099) (lf 3227907) (lf 102265856147496)) (node (lf 1053937981860438178) (lf 581655) (lf 3506487) (lf 16644784248)))) (node (node (node (lf 172037) (lf 3288719399) (lf 68725987057741) (lf 3375433)) (node (lf 1712273) (lf 11511308765289616048152) (lf 15638257865) (lf 3408255)) (node (lf 10805813403) (lf 1613893) (lf 2039929) (lf 16644104312)) (node (lf 810742502000967812) (lf 15906513101) (lf 3293455) (lf 138550545711156))) (node (node (lf 40134926082057) (lf 1450033) (lf 139103053717709) (lf 3277149)) (node (lf 7822122132367603810436) (lf 106115557187765) (lf 8389501035) (lf 12214255621)) (node (lf 4228112407) (lf 113812943986883) (lf 1925339) (lf 1736721)) (node (lf 127005875314855) (lf 14966972615) (lf 3178785) (lf 126456320278586))) (node (node (lf 1286277) (lf 1387141674136010772) (lf 141302345490649) (lf 3424615)) (node (lf 18143619768329) (lf 4228341807) (lf 7449960495) (lf 15704342533)) (node (lf 106113677910169) (lf 119311039013063) (lf 17249050849) (lf 102264782405656)) (node (lf 792726454291169416) (lf 15101206729) (lf 3178801) (lf 128656283091016))) (node (node (lf 1433745) (lf 12752183462) (lf 195720318058532) (lf 3424633)) (node (lf 972865490711117960) (lf 106115691421857) (lf 16040927441) (lf 12482723847)) (node (lf 11476967587) (lf 120410416439491) (lf 3449251) (lf 14631108648)) (node (lf 3020251173) (lf 123709622493337) (lf 3277113) (lf 136354475212896))))) (node (node (node (node (node (lf 1335429) (lf 136355146301546) (lf 1335429) (lf 1335429)) (lf 4094009381) (lf 123709622395033) (lf 3522875)) (node (lf 1433759) (lf 31339772813353) (lf 196819964190758) (lf 3187075)) (node (lf 837756402579759250) (lf 141300197728417) (lf 17248919729) (lf 13422878792)) (node (lf 2751766563) (lf 5436448837) (lf 3178761) (lf 138549740404776))) (node (node (lf 1351813) (lf 7449468967) (lf 123709890977997) (lf 3162443)) (node (lf 29139004497941) (lf 855787295844155546) (lf 16712016073) (lf 1105925)) (node (lf 14832378013) (lf 117111747289283) (lf 25233924152) (lf 11274616849)) (node (lf 30239724199971) (lf 1695823) (lf 3277077) (lf 14631223350))) (node (node (lf 7379382255801213173892) (lf 106114751766697) (lf 9298167940976408625308) (lf 3440993)) (node (lf 3691241495) (lf 106115557138605) (lf 8389501005) (lf 1572997)) (node (lf 10671579287) (lf 1035941177349128326) (lf 68726792364093) (lf 15435874321)) (node (lf 6715398561535624495238) (lf 53331750412361) (lf 3211559) (lf 1736896))) (node (node (lf 918828892453732484) (lf 12148048020) (lf 123709622460577) (lf 3457387)) (node (lf 10330428896601853558792) (lf 106115691405495) (lf 16040943823) (lf 16912523388)) (node (lf 123708011454621) (lf 128106595131529) (lf 141303956119745) (lf 123155503644696)) (node (lf 58827831877675) (lf 121510330671253) (lf 3424565) (lf 15436775526)))) (node (node (node (lf 1597575) (lf 11879686309) (lf 1117015867454554264) (lf 3277119)) (node (lf 139273) (lf 66524279136297) (lf 131407143297191) (lf 3416479)) (node (lf 6241361947) (lf 9445602264933595480224) (lf 15638077617) (lf 1785991)) (node (lf 3557105701) (lf 7315497029) (lf 3260685) (lf 109963242962996))) (node (node (lf 319495) (lf 12819243183) (lf 139103053766869) (lf 3342673)) (node (lf 117108257235091) (lf 68723570860085) (lf 1117020816129196200) (lf 1187973)) (node (lf 8117414157133615939732) (lf 954875284410613892) (lf 17181909208) (lf 12214255633)) (node (lf 88859811084653856798556166) (lf 5302214727) (lf 3277079) (lf 136351656640566))) (node (node (lf 630801) (lf 7084346957107568115856) (lf 122610177917086) (lf 3391845)) (node (lf 100615985504407) (lf 139101174472861) (lf 15906726061) (lf 1736837)) (node (lf 14966841503) (lf 1477224663142154308) (lf 141304224522429) (lf 16643981329)) (node (lf 89462576903014139050622984) (lf 114912858317001) (lf 3424553) (lf 15705047146))) (node (node (lf 253959) (lf 34638441930775) (lf 9445746397716005126304) (lf 3285391)) (node (lf 119307280507029) (lf 106115691372703) (lf 131407411994831) (lf 10201653272)) (node (lf 8265006124671624773776) (lf 8560262142083443769480) (lf 3187075) (lf 138548666662936)) (node (lf 10994736881380318609451) (lf 118761551593620) (lf 3359031) (lf 15034171488)))) (node (node (node (lf 873787397950718084) (lf 15906218149) (lf 14967070875) (lf 3195205)) (node (lf 1187977) (lf 66524279119897) (lf 127558852591782) (lf 3539325)) (node (lf 4093878293) (lf 13624713411) (lf 1153052362329948336) (lf 15704342535)) (node (lf 99517413499043) (lf 15906480331) (lf 3211535) (lf 126455917625396))) (node (node (lf 1368199) (lf 16040452263) (lf 123709890928797) (lf 3473751)) (node (lf 117110136316053) (lf 68723570810909) (lf 1630362445917274154) (lf 11275378728)) (node (lf 4228128799) (lf 56630151028807) (lf 2072811) (lf 1573009)) (node (lf 127004935774371) (lf 16040730831) (lf 3490073) (lf 14228602938))) (node (node (lf 1286289) (lf 1387141674337476644) (lf 193520556703776) (lf 3539301)) (node (lf 1253401) (lf 9298010295745849426076) (lf 1957999) (lf 15033475168)) (node (lf 10625473221738958618640) (lf 1477224663142137864) (lf 3129406) (lf 92369177608216)) (node (lf 10920724719606218145800) (lf 123709085556937) (lf 3162411) (lf 14631370824))) (node (node (lf 647199) (lf 1396146674501730326) (lf 23891640388) (lf 3252619)) (node (lf 972865490711134356) (lf 864796144299262110) (lf 16040960209) (lf 12080701492)) (node (lf 2886000675) (lf 120410416455883) (lf 3293443) (lf 12886278184)) (node (lf 1053944579064430763) (lf 22951804950) (lf 3522871) (lf 16913219708)))) (node (node (node (lf 303109) (lf 4228259887) (lf 68725987057693) (lf 3408201)) (node (lf 10134659219) (lf 1531963) (lf 15638257833) (lf 3441023)) (node (lf 10537361557) (lf 5167980613) (lf 3080313) (lf 16912449543)) (node (lf 1368103) (lf 14832738501) (lf 3326223) (lf 102266795671606))) (node (node (lf 79790579942186610048679940) (lf 1369121227842879504) (lf 139103053717661) (lf 3342685)) (node (lf 7822230220957683957892) (lf 106115557187757) (lf 7315742797) (lf 12214902838)) (node (lf 10805829787) (lf 127007083520195) (lf 1925307) (lf 1736849)) (node (lf 100617059360931) (lf 16040714439) (lf 3211553) (lf 128655343566906))) (node (node (lf 1679493) (lf 11363464596172608667668) (lf 123710025179297) (lf 3457383)) (node (lf 31338296188951) (lf 4228341791) (lf 7449927759) (lf 15704563818)) (node (lf 123705863954585) (lf 114912455614601) (lf 17249050817) (lf 12886147096)) (node (lf 1044931881915957412) (lf 8265082710607389065360) (lf 3211569) (lf 136352864600136))) (node (node (lf 1695889) (lf 12752183446) (lf 195720318058532) (lf 3449251)) (node (lf 1269787) (lf 141300197744829) (lf 17248936145) (lf 12483354682)) (node (lf 11476983971) (lf 129206509461699) (lf 3482023) (lf 123156577386536)) (node (lf 7315234859) (lf 136903762026697) (lf 3309881) (lf 138553498501216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20363d0828b0f19 0x1a42407c0b707dd 0x204e2a488118afa 0x165a40ac59700f1) (w 0xc03c85710d12 0x6ae0d481ab102f 0x147a40cc2db0aa9 0x18c440dc5850cf2)) (q (w 0x207e34d85ee903b 0x1a1c2c448218cf2 0x208e00180550ada 0x162a2b6c56d0005) (w 0x209602a85738ae6 0x1a242df48278b2e 0x20ae06282749053 0x197a329c57f0ca5))) (q (q (w 0x31c0d5482d8cea 0x20be347867a8357 0xc7423d48318c9e 0x20d611c808c9067) (w 0x20d241bc4bd0969 0x1a6c32c4835877e 0x20ee15782569073 0x20f624d85630a55)) (q (w 0x20fe2c286990aad 0x20be292882f0bc9 0x67c420c0c10501 0x211641f86789087) (w 0x67c14048478a4e 0xce41a948498d7a 0x1594296484b8d92 0x213e33f869e909b)))) (q (q (q (w 0x1a0429348518c6a 0x160431248538afe 0x189642985d08b03 0x214e00f801d04b5) (w 0x180242ac6790a4d 0x215e15086018b0a 0x1a022e4c6770b91 0x11ea42cc6230cea)) (q (w 0x216e33d857b0c9e 0x19e242ec3370909 0x1a6c34c485f9072 0x17a2431c67910c3) (w 0x179412d48658ca6 0x74292867b0d1e 0x218c2914867803e 0x21ae166806690d3))) (q (q (w 0x17b2436c24d03c5 0x20bc12b45ed8b06 0x304062884890df 0x21c612683129093) (w 0xa02439c62503a9 0x1a3c3464875837a 0x153443cc67b10ef 0x9fc35e487b8a4e)) (q (w 0x21fe0be81f490fb 0x22062c286990aa5 0xfa2441c4a30a59 0x15fc2e84885864e) (w 0x174612683108aff 0x211a443c2cb0619 0x220c36c488985b2 0x1b2435a83530672))))) (q (q (q (q (w 0x14bc36683ff03aa 0x1594010801f0036 0x1a642c285cb0c3a 0xb6442386e10aae) (w 0x212406286c510fa 0x16e206fc0c101be 0x15f433e45b98d0e 0x21f619483e89093)) (q (w 0x1552445c4a70a55 0x192c2db484f909e 0x19a446c6830b6f 0x1a3c327488f89a6) (w 0x224e43485529123 0x154a44ac68f0bc9 0x226622b8897875a 0x23244dc57d0c8d))) (q (q (w 0x22542d9489d846a 0x228616c827e913f 0x124a451c81b0d31 0xb9c13f48a5837a) (w 0x3ac41f85b0914f 0x1b12454c01b003a 0x212c36c48ab8aca 0x8400d8883095a)) (q (w 0x2f41ff884a9107 0x5ec13182670592 0x6424081c90022 0x212e35380210036) (w 0x220c425849b0db1 0x9fc29782ed0a5a 0x14b2425c61d0502 0x1ae414986b51106)))) (q (q (q (w 0x212e06b861d1096 0x212a441c3390911 0x22a445586c5107e 0x30406f80c50d7a) (w 0x212e40885e681bf 0x1af406088a101bd 0x134444740df818a 0x2116422851e911f)) (q (w 0x22a6010801f08f5 0x37c37088a11089 0x37e06080c50d7a 0x1a642c2864d08f5) (w 0x212c2a648ab8aaa 0x22be0cf81d4915b 0x173a458c8610c99 0x137c2a945cf8cfe))) (q (q (w 0x160e2c185d49167 0x17562c286590911 0xb642ab48b590aa 0x187245cc27f116f) (w 0x154a45dc6590d36 0x15e42cf48bd9162 0x934184457980f2 0x22fe15e82628b3f)) (q (w 0x18ea460c3390909 0x19bc307463b9052 0x183e03c82e50b36 0x18c2414c8390c99) (w 0x19fc31a46318d36 0x230e34785cc8c6b 0x1b72462c8610d15 0xb6c2ab48c7897a)))))) (q (q (q (q (q (w 0x232e0cf84989193 0x2112311c6750c45 0x19ec28f48cd85b2 0x219a468c57b119f) (w 0x20c428f48d38516 0x235e126830a91ab 0x179246cc4d70aa5 0xd0424845e59186)) (q (w 0x236e20384709187 0x2376149803d01d5 0x21aa46fc39f065d 0x6f40f1486b859e) (w 0x238e0bd826691c3 0xb46169806105a1 0xb4e18b8395065d 0x1a32313c6870c4d))) (q (q (w 0x204c32848e591a2 0x1522474c47711cf 0x15bc2b648eb897a 0x15be409867c8adb) (w 0x1d42409c2970a45 0x162402a48ed8a3e 0x25c25481e48b13 0x136424348ef8136)) (q (w 0x23ce26c874c91e3 0x23cc243881b0cb1 0x23bc3a881dd033e 0x206e0c1809b012e) (w 0x145a479c0a704b1 0x127c0f248f589e6 0x206c3a4809b012e 0x209c03c481b8306)))) (q (q (q (w 0x23de05b840c904f 0x98a2b8c6890ae1 0x23ee2a588f98552 0x23f628b849b09e5) (w 0x146a47fc4bd0a95 0x240604e809b0976 0x17be2f7869b0b61 0x126c481c55b0a59)) (q (w 0x98c1658736920b 0x1ca40c7872d0306 0x12f447d49079036 0x60c3a689070eaa) (w 0x1ca40c7872d0d1a 0x694244481b9036 0x241e18f847691f7 0x149a484c41b07e1))) (q (q (w 0x234440d490b8532 0x204640886509037 0x26c03f807d11e9 0x206c3a88529013a) (w 0xc4c16584d50936 0x26402d80590a52 0x1ca40c7872d0136 0x60c40d875111de)) (q (w 0x206e40d8751109a 0x234623b881111fd 0x121240dc81b0e6d 0x23d619c88ef89b2) (w 0x15ee2bd864f08f1 0x1cda327c5230cf6 0x70c24c490d8ac2 0x126c47a8748921f))))) (q (q (q (q (w 0x244646c851891eb 0x115a46ac8d508f1 0x156c3aa491382a6 0x23f2480c4bd1202) (w 0x1f425d89010a52 0x1d3404e809b00fe 0x11e441488f491fb 0x1d3425388fd0e76)) (q (w 0x135c28a48fd9036 0x1642ad855309aa 0x244404e809b00b6 0x11e432685850d32) (w 0x206c04e809b1202 0x19e234cc74d11fa 0x63c12d48fd8c62 0x24460c7847a9203))) (q (q (w 0x63c12f4915863a 0x2466154854c922f 0x113a44dc89b0cf9 0x246e03f807b082a) (w 0x17d2394c1a50e51 0x19722fac6390c96 0x247634f86398cfe 0x1a7c2f9c67f0be5)) (q (w 0x226e44d851e923f 0x154a490c4bb08ed 0x19742be89238d3e 0x249645185528afb) (w 0xfba493c18f08f1 0x1482494c0a5063a 0x23142a9456f8ade 0x24b6462854c9257)))) (q (q (q (w 0x145a497c0b701f9 0x1a2c2a449318976 0x15322c2c6590b0a 0x22b412b4659855e) (w 0x24ce06083f6915b 0x9d2324c64b0c91 0x192e16d8557123e 0xc2249ac4d91249)) (q (w 0x145a49bc55705b2 0x17040ab493989ae 0x24ee03c859b0cde 0x197e33a865f0909) (w 0x1e249ec49b0a59 0xb6413e45998b32 0x250626b8554927f 0x154a4a1c5690e6d))) (q (q (w 0xc941a3494590c6 0x1bac03f836f06e2 0x18da375c09d012e 0x135c4924947905a) (w 0x252e29c87429293 0x11522fbc6130bed 0x19fc310494d8226 0x253e2b2852e8c43)) (q (w 0x16d232fc65f0d41 0x19fc32845b58cfe 0x25462b287368ca3 0x254e24d86990a56) (w 0x254e4a9853d0e85 0x1baa4aac19f0911 0x161447a46eb894e 0x135427984bd0a2a))))))) (q (q (q (q (q (q (w 0x1fc02d853d0e9a 0x27404d807d00b2 0x106c375873b0eaa 0x16163a1873f12a6) (w 0x1d0c2c2853d0d31 0x19aa2c2c7430a72 0xa41f8466b8d0e 0x20a423b48f5804a)) (q (w 0xffc3eb4953890a 0xc5c1c049578fea 0x219643282568703 0x249a2cac6870b29) (w 0xfba432c18f10ca 0x22724acc0250052 0xd2c229489d806e 0x2576254852c92b7))) (q (q (w 0x257e17780cf04fd 0x99c13181290179 0x10e421d806692c3 0x10fc21e806692c7) (w 0xecc1df8514887b 0x213c32e443f868a 0x213e17185568cbb 0x191c20f894d0a99)) (q (w 0x23f41fb494d8d22 0x147a4b2c52311fb 0xbca47ec33911fa 0xa12179c2f5010e) (w 0xb6c15142f58386 0x25a60de827c92cf 0x25ae0cf80c10505 0x25b62b483dd0a31)))) (q (q (q (w 0x152a1bfc37f0635 0x15944ae496f8552 0x4fc08e816c92e3 0x25d626c855292e7) (w 0x1a36347868d0a95 0x3ca462c8c50a95 0x1a2430b49778086 0x87c10e82728c2f)) (q (w 0x186633b861892f3 0x25ee02a83210b1a 0x177a4bec5410fc5 0xa2b9c0550ae6) (w 0x59c18745718ae2 0x9dc2fa83f692ff 0x14624c0c0c50512 0x16421cec513073a))) (q (q (w 0x9622c8c0550c82 0xadc12c49838232 0x89c1394985814e 0x107402a42278452) (w 0x152c2a482b7056a 0x107c15b854c930f 0x262e1e284569313 0x8f4188815108ad)) (q (w 0x16562ca8078931b 0x263e26684cf00cd 0x19ea4c8c3db08dd 0x130c02a468d8d1a) (w 0x1a242c58987098a 0x262426d80790b2e 0x162e08e830c8987 0x179a2cbc68f0cc9))))) (q (q (q (q (w 0x10c07e45e78cfe 0x1a3634685228ccb 0x20aa333c6750ccd 0x147c3f546758512) (w 0x1a7c33f867d130f 0x144c1db851a8cfb 0xf041da85189327 0x265e0b18312932b)) (q (w 0x11bc23481690821 0x266e02180fa9333 0xe02169c02905a5 0x2644b94381872a) (w 0x66e013819a92e7 0xcc20cec0270339 0xa419543318052 0xcbe014832e8657))) (q (q (w 0x72a0e4c0370391 0x2640b741cb806e 0x35601a80d482df 0x34a0e3c037038d) (w 0xe441a40d3806a 0x5b604c816c906b 0x112023c033008d 0x2640b540458066)) (q (w 0x93e04d824e82d7 0x2f205fc025017d 0x9405d40bd804a 0xf7e04e83de8177) (w 0xcb2024c0330091 0xe41a2432d8052 0xd1e01c8346868b 0xf2a46fc02911bd)))) (q (q (q (w 0x2541e643cb812a 0xfe00d803e879b 0xc82020c01b0081 0xbc0d843218042) (w 0x6b601781ac8363 0x3220d7c02f035d 0x7405540c9805a 0x2a600e80a88157)) (q (w 0x55a0acc09102b1 0x24c11f41578122 0x1bae1ff86ea847f 0x6aa21fc039087d) (w 0x15d400141ab805a 0xe2bb80028aeb 0x1522bbc58f00a9 0x164c02a458d8b1a))) (q (q (w 0x163e2cd807880ab 0x5e203cc59d00f1 0x17140bc45938b86 0x166e309860682f3) (w 0x180a2c9c69b0b25 0x19fc0bc459d8d1e 0x16a634385a882f3 0x182a2e1c6870bad)) (q (w 0x1a242d145c58d0e 0x175e34485d88b47 0x16922ecc6890c51 0x19dc2d645a58cee) (w 0x15d633b85748b5b 0x163a2bbc66f0aed 0x1904001458f8cde 0x1e632080788007)))))) (q (q (q (q (q (w 0x5a02ac61100a9 0x21400b4035806a 0x180e3538016810b 0x5a019c033002d) (w 0xe400b4037806e 0x20604080168073 0x5a041c083002d 0x1c3c00b46078dd2)) (q (w 0x184637f80168c17 0x5a309c6f3002d 0x1bbc00b46298e2a 0x19be37b80168c83) (w 0x5a33bc707002d 0x1c7400b467f8e32 0x1a2639080168d0f 0x5a347c6fb002d))) (q (q (w 0x1c2c00b469b8e06 0x2e005808c802f 0x232006c00d0119 0x1aac046400f801e) (w 0xfe015803e811b 0xfa020c02b0081 0x23c020403f811e 0x11e01180468083)) (q (w 0x122022c0230089 0x6430140498046 0xce01180328c07 0x232303c6ad0c0d) (w 0x1b4c305408d8d5e 0x184636186108c17 0x18a2309c6b70c25 0x1acc32046298db6)))) (q (q (q (w 0x19be35d866e8c83 0x19fa33bc6cb0ced 0x1b8c343467f8dbe 0x1a2637386888d0f) (w 0x1a6a347c6bf0d1d 0x1b3c00b469b8d8e 0x1a9e0c68478802f 0xffc355c4a10a61)) (q (w 0x99410a819a8d5f 0x1ba605886e784ce 0x9da377c18f1075 0x69424486f387ea) (w 0xe401b84988def 0x1bfe03181068df7 0x1ba2381c84b0a95 0xabc3c946e98022))) (q (q (w 0x1e9a383c7b90a96 0x1e22385c765018a 0xd9c024470f8dde 0x25c024471581fa) (w 0x1c760a680d28e33 0x1c8604280810899 0x2676013802504cd 0x1e824cfc4bd08ed)) (q (w 0xb6c3d049a19192 0x26864d087b29347 0x1d6a4d2c8c90f59 0x127424849a79192) (w 0x26ae0e084989353 0x7624d6c14502d9 0x1eb24d7c299007a 0xa3c3ab49b1897a))))) (q (q (q (q (w 0xa643ad49b38522 0xfda4d9c9b30ee6 0xb2413249b5818a 0x21e447f49b78172) (w 0xd841b2851490f3 0x1dc4145877286c3 0xa3c14a87889373 0xa543c649b99372)) (q (w 0x16f40ab49bb8eee 0x55c2bb85c0937b 0x2c006860a937f 0x115a4e0c743001e) (w 0x1f3a4e1c0950122 0x26340ec49c58a6e 0x14ba4c6c5cd0c8a 0x1a742ab49c78806))) (q (q (w 0x136424d87969393 0x271c3b749cb8aa6 0x136449e87f0939b 0x15cc11f49cf8aa6) (w 0x1304156821d0ae7 0x95c0ea81d9097e 0x255c149803d08f2 0x14744e3852f0eca)) (q (w 0x179c0c787410da2 0x273c34f86510b9e 0x1e4c3fb85370fe6 0xa5429049cf8efa) (w 0xb7c16e882693a3 0x12fc26082ad13a7 0x95c2ab855309b6 0x21843f989d588f2)))) (q (q (q (w 0x19e429b8891112a 0x63c14a89d10cf6 0x1c343a0877d0fea 0x20924ebc7930da2) (w 0x12fe23c8815097e 0x1f8c4e789d70fed 0x275e1d983de939f 0x9d24ecc3bf0689)) (q (w 0x189c2c449db85b6 0x277e0d288f093bb 0x7640eb81730361 0xaac0c582568363) (w 0xf261e4845293c3 0x205a4f1c4d91125 0x11624f2c1a30342 0x1c4c413445982ae))) (q (q (w 0x21844ea49e78e8e 0x19ec33c8891112a 0x27560c782950a42 0x23224f4c2df0aad) (w 0x19a24f5c52110c6 0x20924f6c4cb00aa 0x27be23d8815071e 0x12424f8c29513c1)) (q (w 0x8f40ec49f389ca 0x38e0a880e30626 0xe2402a863f0845 0x1b943a9845508ae) (w 0xfbc38a85348713 0x544071876f0806 0xe2405287870eaa 0x96c15482ad0556)))))))) (q (q (q (q (q (q (q (w 0x173c2f3864904ae 0x1f4c0c7869f0d46 0xe22071c7870fda 0x225432482570556) (w 0x8f40ec85cd0ba6 0xaae186830b02a2 0x225c4f2849b1009 0x22542bf898d03aa)) (q (w 0xaac15482570bd2 0x1b943a9871f014e 0x155c16f82d9031e 0xffc3f0803d0a5a) (w 0x1f4c4e3876f0a5e 0x25ac07342ab8fda 0x17ac2bf85b703aa 0xf4155825b0bd2))) (q (q (w 0x14bc3b783ff0fc2 0x232416c87b1138e 0x1fb40c780e30aae 0xa4c4e640e38f0e) (w 0x14e43f6878701c6 0x63c23f40e3939e 0x108e0c7886e8557 0x27ba25fc4dd097d)) (q (w 0x18fe0c7892709c2 0x202238ac2a90845 0x1d4c38f89d50a7a 0xd5a4c6c80b0dca) (w 0x26343c349cd807a 0x96408682a2931b 0x3c005803693ab 0x5160a2830e93df)))) (q (q (q (w 0x273c07185391319 0x26361a5845681c7 0x7624fac89708a5 0x7ca4fbc08f0126) (w 0x14e43ff41f382fe 0x1e72071c9cf01c6 0x38e4e780e30a72 0x16f416b810b02ad)) (q (w 0xc3418885950422 0x154c2298151075a 0x179c37743ad88aa 0x19644fcc691139f) (w 0x196441f868a93f7 0x27fe14a842293fb 0x27840ff88570bc5 0x2806264858890af))) (q (q (w 0x1152501c9cf0d3d 0x55c22b4a05826e 0x163c2de8a07912e 0x1a7c32385bb0b72) (w 0x20be41789f09413 0x191c2df8a071029 0x13244124a078d3e 0x15dc2dd81009417)) (q (w 0x4041524a0d93c2 0x2824503882503fe 0x282630282dd05be 0x1074157854b1312) (w 0x259438d4a0f8cb2 0x1b82508c031005a 0x219e5088a0f10ce 0x176c0f684c30aa5))))) (q (q (q (q (w 0x28340c28591054a 0xb7c157825713c2 0x196420e898905ba 0x201a507c69f0c0a) (w 0x148c2a984c30a7a 0x1a1434f82dd05be 0x7b2342ca0f0bda 0xa942ed85530966)) (q (w 0x278450684b38b22 0x1c6c291867b112a 0xb7416f86850002 0x1074157854b1312) (w 0x634f86050cb2 0x214c2f585b701cd 0x400e801b01be 0x108c3a7400190ce))) (q (q (w 0x273c0004685855e 0x12ca000c9f90d0a 0x95c4f08a0d030a 0x181416e82df10a6) (w 0xabc2a589890d3e 0x12ce3488659083a 0x282a342c6cd1411 0x1074157854b1312)) (q (w 0x271c35848678cb2 0xb7c503868510ce 0xabc2a5898905ba 0x1a163488659083a) (w 0x282638489c70dd9 0x219c40a46858d0a 0x1fa2433c2dd05be 0x5dc1524a0f8a7a)))) (q (q (q (w 0x37408081cf0aea 0x178411f818f07ee 0x16242c8858d0b72 0xb7416f82af0992) (w 0x219c44b83b108ae 0x152c32c841d1312 0x73e2a98631055e 0x7400d80df01cd)) (q (w 0xfda06fc1cf0037 0x37c0e7c031005a 0x15fc31885b70d0a 0x12cc2f485e30bd6) (w 0x181432386910d3e 0x10744df845681bf 0x37a259c9f5112e 0x25ac0eb40df939e))) (q (q (w 0x191c2da85cf01d2 0x1cbc4e387231386 0x24404780930e7a 0x416d82d901be) (w 0x152c20e8a0a81bf 0x253450385b98cb2 0xb7416f82af0d22 0x17ae3a7871b0dc2)) (q (w 0x9742bb85a70151 0x1b84302c18f0992 0x1a1614a82930e9e 0x55c433c3c708ad) (w 0x9724e7c5bf102a 0x168c41280a90316 0x10043ef89cf1423 0x152c20e86849427)))))) (q (q (q (q (q (w 0x179c15786591312 0x1a1614a82930bd6 0x63c12e80a507d9 0x284c14a87eb142b) (w 0xeb420d841d083e 0x1a2c34a88610c92 0x15142f585e70d0a 0xb7416f82d9055e)) (q (w 0x1f443a7871b0dc2 0xa543f582930eda 0x284e071829f01be 0x146a50bc4d91005) (w 0x63c12e4a198496 0x154c2618a0e9437 0xfda507c73d0d9a 0x115c1d58a1d8192))) (q (q (w 0x283c35186490757 0x281c40a81570c6a 0x132441285ab0b7e 0x19644c4854b083a) (w 0x282416e82df055e 0x283e16d873d0d9a 0x12ce41284b31029 0x32606483b107ed)) (q (w 0x16842d4c5a90b2a 0x12cc0c5825d0152 0x154c1d6841d083e 0x179c31a88610c92) (w 0x283c348868b0d2a 0xb641578545053e 0xb6c50482dd05be 0xa4c3e3873d0d9a)))) (q (q (q (w 0x179c30245a181be 0x10742648825140e 0xabc32c89890a96 0x1ac439182dd05be) (w 0x283e054825c8c0b 0x12cc4e7818b0b46 0x19241d6841d083e 0x1a2c34a85e710c2)) (q (w 0x1ac43b086050d22 0x100c1ff87230ebe 0xabc2a2829f0a5e 0x282416e82df05b2) (w 0x37c50985a10526 0x6240f640df81c6 0x170c2618101054a 0x15dc2c485530b76))) (q (q (w 0x152c12b841d0412 0x167443086591312 0x19ec33c8877112a 0xb7416f82af0a46) (w 0xeb637886b50e4e 0x281c40a86350191 0x1c9c50580c98b56 0x16864c486f10d6a)) (q (w 0x16fc40a81570755 0x82450743ab8b56 0x19241d585a3104a 0x1a7c35185e70c6a) (w 0x152c20e85a10aa6 0x1c9c15786591312 0xb7c47286f10d6a 0xa5c16d83ab85ba))))) (q (q (q (q (w 0x126c3c045a1875a 0xfda2d5c4df0b47 0x18d412c835501b2 0x154c34f85e70c42) (w 0x36619a83c70b56 0x1ad439382af0b71 0x209418f899e8b73 0xa940ba81fd03da)) (q (w 0x179c30082570202 0x16e4348868b0ca2 0x16fe35a8727055e 0x16fc4c285e71299) (w 0x1e440a85bb0bb6 0x1c9c15780d90b1e 0x3841fb40d98de2 0x1a7c310863506aa))) (q (q (w 0xcd41e385ab0aa6 0xf2620e83c88b57 0xce415281e709c5 0x36e06d83f70202) (w 0x209406d819104b9 0x218432485530792 0x1a542f386350c02 0xabc2dc86910d16)) (q (w 0x163c2dd88150d6a 0x1c9c2d580790ce2 0x192422a40db8de2 0x107c4c481550d2a) (w 0x1d5c3bc80d901b6 0x14b429789c707fe 0x37c3bd85a10f0a 0x36607182df05ba)))) (q (q (q (w 0x155a06dc9ff0fd5 0x18044ea40df9406 0x2624348868b0bce 0x9740c2857483cf) (w 0x15dc2c685a70152 0x152c20e84c9030b 0x179c43b86591312 0xa4c2ab869f0d3a)) (q (w 0x1b3439e870901be 0xf41e545a1855e 0x1af22d5c45701d2 0x16ac05445b991a6) (w 0x169403b81390266 0x79a099ca0d0c5a 0x4cc2c641e7855e 0x96415189c3104a))) (q (q (w 0x179c2ce864910a6 0x1a7c34e86a30b6a 0x152c20e88570aae 0x27e40f382af0cb2) (w 0x79e00686868267 0x16342d2818f141d 0x6122d5c6e10e9e 0x14bc20189c30d62)) (q (w 0x10740ff85ab1412 0xabc32c89890a96 0x167432482a110ee 0x1a7c34e86a30bce) (w 0x4cc14a82930aae 0x184a0c2c2af0b42 0xce42d145a1801a 0x1de4080813907ee))))))) (q (q (q (q (q (q (w 0x1e14296852f07fe 0x7fc2bb85bb0a3e 0x152c15182a1083a 0x21dc2ce86591312) (w 0x1a7c34e86351092 0x1dec39386b50aae 0x38c15780d9030a 0x4e6157842281b3)) (q (w 0x278410285e503b1 0x15dc31e41858316 0x227c075418b8842 0x62c08a8119130a) (w 0x19642a58391030a 0x1f6401e89f9055e 0x14bc4e383ff0ece 0x1d1436a81390ffa))) (q (q (w 0x271c3b345a38fca 0xa5414987fd0b7f 0x3643bf87e50b46 0xcd41a840d981c6) (w 0x4dc0744351878e 0xcd41aa45a3827a 0x181640a85e5878e 0x1fd231ec4230fd5)) (q (w 0x49c07e46d58272 0x165408889bc824f 0x4464e189f508aa 0xf40c288250c09) (w 0x271c3b2852f12ae 0xe44368870d0e82 0x1a5c38386591312 0x1bbc2f485ed0c46)))) (q (q (q (w 0xb7c16e86d50a3a 0x38c06f87e3053e 0x1df406c87ef01b2 0x271c3b2418581b2) (w 0xa5414987f50fc6 0x3643be818501b2 0x16f41c5845881b3 0x11664fa85950966)) (q (w 0x136c302c53d0f31 0x3433746d58aa6 0x1bc6396800b001e 0xb7c16e889b08b1) (w 0x152415882b30aae 0x1bd435c87950a9a 0x152a22cc79b0e56 0x215e15887078992))) (q (q (w 0xb74064889f904a 0x23242ab855305be 0x1e5422c841d083e 0x239439586f50d72) (w 0x227c40a44598f36 0x1bd435c82dd113f 0xe2c41348d38e56 0x152422989f50562)) (q (w 0x155c16e82df0a9a 0x107436a889e92af 0x253416f82dd12ae 0x212443b86490aae) (w 0xa64291867b0d06 0x1ae43ca877108b2 0x1e6c071872b0dea 0x147c3cd445981b2))))) (q (q (q (q (w 0x227e34f88490dab 0x1a9a22cc0d908b2 0xec41aa49bd8992 0x272c30249cf912e) (w 0x181606c84590a5a 0x12224e5c9c70eb1 0x126c3cb83390346 0xffc3c783c7102a)) (q (w 0x1cac37a852d0a5e 0x114c0a9838b104a 0xac415989cb08aa 0x1cac35c854d0a92) (w 0xb7440a49cb90ee 0x138424249d585be 0x27e624d87970672 0x30c0a980ab01c9))) (q (q (w 0x16342d289f9102a 0xf42f28857104a 0x14b429783ff0f1e 0x1bd435c89c70eb2) (w 0xa824fcc7910e56 0x7fe158854b03fe 0x272c20e841f13f1 0x188431c88770c92)) (q (w 0x1a7c34e86a30b6a 0x1e543b884590c0a 0x1e4c06c80e30f22 0x157c3e840d981b2) (w 0x116614a882e81c7 0x23ca2dac0e31015 0xab44c14605855a 0x12fe0c784be905f)))) (q (q (q (w 0x962479c55f0f41 0xb7c156882f0222 0x1f224c1c55705ba 0x272e06c85390abe) (w 0xac017818f03a9 0x27e60e284988057 0x12fa4e7c03d139d 0x14f440484bf89b6)) (q (w 0x281e01e83529407 0x1d4c38f82df1405 0x225430288910dca 0x11642ab8553052a) (w 0x1fdc3c388130cf6 0x16a42de4a039396 0x19244c1838902ae 0x19e434188950c62))) (q (q (w 0x232429184590cf6 0x155c16e82df0aa6 0x280c14a87530e3e 0x3642da89cb0f0e) (w 0x3642af87ca8713 0x20aa1c4c3890ffe 0x24541f445a985b6 0xe2645183888b6b)) (q (w 0xe2440580e301b1 0x600080de81c7 0x155a06fc13901c5 0x21a407180df075a) (w 0xa2c1d5855681bf 0x38c4518295052e 0x27fc3bf40df81be 0x37e07182af01be)))))) (q (q (q (q (q (w 0x1ff43c280010fe9 0x3242f38a108003 0x1c6c37082af0bd6 0xb7416f85530e9e) (w 0x1ff420f841d0aae 0x1e1400082870526 0x286a064c0df01c6 0xb7416f871b0222)) (q (w 0x1a542f386490aae 0xabc06486590d22 0x38c00087fd0526 0x1ff2064c0df0f0a) (w 0x32434e88770d0a 0x37c07187850002 0x4440ff85aa8223 0x167432c8989083a))) (q (q (w 0x1a7c34e85e710ee 0x1ff414982af0192 0x37c3c280e30002 0xc541ad832a8003) (w 0x3642ad80008193 0x42b280d881bf 0x37e06f87d301c7 0x2802088c40b0d55)) (q (w 0x19644c4854b083a 0x14f43e741ff855e 0xb7c2f686970986 0x1c0439a86c505ba) (w 0xa4c37785e31102 0x4ce14981330f92 0x137c19b865f1165 0x11ec494825c866f)))) (q (q (q (w 0x7fc34886510bce 0x1f140c783370b2a 0x14c424d84a70f9a 0x1cd4380875f0806) (w 0xabc16f82dd0d8a 0x100c20d8a1483ff 0x179c43b875f0cb2 0x7fc2ab869f0d3a)) (q (w 0x27ea099c2af0266 0x4ca0ffc2930836 0x37e06f800101c6 0x1f1a071c84b04b1) (w 0x212c32c41338aca 0x36406f81328713 0x15943bb40df8002 0x37e06f800101b2))) (q (q (w 0x406f85650f95 0x2941f8400181b2 0x4ce19c83f681bf 0xeae18b83950655) (w 0xeb600089cb0f39 0x67c1fb80dd03ad 0x135c44c83b10926 0x138c262854a8b57)) (q (w 0x15e44e986730562 0x15ca2dec2dd05be 0xfdc06e81d50402 0xec42d58493033e) (w 0x1e5c24e85bd1132 0x1a042bf84d705ba 0x255c20e86790c62 0x21244a6867b10ee))))) (q (q (q (q (w 0x148434186490dea 0x274a2d5c6b90e56 0x10742d584df10ae 0x1bd435c894d12ae) (w 0x19ec43b88490e56 0x16ae29086830c92 0x70c0e2895f13dd 0x1cb435d83a70926)) (q (w 0x16f22f5c49d09ae 0x6c411f805100a6 0x161c2ee85c90082 0x1e5c2f585950b32) (w 0xb7c39586f50d72 0x1e3c16d878905ba 0x120c50e40538eb2 0x754100823e8b7b))) (q (q (w 0x16b402085bd03ae 0x16542cc85870bba 0x18c42d5805309be 0x1a0433c88770afe) (w 0x1bd43ca85210cf6 0xb7416f879b0e56 0x12ca020c78f05b6 0x255c20e805390ae)) (q (w 0x212443b8649129a 0xa6428f867b0d06 0x1bd435c87950082 0xb7416f879b0e56) (w 0x1b5433c88610aa6 0x273c46940418ee2 0x154c340862305be 0x218433d88770792)))) (q (q (q (w 0x1924424894d0cf2 0xf24029851f0d06 0x21dc4308649129a 0x19ec33c86831092) (w 0x1e543b880410a3e 0x1e6c39586f50d72 0x152a020c2dd05be 0x14e11f82050562)) (q (w 0x15ac020889f0aad 0xeb42a2800101b2 0x25341e485888083 0xacc2a642018c8e) (w 0x126c29843ad883e 0x1042b2878c8b57 0x7b206cc0d90002 0xa543e845bd82ee))) (q (q (w 0x197e02a862e8bd7 0x7640ea821d047d 0x1a161c389d28ce7 0x1b4a355c5390fc5) (w 0x27423846d38a72 0x246c23946d58132 0x1b5636a8099013a 0x27da396c1690619)) (q (w 0xfec29747ff831e 0x21a62b3852e9097 0xfb2440c6391181 0x5a4236489f884a) (w 0x166e2cd869691a7 0x7b248ac41b0cb1 0x1fda0fec17503fa 0xfaa48dc435084a))))))))) (q (q (q (q (q (q (q (q (w 0x1aac3f648339066 0x224448d88329253 0xa5448048338cf6 0x20ca480c67b112a) (w 0x24a448080a504aa 0x11ca419c2950a42 0x2406091830f0a12 0x1cb24abc24b0a2d)) (q (w 0x1cb63e9876f0ad2 0xa5406c88330845 0x1d4c29c87409067 0x1544480888e9307) (w 0x27c05d49018aba 0xf6c239816904fe 0xfb4480886b059e 0x1ebc3e8855d086a))) (q (q (w 0x1b8c3a8880b0fd6 0xb6c16c80d91066 0x24060b480fc9067 0x1c524e5c3db08e5) (w 0xf740244715852a 0x4b4094847301fa 0x5a4188821105ae 0x12fc1f887e88093)) (q (w 0x27dc015831d014a 0x154c0c7847f04b6 0x15fc448845905be 0x214c33c88610d02) (w 0x274433d88950c0a 0x12ec49344bf852a 0x19ec448855d0aa2 0x92c4b1485393a2)))) (q (q (q (w 0x10a43a186cf061e 0xb64429843508c6 0x12ec25f44638aba 0x10d43af85370aa2) (w 0x157423187c707fa 0x12fe29c87f488c7 0x225c342446388c6 0x6c22aec35506a6)) (q (w 0x1e42e485e1047e 0x157419c83350b32 0xb7c1fc87e1007a 0x1d4c38f82dd05b6) (w 0x18143f6855d8dca 0x22542bf862310c2 0x116433d86810cf2 0x202c396829513a2))) (q (q (w 0x1ce2231c2d908c6 0xd5e04a808f06ae 0x157225fc715097d 0xa541fe876f0c0a) (w 0x15fc33d889508b2 0x19e443086810c46 0x12fc40587ed13a2 0x116606c883308c6)) (q (w 0x14ba231c3fb0d55 0x59c18644bf8ac6 0x1a1618e83e88abb 0x1fb2231c463097d) (w 0x11642b184631096 0xa41f9445981b2 0x5a43b643f3804a 0x1aae14a8463861a))))) (q (q (q (q (w 0x16d238ac2930ddd 0x7fc38a85e90ca6 0x43c2de82a483ff 0x17742ef85c3104a) (w 0x13240ea81d900a6 0x1f7c01e818f11fe 0xe4409c86e10e9e 0x180434b86590a96)) (q (w 0x17a42f185ed0afe 0x14e3778293055e 0xabc14981ff0c79 0x108c231413988b2) (w 0xabc16c81390d56 0x7fe06c856908b2 0x7fc2f584230fa1 0x124a0ffc459055e))) (q (q (w 0xfe4029446389ca 0xabc16e82930c7a 0xb764ff876c80a7 0x14c16e83fd01b5) (w 0xabc06c81ff00a7 0x14f43fa40db88b2 0x4e402482dc83ff 0x15a415782d90daa)) (q (w 0x11642a280db05a2 0xd2024c0d9053e 0x12206dc00d001e 0x116415780d900a6) (w 0x14e15a87068093 0x4e62aa819f127d 0x11e2168c3850641 0x194423b42dd8ca2)))) (q (q (q (w 0x16d618a834688b3 0xd522dec3dd06dd 0x251c24445e99176 0x18c03084d48bd7) (w 0x17b605b826489ab 0x115231ec19108f1 0x30c4f2469782a2 0x5040b746ab8912)) (q (w 0x2562383c0fd01f2 0x1a442a5471587f6 0x1c0e38182588e5b 0x124424b84ed038d) (w 0x214e12681e49067 0x214a327c18f0c9d 0xc4245dc023004e 0xa54327493f82d2))) (q (q (w 0x280621783f093f7 0x1420d88f5002d 0x1552501c009000e 0x2054113c2e1044e) (w 0x23942a54a09904a 0x6e4176828291cb 0x28364ce86ba9417 0x283e2bb86090571)) (q (w 0x27f22fbc5f704ed 0x144ce866f1406 0x1afc16d8009000e 0x8c48049fd8d86) (w 0x21844644a11804a 0x1b4e36986889427 0x14003800913fa 0x28562af88d693fb)))))) (q (q (q (q (q (w 0xaee15d85770c11 0xa601480251401 0x14500c53b0d11 0x286e4fe8009000e) (w 0x164c139822303dd 0x6412a856d0352 0x7be2e1881f0d52 0x62435480190ad9)) (q (w 0x127c31481ef04b6 0x12f42c488d90a26 0x14c15b84bb098e 0x2254430854d0a92) (w 0x148433d867910ee 0x240038019000a 0x28220f7c28b0d5a 0x213c4fa82b5098e))) (q (q (w 0x19242a685491312 0x1a0c43b8861103e 0x64291867b0cf2 0x95614586ad0d52) (w 0x95436b856903dd 0x27f414f86bf049a 0x12ac45d41ef9436 0x7be50181ee84ab)) (q (w 0x225412b85470c9d 0xa2c0c785210cf6 0x1694054825a8b27 0x1ab42a484c70b1a) (w 0x6444a8257056e 0x148433d887700a6 0x164e0c785930516 0xaac2e1c38d0a91)))) (q (q (q (w 0x25e411f42ab898e 0x164c23d8321135e 0x20942c685df0c32 0x14c12b82b70556) (w 0x21dc44a857f103e 0x19ec34086791122 0xa2c35680190a42 0x1c0028a01031e)) (q (w 0x136c2ca45938012 0x7bc2c986128c33 0x1afc0048007000a 0xaf413441ef93fa) (w 0x9c0f786bb0b27 0x22ea0f7c9fd004a 0x1594445464f8952 0x260235fc40b0d53))) (q (q (w 0x110a445c1a50672 0x1c5402e805f0a82 0x1b8c00b88f50a8a 0x1400489fd03de) (w 0x144fe8a01000e 0x184202ec009000e 0x50406a405f8a76 0x17602e86c683df)) (q (w 0x155a38ac2350391 0x101c50848d9826e 0x1aee13386ba92f3 0x1a6a4acc40312b1) (w 0x190414986b70c9e 0x144ce866f12b2 0x28424fec009000e 0x106c22a4a0187fa))))) (q (q (q (q (w 0x8c07e83f302a2 0x1acc50086d7004a 0x1a1c4ce866f052e 0x24003801713fa) (w 0x25540ee43f3800a 0x1004365824d0672 0x1a0c416864907e6 0x8c013851f0d02)) (q (w 0xa5c35982950d6e 0x27f4343899d0cde 0x240038005002e 0x17446689688047) (w 0x267433782950d6e 0x1400b89fd0d0e 0x18a21f9c009000e 0x1c00283f30046))) (q (q (w 0x149c011c6c70012 0xfe2c3803e87e7 0x10fa2c3c3d50a21 0x124c0cf81d1047a) (w 0x10fe00484e513e6 0x10427385690b0d 0xbb417786c3011a 0x10628e805d05ce)) (q (w 0xd3645a834d03a9 0x18a4020827d033e 0x1b2c0e6805d087e 0x1060028009000e) (w 0xb6421fc4d90aa9 0x1741a6819f04fa 0x13ac2c38184869b 0xbb417786c3011a)))) (q (q (q (w 0x616128805d05ce 0x264c18881410119 0x67c0e281d1047a 0x1b6c0c2827f04fa) (w 0x12f4344855f069a 0x1425d80410dbe 0x1b2c02e8009000e 0x11e40c78251039a)) (q (w 0x2244363818f1222 0x2184340857f0cf6 0x1aec01185270cf2 0x1ada020c025004e) (w 0x10636380411176 0x1b1c020884d0dc5 0x159c42586ce8083 0xa0417780d2811b))) (q (q (w 0x61602e800504fa 0x34c043849b0391 0x1b0a1a6c007000a 0x6141a688a70002) (w 0x23400b89590c9e 0x1c002899d0cde 0x104363805d0012 0x23d448a86888083)) (q (w 0x1c002860b0052 0x267433786c30012 0xa600380050012 0x21dc01485410c15) (w 0x1a1c01185270cf6 0x2400380050082 0x10606088b88053 0x9fa014c0290d9d))))))) (q (q (q (q (q (q (w 0x14369408d81a6 0x28320c2c009000e 0x148c33d88950dde 0x1b3a1a6c1850046) (w 0x1b8c327c6a907fe 0xa4363834d0d67 0x88410f85548d6f 0x7442c885e1047e)) (q (w 0x63c15580531312 0x15fc32986ad0032 0x9401385928033 0x34c0b08310804b) (w 0x74436b823d0ad2 0x94337818f0032 0x19ec33c887710c2 0x67c327868707e6))) (q (q (w 0x184417388a704fa 0x2400380050d6e 0xa4363802300ba 0x1b5a013c57f030a) (w 0x19bc0cf801912f2 0x9443b886104fa 0x184433d867905ce 0x1afc343834d0a46)) (q (w 0x240038005004e 0xa4363802300ba 0xfcc3594019830a 0x6434080290d8e) (w 0x2400380050c26 0x1601486c704aa 0x1e15b80a704bd 0x2292004c4050a55)))) (q (q (q (w 0x13dc2374019893e 0x960a380d28047 0x212a013c3891075 0x12a429940298ace) (w 0x616173896880bb 0x11e435381871045 0x746145886e830f 0x14ec185828105f1)) (q (w 0x98a10fc55f0596 0x87c126824b0336 0x20401b80350106 0x41a10fc0050596) (w 0xe8419542218242 0x262420e897a84ab 0x19a12fc8770a92 0x144354067800a))) (q (q (w 0xd36002888e8557 0x263a1c4c00512c1 0x144b143f3800a 0x10f6002843c880b) (w 0xe2299c0050df5 0x1401b4039800a 0x2160028084806f 0x20201ac0050069)) (q (w 0x143904081800a 0x20e00280828b27 0x36a309c00513dd 0x25c0ee4005800a) (w 0x2c32040978136 0x36e392800d001e 0x206413984d71195 0x7c23f464185b6))))) (q (q (q (q (w 0x15a423940218042 0x93428d447f87ba 0x3c347464f8abe 0x19be398800d0016) (w 0x11541e38113104d 0x16221e3c3c908a6 0xabc15a82e50b8a 0x1a1e125830a8b8b)) (q (w 0x56c03346ad8aca 0x56e2b286ad061a 0x124a356c4c7120d 0xfe423446b38376) (w 0x47408346b787ba 0x1aee20c8541027e 0x1b0e1d1812d00cd 0x1aaa363c8390909))) (q (q (w 0x18c436383f709be 0x86403346ab9072 0x4a613382630252 0x1b2e140871504fd) (w 0x1b3e3cf89df0f7d 0x98a369c24d0a25 0xc2429f822b10fe 0x99408f8123054e)) (q (w 0xdc2115c2e700c2 0xfb22dac36f0b6a 0xf2c22b46d7816e 0x27c06a46db91fa) (w 0x267a36fc0fd01f6 0xf2a371c4bd11ce 0x197c1e546fb8c5a 0x6860d085748cbf)))) (q (q (q (w 0x11e2390c4c70a91 0x216c28f4823897a 0x54e0a984549073 0x20ee133809f0711) (w 0x113a214c4290e85 0x264237807b00fe 0x243429c8429013a 0x1d0e16c89408853)) (q (w 0x212e19c86ab0c39 0x145c18784bb12dd 0x154c2ab84d705b2 0x19ec33c887710c2) (w 0xfec3a887370a3e 0x27404d80990daa 0x250c39f84290eaa 0x20ac2fa89b48853))) (q (q (w 0x78c0bd819c8beb 0x5ec0cd46d583ca 0x98c435c27d10b7 0xaa40c1826290ff) (w 0x223e25e88ff08f2 0x1b2a45ac4030b55 0x24b42aa48b981a6 0x1cfa465c2a91177)) (q (w 0x1bae39f86eb0d5e 0x14ba473c0130175 0x25c39448f592a2 0x1f439881cb1302) (w 0x10644e040978e92 0x67404b88a7020e 0xfc41958015062e 0x15c02d86f10176)))))) (q (q (q (q (q (w 0x11342c2807d00b2 0x1cec19c872500fe 0x1ec06987490852 0x18e44aa40978806) (w 0x155c17c869f0502 0xc4418982d9057a 0x26c04c807d00f6 0x100c03d80d3012e)) (q (w 0x25e3a4873b0672 0x14fc29b82d70625 0x4c19583f10162 0x254447a8699012e) (w 0x26402c805700b6 0x1cfc2c287370136 0x139428c40578dd6 0x1a6404e809b0936))) (q (q (w 0x15e39b856500ae 0x253a02cc8c50aad 0x23b402bc73700ae 0x26c04c893680b7) (w 0x16c33c88610e6e 0x252c3aa854d0552 0x206c342405b90ee 0x15c3a888d508ee)) (q (w 0x1cfc02d841b1122 0x252c3aa874d097a 0x1f403f89c10a7a 0x15c3a888cf00f6) (w 0x1554112848680af 0x127c470405b89c2 0x1f61e5891280f7 0x199203fc17308f1)))) (q (q (q (w 0x9f204bc401016e 0xaa44724099836a 0x276052826a8137 0x14d205dc17d0335) (w 0x17dc33141738aca 0x896157854a82fb 0x1c0a214c0b704cd 0x443654535855e)) (q (w 0x155a2c2c3891076 0x9ca2fbc3f710a2 0x34309466385b6 0x1a1602b889c8c27) (w 0x2c007800d0a65 0x28c012469980ae 0x1bae4618698804b 0x34005800f0d35))) (q (q (w 0x3c314469b80ae 0x18a602b800d0016 0xece1b683b306e1 0x279a0f9c23103e5) (w 0x24449d47038db2 0x1ca601789e48e4b 0x1712024c1cd0091 0x130431e45c5856e)) (q (w 0x612880008c7b 0x184a024c2510091 0x1cc611b861380ae 0x79239bc04303c5) (w 0x52c41a473b8086 0xdbc1cc832e8e7f 0x1d361a3874986da 0x34007800b0d11))))) (q (q (q (q (w 0x6e413e468980ae 0x15c00580048ea3 0x206e05181068eab 0x1dd2387c70f0ee5) (w 0xce44a9483b831e 0x22760e2827c90a3 0x230e19c84d912a5 0x124a462c92b11d5)) (q (w 0x6dc0f048e5838a 0x23d606c878a91db 0x206213cc2db04f1 0xaac2a8490d8d3a) (w 0x144412583db080a 0xc4a489c0570a26 0x12ac28d49158496 0x24de0b48470925b))) (q (q (w 0x1e2249dc5690da5 0x12ac39b49438522 0x252e26c87988e6f 0x34a40dc1471035) (w 0x251c1fb49518026 0x1762b2805c928f 0x15c219843700cd 0xcbc032819c92a7)) (q (w 0x124a4acc0130022 0x15c14084970e7e 0x15c00785a08e7f 0x8e27a80228b43) (w 0x9aa27ac0b304c9 0xb524b0c219042e 0x243a4b1c215025a 0x79a4b7c3bd0782)))) (q (q (q (w 0x6720f3c057001e 0x4942f64979842a 0x10c4216806692f7 0xd0424a498f80ae) (w 0x95a4cec49d09d6 0x6460c884790416 0x19a4f2c20b141d 0x15c41a406780ae)) (q (w 0x11e02b8046906b 0xaaa022c0570089 0x15c1a642ab80ae 0xfce02b83f2869b) (w 0x10f2202c0570809 0x15c007443d80ae 0x2e02b800a801f 0x12006c0570019))) (q (q (w 0x15c094400580ae 0x1b0e02b86c28253 0x19a02bc05702b5 0x11b20adc2c1057e) (w 0x7c400642bf8a16 0x124c4ec849683e3 0x142e21b83f28583 0x276626c857d11e1)) (q (w 0x12b625683ff0a61 0x19a4f3c0b500cd 0x86a4f7c2c9058e 0x193a286c50d0a06) (w 0x137430c49fd893e 0xff44a983ec8c33 0x124c0e286ea9403 0xa6401e88729407)))))))) (q (q (q (q (q (q (q (w 0x149c44680e69413 0x66a446c299007a 0x28361c480bd00c2 0x14642888213049d) (w 0x13ac2768754849f 0x286e3aa82809423 0x287e177868505da 0x145a510c24703ed)) (q (w 0x1cfc4b44a23845e 0x289e0de849f144b 0x126427584ed0019 0x28ae06782829453) (w 0xa8a516c24103b9 0x166e15782250b36 0x236a517c19904d5 0x65447648db87ba))) (q (q (w 0x19c4f784f491db 0xdac1c9831a9463 0x13a43aa4a338646 0x127c0f14a3589ce) (w 0xbb41884a37849a 0x272e2b489ca9473 0xb5a49bc569126d 0x11da51dc06300ca)) (q (w 0x145a51ec5571162 0x194423d4a3f8ad6 0x285e50b88069483 0x267a455c8ab1072) (w 0x200c405843f1162 0x267c3e74a43900e 0x202421f8804948b 0x19e44488861148a)))) (q (q (q (w 0x12f44fd4a478cf6 0x201c4cf880a9493 0x290a526c51f1497 0x63c3c14a4f908a) (w 0x294623d899f0f32 0x2904529c69f0aad 0x295e29c8a4e94ab 0x25bc20c4a598a7a)) (q (w 0xbe416c831d14b2 0x541978063020e 0x22c04482d30022 0x5419684a70a82) (w 0x296e4f7826294b3 0x29763f489d90fcd 0x60452fc1831071 0x298625781b51486))) (q (q (w 0x3643c5883b14a9 0xf94532c26514c7 0x159428b852f05f6 0x298416c831d0952) (w 0x11241e0896f03ee 0x41c20c853d0a72 0x18c03283950732 0x4416c831d0656)) (q (w 0xbe417b8a59002a 0x7de04485410116 0x1ef43df8861087d 0x298628f80d90cf2) (w 0x298653080d90f81 0x28860c08a2103b9 0x41a533c3bb0a2d 0xeec20c4a69823e))))) (q (q (q (q (w 0x19a4b7c90f12de 0x29ae52d80b9032e 0x12ac53085690d6d 0x64c4f380d294db) (w 0x440da82811442 0x29ac2538a6c8327 0x129c53049e787da 0x29ac4f384490326)) (q (w 0x441f68a6912de 0xbdc16c808b0112 0x14f4044808b05f2 0xd941b3835b0652) (w 0x64e2a08a5903ee 0x3434282330301 0x53c0a484188303 0x19320c0c18103ef))) (q (q (w 0xb6452a483f907e 0x15a428b496f8306 0xc744b7818093cf 0x60629e81930702) (w 0x52420c853d0701 0xc541964193829e 0x19416a496f86b6 0xc7452b42d580c6)) (q (w 0x8e416c896f0932 0xe641984a21846a 0x4c37f4a5586c6 0x1f4a37fc32d0662) (w 0x148433d889114a2 0x12ac5304a579376 0x298606c87b294b3 0x19416a819b04c6)))) (q (q (q (w 0x145c19885650ac6 0x29540c084a70952 0x288429c8239045e 0x2860508a689443) (w 0x155a534c55f0a2d 0x127452c467d8cfa 0x19f616c867c94b3 0x66c17d826314c5)) (q (w 0xb642b284a90a2e 0x3c03284490782 0x295418e832d0662 0x53c17b81810cfa) (w 0x129c51082d30832 0x1b9c52c467d8cfa 0x286c1e184fb08d2 0xb6424e84ab0e2a))) (q (q (w 0x105c0a480a105f2 0x52437f8365094e 0x25bc16981810cfa 0x292a20bca2114aa) (w 0x155c34f88490a42 0x20343e844fb907e 0x105e2a084168cfb 0x20361b1839907bd)) (q (w 0x203428b85290ad5 0x202426c880492df 0x290c523851e9437 0x22c1a28a218932) (w 0x291c18a8a20948f 0xb6418e896f07f6 0x8bc11a82390116 0x21c05083ed06ca)))))) (q (q (q (q (q (w 0x29243c5496f882e 0x1efc3e187c10eea 0x127c5274a2181b2 0x14a417f82651442) (w 0xb6418e880d0a2e 0x48443884ae948f 0x4c18a81070932 0x15a41cc84670656)) (q (w 0x25bc52383fb13ce 0x8bc11a82390116 0x21c05083ed06ca 0x147c3e84467882e) (w 0x34a523c68112df 0x292e20182810146 0x126452cc3150689 0xe04233841894c7))) (q (q (w 0x2240c944678116 0x1f4c41f8a448327 0x1274531483f863a 0x22c18e8a4f14c7) (w 0x116c22e851694db 0xb6411a8a6c88b7 0xb6441f445d8472 0x29b6045844c907f)) (q (w 0x20e21adc35b14b1 0x3643e0878b1076 0x106405086e714b3 0xc7424e849f0756) (w 0xb6418e8a4f0326 0x14bc525841894df 0x126c2b283ab0e2a 0x64c53784a70952)))) (q (q (q (w 0x19444248a4c9497 0x29be2ab8a4d8d3e 0x253c5274a718936 0xbec5324a4f94e2) (w 0x29bc25485650a2e 0xf9422683c1076a 0xb6418e8a4b149e 0x20fc20b81930302)) (q (w 0x64c53682f89497 0x64c52582f908ce 0x13f41ea86989497 0x2c27589e689fb) (w 0x13f423786bb0602 0xf5430943018ad2 0x135c0c1851703ba 0x19e443085551156))) (q (q (w 0x12bc1268a430a3e 0x227c1fe80470602 0x1adc1d584190142 0x15a40c982d9063a) (w 0x20fc525802905da 0x12f451e4301882e 0x3c00586890cfe 0xc7417683010892)) (q (w 0x20fc0c9818105b2 0x2841f641819496 0x105e25e88c28603 0x201c40587df1006) (w 0x60422e82f889fb 0x252c3cb445d8326 0x116c297845c913f 0xbe411c822f08ce))))) (q (q (q (q (w 0x64c52585690302 0xc0420c4181907e 0xc0618e8a6e8327 0x60222dc83b0f15) (w 0x1ac20c0c5410a72 0x2474477401b8036 0x119e19c8a0688bb 0x9a2358c2a30f81)) (q (w 0x1b3c3ba483f93de 0x277c3c346cf8f7a 0x230e40487b1100a 0x1e0c40084670ed5) (w 0xbfc10d44678fba 0x60629e81809297 0x1fa251ec4bd0f9d 0x1fb44748a4b897a))) (q (q (w 0x23a618e81810836 0x293e3298681130d 0x23a2532c24b14d1 0x22c17c48e98a72) (w 0x8e41768a3e94d3 0x297c2864a6d845e 0x12744ab8a4305fe 0x8e453682f305b2)) (q (w 0xc7419584a70466 0x20341cf898f085e 0x60447484250116 0x255c0c1894a94bf) (w 0x22ae16c8a3f1156 0x12a438c80fd1171 0x255a0b7c2f302de 0x1264455816f0aca)))) (q (q (q (w 0x297c0098015064a 0x8d4119822f101a 0xc7404580870472 0x10bc4c783e7084a) (w 0x324474843107c2 0x2352064c181073e 0x29342aa416f897a 0x1b9c510423389ae)) (q (w 0x10bc16c8a6e8863 0x12660c088e9063a 0x2884406c9ef04c9 0x1efc37187c29157) (w 0x52c14046e381b2 0x1c544a782f705e6 0xcac00a84a90936 0x6041cf88e907c2))) (q (q (w 0x126425384990192 0x60611c8a228193 0x1e32179c9bb0fa1 0x14f406442f7855e) (w 0xf860448a688193 0x4ae095812d04d1 0x1d7224cc42b00cd 0x1e2c3da87bd1116)) (q (w 0xcaa38ac79f0eea 0x20a44ef48b98956 0x1f744e6876a9053 0x129c19548e98f06) (w 0x277e22483c29297 0x1f3a064c5410191 0x194c5234a2391d6 0x291e21288de947f))))))) (q (q (q (q (q (q (w 0x9fa526c18f0f39 0x22445224a5f9036 0x29b628f8a698cf6 0x1f043d782db1485) (w 0x29b653687d29487 0x147c3e9831d14d1 0x288c3e94a698fa2 0x259c3df4a7190ee)) (q (w 0x26c4511899f0a8e 0x18c52f4a7388ee 0x297e1d5832b0832 0x1064235813f0325) (w 0x1c3c17b896694eb 0x11ea17bc59d112a 0x24443ce445b88b6 0x224422d82f70f0e))) (q (q (w 0xbdc33d896e85ef 0x1fa2179c26505e6 0x224441688c3133e 0x290c28f867b0d02) (w 0x12ac20c881b04fe 0xcb41698063093a 0xd2169c31d065e 0xbde13f8a6b0162)) (q (w 0x12ac19483ed1442 0x116e1698a5f06ca 0x1efa387c9b108ed 0x1c3c3208911933e) (w 0x1f0c32087b092cf 0x2244430881f12ce 0x147c4d9867b0cf2 0x1ebc16d8a6e8c83)))) (q (q (q (w 0x190632089678f82 0x2241ad8a210dae 0x12bc1d5831d0326 0x1c3c46489108327) (w 0x1ba435d80f286b7 0x64c1f28a210826 0x20620c9c3ab0e32 0x20243d8891189b2)) (q (w 0xd6c4b7c7c3100a 0x19ec33c889110c2 0x290c53cc51f14ef 0x64c53ec49f14f7) (w 0xcac20c80631036 0x116c169831d0756 0x230c464870e8327 0x224441688610d9e))) (q (q (w 0x147c33d86810cf2 0x64c24e84ab1486 0x11a20c9c31d08b6 0xd6a169c36506c6) (w 0xd6e28f867910c2 0xd6e1ad899f100d 0x147c4d988211055 0x202c3d8876f05b6)) (q (w 0x23243d7445b8f86 0x2184340851f0f82 0x116c1ad864d0ca6 0x1c3c16d87be86b7) (w 0x21844b7845b933e 0x8cc33d86791122 0x93452189e70a3e 0x29d41fe835b093e))))) (q (q (q (q (w 0xcac1968a5f0732 0x64c2b482d30756 0x64e53480c9063a 0x28842188197107d) (w 0x291c45c88aa8467 0x64c1cf88df07ce 0x7bc07c419394d2 0x164a0f7c0fd0dd2)) (q (w 0x1b5c058871d05ea 0xb4e20a83ed1442 0x99c13e817b0dcd 0xcb416983e51442) (w 0x1f0c16d87b085a7 0x1f0416d87ae85eb 0x116c32986810a3e 0x12bc1698a6f05ea))) (q (q (w 0x25344e942d3863a 0x1efc40087fb1166 0x82450d899f0e2e 0x154c41c8477003e) (w 0x188c43083570aae 0x1a0433c88491122 0x10c627e851f0cf6 0xcac1c182d3093e)) (q (w 0x60c2c242d3863a 0xc7451087eb1072 0x13644cf88048b27 0x224443085530f9e) (w 0x1f42367c67b0cf2 0x288417b881b94da 0xc742c9832907da 0x67c52e42f7882a)))) (q (q (q (w 0xbdc51086d704fa 0x26cc29042f7882a 0x1e0a2c9ca4314ee 0x1c3e387899f051e) (w 0x127425582f714f5 0x32418e82d306ca 0x71453142d38326 0x184c14241c589da)) (q (w 0x714002c00b000a 0x9fc3a88754838b 0x112c0e284af05ef 0x224422d41c58892) (w 0x13ec29082f50cf6 0x26cc36b89b888b7 0xff44d944fb88b6 0x13ee4b3845b09f6))) (q (q (w 0x2086276824513cd 0xbd432ec65d1181 0x13ea41fc7e1100a 0xc7419681c514fa) (w 0x64c1698a470192 0x1b3e3678520838b 0x26ec435c86b0b09 0x91400248ab8d9e)) (q (w 0x22e6398827c800b 0x22ac2b480050a2e 0x1b3c43f89ba800b 0x11fa455c06505aa) (w 0x19400288ab02d2 0x291c2258449065e 0x1b5c0464005863a 0xc7436789bb0dd2)))))) (q (q (q (q (q (w 0x19c45c8956811b 0x2342b4847f02ce 0x112c22480050652 0x136445e4005948e) (w 0x201c4058803133e 0x1c3a002c31d000a 0x26843e9869f0ca2 0x116c2c986df02d2)) (q (w 0x200c414899e811b 0x201c3c2880b0f5e 0x12742558005011a 0x7141b2836706c6) (w 0xc740c982d30896 0xb6c3d240058192 0x1629c8004811b 0x9f401a81bf0ea9))) (q (q (w 0x284134419384fe 0x71615782a4837f 0x12134c16108fd 0xa5c3ad40058a7a) (w 0x27c01a42d38516 0x1a644d5853286cf 0x14ce4e1874488b7 0x7b2090c1210b15)) (q (w 0x7b615282a30446 0xa0a111c21105ad 0x11ba2c5c035006e 0x1b3e2258419027e) (w 0x1b7e0a681470831 0xd2367c5690d9d 0x218c4d040a38146 0x21644e6470f8a3e)))) (q (q (q (w 0x1f3c26c87cc9053 0x1fa426c87e690b3 0x261c33c88610aa6 0x22ae1fe86d690c7) (w 0x136445cc85f1181 0x230c48e896e917b 0x237e06787549187 0x21a24b7ca05078d)) (q (w 0xa342fa49ab8812 0x14253832c8beb 0x12fe1fd84be865b 0x2912502c005065a) (w 0x290e461869f0ca2 0x25ce4d689730831 0x9f44d6ca431341 0xb5429e826310b6))) (q (q (w 0x119a521c065063a 0x11ec47f86550b02 0x17d2520ca410d22 0x1ec417a876f0672) (w 0x290440287e10f0e 0x60c42d827d0a7a 0x100c13282670552 0x290c2b2852f07ca)) (q (w 0x252c03284a9063a 0x36438a45f5894e 0x29064a78a608e2b 0x1ef43df819f13b1) (w 0x14f44d680d904fa 0x27644b9830c93b3 0x28ec52085290806 0xeac031839f0bea))))) (w 0xc7425384a91296 0x2814002832d0192 0xc7 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123156577083445),(1,222653386375172),(2,74962108728768922662748346),(3,93091900048575592447320089),(4,1153058409375604937),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,116561252991122),(12,130857387352233),(13,153941828894725),(16,23891640325),(17,8818611144054810575008),(18,10403119255),(19,4612100382032457539620),(20,136904298897601),(21,1333096279584350215),(25,106663500726409),(26,106663500767378),(27,106663836401810),(28,109414427410578),(31,213307940339721),(32,25637085207),(34,11275534473),(35,13423018121),(36,1116927346164015145),(41,208915598319661),(42,15089778950057228369924),(43,9187397389146964590751),(44,68726725001276),(45,210030746722351),(46,136903694753961),(47,1139517369225461818),(49,623993115020407608343157817530),(51,13691617436),(60,14942214005766452543494),(61,1040432131049070728),(62,871611341004775015236520632345),(63,195720317820963),(64,106663500832914),(65,106664373272722),(66,113812473921682),(70,116560446873659),(75,7859218298442515480729),(76,104465886945443),(77,103912238424172),(78,103366241058837),(80,102265185853589),(81,106663500800151),(84,151734483877909),(85,151736094523413),(93,94569476980901),(94,954848893111279762),(95,954862087519248530),(100,1062977619862528191),(105,86871620378770),(106,100066162565266),(108,123157383282747),(109,927837191354384408),(111,120960574849045),(113,1715904447135522836),(136,136904701452441),(144,1153027620230897819),(147,8154433744421065490568),(148,130305819582628),(149,121508182917277),(153,188023401160726),(156,210019002728487),(162,77379480572492335946268831),(169,1585320401322631193),(171,1297054836638056472),(172,1297089471455674396),(173,112163139592379),(181,864779649745649816),(182,1008894837821505688),(183,68727597785124),(185,136904768684225),(188,1896038535417593891),(190,1616823056242884630),(192,1153051260939133103),(194,1040437629345521833),(195,881445951772410112898704130052),(197,29017651107446572984696836),(200,1603450795893104685),(201,7600932361161931997330),(205,94569275629730),(206,98967590576290),(208,14647178687829608808452),(213,31132717794871621464489988),(214,10846928735012546469922),(215,10847144907794660253730),(216,6004321182253668927820097734909960),(223,6936813540762291781787),(226,11585118260682169860122),(227,819750800968704162),(228,1035923583082487970),(229,1035927981531652258),(231,2801671),(232,544968543952085028),(243,9150512897751291936888),(246,777516413555760094552778883098),(247,534854478986608844492051218568),(248,1058459173606678686),(249,102266125508775),(251,990912328102305951),(254,1342130966160039973),(255,16644923512),(256,1039986903416344957671581024260),(271,9334926305739763105938),(272,851282594758877330),(273,9298010295745849467036),(274,1711436585125765173),(275,1720545485716381743),(277,7121289991998452179101),(281,41875712484230201369332328271495626900),(287,167129056133164),(295,77380034150464828573335720),(298,130305551278274),(303,69288544848913563927323654687696224260),(308,8302025743848065999007),(316,1396148323769171990),(341,139101912703165),(349,307032101584110996091390001156),(351,70428231027305396777394336),(352,1044962120566325414),(360,178125917454405),(361,819738703185780789),(362,1135019818925662394),(366,28253716516),(377,41875712380232357072851517370668711962),(378,1135009372893577279),(379,927845989125267614),(384,1135043461244297278),(400,178125984563269),(405,112163609419970),(407,116561924366530),(408,116561924391109),(411,6912860233),(418,113263121064130),(419,126457663250626),(422,16980484252),(424,12101501004952929599496),(427,180333329285137),(429,623996741834561761651585122372),(432,8781713147908308115632),(435,106663500767381),(447,1058459725174702275),(448,128656686538949),(452,954862637811957906),(462,1153052362061488304),(470,1711436584387567645),(473,8560262141533687939208),(483,3925101312243605753475342567640764150993436676),(484,1585335794821341257),(485,1513254010252525640),(486,1513262256791076940),(495,1008921229322191048),(496,113812272791734),(505,15906726044),(514,139103322218668),(523,563008784206209092),(529,544968544019193897),(532,117110136406169),(536,5111781309110353454097050580385860),(542,139103053717676),(543,210013902397502),(556,28253716548),(557,71939609590682877617750162),(558,210563658211398),(561,129208187412646),(563,812159396418060002341591793732),(575,8302025743848065999008),(588,1013431426891743404),(598,136903493492905),(601,34897276692587550453281043164595659307010538651652),(607,16711950549),(609,517249969158873018266992701427225173475332),(618,138554371817629),(634,103366241001625),(637,41875712484230504191173114280646344772),(638,76171477274750968008736836),(645,1067482319404376277),(646,9482675895965591093412),(665,23624155153),(666,4612172439626495467540),(686,9445746381771073093789),(694,213857293352964),(695,563016481123303480),(696,216056316608516),(697,22971398560786951849508868),(698,218255339864068),(699,14794631044877875544068),(700,15089787958356128956422),(701,27985281060),(702,2941038),(703,3481897),(704,3514697),(705,3547433),(706,69521056871586679282237592),(707,9445804952208547782863),(708,14315015698961427202052),(709,873802793596764306),(710,14610163604140780027908),(711,14794640053176776130566),(712,14942204997467551956996),(713,5111781309110353282950367928320068),(714,14351918195407746891782),(715,3416427),(716,14610172612439680614406),(717,4612172441275964235802),(718,3416379),(719,869299194304995488),(720,7600842277073078861864),(721,10330460438842279403528),(722,3252501),(724,1396148323836420121),(725,16711999704),(726,3252503),(730,70126184012814281074090120),(731,3514649),(732,100063678734341),(734,8560302678878136615048),(735,9445854485206102966296),(737,1711436585125912645),(738,20770729053268071102268319071845089284),(740,3252519),(743,3449129),(744,1153027620230996128),(746,227056063922214),(747,3219755),(748,3219787),(754,1477234009393668104),(755,3449141),(756,1616836251590639624),(757,188573156950054),(758,117110606307481),(759,2547993),(761,3449143),(763,4698128406),(768,3383611),(769,106663500726277),(770,11363460092572981239833),(771,106663500726289),(773,119859787874450),(775,193137688850243785514731831302),(776,873800593164091450),(777,113261375971486),(779,3219781),(780,14352066847730554765318),(784,3449161),(785,3481929),(786,19932323896),(787,3187019),(788,1035941175671111782),(792,3383639),(794,3449175),(796,3449191),(797,2859297),(798,195720250826797),(799,3969683747824756420785956145820899327330009092),(800,41875712484232316768124197591286218820),(804,3514721),(805,32439351566358),(807,9335115478366401601705),(808,3449189),(809,3481957),(812,1711436584052023349),(814,60480052338750),(815,200569863221943472370722406404),(817,1396148323836420134),(818,7969898756287098986644),(819,3481963),(821,3187055),(823,927841590474686518),(825,91889283015429224472543240),(826,1396149973036736537),(827,900826588974825544),(830,1116998272919437369),(831,1053948976305422442),(834,113262516822174),(835,1153027620231151789),(836,1135020367473262716),(838,563016481123041336),(839,873798394140835894),(843,193524851810396),(844,1071983718733037726),(845,113262583988382),(851,195720317870121),(852,136903694819521),(853,1022569604872308015416953847812),(854,195721458982985),(855,136904701550793),(856,94909827262544455701856282),(857,1071984270166581417),(859,9445746397716005167305),(861,8191345281055142977682),(863,136902688120985),(865,130306960498860),(867,227056533954630),(869,1035928530884771990),(871,68010194907118004440932511),(873,9445804952208547520681),(874,8560099994902725992584),(875,990910679572979865),(877,7140240112765594274287931275608086),(879,990912328102043799),(881,623992510225258227875770499140),(883,99517077930132),(884,117110136438931),(885,8781695141206379839646),(887,11363757331797856657449),(888,927840490963058740),(889,1396154920906186790),(891,13209264929289131188265),(893,1765455589385273416),(895,7822320315492702863515),(897,569483248557709473859642834972),(899,67707815756635976940814472),(901,119858982486039),(903,105565600006265),(906,569520125296708744769531347096),(908,13423149193),(910,122605748281490),(912,208915598639181),(914,23575750731575332442406918),(916,31132717731821227151065092),(918,230905831325756),(920,131405465313438),(923,905320293467472025),(925,8560194570494699405465),(927,1044962119962255526),(929,25637544127),(932,70125667485961969869537416),(934,574473699432992604957456220296),(936,104465886994601),(938,113261375897751),(1023,1333096279584350225),(1030,112163139526804),(1031,972894630655205529),(1032,3121509),(1033,206716306628633),(1034,14462598659850004201478),(1035,23575750736078931264323588),(1036,210014103363639),(1037,1135043461244256324),(1038,2809977),(1039,3383607),(1040,8707903658013849297071),(1041,195721459228708),(1042,14499483139698522718212),(1043,1582216129875072045039775274549252),(1044,13909205359683929710617),(1045,1396149973103861785),(1046,3481959),(1047,11363613216609780801565),(1048,3088741),(1049,8560329690579020873890),(1050,131404995747998),(1051,1630371791967707210),(1052,8120729636),(1053,837761893560393765),(1054,136904701649112),(1055,76170813038817736670543982),(1056,12282282007),(1057,12281241623),(1058,991294),(1059,8120680504),(1060,3449209),(1061,814595678383044593676158287876),(1062,16712007873),(1063,25636036639),(1064,495455339551465540),(1065,1044941227764777096),(1066,27649843256),(1067,208915598368813),(1068,128658297061487),(1069,94569275646117),(1070,1612349146651025481),(1071,3088743),(1072,3383679),(1073,136355147202772),(1074,486421748863377449),(1075,1585320400450560032),(1076,136904298922177),(1077,569516498150301508058641399960),(1078,1044941227764793480),(1079,544968544019193892),(1080,1153027620096778400),(1081,4464364289959383040008),(1082,127005875314838),(1083,3416445),(1084,207266331320380),(1085,563016480049299512),(1086,990910679573176521),(1087,7010609525357037322408),(1088,231454580465737),(1089,196819494182950),(1090,990910679573176515),(1091,9445872482560639410336),(1092,12818784312),(1093,3800358072197092548633),(1094,4464440851152175808532),(1095,1711563583618261099),(1096,3416421),(1097,8121073720),(1098,3416373),(1099,25636249679),(1100,1720568578212225056),(1101,2891897),(1102,127006345191599),(1103,1053968768722395188),(1104,12282150975),(1105,3137657),(1106,1071984270166646953),(1107,106115422937238),(1108,2916357),(1109,1013430876733087897),(1110,4612100382582213353508),(1111,10921224623562902765576),(1112,3137893),(1113,25636429903),(1114,136904701550745),(1115,3129535),(1116,207265324654665),(1117,563010432735363132),(1118,207265123328073),(1119,106115422920868),(1120,196819964190793),(1121,76170960747878315168432252),(1122,68726859587676),(1123,128651249950725),(1124,25636069431),(1125,851249056432488510),(1126,1564793),(1127,3407993),(1128,563009334230417468),(1129,77379554490089514531823769),(1130,8121057316),(1131,1153027620231151785),(1132,25635856415),(1133,9445746397714729664665),(1134,84627500836372126210662420),(1135,927842140230459543),(1136,8560329682332281020552),(1137,99517010829460),(1138,1071984270166646959),(1139,878300893853974677),(1140,812159395311111233931762597956),(1141,208915598762076),(1142,8560329681232299581576),(1143,196819762864198),(1144,196819762864166),(1145,141304224202806),(1146,1008908583193346100),(1147,74961665934843113161040021),(1148,12148047933),(1149,1612345296145539113),(1150,66527366291478),(1151,208915598762044),(1152,8302007716801951203464),(1153,16980582632),(1154,16980582631),(1155,195720318132297),(1156,117111142907997),(1157,206716306530329),(1158,228705801035831),(1159,1071983718196240547),(1160,1720433888440311863),(1161,77380587579824033471668417),(1162,1153027620096811168),(1163,11363464596172608708628),(1164,208919893876828),(1165,123709890928764),(1166,3137895),(1167,3137847),(1168,23892697156),(1169,3440750),(1170,991342),(1171,195720317935657),(1172,1736828),(1173,3121262),(1174,9445795929614049476777),(1175,7969952806079697199240),(1176,1153052360450637933),(1177,22952468550),(1178,8121049191),(1179,8302034751047790502041),(1180,1153051260939010159),(1181,8781713156156255903913),(1182,17181909223),(1183,9445746381771072995481),(1184,25637543998),(1185,6715425557287482589209),(1186,3088494),(1187,24092655638),(1188,1958009),(1189,1121524414011711682),(1190,230905831235613),(1191,16711876801),(1192,107212988154007),(1193,123709890928812),(1194,196823789396038),(1195,9445804952206936907949),(1196,954871434978828435),(1197,12986944727637813682245),(1198,17181909161),(1199,106115154305177),(1200,130304276013204),(1201,9298154414233064259749),(1202,66525151559702),(1203,76171477274726777544966212),(1204,127006345191593),(1205,104465885880343),(1206,8781695137907845111984),(1207,3925101312243605753475947583961908572703473668),(1208,16711688361),(1210,25636462695),(1211,7416352313939464470676),(1212,103915929772194),(1213,959366237238042777),(1214,1736891),(1215,77379554359468630784475293),(1216,315282214042779673),(1217,1015825),(1218,11363757330148387692569),(1219,25234964692),(1220,1711436584387518493),(1221,193528073035808),(1222,12986944717192318984224),(1223,121510733455532),(1224,9445746397716005101728),(1225,1153051262549876912),(1226,1153049062922641584),(1227,9445602263833278390425),(1228,5192910944804581875746944627310785),(1229,7969898756287098986646),(1230,127007486189734),(1231,195721459228740),(1232,210019607330998),(1233,105565330595899),(1234,1720503712730660923),(1235,1720475123414687768),(1236,130857387499718),(1237,136904298733721),(1238,623992510446646181657524371524),(1239,89464975092337560468619289),(1240,1053942376752324662),(1241,819747501359702073),(1242,188021186420761),(1243,117110941851805),(1244,819754099503210553),(1245,864790095776915513),(1246,195721458720809),(1247,188180185373013794954013704196),(1248,119860593279134),(1249,23623114769),(1250,16980115562),(1251,140754200207513),(1252,3407934),(1253,8302025743848334434464),(1254,12101424440460393652249),(1255,115464517337252433897005081),(1256,206716306628649),(1257,1582216135013560243774555336785924),(1258,14462598669197799194630),(1259,1008921229187940551),(1260,41875347376097023253547204869080023108),(1261,1396148323836420118),(1262,12212086874558538317828),(1263,71939388288306286689861830),(1264,11363460092572981370921),(1265,66527634972728),(1266,269893900405549592242462785540),(1267,8781713152306824356016),(1268,25636069407),(1269,66524413362231),(1270,307042076882410848209233641476),(1271,112163139592373),(1272,11363739317399145783337),(1273,129208187412678),(1274,1720568578212331599),(1275,1333096278779002897),(1276,1071983718196240559),(1277,66527701671977),(1278,9335115477816645787817),(1279,66524480446505),(1280,1013427025690697876),(1281,8781695141206379913374),(1283,12101392913613734617113),(1284,4464440851153048338457),(1285,869295345141883030),(1286,64079746917623837158973586),(1287,188185324230183448801647394820),(1288,131407142961303),(1289,27716444215),(1290,1139516821349040297),(1291,1117021365884354671),(1292,9445795942808658911405),(1293,1135035764393869423),(1294,12618824985600273399832),(1295,113262651236535),(1296,76171477274747668534821032),(1297,1711496514147164252),(1298,1044962119425269926),(1299,15503646889),(1300,1040440376715141278),(1301,855784545655709849),(1302,7121231435306550722696),(1303,846776247359185044),(1304,918840439003775129),(1305,8560212598639050645640),(1306,131407411396759),(1307,1040437628137422984),(1308,9445602261084499468448),(1309,1135019818724311220),(1310,128655746375789),(1311,23959896256),(1316,563016481055875113),(1317,128657088553069),(1318,1135006070465699877),(1319,23959896276),(1320,13135135721761327259716),(1321,3440702),(1322,128107333427397),(1323,76170960576738229853560900),(1324,9150593969143130947652),(1325,112163139526820),(1330,9335124487764679598253),(1331,9445795929614452351152),(1332,1135043461244297408),(1333,7859231815839272689813),(1334,1135035761843707972),(1336,1878139598783643740),(1337,63145551115099477873655522927250538522),(1340,76170960747878315168047172),(1341,76171477274750967069720644)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2455997,get4 s2455997 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2455997 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18a196c6df01a5 0x18e29c80050936 0x11ea1d5c05b104d 0x22f428f45f5949e) (w 0x202c40288090fc2 0x25ce15e85ec917b 0x1dac3c1884b08cd 0x1c5c3ee88010dba)) (q (w 0x1504031484b8e96 0x26662b4899880c7 0x12f4502ca4d0f0d 0x1632520c83908ee) (w 0x25244f341a18342 0x1f744b787fa9293 0x13242a3801f0e2e 0x11dc41c899f0452))) (q (q (w 0x218432483570aa6 0x19e434188910c46 0xd5e28f867b0d02 0xed61da83c10a2d) (w 0x1fb43ea84170fcd 0x138c3358200882f 0x1e440c7877a8cd7 0x216642c855292df)) (q (w 0x3c27689f909f5 0x1d4453d44fb8892 0x127c27d4751895e 0x14f418a831d0ea2) (w 0x13ee224844b001e 0x12bc17b894912cd 0x91427d8a551042 0x150429e80c9063a)))) (q (q (q (w 0x18c224844b001e 0xbde29e831d1036 0x1cc406982850b25 0x91423f851702d2) (w 0x206c22584490ad2 0xd941b1849d0956 0x1124225800f05ee 0x14f400980c9063a)) (q (w 0x152a17bc0630a82 0x19ec43b854d0722 0x10c445e851f06ae 0x14f418e830109fa) (w 0xd6c38e827e8603 0x127c51089ef0bda 0x4c18e83270602 0x14f443143018a7a))) (q (q (w 0x1fa444787ec86af 0x261c33d889110ee 0xa3c3d2435b9442 0xd5c24f835a86c7) (w 0x324534853d0602 0xbdc03185410a7a 0x17d40c18a5a8603 0x12ac52c83250646)) (q (w 0xc041abc81b063a 0x1504031831d05ee 0x11ba17bc5390a7a 0x15a418783018a1e) (w 0x86c286830086b7 0x21dc2ce8a728437 0x9fc28f867b1122 0xbca180c7d1117a))))) (q (q (q (q (w 0xcb4180849f04fe 0x1bfc1ad80611402 0xc7411080a1020e 0x3fc29c85410d76) (w 0x12f43df42f38832 0x9242b4831089f7 0x12bc20c810300ce 0xafe15f846a8a1b)) (q (w 0xc0436783990a19 0x106407f8539063a 0x290447443018dbe 0x19ec34088910c46) (w 0x1242cd450d8a3e 0x201c3c2879b097a 0xff428687c11016 0xf141cc8a5513de))) (q (q (w 0x3fc18e86cf06b6 0x208a07fc2bf0832 0x20e44058807147e 0x1f4a10dc21b0306) (w 0x12f4468435b933e 0xaa4536880b100e 0xc7419380670436 0x98c52b87d08437)) (q (w 0xcc403282d50336 0xc0424f80ff0436 0xbcc043810303f2 0x14f42a080c9063a) (w 0x1aec29c8419002a 0xbdc0318013062e 0xbdc35d82bf06ca 0x3fe0318013062e)))) (q (q (q (w 0x206a081c221037d 0x6fe18e82210b3e 0x1b7c13f8a7909f9 0x106435d84af037e) (w 0x28820dfc31d0a72 0x41c030819b0206 0x1b9c47b80fa8207 0x1b7c510827f0c82)) (q (w 0x6fc24f87190206 0x4c35d8315063a 0x5429e85410832 0x3fc1ab83170a72) (w 0x14f42a080c9063a 0x3fe03182f70a72 0x40e2a984d90f9d 0x19542c0841708cd))) (q (q (w 0x105c3f4410794a2 0x9fc08388c2837f 0x10240cd871d0712 0x2954198847300ca) (w 0x12a4253831d097e 0x14ba083c49b0ac6 0x54009810708be 0x32407f85410ac6)) (q (w 0x41e29c80630a7a 0x1c74373827f0e29 0x6fc297840307ca 0x12a4253831d0aca) (w 0x22c41ad41f98936 0x126c18e88590f9e 0x14f4083854103f2 0x3240318013002a)))))) (q (q (q (q (q (w 0x914187410781fe 0x41e29c810683f3 0xafa10dc1c904f9 0x84403342bf87f6) (w 0x1594090830d0622 0x88413289d88243 0x126c25484190142 0xbde20186d685e7)) (q (w 0x1b7c0e482851359 0xafc09082f3010e 0x4c35d831d064e 0xc5c00a85410832) (w 0x6fa090c49b0952 0xc7409084a70936 0x28411082648243 0x14e40838120837f))) (q (q (w 0x32403180ff0a7a 0x1e62064c41500c7 0xce44a340ff918a 0x129c19841079182) (w 0x152426384308243 0x22f428f867b10ee 0x1504002832509fa 0x10bc20d831d0a7a)) (q (w 0x1b8a002c063084a 0x5429e85410dce 0x106c18e84a91296 0x109421783e7073e) (w 0xc3a002c00500c6 0x293c528428588ca 0x24dc05e86e70fda 0x4c1b28a550856)))) (q (q (q (w 0xcc425587c7002a 0x18c1cf832f0192 0x2f618e80050a7a 0x28842fa81830255) (w 0x150418e80bd088e 0xe7c19884ab0a7a 0xe7c090800500c6 0x1629c800500c6)) (q (w 0x206a05ec49d0661 0x263c212849f0466 0x14f42a080bd07ce 0x14031839f063a) (w 0x18e002849b0a72 0x2f640188ef100d 0x3262ca85dd047d 0xfa41f880b70825))) (q (q (w 0x4ae21283e88243 0x12620fcc2e903f1 0x2c0f34233884e 0xafe1e8851683cf) (w 0x1e7a179c3390fc1 0x25aa180c775051e 0x1094455431785b2 0xd541c383cc864f)) (q (w 0xa643ac435386a6 0xabc1504357852a 0x15e4317835286b7 0x1e4414587a486a7) (w 0x1e3c14587a286cb 0xf3606680348713 0x1eca1f3c401101d 0x2c41f844159346))))) (q (q (q (q (w 0x1ef426c87be882f 0x10c61ed8066885f 0x9fa223c2990ed5 0x287c1854467943e) (w 0xf6c28783d513de 0x4e424344998ad2 0x13f60c788228273 0x14363c08a490f2d)) (q (w 0xdd22c9c4df0c7d 0x186c313805500da 0x81c08d82d10c2a 0x23ac47f8837071a) (w 0x165c52888231152 0x1364467889110ee 0x1efa168c50d0692 0x19ec44a86ef0a82))) (q (q (w 0x1e643c182950a42 0x224a168c4af05a2 0x1e1c50d879d052a 0x4740b542d185a2) (w 0x14e4168411d827e 0x5ae0b488da827f 0xe8400242d18ad2 0x21dc447450d93de)) (q (w 0x1776467859b9122 0x46c1d789dd06e9 0x23fc41b838d040e 0x19444628823133e) (w 0x1a742cb88770d3e 0x14e440245f58aa6 0x136c4e982b88c2b 0x15dc30485530aae)))) (q (q (q (w 0xe3408d88a30573 0x267c47588ff031a 0x94444888771046 0x185436c87130e8e) (w 0x4fc49a8781119e 0x2ee10680ba8c13 0x1618e89210009 0x115a095c3f90255)) (q (w 0x18bc40a83cb11b2 0x1c8230ac055104a 0x253430a8627883a 0x26f4002812b0ff6) (w 0x212444888770c92 0x1d2c1a4867b0d06 0x138445986dd0e2e 0x17b2002c8010aa6))) (q (q (w 0xa643b583e70a1a 0x4ae3c187cf0a42 0x19e443080051011 0x1e0c3f4812b0a72) (w 0x16257813f0c12 0x4ae018802f0911 0x224426385c308ed 0xe4423b413f90ee)) (q (w 0x68c270848687cf 0x1629e80048347 0xf2e22b862b0795 0xe92243c3ad13a5) (w 0x2c2d0450d87b2 0x1f603e88148b43 0xcee26f833b0909 0x154412862f00f9))))))) (q (q (q (q (q (q (w 0x154c48e80bc80fb 0x13643a786e10bea 0x14f405ec803100e 0x1629c80051016) (w 0x170e2b4816110e1 0x21c2304c1690625 0x135c46046158ad2 0x18f440880528c57)) (q (w 0x15a44f7830a8c5f 0x215c243463f849a 0x19060c481ec890f 0x175c08c810f04ba) (w 0x215c2ab89d513a6 0x167409f88610cb2 0x19ec33c8877112a 0xce44da45d7855e))) (q (q (w 0x23c19c83548cb3 0x1ab424346bb812a 0x274a367c89110ee 0xf2422a8a1d02aa) (w 0x163c31986450b5e 0x23244f484e10d9e 0xce419b85530aae 0x138409a83c68b1f)) (q (w 0x23041fb854d08aa 0x18d431c88770c92 0x163c34f869d0d46 0xce420d898f03f6) (w 0x163e50d892483f7 0x132446a82070a95 0x154c2fa845c8b5f 0x1b2439c87dd09b2)))) (q (q (q (w 0x152c24c893088bb 0x1e643fd82b30ad2 0x175c24389d30f5a 0x136421782db0e96) (w 0x154c2ab824d09ae 0x22a42d7812b10b2 0x21dc09f882d10c2 0x19ec34086791122)) (q (w 0x150422e83370a3e 0x10be00284ab0a7a 0x23fc11282b30571 0x21dc43086ad0b5e) (w 0x147c33d86791122 0x1f6c40087bd097a 0x10bc3a387130db2 0x14255853d0a82))) (q (q (w 0x202a002c53d0b1e 0x14e429e8005017a 0x2f60cc81dc800b 0x296a0a2c14f0289) (w 0x1b5a15cc0670332 0x58c1a6442f8802 0x163e2af85510626 0x48e091812504c9)) (q (w 0x263a0d9c1b31459 0xa5c3ae45af92c2 0x59c23745d78f16 0x99c0cb898e8beb) (w 0x1ce2364c3f10dce 0x1bba36fc7470d76 0x91c18446e3852a 0x50c0a580fa8dff))))) (q (q (q (q (w 0xf9e1c683e68e2b 0x9de062828d04ed 0x27ba390c2870f35 0x13643f4475187b6) (w 0x206c32e87d49037 0x208404687b69043 0x25bc4d58584811b 0x22443f488230306)) (q (w 0x1f5440d88c10cb6 0x1b9a046c08d0fda 0x2343f3482191c6 0x1401484a9094e) (w 0x1414031408d8f8e 0x10941fd846907d2 0x1972046c005011a 0x154c19b869d0d9e))) (q (q (w 0x1cf438487d51036 0x14163f287b70d9a 0x14046865d894e 0x197400246cf8fda) (w 0x1b3e36787e68cbb 0x13642bec57d1181 0x14253845d1037 0x68c061859490c7)) (q (w 0x1a7c31a863907ee 0x121c1d685570b12 0xc7c326868b137a 0x1b743b5884b0d56) (w 0xce43c1874b0e2e 0xcdc0fd80d905ee 0x1b7438b874b0ff6 0x1b3c22e88630f7e)))) (q (q (q (w 0x1425384a9011a 0x1a8445085588347 0x2304083882d0182 0x68c3f08a1b107e) (w 0x15c2083c005094e 0xdd433384b703d6 0x275424385d90d26 0x1a742f283c90aae)) (q (w 0x166c01e861f0c8a 0x1c4c36c89c70ed2 0x201406c84bd0e8e 0x1e043fc88010fb6) (w 0x23436781070f7a 0x23600284a9094e 0x288c34588610205 0x14a432e83e90836))) (q (q (w 0x18c00285630aca 0x15943e9808d0a06 0x15943e68005011a 0x64a046c005011a) (w 0x247447d4103943e 0x64e0bd8036820f 0x7ba0d1c4090a5d 0x6820f5c0b70806)) (q (w 0x278430283550716 0x178c30e892703aa 0xa4c355864d0b96 0x2320d0c339007a) (w 0x17a4242408d8a7a 0x7ee11a81ca83df 0x23211ac0d90f79 0xe6c28d44098a72)))))) (q (q (q (q (q (w 0x1024426445d8746 0x158c29644858f8e 0x146c4c983de896f 0x14a610c86c28a07) (w 0xd121bac38506e9 0x134c5324385877a 0x2f612380bc877b 0x322269c5691225)) (q (w 0x840c340c98126 0xf1e4e183c6830f 0x8aa03ec9c300f9 0xb2427a422b858a) (w 0x62288000858b 0x97a261c4dd0985 0x3400b425f803e 0x3c0068676802f))) (q (q (w 0x3c00b44dd8016 0x129c29640178016 0x129c29e850489eb 0x159429c87ed0a5a) (w 0x72a282c7c70fce 0x172e0f281e1045a 0x22282c5050fd5 0xfda004c4a70ac6)) (q (w 0x18d431c84890356 0x1cf446483370d3e 0x1f543d283390d9a 0x287c22f83108357) (w 0x5c12281ab10d2 0x112c22480090ace 0x14c2004c7e7090a 0x121620581ab894e)))) (q (q (q (w 0x15322b1c59b0d39 0x4940b640e381c6 0x14122f4c3110616 0xa02282c51d0a82) (w 0x1a1413f46058c26 0x14040f1465d8502 0x199e525854a8a03 0x78a33bc4bd0f31)) (q (w 0x90e12186c38372 0x1b7438b874b104d 0x91417685e88d9f 0x1d1e02381e48bd3) (w 0x1eda413c2170339 0x14142a087c70012 0x28d41f984b88013 0x212e26b88ba907f))) (q (q (w 0x125a431c15b0619 0x12421dfc493077e 0x1242434c3bb0772 0x125a450c4970e62) (w 0x124a458c0370072 0x22864508685106a 0xee61dd83b9121d 0x1b9a1ddc3430921)) (q (w 0x6f451248bd941a 0x1ace27886b29187 0xa34062817d11f5 0x6020bec339034a) (w 0x18c29848c58976 0x2dc2d78403101e 0x12422d7c4030dae 0xc6424848d1868a))))) (q (q (q (q (w 0x238e0dd849491b7 0x23a640384bd1015 0x1e1a477c15d0611 0xc4247bc79d13f6) (w 0x1452111c30d0446 0x243e12481e5042e 0x926124819903c9 0x1f82469c3fd11a5)) (q (w 0xcfc18d48839106 0xe341c384529227 0xb4c4a18758870f 0x1cac3ff872685a7) (w 0x238e25288e2923b 0x27bc10c812505ad 0x496185831102b6 0x72a0fac20d03e9))) (q (q (w 0x1d7a106c73b02f6 0x19fa16bc7770532 0x19fe007800b001a 0x1252302c7550c09) (w 0x14d43cd4921833e 0x25ec07e45358f82 0x11c2498c0b90806 0x62a4a1c3b70782)) (q (w 0x23ac47f83e7056e 0x251e448863d10ee 0x25da4a4c33f1465 0xbe24a5c0cb02ba) (w 0x4c06a49618296 0x6d40f04347868e 0xd44b3c0d5032a 0x22c043834692d7)))) (q (q (q (w 0xcf44b543478396 0x257c06681b90eaa 0x78c39d817b068e 0x19a4b7c043049a) (w 0xe644bdc9ef145e 0x19941b7836d02c6 0x1a1418449878086 0x22c043824103c6)) (q (w 0xc2413d81ca933f 0x72a13dc99f03c6 0x93428a81e3046e 0x25bc0ca836b0742) (w 0x10c06684ab07b2 0xf644b7836a9347 0xd419180430956 0x9ec4f781951346))) (q (q (w 0x12ac39b873b02f6 0x25be0788043049a 0x252c1268a1106c1 0x23b419183a1006a) (w 0x3bc4b784a50086 0xd041e7836a86c3 0x76e0ed84969297 0x52c0408309067e)) (q (w 0x9ac4cf87550196 0x129402188ed01e2 0x202078c0ef12de 0x78a4d1c0cb1292) (w 0x252a4d5c1bb0482 0x25bc252804306c2 0xcbc1e9836a86c3 0xd0447080d50026)))))))) (q (q (q (q (q (q (q (w 0xcbe25289ab0eaa 0x27bc19781db04d5 0x10043aa834106c2 0x25bc25289ab01de) (w 0x268c4f740ef8086 0x23b4077808901e2 0x3be021896f094a 0xe644f786ff00cd)) (q (w 0xcfc059836f06da 0x52c0ae80810cca 0x10c47680ef0196 0x229406a40cb894a) (w 0x261c1b780ad076e 0x26ac06587550682 0x32e0778043094a 0x27bc033824704f5))) (q (q (w 0x1b0a078c3670646 0xcf43aa80d50482 0x259c1b380f106da 0x10c05680b301da) (w 0xd1a06ac0cb01de 0x1cec0f181950372 0x261c06580430482 0x72c43640ed81de)) (q (w 0xcf44b58011019a 0x3544c380ed0eaa 0x33606580ef0086 0x172c0a582610b3d) (w 0x199402180cb019e 0x35606680ef02ba 0x25c06a80150e99 0x10c066808902ba)))) (q (q (q (w 0x98a04bc0cb01de 0x12ac04b40cb8596 0x10bc1cf880c812f 0x19a066c0b707de) (w 0x58c33240bd817a 0x32076c0b301ab 0xda077c1950366 0x1cec1b7817b067a)) (q (w 0x10c12683d303c6 0x10c07c80ad0956 0x91c39d40f1812e 0xf6403341b38332) (w 0x282c2da85cb0332 0x3bc01c833f001e 0x2b407680f102ba 0x25c4cd804301f2))) (q (q (w 0x92403341cb8956 0x12ac2da836d0732 0x26ac007874883b7 0x10c07c80b7094a) (w 0x3c404b899b02ba 0x3c40e581db0396 0xda076c04301da 0xf6439b836b0646)) (q (w 0x9240338043049a 0x10c07780f18086 0xe841b540ef8956 0x78c39883d90a2a) (w 0x2c4bd82410956 0x3be02180ef015a 0x72e021820d03c5 0x72c13082ef11dd))))) (q (q (q (q (w 0x21c255824d0e76 0x25c021815d01e6 0x2cc0b1897683b7 0xbf4132420d812e) (w 0x9340e5824984fe 0x22c04b89770956 0x3be10681db01de 0x78c39d817b01e1)) (q (w 0x83402184ab049a 0x1222077c0ef015a 0x1fac3f3851f10be 0xccc1268737033e) (w 0x3b4200840b01de 0x3be126873681db 0x6ce07684a50365 0x252c27583a10a29))) (q (q (w 0xcfc0c941db87b2 0x57407980ad01e2 0x28dc39d81db0c26 0x23b40d98067049a) (w 0x83407684a51356 0x67204bc043012e 0x93451b873b036e 0x26a2056c043012e)) (q (w 0x243a076c36b09fe 0x2564076848f06ba 0x52c20080f3017e 0x85437f83130e2a) (w 0x184c0ae80ad00c2 0x25c1268a370e76 0x20d2056c0431356 0x128c46140bf85de)))) (q (q (q (w 0x3c605b882081db 0x67600a817b0581 0x1f220d9c53f0f9d 0x12f43f941db8a82) (w 0x26c43d8420d8fee 0x9ee24d84b684d7 0x126c191c84d0f8d 0x126c42687c8865f)) (q (w 0xd8629f87fa868f 0xdae24d884d0fa5 0x9921b6c53d0ccd 0x156c2a8834d0172) (w 0x1a7c2f989da876f 0x3142a089a10f66 0x1e843bb87c9051a 0x213419784030ebe))) (q (q (w 0x1252205c5ab0936 0x26d40cf83330a02 0x1a7c2f9863504f2 0x1d7c3d980c51192) (w 0x21342568047091f 0x102c3e3849b12ba 0x21340ed849b109a 0x126c42687a10936)) (q (w 0x102c20183228817 0x22f2191c49b0a62 0xc8a04fc6e7013e 0xeec01b440b81da) (w 0x197414084eb0386 0x1ba424d88b501a6 0xeee191832f0816 0x7de19681f704fd)))))) (q (q (q (q (q (w 0x165c3e788370fa5 0xda196c5530d3a 0x124c24881c30632 0xdc26b832c806f) (w 0xd1c29e81f706e6 0x22d420586e90776 0x106c1918905065e 0xcb201bc49b109a)) (q (w 0x213427284d706e6 0x234218cc49b120a 0x126c18c88db10d2 0xf8c36443198d5e) (w 0x1ba404381c703ee 0x15040df8418838f 0x113437486c907c6 0x124c18a8343038e))) (q (q (w 0x10620dfc0150922 0x99c2a0822107c6 0xe141a282630112 0x6fc24984910326) (w 0x232a0c9c6e90d5e 0x15043e98263082a 0x22c416081c3033a 0x1a720cec6af0dd2)) (q (w 0x7dc20a855514e2 0x1ba437383e30a82 0x13940ce8015001e 0x64c26b84eb09da) (w 0xdc13d884d0632 0x16ac45a849b120a 0x64e24d884d0f92 0x23ac0d9419d81da)))) (q (q (q (w 0x190c43b88611342 0xdc24d884d0c8a 0x6fe0ed89a08367 0x1b14247829f13c9) (w 0x1524089838b0f42 0x6fc34e88770a9a 0x6cc299845508a6 0x1abc023819304a2)) (q (w 0xdc29688b5033a 0x1f4c24d884d04f6 0x1f2c24d8905109a 0xde24d827b109a) (w 0x70c0c9c73f04f9 0x213401b87c6833b 0x15043fb40378936 0xb7439641b38f86))) (q (q (w 0x71e1cf8442837f 0x7de29288311045 0x27a110c53f0f71 0x9ee13e827f0386) (w 0xda2160c9710fa5 0x59407a42dd87ba 0x1bbc34440f5816a 0x17c444a860b0a72)) (q (w 0x5c4e380db0cea 0x3c005861105b6 0x16841438565001a 0x1aa200bc6050cde) (w 0x15044e0416587fe 0x12a44364017802e 0x271c0be80da850f 0x34005860b0012))))) (q (q (q (q (w 0x129c26e8629001e 0x5c3788037109a 0x16842b286050cde 0x340058033050e) (w 0x5e34d8613001e 0x21b206dc58b0d1d 0x2c0198613000a 0x270400b800f001a)) (q (w 0x5c28f81e68067 0xc6626b845a862b 0x3400780390aa6 0xc5433c88610016) (w 0x12ac4b640338066 0x1c9422a4315849a 0xcc34d432393ea 0xcb629f867e8067))) (q (q (w 0x1a3a197c3f90b79 0x25d419641038206 0x79c28f867910c2 0x694331432d802e) (w 0xcb43088103051e 0x2c28f8679103e 0x5c0f3800f001a 0x40e34d80330b42)) (q (w 0x116a196c4d70d31 0x3408186290072 0x135c1a2c00b001e 0x1554024805e868f) (w 0x1bc44e8867910c2 0x3c006869b043e 0x168400b81e70016 0xaea02fc3470066)))) (q (q (q (w 0x96c12b81170416 0xe418c85548417 0x19e443081030c52 0x3400b81e70a3e) (w 0x36a10fc00f0016 0x184410f82d905b6 0x36e007800d0016 0x1ab408d818d141d)) (q (w 0x137447f88eb1046 0x180c33f8833093a 0xcc2d080390c0e 0x21dc44881030c52) (w 0x5c0f3851f0cf6 0x34007858b053e 0x36c16c84e50016 0x1a241a281030c52))) (q (q (w 0xcb42aa400b80be 0x218400581030c52 0x5c0f3851f0cf2 0x3629f80da8017) (w 0x2c00684fd0cfd 0x19ec44880330b42 0x79c02f86890a3e 0xe841f4400b802e)) (q (w 0x154c1148556801b 0x5e4c7842e801f 0x1562019c3411351 0xf74208403993aa) (w 0x2a02fc46f08da 0x118a06dc4ed09d6 0x118a081c1bd093e 0xbac18741e783e6))))))) (q (q (q (q (q (q (w 0x79c25c41f382b6 0x133428a83930a7e 0xfc20f3c4e500ca 0x99440685290742) (w 0x214041800a843f 0x2164db82b88107 0x2c01b85c30825 0xfa402383431356)) (q (w 0xe8c1cb89130636 0x8a62f680850742 0x8a2040c0810105 0x2c40ca8081093e) (w 0x25a2041c26504c6 0x127c4294229943e 0x87c05b8261008e 0xe841cb80811226))) (q (q (w 0x77a041c083010a 0x6dc0ca849f049a 0xe8c20b8083032b 0x1822041c0850742) (w 0x6de0338441048e 0x66a10fc2eb0015 0x10dc1f642b9842e 0x13c411d40b98172)) (q (w 0x70600581c103e2 0x5b20f8c5690be9 0x52c10d41238246 0xfb20b6c6cb010e) (w 0x2a096c0b5025a 0x13a4005421b829e 0x3042fb423b89ce 0x49e05981268577)))) (q (q (q (w 0xb2c18cc5610aa1 0x5a42038472865b 0xd34202832c868b 0xb2c18982c50496) (w 0x28e2162c1690abe 0xbec1da4347848a 0xb3448a43698aa2 0x11cc1fe877a870b)) (q (w 0xd1c4af800b07aa 0xe14202439382d2 0xf541da8470870b 0xc4429482ef0016) (w 0xff44a9824b0626 0x5a41a383930ef6 0x26e414b85690eae 0x1dd21c9c7711376))) (q (q (w 0x1e0a1cbc0d90a82 0xc14288439f897a 0xe4c1cb43bb8a2a 0x21c2f443938efa) (w 0x5a42b48312872f 0x8dc11685128817 0xd60688034845b 0xb2c13283e3076d)) (q (w 0xede061872881a3 0x68220bc5390f91 0x1d043dc87f1031e 0x1b443c987650e1a) (w 0x126c25487d70efa 0x271c29d8903094e 0x14bc06885390ab6 0x14e43f1855b082e))))) (q (q (q (q (w 0x68621c82aa81a3 0x9f438e80110391 0x25c43e3441784fe 0x14c12f8822886f) (w 0x1e3c328845910ee 0x15f434f869d0e72 0x14c212fc4bd0aa6 0xffc0d544418806)) (q (w 0x110e05b87068357 0x138a164c2c90611 0x22ea03bc07500ee 0x7aa226c4d70836) (w 0x218400741eb8e32 0x2c27786ea88a7 0x1e1c44687e088b3 0x44069445b8ede))) (q (q (w 0x46008810881a7 0x202009c0130211 0x2c404040af815e 0x2c60b0846e8103) (w 0x42623c81890ae1 0xeaa0abc8d902ad 0x70c01a43ab827e 0x123e430884e88db)) (q (w 0x1ee2249c56509e9 0x14f43dc44a38012 0xfdc1db8488895b 0x2aa1dbc6350c72) (w 0x30c2d180e50526 0x16342ca81370b4a 0x1a7c4a682010aae 0x16c435689bd076e)))) (q (q (q (w 0xcdc35584e10c9a 0x1ed401e83390afa 0x5943dd87750eba 0xa42b28971138e) (w 0x1b0439986fd0f66 0x3443e187bd0946 0x4de20181728157 0x1eca251c4ad0f7d)) (q (w 0x2ae055849b109a 0x9f4140814b01a5 0x213225bc1c3095b 0xfec41e44b98936) (w 0x139e09e855689bb 0x13a60b485690ba1 0x4a276c4df10b9 0x42051c0a3028e))) (q (q (w 0x22fa008c0a3028e 0xa9c118817f03ea 0xb9c453827d0022 0x1442008c2bd0456) (w 0x19a051c49d07a6 0xc3418581670496 0x9aa0a3c56913de 0x1e1c3b7828d10fe)) (q (w 0x7d625e876a82ff 0x7d4146887f1361 0x21aa0bfc17f073e 0xa340fa422b8052) (w 0xa343b744ef873e 0x832277c4ef0f0e 0xe5c15e8417011a 0xdc046c22b02fe)))))) (q (q (q (q (q (w 0x1e743e985650a5a 0x1dbc14c88e90526 0x5fe277826b0f0e 0x1e740bf82c70d0d) (w 0xa6447485650526 0x5fe3b787870fa6 0x48c3658029013d 0x92c52d8313032e)) (q (w 0x159401b8065058e 0x216c06982808457 0x299c1d244f18336 0xbec1e883e307ca) (w 0x98c1338a5b0b0a 0xbbc1e8c22b09e2 0x1594297817f143e 0x1e743e988e9006e))) (q (q (w 0x1e1c3b782930532 0x5fe277826b0976 0x159449e83d1129d 0xf4617682ef0016) (w 0x19416380570455 0x14b449e83d1011a 0xa6447484bb0aca 0x7d41cf82930cee)) (q (w 0x28f4277826b02fe 0x28f43e9405782fe 0x15944e387ec811b 0x124403186c882ff) (w 0xfdc3fb80b70666 0x135c13f80c10fda 0x18c44ba8553100a 0x233428f867910c2)))) (q (q (q (w 0x15c25d817f11d2 0x1fb2115c809011a 0xa3c47486bf03d6 0x23402b822b04d6) (w 0x5fc474422b8f0e 0x1e1c115879d052a 0x1f720bfc08d00ae 0x271c525422b897a)) (q (w 0x19dc14a88e90aca 0x5fc02b808d073e 0x1414008854287c7 0x159401b81a3138e) (w 0x68c0f58a4a8347 0x5fc04680570d7e 0xeac400408d87c6 0x68e25e84c90e96))) (q (q (w 0x20e20f5c40708fd 0x153420d83f1063a 0x2dc28f867b10ee 0x10a42f681830552) (w 0x234474805707c6 0x2360bf8a4b02fe 0xafa0bfc4bd0ff5 0x7c215fc9ef05f6)) (q (w 0x255c1bb80670466 0x15a41ea89df0892 0x12f426486ce8467 0x132436e866a85f7) (w 0xbec09e88fd097a 0x154c00785571092 0xf8e291867910c2 0x17942e080dd02ad))))) (q (q (q (q (w 0x1b741fb84c90aee 0xf8c26d8899066a 0x18c43408623083e 0x14cc33c88610aa6) (w 0x148c1c886830c92 0x55c4fa83e282af 0x1924299894d0792 0x19e4341884910c2)) (q (w 0x14520abc17f0a46 0x91428943e381b6 0x161c1f2c0db0016 0x254a277c56901b6) (w 0x36405544f18496 0xdc2a0843709eb 0x247c46444378012 0x25c451e44ff8b52))) (q (q (w 0x141625e88008a03 0x13ca000c5010001 0x1452279c5131326 0x8bc12188e306be) (w 0x21d40a5800b01b6 0x6f44ce849d12d2 0x36c4d4422f8976 0x23a40d584368487)) (q (w 0x15144a28523041a 0xd7c1978a4a86bf 0x11424884d7093a 0x23424e8243019e) (w 0x9f2121c545045e 0x287c2b283e508da 0x23a40608964865f 0x23424e84bb065e)))) (q (q (q (w 0xd041998545045e 0x8be51e8243067e 0x28f2121c5410419 0x8ac117827f143e) (w 0xce2758032845f 0x23a2117c22b045e 0xcbe2a284d7124a 0xd7e19784dd1495)) (q (w 0x5fc00082430155 0xcbc01b86770a8a 0x6f424a424386be 0xc9c0fa432f893e) (w 0x225c1aa8a4b007a 0x15141068861066a 0x148c2298678864f 0xf9625c8a3c86bf))) (q (q (w 0x21ec21bc11501d5 0x98c13382a9014a 0xd7c4744453807a 0x90c00c808d07ca) (w 0xff4525435f8a8a 0x1124106446d926e 0xd1c24c800b08da 0x15a44af816909de)) (q (w 0x642a2808d02ae 0x28f425d822f0486 0x21cc01780c888db 0xf42298183135e) (w 0xbec028846d03ea 0x55c1af84c7064e 0x1a04311857f0cf2 0x23429086830b6e))))))))) (q (q (q (q (q (q (q (q (w 0x90c00c839f0a8a 0x45446e4051845e 0x32615b80a710f6 0xbec19a889706a9) (w 0x188c263803d0192 0x16dc33c88610d02 0x1832064c5210d06 0x287402482e50b5a)) (q (w 0xb9628e83350aae 0x21ec417860f0aad 0x32417282fb056e 0x14433b891d0056) (w 0x22542bf88610c62 0x148433d86810cf2 0x2341cf826d098e 0x151411782430032))) (q (q (w 0x27e4005402b86be 0xfdc10683330466 0x21843188557027a 0x55c01586790262) (w 0x2341f288e90a42 0x8bc1218a3d0032 0x2322015c4bb0a8a 0x151413580519146)) (q (w 0x834015854109f6 0x135c4a2402b8a8a 0xac1f288e88193 0x254c469402b8a8a) (w 0x55e14586768263 0x21241ed852113de 0x9ac005869f0302 0xb6450f814f0aae)))) (q (q (q (w 0x9342e883b50c12 0x151425d856902d2 0x2c0a680f4845f 0x144c125824500ce) (w 0xf741ea84af0e32 0x3d61fe856907b6 0x3d4239895712a5 0x8bc046889309ae)) (q (w 0x292c1fe851d0a8a 0x12ec015856902d2 0xaa411c830e81eb 0x12bc43d851309e6) (w 0x147425d8545011a 0x55c43d422f8056 0x287c15489ef04d6 0xf5411785d10c12))) (q (q (w 0x24dc032824b0836 0x3d40b5813111a6 0x15140b48a4b07fa 0x113423740f58ad2) (w 0xaa450f83d5057e 0xa5c189826b0cee 0x15a425d85450522 0x222416c80f503ea)) (q (w 0x9342b48311049a 0x55e26b88928263 0x5ae12684bb13ce 0x78a117c02b0a09) (w 0x8b612684bb045a 0x8b4002c0050419 0x2c01585450a3a 0x5ac1ee83d5008e))))) (q (q (q (q (w 0x4c40b080f50ad2 0xf6c002851a8263 0xa5c185867713de 0x147401584bb0262) (w 0x151407a81f50ad2 0xf744964131849a 0x4c6466813082d7 0x15a425d81570a25)) (q (w 0xf1423a89cc845b 0x8cc31585108467 0x12bc116823d135e 0x15a428e84bb0692) (w 0x15fc1cf80f503ea 0x1a04416822f0c46 0xac2a2808d0a42 0x292c4a986b681eb))) (q (q (w 0x4c407a822b0ad2 0x8b40ab8956845b 0x23407a822b07ba 0x15a425d85450262) (w 0x15a4126816a8263 0x279c230831082d7 0x154c26b85690976 0x19e4430855705b2)) (q (w 0x3d412681310a3e 0x1428840f58456 0x218428e855309ae 0x5ac04685210cf2) (w 0x15a407a83dd0a8a 0x115a002c4bb0056 0x3d6459894d0cbe 0xeac20f81130a99)))) (q (q (q (w 0x13243a580f511b2 0xd2446384c7097a 0x5fc11788b310ee 0x2184324812b000a) (w 0x19e43418849105a 0x147c117867b0d02 0x2be05780f881eb 0x21842ab813d11f9)) (q (w 0x8ac07cc51f0cf2 0x231c0d1822f01ea 0x4ac33c88610cf6 0x25340158681105a) (w 0x140bf851f1092 0x1a0441684ed045e 0x8bc07a822b0a3e 0x1424988e8800b))) (q (q (w 0x30409940f58a8a 0x12ec4ae83d104fe 0x144748565045e 0x26d4135412b8a8a) (w 0x151419c80d70256 0x18c407412b845e 0x7d410681370806 0x23a452584bb0256)) (q (w 0x271a095c545000a 0xf4413e41318aca 0xe7c0cf81a504d6 0xce425d84a90912) (w 0x23a45258131045e 0x20b42968545000a 0x23a42b2812b0c6e 0x8aa095c545000a)))))) (q (q (q (q (q (w 0x14474812b02ca 0x23a2095ca4b0a8a 0x4ce2a28005129e 0x26041cf819f050d) (w 0x7d409586771116 0x4cc19c8403008e 0x151400288e91496 0x4de11780f50456)) (q (w 0x67c0d1c5eb07ed 0x7d613f827d0182 0x2ac09b826b05ce 0xfec0bf83390002) (w 0x19dc07a822b0266 0x144748a4b0256 0x651e822f0a8a 0x1f3a002c41f10f5))) (q (q (w 0x12143e287cd1036 0x3d6201894f116a 0x61a095c69d12e9 0x21dc3568549083e) (w 0x1ea437c872f1122 0x4de44884fc8267 0x4ac0b281330f45 0x25c43b941338f56)) (q (w 0xa42b2893d0266 0x4ce00087ad0f42 0x1f642a9856304bd 0x22ba0bfc81b09b2) (w 0xb9c32b827d0b06 0x8d40c784fd0526 0x10243f841878f2e 0x105c0e4817b117e)))) (q (q (q (w 0x1a742ab82d904fa 0x1f6c01e81870b36 0x25c40b2817f0ed2 0x159407a8029072e) (w 0x5fe099884d0936 0x152c0c188f90f31 0x19343458479124e 0x1f743b583390d56)) (q (w 0x1c5c3a586dd1002 0x126c0b2800102fe 0x1de207ac0f5109a 0x3d43c087831036) (w 0x21340b289710936 0x1a7c42784c281eb 0x584005417f8d22 0x83629f87f2830f))) (q (q (w 0x8ae44688431411 0x110a116c0b507d5 0x121a117c4031262 0x192434985570792) (w 0x193432a865310c2 0x7ce0b081f28467 0x87426384c90ae5 0x90e50f827a846b)) (q (w 0x44e089811701d5 0x97e44e88df04fd 0x19603280610889 0x102c18885290301) (w 0x9ae122856902d2 0x89413dc53d0001 0x127c369428790ee 0xb961438740857f))))) (q (q (q (q (w 0x93420183ff0e8d 0xdb202ec05d0952 0xbee3f18877055e 0x2a4149895d0ef9) (w 0x2254157825704ba 0x63c02e877c864f 0x15942d383270306 0xa1c36887c90aee)) (q (w 0x262417d82e500a6 0x894157854d0722 0x1743bf432790ee 0x16fa02ec183031e) (w 0x25743bf435f8526 0x159402e825706be 0x225415783270f96 0x12fc17d405d85f6))) (q (q (w 0x1b8440b405d80ba 0x7f41ad42fb8e36 0x169c0298576864f 0x1534112839105ca) (w 0x7fa1afc877055e 0x41af80a9052e 0x89400e825700ba 0x97443b854d0232)) (q (w 0x24fa00ec895055e 0x14a401141ff8ad2 0xf544c98519132a 0x89413d87f48047) (w 0x1b8a13dc05d10ee 0x21844f4435f912a 0x6240f686790202 0x16442dd85db1026)))) (q (q (q (w 0x225414b89850aee 0x82400f82e50b3a 0xabc2a68391003a 0x1d9447f8877044a) (w 0x9ec1438877055e 0x7b400185da84f7 0x7c2ce887711fe 0x4ec19340038412)) (q (w 0x23fc0f6810100ea 0x176c2bb85bb0b3a 0xe44172801f0b22 0x89410482af0a9a) (w 0x40203ac01d10ee 0x5d415082a505be 0x16742bb85bb00ea 0x74104801f05ca))) (q (q (w 0x894157854d0722 0x1c44001410190ee 0xb640ba824d03fe 0xd7c15181c50726) (w 0x40420f810f105e 0xabc12882250a9a 0x742ce889510ee 0xb64111413b84f6)) (q (w 0x1ff4151856902d2 0xa7c085841f021e 0x1674157854504a2 0x2a412c410b80ba) (w 0x225416d818f0536 0x15dc2fe85a701ae 0xb9413d813b0216 0xabc2a683910412))))))) (q (q (q (q (q (q (w 0x7400f8877044a 0xd6c0ba8074803f 0xabc2a6810b003e 0x9ec00e859d10ee) (w 0x1c04001401f8276 0x40408781c502ea 0x1534112801d0b3a 0xe43b82af003e)) (q (w 0x242a00ec3f908fd 0x4b40e3401f9052 0x17b436b85af07de 0x254c43e4075816e) (w 0xc467410180ce 0x119411d89e68217 0x14f43a0412d82c2 0x5d62b387348277))) (q (q (w 0x1d3c14a86250ffd 0x7b606280e8838f 0x147a0ffc2cb0e69 0x7fc131420990f2) (w 0x1b3c47c820883ff 0x12c09d81ff0ea6 0x13c034806b00da 0xdc3a741ff809a)) (q (w 0x22d439e41ff83fe 0x16ca111c2930e46 0x3d406280e9026e 0x12c367808f0122) (w 0x13c034806b00da 0x88c2208723009a 0x4ec39587350e7a 0x1d4a09bc1ff0936)))) (q (q (q (w 0x71c09b822381a2 0x88a09bc1ff0e56 0x187c0e3c8911046 0x1cbc121873483ff) (w 0x1c8c149828d0e56 0xd5439c86af0222 0x125c1df833303fe 0x1b3c0e6808f012a)) (q (w 0x12c09b81830276 0x13c034806b00da 0x23c0e9819f009a 0x44609b81830126) (w 0x4442e986490a65 0x44624d852d02ea 0x1b3c4fb81c70b99 0x13c035804b00d2))) (q (q (w 0x60c088804d00da 0x1b3a088c13b026e 0x4dc0c1813b02de 0x1b402581110e9e) (w 0x134027806900d6 0xc941f441119306 0x150408f8012826f 0x5b41b38231054e)) (q (w 0x9f413f817b0392 0x1872009c26304ca 0x47e35d83390baa 0x67c31889330501) (w 0x1aec08f83390c3a 0x1c0c29684a70e72 0x1b4025804f0222 0x1594034806b009a))))) (q (q (q (q (w 0x47c39c413b8e6a 0x1c0c09d872f034a 0x1b4025804f0222 0x47e034806b009a) (w 0xffc09dc0090fc5 0x44439a811f0d52 0x47c449874e823f 0xb64499828282db)) (q (w 0x1cbc0cf86790c62 0x75c0b68483034a 0x1d3c29086810afe 0x1c0c049808f023e) (w 0x1b4025804f0222 0x155c034806b009a 0x1d3c290867910c2 0x21143a74093823e))) (q (q (w 0x2464186416d823e 0x19ec43b816d05b2 0x5a423f841b0ad2 0x1a0431186df080e) (w 0x1cd429b87530a3e 0x24c14c87230222 0x25d2049c11f0e9e 0x444381867910c2)) (q (w 0x134036804b009e 0x1b3c28f806900d6 0x13c08f874f0126 0x1ac026806d0096) (w 0xe1423f404b80d2 0x13e44d8456809b 0x24404a804b0e8a 0x13a2025c11f0e9e)))) (q (q (q (w 0xd341964069919a 0x1b7a035c40502ce 0x188c1aa8333065e 0x23c04a851f0d02) (w 0x1c9c26b83150e72 0x1b639a89250096 0x106c1d189391175 0x16446282f88127)) (q (w 0x1d4c049846f029e 0x27bc16582bd07b6 0x13a420582d90552 0x1cd40b4824d0ad2) (w 0xa2c148872b0e46 0x12c393806d0e5e 0x24404a804e8127 0x24e049804f8e8a))) (q (q (w 0x1cfa027c06d009d 0x1b60de8969094a 0x24c047809103d9 0x1a0c2db804f0e5e) (w 0x1cd407787230a46 0x24602587270126 0xd54199849f092d 0x148c34086230dbe)) (q (w 0x12c393808f012a 0x23e04887390126 0x11a2048c4331395 0x1cca04ac3d5132a) (w 0x13c39780930cc6 0x1d02027c08f033e 0x19e440f804f0a82 0x1cd2027c0930a42)))))) (q (q (q (q (q (w 0x1d3c025872712e2 0x3443fa404b809e 0x23e25586d2809f 0xbc01680310345) (w 0x100c0b987008127 0x19b447f84e28223 0x14c4c088250b8a 0x1bb401b894d0dea)) (q (w 0x1a7c1e481110aa6 0x18cc31a88770c8e 0x1a9401883f70bee 0x1c4017806f005a) (w 0x34438f849b00e6 0x24c38984dd0e22 0x1c02016c04b0e12 0x1c14250852d0aca))) (q (q (w 0xb60498713005a 0x257c017c0db1405 0x1c6c40e81ce8063 0x514238402d805a) (w 0x1c620080cc80df 0x1dea039c16903d5 0x132049c071012e 0x113a026c1690ac2)) (q (w 0x24dc18683e1029e 0x33620381690ad2 0x2802088c8230f59 0x47e05b85ed058e) (w 0xa3c16380170f4d 0xd8c04941458126 0x17b41b14145828a 0x132049c093028a)))) (q (q (q (w 0x14e43d3404d880e 0xaa42f687a4828b 0x5143d8809310f6 0x106c21787a4828b) (w 0x9ac23f4145828a 0x5b6203816907ba 0xb44224844b0016 0x11fc0328a3082df)) (q (w 0x27bc2f6816f02d2 0x278c3f44065880e 0xf04051853f0fce 0xaf418682eb0016) (w 0xd141d184330126 0xf5c0b4840708e2 0x5b60b6804d00ca 0x334154887b0fd9))) (q (q (w 0x106c0b7809302da 0x1941eb83450866 0xc8a026c569009a 0x196016800f129a) (w 0x3364f5853b0f71 0x14e4038c0710fc5 0x1fb4247806482db 0x19e442488610fca)) (q (w 0x19629186830c92 0x136c30c87250795 0x1fb4449841f083a 0x1fa442782270fca) (w 0x207c324853d00ca 0x148c33c868310c2 0x24c06b834902da 0xb4038804d028a))))) (q (q (q (q (w 0xb1c2f6404d8096 0x5e038804d002e 0x1a7a015c02b0add 0xb4261404d9102) (w 0x12c2c440658096 0x24e025882480e3 0x1520a2c04b0b19 0x12c2c840558096)) (q (w 0x5be025857682db 0x1e6016804b00f1 0x5ce016804b0af1 0x5d6025802d0b29) (w 0x68e016804b0b31 0x71e016804b1029 0x15d20e4c02d0ad9 0xb42b841cf805a))) (q (q (w 0xb402584b283a7 0x62e025818a83af 0x7ae025802d13a5 0x7b6016804b13a9) (w 0x7fe025802d0b25 0xf1a100c04b0401 0xb43554223805a 0x12c30c42258096)) (q (w 0xb41a94231805a 0xb403e42438096 0x9660258a0e80fb 0x9ae025802d090d) (w 0x82a13dc04b13d9 0x12c4a3420b8096 0x12c0168038850f 0x12c01683aa8073)))) (q (q (q (w 0xb4025860e8543 0xa9602583b68547 0x5fa084c02d0211 0x8d20bfc02d0096) (w 0xb411942358096 0x12c4df402d8096 0x12e02582fa8467 0x20b44b888fb0ef9)) (q (w 0xce43b289b50c6e 0xa9e3f887d70262 0x1eba172c00f0345 0xbee4dc87850e42) (w 0x1eb2191c0010a91 0xc9e40387990516 0x81c196c11b0315 0x4be05a812e865f))) (q (q (w 0xd521a2c5a50289 0xfb21a9c3af0752 0x153c51743558102 0x8ba1adc0b7087a) (w 0xd7e4a784850e32 0xc621b1c41f08a9 0x46421b43198556 0x68c2e481ac8233)) (q (w 0xdb64b887c8835b 0x2153c2a70f91 0x5fc2a943918a7e 0x19343288861072f) (w 0x1b443f980f509fa 0x1df428e804f0fee 0x7fc271439f86da 0x154c2f2800f0b46)))))))) (q (q (q (q (q (q (w 0x22442db85810aae 0x19b433985cd0ba6 0x262431380930bbe 0x1b44348869f00a6) (w 0xf428e804f0fee 0xa4c0c781650fae 0x271c3b2836d0efa 0x1f8c1cf84b10aca)) (q (w 0x1c11a892683ff 0x173c2f381d503b2 0x63c14981ff0ca2 0x147402787f70da2) (w 0x15944e38765007a 0x5943eb836d0efa 0xb9c00940078fc6 0xdc15e82a70f4e))) (q (q (w 0x1f240b280070f26 0x294a003c7e306da 0x1ab41d681eb054a 0x894016868b137a) (w 0x5943eb8339066e 0x1c05587e30da2 0xdc3f8836d0efa 0x1f2428e804f0fee)) (q (w 0x1d94201835e8027 0x1f8c228836d0026 0xdb400380ab01b2 0xa43f1400788a2) (w 0x4e00387ef0f92 0xf541ed81f30015 0x14dc3fb402d93ce 0xca41e78370809f)))) (q (q (q (w 0x78410781e283ab 0x6d41e680ae83b3 0x19c1d9832503b2 0x266a057c04303aa) (w 0xe6c1f441b5819e 0x764033832906e2 0x10c057800b0372 0xd041e9836e815f)) (q (w 0x7562d681a28373 0x76611f816d0bc1 0x49e02181270885 0xa8a06ac0b501a9) (w 0x14fc3e141e1827a 0x7ce09887d283c7 0xaea0ffc94f0fa5 0xa0413e823585b2))) (q (q (w 0x155c16c81f48547 0x25c43c382a50d3e 0x1f8417983370fa6 0x1dbc37281ff07fe) (w 0x7d61b5880503e6 0x1dbc160817d0f0d 0x1ec41b5880503e6 0x1f4a0bec7e103ea)) (q (w 0x5f63f6817d02ca 0x4e632d869d0271 0x7ce13a85ef01cd 0x13d20fac2b303d5) (w 0x14fc19141ff8a7e 0xb6404f827e84eb 0x17434e89a0854f 0x3ea15dc78d0156))))) (q (q (q (q (w 0x119a067c15f019e 0x12fc3e340fb813e 0x1f2c2a0800682bf 0x1044d0400782be) (w 0x174319869d07ee 0x1f1419c80070156 0x1e3e381ab0f9a 0x10618485070619)) (q (w 0x101202ec24d0c11 0x157c1c242c1877a 0xf5450f81468683 0xa442d4435f87b6) (w 0x2f21b5c7650f72 0x21c40a181670d0a 0xf6c2b4863f13de 0x3443d840bd87aa))) (q (q (w 0xdb64e387a48287 0xdb61b685650f41 0x7fa1b7c9710f41 0x1e94099803709ba) (w 0x4ce1b780d10f62 0x4f420d80df01c9 0x155c0ba815311b2 0xa9418e869f0402)) (q (w 0x16c430e89bd140e 0xcdc270864d0c86 0xf419c857d044a 0x1dcc1b6875b0d7a) (w 0x1e9409987ab06de 0x5943d040df8f52 0x37e3d280df0f46 0x1e8406f80290f49)))) (q (q (q (w 0x38412140298286 0x9340f3808481bf 0x4ce03f827281c3 0x1ee20a1c24d0815) (w 0x94c2a5410b8216 0x3c0f0415388f2 0x21842ab88b311fa 0x147c33d86790006)) (q (w 0x59600987f50fae 0x5943f881850215 0x4c3d387c90fea 0x5960ae81b48217) (w 0x59420084ab015d 0x42c057c40101aa 0x1f8c3d387c90f26 0xa2c14b877d0eca))) (q (q (w 0x4c3fa8793052a 0x1004093842e81ab 0x22cc150410b812e 0x27a408187f1024f) (w 0x21841d688570fe6 0x19e443b859b105a 0x1b4428f867b0d02 0x35400987ef0fea)) (q (w 0x19ec2cd87f30442 0x35400987f50a3e 0x25cc46487b882cb 0x1d9428f867910c2) (w 0x5943d382910f92 0x1f8c00980d50fea 0x27a400781d682cb 0x2184324894d10ae)))))) (q (q (q (q (q (w 0x19e4341884910ee 0x27bc1c1851f0cf6 0x1b444b985ed0f72 0x1fd43e487650fde) (w 0xa643f181b58026 0x4c3fa81650efa 0x341da416581aa 0x214126830b143e)) (q (w 0x7fe442835483c3 0x11a40f082fd0132 0x10cc1af85691396 0x13343f94099810a) (w 0x19ec064859b0a2e 0xd7c12680850a3e 0xa4414c87a70efa 0x1fd42b4811f0eca))) (q (q (w 0x5943f187c90026 0xca438c40d581aa 0x2dc1fe892f07d6 0xb1c4a989ef02d2) (w 0x81408c818a82cb 0x16dc4d7854b10f6 0x1a0434188770afe 0x1f5c485803d0cf6)) (q (w 0x99c0c183ed07f2 0x35400987f50da2 0x1d941c1895308a2 0x108431d81588233) (w 0x39c061887b022a 0xf434185b701d6 0x1fd41fc87d71216 0x30e22880d50026)))) (q (q (q (w 0x16dc07581510121 0x1fd4485803d0d06 0xe0c06180d50026 0x30c1f483290fae) (w 0x5943b28119014a 0xb1c4f789530706 0x1f5a08ac77d0552 0x4c3fa822b10fa)) (q (w 0x46621981830eca 0x4d40ac816f0b81 0x39c08980eb0406 0x1a0c2bf85b7135e) (w 0x1f5c01e890b0d02 0xe0c08c83f90186 0x35400987f50da2 0x30e0c1876508a2))) (q (q (w 0x16dc0cf884101cd 0x1f5c341803d1412 0x1fd406a83f90a4e 0x8ac3fa40e78026) (w 0x2fc0a340eb8026 0xc941af89e705ba 0x83c07380eb0fae 0x29ac03380810572)) (q (w 0x11405281830186 0x17b413282630eca 0x2fe4db877d022a 0xc24091814108cd) (w 0xcf41bf40c3943e 0x7dc10787f30186 0x1fd406b80d50336 0xc940c180bf0026))))) (q (q (q (w 0x9f2073c2610102 0x2184073817b116e 0x1fd406a85230cf2 0xca448440e78026) (w 0x99415489ef0a9a 0x148c33d887701ce 0x39e00987f501aa 0x1b4426481c900e1)) (q (w 0xeb452d838302e2 0x19ec43b88bf0f72 0x1fd43f780d50a46 0xdec28641158026) (w 0x45404084bb0002 0xca42a5854d0836 0x98c1338a5b0552 0x148c33d887701ce))) (w 0x4c3fa80d5017e 0x1cf 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15704498285),(1,229256563482677),(2,4612231007312640671773),(3,1121522763938373685),(4,136904634491092),(5,13825851550),(6,1067474072463122637),(7,3129391),(8,8634058117330259861685),(9,2040026),(11,7416460412427028340857),(12,130857387352233),(13,153941828894725),(14,8302025742198798557344),(15,4464472393944639283225),(16,23891640325),(17,77379812758010196709998752),(18,10403119255),(19,4612100382032457539620),(20,16711598134),(21,8634116626737590403128),(22,633897239908258390006736224430),(23,1044962120633344158),(24,8560329692229026635929),(25,15503843529),(26,873798943896756375),(27,16711999669),(28,1765621068032753723),(31,213307940339721),(32,1067459227311112352),(34,11275534473),(35,13423018121),(36,1116927346164015145),(37,9150125535399262830622),(38,210563859537993),(39,15772369020),(40,8120655927),(41,208915598319661),(42,1842014031989407748),(43,9298212947831596884025),(44,68726725001276),(45,210030746722351),(46,9445746381770938720409),(47,633900261816965561004265308312),(49,129758010237125),(50,940872212884411088938564042756),(51,13691617436),(52,1013416030373093497),(53,9335065917328211673249),(54,127007083389097),(55,5192853996842175023676933530714271),(56,1747438439814627332),(57,1013430875927879833),(58,76171514123195423445655705),(59,1648378493627318303),(60,222656339492894),(61,1040432131049070728),(62,58487999401409470995428970762462240772),(63,195720317820963),(64,959373385405841557),(65,8744797139563191902377),(66,959378883769442473),(70,1135035760232996921),(71,9445804952206467145897),(72,8302007727800557510816),(73,1769956437951479812),(74,77379812758017345347772592),(75,905329640121639065),(76,68010047306135569387921577),(77,103912238424172),(78,103366241058837),(79,7822234731155253559447),(80,102265185853589),(81,9445804952208480526537),(84,151734483877909),(85,16711630906),(86,70126220861262583056113817),(87,7859218305040524845209),(88,77379554490089513994952863),(92,1013428677709832349),(93,11476992165),(94,8301976191606438830216),(95,557138911994772391740440903805),(97,554659404400850506356599685272),(100,3088623),(101,139101174407332),(102,1139530560612794423),(103,8302007711304795758728),(104,2072825),(105,89620802109591),(106,14630756409),(108,123157383282747),(109,16040911006),(111,54500295131644212956944979063197605911),(112,71032952232058290110374057),(113,4612100382582213353492),(115,4422092716808443427523424609607705),(117,65893209006113582919917588),(118,136904701305001),(119,905329639316308121),(120,959366237707886745),(122,9187532508131102793782),(124,66527366291487),(125,524948843457978860660499693720),(127,8633886943155856310324),(128,8302007727800288903324),(129,129208119910569),(131,1724935286829801513),(132,1770110373874540548),(133,8265100722255575720089),(136,13135135722857952624676),(137,10330451431642890444808),(142,105563922063512),(143,1013427027100213401),(144,74961665948361060144152757),(146,77380550681814691621617840),(147,8458710699116233602738718129750020),(148,130305819582628),(149,27918164071),(150,71335294340409189943607457),(151,66498779238544706291056793),(152,136903493427353),(153,107605835413450544845873187),(155,990910679573143747),(156,228710700400743),(157,16711991508),(159,27985420365),(161,1013416031648293017),(162,1783467236833591300),(163,1013422079297962165),(169,14021128846213328085045),(171,16040009784),(173,112163139592379),(175,16711950528),(181,1062973220608024745),(182,1823999633479925764),(185,224855362748446),(186,213860246470686),(188,1896038535417593891),(190,16913473660),(191,1039907416027241510930628386820),(192,1153051260939133103),(194,1040437629345521833),(195,1013423178809458849),(197,3542193738701974241284),(200,1603450795893104685),(201,127558852468902),(202,1040437628942753955),(205,94569275629730),(206,127558852468899),(208,1139534415615500477),(209,217708537167902),(213,16711852233),(214,23576045938032805247467550),(215,10847144907794660253730),(216,6004321182253668927820097734909960),(217,16912449594),(218,8265123246850781978648),(219,42539778817445652676091773640798077081),(220,8560329700476303515784),(223,68726724984868),(224,71032915225967506482290846),(226,11585118260682169860122),(227,215509513912350),(228,26105626628),(229,574473698879455158262861996185),(231,26642497540),(232,544968543952085028),(233,26374062084),(234,153387106943006),(235,520009945222549892265812205740744759246852),(236,2804125800877313458180),(237,1573051),(241,138554236698682),(243,1058473471284715696),(245,23576857671343687828996100),(246,215509514051643),(247,4058747610963085148168),(248,8302034753246813757597),(249,18740416487074732555010056),(250,309508586679016413513128443908),(252,9445602263834016735392),(253,1035932929870848162),(254,1342130966160039973),(255,8117540287063461896354),(260,68727597785148),(261,6247289200000490015721345511620612),(262,14631264362),(269,122609372487854),(271,927847638929727662),(272,15772368954),(273,58488567355924930475284793490778865668),(275,1720545485716381743),(276,1040444776573755561),(277,55312820688220437656838164),(278,8117540287062857719961),(279,75263897371727973898723464),(280,213862461562910),(281,22971214034791723016847364),(282,12819030086),(285,16040943774),(287,167129056133164),(289,812117682868901088191500763144),(292,7121267470700303794324),(295,77380034150464828573335720),(298,130305551278274),(300,22971841336692315527544836),(303,1040444776372428953),(308,8302025743848065999007),(309,940872212367771638941302087684),(314,208919759659100),(315,1396146123806392345),(316,1396148323769171990),(317,37480722275684917994291204),(322,633893310345870262656795377840),(323,15385147566257502330884),(336,69293758047160185673788709002958569476),(337,12282282054),(339,64079820763150226358992959),(341,139101912703165),(348,130303403532450),(349,9187343342102608511101),(351,9445804952208480411817),(352,9335124481718238183617),(354,1139534413736353945),(356,7121298995898702102685),(360,1013431975439507609),(361,819754098429468729),(362,1135019818925662394),(363,864783497633407033),(370,217728938524702),(377,1135017065582485575),(378,1135009372893577279),(379,1121517267789979801),(381,1116992775226982457),(384,6863008542919232012345),(394,1071980419862765737),(395,100609542119447),(396,9335115474518916300993),(400,178125984563269),(401,208922913775708),(403,9150639002940380889145),(405,112163609419970),(406,3542193738703115223044),(407,3542193738703115165700),(408,116561924391109),(411,6912860233),(413,24025817167),(416,1139534415615500448),(418,1247538881176502276),(419,1153027619761283232),(422,16980484252),(424,12101501004952929599496),(425,1477224113520582664),(426,8117540287062723698850),(427,810731503931039785),(429,77682818958153849293316249),(431,1013424828076974261),(432,123157852536928),(433,1585335794820972573),(434,954863188641259577),(435,106663500767381),(436,633901773380072952511635923135),(437,11437963212683471691831),(442,181424653688901),(448,128656686538949),(451,193520556679237),(452,7379517383580169338937),(456,12550381677),(457,810740300024061992),(459,1039985090027660584918970703876),(462,1153052362061488304),(470,1711436584387567645),(474,1153051261945897136),(476,1040445327000658083),(477,8781713156155115053245),(478,1139541561568665773),(486,873798943896707223),(495,1008921229322191048),(496,113812272791734),(497,8707908164912011411614),(499,23891517517),(505,15906726044),(514,139103322218668),(517,1013416031648350361),(522,105565600006207),(529,544968544019193897),(532,117110136406169),(536,123709085286556),(543,210013902397502),(547,8633760840166997958697),(556,8671014676764122529950),(557,623982232289603014095504850964),(558,1153049062788407472),(561,129208187412646),(563,113262651170966),(578,16711753881),(583,27716411423),(585,16711753921),(593,12483117114),(598,100616455348376),(603,127005875265688),(604,16711999681),(617,9335124487766290473153),(618,138554371817629),(627,25635840023),(628,1013416031782510745),(631,8707908164913152401566),(632,1013431426489000113),(638,1603350194001715241),(639,32439351566361),(641,77379960363497330633670832),(645,1067482319404376277),(660,15906611389),(666,614074481177551579073395228692),(686,9445746381771073093789),(695,563016481123303480),(701,27985281060),(702,7382818889),(703,3481897),(704,3514697),(711,9335043399330544615577),(715,3416427),(717,229260322119787),(722,3252501),(724,1396148323836420121),(731,3514649),(732,100063678734341),(744,1153027620230996128),(747,6862999526923884249145),(748,3219787),(750,99514191913067),(754,1477234009393668104),(755,3449141),(758,117110606307481),(761,3449143),(763,4698128406),(768,3383611),(772,9445746381770938777753),(778,1013416031648293024),(779,3219781),(784,3449161),(785,3481929),(787,208915598680141),(791,68726657818669),(792,3383639),(794,3449175),(796,3449191),(798,195720250826797),(799,8301953673608906055849),(800,6369414459848786694581313083842586),(804,3514721),(805,32439351566358),(807,9335115478366401601705),(808,3449189),(809,3481957),(812,1540287702308937753),(817,1396148323836420134),(819,1711496515489341500),(825,91889283015429224472543240),(830,1116998272919437369),(834,113262516822174),(838,563016481123041336),(843,193524851810396),(851,195720317870121),(854,195721458982985),(856,94909827262544455701856282),(857,1058473471284469929),(867,227056533954630),(869,1035928530884771990),(874,8560099994902725992584),(877,7140240112765594274287931275608086),(883,99517077930132),(889,1396154920906186790),(891,13209264929289131188265),(893,1765455589385273416),(901,119858982486039),(903,105565600006265),(908,13423149193),(920,131405465313438),(929,25637544127),(936,1013424828077023413),(1032,3121509),(1033,206716306628633),(1036,210014103363639),(1039,3383607),(1041,195721459228708),(1043,130304208838818),(1045,1396149973103861785),(1046,3481959),(1047,11363613216609780801565),(1051,1630371791967707210),(1052,8120729636),(1053,837761893560393765),(1055,8670879535237310939287),(1058,991294),(1059,8120680504),(1060,3449209),(1061,1076429036592807996),(1063,25636036639),(1064,495455339551465540),(1066,27649843256),(1067,208915598368813),(1068,210022426263744),(1069,94569275646117),(1072,3383679),(1073,9445651806178898305184),(1074,486421748863377449),(1075,1585320400450560032),(1076,127558852665547),(1079,544968544019193892),(1081,4464364289959383040008),(1083,3416445),(1088,231454580465737),(1089,13209003773841621442598),(1091,9445872482560639410336),(1094,4464440851152175808532),(1095,1711563583618261099),(1096,3416421),(1097,8121073720),(1098,3416373),(1100,1720568578212225056),(1103,1053968768722395188),(1104,1044962120968954014),(1108,2916357),(1109,1013430876733087897),(1110,4612100382582213353508),(1113,25636429903),(1115,3129535),(1116,207265324654665),(1119,106115422920868),(1120,196819964190793),(1121,127558852468905),(1124,25636069431),(1126,1564793),(1129,77379554490089514330497177),(1130,8121057316),(1131,1153027620231151785),(1132,25635856415),(1138,1071984270166646959),(1139,878300893853974677),(1140,1135043461243666541),(1143,7121298999746992791705),(1144,196819762864166),(1145,141304224202806),(1146,1008908583193346100),(1147,9297969753449839927404),(1150,66527366291478),(1151,208915598762044),(1152,8302007716801951203464),(1155,195720318132297),(1158,228705801035831),(1160,1720433888440311863),(1163,11363464596172608708628),(1165,123709890928764),(1168,1071984270166769703),(1169,3440750),(1172,1736828),(1173,3121262),(1178,8121049191),(1181,8781713156156255903913),(1183,9445746381771072995481),(1184,25637543998),(1185,9445809449759787311264),(1188,8560329694428586860680),(1189,70126220865768382243831944),(1190,230905831235613),(1192,107212988154007),(1193,123709890928812),(1194,196823789396038),(1195,9445804952206936907949),(1197,12986944727637813682245),(1198,17181909161),(1199,106115154305177),(1200,860289795624386711),(1201,9298154414233064259749),(1204,127006345191593),(1206,8781695137907845111984),(1208,16711688361),(1209,959372836052836505),(1210,25636462695),(1212,103915929772194),(1213,7527140876318724554900),(1214,1736891),(1215,77379554359468630784475293),(1220,1711436584387518493),(1221,193528073035808),(1222,12986944717192318984224),(1224,9445746397716005101728),(1227,9445602263833278390425),(1228,614086269754247216448298090689),(1231,70124818827633892575674504),(1234,1720503712730660923),(1235,1720475123414687768),(1236,130857387499718),(1239,89464975092337560468619289),(1241,819747501359702073),(1242,188021186420761),(1243,117110941851805),(1245,864790095776915513),(1250,16980115562),(1251,140754200207513),(1252,3407934),(1253,8302025743848334434464),(1255,115464517337252433897005081),(1256,206716306628649),(1259,1008921229187940551),(1267,8781713152306824356016),(1268,25636069407),(1269,66524413362231),(1271,112163139592373),(1272,11363739317399145783337),(1273,129208187412678),(1277,66527701671977),(1278,9335115477816645787817),(1279,66524480446505),(1280,1013427025690697876),(1282,1135006073419169829),(1285,869295345141883030),(1289,27716444215),(1290,1139516821349040297),(1291,1117021365884354671),(1292,9445795942808658911405),(1293,1135035764393869423),(1294,12618824985600273399832),(1295,113262651236535),(1297,1711496514147164252),(1299,15503646889),(1300,1040440376715141278),(1301,855784545655709849),(1307,1040437628137422984),(1309,1135019818724311220),(1325,112163139526820),(1333,7859231815839272689813)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2455997 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155c2a989cf04d5 0x22fc52d87b90706 0x188c33d88770da2 0x148c33c88610d02) (w 0x45600987f501aa 0x1a0c2db81130009 0x8140ec40058a46 0x19ec44886d108f2)) (q (w 0x4c3fa80d50a46 0x26bc1c1821d0306 0x1429186810afe 0xf408a818310e6) (w 0x1fbc3be80e70fae 0x4c3fa80d5017e 0x99405280ea800b 0x4540c1800513de))) (q (q (w 0x1fbc3be80e70fae 0x1605f81b5017e 0x1fd2008c53f0021 0x2fe40f801306d6) (w 0x39e00985210fe9 0xb2c30a819900d5 0x215440f85a880d7 0x1d943dc829101d7)) (q (w 0x4c3fa82c50a76 0x216c25687a6822b 0xb1403581150572 0x1234365406b842e) (w 0x27c1de851b0502 0xb1408a87a706be 0x10141078199032e 0xb2c03585511236)))) (q (q (q (w 0x1fdc06587f70ac2 0x59c00e87e280d7 0x9640c68822803b 0x19c1f983830fe6) (w 0x1a3420d811b003a 0x94436884bb0ade 0x1df4125806b01aa 0x7600987f5049a)) (q (w 0x144424e86f70fe1 0x19ec4488569003a 0x1df440f8681105a 0x2fc14f83dd049a) (w 0x148433c826d002e 0x4c3fa806b01aa 0x4562638092803b 0x60c44682bd0139))) (q (q (w 0x35c4d780c5017e 0x1f8a04ec0130fea 0x1f5c04e8765023e 0x8f4126877d003a) (w 0x148433c86810afe 0x4c3fa806b01aa 0xf6c25d89e6803b 0x27615489ef0a96)) (q (w 0x96208cc203135d 0x1b4423c820707ce 0x152c08d889104a2 0xa7c4f384bb0ade) (w 0x21dc04e840b017e 0x35429086790cf6 0x48e00987f500d6 0x46c12c82070231))))) (q (q (q (q (w 0x21dc2b7854b071a 0x1484340857f0cf6 0x54438580e88233 0x46425d802d03f2) (w 0x2f43be803d003e 0xf141ee87d7008e 0x1d9405f829f0246 0x16dc00e809d0816)) (q (w 0x19ec33c868310ee 0x1fd412886d10a42 0x15a403580d50026 0x3540ab401d84da) (w 0x7400987f500d6 0x1600287e2803b 0xb6035801d0f4e 0x59c21f83f30fe5))) (q (q (w 0x235c30a87f105b2 0x279c28c809d093e 0x2184016824d0192 0x148433d867910ee) (w 0x1fd400e87a706be 0x15a403580d50026 0x23fc1978822803b 0x21dc36887f30646)) (q (w 0x148433d88910d5a 0xb600987f501aa 0x87a035c0031391 0x211c3fa409d85d2) (w 0x1fd205fc2d90026 0x6da034c01300d2 0x10ec2028439059a 0x1d92064c561086a)))) (q (q (q (w 0xa5414b877d00d2 0x1fd400e8793017e 0x35407340698026 0x15440f8834c817f) (w 0xa12073c5690582 0x15a426983190a1e 0x14244bf40e987b6 0x15a407380e9069a)) (q (w 0x11bc181851681cf 0xaac21c83db09a2 0x1df2073c56901ce 0x134428b824d13fe) (w 0x1e4c15482ab07b6 0x15a400987f5003a 0x15442ae834c8233 0x4642b480690582))) (q (q (w 0x1184284830e8247 0x15a408c812301d2 0x1fd2034c06901ce 0x743c9801313a2) (w 0x13f410687b881cf 0x39c33d88910006 0x743c983150efa 0x882073c0690fee)) (q (w 0x1fdc05f867b0006 0x743c9806901d3 0x114407387d7005a 0xb2034c0690fee) (w 0x20b446087f109ca 0x114406a85210d02 0x4c3fa806909ae 0x15a44c88318805b)))))) (q (q (q (q (q (w 0x46621a87e281cf 0xf6c4fe84230ef9 0x4642a883190552 0x1fd42b4801d0f26) (w 0x48e01687f70026 0x1df43b282ef09d1 0xa2c14a82970f4e 0x4c3fa80db0246)) (q (w 0x48e034801d0f26 0x32450f836901cd 0x1df43b284e902d2 0xa2c14a82970f4e) (w 0x743c980130fea 0xbf407340c98ad2 0x287c1e081190aa2 0xb43fb856900d2))) (q (q (w 0xbf408c8550826b 0x50601687f70ad2 0x504073814f05f1 0xb0c0348239026a) (w 0x1fdc2b481190aa2 0x22e44094135805a 0x1e4c09a84e90eca 0x1fd403484d7003a)) (q (w 0x48e09187f10026 0x15a42a882a910dd 0xb43fb80c90fea 0x48c3be818f0026) (w 0x1fdc08c801d0f26 0x55c034402d805a 0x1f5c0b5877d052a 0x1fd400e8793005a)))) (q (q (q (w 0xf04005401d8026 0xc3c2378239029e 0xd34155843b02ce 0x13dc27c856909a2) (w 0x4c44987f4805b 0xb43fb80d509ae 0xd5200ec069003a 0xe3c00f402d826e)) (q (w 0xfc121401f8716 0x743e4403f82ea 0x4c4f587f4803b 0xa82034c22101aa) (w 0x1ee442b89e9075a 0x46601a84668193 0x48e26282b10d19 0x115416c8151110d))) (q (q (w 0x12ec2a8841b0aae 0x32c0c188d50abe 0x19e443087ef0596 0x7428f86830c92) (w 0x1fda065c0130fea 0x224443b80cb111e 0x4c3fa851f0cf6 0x1b4400880c8826b)) (q (w 0x1a04416867b10ee 0x1fc400e87ef1166 0x1fdc05f867910c2 0x40c00240118196) (w 0x32c3fb81350fe6 0x1a43d340058022 0x1fcc06587f7000a 0x4f436d4005826a))))) (q (q (q (q (w 0x24c46c862d0aae 0x189c02980118542 0x218432489891166 0x19e43418877105a) (w 0x1b4405f867b0d02 0x1fd400287930fde 0x1fd2034c013003a 0x13a05fc013126a)) (q (w 0x13e05f87f300d2 0x332034c0d90f71 0x1fd400287930516 0x8cc22b40bf8026) (w 0x2fe05f87a68193 0x7429d8a2700d1 0x2fc02787f1000a 0x2184032855280d3))) (q (q (w 0x19633d867910ee 0x3a203bc0770aa5 0x2fe002879300d2 0x1e9c0c284fd0ef9) (w 0x21844488065109e 0x1fcc00187b90cf2 0x143c980bf0da2 0x13c3f885230cf6)) (q (w 0x1a43fb87f501aa 0x1f2400e87ef0026 0x4e0c481ce800b 0x1bea00ec3870641) (w 0x2ac3e0404f8126 0x1a62a0800480cb 0x3205fc39507e1 0x1a7c1cb400d8746)))) (q (q (q (w 0x33629e80048197 0x1a7206ac5390009 0xd6c17b40e98006 0x25541514135938e) (w 0x1f1432c83390052 0x1f1a09bc7cd0ebe 0x18e409b41418356 0xdc42c869f0c6a)) (q (w 0x1d209bc141019a 0x8bc2018719026a 0x12143e3813702be 0x1a415d4075826e) (w 0x1c3c6413580ea 0x1e068817d00ea 0x3b4068813502f9 0x1d40af80d9000e))) (q (q (w 0x25c4003c0690156 0x1a432580aa80eb 0x1de43b080c5051a 0x4c40d5802900ea) (w 0x33407a4029800e 0x5f4003802904da 0x1429e87dc8053 0x3b625c800680eb)) (q (w 0x1a014c0d10051 0xa601487d50926 0x95429e84d511cd 0xd241f683e900c6) (w 0x15944e385390052 0x18e0028009000e 0x1a405583fb01b1 0x1c002800912e2))))))) (q (q (q (q (q (q (w 0x18c21280d8826b 0x25c403480ab026a 0x2600380050012 0x159400481350a55) (w 0x4ea004c0ed000e 0x3d2031c009006e 0x5f400380630a7a 0x155a068c00501a2)) (q (w 0x34416d8339020e 0x3b601480690156 0x1d5c19c80c50bed 0x4c42b2895d01da) (w 0x2ac06882db000e 0xa6031802900d2 0x1e04076c28d09fd 0x257403480ab0ed2))) (q (q (w 0x2401b81310aca 0xa40688063000e 0x2629f8064800f 0x200a014c007095d) (w 0x1c3b64037800e 0x2ae003879a80c7 0x1042068c0070fd5 0x1c20940f5800e)) (q (w 0x4c600387de820f 0x15aa09ac0071015 0x1c3d74137800e 0x50600388068277) (w 0x1f420abc007081d 0x1c3704159800e 0x59600387fc82bf 0x10320b3c0070f09)))) (q (q (q (w 0x1c024416f800e 0x5c600386b08093 0x4820bec0071331 0x1c4744121800e) (w 0x6360038534830b 0x12a02fc00700bd 0x1c17d404b800e 0x6ae003867c8333)) (q (w 0x285a0dac007064d 0x3a44644007800e 0x137c27081d481d3 0x19e431886c7143a) (w 0x27120dbc51f0672 0x19e443081d592ea 0x289c3e641d98a3e 0x7664dd81ab03b2))) (q (q (w 0xb64178806b0f65 0x78620c800480d7 0x19ec00181db0f65 0x1f4a0edc78d0a3e) (w 0x19e443081db03aa 0x1ac3e941d58a3e 0x6406d8a2b03b2 0x1f340de82970ebe)) (q (w 0x6ac4dd878d03aa 0x6606d801880d7 0x1920dec39302cd 0xd9406841d58602) (w 0x76e1c4813083b3 0x57a0f8c5d700c9 0x13ac05141f78b72 0x6e624e81b88147))))) (q (q (q (q (w 0x2b2100ca1f04bd 0xfe408040ad894a 0x80e47b81348203 0xc2106c45b0269) (w 0xac40fa4031893a 0x87625580e083eb 0x42210fc62704d5 0xddc00241098042)) (q (w 0x89621280048443 0x12117c4270009 0x1124002423d8856 0x95622580048487) (w 0x1212fc3790009 0x10b40024105820a 0x161be800484c3 0x1dba0c9c49d0325))) (q (q (w 0x94414b81f10006 0x9ae49f82d284cf 0x9ce16984e90331 0xdc003804d12e9) (w 0x3540c2404d8282 0xa161498062830b 0x5e214fc55f057d 0x5e60f48189034e)) (q (w 0x9da0d3c2310aa9 0xa2403141e9834a 0xf54121846e84ef 0xa860b080da8513) (w 0x8f6117823d00cd 0x6f2151c06900c9 0x265a14ac251052a 0x193c268834d0556)))) (q (q (q (w 0x36a152c55f049a 0xc4c04781fb02ba 0x7940bd88f3142a 0x3bc021824d0956) (w 0xf4c1f181ca83f7 0xaee255824d0116 0x19ec29f80030f3d 0x1ec446a851f0002)) (q (w 0x12ac0f281830276 0x7ee0fd8043049a 0x8dc0e584eb0159 0x8de07784ab049a) (w 0x1e244bc882703f5 0x10c12681e502f6 0x4ec16984ab01de 0x144a077c1ab0332))) (q (q (w 0xd0429487b11096 0x7620bdc2a90836 0x2c0a7817b11a6 0x9cc126802305b2) (w 0x4ec16981990356 0x6d2011c1ab0ad2 0xbfc3d881c10412 0x22c154813b0ac2)) (q (w 0x6ac0cc8241010e 0x21c04588a082f7 0x21c0bd826a810f 0x9040dd81df12f2) (w 0x4ec0cc81ab0046 0x6d40f3815a8047 0x1ec400182090f3e 0xaa409d87890abe)))))) (q (q (q (q (q (w 0x147c33d81ab060a 0x25041ce40878276 0x22e0cc81ab049a 0xaac25d854b0f61) (w 0x21dc430808b0a06 0x4ec28f867b0cf2 0x6ac12682a901de 0x21c2e882d90332)) (q (w 0x8e0cc81ab0046 0xafc1ce834d0249 0xc1c17e830301b6 0x6ac011815d02c6) (w 0x8e09d82d30332 0x21e00180690f3d 0x4ec3c4851f0cf6 0xce40f7408b8f62))) (q (q (w 0xe7436a84d70076 0xa9415582cd078a 0x664126808b11e6 0x76c09d82d30356) (w 0x8e01187ab01de 0x1eac29b89750369 0x4ec28f867910c2 0x86c073408b8116)) (q (w 0x6841ed83e10302 0xaac16782c3069a 0x127c04540e78ad2 0x1e7a011c1990046) (w 0x1ec400183230a7e 0x21dc3c483130abe 0x664126851f0cf6 0x1a5c09d80230356)))) (q (q (q (w 0x147c34186490836 0x664126840b0f52 0x4ec16980230356 0x163c04387b08117) (w 0x147c33d87890116 0x8c0d58199049a 0x4ba011c13b05a6 0x152406881050836)) (q (w 0xaa4157887700ca 0x21e2ab80590d3a 0xb6c184815b00c9 0xb3c4cb408b85b2) (w 0x18405a8a0081df 0x91c10c860880c3 0x224443b8152820b 0x186c190847c824b))) (q (q (w 0x189c4c4805504a6 0x224443b80530a96 0xb4c13b80aa825f 0x85c0f241538046) (w 0x5ee02184ab0daa 0x9341a6855f01dd 0x1464324898a81df 0x155c24f80db0d46)) (q (w 0xb641f98165009a 0xc2c4cb815102ba 0x9340bd81310626 0x6060d5819902a6) (w 0x17441fb81511319 0x19242ab82d904de 0x1a2c34a863510c2 0x604154854b0d22))))) (q (q (q (q (w 0x3bc09a81310976 0x8c126817b02ca 0x6060d5819902a6 0x256c31e841f03ad) (w 0x218432483f7036a 0xb8c26686510c6a 0x1a2c34a826f05c2 0x152c02c808b0d22)) (q (w 0x12ec06b82a9060e 0xc7c077813502be 0x9340bd81650262 0x6640a980230156) (w 0x1a720c0c1810356 0x10416c8557024a 0x12ec1a5845702a2 0x219c0bc81748343))) (q (q (w 0xfcc11981cf036a 0x21c063814500e2 0x17dc15a82b70d3e 0x10416c80590aae) (w 0xc7c0af84bb01ae 0x59401181810342 0x9340bd8131026a 0x54c0cc80ef0156)) (q (w 0x4c23c40418356 0x18bc3288013828a 0xd8c1f981b50196 0x12ec020815102c6) (w 0xc7c077813502be 0x9340bd81650262 0x6640a980230156 0xcd41fb40418356)))) (q (q (q (w 0x3c049826f038e 0x123c02989890aae 0x190c31a887710c2 0x57c02086470c8a) (w 0x4c418f80ef026a 0x2ac126817b02ca 0x6ac0cc81530046 0x14a411680668083)) (q (w 0x102c1fe81050122 0x344020856902d2 0x54c0d5824d063a 0x18403340418332) (w 0x7640b483fd0122 0x6640a98569020a 0xd440e340618356 0x74c01d82e105c6))) (q (q (w 0x94c0c481e500b2 0x1944310847d0306 0x57c02680cb093e 0x75a026c1650262) (w 0x26242aa82e105c6 0x1a4c0bf80530c4e 0x194c32888610c92 0x6d423b864d0caa)) (q (w 0x57c25d80d70046 0x59402081350156 0x6640a980ef00c2 0xabc00440418356) (w 0xfcc0b1808b00b2 0x12ec0118041099a 0x3bc09a80ab049a 0x1060d5819902a6)))))))) (q (q (q (q (q (q (q (w 0x962030c0b507e1 0x6d441182071192 0x11dc18e806107e6 0x189c20d841f03b2) (w 0x21dc43085490a96 0x147c33d86791122 0x3bc3ce86b90976 0x8c14581ab02a6)) (q (w 0x102a030c0410332 0x1e7403087950136 0x93407780410516 0x8c0cc81ab0976) (w 0x8dc047404182a6 0x146028802280c3 0x21e05680890575 0x144044c0690f15))) (q (q (w 0x2432028c0230516 0xbac477408b8006 0x189c40886ac811f 0x28ec144809c8137) (w 0x122a04ec569045e 0x1a743a140ad84e2 0x2740ad80650006 0x13a407381350156)) (q (w 0x6640a9814302d2 0xfda077c0510356 0xdc19c848904e2 0x15a401180ef057e) (w 0x18cc020816b0262 0x56c03280030cb6 0x39c09a80ab013a 0x54c0a1816909d2)))) (q (q (q (w 0x27602881ab0332 0x322073c0cd0309 0x1a8c15a82b70c92 0x9bc063855700b2) (w 0x73c42782e4818f 0x11e409281890d3a 0xc7c06383f7066a 0x4c431a8651009a)) (q (w 0xf140b2815f0196 0x127c14f8515026a 0x1360c2824d0156 0x18d431c80ad07ed) (w 0x1c056c3391246 0x3340da804d006e 0x35c01181990356 0x4c404e804102a6))) (q (q (w 0x2b4011404d80a2 0x14402684d70262 0x53c0a481e0818f 0x146c28185d10736) (w 0x23a064c15d049a 0x22c2a580650552 0xdcc064855f026a 0x1a7443b8597096a)) (q (w 0xdc24f80db0aa6 0x8c0da8185018e 0x934055804102a6 0x14404e81990356) (w 0xda047c04d09ae 0x135c04784e5015a 0x1440118131009a 0x115c0a8899e809b))))) (q (q (q (q (w 0x1a8c032864902b6 0x1a047c5530116 0xf6409a808f019a 0x18428a855f078a) (w 0x21c25582370396 0x54c011804d0086 0x6ac12680ab0082 0x14404e81650332)) (q (w 0x77c25580468047 0x4b4189404183ba 0x8f44f7824b099e 0x13c449f4043845e) (w 0xff4048404d80e6 0x230401b405182d2 0x97c0404061800e 0xfc418e8476810f))) (q (q (w 0x24620a8846811f 0x2a04ec1891071 0x7dc35c40ad84aa 0x32626086a6818f) (w 0x6f2006c00d0109 0xfe41b840cb86ae 0x584177831081df 0x1eb44f587be820b)) (q (w 0x51626d8892825b 0xc7c15683450151 0x32423d825704b6 0x5260c78891112a) (w 0x9fa03dc24d00f5 0xcfc0e18459006a 0x26a423188e5143e 0xd6272849d0066)))) (q (q (q (w 0x15a412681050031 0x54606a87d28033 0x59a0a9c97d0f6d 0xc8404e415b8032) (w 0x154038861b0392 0x19ec001815280ab 0x3543c887ed0a3e 0x334000409d81a2)) (q (w 0x57606a879d02a7 0x25b40bcc2450015 0x9a402280db0372 0x5ee24e83f900e6) (w 0x11e41f382070315 0x33c005417f8236 0x5a41fe83470512 0x5fc2a541818ad2))) (q (q (w 0x11440ae856f031f 0x21dc44886b90f3a 0x66606a85210cf6 0x6640d0c06911e9) (w 0x5fa0d5ca270333 0x15bc44886b908a2 0x148433d88770a96 0x6ba0dac0d50f3a)) (q (w 0xb6c33182270266 0x224404982590b8e 0x19e440f88610cf6 0x215c04441338a42) (w 0x6d43ca841d0266 0x5742a4854b0236 0x1204290867b10ee 0x3543c486b90f3a)))))) (q (q (q (q (q (w 0x2260cc81ab039a 0x3be24e83dd01dd 0x1f8401e81490415 0x19cc18e803b01de) (w 0x9ec0b685e108f6 0xee06a88951122 0x5ec1ee8a1912a5 0x2402077c569093a)) (q (w 0x294053876f07fa 0x139449d413381aa 0x52624f84bb0002 0x1dbc48b803d0225) (w 0x35411281810266 0x74408b825a8227 0x44e06a81130f62 0x26bc102801f0075))) (q (q (w 0xaa40fc87c2803f 0x9540e888c90016 0x60446982890f62 0x3542b4822502d2) (w 0x1dbc00f857a8077 0x28143f081130076 0x8940bd87190f0e 0x19e443086810afe)) (q (w 0x225445486830b6e 0x354290867b1122 0x19ec1438074803f 0x241c196403b8a42) (w 0x22a4228803b0d1a 0x19ec43b80531122 0x7c0a985490a42 0x5ec290867b10ee)))) (q (q (q (w 0x7e044809d044a 0x46c02988910025 0x19ec43b854b0a92 0x3640d940138a46) (w 0x1a441d403b81aa 0x22401d815311aa 0x63a00fc01f01b2 0x19ec44888770042)) (q (w 0xee22885210ade 0x289c3d889eb0365 0x5fa03ac01f01aa 0x15244488a27018e) (w 0x19ec43b81530a96 0x189c00941138a46 0x19ec43b81530226 0x1d45138523018e))) (q (q (w 0x1f4c00fc01f0112 0xe041f4407581aa 0x4740f080cd10d2 0x1eca063c22508d6) (w 0x224291867b0006 0x7e00f807500d2 0x1ba03ac2ad13fd 0x84c28c80db02c2)) (q (w 0x5ec07789530432 0x1be1fc849d07ba 0x22606a8a1b1125 0x1b9403a89f104f5) (w 0xe3c3ce81e301aa 0x12c43c38a0508f6 0x224444a808901aa 0x7c29082030cf6))))) (q (q (q (q (w 0x92c1da407581aa 0x1344a98a1f099e 0x224a089c2d100e6 0x1e0a08bc01f113e) (w 0x27ec33d86b5050e 0x114408b80010a42 0x7b42ab407580ea 0xf540bc411783a6)) (q (w 0x15a411d85110a26 0x1d60668074823b 0xfe418a82690475 0x57631889b48267) (w 0x11ec1c781910995 0x5740d6818900fe 0x3e40b9803f0cd2 0x4cc44182f30fc2))) (q (q (w 0x22440e68451044a 0x16c311867b112a 0x2184340882d1166 0x12c440285210cf2) (w 0x2740a8808901aa 0x35400f879d00ea 0xfc000803a807f 0x81c23c403b819a)) (q (w 0x202201fc4c90a96 0x19e44308975019a 0x7c40280d50a42 0x151c111407581aa) (w 0x154009882300ee 0x3c34186491122 0x5b4338867910c2 0x1c40e4818904ae)))) (q (q (q (w 0x253443b80530c4e 0x148c33d88951092 0xec3cb86d90ff2 0x227a009c075003e) (w 0x27a4449878b0a7e 0x2184340882d024e 0x224443b803f0cf2 0x1e2a02ac5210cf6)) (q (w 0x1541d6841f04ea 0x2244454887700ea 0x4c00f85210cf6 0x4200fc03b0f2a) (w 0x224443b803f129a 0x46459813f0f2a 0xc14383610f75 0x13a02ac5210cf6))) (q (q (w 0x1a0c324845711fa 0x49c46c8557027a 0x4fc45980551312 0x2184340882d0076) (w 0x21dc01f88a90cf2 0x7c290867b1122 0x4ca009c0750026 0x38a00fc16b0a16)) (q (w 0xee157841f014e 0x422027c4c90229 0x13c2a586910ca2 0x194157815f0076) (w 0xee06a81350156 0x22b4300810d0c81 0x262420f868b01c6 0x15615784c9009e))))))) (q (q (q (q (q (q (w 0x18040e2810d0151 0x6340df868b03fa 0x176c01d80550a96 0x68c03c81c70b4a) (w 0x1a74459805b13d2 0x19400182af0cb6 0x354055813502be 0x27a40c481ac8077)) (q (w 0x6fc45988f100b6 0x22c432865b0d3a 0x1f0a02ac003055e 0x3543c3407581aa) (w 0x1e606a87e080ef 0x1dba03fc0d51009 0x3543ce408981aa 0x2a606a81348117))) (q (q (w 0x4da071c0d50f61 0x354404410981aa 0x45606a84d4821b 0xbd2099c0d505a9) (w 0x354106413581aa 0x4f606a8962826f 0x23202bc0d500ad 0x354133408d81aa)) (q (w 0x12f426c805481ab 0x2ac05480650076 0x4ea01dc03700d2 0x2a407480d9144e) (w 0xec02ac2a30156 0x24a01dc01302ca 0x14e02986271312 0x27220aec01302b1)))) (q (q (q (w 0x59c00480030092 0x5dc16f804a82e7 0x178c30081c502e2 0x57c0c5882f021e) (w 0x2a40558065055e 0x9c23a834e8097 0x12244f383c50096 0x4c4460833909ae)) (q (w 0x12ec228824d02d6 0xcec30f84c70992 0xc32d869d00b6 0x2ac01d806900ca) (w 0x155a013c0130152 0x1a7401381670092 0x2ac03480650006 0x4c01b80130152))) (q (q (w 0xcec0c48116804f 0xabc32d869d037e 0x24054815f0006 0x4c0558037004e) (w 0x2a40a48172804f 0x4ec024815a8097 0x2a415780e900b2 0x12c00480498156)) (q (w 0x4c01d80ab004e 0x5044ba80368013 0x9c02482a2804f 0x504143869d030a) (w 0x2ac0af84510152 0x26004803b0026 0xc2c08280d312f1 0x287c49f80410506))))) (q (q (q (q (w 0x1444314013849a 0x572013c2e702d2 0x1cc400940098012 0x1fc4ba810c8027) (w 0xa2450f83108077 0x27a409340498ad2 0x6da025c877075a 0x1a43da80e981f2)) (q (w 0x1a43de410d84da 0x147c33d8003021a 0x1fc0748078821b 0x1e614b826d021a) (w 0x19ec092839101a9 0x1e405780890a3e 0xa5c0358023013a 0x4203cc009052a))) (q (q (w 0x212441688610c92 0x19ec34086790d06 0x1e5c04586b90a3e 0x494095401180f2) (w 0x19429f808d0282 0x2401180af01b2 0x56404e80ab0152 0x218427383f680ff)) (q (w 0x14c348868b0c6a 0x14e2fc85fb02ea 0xa6c0e680d90545 0x14c004802304da) (w 0xce419b857d09c2 0x57c054807f0262 0x440b280370156 0x29c027405381ae)))) (q (q (q (w 0x74c0c4847d04ba 0x1a4400e86510bce 0x22cc0f6821f0c2e 0xabc322869d0aae) (w 0x4bc34e401d8006 0x14fc0a0818512ea 0x57c054801d00ca 0x122418b8556803b)) (q (w 0x18cc32d869d07ee 0x13c00182a2809f 0x2a4011801d0672 0x18c0558009006e) (w 0x46008816500a6 0x250c239852913cd 0x287c1ea809d07fa 0x8c274805d02d2))) (q (q (w 0x762b4824d0012 0x3fa027c5690225 0x1cc027841b113e 0x8c13680e90f1e) (w 0x2400880d70116 0x1ac03c809d0f2e 0x37c47e40538012 0x7c3c7833901f2)) (q (w 0x114400489750f32 0x20b4430805b0676 0x147c34086790c46 0x1e43ac8797013a) (w 0x44029806b0196 0x1c2ac401f8012 0x15a4026804f05b2 0x47405a83f2809b)))))) (q (q (q (q (q (w 0xa403080cf01fa 0x1a7402681310e32 0x9c03280030cb6 0x24011809d07fa) (w 0x15a400f80ab0152 0x5640088169003a 0x414009401d803e 0x242b48023049a)) (q (w 0x4c11280948027 0x93418a83f90956 0x5642b4829302ce 0x274055800900c6) (w 0x1a400181f08027 0x4c406680610cb6 0x2400e80a90026 0xe008801f0156))) (q (q (w 0x8c51382950341 0xa008c0090006 0x102a008c01100aa 0x92c4ab84730a52) (w 0x36c005806707aa 0x1c6407e80cf016a 0xd1c03783fd00a2 0x642b48169013a)) (q (w 0x2401180030022 0xd5c14280aa8027 0x8c00c81bd0026 0xe00880030012) (w 0xc0ac800900d6 0x12a004c2510007 0x166c40087fb007e 0x33400188771122)))) (q (q (q (w 0x128a008c8911152 0x4600887bd12ea 0xfc2b7832d0a95 0x148433d889110ee) (w 0x8ec28b401382a6 0x41400cc4bb0002 0x76001835f0ad2 0x2f402180b10031)) (q (w 0xc2b48001049a 0x19ec2cd84a2803f 0x4a011c0030a42 0x19e4430804b027e) (w 0x224401f8681105a 0x8c290867b10ee 0x148433d88911152 0x166c06688008027))) (q (q (w 0x4c00185210cf6 0xc1fc802c8027 0x2184066803a8047 0x4c29080278cf2) (w 0xa64f580e28027 0xfc2016c25f03c1 0x1eb201dc3a5010e 0x155440c81eb0246)) (q (w 0x2401f82588087 0xc2cd87be807f 0x17b410a8a008097 0x13600180b70852) (w 0x1daa027c0f10005 0x33444980710462 0x27a442b8627075a 0x19ec43b875d0ece))))) (q (q (q (q (w 0x16dc00d867910c2 0x30a028c5230d06 0x98c019819b041e 0xc424e819d1186) (w 0x13941dd40538006 0x1a341ec84bb0002 0x127402982a913de 0x248437940558006)) (q (w 0x154c4da84d70666 0x1dca02dc75d0f3e 0x8fc10e80dd0362 0x171c2ef812d07ee) (w 0x24c26d88990762 0x189c1d6800f00fa 0x12043d488570aa6 0x15fc33d88770692))) (q (q (w 0x16c4d386490d02 0x19e4430881f0c62 0x1a0c2db801b093a 0x4c02a80170a46) (w 0x16c4d380eb0006 0x19e4430881f0c62 0x127402a80170a46 0x3ea02ac0030026)) (q (w 0x67446180450372 0xc0188157093a 0x269c07587a480bb 0x218440f863100b6) (w 0x17400b85230cf2 0xc009849d00aa 0x2dc0ce86e680ab 0xfba02dc0030216)))) (q (q (q (w 0x93c040835d06b2 0x27cc47281c3067e 0x1274272810308c6 0x136c03e405d8006) (w 0x1f2c2a9841d001e 0x1f3c08d87b30562 0x17451180010a96 0x192402d80510036)) (q (w 0x1a0c43b88610b6e 0xd24291867b0cf2 0x1540848013093a 0x15404880550f8e) (w 0x119c15c80a2801f 0x674018809f04c6 0x1a341548003093a 0x1b403780350002))) (q (q (w 0x6e00780130ad2 0xc037808302d5 0xc541508614806b 0x58412a805e80a3) (w 0xe844a540558ad2 0x91412580670016 0x36c277896d022a 0x1440228055093a)) (q (w 0xc8c346841b0552 0x19ec43b80cd0002 0x5c2b480350a46 0xc009800f0036) (w 0x95410883e28037 0x31c19482630252 0x22ac1f48101032e 0xfe411280b90046))))))))) (q (q (q (q (q (q (q (w 0x6c00183dd093a 0x6c3e38013001e 0xf3c13083a4801f 0x8a404282210652) (w 0x127c070401b8006 0x275c4f940558006 0x93449d81e70a2a 0x1efa02dc4e5093e)) (q (w 0x198c088405d9046 0x224440f80cd00ba 0x60c291867b0cf2 0x1ec51b81e5033e) (w 0x11c009849f049a 0xf9c01f405d801e 0x84191854b0236 0x8ac3c1403f8002))) (q (q (w 0x29441187dd0ed6 0xc13182650306 0x1c4118804280bf 0x46c1f389e9028a) (w 0x19e4430867b1122 0x21844d282b10a42 0x19ec44880210cf2 0x10e06680010a42)) (q (w 0x152c15485ed00b9 0x4290867b10ee 0x17a02ec003019a 0xa02fc0030bda) (w 0x10c2b740678bda 0xaa402f80cd0002 0x224443b868d007e 0x33400085250cf6)))) (q (q (q (w 0x69a021c05d001e 0x5144f4807103ea 0x19e443087e907ce 0xac415988910042) (w 0x148433d88770a96 0x2cc218405d8002 0x52c12a80f302fa 0x92c144830d0016)) (q (w 0x15a42058169048a 0x174015405f8006 0x224443b803f0026 0x10c06685210cf6) (w 0xc7422881208057 0xc20d847702fe 0x224443b83230042 0x3c291868d0cf6))) (q (q (w 0xac3e380cd0002 0x860428002801f 0x1b9c4f789490101 0x6c02984b7008a) (w 0xa4001849d0062 0x6c0b580ee8037 0x6e00780750026 0xbc01989490231)) (q (w 0x14c25b804513de 0xa6001849d0062 0x4c01488c901c5 0x148433c886100ea) (w 0x15a401a402b801e 0x6c041802b005f 0x4da00dc0030026 0x30402786e7014a))))) (q (q (q (q (w 0x25a413e827f0386 0xae00182d9026a 0x3c009801b108e 0x3c0a8800f1252) (w 0x19e44308010801f 0x147c33d8681105a 0x1e9414887628023 0x6e495854a8027)) (q (w 0x22dc46b40338552 0x21dc430854b0552 0x15a428f867b0cf2 0x76008824d003a) (w 0x5f412a801900b1 0xaa44f7822f07b6 0x47c274814305b2 0x9340088569002e))) (q (q (w 0x6201ac003003a 0x11c05e801f04aa 0x9342b484bb02d6 0x340b540198006) (w 0x11e2006c00307f2 0xf8434280410306 0xaa430a88d702c2 0x19ec44888770a96)) (q (w 0x7412685690a3e 0x6600880350032 0x18541f08239030d 0x7600189ef0c7e) (w 0x102a00fc2430159 0x8bc11e89ef0496 0x5a41a3801f08de 0xd6001835f0ad2)))) (q (q (q (w 0xfa41f6832914d5 0xc11283f90046 0x15c0c783228047 0x22a401a8451019a) (w 0x19ec4488877001e 0xd600c80110a3e 0x8f402f875102f9 0x47c122824b003e)) (q (w 0x2334188403f8006 0x5c0b48719007e 0x15a400780351366 0x4600180190022) (w 0x147a00cc1351089 0x782008c011004e 0x944a88367017e 0x284124402781a6))) (q (q (w 0x282c005822103c2 0x414024845f004e 0x10cc04c824d0ad2 0x1f3a005c003010a) (w 0x147c33d859b019a 0x440a880110006 0x33422387828023 0xc28f867b0b36)) (q (w 0x1dc14c8088804f 0x20fc046854a806b 0xee433d828110ee 0xaa405d851f0386) (w 0x2dc2f684290dce 0x289c4db820112be 0x9e51380270006 0xd4018802b1089)))))) (q (q (q (q (q (w 0x44513800f004e 0x12c0fa8666804f 0xc6c19880cd0706 0xd0c43b83a7000a) (w 0x9f413f81c3079a 0x1b34422820105b2 0x44018851f0cf6 0xa9c001402b804e)) (q (w 0x147c33c88610aae 0x44513802b096e 0x9e0138929004e 0x70c0c9832b0241) (w 0x1b9c099813d002a 0x1f1c05b85ed0852 0x9c0088a2705ae 0x1f1a00ac003001e))) (q (q (w 0x289c00a82d7009a 0x5600780270022 0x222013c1950005 0x38a015c0e30522) (w 0xea018c077051e 0xc1ec832904c2 0xc0138083010a 0x3c00a8012806b)) (q (w 0x4400a8017006a 0xe6409040178006 0xb2201dc0030736 0x25ec1ef816307c2) (w 0xee00180b70076 0x400180330bd9 0x15401d851509ae 0x64126849f0106)))) (q (q (q (w 0xc00a8011002e 0x3dc35989608003 0xfcc05981630592 0xc126849f00b6) (w 0x642ee87e88067 0x40b780330006 0x60088017002a 0xc010826103fd)) (q (w 0x408380130033 0x3c0138015002e 0x53c0be40018022 0xf6c1ce845d01b6) (w 0x47c274814313de 0x15a4126849f012e 0x135c00d40138006 0x52402883150552))) (q (q (w 0x58407a89ca802f 0x36c00e80830746 0x11c05e85190a36 0x15a4009802b002e) (w 0x3c24f824d0002 0x600180150022 0x152c008c2a900cd 0x19ec43b80cd011a)) (q (w 0x1e92009c00f0a3e 0x4c28f86791426 0x3c4d9803103aa 0x543878001002a) (w 0xb1c001400180d2 0x26004829c801f 0xa009c0b70005 0x25cc00140158dce))))) (q (q (q (q (w 0x6e2cd8002802f 0xa010c0830005 0x204001402b8852 0xce0a380028063) (w 0xa01dc11f0005 0x4054400386be 0x106000815e807f 0x504003801b0271)) (q (w 0x401f8037019a 0x9e406280088087 0x7242ff81a90cc6 0x215c1d6807102da) (w 0x1a742f988770c4e 0xdc0e688c90d3e 0x10c09d806502ca 0x2601f80410002))) (q (q (w 0x18e413c83f50911 0x694464869f0be6 0x19401b800902ce 0x1a400080430276) (w 0x176435080388013 0x160441b835306ea 0x196c330882d0b2e 0x614003806110a2)) (q (w 0x4c401e80cd0282 0xdc005802302ce 0xfc032803b00c6 0x340b3400b8002) (w 0x17cc44081e90262 0x50400389110d3e 0x194005813b019a 0x2401d8063006e)))) (q (q (q (w 0x406880690002 0x8d2003c00102b2 0x28a413e82810666 0x544af800f10b6) (w 0x1c033802b144e 0x407340098026 0x2c00880588017 0x4ec00b806505b6)) (q (w 0x564000803f0012 0x41c00c40098002 0x5640038027006a 0x7aa006c0010012) (w 0x194407280c902aa 0x87c13f86910182 0x1a742f2855705b2 0x6c04d85b30c3e))) (q (q (w 0xfc020803d0282 0x29409880cd0002 0x1c25b80150052 0x594032800900c6) (w 0x3e000800d02ce 0x18c00780ed0275 0x340b380650012 0x3600081590002)) (q (w 0x24ec28d83db0039 0x93451380210ad2 0x340ac8007093e 0x534016400f8002) (w 0x9fc019802512a2 0xd0c00283c28023 0xbb450f801f09d6 0xc00382250022))))))) (q (q (w 0x1c25b80150062 0xe007800d0012 0x8940528891011d 0x20ac0f985f10016) (w 0x4ec16d828d018a 0xbc098803d0006 0x1940048063000e 0x40078167001a)) (q (w 0x344034800102b2 0x2 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h41 h43 h44 h47 h50 h52 h58 h59 h61 h63 h64 h92 h107 h114 h120 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u105 := (R u41 Z2064 41)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u42 := (R u57 (R u43 (R u41 Z2067 41) 43) 57)
  have u45 := (R u57 (R u43 (R u41 Z2076 41) 43) 57)
  have u33 := (R u57 (R u43 (R u41 Z2078 41) 43) 57)
  have u9 := (R u57 (R u43 (R u41 Z2080 41) 43) 57)
  have good : Claims4 f s2455997 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4153,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u6 Z1069 6),Z2264,Z3589⟩,⟨(R u71 Z308 71),(R (R (R Z1372 u89 89) u92 92) u123 123),Z2594,Z3862⟩,⟨(R (R (R Z602 u5 5) u9 9) u45 45),Z1621,(R u120 Z2894 120),(R Z3953 u32 32)⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1901 u69 69),Z3337,Z4042⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u7 Z1120 7),(R (R Z2351 u42 42) u45 45),Z3654⟩,⟨(R u65 Z399 65),(R (R Z1450 u25 25) u61 61),Z2681,Z3884⟩,⟨(R u70 Z667 70),(R (R Z1715 u33 33) u42 42),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3976⟩,⟨Z902,(R u70 Z1950 70),Z3412,(R Z4064 u32 32)⟩⟩,⟨⟨Z163,Z1194,Z2377,Z3756⟩,⟨Z474,Z1510,(R u50 Z2760 50),Z3911⟩,⟨(R u71 Z717 71),Z1778,(R u125 (R u121 Z3150 121) 125),(R Z3997 u45 45)⟩,⟨Z937,(R u71 Z2004 71),Z3472,Z4087⟩⟩,⟨⟨(R u70 Z277 70),Z1312,Z2470,Z3791⟩,⟨Z535,(R u63 Z1552 63),(R u63 Z2824 63),Z3933⟩,⟨Z775,Z1836,Z3306,Z4020⟩,⟨(R Z1001 u92 92),Z2154,Z3550,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4160,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1076 6),Z2268,Z3602⟩,⟨(R u71 Z312 71),Z1378,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3868⟩,⟨(R Z628 u69 69),(R Z1634 u92 92),(R u120 Z2901 120),(R Z3957 u42 42)⟩,⟨(R u50 Z854 50),(R u6 Z1920 6),Z3372,Z4048⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u7 Z1130 7),Z2358,Z3663⟩,⟨(R (R Z443 u9 9) u42 42),Z1481,(R u120 Z2691 120),Z3897⟩,⟨(R u70 Z676 70),Z1730,Z3095,Z3982⟩,⟨Z913,(R u7 Z1962 7),Z3422,Z4069⟩⟩,⟨⟨Z190,(R u120 Z1202 120),Z2410,Z3762⟩,⟨(R Z495 u9 9),Z1519,(R u50 Z2771 50),Z3915⟩,⟨(R u71 Z726 71),Z1799,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4004⟩,⟨Z947,Z2022,Z3501,(R (R Z4093 u32 32) u45 45)⟩⟩,⟨⟨(R u7 Z285 7),(R (R Z1320 u89 89) u122 122),Z2482,Z3817⟩,⟨(R Z552 u44 44),Z1562,(R u120 Z2836 120),Z3941⟩,⟨Z784,Z1847,(R u120 Z3310 120),Z4026⟩,⟨Z1017,(R (R Z2164 u105 105) u122 122),Z3568,(R Z4118 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u70 Z1097 70),(R Z2273 u107 107),Z3613⟩,⟨(R u7 (R u6 Z317 6) 7),Z1385,(R (R Z2641 u113 113) u123 123),Z3876⟩,⟨(R u6 Z644 6),(R Z1638 u92 92),(R u120 Z2906 120),Z3963⟩,⟨(R u50 Z863 50),(R u6 Z1925 6),Z3378,(R Z4052 u42 42)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1148 71),Z2362,Z3716⟩,⟨Z457,Z1490,Z2700,Z3903⟩,⟨Z686,(R Z1745 u114 114),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3986⟩,⟨Z924,(R u7 Z1977 7),Z3432,Z4075⟩⟩,⟨⟨(R u6 Z261 6),Z1269,Z2435,Z3778⟩,⟨Z512,Z1529,(R u120 Z2793 120),(R Z3921 u45 45)⟩,⟨Z739,(R Z1821 u44 44),(R Z3210 u122 122),Z4010⟩,⟨(R Z973 u52 52),(R u120 Z2040 120),Z3512,(R Z4099 u32 32)⟩⟩,⟨⟨(R u7 Z293 7),Z1330,Z2486,Z3824⟩,⟨Z560,Z1572,Z2845,Z3945⟩,⟨Z792,Z1851,Z3319,Z4032⟩,⟨Z1043,(R (R Z2168 u105 105) u122 122),Z3574,(R Z4134 u45 45)⟩⟩⟩,⟨⟨⟨Z35,(R u70 Z1103 70),(R Z2324 u105 105),Z3635⟩,⟨(R u71 (R u70 Z343 70) 71),Z1395,(R (R Z2646 u113 113) u123 123),Z3880⟩,⟨(R u6 Z651 6),(R u65 Z1679 65),(R u120 Z2910 120),Z3970⟩,⟨Z882,(R u70 Z1944 70),Z3385,Z4058⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1156 71),Z2369,Z3722⟩,⟨Z466,(R Z1502 u32 32),(R Z2749 u113 113),Z3907⟩,⟨(R u7 Z697 7),(R u43 Z1754 43),(R u125 (R u121 Z3137 121) 125),Z3991⟩,⟨Z929,(R u71 Z1997 71),Z3441,(R Z4081 u45 45)⟩⟩,⟨⟨(R u70 Z272 70),(R (R Z1292 u25 25) u58 58),(R (R Z2461 u44 44) u64 64),Z3784⟩,⟨Z529,Z1534,(R u63 Z2817 63),Z3927⟩,⟨(R Z763 u32 32),Z1826,(R u63 (R (R (R Z3237 u47 47) u59 59) u61 61) 63),Z4016⟩,⟨(R Z977 u52 52),(R u120 Z2049 120),Z3519,Z4105⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z1348 u25 25) u59 59),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3858⟩,⟨(R Z577 u92 92),(R Z1586 u127 127),(R u120 Z2889 120),Z3949⟩,⟨(R (R Z814 u25 25) u49 49),Z1883,Z3328,Z4036⟩,⟨(R Z1056 u69 69),Z2260,Z3581,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u9 9) u33 33),Z4155,(R (R (R (R u1 Z18 1) u5 5) u9 9) u33 33),(R (R (R (R u1 Z18 1) u5 5) u9 9) u33 33)⟩,(R u6 Z1071 6),Z2265,Z3591⟩,⟨(R u71 Z309 71),(R (R Z1373 u92 92) u123 123),Z2613,Z3863⟩,⟨Z610,Z1627,(R u120 Z2896 120),(R Z3954 u32 32)⟩,⟨Z845,Z1905,Z3339,Z4043⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u7 Z1124 7),(R (R Z2354 u42 42) u45 45),Z3656⟩,⟨(R u65 Z405 65),(R (R Z1451 u25 25) u61 61),Z2682,Z3885⟩,⟨(R u70 Z670 70),Z1720,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3979⟩,⟨Z905,(R u70 Z1951 70),Z3413,Z4065⟩⟩,⟨⟨Z187,(R u120 Z1196 120),Z2379,Z3758⟩,⟨(R u43 Z481 43),Z1511,Z2761,Z3912⟩,⟨(R u71 Z720 71),Z1784,(R (R u125 Z3155 125) u127 127),(R Z3998 u45 45)⟩,⟨Z939,Z2005,Z3477,Z4088⟩⟩,⟨⟨(R u70 Z278 70),(R (R (R Z1317 u89 89) u92 92) u122 122),Z2474,Z3792⟩,⟨Z538,(R u63 Z1553 63),(R Z2829 u56 56),Z3934⟩,⟨Z777,Z1837,(R u120 Z3307 120),(R Z4021 u42 42)⟩,⟨(R Z1002 u92 92),Z2156,Z3563,(R (R Z4114 u42 42) u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4165,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1077 6),Z2269,Z3606⟩,⟨(R u71 Z313 71),Z1379,(R (R Z2620 u49 49) u59 59),Z3873⟩,⟨Z633,(R Z1635 u92 92),(R u120 Z2902 120),(R Z3958 u42 42)⟩,⟨Z856,(R u6 Z1921 6),Z3373,Z4049⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1139 71),Z2359,Z3689⟩,⟨(R (R Z446 u9 9) u42 42),Z1486,(R u120 Z2692 120),Z3898⟩,⟨(R u70 Z677 70),(R Z1742 u114 114),(R (R Z3099 u122 122) u123 123),Z3983⟩,⟨Z916,(R u7 Z1965 7),Z3424,Z4071⟩⟩,⟨⟨(R u6 Z255 6),(R u120 Z1204 120),Z2412,Z3763⟩,⟨Z501,Z1520,(R Z2777 u56 56),Z3916⟩,⟨(R u71 Z729 71),Z1800,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4005⟩,⟨Z950,(R Z2034 u56 56),Z3508,(R Z4094 u32 32)⟩⟩,⟨⟨(R u7 Z286 7),(R (R Z1321 u92 92) u122 122),Z2483,Z3818⟩,⟨(R Z553 u44 44),Z1563,(R u120 Z2838 120),Z3942⟩,⟨Z786,Z1848,(R Z3313 u127 127),Z4027⟩,⟨Z1022,(R Z2165 u105 105),Z3569,(R Z4120 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u70 Z1099 70),(R Z2274 u107 107),Z3620⟩,⟨(R u7 (R u6 Z318 6) 7),Z1389,(R (R Z2642 u113 113) u123 123),Z3877⟩,⟨(R u6 Z647 6),(R Z1639 u92 92),(R u120 Z2907 120),Z3967⟩,⟨Z872,(R u70 Z1935 70),Z3380,(R Z4054 u45 45)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1150 71),Z2366,Z3718⟩,⟨Z459,Z1491,Z2704,Z3904⟩,⟨(R u7 Z688 7),Z1746,(R (R Z3103 u92 92) u123 123),Z3987⟩,⟨Z925,(R u71 Z1991 71),Z3433,(R Z4077 u32 32)⟩⟩,⟨⟨(R u6 Z263 6),Z1280,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3780⟩,⟨(R Z522 u107 107),Z1530,(R u120 Z2794 120),(R Z3922 u45 45)⟩,⟨Z746,(R (R Z1823 u44 44) u52 52),(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64),Z4011⟩,⟨(R Z974 u52 52),(R u120 Z2043 120),Z3514,(R Z4100 u32 32)⟩⟩,⟨⟨(R u7 Z294 7),(R (R Z1344 u25 25) u59 59),Z2487,Z3825⟩,⟨(R Z574 u92 92),(R Z1582 u127 127),(R Z2858 u127 127),Z3946⟩,⟨(R u1 Z795 1),Z1852,Z3320,Z4033⟩,⟨(R Z1051 u69 69),(R Z2169 u122 122),Z3575,(R Z4135 u45 45)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1105,Z2329,Z3641⟩,⟨(R u71 (R u70 Z344 70) 71),(R Z1400 u32 32),(R u120 Z2678 120),Z3881⟩,⟨(R u6 Z653 6),(R (R Z1687 u105 105) u113 113),(R u120 Z2911 120),Z3973⟩,⟨(R Z894 u114 114),(R u70 Z1946 70),Z3386,Z4060⟩⟩,⟨⟨Z141,Z1158,Z2371,Z3743⟩,⟨Z468,(R Z1505 u32 32),Z2753,Z3908⟩,⟨(R u7 Z700 7),(R u43 Z1763 43),(R u125 (R u121 Z3138 121) 125),Z3992⟩,⟨Z931,(R u71 Z2000 71),Z3446,Z4082⟩⟩,⟨⟨(R u70 Z273 70),(R (R Z1293 u25 25) u58 58),Z2466,Z3786⟩,⟨Z530,(R u63 Z1547 63),(R u63 Z2820 63),Z3928⟩,⟨Z768,Z1828,(R u120 Z3301 120),Z4017⟩,⟨Z978,(R u120 Z2051 120),Z3524,Z4107⟩⟩,⟨⟨(R u71 Z301 71),Z1365,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3859⟩,⟨(R Z578 u92 92),Z1615,(R u120 Z2890 120),Z3950⟩,⟨(R u65 Z821 65),Z1884,Z3331,(R Z4037 u42 42)⟩,⟨Z1057,Z2261,Z3582,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4156,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1073 6),Z2266,Z3593⟩,⟨(R u71 Z310 71),(R (R Z1374 u89 89) u123 123),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3864⟩,⟨Z616,Z1628,(R u120 Z2897 120),Z3955⟩,⟨Z847,(R u6 Z1912 6),Z3341,Z4045⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u7 Z1127 7),Z2356,Z3658⟩,⟨Z421,(R (R Z1453 u25 25) u61 61),Z2683,Z3895⟩,⟨(R u70 Z673 70),Z1721,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3980⟩,⟨Z907,Z1952,Z3415,(R Z4066 u42 42)⟩⟩,⟨⟨Z188,(R u120 Z1198 120),Z2380,Z3759⟩,⟨(R u43 Z484 43),Z1513,Z2762,(R Z3913 u32 32)⟩,⟨(R u71 Z721 71),(R Z1794 u107 107),Z3158,Z3999⟩,⟨Z942,Z2011,Z3481,(R Z4090 u32 32)⟩⟩,⟨⟨(R u70 Z279 70),(R (R (R Z1318 u89 89) u92 92) u122 122),Z2476,Z3803⟩,⟨(R Z549 u44 44),(R Z1555 u32 32),(R u120 Z2833 120),Z3935⟩,⟨Z778,Z1839,(R u120 Z3308 120),(R Z4023 u45 45)⟩,⟨(R Z1003 u92 92),Z2158,Z3564,(R Z4115 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u70 Z1089 70),(R Z2270 u107 107),Z3609⟩,⟨(R u71 (R Z314 u69 69) 71),Z1383,Z2627,Z3874⟩,⟨(R u6 Z638 6),(R Z1636 u92 92),(R u120 Z2903 120),(R Z3961 u45 45)⟩,⟨(R u50 Z858 50),(R u6 Z1923 6),Z3375,(R Z4050 u32 32)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1142 71),Z2360,Z3690⟩,⟨Z450,Z1487,Z2693,Z3901⟩,⟨(R u70 Z679 70),(R Z1743 u114 114),(R (R (R Z3100 u92 92) u122 122) u123 123),Z3984⟩,⟨Z919,(R u7 Z1968 7),Z3425,Z4072⟩⟩,⟨⟨(R u6 Z256 6),(R u120 Z1207 120),(R (R Z2433 u107 107) u127 127),Z3775⟩,⟨Z503,Z1522,(R u120 Z2782 120),(R Z3917 u42 42)⟩,⟨(R u71 Z730 71),Z1803,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4006⟩,⟨Z951,(R Z2035 u56 56),Z3509,(R Z4096 u32 32)⟩⟩,⟨⟨(R u7 Z287 7),Z1322,Z2484,Z3820⟩,⟨Z554,Z1565,(R u120 Z2839 120),Z3943⟩,⟨Z787,Z1849,Z3317,Z4029⟩,⟨(R Z1027 u5 5),(R (R Z2166 u105 105) u122 122),Z3570,(R Z4121 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u70 Z1100 70),(R u125 Z2305 125),Z3632⟩,⟨(R u7 (R u6 Z319 6) 7),Z1390,(R Z2643 u113 113),Z3878⟩,⟨(R u6 Z648 6),(R u65 Z1670 65),(R u120 Z2908 120),Z3968⟩,⟨Z873,(R u70 Z1938 70),Z3382,Z4055⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1153 71),Z2367,Z3719⟩,⟨Z460,Z1499,(R (R Z2721 u49 49) u61 61),Z3905⟩,⟨(R u7 Z691 7),(R u43 Z1751 43),(R (R Z3104 u92 92) u122 122),(R Z3989 u32 32)⟩,⟨Z926,(R u71 Z1993 71),Z3434,Z4078⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1286,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3782⟩,⟨(R Z526 u107 107),Z1531,(R Z2804 u114 114),Z3923⟩,⟨Z752,(R (R Z1824 u44 44) u52 52),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4012⟩,⟨(R Z975 u52 52),(R u120 Z2045 120),Z3515,(R Z4102 u42 42)⟩⟩,⟨⟨(R u7 Z295 7),(R (R Z1345 u25 25) u59 59),(R u50 Z2560 50),Z3830⟩,⟨Z575,(R Z1583 u127 127),(R u120 Z2887 120),Z3947⟩,⟨(R u1 Z798 1),(R (R (R Z1874 u5 5) u33 33) u45 45),Z3321,Z4034⟩,⟨(R Z1053 u69 69),(R u43 (R u41 Z2185 41) 43),Z3578,(R Z4137 u45 45)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u7 Z1116 7),Z2343,Z3652⟩,⟨(R u71 (R u70 Z345 70) 71),(R Z1401 u32 32),(R u120 Z2679 120),Z3882⟩,⟨(R u70 Z661 70),Z1693,Z3052,Z3974⟩,⟨(R Z896 u114 114),(R u70 Z1947 70),Z3388,Z4061⟩⟩,⟨⟨Z161,Z1163,Z2372,Z3746⟩,⟨Z469,Z1508,(R u50 Z2758 50),Z3909⟩,⟨(R u7 Z703 7),Z1773,(R u125 (R u121 Z3148 121) 125),(R Z3993 u42 42)⟩,⟨Z933,(R u71 Z2002 71),Z3469,Z4084⟩⟩,⟨⟨(R u70 Z274 70),(R (R Z1294 u25 25) u58 58),Z2467,Z3787⟩,⟨Z532,(R u63 Z1549 63),(R u63 Z2821 63),Z3929⟩,⟨Z771,Z1830,(R u120 Z3304 120),Z4018⟩,⟨(R Z998 u92 92),(R u120 Z2054 120),Z3545,Z4108⟩⟩,⟨⟨(R u71 Z302 71),(R (R (R Z1370 u89 89) u92 92) u123 123),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3860⟩,⟨(R Z579 u92 92),Z1616,(R u120 Z2891 120),Z3951⟩,⟨(R u65 Z824 65),Z1889,Z3333,(R Z4039 u45 45)⟩,⟨(R u6 Z1063 6),Z2262,Z3585,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4159,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1074 6),Z2267,Z3596⟩,⟨(R u71 Z311 71),Z1377,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3866⟩,⟨(R Z627 u69 69),Z1629,(R u120 Z2900 120),Z3956⟩,⟨(R u50 Z849 50),(R u6 Z1918 6),Z3351,Z4046⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u7 Z1129 7),Z2357,Z3661⟩,⟨Z433,(R Z1475 u89 89),(R u120 Z2690 120),Z3896⟩,⟨(R u70 Z674 70),Z1724,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3981⟩,⟨Z909,Z1958,Z3417,(R Z4068 u45 45)⟩⟩,⟨⟨Z189,Z1200,Z2381,Z3760⟩,⟨(R u43 Z493 43),Z1518,(R u50 Z2770 50),(R Z3914 u32 32)⟩,⟨(R u71 Z723 71),(R Z1798 u107 107),Z3178,Z4003⟩,⟨Z945,Z2016,Z3500,(R (R Z4091 u32 32) u42 42)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z1319 u89 89) u92 92) u122 122),Z2479,Z3806⟩,⟨(R Z551 u44 44),Z1561,(R u120 Z2835 120),Z3936⟩,⟨Z781,Z1841,Z3309,Z4024⟩,⟨Z1013,Z2161,Z3566,(R Z4117 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u70 Z1095 70),(R Z2272 u107 107),Z3610⟩,⟨(R u7 (R u6 Z316 6) 7),Z1384,Z2639,Z3875⟩,⟨(R u6 Z642 6),Z1637,(R u120 Z2904 120),(R Z3962 u45 45)⟩,⟨(R u50 Z860 50),(R u6 Z1924 6),Z3376,Z4051⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1144 71),Z2361,Z3696⟩,⟨Z451,Z1488,(R Z2697 u114 114),Z3902⟩,⟨Z682,(R Z1744 u114 114),(R (R (R Z3101 u92 92) u122 122) u123 123),Z3985⟩,⟨Z921,(R u7 Z1971 7),Z3427,Z4074⟩⟩,⟨⟨(R u6 Z257 6),Z1210,(R (R Z2434 u107 107) u127 127),Z3776⟩,⟨Z506,Z1523,(R u120 Z2783 120),(R Z3918 u42 42)⟩,⟨(R u71 Z732 71),(R (R Z1820 u44 44) u52 52),Z3200,Z4009⟩,⟨Z972,Z2038,Z3510,(R Z4097 u32 32)⟩⟩,⟨⟨(R u7 Z292 7),Z1328,Z2485,Z3823⟩,⟨Z557,Z1566,Z2844,Z3944⟩,⟨Z789,Z1850,Z3318,Z4030⟩,⟨(R Z1028 u5 5),(R (R Z2167 u105 105) u122 122),Z3572,(R Z4132 u45 45)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u70 Z1102 70),(R u125 Z2318 125),Z3633⟩,⟨(R u71 (R u70 Z342 70) 71),Z1391,(R (R Z2644 u113 113) u123 123),Z3879⟩,⟨(R u6 Z650 6),(R u65 Z1673 65),(R u120 Z2909 120),Z3969⟩,⟨Z876,(R u70 Z1941 70),Z3384,Z4057⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1155 71),Z2368,Z3721⟩,⟨Z463,Z1500,(R (R Z2725 u49 49) u61 61),Z3906⟩,⟨(R u7 Z694 7),Z1752,(R u125 (R u121 Z3136 121) 125),(R Z3990 u32 32)⟩,⟨Z928,(R u71 Z1994 71),Z3437,(R Z4079 u42 42)⟩⟩,⟨⟨(R u70 Z271 70),(R (R Z1291 u25 25) u58 58),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3783⟩,⟨Z527,Z1532,Z2806,Z3924⟩,⟨(R Z760 u32 32),(R (R Z1825 u44 44) u52 52),(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64),Z4015⟩,⟨(R Z976 u52 52),Z2048,Z3517,(R Z4104 u45 45)⟩⟩,⟨⟨(R u7 Z296 7),(R (R Z1346 u25 25) u59 59),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3854⟩,⟨(R Z576 u92 92),(R Z1584 u127 127),(R u120 Z2888 120),Z3948⟩,⟨(R u1 Z804 1),Z1880,Z3325,(R Z4035 u32 32)⟩,⟨(R Z1054 u69 69),(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),Z3579,(R Z4138 u45 45)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u7 Z1118 7),Z2345,Z3653⟩,⟨(R u65 Z396 65),Z1428,(R u120 Z2680 120),Z3883⟩,⟨(R u70 Z664 70),(R u50 Z1705 50),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3975⟩,⟨Z898,(R u70 Z1949 70),Z3390,Z4063⟩⟩,⟨⟨Z162,(R (R Z1187 u32 32) u56 56),Z2374,Z3749⟩,⟨Z472,Z1509,(R u50 Z2759 50),Z3910⟩,⟨(R u71 Z714 71),Z1775,(R u125 (R u121 Z3149 121) 125),(R Z3994 u42 42)⟩,⟨Z935,(R u71 Z2003 71),Z3470,Z4085⟩⟩,⟨⟨(R u70 Z276 70),(R Z1295 u58 58),Z2468,Z3789⟩,⟨Z533,(R u63 Z1550 63),(R u63 Z2823 63),Z3930⟩,⟨Z772,Z1832,(R u120 Z3305 120),(R Z4019 u32 32)⟩,⟨(R Z999 u92 92),Z2059,Z3546,Z4110⟩⟩,⟨⟨(R u71 Z303 71),(R (R (R Z1371 u89 89) u92 92) u123 123),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3861⟩,⟨Z580,Z1617,(R u120 Z2893 120),Z3952⟩,⟨(R u65 Z830 65),Z1890,Z3335,Z4040⟩,⟨(R u6 Z1067 6),Z2263,Z3586,Z4145⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
