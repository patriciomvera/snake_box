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
private def s2475975 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3359091) (lf 286739) (lf 286739)) (lf 3288703019) (lf 12175328513094859710530) (lf 7584194637)) (node (node (lf 3422724115) (lf 12885426183) (lf 3422724115) (lf 3422724115)) (lf 12617810068) (lf 5704933443) (lf 1657386792527724592)) (node (node (lf 6241361947) (lf 102266795671606) (lf 6241361947) (lf 6241361947)) (lf 12953559197) (lf 6241869901) (lf 141304224686273)) (node (node (lf 95119098552483) (lf 131956831289446) (lf 95119098552483) (lf 95119098552483)) (lf 5570601027) (lf 195720318304292) (lf 3522871))) (node (node (node (lf 1351813) (lf 3375485) (lf 1351813) (lf 1351813)) (lf 8707709976289488486564) (lf 6241755205) (lf 1135037413930401964)) (node (node (lf 10537345173) (lf 16912539772) (lf 10537345173) (lf 10537345173)) (lf 66524816023607) (lf 117112149942421) (lf 679987)) (node (node (lf 4228128799) (lf 119859250413626) (lf 4228128799) (lf 4228128799)) (lf 34638576148511) (lf 139103053717709) (lf 3449251)) (node (lf 127005338443943) (lf 5704818755) (lf 1044962122311188646) (lf 3195205))) (node (node (node (lf 7379454313395251101828) (lf 11274616837) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040452267) (lf 6376005711) (lf 69826438324271)) (node (node (lf 711652314142883974) (lf 15435874321) (lf 711652314142883974) (lf 711652314142883974)) (lf 11584834534455804051498) (lf 712777) (lf 1711436585126035516)) (node (node (lf 14966579351) (lf 139650862661696) (lf 14966579351) (lf 14966579351)) (lf 105015911309487) (lf 69825364451415) (lf 3260687)) (node (lf 10920724719606218129416) (lf 56630687899719) (lf 1117020816129196200) (lf 3359067))) (node (node (node (lf 1302663) (lf 16107044869) (lf 1302663) (lf 1302663)) (lf 132504104607917) (lf 16040845519) (lf 131407411994831)) (node (node (lf 50031738707987) (lf 136349643374616) (lf 50031738707987) (lf 50031738707987)) (lf 68723570860077) (lf 12765561280206010400794) (lf 141304358887615)) (node (node (lf 2885984291) (lf 138552693194836) (lf 2885984291) (lf 2885984291)) (lf 11806208975238779568160) (lf 1859683) (lf 3375401)) (node (lf 10994520702001000833058) (lf 128106595147973) (lf 131407411962027) (lf 3506535)))) (node (node (node (node (lf 1204359) (lf 3506547) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 129206375243971) (lf 8389501005)) (node (node (lf 82814444134824463330082835) (lf 14228185172) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11437260579666835947542) (lf 6107586627) (lf 141303419363561)) (node (node (lf 10805813403) (lf 12214517814) (lf 10805813403) (lf 10805813403)) (lf 16980091053) (lf 51133398294557) (lf 1157564758855909568)) (node (node (lf 774711505958748292) (lf 131957099724906) (lf 774711505958748292) (lf 774711505958748292)) (lf 13356277955) (lf 1892455) (lf 3277117))) (node (node (node (lf 319495) (lf 3473789) (lf 319495) (lf 319495)) (lf 4228259887) (lf 14832738507) (lf 69826572574827)) (node (node (lf 7822122132367603810436) (lf 10201735192) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737953443865) (lf 120960574963860) (lf 2039929)) (node (node (lf 6375596059) (lf 136351925076026) (lf 6375596059) (lf 6375596059)) (lf 69823216672799) (lf 1135028616763703452) (lf 3178761)) (node (lf 127005875298467) (lf 97926090784102505085681668) (lf 132506789404873) (lf 3227975))) (node (node (node (lf 630829) (lf 12483338298) (lf 630829) (lf 630829)) (lf 8781505959783715651750) (lf 6375989319) (lf 110621361578709332567638062)) (node (node (lf 84626873552489231146975240) (lf 17046683665) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11584834533905444192282) (lf 696393) (lf 140754468831452)) (node (node (lf 4362346527) (lf 126457259802696) (lf 4362346527) (lf 4362346527)) (lf 140200551866527) (lf 140202699612367) (lf 3227927)) (node (lf 128104984289445) (lf 98531217785703672605851654) (lf 61030211084331) (lf 3318163))) (node (node (node (lf 1695903) (lf 16912449541) (lf 1695903) (lf 1695903)) (lf 8855301943827497320592) (lf 7583965261) (lf 140203773452495)) (node (node (lf 102814874558611) (lf 102265856147496) (lf 102814874558611) (lf 102814874558611)) (lf 11658630518499585654812) (lf 122610379350171) (lf 140754603065534)) (node (node (lf 87650737709102135901454371) (lf 15704342614) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 141300197744829) (lf 811043) (lf 3522857)) (node (lf 102816082665643) (lf 114912455598217) (lf 1071986469458690218) (lf 3441003)))) (node (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (lf 12684992683) (lf 129207314768067) (lf 132507057873069)) (node (node (lf 10403111059) (lf 15435874311) (lf 10403111059) (lf 10403111059)) (lf 105015642742935) (lf 14295916691) (lf 141303419314385)) (node (node (lf 10805813397) (lf 131953610063926) (lf 10805813397) (lf 10805813397)) (lf 35738356244535) (lf 8389369933) (lf 3195139)) (node (node (lf 56628003282983) (lf 136355548954736) (lf 56628003282983) (lf 56628003282983)) (lf 13624729795) (lf 13208364209366475784230) (lf 3375425))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (lf 4228243495) (lf 15906513101) (lf 62129856897103)) (node (node (lf 47832446984211) (lf 12482723857) (lf 47832446984211) (lf 47832446984211)) (lf 1531963) (lf 5839151175) (lf 2097401)) (node (node (lf 10805829787) (lf 116561118134336) (lf 10805829787) (lf 10805829787)) (lf 106115691405487) (lf 6376087639) (lf 3195149)) (node (lf 8486322024707362447494) (lf 117111747322053) (lf 128108608430249) (lf 3244363))) (node (node (node (lf 1679533) (lf 14227767301) (lf 1679533) (lf 1679533)) (lf 62126769446957) (lf 14027448519) (lf 132507192090831)) (node (node (lf 84122707067016) (lf 105563317338136) (lf 84122707067016) (lf 84122707067016)) (lf 104466222637226) (lf 598041) (lf 2089087)) (node (node (lf 4362346521) (lf 138551887888456) (lf 4362346521) (lf 4362346521)) (lf 9371810785588751548590) (lf 139652943790238) (lf 3195163)) (node (lf 8560081976655523119240) (lf 927851487757353094) (lf 13355938164705535475754) (lf 3391845))) (node (node (node (lf 270353) (lf 139271) (lf 270353) (lf 270353)) (lf 3691405331) (lf 132505178595529) (lf 8855513644349823500462)) (node (node (lf 120407194820755) (lf 11274993704) (lf 120407194820755) (lf 120407194820755)) (lf 106115557187741) (lf 122610245001371) (lf 141304359002361)) (node (node (lf 11476983971) (lf 17046683734) (lf 11476983971) (lf 11476983971)) (lf 869299194305052832) (lf 15772475619) (lf 3309867)) (node (lf 129205167038635) (lf 1044945627757707400) (lf 1941613) (lf 3309935)))) (node (node (node (node (lf 303109) (lf 3506553) (lf 303109) (lf 303109)) (lf 15906250925) (lf 1679437) (lf 139104396091565)) (node (node (lf 46731190509587) (lf 16107233392) (lf 46731190509587) (lf 46731190509587)) (lf 104465886920854) (lf 1744981) (lf 8892402629997261095088)) (node (node (lf 14832345237) (lf 105565599039546) (lf 14832345237) (lf 14832345237)) (lf 69823350956087) (lf 139103053766869) (lf 3293443)) (node (node (lf 96218610196643) (lf 139654620758136) (lf 96218610196643) (lf 96218610196643)) (lf 15235375299) (lf 131407143526567) (lf 3522881))) (node (node (node (lf 79791760533807327459983364) (lf 3506559) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879702695) (lf 8707854109071898132676) (lf 69826438324327)) (node (node (lf 87421443301523) (lf 14228267092) (lf 87421443301523) (lf 87421443301523)) (lf 33539064422427) (lf 12617996332616565440534) (lf 208915598770268)) (node (node (lf 10671579287) (lf 128655746220096) (lf 10671579287) (lf 10671579287)) (lf 106115691372703) (lf 8523604055) (lf 3326221)) (node (lf 31338833174565) (lf 954875284611965060) (lf 136904835670185) (lf 3211601))) (node (node (node (lf 647185) (lf 14630469637) (lf 647185) (lf 647185)) (lf 132503030849709) (lf 14966972619) (lf 132507192058031)) (node (node (lf 50029859676187) (lf 119856968712216) (lf 50029859676187) (lf 50029859676187)) (lf 104466155389082) (lf 50033349713947) (lf 1720444884026638398)) (node (node (lf 864779649745649808) (lf 126458065109076) (lf 864779649745649808) (lf 864779649745649808)) (lf 9371806279240076607646) (lf 778273) (lf 3424547)) (node (lf 1400875) (lf 1646665) (lf 131407546245291) (lf 3359079))) (node (node (node (lf 1319057) (lf 11275395112) (lf 1319057) (lf 1319057)) (lf 12684927125) (lf 1080978823360086160) (lf 62129856946225)) (node (node (lf 981871590655615122) (lf 131952670539816) (lf 981871590655615122) (lf 981871590655615122)) (lf 16980091067) (lf 990912328639266970) (lf 141304358969537)) (node (node (lf 1351717) (lf 136354072559706) (lf 1351717) (lf 1351717)) (lf 1153027620096835744) (lf 15772442787) (lf 3359031)) (node (lf 129205167022243) (lf 58829979623499) (lf 8389501035) (lf 3441009))))) (node (node (node (node (node (lf 548883) (lf 3391859) (lf 548883) (lf 548883)) (lf 3020251173) (lf 120410416455883) (lf 7584194605)) (node (node (lf 1812127763) (lf 12886007872) (lf 1812127763) (lf 1812127763)) (lf 12617810068) (lf 5704933395) (lf 132507192107241)) (node (node (lf 4093911069) (lf 105565330604086) (lf 4093911069) (lf 4093911069)) (lf 16980123837) (lf 8389369947) (lf 141303956250817)) (node (node (lf 11342749859) (lf 136354877866086) (lf 11342749859) (lf 11342749859)) (lf 5033746499) (lf 195719646969892) (lf 3359035))) (node (node (node (lf 1613957) (lf 3391869) (lf 1613957) (lf 1613957)) (lf 1433647) (lf 7315628109) (lf 1135039063399170220)) (node (node (lf 117108525703317) (lf 17046683655) (lf 117108525703317) (lf 117108525703317)) (lf 31339772715033) (lf 121510330671253) (lf 203416228479026)) (node (node (lf 6375612447) (lf 126456320278586) (lf 6375612447) (lf 6375612447)) (lf 69823216705591) (lf 139103053717661) (lf 3482023)) (node (lf 127005875314855) (lf 5167980613) (lf 1071984270166769830) (lf 3293509))) (node (node (node (lf 237585) (lf 11275378728) (lf 237585) (lf 237585)) (lf 12819226791) (lf 7449747535) (lf 69826438291535)) (node (node (lf 819742003801809030) (lf 16107044881) (lf 819742003801809030) (lf 819742003801809030)) (lf 11584834534455804051482) (lf 991319) (lf 141304224653501)) (node (node (lf 14966841503) (lf 116561655005256) (lf 14966841503) (lf 14966841503)) (lf 105015911309471) (lf 52232909938719) (lf 3293455)) (node (lf 97318121824421) (lf 56630687883331) (lf 1117024664621220008) (lf 3391835))) (node (node (node (lf 1433735) (lf 16107217008) (lf 1433735) (lf 1433735)) (lf 132504104607913) (lf 8781650092566125297862) (lf 131407411994799)) (node (node (lf 10404224882845128286226) (lf 138548666662936) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723570860061) (lf 12765570287405265141786) (lf 141304358756543)) (node (node (lf 3422855203) (lf 139652204838996) (lf 3422855203) (lf 3422855203)) (lf 11806208975238779502624) (lf 843875) (lf 3408169)) (node (lf 10994736874783114616866) (lf 110514274869385) (lf 131407411765419) (lf 3539303)))) (node (node (node (node (lf 1335431) (lf 3539315) (lf 1335431) (lf 1335431)) (lf 4094009381) (lf 129207314784459) (lf 8389500973)) (node (node (lf 10134659219) (lf 704519) (lf 10134659219) (lf 10134659219)) (lf 11437233557518980268054) (lf 6107586579) (lf 132507192074417)) (node (node (lf 10537361557) (lf 119858981978166) (lf 10537361557) (lf 10537361557)) (lf 16980091037) (lf 68725718605901) (lf 1157563659344281792)) (node (node (lf 1368103) (lf 136355146301546) (lf 1368103) (lf 1368103)) (lf 13624713411) (lf 61029808365607) (lf 3277119))) (node (node (node (lf 581639) (lf 3506557) (lf 581639) (lf 581639)) (lf 7449485359) (lf 15906480331) (lf 62129856929871)) (node (node (lf 1237015) (lf 11274616849) (lf 1237015) (lf 1237015)) (lf 66524816023593) (lf 117112082825364) (lf 25233924152)) (node (node (lf 6375596055) (lf 138550948364346) (lf 6375596055) (lf 6375596055)) (lf 96111964126363120197550110) (lf 1135028616763637916) (lf 3211529)) (node (lf 127005875364007) (lf 112713432342723) (lf 132506789404841) (lf 3342663))) (node (node (node (lf 9887797121271134814212) (lf 12885426181) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1450033) (lf 7449731143) (lf 110621361574202983892762670)) (node (node (lf 88520954929301) (lf 92369177608216) (lf 88520954929301) (lf 88520954929301)) (lf 105016045559979) (lf 991317) (lf 140754468831420)) (node (node (lf 35736342732825) (lf 128656283091016) (lf 35736342732825) (lf 35736342732825)) (lf 140200551833775) (lf 140202699612319) (lf 3277079)) (node (lf 128104447385737) (lf 113812943986883) (lf 59930565173323) (lf 3490145))) (node (node (node (lf 1695919) (lf 16912523388) (lf 1695919) (lf 1695919)) (lf 8855301943827497287824) (lf 7583965257) (lf 140203773452463)) (node (node (lf 120407060603027) (lf 105564391079976) (lf 120407060603027) (lf 120407060603027)) (lf 11658900734477227884572) (lf 121510733439179) (lf 140754602934462)) (node (node (lf 11208532131) (lf 16107044950) (lf 11208532131) (lf 11208532131)) (lf 106115691323553) (lf 7181492323) (lf 3162411)) (node (lf 129204361732267) (lf 128106595131529) (lf 1071986469458493610) (lf 3457387)))) (node (node (node (node (lf 1597603) (lf 3424633) (lf 1597603) (lf 1597603)) (lf 15906218155) (lf 981897982156300482) (lf 139104127639757)) (node (node (lf 14161240211) (lf 15436144742) (lf 14161240211) (lf 14161240211)) (lf 12752183462) (lf 14698569923) (lf 141303419314353)) (node (node (lf 12684894365) (lf 136351656640566) (lf 12684894365) (lf 12684894365)) (lf 69823350956091) (lf 8389369885) (lf 3219847)) (node (node (lf 56628540153895) (lf 138554572243056) (lf 56628540153895) (lf 56628540153895)) (lf 14161600707) (lf 1612345298024710182) (lf 3408193))) (node (node (node (lf 1630343) (lf 3408255) (lf 1630343) (lf 1630343)) (lf 7449468967) (lf 14832738501) (lf 62129856897071)) (node (node (lf 47832447049751) (lf 12885426193) (lf 47832447049751) (lf 47832447049751)) (lf 34638710399027) (lf 6376054855) (lf 2040040)) (node (node (lf 10805829783) (lf 12885606464) (lf 10805829783) (lf 10805829783)) (lf 106115691405471) (lf 6376087631) (lf 3244301)) (node (lf 8486322024707295297670) (lf 918844288368394372) (lf 136905372803273) (lf 3293515))) (node (node (node (lf 918828892453732484) (lf 14228168788) (lf 918828892453732484) (lf 918828892453732484)) (lf 62126769446953) (lf 14966989007) (lf 132507192090799)) (node (node (lf 87971199107208) (lf 109961363914776) (lf 87971199107208) (lf 87971199107208)) (lf 104466222637210) (lf 991257) (lf 210015244632158)) (node (node (lf 106113677910169) (lf 139651399532616) (lf 106113677910169) (lf 106113677910169)) (lf 9371810785588751548574) (lf 139652943691934) (lf 3440925)) (node (lf 1044928033423917192) (lf 1035937878814244998) (lf 13355929156955920744490) (lf 3424613))) (node (node (node (lf 401425) (lf 1187975) (lf 401425) (lf 401425)) (lf 3959840803) (lf 132505178579145) (lf 9372026984762097385646)) (node (node (lf 120409073901723) (lf 119858042454056) (lf 120409073901723) (lf 120409073901723)) (lf 139101174472891) (lf 999920078253867210) (lf 141304359002353)) (node (node (lf 15235080355) (lf 126458467762266) (lf 15235080355) (lf 15235080355)) (lf 1153027620231151792) (lf 15504007363) (lf 3309873)) (node (lf 102816082649251) (lf 1044949476249747592) (lf 7584194667) (lf 3342703)))) (node (node (node (node (lf 565253) (lf 3539321) (lf 565253) (lf 565253)) (lf 12684992677) (lf 5167996997) (lf 1135039063399416012)) (node (node (lf 10268876947) (lf 16643981319) (lf 10268876947) (lf 10268876947)) (lf 104465886920854) (lf 6241820741) (lf 9445818464107209818288)) (node (node (lf 14832607389) (lf 109963645616186) (lf 14832607389) (lf 14832607389)) (lf 69823350956079) (lf 121510733455517) (lf 3326211)) (node (node (lf 100616656707747) (lf 139654889193596) (lf 100616656707747) (lf 100616656707747)) (lf 8338874188302428700867) (lf 1071984270166999238) (lf 3547567))) (node (node (node (lf 110512261243017) (lf 3539327) (lf 110512261243017) (lf 110512261243017)) (lf 12819243183) (lf 1695823) (lf 61030076833871)) (node (node (lf 100615582834835) (lf 704529) (lf 100615582834835) (lf 100615582834835)) (lf 34638576115755) (lf 712789) (lf 208915598770236)) (node (node (lf 12819095707) (lf 131954281152576) (lf 12819095707) (lf 12819095707)) (lf 140200686117047) (lf 8523604047) (lf 3162383)) (node (lf 26940786647049) (lf 1630279) (lf 1117024664621465800) (lf 3424597))) (node (node (node (lf 385055) (lf 15435874309) (lf 385055) (lf 385055)) (lf 106114751783081) (lf 16040714443) (lf 140203907735759)) (node (node (lf 50031738724379) (lf 126454038577176) (lf 50031738724379) (lf 50031738724379)) (lf 1548349) (lf 12765570287955625001034) (lf 1720444884026638398)) (node (node (lf 864779649745617040) (lf 128657088397396) (lf 864779649745617040) (lf 864779649745617040)) (lf 1581121) (lf 6376005665) (lf 3227941)) (node (lf 58827831877675) (lf 44535120453701) (lf 130307900334251) (lf 3408231))) (node (node (node (lf 1450129) (lf 12214919222) (lf 1450129) (lf 1450129)) (lf 1540260) (lf 1728595) (lf 1657386792662171728)) (node (node (lf 1286173) (lf 136350717116456) (lf 1286173) (lf 1286173)) (lf 139100906021037) (lf 999919527894007962) (lf 141304358904001)) (node (node (lf 2751766563) (lf 138553095848026) (lf 2751766563) (lf 2751766563)) (lf 1597507) (lf 1053968771877191842) (lf 3408183)) (node (lf 837765199746654370) (lf 58829979639883) (lf 7315742797) (lf 3457393))))) (node (node (node (node (node (lf 548899) (lf 3424627) (lf 548899) (lf 548899)) (lf 4094009387) (lf 129206509478091) (lf 68727060930637)) (node (node (lf 3422773267) (lf 13422362631) (lf 3422773267) (lf 3422773267)) (lf 1499191) (lf 6107619411) (lf 141303419363565)) (node (node (lf 6241624093) (lf 109963377180726) (lf 6241624093) (lf 6241624093)) (lf 139101174472877) (lf 6241869853) (lf 1157564759124410560)) (node (node (lf 11611185315) (lf 138553901154406) (lf 11611185315) (lf 11611185315)) (lf 5570617411) (lf 1603340847549022244) (lf 3391803))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (lf 3288719403) (lf 14027432139) (lf 1957999)) (node (node (lf 14295441557) (lf 17046757502) (lf 14295441557) (lf 14295441557)) (lf 66524279136297) (lf 120960574963908) (lf 1859795)) (node (node (lf 2080595991) (lf 128655343566906) (lf 2080595991) (lf 2080595991)) (lf 69823216705583) (lf 1135028616763703500) (lf 3547567)) (node (lf 100617059360931) (lf 5704851525) (lf 1071983720075411622) (lf 3342661))) (node (node (node (lf 368657) (lf 12214902838) (lf 368657) (lf 368657)) (lf 16040452263) (lf 5302214727) (lf 69826438291503)) (node (node (lf 819742003734659206) (lf 16643981329) (lf 819742003734659206) (lf 819742003734659206)) (lf 11584834534455803985946) (lf 712729) (lf 141304224522429)) (node (node (lf 1318945) (lf 13422477384) (lf 1318945) (lf 1318945)) (lf 140200551866551) (lf 69825364451407) (lf 3326223)) (node (lf 92919941079177) (lf 56630687948871) (lf 1925227) (lf 3440987))) (node (node (node (lf 1695879) (lf 16643981317) (lf 1695879) (lf 1695879)) (lf 7084346957107568115856) (lf 1712209) (lf 140203773485263)) (node (node (lf 10404368998033204142098) (lf 139648178307096) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723839311917) (lf 122610379350227) (lf 140203773386943)) (node (node (lf 2886000675) (lf 14630469718) (lf 2886000675) (lf 2886000675)) (lf 11806208975238511067168) (lf 876643) (lf 3424553)) (node (lf 10994736881380318609451) (lf 114912455614601) (lf 129207851638955) (lf 3359083)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (lf 11879686315) (lf 120410416439491) (lf 139104396091627)) (node (node (lf 10403094675) (lf 1106006) (lf 10403094675) (lf 10403094675)) (lf 11437260579666835849238) (lf 14698586323) (lf 141303419347177)) (node (node (lf 12684861595) (lf 126456051843126) (lf 12684861595) (lf 12684861595)) (lf 9298023808194401632412) (lf 68725718605853) (lf 3162371)) (node (node (lf 56627600613411) (lf 138554169589866) (lf 56627600613411) (lf 56627600613411)) (lf 14161584323) (lf 1612349146651181126) (lf 3309887))) (node (node (node (lf 1122439) (lf 3539325) (lf 1122439) (lf 1122439)) (lf 3154468903) (lf 14027432133) (lf 62129856929839)) (node (node (lf 47832447000599) (lf 12214255633) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023577) (lf 990909030104334484) (lf 17181909224)) (node (node (lf 6375858207) (lf 139650460008506) (lf 6375858207) (lf 6375858207)) (lf 96114251522628260181950494) (lf 1135028616360984732) (lf 3227913)) (node (lf 6715398561535624495238) (lf 117111478853827) (lf 136904835915977) (lf 3162443))) (node (node (node (lf 1417373) (lf 12885991488) (lf 1417373) (lf 1417373)) (lf 35737416622121) (lf 7449862223) (lf 132507192090855)) (node (node (lf 720660063086346376) (lf 100065759117336) (lf 720660063086346376) (lf 720660063086346376)) (lf 105016045559963) (lf 696345) (lf 140754468700348)) (node (node (lf 2214830105) (lf 131954818023496) (lf 2214830105) (lf 2214830105)) (lf 140200551833759) (lf 139652943790286) (lf 3424537)) (node (lf 792726454291169416) (lf 127007083520195) (lf 59930564976683) (lf 3514795))) (node (node (node (lf 927837191354318982) (lf 17046683653) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959873587) (lf 101553901283135817486237712) (lf 9372026984762366017742)) (node (node (lf 120409073885339) (lf 109962437656616) (lf 120409073885339) (lf 120409073885339)) (lf 12953559227) (lf 121510733373595) (lf 1153061708313116862)) (node (node (lf 11476967587) (lf 16643981398) (lf 11476967587) (lf 11476967587)) (lf 141300197744801) (lf 6913024067) (lf 3195179)) (node (lf 102815948431523) (lf 128107132035209) (lf 1062978719843958954) (lf 3539307)))) (node (node (node (node (lf 873787397950718084) (lf 3449251) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686309) (lf 1053955576194228418) (lf 139104127639725)) (node (node (lf 945840594210685075) (lf 15704580202) (lf 945840594210685075) (lf 945840594210685075)) (lf 12752183446) (lf 14698569875) (lf 9445818464107210014928)) (node (node (lf 14832378013) (lf 138550679928886) (lf 14832378013) (lf 14832378013)) (lf 35738356211759) (lf 68725718556701) (lf 3227907)) (node (node (lf 56628540137507) (lf 139654083887216) (lf 56628540137507) (lf 56628540137507)) (lf 15235342531) (lf 128108608643239) (lf 3440961))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 15906480325) (lf 69826572574799)) (node (node (lf 84022336846697872777953286) (lf 13422362641) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 34638710399019) (lf 52232641470535) (lf 17181909224)) (node (node (lf 12819112095) (lf 119859653066816) (lf 12819112095) (lf 12819112095)) (lf 140200686117051) (lf 8523604059) (lf 3260685)) (node (lf 1384489) (lf 954873085387358340) (lf 136905372803241) (lf 3342667))) (node (node (node (lf 253969) (lf 704517) (lf 253969) (lf 253969)) (lf 91880723694654925561987088) (lf 16040730831) (lf 140203907735783)) (node (node (lf 87971199090824) (lf 116558433779736) (lf 87971199090824) (lf 87971199090824)) (lf 855787295844155546) (lf 1794139) (lf 210015244632126)) (node (node (lf 106113677893785) (lf 14227783764) (lf 106113677893785) (lf 106113677893785)) (lf 9371810785588751483038) (lf 778333) (lf 3490077)) (node (lf 1044931881915957384) (lf 1035941177416278150) (lf 13355938164155175485482) (lf 3457381))) (node (node (node (lf 663569) (lf 10200743943) (lf 663569) (lf 663569)) (lf 3959840787) (lf 941365585509941392) (lf 1974385)) (node (node (lf 120409073868947) (lf 126455112319016) (lf 120409073868947) (lf 120409073868947)) (lf 12685107373) (lf 999920078253867162) (lf 141304359002305)) (node (node (lf 15235113123) (lf 128657491050586) (lf 15235113123) (lf 15235113123)) (lf 1153027620231151776) (lf 15504007331) (lf 3195187)) (node (lf 129204361715875) (lf 1044949476249731208) (lf 68727060930667) (lf 3375473)))) (node (node (node (node (lf 1122437) (lf 3187075) (lf 1122437) (lf 1122437)) (lf 15906218149) (lf 7315497035) (lf 1135039063399415980)) (node (node (lf 117108257235091) (lf 16644104312) (lf 117108257235091) (lf 117108257235091)) (lf 35737953558569) (lf 12544200348022960848916) (lf 9445818464106941382832)) (node (node (lf 8117414157133615939732) (lf 116560715481146) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823350956063) (lf 139103053766861) (lf 3350935)) (node (lf 127004935774371) (lf 1613893) (lf 1071984270166999206) (lf 3424579))) (node (node (node (lf 6198790635083801870468) (lf 1187973) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11745452199) (lf 5436465227) (lf 61030076833839)) (node (node (lf 100615985504407) (lf 1187926) (lf 100615985504407) (lf 100615985504407)) (lf 34638576115739) (lf 5839167561) (lf 208915598639164)) (node (node (lf 14966579355) (lf 136352327729216) (lf 14966579355) (lf 14966579355)) (lf 140200686117039) (lf 8523603999) (lf 3211535)) (node (lf 10920724719606218145828) (lf 43435608825923) (lf 1117024664621465768) (lf 3424599))) (node (node (node (lf 647199) (lf 15436128358) (lf 647199) (lf 647199)) (lf 106114751766697) (lf 14966972615) (lf 140203907735727)) (node (node (lf 50029859659795) (lf 128653061865496) (lf 50029859659795) (lf 50029859659795)) (lf 35738222026797) (lf 12765570287955625000986) (lf 1720444884026638398)) (node (node (lf 1335331) (lf 131955623329876) (lf 1335331) (lf 1335331)) (lf 35738222010417) (lf 761937) (lf 3309861)) (node (lf 58827831894059) (lf 4899528773) (lf 130307900137643) (lf 3424615))) (node (node (node (lf 1712273) (lf 12482723847) (lf 1712273) (lf 1712273)) (lf 1540244) (lf 5839167571) (lf 1657386792662171696)) (node (node (lf 1946378261) (lf 138549740404776) (lf 1946378261) (lf 1946378261)) (lf 139100906021021) (lf 1810525) (lf 141304224751857)) (node (node (lf 3020234789) (lf 139652607492186) (lf 3020234789) (lf 3020234789)) (lf 4765294659) (lf 6644342821) (lf 3424567)) (node (lf 1053937981860438178) (lf 58829979607107) (lf 7315742765) (lf 3482023))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473779) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288703013) (lf 120410282221763) (lf 68727060930605)) (node (node (lf 5570256915) (lf 13422878792) (lf 5570256915) (lf 5570256915)) (lf 11437260579666835947558) (lf 5839151123) (lf 132507192107185)) (node (node (lf 85837127663781805736280084) (lf 116560447045686) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139101174472861) (lf 68725718605909) (lf 1157564759124345024)) (node (node (lf 11611218085) (lf 139653412798566) (lf 11611218085) (lf 11611218085)) (lf 97322144410151951708749891) (lf 195720318058532) (lf 3522875))) (node (node (node (lf 188423) (lf 3441021) (lf 188423) (lf 188423)) (lf 3288719399) (lf 13758980293) (lf 62129856929895)) (node (node (lf 14295474325) (lf 10200743953) (lf 14295474325) (lf 14295474325)) (lf 66524279136281) (lf 990909030104334484) (lf 1851602)) (node (node (lf 4228112411) (lf 131953878499386) (lf 4228112411) (lf 4228112411)) (lf 69823216705567) (lf 995415378645057692) (lf 3383707)) (node (lf 127005338427555) (lf 5704884293) (lf 136905372803303) (lf 3211591))) (node (node (node (lf 630801) (lf 12482723845) (lf 630801) (lf 630801)) (lf 16040583343) (lf 7449731147) (lf 110620845065368920025317422)) (node (node (lf 1253401) (lf 16912449553) (lf 1253401) (lf 1253401)) (lf 11584825526706189451290) (lf 5839069209) (lf 139104127525053)) (node (node (lf 2214846489) (lf 119860189937736) (lf 2214846489) (lf 2214846489)) (lf 140200551866543) (lf 69825364451359) (lf 3358995)) (node (lf 128104447402149) (lf 98530627489893313900199942) (lf 61030211084363) (lf 3490139))) (node (node (node (lf 1433759) (lf 16644087928) (lf 1433759) (lf 1433759)) (lf 8855234388183685070992) (lf 7583965263) (lf 140203773485231)) (node (node (lf 120407194837147) (lf 100066832859176) (lf 120407194837147) (lf 120407194837147)) (lf 68723839311901) (lf 122610379350219) (lf 140754603065566)) (node (node (lf 3422871587) (lf 15435874390) (lf 3422871587) (lf 3422871587)) (lf 11806208974138999439392) (lf 811075) (lf 3457321)) (node (lf 96218878664867) (lf 128107132035269) (lf 1071986469458690250) (lf 3391851)))) (node (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (lf 11611234469) (lf 129207314800843) (lf 132507057873101)) (node (node (lf 14161191059) (lf 14630469639) (lf 14161191059) (lf 14161191059)) (lf 11437260579116744491030) (lf 14295916739) (lf 132507057856689)) (node (node (lf 14832345243) (lf 128655075131446) (lf 14832345243) (lf 14832345243)) (lf 1564735) (lf 8389369941) (lf 3187075)) (node (node (lf 30239724216359) (lf 139653681234026) (lf 30239724216359) (lf 30239724216359)) (lf 15235326147) (lf 1612349146651181094) (lf 3350935))) (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (lf 4228243499) (lf 14832771277) (lf 69826572574823)) (node (node (lf 30238650327059) (lf 12215001142) (lf 30238650327059) (lf 30238650327059)) (lf 66524279021593) (lf 120960574849172) (lf 17181909224)) (node (node (lf 86441664369572614550798358) (lf 109964048269376) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115691405495) (lf 1826911) (lf 3178765)) (node (lf 8486285992611741450374) (lf 117111747289283) (lf 136904835915945) (lf 3195211))) (node (node (node (lf 1679517) (lf 13422862408) (lf 1679517) (lf 1679517)) (lf 62126769446959) (lf 14027448523) (lf 140203907735787)) (node (node (lf 87971199107220) (lf 102264782405656) (lf 87971199107220) (lf 87971199107220)) (lf 105015911211163) (lf 991305) (lf 139104060407996)) (node (node (lf 4362346525) (lf 136352864600136) (lf 4362346525) (lf 4362346525)) (lf 7084410014100092207262) (lf 122610177917086) (lf 3162395)) (node (lf 1044931881915957412) (lf 127007486189767) (lf 13355938164705535475786) (lf 3375461))) (node (node (node (lf 139273) (lf 17046741118) (lf 139273) (lf 139273)) (lf 3691405347) (lf 132505178595533) (lf 9372026984762366017710)) (node (node (lf 102815008776339) (lf 116559507521576) (lf 102815008776339) (lf 102815008776339)) (lf 106115557187757) (lf 122610245066907) (lf 140203706269886)) (node (node (lf 15235063971) (lf 16912449622) (lf 15235063971) (lf 15235063971)) (lf 141300197728417) (lf 6913024035) (lf 3244331)) (node (lf 129204227498147) (lf 936859236700815496) (lf 1071985919098699946) (lf 3285391)))) (node (node (node (node (lf 73733) (lf 3473785) (lf 73733) (lf 73733)) (lf 12685025453) (lf 1053962173398212802) (lf 139104396091597)) (node (node (lf 1220629) (lf 16107044871) (lf 1220629) (lf 1220629)) (lf 12282282134) (lf 981901281160872082) (lf 9445818464107210014896)) (node (node (lf 12684861589) (lf 139650191573046) (lf 12684861589) (lf 12684861589)) (lf 35738356211743) (lf 121510733455565) (lf 3260675)) (node (node (lf 56628540203047) (lf 138555109113976) (lf 56628540203047) (lf 56628540203047)) (lf 14161633475) (lf 131407277777063) (lf 3473729))) (node (node (node (lf 40134926082057) (lf 3473791) (lf 40134926082057) (lf 40134926082057)) (lf 11879702699) (lf 15906611405) (lf 69826572574767)) (node (node (lf 84023517438318590189256710) (lf 14227767313) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 33539064487979) (lf 47834326425623) (lf 2072701)) (node (node (lf 14966595743) (lf 126456722931776) (lf 14966595743) (lf 14966595743)) (lf 106115691372719) (lf 6376087583) (lf 3293453)) (node (lf 26940786663461) (lf 954875284410613892) (lf 132506789159081) (lf 3178833))) (node (node (node (lf 385041) (lf 1089622) (lf 385041) (lf 385041)) (lf 91882494582086001678942224) (lf 13893198023) (lf 132507192058063)) (node (node (lf 1269787) (lf 10201251864) (lf 1269787) (lf 1269787)) (lf 103366643761306) (lf 51133398212635) (lf 210015244501054)) (node (node (lf 725166411895472272) (lf 119860995244116) (lf 725166411895472272) (lf 725166411895472272)) (lf 9371810785588483047582) (lf 6376104017) (lf 3522847)) (node (lf 1044931881915941000) (lf 1035941177349128326) (lf 131407546245323) (lf 3539301))) (node (node (node (lf 1187977) (lf 10201653272) (lf 1187977) (lf 1187977)) (lf 11289668611578869858322) (lf 1080978823360118928) (lf 62129856946257)) (node (node (lf 837756402579759250) (lf 128654135607336) (lf 837756402579759250) (lf 837756402579759250)) (lf 12685107357) (lf 999920078253801626) (lf 141304358969585)) (node (node (lf 1017906985415508131) (lf 131956025983066) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 9445602264933595480224) (lf 15772442819) (lf 3277107)) (node (lf 129205167055019) (lf 1663051) (lf 62129722712109) (lf 3408241)))) (node (node (node (node (lf 1220741) (lf 3219847) (lf 1220741) (lf 1220741)) (lf 15906349229) (lf 5436448837) (lf 1080994218401956012)) (node (node (lf 14295408787) (lf 16912449543) (lf 14295408787) (lf 14295408787)) (lf 35737953558553) (lf 121510330785941) (lf 811059)) (node (node (lf 1302559) (lf 12482953274) (lf 1302559) (lf 1302559)) (lf 34638576148527) (lf 139103053766813) (lf 3416479)) (node (lf 100617059377319) (lf 4899512387) (lf 8781695141208057757862) (lf 3178821))) (node (node (node (lf 7379382255801213173892) (lf 10201636888) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819226795) (lf 5436465223) (lf 69826438324303)) (node (node (lf 100615985488019) (lf 14630469649) (lf 100615985488019) (lf 100615985488019)) (lf 32439015923739) (lf 8120885333) (lf 1711436585126035516)) (node (node (lf 12819095703) (lf 138551351017536) (lf 12819095703) (lf 12819095703)) (lf 140200686117023) (lf 52232909938767) (lf 3244303)) (node (lf 10920724719606218145800) (lf 56630151028807) (lf 1080992019110232232) (lf 3490135))) (node (node (node (lf 9961593105864873607174) (lf 15704563818) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030833321) (lf 16040714439) (lf 140203773485287)) (node (node (lf 50031738740763) (lf 131951596797976) (lf 50031738740763) (lf 50031738740763)) (lf 68723839311931) (lf 12765570287955624935450) (lf 141304358887647)) (node (node (lf 2617548835) (lf 136353669906516) (lf 2617548835) (lf 2617548835)) (lf 11806208975238779568176) (lf 1585318752055590944) (lf 3326245)) (node (lf 58827831861283) (lf 5436416071) (lf 131407411962059) (lf 3457383))) (node (node (node (lf 1812111379) (lf 12483354682) (lf 1812111379) (lf 1812111379)) (lf 1343636) (lf 6107603027) (lf 1657386792661942320)) (node (node (lf 4093878299) (lf 139649252048936) (lf 4093878299) (lf 4093878299)) (lf 12953559213) (lf 6241869909) (lf 141304224751809)) (node (node (lf 10773096719422698307588) (lf 128658296356966) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 5033730115) (lf 195720318304324) (lf 3473719)) (node (lf 1417261) (lf 12175256455500821782594) (lf 8389533805) (lf 3539313))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26764af84bb12d9 0x267e26584c312a9 0x133c4a249a1933a 0x29425549a38986) (w 0x269e0c1827e934b 0x179a4d4c09f0955 0x209a4d5c38f0716 0x26be35c89ad8e42)) (q (w 0x1cf24d8c73d00bd 0x1c02f8711103e 0x26d60ca81971367 0xb4a4dbc3230da9) (w 0x152427949b985da 0x184c02949bb881e 0x1f642c649bd8c2a 0x27064188778937f))) (q (q (w 0x12c386881d0e5d 0x10442f649c3800e 0x1c3400349c58aee 0x271e313858e8e1b) (w 0x1cc602587130e61 0x10ac029473d8e7a 0x27262f485ef043e 0x14a4e5c2fd1379)) (q (w 0x1c9c4df49cd8a3a 0x273e2b886a6937f 0xa224e8c193050d 0x1c8c3ea49d3815a) (w 0x275607a84f48fab 0x275e169814309e9 0x1dfc4ecc7fd0fbd 0x2776143858f13b7)))) (q (q (q (w 0x277e05980b11369 0x196c4f0c6f30dcd 0x279621586c893c7 0x17524f3c42b09f1) (w 0x1bdc37349e98aca 0x27b6123806c93d7 0x20843f2c8310fc9 0x15942fc85ce93df)) (q (w 0x27ce32685ee93e3 0x27d62b285f30ba1 0x27b24fbc1f90bdd 0x20743cf49ed88be) (w 0x8940f049f98f5a 0x1c442b3800693f7 0x10a44f247138e26 0x27f617f805293cb))) (q (q (w 0x14ac21484370bd9 0x158c2c049ff8236 0x280e41887d89403 0x1aba3d4c80d0f51) (w 0x205441a4a058e06 0x1e0e3938782940f 0x160a504c6ff0d5d 0x140c35e4a0b8ac6)) (q (w 0x283e501880e941b 0x1ac2508c831105d 0xc140294a138dfe 0x285e29a86d6942b) (w 0x26e250cc71f0fb5 0x208c35e4a1b866a 0x208a50ec5030e3e 0x14843644a1f904a))))) (q (q (q (q (w 0x288e1d784a49443 0x1af2391c7230ecd 0x1fd433e476785be 0xb4a512c82f0e4e) (w 0x20bc36b4a2785f2 0x17fc5004a298e4e 0x1d4640f87509457 0x113636b844d0da9)) (q (w 0x1aaa516c5b90d65 0x1aaa517c7211026 0x28c64178727101e 0x1b5a3a7c81d0e9d) (w 0x1c844094a339462 0x1de44188790946b 0x28de1d884a48ef3 0x1b5251cc5b30d59))) (q (q (w 0x18640294a07940e 0x28f641287d09477 0x1b4a518ca310da5 0x169c3564a3f8886) (w 0x290e121806c9483 0x1b5a522c6690dcd 0xd141694a478a72 0x292e0d1859c9493)) (q (w 0x163a526c32f0529 0x164a527c5630c5e 0x158c2c64a518ac6 0x28ea52ac62f14a7) (w 0x645054a3b8c2e 0x28443e74a578036 0x1d9640a876494b3 0x1da252dc6430da5)))) (q (q (q (w 0xc0c36647698e4a 0x297e2ff86b894bb 0x1372530ca5710b5 0x1d12531c4850a62) (w 0xdc238ec05f0e3a 0xbb413d474584c6 0x11062208a3e94cb 0xb7c51fc5ff0d75)) (q (w 0x29a61e0858c94cf 0x1fbc3c54a6b8ad6 0x17c195878b8e82 0x29be2da870694db) (w 0x702538ca030f9d 0x20543de4a7384a6 0x29d618c86d68f7b 0x193c4f54a778a72))) (q (q (w 0x29862d68a6094f3 0x1ae453dca111041 0x29fe1918a4694fb 0x1672067c0a5019d) (w 0xf3c2cd4a818b52 0x2a16181827c9507 0x1a72543c33b0dd5 0x273234ec65b08e2)) (q (w 0x1b2c18289cd8a3e 0xc1c3664a898d92 0x186430b89cd00a6 0x10cc1db4a8b9512) (w 0x2a3e4f28412951b 0x28ea50ac3071429 0x2a4636686cb0a46 0x2a4450a86171441)))))) (q (q (q (q (q (w 0x123427a4a218e02 0x2a560b5827e9527 0x2a5e1c58427076d 0x1b623d6c81d0f59) (w 0xfe44e146d98626 0x136c06d80e107fa 0x2a660ed81df09ba 0x191c3a187c90fe1)) (q (w 0x26bc3e9464780be 0x2a761d28a9b8afe 0x1c3254fc5f90d71 0x26bc409470d8e1e) (w 0x1cbe397804a8e1f 0x204e0a4831706c9 0x11ac33d89bf0fe9 0x1cf402f49af8782))) (q (q (w 0x1c4640f87108e7b 0x15944dfc5f30afd 0xa1c503877c9543 0x2a9616d827a9547) (w 0x15fa553c5f90d75 0x2aa62b285fb074e 0x1ae2555c1930b25 0xc441444aad8a1e)) (q (w 0x18e42c74aaf815a 0x2ace23586809563 0x1f4a55ac46b0cf5 0x6dc33e49ad935a) (w 0x2ade4d68aa6836f 0x160255cc5390da5 0x2aee41387210fa6 0x163255ec6291571)))) (q (q (q (w 0x1f3c2c04abf8c72 0x1c9639287989583 0x15ec353479986c2 0x2b1637986c89587) (w 0x13ea563c313142d 0x1f442c04ac9882a 0x16923e8c8110e3e 0x18943734acb8352)) (q (w 0x2b3e24a80f6959b 0x1632568c6290da5 0x5bc3534ad38c4a 0x2b5e129867c95ab) (w 0x22e645e84bb1171 0x6fa56cc3bb07dd 0x442bd4adb84a6 0x20043514add801e))) (q (q (w 0x6542c748018e4e 0x15c42f34adf8ac6 0x2b8e40a87dc95c3 0x20543be4ae5906a) (w 0x200a573c8350efb 0x64c351858f1432 0x2ba60c9858e9433 0x1b4a575c5f10afd)) (q (w 0x1c863ee8721106a 0xb62576c62f0da5 0x2b743534aef8bc2 0x2bce04f828095e3) (w 0x27da569c3bb15a5 0x15ac2c649f78af2 0x28bc4134af58c4e 0x1b4a57bc6bd145f))))) (q (q (q (q (w 0x2bee35c8af994f6 0x35257eca7b0d79 0x19cc2f34aff814a 0x2c0e41887f49603) (w 0x2c1633d882f905e 0x2aaa583ca031041 0x17fc3874b098ac6 0x208c35c470f8d56)) (q (w 0x208435c471f8e3e 0x1ab2393c7d90e4e 0x123435348238b6a 0x1e403b8afe9617) (w 0x2c3426288a8961b 0x174245cc8b9117a 0x14644d048bd93de 0x2c3e32786ee961b))) (q (q (w 0x1ae2588c39d0afd 0x1f343e54b138bea 0x2c5637a8a868f97 0x1f7e3fe87df0b19) (w 0xa1a39fc73f00bd 0x125a4efc28913be 0x294a24bc00f0026 0xc4c36a4b178782)) (q (w 0x1fee3fe87fa9633 0x9ea58dc30f0525 0x1fec3cb4b1d86d2 0x2c8618786d4963f) (w 0xb62591c6250cf5 0x17fc33d4b258bca 0x1e063cd8780964f 0x2952594c09f04f9)))) (q (q (q (w 0x13ea393c5ff0e4e 0x1c0c3584b2b8bca 0x2cbe3818a40965b 0x20da598c6f90d61) (w 0x20543a647df8fbe 0x1f4e40a87d28e9b 0x1fda599cabb0d71 0x1b9a38fc67b0e3e)) (q (w 0x20543dd4b358cbe 0x2cde12986808f77 0x1d2a59cc3450535 0x17c05a87410fde) (w 0x1d0619a870a816b 0x12b23a5c6ef0dce 0x28ea59dc01f0046 0x15fa59ec01f022e))) (q (q (w 0x1052538c58d14e2 0x207439d4b3f8716 0x158c2b2897e8e77 0x2d0e44e806c9683) (w 0x2d1632e83470dd1 0x2902521c0311485 0x15ac4ee4a418dee 0x200e40186a293bb)) (q (w 0xa1a5a3c6f70d59 0xa741368b498622 0x249416f89389697 0x2d3e05e8294969b) (w 0x45c0544b518672 0x19ea5a9c27f04f6 0x2d5623586270bea 0xa4a5abc14306a9))))))) (q (q (q (q (q (q (w 0x14840294b5986d2 0x9040fe4b5b8a46 0x281e50387dc96bb 0x2d7e34f87df0da9) (w 0xd425b0cb05136d 0x14a1a8c35300ce 0x13cc10f810d13ca 0x14643668a9306a7)) (q (w 0x13430f4b63891a 0x6a414d4b65809e 0x2da6189890296cf 0x1f7640a87dd0b1d) (w 0x2bc25b5c1a30525 0x14430e4b6d8126 0x4344e4461b8c36 0x1fda30ec2d905a2))) (q (q (w 0x19f435d8b6f943e 0x2dce2b1858e96e3 0x1ad25bac48512ad 0x13044a14b778b72) (w 0x1f6658187d896f3 0x17fc5b84b038cf6 0x2df623283ee96f7 0x55e098810902ad)) (q (w 0x2df61ce83bb16f9 0x256a387c5030e1d 0x7e41684b7f8bea 0x2e0e31c86d29703) (w 0xb425c2c5b91341 0x1acc4d04b87841e 0x29ec35d4b89970a 0x2e3628186b89717)))) (q (q (q (w 0xb425c7c03b01a5 0x17cc4ad4b9182e2 0x2e5617986ca9727 0xb423d0c81f0f41) (w 0x140c5894b9785b6 0x1e8e3e487a29733 0x17a388c711000d 0x29ec589478b8f16)) (q (w 0x2e245bc4b9b95a2 0x2c1455c4b9d92aa 0x140c4ab4b0588d6 0x2e862fa86ba973f) (w 0x1cde02587c90e6d 0xca45d1c53d0dad 0x8d41198286974b 0x2ea610981fc974f))) (q (q (w 0xb4239dc73b00bd 0x18440294bab83e2 0x4f41694bad8c1e 0x2ec60848374975f) (w 0x13e23f3c8250fcd 0xec06a45dd8bba 0x1fae3fe87ea9767 0x1aca3fec40f08c5)) (q (w 0x13044aa4bb58b5e 0x15c433085e6976f 0xf6c33d4bb9881e 0x2eee41786d487b7) (w 0x13ca5dec40f0bd9 0x8341344bbf881e 0x9bc0bf85809783 0x61c0fe4bc38d3e))))) (q (q (q (q (w 0x8c54b4bc58306 0x2cfe2138b3e952f 0x6220abc07902ad 0x8c1dc41898042) (w 0xece01183b28773 0x6ba1dbc023076d 0xc40d941af8062 0x56603c81588367)) (q (w 0x312134c07b04d1 0xc40d640c5805e 0x6c601881b0835b 0x302061c02f0185) (w 0xcc4f640c1805e 0x80610089fa93db 0xf201fc02d007d 0x1e40ad403d805a))) (q (q (w 0x56e03d826a80f3 0x99a132c07b04c9 0x7c054426780f6 0x9ae03e84768153) (w 0x10223ac07d08e9 0x8c1da4041805a 0xf5601983d4876b 0xf421e9c03307a5)) (q (w 0xcc1eb43d18066 0x1f603e847887af 0x2f02011c0231519 0x1bfc5ca407b80f6) (w 0x11b603a846c88ef 0xea200bc0170071 0xac1e440398036 0xf1e01583c68753)))) (q (q (q (w 0x9520bfc01902fd 0x1cc12b425580e6 0xf262b889f284af 0x29aa05bc027016d) (w 0x1c0454544798c4e 0x26d601489b48e03 0x2cca4f9c56314e1 0x1c5400349fb8bfe)) (q (w 0x1c5e38b80068e2b 0x1a38cc719000d 0x1cd402540078e36 0x1cce399804a8e37) (w 0x17a025c7390095 0x1d1c044405f8e86 0x1cd63a981068113 0x4ba083c755020d))) (q (q (w 0x1d640b4412f8eae 0x1ce63ba827682d3 0xe1a13bc77704ed 0x201c35143878f3a) (w 0x1d1e40286a28e87 0x1a8a3a9c8090d45 0x1f343df46a39016 0x1d5e3e687c68eab)) (q (w 0x1e1a083c7cd020d 0x1e6c09747598f36 0x1dd641887c0825f 0x1e12044c8310111) (w 0x20943e14777904a 0x1e1e41288028f0b 0xe1a0b4c81502d1 0x20543a34387902a)))))) (q (q (q (q (q (w 0x1dae40e876a8e8f 0x1eba3b6c81f0ed9 0x207c39c479b903e 0x1cb6406872c8e73) (w 0x1d6a3a4c80d0e91 0x203438a475b901a 0x1c5e3f787168e2b 0x1eca38dc7ef0e35)) (q (w 0x1f2438c479d8f92 0x17e3e4805e8e33 0x1a3afc78f0ebd 0x1e3c02540078f1e) (w 0xbe01780148097 0x52032c0650029 0xc400a402d805a 0xce01980148063))) (q (q (w 0x52030c0610029 0x21cc00a406380c6 0x1ebe43f80148f1f 0x523d9c8790029) (w 0x21dc00a47bf9126 0x1f0e44380148f83 0x523e3c8950029 0x227400a47c9914a)) (q (w 0x1fbe45080148f9b 0x52401c87b0029 0x222400a48059106 0x20264468014900f) (w 0x1b200ac8990029 0x2c03640098012 0x36006806c8017 0x5e0378025002d)))) (q (q (q (w 0xf2012c01d007d 0x74020403d803a 0x10611b807a807f 0x1e3a00ec01d0059) (w 0x21243d7402d907a 0x1ee42187b280db 0x1f023c7c85d0f7d 0x213c3e147af907e)) (q (w 0x1efe42f87c68f67 0x1f323e0c86f0f91 0x21ac3f747c390ce 0x1f2642288028f8f) (w 0x201a3e6c84d1009 0x215c40447ef90a6 0x5643180149007 0x5a402c17d1401))) (q (q (w 0xa740c981bf098a 0xa1c3bc835e802f 0x9b4188829d0326 0x5441548366900f) (w 0x179c10985ee9013 0x2036208839a9017 0x2056188829d06bd 0x62240ec5ad0d65)) (q (w 0x207e13f827d0436 0x202c0294825813e 0x12ba418c4e70a36 0x202c3118435086e) (w 0x202c311483d8bce 0xc42d2483f8bce 0x13c07b48438066 0x25b426288e0908b))))) (q (q (q (q (w 0x209600788249093 0x235a426c4c31005 0x17a2427c4c309a6 0x145c4184853841a) (w 0x124435348319172 0x12ac08c84a490af 0x217429584a490bb 0x15dc2bc801490bf)) (q (w 0x219e281896490c7 0x21ae154829d1199 0x21ac473829f1195 0xfe03b803e90d7) (w 0x1de353816f04f5 0x2122437c1410189 0x13444a74849909e 0x134c469487391c2))) (q (q (w 0x302267c873099e 0x15dc35348738282 0x1a342f34877891e 0x1842a948798d12) (w 0x1a42a6487b80ca 0x15e4353454d8aa2 0x8400f827e8aa3 0x19cc0338552803f)) (q (w 0x2c2448b402188c2 0x1b5a43fc8ff130e 0x17e44c448838646 0x15942bf48878bfe) (w 0x2402446c7bf1113 0x15fa449c91914ea 0x22665a088958bf2 0x3da44ec889131d)))) (q (q (q (w 0x189c2e748a1827a 0x2444568890e914b 0x17e44c74a6b9106 0x2da244ec89d14e3) (w 0x240a545c6d71106 0x224a546c3130646 0x15ac55848939516 0x1f6229807c9517)) (q (w 0xe6a558c1410185 0x7ea584c45d08b2 0x1ac22c85ef1016 0x2da65d685e69667) (w 0x2e560fc8bad0bd1 0x25f20d3c1a70b49 0x4f407c4bc18a06 0x2f262fc890e978f))) (q (q (w 0x2f2e15382a51195 0x2f2c47382af1199 0x29c180827c9797 0x11a4233873c979b) (w 0x18760fc861c979f 0x2f46229845d07e5 0x17aa5e9c50312f1 0x9b41434bd583d6)) (q (w 0x25c4298897c97af 0x14d429c896497b3 0x1d444d84bd997b2 0x2f762b1896697b7) (w 0x28625efc56312b1 0x12ec4b24a198ac6 0x2f8e00387aa97c3 0xea601584450752)))))))) (q (q (q (q (q (q (q (w 0x220c5f2c7871065 0x2fa625d88f097cf 0x1b2436683071379 0x2f6e5ed80e297d7) (w 0x2fb648e84bb123d 0x1dd43f28a990ba1 0x2fc625d896e97df 0x94c4034bf392c2)) (q (w 0x26f450a86ca900f 0x2fac291852117eb 0x2fe607089c297ef 0x1cf25fdc26d17c9) (w 0x25ba5fec327064a 0xc8c1444bff8986 0x300e392883a9803 0x1cba602c4bb16f1))) (q (q (w 0x37c4d94c078f5a 0x2a2a604c48b0912 0x94c4044c0b8326 0x303e129835e981b) (w 0x30460c8818d1365 0x1cf2609c4d111c9 0x238a39ec8c11122 0x28ca60ac95109a2)) (q (w 0x1c52519c3130556 0x14642544c178916 0x2344504c19891a 0x14c4f284f91837) (w 0x2cec5b18c19022e 0x1b34364821f091a 0x116459f4b3b8a32 0x30764de86ca96c7)))) (q (q (q (w 0x2fac28e851f17e9 0x1b241a984f497eb 0x14e44b743538d9a 0x13e460d84ac983f) (w 0xc1c50a89e5086a 0x27962fd85d0860f 0x11a433d4a158aca 0x240184c1b8c02)) (q (w 0x4dc1bb4c21801a 0x309623e87469847 0x17a2613c0ad1195 0x23c2614c57903de) (w 0x15944b44c2b8a72 0x30be3178936985b 0xd82618c4bb1265 0x8cc0de45598ab2))) (q (q (w 0x35c27a422b8456 0x30d62b2898a9867 0x70603780730381 0x245a560c8011581) (w 0x7ea61bc9410622 0x14e45764c3982e2 0x120424187109877 0x1c4e2b48712987b)) (q (w 0x1b34246830706a5 0x1d0a183c5190d92 0x130c44d435393b2 0x310629c896c987f) (w 0x1f0a621c6391305 0x2c03d4c458016 0x31262608970988f 0x20e092808301c9))))) (q (q (q (q (w 0x1ed40258871000d 0x29ec36b40e58802 0x21c608a80d4824b 0x25c25cfc50f173d) (w 0x5441b04c4b8986 0x11d2627c2df189b 0x182c35d4c51884a 0xc4c6274c5385c2)) (q (w 0x30061368c0098ab 0x26c262bc60b1009 0x23ba62cc327064a 0x132c4834c5b8996) (w 0x317e61f888a98bb 0xa4a630c4c31175 0x4f427c4c63834a 0x319e3c284e298cb))) (q (q (w 0x274a634c0db09b9 0x14146344c6b8646 0x31b6242896c98d3 0x13ca637c4950d4d) (w 0xf841d94c6598ca 0x13044a84c718712 0x13e263ac96f18e7 0x13144994c779142)) (q (w 0x31ee18986d698f3 0x24cc63ec4c1125d 0x320629c893298ff 0x24c2641c7a7078d) (w 0x13244a84c319862 0x23b426088f0990b 0x34c0888158990f 0x2fa44774c8981a2)))) (q (q (q (w 0x322e268894c97d3 0x22d2646c4c11299 0x13044454c8f8982 0x2f3e03a8bce9923) (w 0x251c649c4c112c9 0x325e29c896a992b 0x190c1df87df14b5 0x1f7e2468bd8877f)) (q (w 0x1aca64cc50f12a9 0x312c4cc4c9b8b66 0x327626589629897 0x157a64fc48d0951) (w 0x9344d84ca18f96 0x254a126c7310292 0xc4c6264c499892 0xe2c21383b2989b))) (q (q (w 0x15bc0c6858e9947 0x32960c98bd68adf 0x329e154815106c9 0x293c2ff81b71401) (w 0xb8430386ba836f 0x144c17186bc85c3 0x32ae0dc835e9953 0x1aca656c2a918a9)) (q (w 0x18a436a4caf8b4e 0x32ce3fb867a9963 0x1b5265ac3a51541 0x19fa192c3250c6e) (w 0x19ea65bc07500e6 0x1f543a14cb98ff6 0x32f62b287469977 0x32fe5508a5915a1)))))) (q (q (q (q (q (w 0x1b4c568862f12fd 0xe4422b83d09983 0x331623e88ee9987 0x136a663c7591059) (w 0x2ff2664c8210eea 0x20a2665c50b0a1a 0x80c0f14cb99972 0x98434d41e382c2)) (q (w 0x333e23f84dc999b 0x1292668c5450da5 0x19342ce4cd3873a 0x2c006802e99ab) (w 0x271e2b589c699af 0x26c24fecbcd13f9 0x19f266cc449025a 0x8a45278cdb8fb2))) (q (q (w 0x8a631785ff0462 0x414114873119b1 0x1aec36a820b0746 0x28042bf8a570d72) (w 0x1fd43e98a1f1422 0x158c2ff87f90fee 0x19ea1d1c02b0c5e 0x18bc2ff83a307be)) (q (w 0x15fa1d1c3c11176 0x20dc3e987fb07b6 0x17fc1d186d3106a 0x5fa1d1c62f0ac6) (w 0x4141edc7370eba 0x32dc105815f0842 0x293c0db86b90d76 0x1fec500857f14ae)))) (q (q (q (w 0x20dc3e98ae3143e 0x158c2ff88351066 0x14e41e341b78c5e 0x1ae266ec44906fa) (w 0x15fc3ea88290aae 0x19ec38e87ab19ba 0x4b42b185ff196e 0xe8c01586d50452)) (q (w 0x18bc0db86d30892 0x1e8424d80388453 0x12cc1e34cdd8842 0x1ae41be8cdd0f4e) (w 0x1fdc3e98a1f0afe 0xe8c22482290ff2 0x6dc36985630bfe 0x155c33d42298c5e))) (q (q (w 0x16343938ae30ff2 0x18bc0db86d30452 0x3020dbc5ff0ac6 0x32ec2bf4229869a) (w 0x1c9e20d80388747 0x2b5a65dc34505a1 0xd9a417c6d9105e 0x1fda0a5c2e70296)) (q (w 0x15fc56b8cdd947a 0x15fa66fc5650c52 0x33862b086a519a6 0xb4c16b823f1751) (w 0x8b40b281e09753 0x8b616f880682cb 0x338e169821105b1 0xf5a672c4bb12c5))))) (q (q (q (q (w 0xc2c0294ce78712 0xf144d94ce98612 0x29413e4ceb8786 0x33be09b815899db) (w 0x2082678c45909f1 0xe844e14cf39002 0x4cc0ac4cf5874e 0x205267bc0d501a2)) (q (w 0x94c0de481584a6 0x50c09e82d499f3 0x1f463e886aa99f7 0x1f0a67ec319050d) (w 0x7dc2f44cff909a 0x93c5d3867c9a03 0xd94081835e9a07 0x2e8e1938ba29a0b))) (q (q (w 0x341e187852f0ddd 0xb42684c2ed05a1 0x13ca685c33505e6 0x1e241744d0d8a96) (w 0x27041454d0f8e36 0x344e3c0828a9a23 0x111c68ac37f07fd 0x346626987ae9a2f)) (q (w 0x12b268dc71b0f11 0x4ac36b4d1d891a 0x1cea095c3290512 0x1c0c51c43298c7e) (w 0x4ce09980c49473 0x347e0fb834705b1 0x17a2690c24706ad 0x7dc16c4d23847a)))) (q (q (q (w 0x349e28386bc9a4b 0x34a613884830f0d 0x34ae37d833b0dd1 0x1aec696ca1f0f25) (w 0x90c0d74d2f86be 0x1bbc34486ea9a63 0x48409186d69a67 0x19942a486ee8247)) (q (w 0x34de23085e69a6b 0x150436b4d3989e6 0x34f631c86d49a77 0x348e0d782451a45) (w 0xcb269fc1b70029 0x4e4060432d8f16 0x182c17286ba8f17 0x350e37986e89a83))) (q (q (w 0x34026a2c65f0dd1 0x270a6a3c5710cc6 0x2016500880502f6 0x167e2b8864d0b3d) (w 0x9f24e1c5710b49 0x352e3668d498232 0xc2c42687c30dfe 0x200c26387ae9a9b)) (q (w 0x12ec3f74d4f8f66 0x11ac5b04d519006 0x16e43c787b30c5e 0x289c0ea806d0b5e) (w 0x9f413d810b0312 0x1f046a6835704d2 0x17c40308063003a 0xc2c30680150c2a))))))) (q (q (q (q (q (q (w 0xa5c3e4802d137a 0x353600f802f0062 0xc2c6a686f11a95 0x33fc00f802d137a) (w 0x94c65387ae805b 0x353608780f89a97 0x7ea6a9cd190f85 0x18942d24d55841e)) (q (w 0x356608680f69aaf 0x9a243dc01f10f5 0x109c2094d5b842e 0x357e2a086d29abb) (w 0xeca6b0c0a70951 0x43c16a4d63886a 0x7c4e54d658236 0x26f600f89bc9397))) (q (q (w 0x14a4e4c01f1391 0x7c4e64053803e 0x1c0600f8700939b 0x28ea510c01f1441) (w 0x7c5484a3b803e 0x2d4e00f8b529523 0x2d6a5d6c01f1759 0x7c4214b5b803e)) (q (w 0xce00f80329087 0x192018c01f0061 0x7c0174065803e 0x18600f8060805f) (w 0x2da2418c01f1061 0x7c0314b69803e 0x187600f861c80c7 0x2faa5cac01f1729)))) (q (q (q (w 0x7c1834beb803e 0x308600f8c20860f 0x2fd2544c01f1511 0x7c5fb4bf5803e) (w 0x307600f8c1c97ef 0x33a266bc01f19ad 0x7c4fe4ce9803e 0x259c652891e803f)) (q (w 0x64c05688da93fb 0xa264fe82870512 0xa4c14b813f0181 0x3400487ae994b) (w 0x2a4a454c8a90016 0x1c52678c48d19e2 0x161a6b3cd2904de 0x24526b4c01b0032))) (q (q (w 0x2d2649f892b1692 0x156641687250ab1 0x15662ac85550d79 0x2c004800d0f91) (w 0xc2c36648af915e 0xbf451d4d6b937a 0x2f6a6b6c6cd0d92 0x138c26d81270202)) (q (w 0x2f6e2448c168203 0x305e21b811b00a5 0x1af430282e30e5d 0x87c02946058d72) (w 0xbd417b80529adf 0x35ba6b9c27b1ae3 0x35be13f827b022e 0xa526bac1f90bd9))))) (q (q (q (q (w 0x24926bbc2971a62 0x35e6480892d1816 0xb426bdc5f30b9d 0x98c34b4d7d85f2) (w 0x6240e183709aff 0xb4416981710212 0x13419782830526 0x360408589b89b03)) (q (w 0x2942544d81865e 0x34c04580c49b07 0x1c5c13b4d8581aa 0x12145f28d3a84ef) (w 0x1e1c3bd89d28e2f 0x361e1c78d6297cb 0x2a726c4c38f0765 0x33742bf4a9d8a1e))) (q (q (w 0x362e23583a50cf6 0x143c3fb8a1f1625 0x3d427c4d8d96aa 0x36461c783b69b1f) (w 0x2c4a552c1791549 0x34b41b04d938a1e 0x365e29c87209b2b 0x11b254dc5ff1535)) (q (w 0x182435c4d998f72 0x36762fc85809b37 0xd7a6cfc0f505ad 0x17c433c86cf05b6) (w 0x36861ca83d68cf3 0x13ca6d1c25306cd 0xb7c35d4da58822 0xdc1548a729b4f)))) (q (q (q (w 0x275624a89d4806f 0xd5a539c4930d4d 0x2ac14a4da9852e 0x181c128867c9b57) (w 0xb9c28a86bc8c0f 0x143428587308a2b 0x36be2da86b29b5b 0x29d26d8c60d0d91)) (q (w 0x36ce2818a7d0a6a 0x2eee3148bbb15ad 0x158c0c98a070b1d 0xaac3554db58632) (w 0x36e60b581889b6f 0x140c54f4dbb8526 0x2a9c55285809b7b 0x1b5a6dfc5f90aca))) (q (q (w 0x1b6a6e0c53d063a 0x8c45b94dc395ca 0x8c639d86450daa 0x1602540c6551501) (w 0x2a6a0afc56902be 0x371e1d28dc58a1e 0x2d4a6e4c3ad0949 0xfd26e5c00f02d6)) (q (w 0xcd43744dcd8b72 0x193c6e8c6fb1b9f 0x37560528bb29ba7 0xa026ebc19b0525) (w 0x7e42f44dd9814a 0xbae68d82ea9bb7 0x62268dc2f90d9d 0x158c54e4ddd82da)))))) (q (q (q (q (q (w 0x377e37c86ac953b 0x20526f0c0a504fd 0xd141494de385be 0x379e1cb84129bcb) (w 0xd7a6f4c5030ecd 0x9f414982db061e 0x2c8659082929bd7 0x1b326f6c33b0525)) (q (w 0x2c6104def85e6 0x290e45c8a429843 0x210a6f8c09d0129 0x22e4004800d0016) (w 0x1e2e048878a9087 0x1f32541ca831085 0x22e40058009001a 0x24006878e9be7))) (q (q (w 0x35526fac8b90016 0x8f461c4d5582da 0x1c9e1bf87269873 0x35d24e1c65f1385) (w 0x15d40d34d758af2 0x33660158cd8834f 0x2cca55fc56b157d 0xe0c1d44b3388c2)) (q (w 0x35ee2b28d7a8753 0x304239ec85b0e79 0xac6754c118052 0x359e34f8d6699d7) (w 0x1496292804f0a51 0x14a6336806b0cdd 0x19b645c810b00a5 0x337a337c5c51131)))) (q (q (q (w 0x2e7c35c48998be6 0x25a4327896a99bf 0x30826fbc5f90bfe 0x37e61228c219172) (w 0x27b26fdc03b03ad 0x10b41db4dfd827e 0x1f1a6ffc3f107e6 0x22e4005800d0012)) (q (w 0x380e12386709c03 0xd2c702c6670dd1 0x38260a08df89c0f 0x2bd2705c19f0525) (w 0x10cc296435386a6 0x2a5c27d84f3021e 0x113c212826a9c1b 0x62c12581ce9c1f))) (q (q (w 0x384e26489489c23 0xf8e1f183e50871 0x25741f2c5631535 0x158c2bf4e1592b2) (w 0x22e40048cd69c2f 0xa7c1888c4e99af 0x386e04880f69c33 0x14b270ec5ff124d)) (q (w 0x43c07b4e1f809a 0xd3a710c4fb09e6 0x33cc35c4e23827e 0x17fc713c47d1c4b) (w 0x24c449985630a1e 0x1052714c9371276 0x9b47124e2b8852 0x22562b288949c5b))))) (q (q (q (q (w 0x31ea717c6391b69 0x38ce6d38e3194f6 0x41a4f9c63913e5 0x26463482e30ab6) (w 0x1c4410083ff01c2 0x26c43b6879b187a 0x80c2338225179e 0x19ec33e83a102c2)) (q (w 0x159454d8aa90b02 0x209c3e9882b0bf2 0x27c441087750ff6 0x2a7c41487eb13ea) (w 0xfdc4f840998a1e 0x38d657c8a9e820f 0x38de3c388330db9 0x369a71cc19d03a5))) (q (q (w 0x174271dcb1914f6 0x5245e74e3d83b2 0x39607e80e49c7f 0x29d207ec20d04c9) (w 0xa3a720c6b914f6 0x3142721c32304da 0x196c373444f889e 0x1d6c5e18d0298a3)) (q (w 0x340e39787330e76 0x39160c9819502fd 0x3612681c2511a05 0x3b416b4e478076) (w 0x386e09c8e1a9c93 0x302725c66b0ddd 0x16bc2ce4e4d8022 0x115c1c884129c9f)))) (q (q (q (w 0x394e38188229ca3 0x39564ec88371875 0x2fd645c86ff17e9 0x35ae45c8d6b0d91) (w 0x147428f8ce91839 0x8fc0fd451f9172 0x395e2f385eb0af2 0x2c004800d00d9)) (q (w 0x9040fd4e599172 0x13e272dc5ed0bce 0x370c5274e5d8a2e 0x2b945b94dc38c5e) (w 0x359c3994e5f8db6 0xa1c300860306fa 0x270450085830b26 0x1d8c3b08a3d1406))) (q (q (w 0x9ec4b08179037a 0x21a42b1819319da 0xb6c68288c7113e 0x94c65388e306be) (w 0x1d860a18bae837b 0x16723b1c10f1c35 0x22e414b85a11bfa 0x22e40068c46913f)) (q (w 0x311e2878a9e975f 0x369a6fec0a104f9 0xa0a62acc551a5a 0x398e10f8e61843a) (w 0x86c732c11b0619 0x33b413f801f1ccf 0x22e46b8401f9172 0x2aac34f828a9ae3))))))))) (q (q (q (q (q (q (q (q (w 0x24ea734ca031382 0x12b2735c9950632 0x39b63528435086e 0x39be3748df90535) (w 0x22e42a4854b1685 0x22e40068c449687 0x33a473086ca988b 0x15946ce4e719172)) (q (w 0x39ce052801e9b3b 0xba73ac11319d9 0x123c248827f0306 0x146c28b80529cef) (w 0xf3c5214e799172 0x2a0632a8a810b36 0x26d273dc3cf0b45 0x35324dac4810906))) (q (q (w 0xb5c1688d4d8276 0x272e45c89ca9cfb 0x27224dec8b91379 0x22e402949c99172) (w 0x27b645c89ec80a7 0xf2012c8b90049 0x22e44e6403d9172 0x1c0645c8700939b)) (q (w 0x28ea510c8b91441 0x22e45484a3b9172 0x2cf645c8b3c9523 0x2d6a5d6c8b91759) (w 0x22e40064b5b9172 0x2645c8008801b 0x2da2005c8b90015 0x22e430e4b699172)))) (q (q (q (w 0x2e5645c8b948c3b 0xc1a5f5c8b917d5 0x22e454443079172 0x2cee45c8b3a9513) (w 0x30725fbc8b917ed 0x22e46744c1d9172 0x35b645c8d6c99d3 0x35ba6b9c8b91ae5)) (q (w 0x22e460b4d6f9172 0x305e04e84a89173 0x39fe32886530011 0x191e36a844d0c8d) (w 0x235c740c2ed19d9 0x3a0e15082a71266 0x299447882ab1265 0x23c2742c16b0336))) (q (q (w 0x2944998e770556 0xa5c1498ca5065e 0x124424788031d0a 0x3a1e19782929d0b) (w 0x3a0e7428e831211 0x17e445e4e858d56 0x9ea744c565154e 0x123c401816d05f2)) (q (w 0x1bcc6b64e8b8922 0x3a2c6de896e9adb 0x12344b281f912d2 0x287c248848f1006) (w 0x2e32745ce851022 0x36f44b485e90be2 0x2e5a6dec9650d4a 0x37dc00586bb0692))))) (q (q (q (q (w 0x2e5e6de865b0cba 0x5e42c3839d095d 0x4ec07c810b0502 0xb6c27e82d705a2) (w 0x25ac2ff86bb0d72 0x123c401848d172e 0x204450f8a3d0922 0x1a025cbce8b1d0a)) (q (w 0x155c29b8b371a06 0xfdc27084e30a02 0x2d9437080fb13ee 0x1b3c36680d701f2) (w 0x215423d8e7d05ae 0x12344b288bb1116 0x25ac68589331d06 0x2c21d83451212))) (q (q (w 0x124424788030692 0x1e1451e82f9068e 0x270440b87fb1022 0x2e5c4b78e85101e) (w 0x25c25745579d16 0xec40a785050e6a 0x9441278945179e 0x189433d867d08d6)) (q (w 0x3e45ad86ef023e 0xbec06b8053178e 0xb4416c82db05fa 0x222c42a84910aae) (w 0x1fec51a848d12ca 0x342c4998e85102e 0x25ac7458b9712de 0x2a3c3708d7c8aaf)))) (q (q (q (w 0x25a42f48d750cca 0x25ac2ab85f10be6 0x123c401848d0d4a 0x2e5c4b78e8b0922) (w 0x2a4417d8b5a8aaf 0x25bc2ab86f31ada 0x2d9c4b34557972e 0x25a407c86390272)) (q (w 0xb4416c861d05fa 0x1b4c484830f0c4a 0x24cc5ec8a75142e 0x123c40186a51442) (w 0x25c424689650922 0x4b42a282308e6b 0x193436a86d312ce 0x14342f4872f0c4a))) (q (q (w 0x25a42f8860b0c12 0x215455386bb0d7a 0x1b5a118c8bb1116 0x2a3e168830f0fbe) (w 0x1cd44b7823105b6 0x27644088a1f0d4a 0x3a144078a11102e 0x25c424689651d16)) (q (w 0x2a3c4b847358aae 0x87c2158622951f 0x1a944fb85e91396 0x26c43b68200972f) (w 0x151c2a2867d044a 0x17cc56886290ba2 0x28fc4b74bc78aca 0x242418c893305e6)))))) (q (q (q (q (q (w 0x19c09c867316ce 0xb6408680f900d2 0x2e5c31286d5061e 0x2a3c16d8bc712d2) (w 0x155c4b8873512d6 0x259445d888b1d16 0x123c401815d091a 0x1f9c50f82b10922)) (q (w 0x284440b87fb1022 0x14a179ce85101e 0x14a2abc2fd05f6 0x3e2177c2f105de) (w 0x1cd616882d70692 0x3e251fc0a70501 0x3752547c2d70276 0xd8446b89a3028a))) (q (q (w 0x235a5b3c313189a 0x2e5e156827f014a 0x36dc478818316ce 0x20d441d8a350e4a) (w 0x25c416d8313142e 0x123c4018ac50d9e 0x2594179891f0922 0x2b165108933091a)) (q (w 0x127c0c283090501 0x123c4018ac516b6 0x28cc4b84ac58922 0x60c3798bd911e2) (w 0x148c6748a3f0d9a 0x24cc56286171476 0x124424788031442 0x2b1624682f3123e)))) (q (q (q (w 0x1cbc340841f0b0d 0x341439d867905ba 0x1c9419286d506be 0x151451e87fb1422) (w 0x205c407881b0a8e 0xc4c3558a331022 0x242216ec2ab04a6 0xb6c13c88151bd6)) (q (w 0x1e8c3f8467984a6 0x11ac20f864b0072 0x159c2b2822b0886 0x2b5c34085871402) (w 0x19e436785f10b02 0x28f43fd87230e4a 0x5e440888171036 0xaac16e86ab04a6))) (q (q (w 0x22ec44588550932 0xbcc48f848d12ca 0x5ac0bc8ac512d6 0x60c478818516b6) (w 0x8ae248848f1006 0x15944b48bcd1379 0x235a16ec5f10fa2 0x1b3c16e82af19da)) (q (w 0x23c411589330606 0x200c0c2818316b6 0x8ae0bc8491091e 0x212216ec2931211) (w 0x9fc3548443814a 0xc3c50b422b8456 0x7d60fa800a8acf 0xaac4788183172d))))) (q (q (q (q (w 0x192e248848f1006 0x12344b28a2f1419 0x25bc179891f05be 0x19e6499864b0456) (w 0x25943f8c5ff1719 0x2056115896f091a 0x25bc246870f12c9 0x37dc374470f8456)) (q (w 0x172c4b44a2f8df6 0x14bc22c84db0bce 0x204437387850f0e 0x2c13686ab0cb6) (w 0xcf419d833f1212 0x140c5c685f1145e 0x1a94387896b0df6 0x1244247880308f6))) (q (q (w 0x12344b282f3123e 0x172e33c822b12de 0x9ec19d81831795 0x2e3416d8a2f19da) (w 0x200c2468965141a 0x8ac4b78491091e 0x269a2e5c5cb0cf2 0xa9446b88f1014a)) (q (w 0x12442478803054e 0x172c40a896a854f 0x235c0528a948b97 0x1c3e0cd88f1055e) (w 0x242419d88158526 0x209c51a86ab054e 0x123c40186790b96 0x1c3c40145cb8922)))) (q (q (q (w 0xa9c4848491091e 0xf3c6ab86d48cf3 0x227c41085c31422 0x6dc2ff89670d76) (w 0x33b405282db1cee 0x8ac4b786a90d4a 0x329433a85cb12e2 0xa4c18782970922)) (q (w 0xa4c19c83370016 0x200c15389090cf2 0x1812387c491091e 0x151c39d89b11b5a) (w 0x287c17086d7089a 0x203c50883251022 0x332c39d86048a8f 0x3342170c32705c2))) (q (q (w 0xc942a382e10c6a 0x20444078a1f1422 0x192c387893285c3 0x222c42a82e10d56) (w 0x247c24689651176 0x25c4115896f05e6 0x205440142e18b96 0xa9c4848491091e)) (q (w 0x33b416d8a0c864b 0x12344b28679194a 0x2424248822b12de 0x284450b42a7854e) (w 0x12344b282a71042 0xc9418785cb12e2 0xb72192c6ab054f 0x25c436a89b7061e))))))) (q (q (q (q (q (q (w 0x25942b3829285bb 0x28442e58971091a 0x191a193c325101e 0x2e9c3c3858b0aca) (w 0x9b4191812b050e 0x11ec16e83271212 0xbcc48f88bb1116 0x204417085cb12e2)) (q (w 0xc9440789c11422 0x9ec16d82308257 0x1a94095817102d6 0x123c401848d12ca) (w 0x25c4115896f0922 0x287c170896b0b96 0x284440b89d91022 0x4ae1538325101e))) (q (q (w 0x1b24115c61719d1 0x60c13d42318d9a 0xb761298ca6854f 0x2a2a170c6ff17ed) (w 0x2822179c6390e42 0x148467443258b5a 0x2d1a193c6cb0d92 0x8ac19345478b66)) (q (w 0x66c018422b9522 0xbec5d54567994a 0x124c24a878e8b17 0x18164058c388b97) (w 0x14a323c6a50bde 0x192e27980ed0816 0x13d233cc48d1526 0xbfc029464b8c96)))) (q (q (q (w 0x1a3411042ff8602 0x186c110470f8d26 0x3e4207870f02b6 0x1c86035806900a6) (w 0xa5a270c50709c1 0x196c66b48158346 0x1ba24e0cb450dd2 0x19041944a17867e)) (q (w 0x179c0ba81fa8653 0x43c1694a2f8bd6 0xdcc21b821900a6 0xd143774ac58dfe) (w 0x2d9e0c48282968f 0xa4a5cbc70b0dcd 0x99a5d3c1ab0696 0x6ac5414bab842a))) (q (q (w 0x287c5c64a838b3a 0x2a40268188978f 0x8541344c4d96a6 0x1e4a134c1d503a6) (w 0x287616f8c4f143a 0x1d9c16184fd1865 0x313e38586ea9867 0x34004800b1005)) (q (w 0x33461298b709997 0x335a681ce3d05a1 0xa5a685c6630cc2 0xce4521833719ae) (w 0x50c123800a9aaf 0x343e04d6d88c2 0x11841238dad8012 0x8ec34d4dbd8286))))) (q (q (q (q (w 0x37de19782d29bd7 0x39ea6decd6d1b79 0x13f42524e3d8cd2 0xd2c1a6800c9cf7) (w 0x3a161c784a49d07 0xb0a745c65d1a85 0xaac6074cc7998e 0x2fe606d8bf8981f)) (q (w 0xa0a71fce3f06c9 0xe7473d4e8d830e 0x3a4632f86ee9d1f 0x335a71cc1831c71) (w 0x13e2749c6510ca6 0x3a562468cf1167e 0x3a5e18486190d95 0x2734182832f06e5))) (q (q (w 0xd4e2b58352860b 0x163a6d6c00b1b59 0x369274cc1910c7a 0x283c3554da58926) (w 0x4e416c4a0f96e6 0x35c47244e9b827e 0x17a43078bad1c93 0x3a7e21b85e69d3b)) (q (w 0xed421683e108c5 0x3a86279848d076e 0x1234279845b0dcd 0x1d063a089a10a92) (w 0x3a8e27b82cd0d9d 0x3a8c20185570d9d 0x255426688d69d4b 0x12ec26288d49d4f)))) (q (q (q (w 0x1b843584ea79d4e 0x3a943a08a971d42 0x1c82750c0130a92 0x5bc6c486e70b72) (w 0x13cc353840308b6 0x123416782cd01da 0xcd40078ea119e2 0x1c862a48ea50e82)) (q (w 0x264c4cd8cbf1319 0x3a8625d896a8e83 0x2642752c8870b0d 0x2662754c96b0986) (w 0x28444d1898b1962 0x3a967548ea50f9e 0x5e475289a3132d 0x170c2ba819d02ee))) (q (q (w 0x29642bf4ea58b76 0x1a9a756c6d71d57 0x21bc0694eaf8aea 0x8840d4815b06d6) (w 0x3ac62ba800f02ee 0x1b5c41a87d30b0d 0x212475881791896 0x221c297830f0b62)) (q (w 0x16f40c08d728b0f 0x1d041878ea50b0e 0x3a941f583b100a6 0xe746ba84f30a5e) (w 0x1234390806b061e 0xb3436780ed059e 0x36122c3c9a119e2 0x5dc0ad836b0352)))))) (q (q (q (q (q (w 0x15d403580690442 0xdac0b585a486d7 0xdae2d885751092 0x116c1b582a70b79) (w 0xecc076805307d6 0x161c22b80130806 0x268467882cf059a 0x35d4294846286d7)) (q (w 0x3a86750895c8b0f 0x3ab4672cce512e1 0x14bc443830f1d4b 0x296455e4ead9682) (w 0x25bc4c685f30afe 0x346c758c9931336 0x16b42c38b411d5a 0xed42168d7507c2))) (q (q (w 0x4c1ce83b7152e 0x25322c3c36b0e42 0x2622756c9810782 0x3ace4ca898105e6) (w 0x26344c28e5508f1 0x56a75ac99b12de 0x56e035822114ca 0x259a64bcc971329)) (q (w 0x3ae60db8eb78a72 0x397a60fcc1f1335 0x2b540ad4e5f8326 0xecc02985b902b7) (w 0xb3c00984f30806 0x123467882cd01da 0x27ca75dc36b0b0e 0x26044c4896b1d5a)))) (q (q (q (w 0x2d524f9c887132a 0x263c4c3889d19ba 0x3aac6604cdd92a6 0x2d0444389f319ba) (w 0x254475a899293e7 0xbca4f9c9f319bb 0x56c0294eab8326 0x35d44f985b90762)) (q (w 0xe7475d852f08b2 0x1b3c07682cf0e42 0x12347578cf1059a 0x1a6a0adc36b0b0e) (w 0xed21b5c2650e0a 0x56c00989a10b66 0x161e066884882b7 0x19ba390cc431315))) (q (q (w 0x260c4cb8d3d14b2 0x110c2544a599316 0x212275ac48d1887 0xb3413d4ebb81a2) (w 0x1f3a75fccf11d7b 0x64c05682a31cd2 0x245c47283c10cde 0x263c4cd8971130e)) (q (w 0x3afa734c95311fe 0x56e0ad848d15aa 0x3a9256ac54909ed 0x2d0437f8eb1110e) (w 0x14bc2308e570d62 0x26842d985ad09ee 0x14407b8ad506aa 0xedc54b83b5009e))))) (q (q (q (q (w 0x4c007830f073a 0x3a960ad806b00d2 0x256275fc2ff04f5 0x2e5a760c95b05e6) (w 0x11f44b54ec38676 0x15ac2c74ec592ba 0x11e43ec8b549d8f 0x2a86550898c9d93)) (q (w 0x264a765c8870afd 0x12a2550cecb1542 0x33c4765c0f70216 0x12340ad8069001e) (w 0x284469e415b9d4a 0x253c260896c9d4b 0x42c07b4ecd9346 0x29c0c280529d9f))) (q (q (w 0x6dc4934ed19d7e 0x2a76ac9231da7 0x5da76bc34d0696 0x3b660058a43047e) (w 0x3b6e0a1813b09ed 0x4c1da4ed99db2 0x60c35885bc9dbb 0x91c371869b034e)) (q (w 0x3dc27b800b0476 0x36dc4cc4edf801e 0x205c36b88ff1282 0x160c3e787d51422) (w 0x2662770cb410a5e 0x1b5c64e4a5994b2 0x14bc2c187cf1422 0x258c623898e993b)))) (q (q (q (w 0x28444148cc11336 0x3b8e2c187cf0faa 0x3dc27b8edf0aa5 0x3b6c0278ed9001e) (w 0xf8400983b7152e 0x3b660ad8edd07ce 0x3b76123823f0bd1 0x1b5464b862f1d6d)) (q (w 0x31dc2794edf8dae 0x1a941db8a97009e 0x31de009800f1db2 0x3b6647f8db71281) (w 0x3b964788db71265 0x256447786291b69 0x256c483893112ba 0x1f3c50189c69dcf))) (q (q (w 0x265448b889d0326 0x23fc4cd8987131e 0x25fc44c89369dd3 0x34f44c44eeb9302) (w 0x3bac47a4eed836e 0x160c3e78a111dda 0x263475289849dd7 0x2d042c18eeb0f9e)) (q (w 0x26842dc85b31dd2 0xd040bb81a702f2 0x290c1238331068e 0x3cc16786a50016) (w 0xc3c75184f709e6 0x3af427c4ea59aea 0x3b840bc81770d4a 0x327275ec30f1aea)))))))) (q (q (q (q (q (q (q (w 0x296475e81cd02f2 0x346c6ba8b41061e 0xd1c19881f31486 0x32760a1800b0476) (w 0x221c4c685f31325 0x20d43e98aa09d7b 0x14bc5a08ee90dae 0x32742dc85b31a36)) (q (w 0x2c1a38341034e 0xf8475281431ada 0x2a5c1da8d7507d6 0x56c009830f073a) (w 0xd2400541a798ee 0x3b2c74a4aa1868e 0x19c0d3848d001e 0x32762bc8edc98ef))) (q (q (w 0x1f4c6ce4c7798ee 0x3a966018cac9adb 0x1ac2765c4d311c9 0x3ba619b8ee18e0e) (w 0x3bae0a1813b1525 0x69c7758c770015 0x6141104c7782b6 0xb3424680769ddb)) (q (w 0x327463b81a71d2a 0x56c0d38eeb0016 0x13c028830c82b7 0xee40088844834f) (w 0x22744cd4c77876a 0x3bbe2658960993b 0x2a72778c1b71321 0x254c4cd898714e2)))) (q (q (q (w 0x221c35d4a7192c6 0x26344df89929de7 0x3ac475c8c96937f 0x12540314eb99682) (w 0xe3c0314ef58926 0x16b45b68ef78d4e 0x19c63b8ef51342 0x3bee1c786a69df3)) (q (w 0x2a5c77a8ef909f1 0x3bf60468ece9df3 0x19c77fc06b0aa5 0x3be60ad8ef89e03) (w 0x266c4ca85651b8d 0x3c0e4b1898f12a6 0x3ac64c685651d61 0x340048845076d))) (q (q (w 0x340048d50908b 0x12540324ad595aa 0x15242798f058926 0x3c1c4228ad49e0f) (w 0x125443d4ad5952e 0x13e427b84931e13 0x16e440f4f0b952e 0x3c2c63b8efd1342)) (q (w 0x3be454b8edb15aa 0x3d477b4ad582b6 0x2a5c0ad8ef509f2 0x64c4e34c7795aa) (w 0x545d78df51def 0x31142d985ad0b72 0x22343e78a03097e 0x1fbc3df85f91996))))) (q (q (q (q (w 0x340048e01076a 0xe741a28f07115e 0x3bea446ca971db6 0x16cc1da8ef98926) (w 0x34fc3e04efb9342 0x1a9c24a85cb0f8e 0x3be41da85ad0af6 0x522e5c88d1342)) (q (w 0x3bec2e5488d8012 0x172e63b8ad502b6 0x3c2427c80f510f5 0x124c27c4c77952e) (w 0x1b8c36782cd18ee 0x2b542e58ea30d92 0x21222e5c15b152e 0x31de1b68ad581aa))) (q (q (w 0x4ec64fcefd193d 0x11d2751c5cb1d2a 0x12a277dc3e7085a 0x18e44c24f099dfa) (w 0xe241e84f0b931a 0x3a967528c7a87a3 0x252c786c4d111b9 0xf461f083d09e1f)) (q (w 0x254a788c5a91d99 0xe2c0324f138982 0xe3c43d4f15967e 0xd142468f178d4e) (w 0x5416e8bae9e33 0x33b42d385af1152 0x1a9c2bd884d1686 0x17e42bf87d70e4a)))) (q (q (q (w 0x38046f987bf0aca 0xc3c1a38f07001a 0x2c2a78dc48d09e6 0x3c6c1ab8063071e) (w 0x1b3c775839d1e32 0x3d478a84f3059a 0x1234751815b1d2a 0xcd478b4f198b96)) (q (w 0x3d478a84f31e32 0x172c2468ea31d2a 0x1ac1a745cb82b6 0x254c25e89709d47) (w 0x3c6617f82809e2f 0x27f648489fd11e1 0x109c13f8efd09ed 0x18bc4934f1b9d7e))) (q (q (w 0x35e44744f1d9246 0x2e844ae4d799246 0x3c7e35e850f12b6 0x24544c28c0b11f9) (w 0xbfc5794f21931a 0x363e24a8d8e9e47 0x395a792c00908b2 0x396a793c24717aa)) (q (w 0x13e41db86a500a2 0x211654b8845001a 0x11846c880511cad 0x211478284f31666) (w 0x3ca654b8edb1e4e 0x26644cb8ef11305 0x18c04f84a89de3 0x3ca424682471356)))))) (q (q (q (q (q (w 0x13d2795c15b0b96 0x2132796c48d1e12 0x3cc60068f2f8012 0x1b8c79886b10f85) (w 0x26ec00680091e5a 0x3ca47758f2b091a 0x3112799c15b0b96 0x362472d4f35909a)) (q (w 0x13e407b804f009a 0xeb443d4d899946 0x3bac799848d1b12 0x36260ad85cb1e52) (w 0x36240048f0919e1 0x3ca4775848d1e5a 0x3626795815b0b96 0x4ec030849509e9))) (q (q (w 0x12545df80089e13 0x1a9416785ec977f 0x18a794c4f309ee 0x13e2795c2471356) (w 0x179c2f586a5059e 0x16cc2d686729e67 0x3cdc2658c449e6f 0x341da87ef00ca)) (q (w 0x3cac79986e508c2 0x2a5c76d8d8f1e52 0x3ca66c485cb02b6 0x17fc0bc870f0029) (w 0x1aaa795cce10b06 0x36146a54f398542 0x16e4431807b02b2 0x205c79c87c314f2)))) (q (q (q (w 0x3cac3eb87d50e4a 0x158c58585df0dce 0x270c45787cd1bea 0xc3c1ce8345066a) (w 0xc400e848d09e6 0xcc33c81f1009a 0x2a4c16686cf1c02 0x369403180651dd6)) (q (w 0x56c2e58d8913aa 0x19479b8f3490c7 0x3cc46224f2b80c6 0x37d40db80150b66) (w 0x1f0479585e90ae2 0x328c3678e0110c6 0x18c03281f1059a 0x275433c8a9309e6))) (q (q (w 0x36242e5815b1b4a 0x218e7948eeb091a 0x362403583470aa5 0x3cae4318f291dd6) (w 0x1f5c6c187251a95 0x5403d85ff0afe 0x21343e185b30b72 0x1b242b1830f1c02)) (q (w 0x290c65189c31bea 0x37cc4d58f3307a2 0xcd437186e50a92 0x12342e5815b073a) (w 0x36244318f2b1e4a 0x332a3ebcf291dd6 0x1b7441a8ae314d2 0x1ecc2b085711bea))))) (q (q (q (q (w 0x36f4167800d0bda 0x3ccc27c862508c2 0x14bc246830f1946 0x154a36eceeb1e4a) (w 0x56c36e83ad00ca 0x218c7958f250b96 0x1f5c7948eeb1b12 0x172e6b8828082b7)) (q (w 0x1b76087813b01ed 0x218e00887d789f6 0x25a26a5c0230926 0x29ca6c4c95b097e) (w 0x56c21980231b22 0x265c54d89909b7b 0x16b42d4870a9dd7 0x13ec07b86e716da))) (q (q (w 0x19c123833d167e 0x146428d848d00d6 0x2b52794c15b1b7a 0xd3419d8ad582b2) (w 0x4ec59f84fa9e57 0x243eb4f3180d2 0xd3a799cf31167e 0x196c6664f359e56)) (q (w 0x1ae45ff4f398df6 0x3bac2bf87d51052 0x15843534f3b9d7a 0x3cd479c8f3b1e7b) (w 0x30414b4f3589fa 0x1a9c2bd8add02e6 0x3ce61a7815901aa 0x116c27d8b6d01ed)))) (q (q (q (w 0x16b479c86f90dce 0xf9c7948f331e6a 0x10cc1ce83b307d6 0x39e428c84a30a36) (w 0x36f42468f3102b6 0x441c587d69e53 0x36f4246815b1e52 0x15842d28b409e53)) (q (w 0x8ec34d8f3a9e67 0x3ce60058f2e9e6b 0x3d065a18f3f801a 0x1b9437181431e6a) (w 0x201c47e4f358a92 0x245449f89851326 0x2a6c00a4f439256 0x3ccc3588f349e8b))) (q (q (w 0x15241e88a431df6 0x3ca40a186e30dca 0x36f428c84fd073a 0x1ac1ac43d182b6) (w 0x1a6c7998f3a9e53 0x90c12383370e0a 0x36144244f358476 0x3d1e79d8ccd06da)) (q (w 0x3d1a7a4cced1091 0x19c79a83511e66 0x18a121c243048e 0x8840c28f33904a) (w 0xd4411d823f06d2 0x16cc2dc8ee90d62 0xe741d983eb0486 0xf4473c851909fa))))))) (q (q (q (q (q (q (w 0x1ac77d843318e2 0x2cfc431815b1b7a 0x56c6de848d00d6 0x90e09a85868477) (w 0x3cc41aa4efb827e 0x3d1e17f827c9e6b 0x12341e884a31e6a 0x8ec0ad84331b7a)) (q (w 0x328c43183b28477 0x91c6f54863891a 0x32726f5c3550e0a 0x20843e98a110dae) (w 0x3af43a086b9104e 0x33341b680d48e83 0x2124766835507d6 0x154c035845308c2))) (q (q (w 0x13f4187839d0e82 0x36f428c8e790946 0x50c29783d102b6 0xda413e47418476) (w 0x1ac1aa86b11e6b 0x8ec0a187410aa6 0x56c6de84a307a2 0x10cc43183b88477)) (q (w 0x311406a8d188773 0xd2c76b81590012 0x15e479943d1869a 0x90a3a0c5b71dba) (w 0x1d04121c34f1c46 0x1d0632789eb07a2 0x1ff43a086fb1999 0xedc28d84a31cf2)))) (q (q (q (w 0x10cc638864f1356 0x8ec1dc83e707d6 0x2a5c6a5474182b6 0x37d41f2801490c7) (w 0x30a44f5ce010012 0x3b5c4f54d198ffa 0x3cac2d68d190cca 0x352e27e834d0696)) (q (w 0x1826dec09500c1 0x91c1214e238aa2 0x90e28c870b0dce 0x18c06184ed0129) (w 0xd3c06a8f2b9e4e 0x20940304f3382b2 0x146c2468c291e66 0x215c0304f339cf2))) (q (q (w 0x4ec27d85510bbe 0x3ccc123834f1e97 0x12346a582430b72 0x90e73c85190a36) (w 0x30a46a5c00919fd 0x2c6a54f338ffa 0x27aa6a5cf330cca 0x16b468c86650016)) (q (w 0x90c19f833d1a96 0x31c427e839d0e82 0x128c1f383eb0866 0x218c1d68e790a32) (w 0x90e0ad823b0772 0x1d0609f813b1b79 0x1d046f58f351999 0x15443a049eb9852))))) (q (q (q (q (w 0x207a68ccdeb0e83 0x194468c83390016 0xd624f5c9eb0ca6 0x31dc6664d199e56) (w 0xd6263bc3511cf2 0x27ac63b86531e96 0x146424685b30b6e 0xcdc56a49eb9cf2)) (q (w 0x15e45de43379e66 0x3aea56ac1ef0016 0x2420784fb1c36 0xcdc1238ad519fe) (w 0x3ba46ab8354866f 0x386c14b4bbd8ffa 0x2b542078d3109f6 0x16b45de82471e6e))) (q (q (w 0xcde3a083370b72 0x91c614801f1a31 0x146473c848d06b2 0x260c2b18eea803f) (w 0x7e77d801e8e83 0x3464358836d1b09 0x12341ac82471852 0x36f25dec3511cf2)) (q (w 0x4fc09d8f371852 0x7c5de806900ce 0xeb412189eb066e 0x146c25185191cf2) (w 0xfac1f38863091a 0x56c2198c710772 0x2ccc006401f8476 0x10cc0118d910026)))) (q (q (q (w 0x33341e8834e8487 0x50c37186e50a92 0x25405d8848866f 0x16cc19b835910f6) (w 0x3d1219bc14315aa 0x20c40048e010ac2 0x50c27e86e50a92 0x355479143598a32)) (q (w 0xd5443d84610bd6 0xf9c19b83590aa6 0x10cc1ce83b307d6 0x128c28d84e909ca) (w 0x50c1218e7915aa 0x56c00f84e71e4e 0x118400642438476 0x139c79382431356))) (q (q (w 0x56c11d801f0286 0x8ee12386e6803f 0x25aa121c0691e51 0x25144b489671b1a) (w 0x4420887d6866f 0x2ae448f43598926 0x179c23086728773 0x130448f43d189ce)) (q (w 0x103c33944e59236 0x20c62f485ed0faf 0x56a431cedd03e2 0x2d0479d49ab8046) (w 0x152433287fc93d7 0x172c10d827c8ffb 0x7c73c84a30866 0x9f200fc15b1356)))))) (q (q (q (q (q (w 0x103c2f5415b9ae2 0x3cc24d5ccd71d26 0x2ef61ab8ad58286 0xeca638c53912d1) (w 0x196c2314c778b6e 0xd1c1a4800d0a92 0x352e0f885ec9a33 0x355e4c585651dd5)) (q (w 0x7a6c6c5b30765 0x18e44c4401f9df2 0x18a44bf4d919302 0x2d326c8cd910c5e) (w 0x9226dec6bd153e 0x5cc32e86e90d26 0x37ae2bd81750016 0x13cc7968069167d))) (q (q (w 0x3ba60bc827e9d77 0x152c2a48deb0d4d 0x3da775cf111a66 0x7c7754efb8012) (w 0x3c4628c80229dd7 0x3bac791c48d1341 0x244c1918a589dd7 0xc4c49c4a599252)) (q (w 0xc4c49f4f27924a 0x39cc4244f299256 0xecc21984f29e57 0x3cac75d4f319946) (w 0x3cce7988e0d0762 0x2f264878bc91111 0x26da44ac8951249 0x26144c689150c72)))) (q (q (q (w 0x4cc0684f359256 0x2252099c0d5104a 0x3cd436b8bc90646 0x20444078a3d1422) (w 0x22545e586aa912b 0x3b2c4cc489594b2 0x6bc14c4895912a 0x4f4007855300d6)) (q (w 0x13e402788a11c36 0x296601183b7152e 0x128c05388a11d29 0x21cc14c816b04fe) (w 0x360a5e5c82510f6 0xec45e58ecb9ce6 0x2340684a5994b2 0x13c27c88a11c36))) (q (q (w 0x225401183b7152e 0x3b2a5e5c39d0a5e 0x296444a8bcb0762 0x3b341f585a90b6e) (w 0x14bc775801f073a 0x3aec54b48959e66 0x4f477e4a5989e6 0x268474a8c191797)) (q (w 0x2254765cf1114b2 0x3bae1918906912b 0x3c9e4b48f27148d 0x2252799c53905e5) (w 0x3bf414048959e46 0x69c27c81891e8b 0x3d2e1db8a9700a2 0x16dc35385791886))))) (q (q (q (q (w 0x2254699854b1d9a 0x30a40304f4d803e 0x3cb4336808d1e9f 0x1bec3744f5189ea) (w 0x2254327801f1e9a 0x3d4e00f8d329e9b 0x83c7aac2110501 0x128c7a984e70bd6)) (q (w 0x3d3432780231cf2 0x30e414d4f4d912a 0x228470d8e7f0bd6 0x14427984f9027a) (w 0x3d4e1db8a97009e 0x328c2e0864d15c1 0x13cc5e584f89eaf 0x1b451987c29eb3))) (q (q (w 0x30a43e087cd00f6 0x3d6e053809f00a6 0x39646228a331be5 0x194c73f8dad175e) (w 0x39662978f5a9467 0x2ae44994f5b9ea2 0x310c7a94ab99282 0x3d2a7a9c895003e)) (q (w 0x3d2e54b85e70af2 0xec42548e591e59 0x22547ab8f4d1e96 0xaac0c98a0e9cb3) (w 0x37d46228df3115e 0x194c73f8651175e 0x3d5c2d48e590c4a 0xdaa5d7cf53112a)))) (q (q (q (w 0xdae03383b700a2 0xdac1d88f5b0951 0x22547ab83e71e9a 0x177c353436b975e) (w 0x2ebc1b58c651cb3 0x3d3c029436b912a 0x3d2e07380f1175f 0xed47a7cf590951)) (q (w 0x3d4e63b85b7084e 0x85c140436b86d6 0x3d6e34d8215842a 0xb7c15583130ab1) (w 0x1ec03687c31466 0x2c3e087c70f9a 0x3d6c3298e7f0ca2 0x1c147ad45598e0a))) (q (q (w 0x15e40f785ec8f83 0x13ec0a080949467 0x3964519806101e2 0x31dc1f385590f82) (w 0x8c2518e790766 0x3d3444a836b0866 0x15e477f81fa86d7 0x13cc2acc5e70bd6)) (q (w 0x1f061db8a9700a2 0x3bfe2bc81f50bd1 0x12a47ac840f0aa5 0x22547a687c11e5a) (w 0xa9414c88ae8f83 0x2114796852f1462 0x2c6d6807b0f86 0x39fc3288df91d26)))))))))) (q (q (q (q (q (w 0x7c3e086250ca6 0x1f067a98f4d112a 0x12a4053809f175d 0x1f04632840b152e) (w 0x3bb40304845912a 0x29c04f82ff00a6 0x211434585e30952 0x1f04632840b152e)) (q (w 0x8a2f1c36b112a 0x178c21982ff1e92 0x350a1b5cf2306d6 0x31942ac45e38c9e) (w 0xedc54b805109e6 0xc6448045599e22 0xec4674468b9232 0x1b3c34485590f83))) (q (q (w 0xdac78885e31b62 0x156644a8f57003e 0x12346d88a9710f1 0x3d6460c45e38d4a) (w 0x16dc21383b5108b 0x3c442f1855918ee 0x9fa1b5c89506d6 0x3d64450800f0312)) (q (w 0x13c02884f309f2 0x156601183b7152e 0x12a22f1c45b167d 0x21e675d8e951796) (w 0x3cec67f856110ad 0x21e427e85bd1d5e 0x15661b5839d0ab2 0x10cc1d985b113d5)))) (q (q (q (w 0x2db4450489589fa 0x16c427984f913d7 0xedc1da8a97009e 0x24fc0db893a975f) (w 0x61c13d4c77926e 0x225443c8bae9a87 0x15661b5839d0ab2 0x225637785e309e5)) (q (w 0x396a2accf230ab1 0x1442f68c6503ea 0x2ee401183b7152e 0x8f44214baf8ae2) (w 0x152c36f89c30bd2 0x210e2b88bb91a8a 0x15c4757885719fd 0x210c74849c38b7a))) (q (q (w 0x16f44e18bae9087 0x3bea4e1c55906d6 0x39740278663027a 0x328c1d98f310bce) (w 0x16c45dc8571175e 0x12a472c8f5099ff 0xdac2dd8e0d0762 0x156427989c319fe)) (q (w 0x3a4607880609cb3 0x15e42ef84fb1df6 0x1ff437786670d4e 0x3a4e0c3827e8bbf) (w 0x7c72c851b0bbd 0x16ec70683e707c2 0xdac2ac89c319fe 0x396603386728bbf))))) (q (q (q (q (w 0x103c2548f2d1ea2 0x130c4844ebb89e6 0x3a4e7498e789ddb 0x38341d88ebb0946) (w 0x270c67f85df0b76 0x21222efc36b0ab2 0x6640bb4f3b8146 0x7d40c0800b0333)) (q (w 0x212460b884d0af2 0xec42548f3b00a6 0x1ff42ef854b1342 0x33fc2dd83e107ce) (w 0x3d261b585591386 0x3cbc7a6c66717a9 0x39e458584e70af2 0x1ff44d0854b1e92))) (q (q (w 0x16ec2ef83e107ce 0xdac2ac89c319fe 0x12a404f87c29e5f 0x1d0433384fd1dfe) (w 0x21323a0c54b1686 0x3cbc3a04f498016 0xf9c3fe839d1342 0xdac2dd83e10bbe)) (q (w 0x1d062ac89c319fe 0x154c2f5806b03f5 0x3194450800f0042 0x2a5c027805109f2) (w 0x18a450c023076e 0x36b20ccc1eb0332 0x38046fa800b1a7e 0x6040e64d3f8012)))) (q (w 0x248c441890c9e5f 0xa042518f589ea3 0x15e46aa81fb0422 0x1ac20785e70bd6) (w 0x1d0445080210aa6 0x15644e18cff0bbe 0xf5386d6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725355524),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(11,6004246906154687039113970818875433),(14,106663500726409),(15,1062977619862528191),(16,1144046262788341983),(17,121510263562434),(18,13423018121),(22,9335119983614356635794),(23,106663500767378),(24,106663836401810),(25,109414427410578),(27,89464679944441726964629529),(28,11953868503918762827842),(30,11275534473),(31,13423149193),(32,131954281685163),(37,15089778950057228369924),(41,13691617436),(47,14942214005766452543494),(48,106663500832914),(49,106664373272722),(50,113812473921682),(54,873800593164091450),(59,14094401699),(60,105563922088088),(61,873790697559441448),(62,131956362322120),(65,1270064574820999191),(68,124824616366432827151122451),(76,2535581008154745324392071835992068),(84,954848893111279762),(90,1582161660512826952449269436645382),(91,10256777031044749778962),(96,86871620378770),(97,100066162573463),(98,100066162565266),(103,117108727029910),(114,144292685089085652270550895188233391587332),(126,864788446912536744),(128,3858156880637391879129872562009310750438457350),(131,1630414673927848043),(145,210015244001311),(146,209465488687166),(149,117112149319766),(151,130869688240410236721250326),(153,7859132722901696020616),(165,96718677547953526690521113),(171,10805797016),(172,105563922088092),(173,13691740308),(175,195720317820963),(178,1342104577746755623),(180,127243058301481241373081635),(191,1315075283132653602),(196,94569275629730),(204,581900129931061881404153692306),(211,1135019818925662394),(214,819750800968704162),(215,1035923583082487970),(216,1035927981531660455),(217,1035927981531652258),(219,69827377897575),(222,53174231305660040834599585816271839273),(224,1333096278779002897),(241,1342130966160039973),(250,1058459173606678686),(256,1342104578082299938),(266,11879686292),(276,9408699765736214814866),(277,140754468872405),(278,37783101291024319775170601),(280,140754468872412),(285,1153061707239121071),(289,1144028117624897718),(294,106180727463770712962270805918442837819396),(298,11215908654132681343016),(299,11216124826914795126824),(306,864788446912544936),(307,1080961229026328744),(308,72544109330914749023830152),(309,131955422773452),(315,163425616602532670644250787844),(324,6288116485770747807882732737282089),(339,12617851043),(366,11806425149670294888473),(368,1139547610694721729),(373,307032101584110996091390001156),(375,112163139592379),(377,572015983461122086),(383,13691789501),(386,633901772826652601057090658480),(387,9445872496855834173626),(402,1139547610426187969),(403,140754468831445),(404,117572721930475793989894150),(406,2555776747748960717202868393869318),(411,72544183289042120399831125),(424,1144019871287689398),(425,4169446102448839639090),(428,71032583252144118314819770),(437,614091105974093059671572627642),(451,127243058445614023782727747),(465,486442641329258546),(468,30830375736082308503060484),(473,112163609419970),(474,116561655931074),(475,116561924366530),(476,1720477320760639546),(479,4685936919366223913033),(483,12027664488512367419458),(484,1085496718316355754),(488,42207857228854686786719680753169031342),(489,126457260597442),(490,126457663258823),(491,126457663250626),(493,188180185631299740482142339076),(497,71334740848004541286244489),(498,563012082741248068),(544,210015244394575),(545,16644743317),(550,210015244378174),(551,14027415752),(566,12396716465226540220488),(570,114912791199944),(571,1139547610761666747),(572,13208377722364716834889),(587,119860996235427),(615,16644636824),(624,104576695492558151838416922),(626,13423296570),(650,1711436583582310429),(655,1153060608600154331),(658,138553297944788),(660,1144046262788374758),(675,140204444623049),(678,17047478490),(680,15772303523),(683,139101912670395),(684,5111781309714963978399797590114490),(691,873798944366461074),(695,1612349146650714147),(707,1116980678585647240),(709,1139539911093215405),(719,8892389116999288537254),(741,112162736734356),(750,71637525772793750729613466),(751,41875712489184682273767875726341062842),(753,131407344656581),(770,71939757254709658328064167),(771,13577366650333440778285),(781,138554573168874),(782,8781708649255744790691),(803,8781708641010212880551),(805,71032583247640519694049452),(822,112161730027669),(823,1603407919570575428),(828,71032583247640519895376044),(837,7084387493899240202298),(846,77380661380308926490812592),(849,237501088940082),(876,14093884489946221781051),(878,995400533492850834),(896,139104395944129),(902,14351864145614343290884),(903,77682376290325531360313508),(904,14499438098204019703812),(905,1769969080590188548),(906,14647012050793696116740),(907,4685914397519326462002),(908,14942159955973048942596),(909,14794631044877875544068),(910,15089787958356128956422),(911,4612194985665668808784),(912,9150639029325103300719),(913,3481897),(914,3547457),(915,1459212463790161989),(918,3252489),(919,14315015698961427202052),(920,14499483139698522718212),(921,14610163604140780027908),(922,77077064627628292944658578),(923,14942204997467551956996),(924,14499402080404331839506),(925,14351918195407746891782),(926,569483248557709473859642834972),(927,14610172612439680614406),(928,42374254146953908375830706354021482682),(929,233103042428978),(930,8892199942722308874400),(931,231453774987314),(932,3252503),(933,77078319276470424458477755),(934,3449113),(935,3186971),(936,3219739),(937,235302065684530),(938,3514711),(939,3514715),(940,3547451),(941,3252517),(943,3350821),(944,122608164495519),(945,121508518387863),(946,3449129),(947,1711436584052072507),(948,3547433),(949,3186987),(950,3219755),(954,3383643),(955,3416379),(956,2629943),(958,3449143),(960,3547447),(961,3383611),(962,3416411),(963,229254751731762),(965,10403119255),(967,1035934577795940454),(972,15975173135897138233376),(973,3219787),(974,3318091),(976,3219781),(977,3318085),(980,3252551),(982,3187019),(983,873787398353469464),(985,900826588974825544),(989,3449173),(990,3449175),(991,1053948976305422442),(992,1139527817203589309),(993,1116999371088609400),(995,1135013769598091388),(996,873798394140835894),(997,3514721),(998,873803891698974784),(1000,544994935116857380),(1001,3449189),(1002,3481957),(1003,628946084324752197003370913966),(1004,3023207),(1006,1896075923175522342),(1007,139652272644191),(1010,3383659),(1011,3416427),(1013,3481963),(1015,954869784503271508),(1016,208915598811227),(1021,3481969),(1022,9408897943914786971846),(1024,227055728476210),(1025,106663500726358),(1026,484580037162635844347011856612615077806084),(1027,34155954726159423440871465),(1028,11806208974138462511129),(1029,1071985919098699949),(1030,71032730817084561135534275),(1033,11806208971939909074975),(1034,127005875314838),(1038,16711999689),(1039,11275616404),(1041,140754200436905),(1042,14295564435),(1047,314470926191660839755829436457),(1048,5152326321881675633144492010619050),(1054,623994324130717185556929396884),(1055,76171182144862937689981130),(1057,77077728922108321519419582),(1058,76472675644423157979889850),(1060,2031768),(1062,106663500726393),(1063,1245305),(1065,8781713157805590323373),(1067,15168348307),(1070,117112082825373),(1071,9298140914980463673540),(1073,42207857228854686786719678552132247725),(1075,119855156797526),(1077,819747501359243321),(1079,122607761547410),(1080,995381839580528776),(1081,122605748281490),(1083,15772328131),(1084,70730278001253669399994554),(1085,1144036913919049874),(1087,108208232837426736717086790),(1089,1720444882952609847),(1091,131957099831405),(1092,195720318378052),(1094,72543150109230114912059504),(1097,14094177265709348806750),(1098,631420150387336677060953809086),(1100,4685981960308554997801),(1102,13135225823437870047300),(1103,8560329705972787765414),(1104,2832521350502626051331661219808637188881006778),(1106,109411956125732189210689610),(1108,927837191354384408),(1111,927841590474686518),(1116,130306960498860),(1118,14056914439506498437162),(1230,16644735096),(1231,1736825),(1232,2031828),(1233,1638521),(1234,117112082825369),(1235,11342733460),(1236,117112082825363),(1237,596758434229866654253490356375),(1238,3121509),(1239,34156213174254881469030473),(1240,14462598659850004201478),(1241,1582191371073917402547305542893572),(1242,2089298664070889265111775794298884),(1243,1720444884026351671),(1244,106115624296602),(1245,9408897944465281007823),(1246,139104127639708),(1247,107603696185707707914534980),(1248,77380661380285835404099735),(1249,41875712489184682163046871740410445992),(1250,1062978719374139562),(1251,1612350796187099174),(1252,8781708649255677542556),(1253,1139541013624758459),(1254,139103053766828),(1255,15772475602),(1256,93695551328666912121307177),(1257,93694961032856553415655449),(1258,999920078253678739),(1259,66499000698568177783922842),(1260,3481959),(1261,2941239),(1262,272379151208766884959312298022),(1263,3456755716564354659121853792878012350811127812),(1264,1148557009375576286),(1265,1148557009375445199),(1266,13355938164155175510058),(1267,8744747603266966757530),(1268,1630363545428901930),(1269,8634112177018395394203),(1270,131404995747998),(1271,3121515),(1272,1630371791967707210),(1273,628949711139100025437410803780),(1274,1630365194897940522),(1275,1071985917487964323),(1276,2711877),(1277,563012082405703716),(1278,767592344454572154531885858872),(1279,76170997623371307947630762),(1280,195720318345252),(1281,3383655),(1282,136905372795073),(1283,197370860912702),(1284,139104932921537),(1285,195719982514212),(1286,208915598630972),(1287,544996034964029478),(1288,3383679),(1289,16980582593),(1290,1630363545428926506),(1291,1153061708312879263),(1292,4058747612061388652585),(1293,140200686084250),(1294,37782289463146641447387161),(1295,3416445),(1296,139104395894977),(1297,990909030104408259),(1298,1724940787072729136),(1299,139100973129882),(1300,227057674731582),(1301,1603350194404778020),(1302,16711753897),(1303,71939794188730202393526444),(1304,572023680512278584),(1305,1062978718233108643),(1306,3449209),(1307,990909030104408265),(1308,136905372541121),(1309,139104396091548),(1310,3416421),(1311,117110606168221),(1312,140204444623079),(1313,113262516822174),(1314,1153061707843354831),(1315,210015244443710),(1316,1148521271623344282),(1317,8781695141208057634985),(1318,106115422937238),(1319,1612358493171146790),(1320,196819494158374),(1321,196819964190790),(1322,1612358493171146822),(1323,23891599365),(1324,70730351792736862400454842),(1325,1720444883556876367),(1326,140754468700353),(1327,208915598811228),(1328,1603418372179566597),(1329,1558296054712688666),(1330,12953542820),(1331,1711436585461358651),(1332,13208364209366475923529),(1333,115461271264294843655635003),(1334,1582186424452580546205703156662278),(1335,77682855991273379860054185),(1336,76776087758510873078464638),(1337,15168397507),(1338,1720444882952658999),(1339,1720444882482896951),(1340,1148554810352296158),(1341,3137917),(1342,210564866211932),(1343,1720444882482847799),(1344,631422266376505427579788320926),(1345,71939646596776409353871518),(1346,16980123796),(1347,1153061707239137463),(1348,1153060608667246785),(1349,1612358492768493606),(1350,864791192536604731),(1351,65893504672012992762839186),(1352,1153060609002741948),(1353,999920078253891738),(1354,11208515732),(1355,14228742341),(1356,470968576149796767899684002923542193684484),(1357,563012082405703748),(1358,563009333962121289),(1359,208915598762076),(1360,1148531167496462499),(1361,38387453335714659312222246),(1362,499749),(1363,208915598762044),(1364,195720251088973),(1365,13208332681418425950249),(1366,208915598770261),(1367,767549120891854861372280422425),(1368,122607761555607),(1369,1657386792527667248),(1370,1657386792662171721),(1371,196271215042620),(1372,1720514708518060096),(1373,209464213651492),(1374,1720444884228071511),(1375,1612358492768493638),(1376,486442641329111076),(1377,1053968770736341154),(1378,626472924255425522336682967227),(1379,1720444882751332411),(1380,579423041849166354041907200154),(1381,8781690634857772146851),(1382,140754602934383),(1383,8080624266071344644251),(1384,1720444884228071518),(1385,1612420071593664610),(1386,8634062630276407222431),(1387,13577312605488510672937),(1388,936859236566106183),(1389,89464679908407982143356936),(1390,128658297348243),(1391,1612349146650828835),(1392,1071986469458731210),(1393,3449191),(1394,3137895),(1395,3137847),(1396,13208364209366475661353),(1397,195728975347780),(1398,1720444884228038750),(1399,8818602137952919707802),(1400,128658297208979),(1401,117110606168211),(1402,1612350796187099206),(1403,563016480049299512),(1404,209465488818270),(1405,4686036005156035477596),(1406,210564866080828),(1407,117108727029896),(1408,5152326321881675633144491138433198),(1409,1616854396015837264),(1410,4685981961960506974281),(1411,3121511),(1412,8338932739496235008195),(1413,15168397525),(1414,139104865722587),(1415,1148550411903025342),(1416,195726291075170),(1417,1711436585461702748),(1418,1148557008100139191),(1419,1612349146651091017),(1420,1720444884026400827),(1421,12282282047),(1422,141300197744804),(1423,3023169),(1424,1720475674110582894),(1425,1657456062096048208),(1426,8670992143372084797594),(1427,1657393389933281360),(1428,14295728275),(1429,71032767724088456044175514),(1430,16712081601),(1431,136905372786881),(1432,17114800321),(1433,8670987650768714547362),(1434,1153061708111864030),(1435,13577312604387119996969),(1436,1148520721598955670),(1437,1153060607526346938),(1438,1139543212782231701),(1439,128656686538949),(1440,15705358435),(1441,9408956492909703970936),(1442,1153061708514156719),(1443,1148548761762881719),(1444,6288170956947120013103123057229862),(1445,11437274092114985426982),(1446,8633941019887496151101),(1447,104465886863513),(1448,106115154305177),(1449,116559239643282),(1450,13577366650333239763017),(1451,9371950397727291424942),(1452,1157531219791372454),(1453,139103053717676),(1454,1076488965346123938),(1455,4685968447310783823923),(1456,38387564232380472663433271),(1457,128657827389637),(1458,131957302050973),(1459,846771299221258388),(1460,8892402629447102578844),(1461,127006345191593),(1462,128658296758419),(1463,3121521),(1464,4612194985665668546608),(1465,196819964190758),(1466,981901272838471763),(1467,140754200109225),(1468,116561655029844),(1469,563012083210747952),(1470,905298297328558149),(1471,8634031058344133632084),(1472,1058450378654703779),(1473,1720444883825385566),(1474,128107333361833),(1475,855787295844180133),(1476,14228725929),(1477,210564866211900),(1478,208915598770267),(1479,905316444572688534),(1480,855787295844130979),(1481,1053958868621434964),(1482,72846562340430663319314588),(1483,77078319276470424458477760),(1484,1711436585461702747),(1485,4686036006805235810396),(1486,14228463700),(1487,119860995530845),(1488,1711436585461702716),(1489,210015244214303),(1490,210015244181535),(1491,140203236188335),(1492,8744810636617775857818),(1493,1080961229026295973),(1494,132507057873052),(1495,4787230568103805060308456460271802),(1496,9445602264933595324571),(1497,905316444572688532),(1498,16711999657),(1499,14227767369),(1500,1062978720179642575),(1501,38387564223372722646269993),(1502,5152311461462346989377852471165102),(1503,71032583247640517277892755),(1504,1144034160576274525),(1505,881501563540767069599198150660),(1506,1053937981793312933),(1507,229256563884123),(1508,13135135722857952739382),(1509,122608030015637),(1510,14295769245),(1511,279798931323641768027426439172),(1512,1044957722989633672),(1513,1117012562744901725),(1514,8781713157803979694253),(1515,11437260581316170539046),(1516,17047437407),(1517,14647124667723489001476),(1518,15435849814),(1519,126458065084500),(1520,14630469717),(1521,12064467880474358890500),(1522,242662544862056434120058617881),(1523,38387010757986372278476850),(1524,14228455464),(1525,1153060608600146113),(1526,14228602938),(1527,37726237701609613682603340368872850858710633857028),(1528,16912449621),(1529,16913170556),(1530,1139547610694770881),(1531,1153060608600088769),(1532,15121510078609214046209153087049875460),(1533,1724932538856071223),(1534,21103076649220553042591711637287256068),(1535,16912449657),(1536,11437553315291949621270),(1537,3137857),(1538,14228717655),(1539,12212086874558538317828),(1540,15121652085187000624538223610226065412),(1541,13208440772759499759657),(1542,11806425149670160670745),(1543,96718530190178667869995049),(1544,2089281327771039405301756061679620),(1545,139648178307145),(1546,138551888117884),(1547,990909030103982227),(1548,139102919499924),(1549,202317723713613),(1550,1153060608599883932),(1551,139654889177183),(1552,113261375971486),(1553,77379480572492335946268831),(1554,1896069325031907378),(1555,6198790603742216781847),(1556,1071986469458256035),(1557,92367500337192),(1558,15704285270),(1559,8486367034861421453376),(1560,14228652096),(1561,517281374421898235633436216954623013380146),(1562,136355146301539),(1563,9371810780636921716795),(1564,102266125508775),(1565,1720444884228038743),(1566,14499523693536048365572),(1567,16643710983),(1568,136347965653087),(1569,136354207539410),(1570,9150512897751291936888),(1571,208915598762069),(1572,17047289982),(1573,17047683198),(1574,7822176181060891746450),(1575,77078319276470423384490174),(1576,1153061708514443471),(1577,208915598368813),(1578,38388006945207401528623129),(1579,1603350193733214249),(1580,118479416146543790858043398),(1581,116559507824680),(1582,116560447348790),(1583,2031623),(1584,991249),(1585,104465886994595),(1586,990912328639266975),(1587,15385007945872021471258),(1588,12765570287405265018909),(1589,767561210961707746907247755289),(1590,136347495653459),(1591,15168397459),(1592,128651384143967),(1593,138551887888471),(1594,16913072252),(1595,9298240003516906070080),(1596,12885426201),(1597,1720444882952659003),(1598,109964048392256),(1599,13423345728),(1600,105561639870528),(1601,14462634706242028232770),(1602,138551887888469),(1603,13423149096),(1604,864778000142614664),(1605,131954818023449),(1606,131954818023511),(1607,13422485521),(1608,598023),(1609,14630469705),(1610,14631370842),(1611,139654083772511),(1612,116556621914198),(1613,16712081609),(1614,13135225833340722462788),(1615,8117553797861068751003),(1616,1932095923363119136),(1617,13624737989),(1618,100616455258258),(1619,11806208975237974138905),(1620,208915598368797),(1621,792301272474878621168185958437),(1622,96718751605150747711578137),(1623,16712081639),(1624,1720444884228071486),(1625,1873559574775955536),(1626,1603343596932210761),(1627,202317723713553),(1628,1715933587817988176),(1629,1148521271623344298),(1630,231454378967090),(1631,572019282264440900),(1632,14094366441079263076446),(1633,13624737991),(1634,954855485818429480),(1635,14056698240332883968026),(1636,14056842373115293614154),(1637,113261375897686),(1638,77380144857966262831554733),(1639,12765570287955625025562),(1640,37783101322573157069455401),(1641,120960574963781),(1642,8892389116999288766630),(1643,113261375897751),(1644,14462675234789779685392),(1645,1616854396015837232),(1646,76776087785534671073902716),(1647,1711487719396319340),(1648,1603406276679344236),(1649,104466155413658),(1650,17047388286),(1651,126457663250629),(1652,16980213949),(1653,2089303612203088261587729672962052),(1654,14295728281),(1655,122608432717980),(1656,990912328840634522),(1657,209463542431794),(1658,1724175665335251888982071854546948),(1659,864776900630970504),(1660,89464679908407982143356964),(1661,1004406083547381919),(1662,93696436785893249061896230),(1663,39216992818861758246901657341600940201),(1664,8781713157805590405295),(1665,896326019355865019238262333538),(1666,11806208975238511067165),(1667,140203705229375),(1668,106115624296618),(1669,1076489519061254295),(1670,9408830389920510591135),(1671,188186231035255645813549957124),(1672,15237262836703147900950),(1673,15975132599651529965590),(1674,12175256455500821782597),(1675,12175351037690066329669),(1676,5172611202226474890670650412228795),(1677,139104060407995),(1678,990912328840544404),(1679,1148547110146531482),(1680,9372022455321329320094),(1681,71335294362929935181734050),(1682,1058450378587496602),(1683,1711436583985127484),(1684,1878054926387961875),(1685,1148550412104114359),(1686,3121473),(1687,37782916652445147639250992),(1688,1035932928931324066),(1689,1148550411768807614),(1690,1148547112294277310),(1691,8707921672963121340618),(1692,584378731273521082861757259978),(1693,1720444882751512638),(1694,1720444883825385534),(1695,628949711139081997844359790750),(1696,208915598417965),(1697,12617883817),(1698,1153061708111863998),(1699,1062978720179380399),(1700,14832599197),(1701,8707921672961711890605),(1702,995415377235370130),(1703,900826588974874770),(1704,116561252991122),(1705,1116999371088658578),(1706,102266259726501),(1707,76171477301774759427276868),(1708,851282594758877330),(1709,1080969476370210990),(1710,981897982089142466),(1711,1720444884026613847),(1712,120960574963869),(1713,130305551278274),(1714,995399983804268701),(1715,1032561981787847661557481783300),(1716,23891640325),(1717,140754468823260),(1718,231455587131428),(1719,15906472100),(1720,13691756731),(1721,13691740324),(1722,1062978718233223331),(1723,1035928530884771990),(1724,886441843551989962457528729658),(1725,1630365194897940554),(1726,139100973129898),(1727,77380144857966264442167465),(1728,869298094726373533),(1729,120960574963865),(1730,819743103716106376),(1731,130307363242181),(1732,128657088520298),(1733,4169459615997574684745),(1734,9187564044324349452482),(1735,990912328102273171),(1736,1080992568865448047),(1737,1711436585461702741),(1738,14056711752231344865312),(1739,197370860912727),(1740,14462751801482010001480),(1741,208915598639181),(1742,195721459228708),(1743,986391685037899923),(1744,126459072594119),(1745,96718234826097957221507104),(1746,1058467972988494019),(1747,1711436585125814331),(1748,76773873955536454542409878),(1749,12752183319),(1750,1144027566728003710),(1751,16712081577),(1752,1153060609002922204),(1753,4686036004055382761527),(1754,4685968447310448222249),(1755,206716306726953),(1756,94569275646117),(1757,855784546058436773),(1758,14020579443897663463516),(1759,208931101057131),(1760,210015244263455),(1761,4685981958111276548134),(1762,563012082405646404),(1763,563012082405646409),(1764,990909030104375491),(1765,116559441059992),(1766,9187415407943923081352),(1767,1153061708312879291),(1768,1148550412104114363),(1769,1148550411902787771),(1770,959377232891216025),(1771,104465886945443),(1772,117110606168217),(1773,8781713157805590405283),(1774,94569476980901),(1775,140204444549313),(1776,14295531673),(1777,96718677764131257345040425),(1778,140200283398310),(1779,981900731069595851),(1780,1711436583984963643),(1781,42374031005785040302456246420737867934),(1782,140200686051494),(1783,1153060607593291963),(1784,7859258815994681016467),(1785,927847088032825408),(1786,1035941175671111782),(1787,869298094726373530),(1788,131405465313438),(1789,8560194570494699405465),(1790,12617752729),(1791,8560244123836442230920),(1792,1135020367473262716),(1793,8855513644349823500479),(1794,1153061708111528111),(1795,1153061708111470767),(1796,1076482920313839767),(1797,104465886994601),(1798,9298158932677642305733),(1799,16107839691),(1800,1044928033288757287),(1801,126457259802709),(1802,72544035633983503530098756),(1803,195720318345284),(1804,11806479192865622122521),(1805,102265051635863),(1806,1080966173539803194),(1807,1135028616360984749),(1808,67103463608383188885553298),(1809,1058461374173405330),(1810,4612172461069388365874),(1811,37782916801080429829070898),(1812,72544035634020339384057906),(1813,1053963822665654466),(1814,37782916801080429493313591),(1815,4685954936511566110761),(1816,1715941283325288507),(1817,4686036004055584088123),(1818,4686036005155968368732),(1819,38387453497865138430525490),(1820,1044962118485696648),(1821,4686036005156035239995),(1822,9408884439712907468966),(1823,3568273052854499934299202544631279802908721156),(1824,38388006945223346661892151),(1825,11437553315291882373142),(1826,10773362440047520178213),(1827,7416410865682892439705),(1828,986400481130922141),(1829,1148544913472209071),(1830,107212988154007),(1831,9187550532427431878822),(1832,119860459299015),(1833,136905372475561),(1834,1616862092798517335),(1835,71939794188730202729169068),(1836,9372026984762097385631),(1837,71335294344902343740719266),(1838,8080633286467893411994),(1839,38387453520383135225143337),(1840,130304745775252),(1841,15906218132),(1842,9298154414233064259756),(1843,9298154414233064259749),(1844,42208100612816658185345895686741147716),(1845,9372026958915654115383),(1846,1067477920552427668),(1847,77380661222659848177696918),(1848,1153060606519386260),(1849,9298154425778942984345),(1850,117108794171545),(1851,959382730449281172),(1852,121510733455532),(1853,117112082825309),(1854,8154442768665032343698),(1855,1085498917607686291),(1856,117110941900953),(1857,1148531167764930743),(1858,1022438075988066499),(1859,106115422937254),(1860,563010433741979690),(1861,1148557009375183023),(1862,103365704229012),(1863,117112081981509),(1864,986394981894971547),(1865,995415928467693716),(1866,8634067138824910708890),(1867,140754468872365),(1868,13208350698567593484329),(1869,102815747006615),(1870,72846562340430665466994858),(1871,8781708649257825312970),(1872,16107864176),(1873,7637816842660053696670),(1874,38388006882157006745313305),(1875,1736856),(1876,16644964464),(1877,4685954936513512267817),(1878,8855473093253559672903),(1879,15503868067),(1880,9372081028507649409092),(1881,76775645036653097337471014),(1882,136354207588565),(1883,126452360855647),(1884,628949711139100025432511864900),(1885,23204014903317512612506493135083507929399015522490),(1886,138554573144173),(1887,13691789476),(1888,70730646904562659413884966),(1889,631425591512845717163849801911),(1890,131955623329875),(1891,1612349146919657510),(1892,4612194984016065781833),(1893,626472621913281156384195887290),(1894,2031816),(1895,837756402512601234),(1896,959378883769294997),(1897,8855274894738653503546),(1898,8855473085557985222714),(1899,1148531167496429731),(1900,13873095563299326509177),(1901,990912328102305951),(1902,1062978719843868847),(1903,14094456518576280952894),(1904,1144052860529279168),(1905,42208100612816658627756966594682060836),(1906,1693459024282853462),(1907,4868357730335843371835618782863444),(1908,1212453),(1909,7822239212209657339963),(1910,12214804534),(1911,138552693194873),(1912,9372081032906099441784),(1913,1711499815500619836),(1914,120410684645538),(1915,13208377722364716572713),(1916,14698455235),(1917,7600896323567142273179),(1918,102265185853589),(1919,8781713157804248031390),(1920,17047478447),(1921,76776087785534669865943166),(1922,120410684907682),(1923,9408830389920309264546),(1924,67103500542399335240056991),(1925,9298212981914779746415),(1926,128653061865545),(1927,128656283467882),(1928,1139532216458059970),(1929,139651399532631),(1930,1053953926456688786),(1931,139651399532629),(1932,112163139387540),(1933,549711876443348866186551263390),(1934,8855473085557985108026),(1935,14020606488586916700220),(1936,886441239089080152942978261116),(1937,16644792531),(1938,67405731997299143102152851),(1939,14094366420192501686378),(1940,9298023806541174374463),(1941,9298276027367532626106),(1942,8191345281055881379998),(1943,6494033129601171218568),(1944,8191340772507579359426),(1945,572015983461064742),(1946,945862360974778408338099003516),(1947,76775977100566077822804142),(1948,927848187544453241),(1949,136353737318549),(1950,1720419),(1951,113261375897721),(1952,77078171589916297077833886),(1953,5111761500859396944701738441474108),(1954,846778995534184603),(1955,13691789460),(1956,7600932352364161155193),(1957,589330793994154389098380648603),(1958,9408902456310104449197),(1959,8117553797862679724218),(1960,115460902113240587350884446),(1961,41875712489184682163046871740410445982),(1962,95119232762004),(1964,8117553796212875280533)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475975,get4 s2475975 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475975 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf440298f3b0951 0x3cee1d885791852 0x3cec43d8df11091 0x19c0a0813d0ce6) (w 0x1d044508f5300d2 0x270c67f85bb0bbe 0x17b22acc55906d6 0x13da2efc5e70482)) (q (w 0x1d0607b81f508c2 0x3b2c2accf230ab1 0xf8442185529387 0x2ebc67f85c31e5a) (w 0x3c441b5801f1772 0xba2e1c9c30ab2 0x1f0436748438116 0xdac2e185bb1342))) (q (q (w 0x1b3a1b5c5591e22 0x2cfc20585c399d2 0x3c441b58c6500d2 0x9b43c3436b8ab2) (w 0x1f0613689128ab3 0x24421b5cf2306d5 0x25524e1c93b0622 0xc444fe4b7996f2)) (q (w 0x27f648f89091266 0x77c42588811365 0xb1c188831f0642 0x4345d842c78586) (w 0x24dc6d188f4863f 0x23bc60689308643 0x82433d4baf91aa 0x131c46f42098cfe)))) (q (q (q (w 0x2ee6617893a9763 0x34e2606c40f1a6d 0x2c641dc4c2f881e 0x2b4449343b99572) (w 0x33fe09c84f69573 0x33fa69bcc411331 0xc4c49b4cff8282 0x143c48e4d399246)) (q (w 0x30dc4964da39256 0x37c6048802e986f 0x29ae5358ab91249 0xa6255cc5f50cf9) (w 0x256214ccc2119ae 0xc4c49744cb8996 0x2b9479a4ecb9236 0x2ee43694f219e42))) (q (q (w 0x64c5a54c7b98f6 0x1aac1558c5a9697 0x38c671887669e6b 0x3cee13d8b31034d) (w 0x264a7a9c50f1309 0x32644b74f578a1e 0x251426489549933 0x1fdc33e4c05980a)) (q (w 0x26fc1298627147a 0x143c47e893f131a 0x2d0475e8f531eae 0xb7c4d68f1e937f) (w 0x26fc4b089310b06 0x6240b685ed1682 0x368c0288f3b02f2 0x3c7e7ac827c937f))))) (q (q (q (q (w 0x26fe0d389bf0d4a 0x12ec4b383e512d5 0x38544b043e597e2 0x16e459889bf07ca) (w 0xedc1da8a970b66 0xf961b5839d0046 0x26fe49b83111219 0x246c48f84c7119d)) (q (w 0xa5411688ae9c2b 0x1843e6878f002a 0x27c421807b00c6 0x21e425487fd0aa2) (w 0x16e41f383e1091a 0x1544412806c87c3 0x1fdc56b8627124a 0x24642b1857f147a))) (q (q (w 0x23a449189271c3a 0x1f360b7881e87cf 0x128c3fec27f0d4e 0xe741f383e11e77) (w 0x1f1a1f0c5b9091a 0x21e42548551013e 0x1e540de43e7891a 0x3d4e188829d0efa)) (q (w 0x16e41f08f3b07cd 0x69c78f43e1891a 0xf8465183b30866 0x197477d43e1891a) (w 0x3974374854b0a92 0x1bdc6998ca3009e 0xf8424685b31b1a 0xf8600f836b07ca)))) (q (q (q (w 0x328c1d984331e9d 0x131447143e5891a 0x2cc41f043e792de 0x8c36443e186d6) (w 0x2cee1b586f11676 0x10cc72ec48d1e9d 0x16b465183b3076a 0xf861b58b3b07c2)) (q (w 0xdbc6c28cff01a5 0x30bc5804b3b8d62 0x201c47b4b018bbe 0x361649c890f12fe) (w 0x2cfc78fc0691df9 0x3cee2468f591d2a 0x3d3e4a68bb112d5 0x23fc4a08807122d))) (q (q (w 0x3d5e4968987132a 0x1f4c5088cc11939 0x3acc77988271042 0x8416d85e71d62) (w 0x36e478d827b0a5e 0xa541498cff0316 0x371264eca97073a 0x261c4ca89630ac6)) (q (w 0x2cec5a94db99336 0x177c2f684951aaa 0x26dc6bc4b3b9602 0x1f4c5718a111792) (w 0x364435d88271042 0xb6c59d8ebd1e42 0x3b8c13689109677 0x2d0475e8eb90746)))))) (q (q (q (q (q (w 0x11ec2f68eb11daa 0x3d640bc818902da 0x36e459d827d04f6 0x14454b8ee1193a) (w 0x22844f54b3b873a 0x2cec35284f309f2 0x2a5c01183e1003e 0x16cc1f583b7009e)) (q (w 0xdac1da85ad0b72 0x3cdc0348740876f 0x179c72d85ed092a 0x16b42d985df1602) (w 0x22860d582928e83 0x3aec43d80211851 0x29c029809f07c2 0xedc1d8848d0952))) (q (q (w 0xf84770836a93d7 0x2f263178db49677 0x264c47e893f122a 0x27ac79d4c9d930a) (w 0x27ae1db848d0952 0x18c03280611a7d 0x39e414181851b73 0xbfc41289eb0946)) (q (w 0xec41b585b907c2 0xedc1f28b3b076e 0x10cc6518e5c93d7 0xedc4f585b31b1a) (w 0x22644b449eb86d6 0x325c29c88f11266 0x33fe67f80c09677 0xedc4f585ad07c9)))) (q (q (q (w 0x12ec4b343b786d6 0x20d4571858f07cb 0x33946c88ec11982 0x843238b411d66) (w 0x62c27b84f90a5e 0x8614a82931c36 0x240c48788991221 0x1d1c6bc826d11ce)) (q (w 0x2cec535883515c6 0x1a9423d87411682 0x191e2d685b91eae 0x1a9c7ac87cd04fd) (w 0x16e42d680210c8e 0xf8400f839d076a 0xb6c36486ff0dfa 0xc2c67484270612))) (q (q (w 0xedc788836b0d9e 0x8424688448043 0x3c443678ce9084e 0x177c3394021876e) (w 0x38bc483436b8bce 0x2564477893112b6 0x25a47178908876f 0xf864b388f11266)) (q (w 0x262c49c8db711ed 0x19ce55b866e8c8f 0x9ea3a0c50f12b5 0x2b5a3e6c2d102da) (w 0x263449f88458c4e 0x3bcc47e89851326 0x1f5451e88290fee 0xbb45a08ebd0afe))))) (q (q (q (q (w 0x35446ba87cd05b6 0x26842d985b90b5a 0x363c68d839d076a 0x8c010801f152e) (w 0xb440f68d528047 0x133a1dacd7100a6 0x29c04f83b50762 0x123400f8d830952)) (q (w 0x15ea1dac0210046 0xb4435381ed03e2 0x29c1d88d7100a6 0x1f544148ef28f9b) (w 0x305475e82db19c2 0x35d40ba8deb05a2 0x15243538d4f1a36 0x3194254809f1b06))) (q (q (w 0x3aac48a4899891a 0x3c3c33988fd130a 0x1a9c0ba82d105b6 0x27c67f82951cd2) (w 0x22646ba89f30b6a 0x1f34798852f1946 0x12346c1801f0952 0xe7401080231a36)) (q (w 0x3cc444c887b076a 0x8400f87cd1946 0x8c24684a9013e 0x16b47578d4e82eb) (w 0x12a46c1809f02ea 0x5d6011848d076a 0x39e46b88b870b95 0x8c0ba84330946)))) (q (q (q (w 0xb6200fc021003e 0x1f9c2e8402183f2 0x24dc18c890c8047 0xed6735891082eb) (w 0x1f362fa88bd1741 0x5da44ccd9115f1 0x11842d248bd83da 0x18a451249eb88ba)) (q (w 0x19cc4cb49f395a2 0xec44d04a259316 0x36443694a6b80a6 0x2ade2db8ecc952f) (w 0x2d12592c4f11649 0x39545344b3b8dee 0x25a44c48d91170f 0x33064bf898f1296))) (q (q (w 0x33fe4b384c11291 0x25726a7c5f313e5 0x177c0064d518976 0x30be2498c65185e) (w 0x354e49c8a75121d 0x35e648983191279 0x1b5c6a98ad10769 0x253c264895e9b1b)) (q (w 0x37ae6ac8f449b8b 0x354a717c5651319 0x7a6a9c6d30c72 0x8dc1b9401f9df2) (w 0x241a72ac2ed05a2 0x16e46024e698a1e 0x3aae0d782929cd7 0x3ac62748ce31cf1))))))) (q (q (q (q (q (q (w 0x25244828b4b125d 0x2a2275cc91b11da 0xbbc16a4a898dfe 0x24440c98eb285ab) (w 0x17b275dc8f91302 0x15ac5c34ec18422 0x364400a87b30f7e 0x36b40058df51996)) (q (w 0x14a629483d308c6 0x1efe4778193120d 0x3b1a5c3c46b1285 0x259c4b489090326) (w 0x2a3461b4dad91e2 0x3407984fa9beb 0x2afc4c54ed58926 0x1c543b74ee39306))) (q (q (w 0xb5c11f81fc9de7 0x14470f4ef985a6 0x103c32885e69c3f 0x34063298d009e23) (w 0x1292622c0091889 0x14b278dc48d1cf2 0x13ec73c811b0852 0x3d44ea8ce305a6)) (q (w 0x3b420380528a5b 0x3c8624984f509e6 0x1b5279bce790959 0x117c1b54a7d94fa) (w 0x3d16208839b0bce 0x28a475b8d3d18e1 0xd040054a299422 0x15246284c718686)))) (q (q (q (w 0x3c9679289d498a3 0x2a4a7abc1930519 0x35e44cc4f599cf2 0x3d6e6c886d49af3) (w 0x1b4c1da862f02e9 0x5c469143b58dae 0x12340538f369ebb 0x3d740d288309e6f)) (q (w 0x12344d248319a46 0x15b62b6858c934b 0x26847aec9a51091 0x3d8605d802e9ebf) (w 0x3472668c2df19a1 0x18e449c4f63813e 0x13f408384f29ecb 0x41e3f38a1f153e))) (q (q (w 0x2a2c69e818b1635 0xe27b3c7db1066 0x1b5466c837d0f42 0x205c4ec8a310b1a) (w 0xe6355880f1422 0x173c2ea85fd02c9 0xe39c800307fe 0x7a39cc01f0949)) (q (w 0xe23d0c2ff086a 0x22dc3378a9f0842 0x287c51e863912c2 0xa01cc6ab1022) (w 0x3ca2001c79b0eda 0xace15882b3154e 0xa461e87870006 0x22c2794c7e7143e))))) (q (q (q (q (w 0x2c642fc82db1a06 0x1cc45988c706ce 0x135479489b100e2 0x340e18787e70052) (w 0xaec608838313d1 0x1e1c1958c1184ea 0x336402f8c3d0f1a 0x6340c981910052)) (q (w 0x30f609684490fce 0xd6c61e82931159 0x62c31c8aa91a06 0x295c0c681930322) (w 0x4b41878449147a 0xe141e34c3d9a7a 0x28521c2c449096a 0xe001804903c2))) (q (q (w 0x1ea41c287870566 0xa466c873f0eda 0x4b422487e7143e 0x12408388c68093) (w 0x1e1a024c52f09aa 0x1ea419583851822 0xa402f873f0f1a 0x11243f381930322)) (q (w 0x36fc46342b3825a 0x1234024835b0566 0x6445188c3d0072 0x18e4507818d0326) (w 0x295c40d8725143e 0x276455f8811147a 0x203c5088d3d102e 0xc3c340398d56)))) (q (q (q (w 0x1db43d48b19070a 0x18e466c873f0566 0x6340c981910052 0x34f409684490fce) (w 0x70455283668007 0xc03880731166 0x295c55f80390e02 0x1c8c4ec8a110e4a)) (q (w 0x205c407881b147a 0x1aac5078a311022 0x36fa001c63909aa 0x3d9c01cca3d143e) (w 0x12cc6ce896e8093 0xace5458abf0372 0x1d0c1c182bb0ba9 0x1ea41958385078e))) (q (q (w 0x4b402f873f0f1a 0x1e9a096c4490056 0xe0c1e383ff0f36 0x4b411789e913ca) (w 0x2a7a096c4490966 0x8be50f8c1f0aaa 0x1f3c3ea87e50259 0x20cc55f8d3d0566)) (q (w 0xf6426a822f0fb6 0xa9415586391682 0xe744d28eee825b 0x1f4c6ce858311c6) (w 0x1b4c17988350372 0x231a117c2af0c72 0x8bc09688ad0092 0x24c2096c2a51682)))))) (q (q (q (q (q (w 0x24cc1ce84bf134a 0x20d40dc87d30b06 0x234464086d305e6 0xaac157812d0e02) (w 0x18e45a083d90006 0x123428c8d828007 0x301c68a412d9e6a 0x10841058105088a)) (q (w 0x36743378aa713e2 0x287c41a87d31c6a 0x6e636988330fce 0x23ac156812d1195) (w 0x2afc0dc88fd0e02 0x28c441a8ae3146a 0x21044558c2b0da6 0x170426a86390006))) (q (q (w 0x4b6107827a8007 0x3b451d8d1b139a 0x34e417c8d7d144e 0xba2117c701061e) (w 0x18fc1948bfd063a 0x1e2439786d30dae 0x269446d42ad8e36 0x126c15789590567)) (q (w 0xab441a8a350d56 0x5f41ce8421020a 0x36743378a9f154e 0x22444608a3d143e) (w 0x1e844d242ad90b6 0x236c26582bb99da 0x36dc3558937055e 0x28d46db42e99022)))) (q (q (q (w 0x1c0436b8937106a 0xba41568985045e 0xe00188f51d6e 0x8be1d386090afd) (w 0x7a156c20f1bb9 0x366a174c39d15d6 0x134c46e431d8a22 0x204451e82e9134a)) (q (w 0xabc15d88dc8653 0xca447b86470d56 0xe5a080031b12 0x164a157c40b0871) (w 0x14a15dc02b0052 0x108c2bf432983e2 0x6443228b728657 0x144c17386bc8847))) (q (q (w 0x14ec29e89b10e62 0x12ce2bb880c8937 0xb4c16880ed0651 0x1edc23643299ae2) (w 0x12fe6548bfc896b 0x1632265c4730871 0x3d2c767443f887e 0xd92269cf631a3a)) (q (w 0x33aa288c07100e6 0x7c7af455584ea 0xec428b84388c8f 0x1c6e307840b08e6) (w 0x1c8e73c848d1ac1 0x26843238611175a 0x39e433c40038006 0x315c4d68d408cf3))))) (q (q (q (q (w 0x1e364d68aac8f13 0x1f0a3d0c609045e 0x157a3d3cd7501ea 0x1ede4d8846d0292) (w 0x1e3662b860b0f19 0x16323eac0031339 0x1f52406c643078a 0x157a3eac01f1eba)) (q (w 0x48e4d8846d0246 0x3b8a30ec5790c39 0x21940dc86d315ca 0x260c4c58639118a) (w 0x203e26a8c410373 0x12923dbc7b90f6d 0x26c24cec48d0a32 0x209c3988ae30846))) (q (q (w 0x14f455687a10f1a 0x14bc7ac895f0a76 0x158c462889b10ca 0x26b607680fb0be2) (w 0x1ee42118a5b0245 0x1cc45718a110f96 0x1e3441388211056 0x257c556850f0f42)) (q (w 0x231444d886507b2 0x26b407d85f10ac6 0x17044c188fb132e 0x19d43088bad0e46) (w 0x265c40780030faa 0xc041bc41238006 0x157c52d846c901f 0x1cc450887cb0f72)))) (q (q (q (w 0x1e843c688211056 0x11b62b18aad0a1e 0x514236872312bd 0x34dc719893d101e) (w 0x19d43088bad01f6 0x231443285c107b2 0x1a342f888fb1306 0x24a44cb87d50d1e)) (q (w 0x6e207dc0030246 0x13544cb80fb1a6e 0x33a436640038006 0xc30c8617139a) (w 0x14a001c7d50d1a 0x340476a40fb9c92 0x48e2bb84111e22 0x51607d840b0bd9))) (q (q (w 0x35d208cc11900a5 0x104440541b98816 0x7bc110446d8aee 0x2adc00141818302) (w 0x88624684a48007 0x10441cd8ad316d1 0x194c77f46198aee 0x1a3e2bc8f110016)) (q (w 0x13ea3c6c2f51a85 0x314c25f47a78f4e 0x1ee629c8944897f 0x1f565d6865317a9) (w 0x2cf40868e951a39 0x2a446d886c91476 0x7a4168480f8a32 0x13cc56784f6935b)))))))) (q (q (q (q (q (q (q (w 0x8fe11f82d289ef 0x1a6a4f2c1431845 0x61438749e9846e 0x5b40a2470f83da) (w 0x6e250ac18902de 0x398c00f41b98c1e 0xe0018c4a9463 0x28ee4b581b712dd)) (q (w 0x295e4ae81b712c1 0x446088811304f9 0x159a089c1f902ed 0x39e22b3c493092a) (w 0x28c473c4a5b8f1a 0x12346c180a5134a 0x2a2e26189669463 0x3bc454584c31475))) (q (q (w 0x398c73c4a918006 0x2a465488c4a957f 0x35aa405c80b0cf1 0x9ac1f7451f8a3e) (w 0x9f405089bc959f 0x2bae17c8d1b15a7 0x9ea569cad30d9d 0x10d47af4b3d8616)) (q (w 0x1b243668ce9180f 0x2a440018709161a 0xc0c6a189cc8e13 0x3b42ee80fa9823) (w 0x185439189a081f7 0x16f460886cf137a 0x2a4438483030006 0x61c60380528bbb)))) (q (q (q (w 0x30443678b6504f6 0x16f438485dd0606 0x1d72001ca910006 0x17760bf8d150f3a) (w 0x732384c40b0aad 0x192548c21b042e 0x7c46cf4c0781ea 0x34543ce87729823)) (q (w 0x2dcc113867c8f3b 0x89e4ec87fb0c66 0x1fba60fc01f0441 0xd24550800d0012) (w 0x30ae3b3891e9847 0x30f64b78c991266 0x14a259c4930965 0x13479b4c538e46))) (q (q (w 0x33665928d329903 0x1a9407a8b2b1b3d 0x15dc2088c2e9657 0x340e32786e6985f) (w 0x18a69ccefd1a39 0x3026b0c3470c3a 0x1a3460f4d898116 0x369c6238930983f)) (q (w 0x36f46d187410bf2 0x3bec0068ac88e83 0x366e40789a09593 0x1eb42e88d170ba5) (w 0x82c168872f03b2 0x6c21082db020a 0x19bc55385f91b3a 0x18945a34105953e))))) (q (q (q (q (w 0xd144e08e6e8417 0x2554623896e8cdf 0x123456681069383 0x2684518884e988f) (w 0x1d9c27e8c1e9a2f 0x24a44cb893d143e 0xabc2698a929b47 0x12344d444d3985e)) (q (w 0x39e461487c3003e 0x193c269898b06b2 0x1a34001801f0d22 0x262c5878d171316) (w 0x307a1acc0031a2e 0x62c12481eb1cf2 0x16dc4a783c114a2 0x3d8a0f5c96d0d26))) (q (q (w 0x18647a6806309ce 0x170438d8c8118a6 0x1b8c5a1868f03d6 0x368c3ed83590a96) (w 0x260c2b1868d003e 0x345c4c5864f091a 0x39ec3b341eb8006 0x158c51e8a1f05d2)) (q (w 0x345c24689971306 0x2d2c55b88fa86b3 0xd2c48983590ef6 0xc5a1893d1306) (w 0x7ac68186e91a2e 0x24a4001898b0c9e 0xe747af41eb9a2e 0x24a449e82df0ce6)))) (q (q (q (w 0x7ae0f58d17132e 0x1ba21accc511889 0x34cc5a184d38cba 0x7ae0f589a08b83) (w 0x345c19f833d06b1 0x170400181eb0df6 0x345c00181eb0df6 0xc3798d9a83d7)) (q (w 0x48c3d341eb83d6 0xe5468c4123881e 0xbd438743958732 0x14c20184f28b83) (w 0xe542bd85c11cf2 0x12340918c810d4e 0x7ac1a38349188a 0x7c00186911a2e))) (q (q (w 0x202a091c9a10d1a 0xba47af4395881e 0x13f454f88270fa6 0x3142174c9830ac6) (w 0xd1c1a48c450246 0x48e68b800303d6 0x262c4cb82e90949 0x1f9c08242e99a2e)) (q (w 0x34ca082ca3d143e 0x17aa091c0030246 0x19741a38d0119b2 0x1a345a2440383ee) (w 0x35c44d644038806 0xba400f84350c42 0x100c1a389a1091a 0xc0f581231686)))))) (q (q (q (q (q (w 0xd241ac41239a2e 0xba637986eb068e 0xba45a183471d15 0xc68b81eb0246) (w 0x7ae69c8a928247 0x2a4c68e813b1df9 0x4c40848efa85d3 0xd6624a852c8213)) (q (w 0x2aaa201c34900c2 0xf04296cb4b13b6 0x197419e86ec8b83 0x123400f84aa8c33) (w 0x7341f584aa8d23 0x3b0c0d98691043a 0x1c2c007825d0dde 0x146c73c8efd01ee))) (q (q (w 0x16f424689bb09f6 0x199403580690b76 0x26ea348c40f0006 0x15e40fd86939c3e) (w 0x1ac2f385eb0d4a 0x1a4420780030cca 0x10dc27b41fb8246 0x1a9434946ed809e)) (q (w 0x7ec376883f0c46 0xc332840f0d22 0x129a0fdc0690246 0x391c42744a79dfa) (w 0xdb63708ec306da 0x213a348c0690e16 0x117c349c3ef0076 0xc34886ef08aa)))) (q (q (q (w 0x186c00f85bb0b7a 0x2b620fdc12303f6 0xcfc1b646918076 0x27141eb436d8e16) (w 0x128c10f821107de 0xec0a980d506e2 0x145c12e826b109e 0x1bbc3338f3f1cf2)) (q (w 0x34342eb87388ddb 0x1bbc3338f3f0dda 0x9741b846ed891a 0x1c2c1b686ec8e1f) (w 0x48c2de85bb03f6 0x4ec377436d8006 0x2b2419e86ee8ddb 0x1ce6246851b0a2e))) (q (q (w 0x1ce4253c4a71525 0x7c24681fb0006 0x48c385836d0c36 0x1ce419f86ee8e73) (w 0x1ce6091870b0006 0x2a2c42786910b19 0x1ae4135882715c6 0x3af45a084fd0a2e)) (q (w 0x19c253861b003e 0x16f439c86250ce2 0x7c24681fb0b76 0x2ffc091836d0c36) (w 0xdb62058e9e83f7 0x129e76285591221 0x24ea0fdc1fb1341 0x1af470e85ff05be))))) (q (q (q (q (w 0x4fc06945598d72 0x8441864691826a 0x2d3c14c47399392 0x186c00f86928f4f) (w 0x1a4e332845508be 0x4ec27d85d70c8d 0x12343498e031e7e 0x1bac37382470b7a)) (q (w 0xc09185bb03f6 0x103c41f41fb9342 0x191e5838b72848f 0x2292349cec30ddd) (w 0x19c338480b8ad6 0x2d346c2484f80d2 0x102c4de8f4a914b 0x3cb46d284f301ce))) (q (q (w 0x26a6246851909ea 0x26ee4e686c51a85 0x7ec4d4c9a91341 0xcae210832a93b7) (w 0x170a210cb0d03f5 0x1084279840b0bae 0x159a0fdc9db03f6 0x3c8c0fd45678f4e)) (q (w 0x1bd418389a083f7 0x103407b84fa93b7 0x1bba206c0690022 0xd2c3774a8b869a) (w 0x2b660348ea2956f 0x356407b8b650d9d 0x25aa545ca8b16da 0x3d7a583c9670c4e)))) (q (q (q (w 0x7ee0fd842114b2 0x77412ac79d04a9 0x3c8c0fd4421887a 0x243c5a588f683f7) (w 0x23e23cec97f1272 0x296649d89111696 0x116c20a4b0f9302 0x23a456b8918968b)) (q (w 0x24943138b4d924e 0x2dea60fc923124e 0x25b266cc24f0c66 0x2e5c0014c25984a) (w 0xe040438ef2972f 0xb043a3816103c6 0x244c13683110586 0x1bba043c89b10ca))) (q (q (w 0x5e45cb86e7163a 0x1ae441387d31456 0x17fc4c1800309fa 0x7ec0918991132e) (w 0x369c1888cc68703 0x1bba5cbc26d05be 0x143c7134cc7861e 0xcfc098870e9a03)) (q (w 0x314e17f8f2d18a6 0x25b46298d0112bd 0x244c1368b97127a 0x13cc06b840b0d26) (w 0x16f4001838109ea 0x17fc49489830ac6 0x7ec0918991132e 0x13ac1b6883e8703))))))) (q (q (q (q (q (q (w 0x9b4680436d8d4a 0x25b4385833b1226 0x123437386ef12be 0x265c2ff838118a7) (w 0x48c49489910006 0x26a40fd89830ac6 0x1ed43af817e8703 0x107c21e85dc8ebf)) (q (w 0x77c515867b1016 0x9443e987fb0fd6 0x209c4148a250f9a 0x265c6d382df16f6) (w 0x17cc4c186270ac6 0x1f943fa443d9316 0x1f36586843c8bbb 0x16f40da8381127a))) (q (q (w 0x135409189911252 0xd744ef49a983f6 0x2bd413683c30586 0x119c545896d1226) (w 0x1d643fb867b0cfa 0x1fb43f3877d15c6 0x35c1fb880b0fd2 0x21944d484f509e6)) (q (w 0x260c31388c51136 0x10f4663898b0be6 0x16f40da8381127a 0x7ec49484d51322) (w 0xd7679180030246 0x202c4fa82070841 0x20a43e987eb1456 0x355c589841f104e)))) (q (q (q (w 0x17cc33e867b132e 0x10864c8898b0c4e 0x3bf419f813106e1 0x2e840bc82db0506) (w 0x1fac3e988291456 0x13cc1fb89f10fd2 0x92c21084fd09ea 0x135408387f70cfa)) (q (w 0x17cc3138929036a 0x265c1ad89911316 0x158c4cb8c530263 0x262c2f989291306) (w 0xe041ae89db1322 0x7ec09185bd0006 0x21c1a68c4e86bb 0x1f4c3c18a2b0afe))) (q (q (w 0xb7c413882119b2 0x26444cb85ff1b4e 0x260c2b181231252 0x199462285c5127a) (w 0x7ec1ae80030cce 0x369474884f4810f 0x147c2a889bb0703 0x199462281230b7a)) (q (w 0x7ec1ae80030cce 0x1854519443d810e 0x732275c9cd09d6 0xabc2f683ed02e2) (w 0x7c2e18d5b0816 0x60c59e89bd04f6 0x124c24a87c309d6 0x199c043843d0d4a))))) (q (q (q (q (w 0x48c2dd85bd0006 0x1f34043c1fb06ba 0x24a42de81b5127a 0x13540fd81231322) (w 0x1f4c7748a00839b 0x3bf41fb880b0fd2 0x260c0e684f509e6 0x262c2f9835d109e)) (q (w 0x7ec09180871322 0x121c67540879e46 0x3afa0e6c2270b1a 0x1f4c51581790a2e) (w 0x17fc27e86b9104e 0xabe4c181231322 0x89c2c682730aa9 0xabc4af896d184a))) (q (q (w 0x1ae4413882915c6 0x158c462886509fa 0x47c04386251306 0xc3328667188a) (w 0x265c2ff892906ba 0xabe0fd81231322 0x20a457181cd0e8d 0x60416d86bb104e)) (q (w 0x25b4489825d04da 0x1f0c14a805302ba 0x39c09c840b0bae 0x369427a84f301e2) (w 0x21944cb85ff055e 0x16f44948991118a 0x18944c185630246 0x199c622833f023e)))) (q (q (q (w 0xc0fd835d0cca 0x1bd43754181810e 0x9b42b38912839b 0x12344af896d1a02) (w 0x7344cb81810bfe 0x19943338c45067e 0x16f449489910006 0x7ec4c185630246)) (q (w 0x9520c0c08706ba 0x280433e880b040e 0x1fa41e28227074e 0x1d0c1d187cf0fea) (w 0x11f4400874706a6 0x244c4af896d04da 0x135437a8b15060e 0x158c2de81b50006))) (q (q (w 0xd6c1ae86251306 0x262c2f98929010e 0x7ec09189910302 0x2c4c5b78420839b) (w 0x143c4cb898b1322 0x265c098848d12be 0x21c1ad8181039a 0xc26a85bd036a)) (q (w 0x7ec49489830246 0x13cc3b184fa810f 0x241c2e088ee8263 0x3ae20c0c9311286) (w 0x16cc60241cd94d2 0x1e7212ac08703f7 0x1f8c3f3878113e2 0x170448a42af8fb6)))))) (q (q (q (q (q (w 0x24ac4a888fd127e 0x1df457181cc860f 0x7344138dbc839b 0x369a183cb41060e) (w 0x24dc2fc89f113de 0xd76491897f130a 0x247c4b782af1b59 0x13ec1fb835d060e)) (q (w 0x2b241a6833f0276 0xba427e85170a36 0x1a0c00f8255091a 0x314437386250cba) (w 0x16d42d986f70dd6 0x18e44b142af810e 0x18e44a942e992b6 0x18e44b443079296))) (q (q (w 0x3bac48e435d92e2 0xba42fc8e3a87db 0x24c448e895b12c6 0x5e46ce442192c2) (w 0x121e3588086887b 0x13244a58ecb1a79 0x10843a088211422 0x21c15785b314e2)) (q (w 0x13ae6cb8a688843 0x1f6a2aac4c112d1 0x259a2b3ca690072 0x18e41dc45bb8982) (w 0x36f44108a111e4e 0x254c4d28c128773 0x123425284fd0772 0x1c0c15785b30842)))) (q (q (q (w 0x121c346801f010e 0x2b8c534896e8773 0x3c2c49f8b19106a 0xee4495899b12a2) (w 0x1c0c1578b410b66 0xaca1dcc087090e 0xe943928959195a 0xb7c6d38673105a)) (q (w 0x25244c289370bf2 0x248c47a898712fe 0x1c0c346801f0772 0x16d42d982af090e) (w 0x15dc42142af810e 0x15443fe86a71aee 0xe9666288f08567 0xee653f8ae51555))) (q (q (w 0x2332210c16b0061 0x232a243c8d10a5a 0x134446b45bd898e 0x185659680868b83) (w 0x121a099c0a50265 0x121e1e08563098e 0x121e24384c51195 0x235c65687791695)) (q (w 0x1d0647889331212 0x24bc3dc8ea511a5 0x4cc3a0848711da 0x16cc272803f0566) (w 0x95430a848d0b6a 0x3212243c2af010e 0x121c4b080870b66 0xacc1dc89148c2b))))) (q (q (q (q (w 0x25bc1e0856311fa 0x24ac4a88615091a 0x21c2da85b3090e 0x16cc78b43b9855e) (w 0xabc53c83b912c6 0x2b46894487810e 0x64c47287e30546 0x245c099887f04da)) (q (w 0xf044b888ff0566 0x24b4243848d12e2 0x16d401f83b912a6 0xabc0438a790b66) (w 0xa8c3be82888773 0xc8c13688db106a 0xacc48681331ea2 0x261c12a848d1d6e))) (q (q (w 0x29e41dc892311ea 0x16cc2da803f055e 0x12ec52b4255810e 0x1244c442af9476) (w 0x95415743b9836e 0x121e37c8a868783 0x103c123804f09ed 0x1bbc1b6834d1dae)) (q (w 0x1fbc2ff8cd10c4a 0x1a944ae88ef1262 0xdb625d8493092a 0x3b5c13d81a7048d) (w 0x189451586ef02f2 0x17fc4138cd10fa6 0x23c461e89331006 0x1254352836d12d6)))) (q (q (q (w 0x339415984870926 0x91e04382550782 0x23bc483822d1261 0x1dec5a5436d92ba) (w 0x23e448884a71276 0x38a41368902890f 0x23c414e8908894f 0x209c3be84bb13fa)) (q (w 0x121c2ff84a71b4e 0x33941238b3106da 0x9541e080870ac6 0x91e0438e6b17da) (w 0x23bc498862719a1 0x2c1c66844a792b6 0x12ec47889691266 0x2cc427bcea1094e))) (q (q (w 0xf0467282471d7a 0x21c7358255010e 0xd52123cbf317da 0xa4c09f83c19dba) (w 0x24b230ac831052e 0x334449847419da6 0x1f64574475991de 0x210c40f476395ae)) (q (w 0x1f0e01782968f73 0x22323e6cec912a9 0x1f344a147d98016 0x27c74947cd92b6) (w 0x3cc46dc87ed9ec6 0x154415988770b72 0x189c2b347fd891a 0xee44ca895312e2))))))))) (q (q (q (q (q (q (q (q (w 0x1ff466e8b411982 0x19c19c8eaa8773 0x1c1c7688d770182 0x12ac35888250a2e) (w 0xee451689a5094a 0x12343fe861b003e 0x210c01882968773 0x16e479884ab013e)) (q (w 0x12342a882b310ee 0x3a0c09882948acf 0x1ff6353840d0732 0x9fc1a680a50181) (w 0x5cc0b782970526 0x7c64087fd0af6 0x1a9c2b3861b15ba 0x91c24682550772))) (q (q (w 0x21dc6dc43b9810e 0x1234255809f0aa2 0x15446dc456784aa 0x188c10f821d15e6) (w 0x159c00f83b1075a 0x159e12a85bf091a 0x263a418cc971d75 0x163243fcd910c4e)) (q (w 0x92c418887f19b6 0x13ec0ab86dd06e2 0x9ac1f783bb0722 0xbfc03b8db9081a) (w 0x2d041dc86b10e0e 0x269401e8c811d7a 0x12ac04f84a50a2e 0x16fc2b3861b003e)))) (q (q (q (w 0x91c043848d04aa 0xcc0328ace8497 0x145c04f88770067 0x269425284ab007a) (w 0x1f3a418c48d0aa2 0x2b413681931a22 0x1f242b1857f0546 0x200c03d87af00da)) (q (w 0x87c10e813315e6 0xeb41f585f10c46 0x20c41ce801f0762 0xffa036c48d0aa2) (w 0xdfc222872713f2 0x2bd440586271836 0x307c3ce8a591536 0x1df457187fb0fd6))) (q (q (w 0x3d0c35f88271052 0x1a9a03dcebd1682 0x103413583ef1b42 0x1ebc03b80328f5f) (w 0x27c598807b05b6 0x12ac01e84fd0a2e 0x7c64089a5094a 0xf64125806d0c36)) (q (w 0x21c12a84d50b7e 0xee4123848d0932 0x12cc20683d48067 0x28cc3eb873880db) (w 0x39e417f8d6f0332 0x60c15384a50a2e 0x1b43f68db90af2 0x16e424682551902))))) (q (q (q (q (w 0x128c731407b810e 0x7c27983af0c46 0x1ec0cccca31e62 0x21c2dc848d04aa) (w 0x39e45488d4280f7 0x184018801d03d6 0x16e464087ed00da 0x1b6043848d0aa2)) (q (w 0x2a420ccc48d0331 0x92e03b86a702e6 0x18403280631591 0x6cc03380f6875f) (w 0x350c1cc8a9109f6 0xebc246824b0d4e 0x39e44d280250496 0x1fb4640848d0a2e))) (q (q (w 0x21c2dc819900da 0x95412383b90066 0xcc2dc8199094a 0x91c246808704aa) (w 0x24ec2b5852c8067 0x262447c8ead1222 0x36b207bc92712d6 0x188a0e6cae3039a)) (q (w 0x1a472c4247886e 0x264c317899a8497 0xee6646896a875f 0x25621eacb7f0eb1) (w 0x12ce01983e587ca 0xe44198abd12cd 0x261c259856712fe 0xcc4c282551302)))) (q (q (q (w 0x11ac01c8cb28a5b 0x1ec4a4897f1b22 0x12cc043852d0b72 0x9544c085ff130e) (w 0x236a03dc033130a 0x1c9418782dd1462 0x369c312882d0dde 0x23d4598893719a2)) (q (w 0x1b2296c9810bfe 0x261429685b90332 0x1ec04380331246 0x39e2036c2550966) (w 0x129403b80251522 0x1a9c3c78173134a 0x32043f6848d0ffa 0x261429685b90332))) (q (q (w 0x1ec04380331246 0x2c8a2b3c4b304aa 0x1be462386e70fee 0xa7c4e947598bfe) (w 0x209c4d2877d11b6 0x1d6449b8da70622 0x25fc2b3890d04da 0x25240cc846b00da)) (q (w 0x248c4b3852d0b72 0x21c25985ff00f6 0xcc4c282551302 0x3a5c4e682308067) (w 0x284652406d8dfa 0x1b0c6b7827d02d6 0x18540168613137a 0xacc35284950926)))))) (q (q (q (q (q (w 0x1ee5fa851f00da 0x2ee454685391cbd 0x2504499890311d6 0x8c625d89068333) (w 0x1dfc4ec8a4f19c9 0x8c611881931696 0x8c44b88bc91211 0x2c642b18bfa8463)) (q (w 0x23fc1d288e70c5e 0x24620ccc1990462 0x24b447489011792 0x2fd4750807b0332) (w 0x1ee043803300da 0x10dc6b7821d1399 0x66654486ff14ba 0x21c019806d1d41))) (q (q (w 0x9562f98bba8463 0x246429c82531a9d 0x247c49688e9124a 0x256c25d8968874b) (w 0x14b62f98ad68967 0x20dc3fd84b317d2 0xe946188ce51632 0x8c4036887f0332)) (q (w 0xf9403d80870066 0x1b2a03dc0871cd6 0x14744e68ce9043a 0xe9637886b08463) (w 0x1ee019808700f6 0x4424a8b4509f5 0x26f479d408796da 0x2a4c252810b003e)))) (q (q (q (w 0x1ec24685190952 0x12ec48440338066 0x23408580a880f7 0x32942108b528a3b) (w 0x33922b3c4950926 0x1c9470c42af855e 0xa7c5574615905a 0x295c4b1475984da)) (q (w 0x1de63bc87588f1f 0x17b23d7cad90ddd 0x9f23e4c5df1aaa 0x17cc6c547d78136) (w 0x20c677389628fdb 0xd8a446c0330d65 0x14e45c1425784ae 0x18f40cb8ec69353))) (q (q (w 0x1c403983669377 0x22e610f88b893a7 0x34524edc38b1ab9 0x1bec30c49df8836) (w 0x27be1588df48c33 0x2b2a4f8c5791729 0x124460b4a258aea 0x1c8e02687229467)) (q (w 0x358243fc58910fd 0x1343ea4a598cce 0x29762d48a808fab 0x3c22534c56b1d31) (w 0x128c79d4a718286 0x2a1e1988e549503 0x2b12545c0511ce1 0x3469f46c78d8e))))) (q (q (q (q (w 0x2a466b48bc2951b 0x14a555c6d11b19 0x21e425240fb81f6 0xb1e13682c690f3) (w 0x201200bc4c1002d 0xbdc6c048059ad2 0x21fe33a887e955f 0x37f2270c47f09c1)) (q (w 0x1b1c23b4ac58602 0x1b1e3688ede88ef 0x6f243cc48d10f1 0x1fac3a141bd853a) (w 0x2b3e10b869a9597 0x1fba57ac62712b5 0x2c3d947ef8016 0x23b23d9c009001a))) (q (q (w 0x1fb2586c905100e 0x4dc5c74b158c4e 0x16e45e885530282 0x2cf66028b238076) (w 0x1fba269c6f709a5 0x332a3f7c009001a 0x28e46024b458976 0x2dfe19e8e0496a7)) (q (w 0x4725c7c9691996 0x151c0c04b9581d6 0x1bdc26988230696 0x16e4708418192aa) (w 0x129c3138ab91d8e 0xdb2253c7cd12b6 0x382c159436d945a 0xdb61b68c0489a7)))) (q (q (q (w 0xd2c6318ef509a5 0x28ac0bc84a706da 0x20a43e98ae30ff6 0x1fbc2ff86bb104e) (w 0xb7c446854b0a92 0x1fbc0c0895d1262 0x606446854b0a92 0x1abc3b185b911dd)) (q (w 0x1ba21b6c931120e 0xdb41a58293048a 0x256c31385f3180a 0x1b4378895d0a3e) (w 0x152c3f7818112c2 0x1aca0c0c88d0a92 0x258c52b836d83f6 0x3a9c59187be894f))) (q (q (w 0x14bc6e18bb71286 0x24c44b1831312ba 0x208c0c582929047 0x258c189852f1b86) (w 0x3c045ab895d1262 0x22340c084a700da 0x335c61082968303 0x242411688f0894f)) (q (w 0x28b424384bb1266 0x13da243cbf1180a 0x382c77a84d30bfe 0x332c4b5834b18c6) (w 0x15242a584870976 0x121e5f8888d06da 0x121a27bcb7711e1 0x12ec0c04487874a))))))) (q (q (q (q (q (q (w 0x23ac77b89029047 0x23c459e8ea694af 0xed441a877d1696 0x208c4b889331212) (w 0xdb4243888d0a5e 0x62c6e148238302 0x24cc4b582930626 0x2d5c41184bb12e2)) (q (w 0x6041b684871e02 0xf945f6888d0a5e 0xaba0c0c3e50ac6 0xf945988b530332) (w 0x6ca0c0c9a10302 0x8e60eb81d30472 0x158c157c26d17cd 0x121e5a287ee86db))) (q (q (w 0x2a9a411c1071065 0x15dc539488d94f6 0xc3c312861c94e7 0x19253dc6d70da6) (w 0x103c3288a7313ee 0x2d161a38c229647 0x387c12382cf0bd5 0x27dc7828f0709f6)) (q (w 0x152469a840f0cca 0x15dc20885ee96af 0x296633381f714b2 0x37ca5d0c4111da9) (w 0x100a5dbc3470692 0x2eee033854b1742 0x347a5e1c0f30042 0x2f0a52cca5901ea)))) (q (q (q (w 0x93c33e4bc98692 0x11ac581847897cf 0x152c3754b038c4e 0x1bdc6288b450fde) (w 0x2c7c1b34b459676 0xd243754be98cfa 0xf0c2b64bf18a96 0xc5412783648adb)) (q (w 0x2fee67181fc849f 0x296469a8bc31be5 0x335c59c88ae982f 0x2f0c66548af9842) (w 0x3be259cca591a6a 0x307e6b8805301da 0x2582610cb03125d 0x1f364ac895d0f9a))) (q (q (w 0x264c4a88b031319 0x100e2a584029847 0x29cc3e1c0310f85 0x29c41ab4c2598de) (w 0x3ec51384931dea 0x2bac68d851d0c26 0xbe40c3827d139a 0x874431858a95d7)) (q (w 0x9ec6128aeb0312 0xf447064aeb85f2 0x10445808f450bbe 0x2c242a943d18926) (w 0x10d46d28c650bbf 0x124c1e88623048e 0x46413e43d18822 0x13ec165840b0233))))) (q (q (q (q (w 0x3d424a864b06b2 0x188c12389e686b3 0x192e2058d70848f 0x30342a9836b0ec2) (w 0x3d4123814506b2 0x61c1e88db9092a 0x218c16841458302 0x624156821d0436)) (q (w 0xdaa0a2c181028a 0x3d412384fb181a 0x102c1e88db9092a 0x51413d8d7105ea) (w 0x28520a2c18115d6 0x3b44de827b10c6 0xbe46be82a705ae 0x514770824783f2))) (q (q (w 0x1e3c4ac41458302 0x346c30980fa86b3 0xbc6d440fb939a 0x162c018806300c2) (w 0x3ee17c80fb1822 0xab40c4821b1b3d 0xf4625d835886d7 0x1a942bb857901f6)) (q (w 0x147a0a2c181028a 0x2a845e1451f8de2 0x1fba3c7ca590016 0x1e3c5dd87ef8976) (w 0x51452c851f16ae 0x18424341458302 0x29cc243cb2300c6 0x194c0fb8e9c90c7)))) (q (q (q (w 0x604431814483ef 0x26c05c809493cf 0xb4c45c8f10942b 0x3d41ab80091e4a) (w 0x2c2650a8ea69603 0x279c24a80f51602 0x6040a281f7184a 0xd0c05f829493cf)) (q (w 0xb2c0e182929603 0x22e404a89ab0d32 0x3c9473f85b504f2 0x3d420784fb08a6) (w 0xa5a4d5cb010012 0x176c42186990386 0x15dc4d58d9f04fa 0x13ec2298e7f0b6a))) (q (q (w 0x2407a86a5081e 0xb2c14a41c39602 0x9fc45c88430bd6 0x3c9420781c304f6) (w 0x2c0473f85770012 0x70c1a084d28387 0x15dc3528181090e 0x121e6d781448387)) (q (w 0x1a94595864b09f5 0x1a9458444d381ea 0x7ec34c464b81ea 0xb4c22988b904ca) (w 0xd5c0048f2519c6 0x192c73f84d301ea 0x1a9424382b310c6 0x3c040a2818113ce)))))) (q (q (q (q (q (w 0x6044f3886309a6 0x6e46b841fb828a 0x194400580f305ae 0x15e40fc81f71d3a) (w 0x7ec25d8b448373 0x5160c081450372 0x3bd42778a2d0a51 0x7de0c080f30926)) (q (w 0x7dc27985df10f5 0x10d421580f30862 0x273460f8ef91a36 0x60417c827b030e) (w 0x35dc24987b883ef 0x12ec41841fb8d4e 0x31bc0a281f703f6 0x3c8459e851c83ef))) (q (q (w 0x9f40c389cd1df2 0x15ec0c082f904f6 0x3d6a0fbc14503ee 0x95447741fb9422) (w 0x24c44ae896312b6 0x114e6be830f0976 0xbe40fb827b055a 0x7de1e881450302)) (q (w 0x51413d816d08a5 0x7dc0c082f9054e 0x8c413d41f787a2 0x8c617c86f10d9a) (w 0x1f32229c2710e29 0x6040fb8231145a 0xd146eb4487828a 0x121e25d848689df)))) (q (q (q (w 0x1d8a294cd2d1011 0x263448a88fd0c4e 0xd1408245df927e 0x1d8c56b89070fee) (w 0x256c4b088ef0c4e 0x256445b893112ba 0x8c475e84870976 0x2d040c084d503ee)) (q (w 0xe44194105828a 0x258c243c9a903ef 0x25644ad8961168a 0x514082806d0976) (w 0x125407d41058302 0x15e412341459006 0x15dc0a2424780da 0x516036824715d6))) (q (q (w 0x309435281c30565 0x95a0e1c1810372 0x1dcc392814f05ce 0x26c402f882d0e62) (w 0x2e9453a86450936 0x17e18c86d5089a 0xa7c0f2805b016d 0x6541478cfd02d2)) (q (w 0xc6435084810e2a 0x359a02dc7490efa 0x16c24e87470742 0x9ec3b5809702f2) (w 0xb6c399872f04fa 0x287c69486bd0a2a 0x17c41a88330f76 0x6dc2b186090c16))))) (q (q (q (q (w 0x17e14f80b680b7 0x120c4da828f19fa 0x161205bc3190d42 0xec1d0823902f2) (w 0x9c41378ea70e2a 0x1cfc3a480b70e8e 0x1df450886d50c8a 0x208429e853b0fa6)) (q (w 0x2ab47208945104e 0x6d42da805b153a 0x222c45d88550562 0x259c2b189550b8a) (w 0x1e6202dc9090632 0x1cc4416814f05ce 0x2e9453a89b10936 0x13243db40b78632))) (q (q (w 0x1f2c28a849b0e62 0x2dc4198839143e 0xa743d086430c8a 0x16c47887891b6a) (w 0x6dc0dc81c31212 0x32644b78a3b0ac6 0x22ec42a8181028a 0x24cc4b389551116)) (q (w 0x35f202dc10512e2 0x7ec4fa830f03b2 0x5e42c087cf0fca 0x17cc17c856b04f6) (w 0x25c40c0806d12d6 0x259c02d896906ba 0x326c4a2406d820a 0x25bc51d85f9153a)))) (q (q (q (w 0x25c402d896900da 0x16e082896712aa 0x1bdc6288bf11995 0x2eec665406d9676) (w 0x296428f8b570f1e 0x5843af40b780da 0x181c40589f507fe 0x1fac1d08a2b15ae)) (q (w 0x11a423387d30ff6 0x1c7c41388291536 0x2c1c64c896f1382 0x2dc4b482311d7a) (w 0x16c036896b0ac6 0x4144aa89671266 0x13e202dc18109aa 0xf4205bc40f1e0a))) (q (q (w 0x1fba082c05b17ea 0x1be45ab8a5917e2 0x16c0c08bf5020a 0x258c3df8f32820b) (w 0x12ec4ac8b9d12b6 0x273410c8305020a 0x60437f8def1512 0x37ba082c3d100b6)) (q (w 0x51619a86f908ee 0x2a1c1b981c91755 0x41437c83351bbe 0x16c0c08a6505da) (w 0x4145a9805a820b 0x5a65e282ac820b 0x28ea0e1c2ad05a1 0x25c44b3805b0332)))))))) (q (q (q (q (q (q (w 0x18444e24199820a 0xdac40182ad0312 0x72653281b91ca6 0x17e454e8a391289) (w 0x1c044b781c912d2 0x255402d81810332 0x13da0ccc10512ce 0x24244138ae31dee)) (q (w 0x2e3c19b8de51626 0x32644b78b391bf2 0x2fc4374896b0a92 0xcd403686eb028a) (w 0x25544b381990df2 0x16e0c0805b020a 0x26544a98b15131d 0x23d2036cb41130e))) (q (q (w 0x382a082c9810a5a 0xbcc49c41458682 0xe3c6ff4181926e 0x5cc14d419987e2) (w 0x796082897e8393 0x13d20fdc06d12c5 0xa5210cc4fb1c56 0x370a118c2971486)) (q (w 0x249a123c3ed0f7e 0x10b41354257961e 0x1b5a135c3f307e2 0xb5a0bacd5302ea) (w 0x2b9c449423f847e 0xcde0cf81d4860b 0x1ae2174c2e912b1 0x134311435d9132)))) (q (q (q (w 0xcd4375436b809e 0xfb62ef899287a3 0xffe03380691741 0x11a646d81b711bd) (w 0x22a223bca3b12cd 0x41c3ed4481898e 0x120e5c586d6820f 0x13de0c9862f1545)) (q (w 0x174201cc0390fed 0x11a447145158ad6 0xc1e18389488a3f 0x1b02253c145094d) (w 0x14ee75e8b411576 0x117e2ce845f0b41 0x14f62d08df90b35 0x30122c2c62912b5))) (q (q (w 0x27b42ce464b8b5a 0x1aca29ec53d1486 0x1b0602d864b8c96 0x1c064a686291295) (w 0x1d7e0f886110bd1 0xb622c2c58512b9 0x11842cd477397f6 0x101c16a478f88ba)) (q (w 0x2bf4369479989e2 0x1f3603387728f43 0x2cda3f2cbaf12b9 0xd1c72547ef96de) (w 0x1fb62b287ec9007 0x1f32088c11102b1 0x43c20647cd8692 0x17ba418c4fb09e6))))) (q (q (q (q (w 0x313440f46638cc6 0x21ee30d801e90c7 0x22a444cc4c51995 0x2d54586892e91c7) (w 0x73645281cd0ff2 0x24dc129815117d1 0x17d40e688db11ea 0x3dc4c041cd914a)) (q (w 0x24dc610893281ef 0xb7c43581cc9357 0x3dc45285f51356 0x3c3a07bce15182a) (w 0x13c421c839d0ce6 0xb6430d82db1ae2 0x3dc60a8eb105a2 0x13444a440f78ac2))) (q (q (w 0x361c00f41cd91b6 0x24143b188ec8ce7 0x26bc5d848a5929a 0x36b40838968936b) (w 0x26d64da88a4820f 0x26ae49d89ab1271 0x41e5a089b5020d 0x26d66518d870bdd)) (q (w 0x12063d981330901 0x26d665189b50bd5 0x369a4e0cc7911a1 0xfb44c246158c2a) (w 0x38621f6cebd1682 0x24444b589270ef2 0x1314467477991be 0x17d44d549c5923e)))) (q (q (q (w 0x24224e6c93b1272 0x279e30a8905098e 0x279c46b84c111a5 0x17fc3bc49e7938a) (w 0x28ee262890893db 0x28b446546158c2a 0x185446d88cd100e 0x27b44f389c505be)) (q (w 0x2cc44e083e70ef2 0x185635886f70de2 0x1aca403c4c11209 0x2afc4d289e7803e) (w 0x27b62468d83014a 0x246a04ec09d0955 0x27b430a4a878982 0x2a2626288d08c2b))) (q (q (w 0x7645aa85dd0a29 0x3c3c31380f7114a 0x15847a786e300fa 0x3c3c31381071d7a) (w 0x73475e8f4f091a 0x1ac437b86f11662 0x3de2408cca80fb 0x41e2a484d300c9)) (q (w 0x154443b840301ee 0x1234353807d14b2 0x9430a86b10de2 0x25a401c8b5480fb) (w 0x3dc5818f0c81ef 0x3de37886f71d7a 0x3dc46984c51289 0x73435886f71e9e)))))) (q (q (q (q (q (w 0x9a433984a481ef 0x12343c686a71cf2 0x100e5dd88ae839b 0x120626884c111ad) (w 0x29642a881b30399 0x1234012807d01ee 0x185435886f71662 0x3de0348bba80fb)) (q (w 0x301a03ec9ed00f9 0x103c1ca84fb0aee 0xe562a48665039b 0x1b8c37081cd176d) (w 0x1f44e68551182e 0x1bdc3788b31091a 0x2a7a03ec6150d62 0x28f450f8ce109fa))) (q (q (w 0xc5c1378cea839b 0xa34534859304e2 0x7343bd87db0516 0x262447c80ad0326) (w 0x218446f891112d6 0x3af45a089811186 0x1fdc56b428b90d6 0x239c4878627039a)) (q (w 0x2374262896889a7 0x23c22eec7630c4e 0x17743c6c8cb098a 0x22963e98a2a8bbb) (w 0x134e2698b410bb9 0x52c34082e5179d 0x1fdc190824f1026 0x54412981cd0f26)))) (q (q (q (w 0x236c4bf890d11ea 0xa2c269885b1122 0x123451686a710d6 0x13144b5414b9d7a) (w 0x27b40a5424f91be 0x21dc08388e28297 0x3dc52c89ed0d4e 0x1f40a5848d0aa2)) (q (w 0x1bc430a8b310dee 0x12341ca41078d62 0x295c0e687da8297 0x24e42ff8a2d0d4e) (w 0x52c5db41cd926e 0x24ec0e68551182e 0x2cc4246807d020e 0x185435886f70de2))) (q (q (w 0x25bc75e8c2280fb 0x1bc403e86f7130a 0x52c70041078d62 0x123452c855101ee) (w 0x41c51683ec81ef 0x1f407b86f71662 0x1f635886f10c2a 0x3de14b82290525)) (q (w 0x34c46bb88730ddd 0x32083c1af048a 0x13ca0e6c5490a96 0x32040e687fd14b6) (w 0xe64083819f071e 0x2b7407b81730062 0xc603e848d0d4e 0x152c3718e0b0531))))) (q (q (q (q (w 0x27b401840f78a92 0x154469a84028063 0x41e142834514b2 0x1acc2df80f70065) (w 0x1ac437881070dee 0x3de018848d00fa 0xc2083cce704d5 0x123407b8a2d0566)) (q (w 0x1e2c3b9403180fa 0x1a9c2ba8295174e 0x165414b407d868a 0x1f0a07bcc6f0116) (w 0x12ac07b87fd1d5e 0xc424686b310ba 0x152c43982308453 0x12ac11480f70a92))) (q (q (w 0x1f4018848d0d66 0x3de246803113da 0x32bc3598c1910f5 0x27b403e80f71502) (w 0x12344e7848d0062 0x27ec3e3407d8062 0x15cc2ba8179002a 0x1a9c6b988250ac2)) (q (w 0x267425284fd0a2e 0xc42468caf176a 0x24146f1891a802b 0x1c9464382531566) (w 0x36f4414882d0ff6 0x24ea07bcc1518fe 0x3dc114c9930ef2 0x26742528ebd09fa)))) (w 0x2ed400a807d091a 0x56598803113da 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1144050660432199899),(3,15089733908562725355524),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,631424684523306068968887353540),(11,732940296161460816355380297769),(14,106663500726409),(15,129758010237125),(16,1058450378587398298),(17,15385080012813586153514),(18,13423018121),(22,9335119983614356635794),(23,106663500767378),(24,1148554809613967573),(25,1049465171914481850),(27,89464679944441726964629529),(28,24764194923),(30,11275534473),(31,13423149193),(32,131954281685163),(36,824228559186649191),(37,15089778950057228369924),(41,13691617436),(45,136904634491092),(47,688320656146126612370754297874),(48,106663500832914),(49,106664373272722),(50,113812473921682),(54,76775645036653103243313237),(59,14094401699),(60,105563922088088),(61,12214509622),(65,1270064574820999191),(67,72241951834150564043260051),(68,124824616366432827151122451),(76,2535581008154745324392071835992068),(78,959382182505422995),(84,954848893111279762),(90,1582161660512826952449269436645382),(91,8670960626971926872218),(96,86871620378770),(97,100066162573463),(98,100066162565266),(103,117108727029910),(114,144292685089085652270550895188233391587332),(125,5152358508019875212228036843233442),(126,864788446912536744),(128,3858156880637391879129872562009310750438457350),(130,911196412949475699200350797889),(131,72544109502069129197691016),(132,927843789497966747),(136,12886220958),(137,8670987630974753603747),(140,121509726617772),(145,1117025214377279707),(146,209465488687166),(149,117112149319766),(150,12617883819),(151,130869688240410236721250326),(152,8191340772507713486999),(153,959366787463585928),(162,102816619552937),(165,77077691956552683652341922),(171,10805797016),(172,105563922088092),(173,13691740308),(175,195720317820963),(178,1342104577746755623),(180,128654538793125),(186,115461049885357061880930398),(191,1315075283132653602),(192,70730646814490666866311206),(196,94569275629730),(204,8560311683878368100488),(211,1135019818925662394),(214,819750800968704162),(215,1035923583082487970),(216,1035927981531660455),(217,1035927981531652258),(219,69827377897575),(220,1085496717510926499),(222,6490995032429204203442332252954665),(224,1333096278779002897),(225,855787295844139173),(228,1022421581299998870),(230,1148540515224412334),(241,1342130966160039973),(242,911196413097328906852962713665),(245,67103500542409780936261790),(250,1058459173606678686),(251,25703719019),(253,76775645036653104049225854),(256,1342104578082299938),(260,1657386792661942317),(261,1148539963321016431),(266,11879686292),(268,70730351788228314702299290),(272,120960977641668),(275,1914091971288031279),(276,76171181937670413842841712),(277,140754468872405),(278,37783101291024319775170601),(279,1603350193397997645),(284,70126183859670450447859848),(285,1153061707239121071),(287,103366643802266),(289,1144028117624897718),(291,4300331404681091761832755601326164),(293,1144046262788341919),(294,106180727463770712962270805918442837819396),(295,16107372656),(298,4685981960308353646633),(299,767595368392479715489584840816),(306,864788446912544936),(307,1080961229026328744),(308,72544109330914749023830152),(315,163425616602532670644250787844),(324,6288116485770747807882732737282089),(339,12617851043),(342,11476992165),(343,4685914399168258334775),(345,1058472370363621544),(349,196819494387719),(355,427426556495008514277295351661830611288080),(362,7527140881267734954138),(366,11806425149670294888473),(368,1139547610694721729),(372,9371999958215322099796),(373,307032101584110996091390001156),(375,112163139592379),(377,572015983461122086),(383,13691789501),(386,11474739607242592477278),(387,9371999958214516793416),(398,25502392397),(399,1153027620230897819),(402,1139547610426187969),(403,140754468831445),(404,1058466322647072955),(405,195719647174733),(406,2555776747748960717202868393869318),(411,8560113505701809430664),(424,1144019871287689398),(425,4169446102448839639090),(428,9372081028507381694548),(430,594281949503504287544094998620),(437,138554573168797),(438,4685936917166395187255),(448,71032583247640519693844639),(450,1468225710895726663),(451,127243058445614023782727747),(465,486442641329258546),(466,17114833145),(468,30830375736082308503060484),(471,9372081028500267327591),(473,112163609419970),(474,945862965659049147835735859294),(475,579425459442470088278474219604),(476,16107765872),(479,4685936919366223913033),(480,628944875251318076495273345182),(483,12027664488512367419458),(484,1085496718316355754),(488,1153061707239137467),(489,126457260597442),(490,4746608791865785890963264035782715),(491,126457663250626),(493,188180185631299740482142339076),(496,70730646814520908402647126),(497,71334740848004541286244489),(498,15436775526),(499,16912679036),(511,8670969634170376511647),(518,67103463608385938268831900),(528,106663836426386),(529,1612358492499599401),(542,195724143730795),(543,13208364209366475874383),(544,210015244394575),(545,16644743317),(550,210015244378174),(551,14027415752),(553,119988322814695694584037380),(559,1044962122311262374),(564,8855473066866287550488),(566,1071985918628880557),(570,114912791199944),(571,1135039062928777302),(572,13208377722364716834889),(576,1245257),(577,4686036004055584063548),(579,572025879334281303),(587,119860996235427),(589,517250301749795982039723633076316626010116),(595,927844339857825950),(601,15705210986),(602,14315177848892333588552),(607,63140905975311754404091089074960515076),(613,72846488485888830205403332),(615,16644636824),(624,12765709898993914953754),(626,13423296570),(629,4685968447312663076937),(631,1148520721598980259),(635,314470925933199236249644580905),(648,1441187619047669777),(650,13355938164705535516714),(654,116558635663509),(655,9298240003514221715480),(658,138553297944788),(660,14056711751131027808281),(662,13577312605488443564073),(669,623994323983120659435657592868),(670,8560329705973794463902),(675,140204444623049),(678,17047478490),(680,15772303523),(682,15704342601),(683,139101912670395),(684,14020606465495427686492),(691,986404880788152472),(694,1612349146651091011),(695,1612349146650714147),(706,8855491114250145751124),(707,1116980678585647240),(709,1139539911093215405),(719,8892389116999288537254),(733,15435874377),(734,756688306121023528),(736,10201251913),(737,139104060408012),(741,112162736734356),(751,41875428426496091896392134494203469922),(753,131407344656581),(770,71939757254709658328064167),(771,13577366650333440778285),(780,1148550411030372527),(781,138554573168874),(782,1071985916682657955),(803,209464347910182),(805,16711999700),(817,8671010170415783207082),(822,112161730027669),(823,77380661380294631497326750),(825,1049463522445557957),(828,8670969634171584471212),(837,7084387493899240202298),(839,8892393622247377756318),(840,105014032015496),(841,77078319276470424458477751),(846,77380661380308926490812592),(849,237501088940082),(864,16711901396),(867,1720507014486941758),(876,14093884489946221781051),(878,995400533492850834),(886,1148548761762652315),(896,8855491107653075984456),(900,9335110967619613073595),(902,14351864145614343290884),(903,7121298999746791547040),(904,14499438098204019703812),(905,1769969080590188548),(906,14647012050793696116740),(907,4685914397519326462002),(908,14942159955973048942596),(909,8892389109851255054537),(910,15089787958356128956422),(911,4612194985665668808784),(912,9150639029325103300719),(913,14698586269),(914,3547457),(915,1459212463790161989),(918,3252489),(919,14315015698961427202052),(920,14499483139698522718212),(921,14610163604140780027908),(922,77077064627628292944658578),(923,14942204997467551956996),(924,623993719557086362710129983644),(925,14351918195407746891782),(926,569483248557709473859642834972),(927,14610172612439680614406),(928,9372026955617991974970),(929,233103042428978),(930,8892199942722308874400),(931,231453774987314),(932,3252503),(933,77078319276470424458477755),(934,3449113),(935,3186971),(936,3219739),(937,235302065684530),(938,3514711),(939,3514715),(940,11437373174605591011353),(941,3252517),(943,8892402629447102455981),(944,122608164495519),(945,279807698323495988992821092393),(946,3449129),(947,1711436584052072507),(948,3547433),(949,3186987),(950,3219755),(953,8633932013241286017178),(954,3383643),(955,3416379),(958,3449143),(960,3547447),(961,3383611),(962,3416411),(963,229254751731762),(964,563006582632587305),(965,10403119255),(966,11275534376),(967,1044962122311393487),(972,552187453700159905521364066474),(973,3219787),(974,767593555003750291345859493947),(976,4686036005155095937084),(977,3318085),(979,927845989125308569),(980,3252551),(982,3187019),(983,77077802650524625250238646),(985,927851486079336520),(987,4371425195095725532393666776781342634942791686),(988,106663903510679),(989,3449173),(990,3449175),(991,7822239234750920949799),(992,1116992771199557683),(993,106664910143634),(996,8707921672961711882405),(997,3514721),(998,9408893422719886155930),(1000,544994935116857380),(1001,3449189),(1002,1085496716369977517),(1003,12617719955),(1004,8855365003568129228912),(1006,1896075923175522342),(1007,139652272644191),(1010,792354168514104524436404863036),(1011,3416427),(1013,3481963),(1014,508967238213738569),(1015,14056927950303568338985),(1016,208915598811227),(1021,3481969),(1024,227055728476210),(1025,1148544913472184495),(1026,59152836567704570843141095777907113990),(1027,109963377303606),(1028,11806208974138462511129),(1029,13355951675504417628234),(1030,13208440770560141221967),(1031,1153060609002791125),(1033,11806208971939909074975),(1034,127005875314838),(1038,16711999689),(1039,11275616404),(1041,115762838568873246023598187),(1042,14295564435),(1047,314470926191660839755829436457),(1048,67103463608385938738667706),(1054,623994324130717185556929396884),(1055,76171182144862937689981130),(1057,106663500767381),(1058,111225344855154132972478505),(1060,2031768),(1062,106663500726393),(1063,1080995317913796767),(1065,8781713157805590323373),(1067,15168348307),(1071,9298140914980463673540),(1073,954855490852159634),(1075,119855156797526),(1077,819747501359243321),(1079,122607761547410),(1080,995381839580528776),(1081,122605748281490),(1083,15772328131),(1084,1053963273782337722),(1085,9298240005718681542853),(1087,1144042955796766823),(1089,1720444882952609847),(1091,131957099831405),(1092,195720318378052),(1094,210564866203708),(1097,14094177265709348806750),(1098,631420150387336677060953809086),(1100,113261375897625),(1102,13135225823437870047300),(1103,8560329705972787765414),(1104,127006345191599),(1106,1896084170183860260),(1108,927837191354384408),(1116,15906611389),(1118,8338770589565932830883),(1137,113261375897752),(1230,139102919499972),(1231,1736825),(1232,2031828),(1233,1638521),(1234,120410819035289),(1235,11342733460),(1236,1720444883825385559),(1237,72544183289042124896305216),(1238,855787295844196525),(1239,34156213174254881469030473),(1240,14462598659850004201478),(1241,1582191371073917402547305542893572),(1242,1071985917353828522),(1243,1720444884026351671),(1244,106115624296602),(1245,1612347497383387183),(1246,139104127639708),(1247,8486367065097252626491),(1248,12886147136),(1249,8855301946572114747451),(1250,12483493946),(1251,1612350796187099174),(1252,8781708649255677542556),(1253,1139541013624758459),(1255,15772475602),(1256,93695551328666912121307177),(1257,1441187618913452049),(1258,999920078253678739),(1259,66499000698568177783922842),(1260,3481959),(1261,119860593516741),(1262,272379151208766884959312298022),(1263,1486237360290619461),(1264,1148557009375576286),(1265,1148557009375445199),(1266,9445737374571684036767),(1267,136905037144261),(1268,77380144857966262831407275),(1269,1040455773703495846),(1270,136903896244377),(1271,1144019870682701883),(1272,8892402629444485013660),(1273,4685981960860928294960),(1274,1630365194897940522),(1275,1071985917487964323),(1276,2711877),(1278,767592344675951105516994478136),(1279,76170997623371307947630762),(1280,195720318345252),(1281,3383655),(1282,136905372795073),(1283,197370860912702),(1284,139104932921537),(1285,195719982514212),(1286,208915598630972),(1287,544996034964029478),(1288,3383679),(1289,16980582593),(1290,945843343258230931),(1291,1153061708312879263),(1292,4058747612061388652585),(1293,140200686084250),(1294,37782289463146641447387161),(1295,3416445),(1296,139104395894977),(1297,990909030104408259),(1298,1071983718196240547),(1299,139100973129882),(1300,1860115304400543806),(1301,1603350194404778020),(1302,16711753897),(1303,71939794188730202393526444),(1304,128107803222169),(1305,120960574496915),(1306,3449209),(1307,990909030104408265),(1308,136905372541121),(1309,12214255641),(1310,3416421),(1311,117110606168221),(1312,140204444623079),(1313,113262516822174),(1314,1153061707843354831),(1315,210015244443710),(1316,1148521271623344282),(1317,8781695141208057634985),(1318,106115422937238),(1319,1612358493171146790),(1320,196819494158374),(1321,196819964190790),(1322,1612358493171146822),(1323,886423103283045288725422334016),(1324,1148547112294113455),(1326,77077913371531910118367390),(1327,208915598811228),(1328,1603418372179566597),(1329,1558296054712688666),(1330,12953542820),(1331,1711436585461358651),(1332,1612347497383321641),(1333,1117003221728329884),(1334,1582186424452580546205703156662278),(1335,77682855991273379860054185),(1336,8117553787416043864223),(1337,15772377283),(1338,1720444882952658999),(1339,1720444882482896951),(1340,1148554810352296158),(1341,14094370921041806483550),(1342,4686036005156035461182),(1343,1720444882482847799),(1344,8634062631925674623125),(1345,71939646596776409353871518),(1346,16980123796),(1347,109963645739066),(1348,105563317526592),(1349,140754468315284),(1350,76776087785532470439821470),(1351,65893504672012992762839186),(1352,107605171330660042675683368),(1353,999920078253891738),(1354,11208515732),(1355,14094393464882962882654),(1356,470968576149796767899684002923542193684484),(1357,563012082405703748),(1358,563009333962121289),(1359,208915598762076),(1360,1148531167496462499),(1361,38387453335714659312222246),(1362,499749),(1363,208915598762044),(1364,195720251088973),(1365,115461271264300344905031774),(1367,106115422937245),(1368,122607761555607),(1370,1657386792662171721),(1371,1148548761762848943),(1372,13577366650333441122352),(1374,1720444884228071511),(1376,486442641329111076),(1377,1053968770736341154),(1378,12953297049),(1379,1720444882751332411),(1380,38884422113922013366774196199052525724),(1381,199567937781810),(1382,140754602934383),(1383,77380144857966262831521965),(1384,1720444884228071518),(1385,1139539913106489497),(1386,8634062630276407222431),(1387,13577312605488510672937),(1388,932350688801276086),(1389,89464679908407982143356936),(1391,1612349146650828835),(1392,1071986469458731210),(1393,3449191),(1394,3137895),(1395,3137847),(1396,13208364209366475661353),(1398,1720444884228038750),(1399,8818602137952919707802),(1400,128658297208979),(1401,117110606168211),(1402,8634031051746929598548),(1403,563016480049299512),(1404,209465488818270),(1405,4686036005156035477596),(1407,117108727029896),(1409,4169450608248899690569),(1410,4685981961960506974281),(1413,15168397525),(1416,195726291075170),(1419,1612349146651091017),(1420,1720444884026400827),(1421,12282282047),(1422,141300197744804),(1423,3023169),(1424,1720475674110582894),(1426,71032767728592055201939643),(1427,1657393389933281360),(1428,14295728275),(1430,16712081601),(1431,136905372786881),(1432,17114800321),(1433,8670987650768714547362),(1434,1153061708111864030),(1435,13577312604387119996969),(1439,128656686538949),(1440,15705358435),(1441,9408956492909703970936),(1443,1148548761762881719),(1444,6288170956947120013103123057229862),(1445,11437445232199628939305),(1446,911196411547604246277756125242),(1447,104465886863513),(1448,106115154305177),(1452,1157531219791372454),(1453,139103053717676),(1454,1076488965346123938),(1455,4685968447310783823923),(1456,38387564232380472663433271),(1457,128657827389637),(1458,131957302050973),(1459,846771299221258388),(1460,8892402629447102578844),(1461,127006345191593),(1462,128658296758419),(1464,4612194985665668546608),(1465,196819964190758),(1466,981901272838471763),(1467,140754200109225),(1468,14228717652),(1469,563012083210747952),(1470,905298297328558149),(1471,1153061708111552687),(1472,1058450378654703779),(1473,1720444883825385566),(1474,128107333361833),(1475,954873079749312593),(1476,14228725929),(1478,208915598770267),(1480,855787295844130979),(1481,1053958868621434964),(1482,66499000599473590805627027),(1483,4612172442925231693850),(1484,1711436585461702747),(1485,4686036006805235810396),(1486,14228463700),(1487,119860995530845),(1489,210015244214303),(1492,8744810636617775857818),(1494,132507057873052),(1497,905316444572688532),(1498,16711999657),(1500,8855473088856519991360),(1502,5152311461462346989377852471165102),(1503,71032583247640517277892755),(1504,1144034160576274525),(1507,229256563884123),(1508,77078319217912082282799263),(1509,122608030015637),(1510,14295769245),(1512,1044957722989633672),(1513,1117012562744901725),(1514,8781713157803979694253),(1515,11437260581316170539046),(1516,17047437407),(1517,14647124667723489001476),(1518,15435849814),(1519,126458065084500),(1520,14630469717),(1521,12064467880474358890500),(1522,242662544862056434120058617881),(1523,13577312605488510672943),(1525,1153060608600146113),(1526,14228602938),(1527,37726237701609613682603340368872850858710633857028),(1529,16913170556),(1531,1153060608600088769),(1532,15121510078609214046209153087049875460),(1534,21103076649220553042591711637287256068),(1535,16912449657),(1536,11437553315291949621270),(1537,3137857),(1538,1736904),(1540,15121652085187000624538223610226065412),(1541,13208440772759499759657),(1543,96718530190178667869995049),(1545,139648178307145),(1546,138551888117884),(1548,139102919499924),(1549,202317723713613),(1550,1153060608599883932),(1555,6198790603742216781847),(1556,1071986469458256035),(1557,14020363234275601596481),(1558,15704285270),(1559,1062978719441445059),(1561,517281374421898235633436216954623013380146),(1562,136355146301539),(1563,9371810782839703584831),(1564,102266125508775),(1565,1720444884228038743),(1567,16643710983),(1568,136347965653087),(1569,136354207539410),(1570,1117005968963780728),(1572,17047289982),(1573,17047683198),(1578,38388006945207401528623129),(1579,1603350193733214249),(1580,118479416146543790858043398),(1581,116559507824680),(1582,116560447348790),(1583,2031623),(1584,991249),(1586,990912328639266975),(1587,15385007945872021471258),(1588,12765570287405265018909),(1589,767561210961707746907247755289),(1590,136347495653459),(1592,927846539149631651),(1593,138551887888471),(1594,16913072252),(1595,9298240003516906070080),(1597,115461271246285942704291899),(1598,109964048392256),(1601,14462634706242028232770),(1604,864778000142614664),(1605,131954818023449),(1606,131954818023511),(1607,13422485521),(1608,598023),(1609,14630469705),(1610,14631370842),(1611,139654083772511),(1613,16712081609),(1614,623994323835375601401323315324),(1615,8117553797861068751003),(1616,1932095923363119136),(1617,13624737989),(1619,11806208975237974138905),(1620,208915598368797),(1621,792301272474878621168185958437),(1622,96718751605150747711578137),(1623,16712081639),(1624,1720444884228071486),(1626,1603343596932210761),(1627,202317723713553),(1628,1715933587817988176),(1629,1148521271623344298),(1630,231454378967090),(1631,572019282264440900),(1633,13624737991),(1636,14056842373115293614154),(1637,113261375897686),(1638,77380144857966262831554733),(1639,12765570287955625025562),(1640,37783101322573157069447209),(1641,120960574963781),(1642,8892389116999288766630),(1643,113261375897751),(1644,4612194981814492168239),(1647,1711487719396319340),(1649,104466155413658),(1650,17047388286),(1652,16980213949),(1654,14295728281),(1655,122608432717980),(1656,990912328840634522),(1657,209463542431794),(1658,1724175665335251888982071854546948),(1659,864776900630970504),(1660,89464679908407982143356964),(1661,1004406083547381919),(1663,15436677222),(1664,4612172461069052846130),(1665,1153061708514549982),(1666,11806208975238511067165),(1667,140203705229375),(1668,106115624296618),(1669,1076489519061254295),(1671,188186231035255645813549957124),(1677,139104060407995),(1680,9372022455321329320094),(1681,71335294362929935181734050),(1682,1058450378587496602),(1683,1711436583985127484),(1685,1148550412104114359),(1686,3121473),(1687,37782916652445147639250992),(1691,139654620708959),(1693,1720444882751512638),(1694,1720444883825385534),(1696,208915598417965),(1697,12617883817),(1698,1153061708111863998),(1699,1062978720179380399),(1700,14832599197),(1701,8707921672961711890605),(1702,995415377235370130),(1704,131955623329879),(1706,102266259726501),(1708,851282594758877330),(1711,1720444884026613847),(1713,130305551278274),(1714,995399983804268701),(1716,23891640325),(1717,140754468823260),(1718,231455587131428),(1719,15906472100),(1720,13691756731),(1721,13691740324),(1722,1062978718233223331),(1723,1035928530884771990),(1724,9372062987717371166783),(1725,1630365194897940554),(1726,139100973129898),(1727,77380144857966264442167465),(1729,120960574963865),(1732,86871620378773),(1735,990912328102273171),(1736,1080992568865448047),(1737,1711436585461702741),(1738,14056711752231344865312),(1740,14462751801482010001480),(1742,195721459228708),(1746,1058467972988494019),(1747,1711436585125814331),(1749,12752183319),(1750,108207494967663788334891094),(1751,16712081577),(1753,4686036004055382761527),(1755,206716306726953),(1757,855784546058436773),(1759,208931101057131),(1760,210015244263455),(1762,136353670561912),(1763,563012082405646409),(1764,990909030104375491),(1765,116559441059992),(1766,9187415407943923081352),(1767,1153061708312879291),(1768,1148550412104114363),(1769,1148550411902787771),(1770,959377232891216025),(1772,117110606168217),(1773,8781713157805590405283),(1776,14295531673),(1777,96718677764131257345040425),(1778,140200283398310),(1779,981900731069595851),(1780,1711436583984963643),(1781,837759701248860306),(1782,140200686051494),(1784,106663500800151),(1785,927847088032825408),(1787,869298094726373530),(1789,8560194570494699405465),(1790,12617752729),(1795,1153061708111470767),(1796,1076482920313839767),(1797,104465886994601),(1799,16107839691),(1801,126457259802709),(1803,195720318345284),(1805,102265051635863),(1806,1080966173539803194),(1808,67103463608383188885553298),(1809,1058461374173405330),(1810,4612172461069388365874),(1814,37782916801080429493313591),(1815,138554169589859),(1816,4686035996358868475963),(1817,4686036004055584088123),(1818,4686036005155968368732),(1819,38387453497865138430525490),(1820,1044962118485696648),(1821,4686036005156035239995),(1822,9408884439712907468966),(1823,3568273052854499934299202544631279802908721156),(1824,38388006945223346661892151),(1825,11437553315291882373142),(1826,10773362440047520178213),(1829,1148544913472209071),(1830,107212988154007),(1831,9187550532427431878822),(1832,119860459299015),(1833,136905372475561),(1835,71939794188730202729169068),(1837,71335294344902343740719266),(1838,990912328840593594),(1840,130304745775252),(1842,9298154414233064259756),(1843,9298154414233064259749),(1844,954863184950042678),(1846,1067477920552427668),(1847,77380661222659848177696918),(1849,9298154425778942984345),(1850,117108794171545),(1851,959382730449281172),(1852,121510733455532),(1854,8154442768665032343698),(1856,117110941900953),(1858,1022438075988066499),(1859,106115422937254),(1860,563010433741979690),(1862,103365704229012),(1863,117112081981509),(1864,986394981894971547),(1866,8634067138824910708890),(1867,140754468872365),(1869,102815747006615),(1874,38388006882157006745313305),(1875,1736856),(1876,16644964464),(1877,8486358058452586397858),(1879,15503868067),(1880,8228243272802927886523),(1881,76775645036653097337471014),(1882,136354207588565),(1883,126452360855647),(1886,138554573144173),(1888,8707921672961711906989),(1894,2031816),(1899,1148531167496429731),(1900,13873095563299326509177),(1901,990912328102305951),(1904,1144052860529279168),(1906,1693459024282853462),(1910,12214804534),(1911,138552693194873),(1912,9372081032906099441784),(1917,7600896323567142273179),(1919,8781713157804248031390),(1921,76776087785534669865943166),(1929,139651399532631),(1930,1053953926456688786),(1932,112163139387540),(1933,120410819035308),(1934,8855473085557985108026),(1935,113811936993429),(1941,9298276027367532626106),(1943,6494033129601171218568),(1944,8191340772507579359426),(1948,927848187544453241),(1950,1720419),(1951,113261375897721),(1952,77078171589916297077833886),(1955,13691789460),(1956,7600932352364161155193),(1957,589330793994154389098380648603),(1959,131954818351216),(1961,6308453345996339169626806790053929),(1962,95119232762004),(1963,93695551328666912121233430),(1964,999919528095088794),(1967,16644792516),(1968,873798943896707223),(1969,990912328840544403),(1970,8633940987450963583040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475975 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5203ec6690f5d 0x21ea00ac0311482 0x290435886b30de2 0xb5a00ac0150062) (w 0x3de2e582f5041e 0x54018848d139d 0x8640278e1a802b 0x1292118c131082a)) (q (w 0x2074018426b9d2a 0xc67668015802a 0xa2e4c585f9132d 0x1c2a14cc15306e1) (w 0x146427481e905aa 0x203a0f4ce790a2e 0xcf438542d58de6 0x19ac72583218dce))) (q (q (w 0x15cc2ba8060871f 0xfb60788218872b 0x2c0f98aa105a1 0xcd437d86ea83e7) (w 0x97c0c381d68807 0x97e42786ec83af 0x134e2f5820d0d31 0x247a2eec6f517ed)) (q (w 0x27dc0a54615962e 0x3d520a5c665081e 0x17ac04f86ed9aaa 0x1ac207883100ca) (w 0x246a37acc29091a 0xeb44ce46158c2a 0x1f1e1d8899c8ef3 0x1ff66c781f300c5)))) (q (q (q (w 0x1de43e384150aae 0x186c2a585490062 0x203e1d88f1a8ef3 0xc4367855705f6) (w 0x8f43cc47798ef2 0xf342b985a50736 0x28da2d2c48d075a 0xbbc3fe4799891a)) (q (w 0x1c2c2d28799082a 0x152401880150dd2 0x16963bc83470a96 0x1ba23cccb110441) (w 0x543bc83470e16 0x14440780308ef3 0x18c1d682208ffb 0x15242a582ef03e6))) (q (q (w 0x12343fe8af10062 0x3ad2110c7790b4a 0x73479c45a5802a 0x152c2a48221039b) (w 0xf341cd422190f2 0x170c6748e608737 0xd1c0f486e88ef3 0x547af41e9802a)) (q (w 0x18c0c2827e8ffb 0xc43fe83ad1502 0x203e11081e91cf2 0x20c61a58e0b103d) (w 0x2544188e731561 0x7a4407800f013e 0x14642748517091a 0x152c2a481cd0442))))) (q (q (q (q (w 0x1f1c10f861e83d3 0x88628c86c90d9a 0x37ac0f9cd7103e5 0x2db403186a702de) (w 0x13e47588f2a89d3 0xeb41d88b6309d2 0x1524246866b0ffa 0x1b7c11086e50a96)) (q (w 0x7a600a803103d2 0x88639389f913bd 0x152c2a481e90399 0x146454d8996839b) (w 0x1de430f41e989fa 0x7a42d244e98b86 0x26442b287fd073a 0x73600a81cd1316))) (q (q (w 0x26b20f4c7d30f31 0x1464621461f868e 0x1d2a36fc015091a 0x1234279841508b6) (w 0xc41d883ad002a 0x3d40c2884c882b 0x39e425180f70b96 0xeb41d886df082a)) (q (w 0x1b960e680310ffa 0x265c20a84fd1535 0x26443fe839d0dbe 0x542468f3d0dca) (w 0xe4410c4415839a 0x2a0460c439188ae 0x1942bd885688af 0xcfc03b8ac9081a)))) (q (q (q (w 0x1bbc3858369067a 0xcf600a848d0dce 0x8c414d813b1df5 0x19a42b985990432) (w 0x54349848d071e 0x2a0428c84e886d3 0x2b547a3834e881b 0x3d1c03e434f912a)) (q (w 0x1f624684fb1df6 0x1f407883950d4d 0x6b203ec48d09f6 0x38f41f9827f038a) (w 0x13b459f8eaf0722 0xd3c28d807d1c1e 0x186c00f8a81091a 0xc41d8840d071e))) (q (q (w 0x146c1b4407d802a 0x1a4c2f186a709e6 0x103400a848d00fa 0x1da03ec0310762) (w 0x97c5b68f151ab2 0x1de24684f309ea 0x178c42780871c41 0x123403b851b067a)) (q (w 0x1f401883b1081a 0x1de20a81cd0ffa 0x5433383210ddd 0x1a42078e2080fb) (w 0x52c5e48008810f 0x27604e8848835b 0x39820e2ca531309 0x52c04341cd9172)))))) (q (q (q (q (q (w 0x29640d64087891a 0x12342a880628297 0x1dc01887fd075a 0x6b47a48b42835b) (w 0xc43fe83ad002a 0x26f20d6c54b0a92 0x33a45198079172a 0x27c28c85dd0b86)) (q (w 0x139c0e68bd480f3 0x874579425f9cf2 0x14c5ea8321843e 0x2ac404a84f101d6) (w 0x199c418825f1466 0x6b4007809f0012 0x1dc24685490a96 0x3ae01887fd0762))) (q (q (w 0x14642e185510059 0x128c27a402d891a 0x87c10e8deb0502 0x199c0318eff0c46) (w 0x21c246806714b2 0xc41d683b1005a 0x3d24622402d80ee 0xc403b83ad010e)) (q (w 0x1ff4075802d002a 0xeb403b848d1c46 0x1e2016c0310ffa 0x3c24685190702) (w 0x21e190862280f3 0x1dc075807900f9 0xc43fe83b1005a 0x199437a8e7880fb)))) (q (q (q (w 0x21220d6c009177e 0x1f40d680f1142a 0xb403c814b010e 0x12343fe83b101d6) (w 0xb603b8031002a 0x1de1a581a50535 0x1e61a581a50491 0x3ac203ec23d05a1)) (q (w 0x2d8c72e4087868e 0xec41d6806303e6 0x3ae2a4854b0062 0x33bc43783e90b0d) (w 0x3c6403c801f0d32 0x9640c281e7039a 0x2a04075851b1cf2 0x5432e806303e6))) (q (q (w 0xeb42a58549005a 0x3d0401887fd0762 0x1e62a58549002a 0x1e400a848d0139) (w 0x3ae2d48122813b 0x12346c180871ce5 0xec42a4854b0012 0xb416a8031013a)) (q (w 0x1e600a884900f2 0x38f2043c1fd1975 0xfb4564409d8346 0x48e37d86e681e3) (w 0x18820a5c4030059 0x11c434e869504c2 0x6b637d85e3167e 0x73412c83e90d31))))) (q (q (q (q (w 0x146c0ac8ac9019a 0x8c425185171cf2 0x1bba066c48d075a 0x3ac24680cd15aa) (w 0x128c0ad8015005a 0x169428b80310ffa 0x128c0ad87af00f2 0x1e42d285170ffa)) (q (w 0x4c408480ce819b 0x178c32e865b09f6 0x56c016848d019a 0x169428b87fd0946) (w 0x33600a884900f2 0x1a6456a84711591 0xc42468ab70dde 0x3b5c0e440cf805a))) (q (q (w 0x178c32d857b0262 0x73410a80cf0caa 0x128c0ad80cd0d4e 0x39e428b87fd075a) (w 0x3ac24685a50a36 0x1e400a8031005a 0x42436e8376819b 0x39e4130869d01e2)) (q (w 0x6b427984fb0a36 0xeb41d8814b05fe 0x33430c86fb0ffa 0x5424680eb00f2) (w 0x1e601682d50062 0x169473c84e70fa9 0x547a08079005a 0x327a066c54b0a92)))) (q (q (q (w 0x13d403c8a5900ce 0x30a067c48d019a 0x18c04f80951ce6 0x11b43ea868f09da) (w 0x33c28d8e79175a 0x12340338a59156e 0x1e438d864f05aa 0x30e0668031005a)) (q (w 0x134a067cf3f1889 0x2eb40678471081e 0x16943278e790a36 0xc401680eb0186) (w 0x1bba00ac079002a 0x3d2c04f8095027e 0x1c6c246801500c2 0x30a423680cd0062))) (q (q (w 0x1e4327851b175a 0x562d28e79005a 0x2682016cb8712b9 0x5600a86c1002a) (w 0x30ca018c0270169 0x67422f407985be 0x65c5b940b58aea 0x9442fb867c8187)) (q (w 0x3ae6828e3e819b 0x48a078c575103d 0x18cc06141098caa 0x48e07982188187) (w 0x2582098cad711d1 0x34b435f414b87aa 0x257447782df1bc6 0x56e4b0891d120e))))))) (q (q (q (q (q (q (w 0x1baa0cbc66b0dcd 0x199c55b41ad868a 0x73600687d88393 0x79e30888530d2d) (w 0x25720f9c1170e71 0x874029414b8296 0x85613e8d73014e 0x25f210cc4c511c9)) (q (w 0x39d406a423188fe 0x440624249814e 0x66c0e9425187ae 0xbc0e9c0c50306) (w 0x97e23b897084b3 0x6cc035806704a1 0xbfc746805284a3 0xfc40aa842d05ab))) (q (q (w 0xc8601d8bb307e6 0x96c0ea8a4306e1 0x6ca19ec06b00ce 0xcf40ea83710522) (w 0x68412d81d48367 0xbfc38780528523 0x2841f983f1085a 0x54c0308bb3079a)) (q (w 0xec71c80b9027e 0x292c06240b98b62 0x29404d84550332 0x335c1e7832107e6) (w 0xec2d882910172 0x14c12e81b28173 0x66642183ab05fe 0x335c062825b066d)))) (q (q (q (w 0x210c0cc83f10796 0x26c05080cb03a6 0x942062c0b90076 0x37ec0ea8183033e) (w 0xc8405c803b04b6 0x8e40c38a6a8197 0x9641fa800f0176 0x32c66b83cb08a2)) (q (w 0x2ecc1908155145a 0x2e605c803b018a 0x2e40a98dd51711 0x2ee25d825e8173) (w 0x31623f847d12c9 0xa05ccb850171 0x10cc7a34003802a 0x29473b84ab1b06))) (q (q (w 0x10dc29340b98172 0x542a940cb8d96 0x2944d041878a9e 0x28b405c803b01a2) (w 0x6660a081868173 0x4ba088c6910221 0x1cec38a814901ba 0x20342b6830f0156)) (q (w 0x6445718293052e 0x20d441d818b031a 0x2a5c6c88eb31302 0x14c443088971186) (w 0x2074646412f932a 0x1cbc399812f0293 0x24ec43088c30b8a 0xb5c0b4827a825f))))) (q (q (q (q (w 0x249c06b82f9047e 0x14140b4cc6909ba 0x1ac437f86f1025e 0x121429885650f0a) (w 0x171475e85fb0bfa 0x12142988168831b 0x28b464641698a0a 0x14c40a48a96833f)) (q (w 0x9da0d9c8330b8a 0x106c1bf8bf9010a 0x315c26d84dd02f6 0x1f4c3ba85810afe) (w 0x2e3471288271042 0x23e4646881d1302 0x218444b88c3033e 0x159414284850a62))) (q (q (w 0x264c28185c51d7a 0x6ce0d98995074a 0x9ec097841919d1 0x5a42b2817902fa) (w 0x1bc437f87850b8a 0x287c51e8dbf1326 0x6342c081b30d62 0x4be0d98a3d0aca)) (q (w 0x4be097819f11f1 0x33a40b4c3b1095d 0x63667680a50d8a 0x1ac4646819f9aa2) (w 0x207c0528d508367 0x1b841fb883c83a7 0x2d643ba870709b6 0x1af421088210526)))) (q (q (q (w 0x1ac405282db04fe 0x4c2bc8d5119da 0x121429881d3001e 0x264c281812f1312) (w 0x44406a412f8366 0x71c0e5829316b2 0x1ac40528de10d66 0x12f44ae40d599da)) (q (w 0x4bc516894d01aa 0x4be45c83268223 0x2e7c4bd84ff12c1 0x130c09584a48367) (w 0x71e3e98e17073a 0x248a0e9cd4300a5 0x1b4a0eac92714aa 0x4ca11cc99b075e))) (q (q (w 0x29425786b307d6 0xb7c35f4251945a 0x96e4f78bd684b3 0x24d2148c0c516e9) (w 0x1a2a190c90b0632 0x2552193cc3713de 0xc9a062c291018a 0x1aea148c30f05a2)) (q (w 0x131446c43378be2 0x39a448a433d92ca 0x207c0458862869f 0xda6433896e8117) (w 0x25ea1bbcbc11335 0x38c21c0c99b0a6a 0x13444a3438f8a6a 0xe56026852a8723)))))) (q (q (q (q (q (w 0x14aa1d5ca3b1199 0x5448543cb8866 0xf3629c8531122e 0xf5645f80151191) (w 0x10cc1c58ec100a5 0xe2e45c811b0aee 0xf5e1fd863b0b9d 0x24521f4c12b0951)) (q (w 0xfb65a4892b04da 0xfce4b1850f1335 0x1ac41faca6f0d65 0x7466b8c888807) (w 0x26006800b0012 0x2a32005c8e306b6 0x2c6f98b311426 0x2e33a80cf103a))) (q (q (w 0x2c3d984c11995 0x226400488a88017 0x28e426087b28013 0x2c0e680cf1996) (w 0x16ac2cf40098012 0x364de86ce8017 0x270200ec5f31295 0x7f46be40cf8dfe)) (q (w 0x2ea407c80670276 0x85404f80a70c26 0xbe41538d4304fa 0x10365478d7c839b) (w 0x9f441282ad014e 0x2f8a20ac2f904f6 0x12ec22283c7010a 0x59c66784db0742)))) (q (q (q (w 0x1e142c18a4f14aa 0x20cc3e98ae30e8e 0x2ee42b186d3106a 0x1324497881d126e) (w 0x24d427f853508fe 0x9ec360893102f2 0x250449d80cf19da 0x1bfc17c884b1102)) (q (w 0x3732067c6fd0de2 0x10cc2178c050076 0x83c0fe8ad300a6 0xb5c11f82ad02da) (w 0x28413d84dd01ae 0x20cc3c282f904fa 0x114636080c50843 0x14d43258aed12cd))) (q (q (w 0x28b45a7880688ab 0x35f451382ad01f2 0x29d422a8d3b061e 0x9ec36080cf08a2) (w 0xbe413e809b0142 0x28b401644518a6a 0x94c3fd88ef0cf6 0x25546af89f3106e)) (q (w 0x17c44de858512b6 0x114427e84ff1a36 0x9f405080cf0dfa 0xbe4676853505f2) (w 0x2b5c51688f288a3 0x25d465a8629128e 0x17c44de845112ae 0x33b436084fd1a36))))) (q (q (q (q (w 0x1f4c17c827d0142 0x33c41b87fb106a 0x11465f08956819f 0x2f6406784218842) (w 0x33b436080c50de2 0x4444b540cf85f2 0x1b04067897708ab 0x33e17c86fd19da)) (q (w 0x35f416b834301f1 0x2d3c07c445f85f2 0xc3c36d447d9a9a 0x179c312847d05a6) (w 0x15dc4de8ad30812 0x33c156814503fa 0x5b43e186f117b2 0x26c22f820f00a6))) (q (q (w 0x28413d8ced0d82 0x33b467282f904fa 0x3392067c6f105f2 0x1bc417c845f99da) (w 0x103617c840c88fb 0x19403180610011 0x8fc1ab82d280c3 0x2f64210406381f2)) (q (w 0x26f468d84fd018a 0x33c031806703fa 0x5b410786ff0de2 0x1b0404d840d04f6) (w 0xbe413e80a119da 0x15dc2f386250da6 0x19c0fe89bd0812 0x33c23e8bd900c6)))) (q (q (q (w 0x83c02986ff0de2 0x284206816d00c2 0x26c13d8ced0d82 0x1b32031c2f904fa) (w 0x14c03186cb086e 0x28404d840d041e 0x33b413d827d0d82 0x84c08c406385f2)) (q (w 0x1b2c36684371cfa 0x234545406585f2 0x352460e80531752 0x1b2c3668437001e) (w 0x146436040cf85f2 0x1b3406780650233 0x2a413e406585f2 0x4b45ad40a99a92))) (q (q (w 0xbe408c8e7d0152 0x14410a40a980c6 0x33e0548d1b05f2 0x10d44ce81cd0829) (w 0x14c053827c825b 0x2a468d82f9025a 0x18c75340a9819e 0x2ca475340a98152)) (q (w 0x3d8c07d8b62819f 0x123408c89d51b1e 0x19437886ff0d82 0x1960548011001e) (w 0x2a403182f9019d 0x25a412a88f080c7 0x33e03583568153 0x2b6437484610dd5)))))))) (q (q (q (q (q (q (q (w 0x46657a895c81f7 0x2662096c34d0011 0x140c38f416d8dd2 0x8d436b41cd88d6) (w 0x274004420f8da6 0x24d204ec34b069a 0x14aa109c941002a 0x8d625584330236)) (q (w 0x38921a6ce791b05 0xff4080440988fe 0x40613782710e2a 0x103648f826d1211) (w 0x3bba106c20d04cd 0x2da2133c1b30f42 0x1d6446d44158ae2 0x10864918937121a))) (q (q (w 0x335223ec01512c9 0x18141e444d38ae2 0x2cd46e9845913d6 0x139e2b886570df6) (w 0x13a632c86570011 0x1052073c0e709f1 0x13c3078699084a 0x10942f344158c9a)) (q (w 0x13b62eb859a884b 0x74e5e682ff03a5 0x10dc278c48f0949 0x149e03081d3086a) (w 0x12b2278c4f100c1 0x73a2a4c09f0922 0x133a2a5c5ab04c6 0x1764727859d0b62)))) (q (q (q (w 0x37840bb854b0c36 0x149c0ce81830aea 0x74c21a84370a92 0x9ec0c184f0899f) (w 0x10dc2a484cf0606 0x182267c1d3086a 0x22249c4950926 0xccc16844958666)) (q (w 0x149e29a895289e3 0x13b22a4c21d0c45 0x13b62b8842b1ca2 0x237210ec21d0311) (w 0x2e322a7c8e50c52 0x161628185539992 0x3aaa2c3c1f905ad 0x16666bb8067027e))) (q (q (w 0x18211cc2391309 0x2bea2cdcda513aa 0x28b44a3459f8a6a 0xd241a380088b4b) (w 0x17765b286ca8b87 0x357a2f1c4971d5d 0x28b460245f78c5e 0xb4409d83568c0b)) (q (w 0x6dc4a4461385ae 0x80230cc94d12a2 0x17cc4f989f51532 0x1c543b787b10802) (w 0x136c65b8085088a 0x1e143f387fb199e 0x1b4c0b38833106e 0x18bc52a87470576))))) (q (q (q (q (w 0x6c571847f149e 0x59e2b183a1074e 0xaee47284c512e1 0x18864b88a2d1e25) (w 0x12a2311c4ff12f9 0x349232bc0a30236 0x10cc25546598682 0x17bc21584128cbb)) (q (w 0x116c2f646698bd2 0x312a335c6a50bd2 0x1a2e4108a110daa 0xe0441a81c704cd) (w 0x266c4cb89850daa 0x3b6c357868b0d76 0x17c418782db1172 0x71e34286830c4a))) (q (q (w 0x5e40c581cf11f9 0x28d4500858f1b6e 0x1b5441a87d315c6 0x158c49f899b132e) (w 0x2e7a133c9850d5e 0x13f408e8edb014e 0x18942f8830f14fa 0x73a08ec1350276)) (q (w 0x163c76c81790316 0x1f4c5718a351402 0x1abc4cc8da7104e 0xce4133811d1282) (w 0x189434186850d0e 0x1a2e2b1830f0be2 0x1a3e1a1811d1259 0x1a3c08e868b130d)))) (q (q (q (w 0x1a14343833904ce 0xc3c2f886250d06 0xde416b8350823b 0x4ec34386850bb2) (w 0x240e3811d026a 0x2eb42eb86530ca2 0x476327864d0c1a 0x19ea067c069019d)) (q (w 0x2209ac631087e 0x1c1a0e3c6510ca6 0x99e35986b10b66 0x213c19cc461030d) (w 0x21c21a8c6eb0dd2 0x352460e43798142 0x10fe37f830317d6 0x1b322ebc30b0bb9))) (q (q (w 0x18944e440cb8196 0x2b1c6018ca68bb3 0x32f447b45dd8626 0xcfe19f80088ca3) (w 0x258a329c6f91b9d 0x2fc01742318462 0x25604a8060805f 0x2fe49a83131241)) (q (w 0x1a0e4b8848512f9 0x25a2342c5c11289 0x250a343c96705e6 0x2562345c94708fe) (w 0x255a347c97308fe 0x3c0d746918a6a 0x1a4e14a829310e6 0x4ca2dec5bd11e1)))))) (q (q (q (q (q (w 0x1bf4358469d807e 0x2ccc22e8a248d5f 0x2cd40a1818701f6 0x3ee2b88d450cbe) (w 0x2222ec62312c5 0x2392311c6650cce 0x8444f2451f8a3e 0x24407c46dd84c2)) (q (w 0x90465d82d905fa 0x118442786711cde 0x2461a281ad0dd2 0x65c17ec3490011) (w 0x115a0cbc6eb148a 0x261a032c99d00ca 0x18222bc9531606 0x16a338c5730aea))) (q (q (w 0x301236fc065103a 0x2422032c6df00ca 0x2ca433843cd879a 0x263c22b89948ce3) (w 0x1b7e262851e88af 0x18642758b051301 0x3af45a084571b22 0x16e400a806504be)) (q (w 0xc1a22bcbb50d66 0x131446d44eb8982 0x5451684ea8dcb 0x2ed431c8967176a) (w 0x1bd64f68c1289d7 0x19b237ec0a519ed 0x12942548e950762 0x16fa336c48d1cf2)))) (q (q (q (w 0x122c634470f88ae 0x1c3402582010a6e 0x1e7c3d2876b0e76 0x14f60a1853c8e37) (w 0xdd2180c30106e1 0xc2c13e4375866a 0x5260a4896a8617 0x148e36685231839)) (q (w 0xbec4e58b5b0d91 0x67c35846c98a46 0x2b9c4e8419f9326 0x67e0cf896a8d9b) (w 0x1b443a5c6b704cd 0x28c402d4759833e 0x24ec6f489268ed7 0x265400a8977033e))) (q (q (w 0x95c3bd8a1f0eb2 0x544bb84550292 0x25da3acc759132a 0x1acc4b5876b0222) (w 0x1d2c0cf41118292 0x5e46ba853a8e97 0x207c13f84370852 0x29412882db1ae2)) (q (w 0x932128c6b719da 0xd841af844b029e 0x1c9462b8ae914a2 0x209c41687d315c6) (w 0x158c0c9829d0d7a 0x26c1568734829f 0xb6c13e827b049b 0x540278419029e))))) (q (q (q (q (w 0x9f46fe824c829f 0x140c0a78d711ae6 0x2604461889710c2 0x1d6447c893b0292) (w 0x544bb81111222 0x19220a7c19f0e96 0x1cfc29787f30202 0x189422586ef0e3a)) (q (w 0x1d1c3ba8b7314a2 0x2184413882115c6 0x25dc36888c3112e 0x4062b1830f002a) (w 0x349c16d81c304f5 0x9444ae847f0202 0x25dc3ac81930562 0xc5c187874b002a))) (q (q (w 0x444488814f062a 0x5244c0819f1276 0x544bb850311f2 0x406516819f0e96) (w 0x294157847f12b9 0x446532827f124e 0xbb416b84f101f1 0xc8c38b896a829f)) (q (w 0x1f5c0a7419f84da 0x2b1426a8111055a 0x14d40cf874105da 0x260450989930ac6) (w 0x2e422a89110292 0x4460808b31132a 0x25dc0a7c9ed00b5 0x4461dc81490222)))) (q (q (q (w 0x25da0a4c5030b3d 0x5cc6bb419f802a 0x67c64b41c3852e 0x161c5de419f8a62) (w 0x24ca126c015047e 0x9462a089090632 0xc5e42b887700c1 0x247c478822d1265)) (q (w 0x8b6484896f12ce 0x234447582a31205 0xc4450e435f90d6 0x56e0ad89308773) (w 0x234a20cc22d12d5 0x199419f444b898a 0x1be45bf86e70dd6 0x23cc27b8972867f))) (q (q (w 0x13de08888de88ab 0x14ee3698c7b1e39 0x93a11cc3810471 0x61c0e4459f8222) (w 0x52a0e4c06b00ce 0x4664ac891d0232 0x3e2060c00f0181 0x4407c400f801e)) (q (w 0x23604680608023 0x18207cc49100c1 0x24c030408f811e 0x3d607a80608127) (w 0x18204dc09b00c1 0x3a403040ef81de 0x18604f806081d3 0x2b8204fc48f01f1))))))) (q (q (q (q (q (q (w 0x12342b340f98cbe 0xd36246834c8297 0x31aa1ebc56b07ad 0x1c3c001449184da) (w 0x96e142825a8007 0x4d22b3c5630ec5 0x1b441da41358ac6 0x24600a8090876b)) (q (w 0x177a20cc35b0831 0x27c35345df8ac6 0x16562ca81a90c93 0x210a387c6f10dd1) (w 0x19238bc5730aea 0x7cc13f47358566 0xacc0bc86a504f6 0x1fc441387d31456))) (q (q (w 0xd6c2c486f11256 0x18940da80151242 0xcb20f9c627124a 0x94c60783670242) (w 0x5e413d41218556 0x1c945528120865b 0xa143688db71036 0x157a1b3c87d1162)) (q (w 0x13f40818d051a0e 0x180c33b86cf05d6 0xd9c3e885f10c02 0xd6c423870b0fe2) (w 0x189412980151242 0x1f2c4088a1f0556 0x1c9409082db1032 0x1b444948db71036)))) (q (q (q (w 0x21f44588927050a 0x18c431981f30ac6 0x2c6c0754103924e 0x1c945a6867f0c06) (w 0x206c0c581910ff6 0x36dc1558a0f102e 0x211c43e86f11252 0x249c12981b506b6)) (q (w 0x1f4c1968a2a8243 0x4c45b887f905b6 0x40c090892b1c3a 0x40e49381b504a6) (w 0x9a2090c5350a75 0x16e41f8810700d6 0x62c49186150076 0x18bc0ea8a4f0776))) (q (q (w 0x48441a8ae3124e 0x24b40a789210d5e 0x28b427241079246 0x646262891e8263) (w 0x12c06cc0d90e39 0x136c26e84010f6a 0x119c2ae84850ada 0x180c2f9867f123e)) (q (w 0x23a45a682530846 0x1fec60d89c5020e 0x20cc41b8ae30f0a 0x21f448c8121106a) (w 0x249c31788471162 0x248c3a0892b0a6a 0x1d044958a13125a 0x53c4e2404b9246))))) (q (q (q (q (w 0x2a1a025c04b1242 0x247c02586af04ce 0x2cc4025c04b165a 0x148c0978d6a820f) (w 0x2b6c01a81328243 0x64c14e88270eca 0x40c49589010fe2 0x544908bed0de2)) (q (w 0x246449188e90096 0x6444678927020e 0x1bdc35841038d62 0x4c40258103020f) (w 0x40e2a880608097 0xa4c14b813f0181 0x129404f8595025f 0x61473241318d66))) (q (q (w 0x9f413f8b590d8a 0x4ce04f849f0b2a 0x3abc353857300c1 0x4c409984ab0323) (w 0x4c602586b30d62 0x12aa0d4c1a9025d 0x29435984af0266 0x4c602581310d62)) (q (w 0x2bfc05e836f02b1 0x33b401f80d10492 0x20745da86b1014a 0x2ed40d481888267) (w 0x4cc13f827d0436 0x12840c841598096 0x4c6025813102b2 0x2ed40acc81d0d39)))) (q (q (q (w 0x12c09889c50323 0x113c34c404b97da 0x42098c5ab04c6 0x3a0eacdf10272) (w 0x26e409cc1d50272 0x756557832f149a 0x7ce052824919ed 0x25a2124c5f91295)) (q (w 0x60c2a542698bf2 0xbae5738a7e8557 0x221a1b3c4c304d1 0x1adc1b3828b165a) (w 0xfc66ca86bc86df 0x163224fc4c104d1 0x221a250c5930466 0xa2c24f82491936))) (q (q (w 0x7ca124c6b706ce 0x1acc64d85b5007e 0xea425c4367965a 0x24e0498ac28753) (w 0x24ba24fc48517c9 0x4e2272c8d1098e 0x133427b45238216 0xed61da89408a97)) (q (w 0x145c27c8c2f01e9 0xc3c194840b0c1e 0x5d444986d714f6 0x2c5c4974175891a) (w 0x2b47ab43298762 0x2344475835f0522 0x14c67682a703da 0x3d920f6c2851ae2)))))) (q (q (q (q (q (w 0x10d421383291aea 0x3b412682d28523 0x25041488d7103da 0x7b6142848d002a) (w 0x62c10b801f039d 0x390c13d8d6f06be 0x7b40c289190922 0xeb402984a900c2)) (q (w 0x2b4263892f0762 0x123400a894111a2 0x1c8c571877d050a 0x24dc02d848d1b06) (w 0xa040bc8a0a839f 0x20cc50f86bd05b6 0x24fc29c8c7702ea 0x73c27e84a30a32))) (q (q (w 0x544a0805b073a 0x73e3e98285126e 0x16c0e789a51511 0x16c0ba83b4839f) (w 0x24ca0bac0151282 0xa140ba8835039e 0x16cc39a8c7682eb 0x5d448186b3145a)) (q (w 0x16c24680151282 0x73e58586c082eb 0x7b62fb8ae5149d 0x85e29f85430e7d) (w 0x84e29885390425 0x22126c0f313ad 0x8fc27a84f908b2 0x287c3f8424d849a)))) (q (q (q (w 0x245388b248523 0x3d432c84f919e2 0x123435385510b36 0xca61d78984854f) (w 0x3c0a153ca73054d 0x254c37a801500ca 0x265443f89870b5a 0x16b462443af802a)) (q (w 0xed64ca887f130e 0x26144c986271319 0x25646f086e4886b 0x5e42d689670976) (w 0x1fc441387d31b3a 0x189c4c3801512e6 0x12462d684351b22 0x202446e8de10965))) (q (q (w 0x16e447b893904a6 0x5e4598827b05b6 0x20b43e987250b02 0x544ba87f1104e) (w 0x2d046c88491131e 0x124675e85ad086a 0x6ec1878dab0191 0x25c16d880906c2)) (q (w 0x36740bc827f04f6 0x20b43e9874d0e4a 0x1ae40a882a9104e 0x13dc75e8b311276) (w 0x140c2dc88f91312 0x265421a801512ee 0x6ee24885ad1b22 0x119438e85370abd))))) (q (q (q (q (w 0xdf41e383ef0f56 0x1314528839d0776 0x1f4c57187cb0afe 0x1ae40a888271056) (w 0x230c44b83d91276 0x64c598850309ee 0x544bb81bb1222 0x260401e863d0c76)) (q (w 0x4444c4899511f2 0x2d0421a8ebd0922 0x6ee2d685b91b22 0x6ec1b0cc8b09ed) (w 0x2524313894a886b 0x1552251c5bb0923 0x10d424884a30c4e 0x7cc60244358376))) (q (q (w 0x11ac3f74491807e 0x236446984a38fe2 0x367455288088967 0x209c41687d30e4a) (w 0x12cc26889470fe2 0x2342248c2530922 0x132449881f309a2 0x124601f8491125e)) (q (w 0x3052259c4d111b1 0x2544264896103e6 0x124675e803f0922 0x371c47781f30b79) (w 0x124447e88ed0aca 0x10d40dd85af007e 0x24e2248c1bb06c2 0x252c47b89750946)))) (q (q (q (w 0x6ec2488989131a 0x10d621a8ebd0b5e 0xed41b0c62906c1 0x10d621a8b310376) (w 0x6ec21a85551295 0x13244f6895a886b 0x1244268854e8923 0x6ec4a58989002a)) (q (w 0x6ec1b04491886a 0xe9421a83af0922 0x134427b41bb876a 0xd862d687010c52) (w 0x36442d685550e01 0x6ec6c883610376 0x15d403043618d66 0x18407843af8ae6))) (q (q (w 0x112a1dac5750ae6 0x1944cd44358982 0x2745b5444b802a 0x19c0c38802813b) (w 0x2f645f7449180d6 0x228c4a08ad70fea 0x26542f988c910da 0x1174118897d0aca)) (q (w 0x12c509845d91fe 0x7ea251c49900c6 0x128c24c85af0b72 0x12641b08cdf1336) (w 0x7ee4c789950be6 0x19402d85ad1e05 0x112a0fdc49903f6 0x112e4c789951b26))))))))) (q (q (q (q (q (q (q (q (w 0x128e4ca8d931335 0xd843f6881d12a5 0x1b6036898f132a 0xd84031845d0095) (w 0x1b45168a09131e 0x7ec22584a30932 0x634358406d931e 0xaec4b88f1303f7)) (q (w 0x279c252444b92c6 0x2a7c4be84fd091a 0x266c4b1861b0fe2 0x263c4ca806d0896) (w 0x11e4516895280db 0x2b8c5da8971130e 0x263c0368995104e 0x265456b894088bb))) (q (q (w 0x128e55a899488f3 0x112c27f8bd9199d 0x77c5fc88210eea 0xff445183f91192) (w 0x76c032897d1af6 0x20a43f5899513ea 0x12c1b0898f00da 0x2fba0edc86d00c6)) (q (w 0x16c4be82310a6e 0xfcc04c86b30b5a 0x232443688a312c6 0x2664cd85650be6) (w 0x1264110871b0e4d 0x19ec4a984670132 0x12c0ee84a31572 0x5f41bf841b14ca)))) (q (q (q (w 0x367444e817902f6 0x35ec0ed899b08f2 0x117447f85f313ea 0x228c4c7899506c2) (w 0x209c3e988c910da 0x1dd441487eb0ff6 0x22036c06d1042 0x26616883430682)) (q (w 0x104a0edc5410f41 0x8862f485ed08b6 0xc5c0fc89c90b0d 0xfce09d800e8463) (w 0x123451c82b300d9 0x16a209cc4900b6 0x2e341ce897d134a 0x261c3e788211c2e))) (q (q (w 0xddc716444b8bfe 0x12c474089ed0096 0x116e4cd897119ca 0x20044b189ed0d05) (w 0x116a22ec9711a02 0x266c51c89950bfe 0x3643da445b8ac6 0x2143e98401100a)) (q (w 0x137454d88270836 0x2f641bb87f10b0a 0x116c48b841312fa 0x2dcc1e283c30c66) (w 0x23fc46488a30b26 0x1dd450185c512e2 0x17fc225845d0d42 0x1b421f899b132a))))) (q (q (q (q (w 0x261c2b182bb1472 0x2d6422f406d9892 0x62c0c989170d62 0x261c47f82bb00da) (w 0x366452882680db 0x86215dc7f102f2 0x31243588ce5031a 0x1b4624826712e2)) (q (w 0x1fc2036cc49103a 0x94419040d981b2 0x94629a89768433 0xdde4ae8b9b12b5) (w 0x1bfc21f85d70195 0x6dc4b940cb8606 0x94612885350702 0x8e465f81671069))) (q (q (w 0x264c4c6897b130a 0x6cc1ac8ebd06ba 0x16b402d80cb04a2 0x3921aec06d0d66) (w 0x5f41c184450102 0x127426e84db1836 0x1fec50581c50ade 0x2b8c3a381670f0a)) (q (w 0x20cc41b87d30f76 0x8e423f8563106a 0x264c4bd89850652 0x1c4a040c86911fa) (w 0x1fe54d849d00fe 0x1fc20d83a10801 0x18d409389b10f36 0x1eec36986d7041e)))) (q (q (q (w 0x1ae44108a11104e 0x1dd403fc4dd0bfe 0x224435c85531042 0x1a3c4b9885b1182) (w 0x152c02d81b70bfe 0x9441ae85c50102 0x16c06583590366 0x20603686b30b5a)) (q (w 0x108c322831b140d 0x1b4c10c86d48197 0x59e0408ee081cb 0x3d427c87090499) (w 0x15e411041c58926 0x22843d342198026 0x39c20880948637 0x39e249811b022e))) (q (q (w 0x35ec2e9862d03c1 0x1ccc3b8871506fe 0xeca194c5650e6e 0xd7625484ab0716) (w 0x20021c0c4c30255 0x136a1c5c56904e6 0xece1e384450892 0x75a1e2c0f505ad)) (q (w 0x962da89ed004a 0x23220ebc5ab1afd 0x1e3c29e43c7836e 0x226c43289b28827) (w 0x12ac32b83ca887f 0x2946768d8313da 0x1b6310806c8797 0x1ae417386090e6d)))))) (q (q (q (q (q (w 0x142c39b44498d7a 0x12a2224c4490a1a 0x130445d444b80c2 0x318446285ad116a) (w 0x117618f813888b7 0x1acc22fcc611189 0x12f445d445b88b6 0x29445a8479916e)) (q (w 0x25c06488a71936 0x22b414b827f0156 0x6fc0bc818b0326 0x1cc03780710382) (w 0x10c023845b0e7a 0x15402b804500b2 0x1be3ca87650e9a 0x6bc035823d0131))) (q (q (w 0x1c613d829302d6 0x1bac37487610671 0x22b418c88c90dee 0xb7c18788b100e2) (w 0x1bc4e9851105b6 0x11e2037c45b036a 0x326c45a803f03e6 0xd6c03782a9114e)) (q (w 0x2cb4459406f836a 0xa443fb406f80de 0x1cc03a85ff0d02 0x1bc46186d107aa) (w 0x11c22d873d078e 0x15c02280590086 0x1be03788c300aa 0x2ba40c58b211159)))) (q (q (q (w 0x1fe45718563149e 0x18bc65b87f51422 0x1bc46386af1186 0x10c023845b0e7a) (w 0x15402b804500b2 0x10c1d288c88087 0x7ca021c06f118e 0x117a022c03f1426)) (q (w 0x66c79740438086 0x60c04f404784ba 0x28b464740559bc2 0x318446280431156) (w 0x1ed420040439176 0x25dc357897880af 0x1a404c861280b3 0x1c5c13e406f80ce))) (q (q (w 0x68c5b58815113e 0x1ce137845280e3 0x228a03ac4c11109 0x121444780151876) (w 0x21d43b5888e8193 0x32425c84c50a62 0x130c44d8589004e 0x276441b87e10eaa)) (q (w 0x9e015802914a2 0x9c44b85b300e9 0x30fc35984c31136 0x27240fc8738804f) (w 0x9e013888a8053 0x2214013881d1121 0x13a454140279922 0x317a03acb510057))))) (q (q (q (q (w 0x19444134027804e 0x10dc21486bd0f92 0x12bc24286a509fa 0xd341d888f30956) (w 0x86c17f88fd04da 0x2a1413f88e905b6 0x2947408ced11e2 0x2e44738c5b0172)) (q (w 0x1dd4568807e8193 0x154c35c88211422 0x9c283847f0bfe 0xa94776407f8086) (w 0x33b462e40c98192 0x6fa0e0c303037f 0x24540648af705b6 0x123448541bf8382))) (q (q (w 0x13f4281834f1b06 0x6fe0e08915037e 0xb0416480ff0105 0xbb435e892a8107) (w 0x1af471740ff85b6 0x3fa0e0ca1f0f0e 0x204450f81c104da 0x13f423d82db0d56)) (q (w 0x9fc74084290f92 0x12ac25788b90d4a 0x2a1467682ff0762 0xbb41ba40ff814a) (w 0x83611b820c8383 0x44007809b16cd 0xc7c1b9815304c2 0xbb450d83350382)))) (q (q (q (w 0x267a0e0c6fb002a 0x32606481bf01fe 0x3fe2f784590cd1 0x24a44c1836d1225) (w 0x1f0449441bf9332 0x98609e833884bb 0x8666ba84290431 0x13c213bc02704ed)) (q (w 0x2b8c58b429185da 0x84c49942a5906a 0x23d40db88f88427 0x84c0ba42ff8546) (w 0xc0e021872e82eb 0x1cca18fc0430e61 0x9c39d43398086 0x10c39f434d8086))) (q (q (w 0x10c4d8434f804e 0x9c386436d804e 0xdd6013871486e7 0xf1e01380431811) (w 0x1a1eac0270e21 0x9c38c4007804e 0x10c0138bfc88a7 0x9c0218c5888b7)) (q (w 0x11e6013871288bf 0x2fba249c02717b5 0x2fe224ec0270086 0xb1a251c0270086) (w 0x9c24d42c78086 0x10c3db449b8086 0x10c68744b1804e 0x10c01384be897b))))))) (q (q (q (q (q (q (w 0xc60218030897f 0xf6a075c02701d5 0x10c67a43db8086 0x10c53644c7804e) (w 0x10c38d44f1804e 0x10c10b44f7804e 0x9c1944217804e 0x10c21f43298086)) (q (w 0x10e0218448887f 0xa32013c02700e5 0x1f72039c0ad0546 0xc0a146c8350d3e) (w 0xdcc18142a3869a 0x1086210896686e7 0x17a2224c375069d 0x7bc0294511855a))) (q (q (w 0x936246824c83df 0x137c24985050671 0x544bc453d89c6 0x153e4b68d370a62) (w 0x15566b881f10789 0x199417e41b98372 0x18cc5f342fd8cce 0x8407380528abb)) (q (w 0x3cc1698ce30816 0x15a6553899681cf 0x50c75880f304d5 0x48e24680690246) (w 0x50475880e718c9 0x39e091848d0286 0x48c0f882f500dd 0x3d6400a8ce30666)))) (q (q (q (w 0x1ae2073c0f301ce 0x87c67d41238492 0x319473c81f11a96 0x12341ff84110aee) (w 0xe64353421f81ce 0x87c3b9814309f6 0x19c07980e70026 0x60c53240e7891a)) (q (w 0x4b61a5812c8287 0x148430b83b10995 0x9ae2b9839a843f 0xec6c18e7701a1) (w 0x8ec37542f5814a 0x25aa11dc1870012 0x2a4499419f833e 0xcce02883948153))) (q (q (w 0x2945ad86c51d19 0xe5612583548697 0x4b437086e308c5 0xe6e0fc86488733) (w 0xffe0b782ad0bdd 0x132e03085991c99 0xe561ca86650259 0x236c47a8ea5126d)) (q (w 0x14c446c44fb930a 0x125e24b85508adb 0x16560358067030d 0x381c37383950dd5) (w 0xa522cdc1ad14f2 0x1ba4230866f0282 0xa3436a4141868a 0x242c190819308aa))))) (q (q (q (q (w 0xa364b9862f11e6 0x1692190c72d069d 0x300c40944559926 0x29dc4b245a59b82) (w 0x23622ddc7911422 0x255c2dd82dd02b2 0xa74146831917c2 0x1b414288f3126a)) (q (w 0x20741c8428d88aa 0x2f844ab813311b2 0x19fc30180ea8723 0x20ec3fd872515ae) (w 0x18bc0658b19106e 0x94c42c839112e6 0x242c22a88f3126a 0x1b405f804b051a))) (q (q (w 0x1ac40c68044817f 0x23cc15488d9008b 0x18c05f40eb88aa 0x2f844ab893501d6) (w 0x4cc34e40bf9426 0x25cc5f089570966 0x1b405f897b036e 0x25cc40e894708aa)) (q (w 0x1b405f897b036e 0x1641338c94817f 0x25da02cc6a9017e 0x16602c80bf165a) (w 0x42c00780110135 0xab416b806f0a3a 0x2dc2037c27d04f6 0x2fe16d82f70bb2)))) (q (q (q (w 0x3ae2ff82531a5d 0x2934197845d1bed 0xa360838058831b 0x286c1e882610ca5) (w 0x2cc402c42618df2 0x24d401c8ad68723 0x23cc4ba83610722 0xa344bb85ff08aa)) (q (w 0xa3629486ba8073 0x12bc156816f13fd 0xfac676827f103e 0x7cc052803f0d66) (w 0x115401c86b7067a 0xa62bc80288073 0x164598803908a1 0xe41d2897a8073))) (q (q (w 0x4dc069403980b2 0x1665e88199030e 0x28c5d9811507d1 0x1aa442489a31342) (w 0x33dc0238f608147 0xeb402980a501a2 0x212401d89a10762 0x11e4d180a30d52)) (q (w 0x306c33e84f70e4d 0x28e313880b0a2a 0x2682068c0070f49 0x4ac25586a90886) (w 0x11e02386a91342 0x46c0c283b100a5 0x33b413f881f0956 0x268c0238d83014a)))))) (q (q (q (q (q (w 0x1aa44d0812b1092 0x97c3f8847c808f 0x9f2069c96f12d6 0x30b208ac0a519d2) (w 0x28f42c18bdd139e 0x24cc15086ab1022 0xde437e41379212 0x30aa0ccc03b02df)) (q (w 0x20440bc8a1f0b96 0x25bc0cc8ee5026e 0x24cc1ce83b1022a 0x32405284ab09fa) (w 0x268c09580471b06 0x11e35488491342 0xec05c816f05e9 0x11e26180468193))) (q (q (w 0x12a208ac09f0951 0x3b4126412b8d4a 0x12aa006c519001a 0x73c2468673075e) (w 0x2b3a09bc5ad0d82 0x11b42f583c5089e 0x15440e3861103e2 0x5be073848d0cf2)) (q (w 0x25142dc856711e1 0x67c4b485f5039a 0x242411d865b0cca 0x1b9c0d683490c4a) (w 0x14bc0cb89670dd6 0x65e00a80390a62 0x17fc2cd81bb19a1 0x16b42dc88f10832)))) (q (q (q (w 0x6ee02586d10d6e 0x2b342ff8cb904b1 0x67c0dd894508d6 0xe428185310a5e) (w 0x84c0cb804b002a 0x25540f985c0832f 0x251401f8269153a 0x16cc2da8a7912ce)) (q (w 0xe429881970b4e 0xf820cbc52f002a 0x16c0b789690092 0x16cc2da89670066) (w 0x14e45ec852f0b4e 0x97a024c19700da 0x1b429c86b7026e 0x1260cb804917b2))) (q (q (w 0x14c403680150071 0x6ee4b481978a72 0x23c2024c0490d59 0x65c4b3423b832e) (w 0x14423681b8849b 0x39c2978679038e 0x18e44118d3c8373 0x6e40dd848d0a5e)) (q (w 0x12435b87070d82 0x1b410983cd0632 0x32bc75b41b9802a 0x54383806d0372) (w 0x36220dcc0490d6e 0x169c25581c306ce 0x36bc359868d003e 0x1adc00a870701ce))))) (q (q (q (q (w 0x12340dc86a70092 0x223469e401f8d82 0x541fa41b99d6e 0x1c1a12cc0490d6e) (w 0x5402486b7195e 0x12c18982df0372 0x84c00a806d003e 0x16c24682b28373)) (q (w 0x6e40dd8caf04d3 0x12435b870704b2 0x14bc03c41b9802a 0x287c3bb848d0626) (w 0x16c75b8b4b0ef6 0x1adc383823b195e 0x54109806d0092 0x12c0dc83cd04da))) (q (q (w 0x13ac71d4079803e 0x5403681bb0492 0x3cc474881ea8373 0x6e42a88da51eb2) (w 0x14bc51680251cf2 0x123400f804b0426 0x1adc00a870700b6 0x1c1c65780790092)) (q (w 0x7e02486b7002a 0x962c786071c89 0x4147805f050d 0x60bf8a911c8a) (w 0x81c340855b06c5 0x1bbc187800105ca 0x6d429780250c4a 0x1df43e980d90ac6)))) (q (q (q (w 0x20b4392882715c6 0x15741a7875b0e92 0x1adc06988290ff6 0x17fc5da824d0426) (w 0x1245ec86f712d6 0x7c01c85330a6e 0x181c105830c8003 0xb02012c6b703fe)) (q (w 0x2d1c377804b061e 0x16441c283b280bf 0x58402f8625039a 0x5fc002816302be) (w 0x9fc16d8117004a 0x1ea400083cd04f6 0x1dd42ae834f0eb6 0x1f4c57187fb0f06))) (q (q (w 0x36441388291042 0x14dc29980d30bfe 0x1adc297896b06d2 0x1245ec86f70426) (w 0x158c0da801f0072 0xe42988bb5049a 0x148c14a4001803e 0x9f402583451492)) (q (w 0x25aa002c2db05be 0x5e4298802581b2 0x1245ec86f70002 0x2ed4126801f0072) (w 0x17e08681388003 0xc54039c0730ad9 0xf341a68ced031e 0xb6c17280050606)))))))) (q (q (q (q (q (q (w 0x67c109825316f6 0x8ec0248bd90dee 0x14342858b9f0002 0x1adc1b4853f0a86) (w 0x1ca03cc01f0072 0xf341a68ced0466 0xb6c17280050606 0x411d8bd90426)) (q (w 0x7c01c853f0a86 0x6d61f584ae80e7 0x29435981f30b7e 0xaa41e6856d0266) (w 0xc3c03980eb053a 0x143403c86250dde 0x13f45cf83690a16 0x35a43be86b70a5e))) (q (q (w 0x67c10985ff0fa6 0xe40248bd90dee 0x1ce000823b003e 0xd94002829d0799) (w 0x1bbc187855b06c6 0x1c9456b8b370c4a 0x1ae4414882d0ff6 0x94c29785ff00e6)) (q (w 0x8ec02486f7033e 0x7c5ec82130002 0x1bdc52f819e8003 0x209c00f804917b2) (w 0x7c01c85030002 0x12341da86a6803f 0x1b445ec8bb50d82 0x1260cf81b71d6e)))) (q (q (q (w 0x325c3818a3902dd 0x12344e78eb7036e 0x2f6400f852f0d82 0x281464b40738da2) (w 0x14bc75b8033036e 0x273c3688bd9003e 0x1cc3688bd9091a 0xcfc3608bd880e7)) (q (w 0x1b4039852f003e 0x1ce00f852f067e 0x1b203ccb31003d 0x7a024c0790092) (w 0x1bba00fc049165a 0xd1430e40498b2a 0x8446f385ec80f3 0x1ce41868d6f0cca))) (q (q (w 0x9ec13f8117034e 0x6ba075c6a5002a 0x10ac2a4416f82d6 0xa4c37085ef0bd2) (w 0xacc35282ad02de 0x6bc09c8020833f 0x45c1a28de5052a 0x67c13d827f01d6)) (q (w 0x72408bc0150566 0x16b435885b90b66 0xadc655419f98ea 0x20042c0830f0096) (w 0x14540c582931bca 0x2b8c3f38725138e 0x1fdc3fa87ff0fa6 0xd8475e88450ff2))))) (q (q (q (q (w 0x25bc242819f131a 0x5401c893f04a6 0x16cc4c985b911fa 0x31d42d689850ac6) (w 0x3d4c1f6419f9662 0x24fc14e81930096 0x119c1a641b9922a 0x6ee33f8729062a)) (q (w 0x1c943fc8017037a 0x1f8c571811f0ed2 0x199c3328ae90012 0x16b44c285630c4a) (w 0x24fc129819f122a 0x23f42d989931662 0x7ae4b78c750b72 0x5c0de88130375))) (q (q (w 0x2b8c3b487250ff2 0x94c2b18ae90fc6 0x204c19041bb853a 0x1f8c3b48725002e) (w 0x2945f94207853a 0x6f4187861d103e 0x2cc449f81eb0372 0x16e447e819f122a)) (q (w 0x16b44c285b31326 0x37404441b998ea 0xd3404b80af04e2 0x1ca4395827f07aa) (w 0x33e400b817902f6 0x6e43ca87910eca 0x18cc10385930786 0x158c43481bb0c62)))) (q (q (q (w 0x94c2d689850326 0x24fc14e85b31326 0x23f40cf89151662 0x25bc2428c750b72) (w 0x5e1f380150072 0x264c0cf8b310bbd 0x3af42d689850b72 0x5e63a85b3002e)) (q (w 0x2b7c09a80cd0145 0x1fac113837d0eae 0x1d4c1d187db0fee 0x158c3c3874306a6) (w 0x4d41ea8c828113 0x1f6c3fb8a5315be 0x5e00b86b2812f 0x2be35985ad18e9))) (q (q (w 0x266c34e85b31939 0x37605786b3002e 0x276441b89ed0471 0x1ac43818993149e) (w 0x2bc4c2819301ba 0x23f400b899b122a 0x207c54a8b58815f 0x2bc35880a519da)) (q (w 0x1acc2d98c72815f 0x1ac4057870712de 0x28b463a4017802e 0x1f40d74017802e) (w 0x5c1f3407d82e6 0x2be1758c00802f 0x376220834d0969 0x63e31b818f1545)))))) (q (q (q (q (q (w 0x382200bc01717e5 0x6b47438a4d08c2 0x3a9a0cfc6530df2 0x126432541b98932) (w 0x6f612481488377 0x7ae1b08af90245 0x2ee0dd86b70175 0x1374093844709e1)) (q (w 0x1b5c369820f09b6 0x3012093ca110eea 0x2cb435b849904ce 0x5040d640bb8176) (w 0x36449b41418dee 0x41c05d42079276 0x82e25d8bdc820f 0x5ec1bf84a304ed))) (q (q (w 0x385c11788f102fa 0x215451680250bfe 0x126425d8c0512ce 0x136c41387d3050a) (w 0x1dd426e8801010a 0x143c0838d271042 0x5401c801f08fe 0x41c2a5820b0176)) (q (w 0x9ec0bc8206804b 0xb6c00a8039000a 0x2ec5988107000b 0x1612012c1bb004a) (w 0xdb431385370802 0xf5409a80970f6a 0x9c41d083a7000e 0x58c57187fb044e)))) (q (q (q (w 0x20a450f8e251536 0x13242ff80d9104e 0x81e23f850f0fe2 0x83e46583b911d5) (w 0x259c42a8bdd040d 0xe408884bb1212 0x5408381bb004a 0x35d2012c1b90176)) (q (w 0x191c09140bb87ee 0x19640d7410786c2 0xa4c17881390042 0x636197818d052a) (w 0x3f62f480fd0d35 0x15d42b9809b01e1 0x941b389588373 0x23cc00a88fe8377))) (q (q (w 0x17ac16586ca840f 0x196c30689e308b2 0x8461a483470012 0x84e00a8c6d12f1) (w 0x202c1eb83fd0145 0x1ee03d8906845f 0xd2c1ce8a9b1229 0x158c6c184ab09fa)) (q (w 0x269c488890d013e 0x1ac435985b5176a 0x2452119c07b014a 0x7ec488827f0576) (w 0x56434e890d0b66 0x2944f6890b0466 0x161203dc6b300f6 0x1b0c617423387ee))))) (q (q (q (w 0xeaa006c519001a 0x40c254407b80f6 0x13f42818039091a 0x98c20a81d28473) (w 0x146400681c484b3 0x27c225400d8d92 0x261c00a8972838b 0x15f40138800850f)) (q (w 0x11c4bc40278742 0x17c168428f8072 0x6660cc82f48543 0xade04f8a230389) (w 0x125215dc609063d 0x10c421242eb8662 0x17e02f82d885e3 0x86c6dd40998132))) (q (q (w 0x369a10dc27f19da 0x37240e242f58492 0x4f43e64315813e 0x4f4086800e8643) (w 0x25e2198cb810042 0x1ba201cc0390702 0x84632786f30422 0x366219ec5791bb5)) (q (w 0x372c6bb433f863e 0x18b45f34347852e 0xff41fc8372869b 0xd96036899886c7) (w 0x2421b9c04b1251 0xb5a048c6af0de2 0xde62bb85db01d2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1896152345206562911),(1,8855491125801930940616),(2,631424684523288039724957016125),(3,1842008533760098308),(4,13825851550),(5,8892389116447317893286),(6,9335110967620284145826),(7,981874339568910491),(8,981891931754954907),(10,2089179),(11,16913473660),(14,1053952271551668296),(15,16711131231),(16,1058450378587398298),(17,15385080012813586153514),(18,16711131221),(19,1022658461473636684649176801284),(20,76171108344352201986302108),(21,72846340961487381234901150),(22,1080980472223924305),(23,873798943896756375),(24,23576045938027306682605586),(25,1049465171914481850),(27,89464679944441726964629529),(28,119861063344218),(30,11275534473),(31,13423149193),(32,131954281685163),(33,122417759324477208761040900),(34,1139547609217958041),(35,121),(36,140203706007727),(37,16711630906),(41,13691617436),(42,117112149713049),(43,15053020588593549762626),(44,1044957722586587272),(45,136904634491092),(47,8043636203982964474007),(48,117111008805013),(49,16980582587),(50,139104932937947),(54,17047691390),(55,76774833280813776695156904),(56,1044962119760928937),(57,136904969265247),(58,596757225156504627076981514393),(59,1148518522038804630),(60,9408911463508352622755),(61,16711598134),(62,69521610305437937526177959),(63,38388006967741344731799556),(64,76775977105058132242473128),(65,777511577262194832877031866391),(67,631420149132809441467375648930),(68,10323082001655184067688867715281458422968517804036),(69,954855490852159639),(70,106663500800149),(71,116011497177237),(72,77078356174458872432910519),(73,1053968769662337179),(74,7748506298356499398804),(75,566248636133214547722942521167604653113348),(76,65894058083342404176658583),(77,106663500783765),(78,9408884439712504668329),(79,14295916706),(81,151404599881235030769198111991806663833254538265028754042201063428),(84,70729244753854675158745150),(87,4685864840329158909974),(90,1044962121035882659),(91,8670960626971926872218),(92,110513871986841),(93,1062978717226393675),(95,4766925862884544366267318047440944),(96,89620802109591),(97,1612350795918270511),(98,14631469139),(100,117111478624409),(101,572013781887344681),(102,13577312605488443564077),(103,1144028117692047542),(104,1463706165060976644),(105,1711506412973899862),(106,1121513417485918361),(108,563012082741239844),(110,945824577541238800366258470942),(114,14094294362598195322990),(115,120410818961567),(116,873801142919995547),(117,77078319217907683296755876),(119,873801142920011931),(120,127008828096660),(122,986394983572717723),(123,918837139931873428),(124,1148547663124029642),(125,9445881512852389888186),(126,42540184515162581979679913711192359080),(127,71939757254721205347827882),(128,9187559523131730370672),(129,1058463024514875541),(130,911196412949475699200350797889),(131,75264487762077085904633894),(132,1148550411634589889),(136,136905305038960),(137,8670987630974753603747),(138,120960574570644),(139,42706622003033677613007092783408070824),(140,5111761502069724833965058620194900),(142,1085498917742534847),(144,140754468823253),(145,208922913775708),(146,209465488687166),(147,8376949631491269743406037684666422),(149,124809335447700),(150,140201558532279),(151,100616455348376),(152,596759038729724008855957414057),(153,1121523315103948953),(154,13578415989046484197455),(155,136904835915995),(156,119857237680279),(160,1148554810351902903),(161,106115422822563),(162,102816619552937),(164,572025879535648859),(165,120410684711064),(167,136904634491033),(171,10805797016),(172,9187518997331482837145),(173,41875550170474338356722951415113941076),(175,195720317820963),(178,1342104577746755623),(179,76776087826070365047169192),(180,990909029768831124),(182,9445849989301513732216),(183,1035923583082487973),(186,9187514497031665614912),(191,1315075283132653602),(192,70730646814490666866311206),(195,14966964382),(196,94569275629730),(198,633896332992501224952949039272),(199,314470924420539200057605742633),(200,1121523315103940761),(203,16710885463),(204,959377234434793625),(207,1148554807130677431),(211,1135019818925662394),(212,127005875265688),(214,1153061707239088311),(215,1035923583082487970),(216,1035927981531660455),(217,138553096568925),(218,8597173647378151014537),(219,69827377897575),(220,127008828096665),(221,9187564042671658868838),(222,1053912140182569051),(223,628948501844129330158283505746),(224,9408924951217490428057),(225,1035952721147265174),(226,120960574832802),(227,132507192090782),(228,140203504623791),(230,4612194985665668800585),(231,16711958747),(233,117111680147625),(234,119859720970423),(235,77380144857966264375058601),(237,38388006954229446338076732),(241,1342130966160039973),(242,911196413097328906852962713665),(243,77380144857965714686623917),(244,15533149422392282284130),(245,75264487762078186892673116),(246,4685981958111075426342),(247,1058458074095050908),(249,117110874513544),(250,1058459173606678686),(251,25703719019),(253,1139547609218228377),(256,1342104578082299938),(259,92367433187368),(260,1657386792661942317),(261,15435849813),(262,131953275003048),(263,3894638637698113850404579821674536),(264,1148557009375551675),(265,140204376522835),(266,1067470223366914235),(267,1783477685348655150),(268,71335294322393141763981475),(269,7859168759946058866836),(270,130303403532450),(271,9335137985918976737481),(272,71335294344911141041881258),(275,1914091971288031279),(276,76171181937670413842841712),(277,140754468872405),(278,623991300118846993628696289366),(279,2256104348320290904778213977691630479967569563546630242308),(280,71939757254715705709002906),(281,7489941103259436146770),(282,76170481078504048477839508),(284,9187537011730797273181),(285,136900472725544),(287,103366643802266),(289,1144028117624897718),(291,4300331404681091761832755601326164),(292,15704498285),(293,1144046262788341919),(294,136904633532511),(295,16107372656),(296,76776087785532471244742751),(298,4685981960308353646633),(299,767595368392479715489584840816),(300,72846451646458172704039081),(301,93701122830846773298651174),(302,1116994974384062515),(303,1144052859925217366),(304,140204444229819),(306,864788446912544936),(307,1144052860528959680),(308,9187537021078324306088),(309,8523341629039725543619),(315,19949416089176351397003268),(323,126452293746778),(324,6288116485770747807882732737282089),(325,1135043461243666541),(326,37782916652444047322193945),(327,1785946),(328,106115422830751),(332,7121298999746992791705),(336,8043636202882311872663),(337,23576857594774246886965252),(338,1724939137335353417),(339,8670960626972329730231),(341,8892371081156141301923),(342,11476992165),(343,4685914399168258334775),(345,1058472370363621544),(347,120960574922914),(349,14499703851815465615364),(355,52176093322144594027990155232157057042),(362,918840438198337684),(366,11806425149670294888473),(368,1139547610694721729),(372,9371999958215322099796),(373,113262651236539),(375,112163139592379),(376,1071985919098757325),(377,572015983461122086),(378,1711496509650378811),(382,1148549312391143611),(383,594280738290288407771513020441),(384,869299193499615389),(385,1747438439814627332),(386,11474739607242592477278),(387,9371999958214516793416),(389,16979828884),(394,120960574890146),(395,129207784612002),(397,1040444776372428953),(398,25502392397),(399,1769956437951479812),(400,9408893442512773202079),(402,1139547610426187969),(403,1144019870952112191),(404,4036588706510639401915147547395314026906009604),(405,195719647174733),(406,1540133),(408,8670974137219912523939),(409,138553297944749),(411,208923115102268),(412,1783467236833591300),(414,1071986469458370723),(415,277323052425806766473933455364),(419,8486457137643985764502),(421,9482765986102764707993),(422,13577312604388931936303),(423,217708537167902),(424,9445881515601370595518),(425,4169446102448839639090),(428,9372081028507381694548),(430,71032251161202949640134804),(431,864791195288797241),(432,136905305702511),(433,264946674236677399775751061508),(434,17046683768),(435,136905372639385),(436,138553095594070),(437,138554573168797),(438,215509513912350),(439,128655813484653),(441,12483231802),(442,1787965338231652356),(443,594281948839421500889611599956),(444,71637525804301904147398813),(451,127243058445614023782727747),(453,227054654545955),(455,4686035995259289739323),(458,4868370111248057582948256797089966),(460,77682892686577302802784439),(461,1058470171541725355),(466,17114833145),(468,465523227511552004791115300514372415275012),(475,579425459442470088278474219604),(476,37782289463144991978610713),(479,4685936919366223913033),(480,628944875251318076495273345182),(483,225330175238654026754770034692),(484,1085496718316355754),(485,1135044009590931609),(489,126457260597442),(490,1769950939722170372),(491,13355929156956256428111),(493,22971214066320769101824004),(496,70730646814520908402647126),(497,71334740848004541286244489),(498,15436775526),(504,37782326356634788933599264),(505,981889733067243675),(511,8781708636060128682147),(513,1144052860528885929),(516,37782916801080430097506354),(518,102266795900979),(521,1044962122311393471),(528,93700237387201062685048934),(529,1612358492499599401),(538,13423018071),(542,195724143730795),(543,614054530138126393590352691218),(548,23576488659887275137712132),(550,210015244378174),(551,14027415752),(553,1823994135250616324),(555,1121528264315855017),(557,314460346836157933512206548996),(559,1765480878152605755),(564,8855473066866287550488),(570,114912791199944),(571,1135039062928777302),(572,216060678782980),(576,1245257),(577,4686036004055584063548),(579,572025879334281303),(584,140203236221103),(585,1787979085415464964),(587,129207247732899),(589,7707630123940050334330255286042628),(590,562164749229097570219685738814962668101636),(591,242663753972343489486328840217),(592,1612345298024710191),(593,225328059175747842285173432324),(595,927844339857825950),(600,65139311478968345111514132868965605422),(606,22971952030670855201849348),(607,940872817863699114383624331268),(611,25692219515670119061798916),(613,569516800123434430242888016021),(615,1067480119575584937),(617,1085496718383702182),(624,12765709898993914953754),(626,900825488791625792),(627,9408924974310187720897),(628,132507192058014),(630,8744815164409612288203),(631,1148520721598980259),(637,5111736730572930353889096911011899),(648,8781713157805590249637),(650,13355938164705535516714),(654,116558635663509),(655,9372081028507381202968),(658,138553297944788),(659,1144024262890971208),(662,13577312605488443564073),(669,115461271246285946663985246),(670,7017946483096730252800011519868932),(675,140204444623049),(678,17047478490),(679,16643981407),(680,15772303523),(681,37782916783066031587999818),(682,71032472495104737959846050),(683,139101912670395),(684,14020606465495427686492),(691,34156213174254879254175785),(692,14020660539472852377660),(695,1612349146650714147),(706,4612172458870298001482),(707,1058449279075770522),(709,1139539911093215405),(714,1826991),(716,1035928530884771999),(719,16712073328),(722,4685765759488022151199),(736,10201251913),(737,140201558532283),(741,112162736734356),(750,38386752372952306028978201),(753,127008224477347),(770,16711844009),(771,13577366650333440778285),(780,9298240003517442941000),(781,138554573168874),(782,1071985916682657955),(783,1148521271623278765),(785,140203773485214),(804,15168348322),(805,16711999700),(814,995412629731778708),(817,8671010170415783207082),(820,71939757254718455763452074),(821,1062978718837366954),(822,1053962723623772332),(824,127008828465340),(834,13423018070),(835,8634112124235662671910),(837,981901280421765192),(839,1035947775290556499),(840,981901275522916436),(841,69521462731482598198280344),(846,959376684007882905),(849,237501088940082),(855,16980582641),(864,16711901396),(867,1720507014486941758),(868,1153060608600088763),(870,115758447536633894559694889),(876,14093884489946221781051),(878,77380144790388626572009631),(879,9372081028507381203031),(882,126454038577239),(886,837765199813763220),(903,1148557009912447166),(911,4612194985665668808784),(912,9150639029325103300719),(914,3547457),(915,1459212463790161989),(930,8892199942722308874400),(931,231453774987314),(935,3186971),(936,3219739),(937,235302065684530),(939,3514715),(941,3252517),(943,8892402629447102455981),(946,3449129),(947,1711436584052072507),(950,3219755),(953,8633932013241286017178),(954,3383643),(955,3416379),(958,3449143),(960,3547447),(961,3383611),(962,3416411),(964,563006582632587305),(965,10403119255),(966,11275534376),(974,767593555003750291345859493947),(976,4686036005155095937084),(977,3318085),(982,3187019),(988,106663903510679),(990,3449175),(991,7822239234750920949799),(997,3514721),(1001,3449189),(1002,1085496716369977517),(1007,139652272644191),(1010,792354168514104524436404863036),(1011,3416427),(1013,3481963),(1016,208915598811227),(1021,3481969),(1024,227055728476210),(1028,11806208974138462511129),(1034,127005875314838),(1038,16711999689),(1039,11275616404),(1047,314470926191660839755829436457),(1055,76171182144862937689981130),(1057,106663500767381),(1058,111225344855154132972478505),(1060,2031768),(1071,9298140914980463673540),(1083,15772328131),(1089,1720444882952609847),(1092,195720318378052),(1097,14094177265709348806750),(1104,127006345191599),(1116,15906611389),(1118,8338770589565932830883),(1232,2031828),(1235,11342733460),(1236,1720444883825385559),(1237,72544183289042124896305216),(1239,34156213174254881469030473),(1242,1071985917353828522),(1243,1720444884026351671),(1245,1612347497383387183),(1246,139104127639708),(1247,8486367065097252626491),(1248,12886147136),(1249,8855301946572114747451),(1252,8781708649255677542556),(1255,15772475602),(1256,93695551328666912121307177),(1260,3481959),(1261,119860593516741),(1262,272379151208766884959312298022),(1264,1148557009375576286),(1268,77380144857966262831407275),(1270,136903896244377),(1272,8892402629444485013660),(1274,1630365194897940522),(1275,1071985917487964323),(1278,767592344675951105516994478136),(1280,195720318345252),(1284,139104932921537),(1285,195719982514212),(1286,208915598630972),(1288,3383679),(1289,16980582593),(1291,1153061708312879263),(1292,4058747612061388652585),(1293,140200686084250),(1295,3416445),(1296,139104395894977),(1298,1071983718196240547),(1300,1860115304400543806),(1302,16711753897),(1303,71939794188730202393526444),(1307,990909030104408265),(1308,136905372541121),(1310,3416421),(1311,117110606168221),(1312,140204444623079),(1315,210015244443710),(1316,1148521271623344282),(1318,106115422937238),(1320,196819494158374),(1323,886423103283045288725422334016),(1326,77077913371531910118367390),(1328,1603418372179566597),(1329,1558296054712688666),(1330,12953542820),(1331,1711436585461358651),(1332,1612347497383321641),(1338,1720444882952658999),(1339,1720444882482896951),(1340,1148554810352296158),(1341,14094370921041806483550),(1343,1720444882482847799),(1353,999920078253891738),(1354,11208515732),(1355,14094393464882962882654),(1357,563012082405703748),(1359,208915598762076),(1364,195720251088973),(1365,115461271264300344905031774),(1370,1657386792662171721),(1372,13577366650333441122352),(1374,1720444884228071511),(1376,486442641329111076),(1379,1720444882751332411),(1381,199567937781810),(1387,13577312605488510672937),(1389,89464679908407982143356936),(1391,1612349146650828835),(1393,3449191),(1395,3137847),(1396,13208364209366475661353),(1399,8818602137952919707802),(1422,141300197744804),(1423,3023169),(1427,1657393389933281360),(1430,16712081601),(1431,136905372786881),(1432,17114800321),(1435,13577312604387119996969),(1439,128656686538949),(1440,15705358435),(1443,1148548761762881719),(1445,11437445232199628939305),(1447,104465886863513),(1448,106115154305177),(1452,1157531219791372454),(1453,139103053717676),(1454,1076488965346123938),(1455,4685968447310783823923),(1456,38387564232380472663433271),(1457,128657827389637),(1461,127006345191593),(1465,196819964190758),(1467,140754200109225),(1468,14228717652),(1469,563012083210747952),(1470,905298297328558149),(1472,1058450378654703779),(1473,1720444883825385566),(1478,208915598770267),(1480,855787295844130979),(1481,1053958868621434964),(1483,4612172442925231693850),(1484,1711436585461702747),(1486,14228463700),(1489,210015244214303),(1494,132507057873052),(1498,16711999657),(1507,229256563884123),(1509,122608030015637),(1513,1117012562744901725),(1516,17047437407),(1519,126458065084500),(1535,16912449657),(1536,11437553315291949621270),(1538,1736904),(1541,13208440772759499759657),(1549,202317723713613),(1555,6198790603742216781847),(1562,136355146301539),(1564,102266125508775),(1568,136347965653087),(1578,38388006945207401528623129),(1587,15385007945872021471258),(1592,927846539149631651),(1598,109964048392256),(1613,16712081609),(1616,1932095923363119136),(1617,13624737989),(1620,208915598368797),(1622,96718751605150747711578137),(1623,16712081639),(1624,1720444884228071486),(1626,1603343596932210761),(1629,1148521271623344298),(1633,13624737991),(1638,77380144857966262831554733),(1639,12765570287955625025562),(1640,37783101322573157069447209),(1641,120960574963781),(1644,4612194981814492168239),(1649,104466155413658),(1652,16980213949),(1654,14295728281),(1656,990912328840634522),(1657,209463542431794),(1663,15436677222),(1665,1153061708514549982),(1668,106115624296618),(1669,1076489519061254295),(1677,139104060407995),(1680,9372022455321329320094),(1681,71335294362929935181734050),(1685,1148550412104114359),(1696,208915598417965),(1699,1062978720179380399),(1713,130305551278274),(1714,995399983804268701),(1716,23891640325),(1717,140754468823260),(1718,231455587131428),(1719,15906472100),(1720,13691756731),(1722,1062978718233223331),(1723,1035928530884771990),(1724,9372062987717371166783),(1725,1630365194897940554),(1729,120960574963865),(1742,195721459228708),(1750,108207494967663788334891094),(1751,16712081577),(1753,4686036004055382761527),(1762,136353670561912),(1765,116559441059992),(1768,1148550412104114363),(1769,1148550411902787771),(1772,117110606168217),(1776,14295531673),(1778,140200283398310),(1782,140200686051494),(1784,106663500800151),(1787,869298094726373530),(1790,12617752729),(1801,126457259802709),(1810,4612172461069388365874),(1816,4686035996358868475963),(1817,4686036004055584088123),(1818,4686036005155968368732),(1819,38387453497865138430525490),(1824,38388006945223346661892151),(1825,11437553315291882373142),(1830,107212988154007),(1833,136905372475561),(1835,71939794188730202729169068),(1837,71335294344902343740719266),(1843,9298154414233064259749),(1846,1067477920552427668),(1852,121510733455532),(1856,117110941900953),(1858,1022438075988066499),(1859,106115422937254),(1860,563010433741979690),(1863,117112081981509),(1867,140754468872365),(1869,102815747006615),(1874,38388006882157006745313305),(1875,1736856),(1876,16644964464),(1877,8486358058452586397858),(1881,76775645036653097337471014),(1886,138554573144173),(1894,2031816),(1904,1144052860529279168),(1912,9372081032906099441784),(1932,112163139387540),(1935,113811936993429),(1959,131954818351216),(1968,873798943896707223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475975 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b21bec6c10bc5 0xba471a41ad8de2 0x256c0d98377195e 0x5c012806d0d22) (w 0x1dca174c6c100c6 0x256406b849106fa 0x1fec3ba884509ba 0x17d45cc88291042)) (q (w 0x314012895b051e 0x25721bbc01f0d82 0x6cc49883770282 0x1b04174819f068a) (w 0x18c00b802511de 0x20744a141418c0a 0x5c01289550982 0x125c0e48eab00c6))) (q (q (w 0x1b040a083450c0a 0x49c41086bc833f 0x1e2c6fb82db0366 0x31414782850562) (w 0x1b040cf806d0d22 0x5c0128931149a 0x153423141c980c6 0x342c2f3883f0862)) (q (w 0xcbc0cf8b2f0636 0x1a9c1c9839716a2 0x29340e48f610aee 0x18c00b80251262) (w 0x7263608141092e 0x7240c6870306b1 0x5c01286051262 0x1b040a0819f00c6)))) (q (q (q (w 0x5c0128358831b 0x6243078d6e8393 0x7240e3875f0bce 0x3d842bb86a7072e) (w 0x125c3028d77017a 0x67c03186c10282 0x12e41ef8b36817b 0xa543de87fb0156)) (q (w 0x1aec16588271052 0x1bc2ff82db017e 0x250c657895d04a6 0x23bc05e8571103a) (w 0x255434880c50c0a 0xd6c3608141004a 0x1b40318017031a 0x3b82037cea7033e))) (q (q (w 0x2ae35b8caf03aa 0x1b4281853503d5 0x31c404c8294817b 0x1924353839b0cd6) (w 0xb3404a40bf80de 0x11bc2314141852a 0xbc25381c7080a 0x15341e98d710282)) (q (w 0x15e408182b304fa 0x1bc43b80ab0d4a 0x183c6b88214805f 0x1bc133802f017e) (w 0x99c4a4402f8d6e 0x28445c188db09a2 0x1adc0368a9f1042 0xc1a05fc28f0a06))))) (q (q (q (q (w 0x2fc46e826709a2 0x9245e388330da6 0x14d4147806d0d6e 0xa3c037802f06ce) (w 0x1adc770806d0156 0x2e046f88df6805f 0x49c41086bd05b6 0x11dc0f5848510ee)) (q (w 0x1b403782850562 0x2934197835b0d6e 0xa3c03682510a06 0x2cb401780ab0d6e) (w 0x1fec0f2402f805e 0x3acc343883703da 0x1b41b08a970302 0x5a055c0170d5e))) (q (q (w 0xbe01780bf80c6 0x17e0b8805f1721 0xa5401783451bca 0xa52093c02f068a) (w 0x6060178141868a 0x338c3b98b5d0091 0x3a146f8404985b2 0x19240c0809f0092)) (q (w 0xbc1a2806f024e 0x27c4e782b28093 0xa520c0c06f0092 0x1e40fc86231d36) (w 0xbc1a280490302 0x6bc4e781fc8093 0x43c09c829b047a 0x1e61a28cbb1492)))) (q (q (q (w 0x8f40d789cf0ee5 0xa4c14a813905b2 0xd1419980790236 0x49c04f8049005e) (w 0x187c004407980de 0x1b24230832105f6 0x1bc438781ad16b6 0x1bc024812700f2)) (q (w 0x242024c02f068a 0x2dac03786f10d92 0x1e601783450092 0x210c52482350951) (w 0x13bc04f88771be2 0xd14024829500de 0x21a03cc079005e 0x1dcc09c804d021a))) (q (q (w 0x514277829500f2 0xbe01783450092 0x1acc2da85af0005 0x48a024c02f145a) (w 0x1f3c410857f1d1e 0x1a9c2b0806d1452 0x54124806f091a 0x1e60178065002e)) (q (w 0x393435983670005 0xc3c14981730af6 0x1a9c07381c300f2 0x124017806f091a) (w 0x1e645087728007 0x33c427e81250245 0x1e418783410012 0xc2ba857301ea)))))) (q (q (q (q (q (w 0x1a9c00a806d01ce 0x5c00f806f091a 0x1f2001c02f00ca 0x99c1978e8705de) (w 0xc40e866d00a2 0x1bc24686a7002a 0xe024802f00ca 0x39e2024c01f0dad)) (q (w 0xa9c2a885170aaa 0xbc246800310ee 0x2844024400380de 0x8fc16d86bd1042) (w 0x1544006801709fa 0x3600a806d091a 0x3454980e7030d 0xc3c00180cf06ae))) (q (q (w 0xb5a006c0e7002a 0x145c73c82ef03e2 0x154400682eb016e 0x109c256400d891a) (w 0x179416b8d710852 0x1263118d20805f 0xb5c2f58e6d1ae1 0x1bc165827c80df)) (q (w 0x25409f802f0092 0xc2a886a70206 0xcdc00b402f90ee 0x1cc28184da80df) (w 0x1e140378d7507ee 0x1b436a8833143e 0x8c431280490692 0x27c2c382db05ee)))) (q (q (q (w 0xc01786a508f6 0xa3c0318017061e 0x23c081400d801a 0x34176827d0b0e) (w 0x1bc4364400d90ee 0x7e445c8218805f 0x1f608e836a80f3 0x33c53c802f06d5)) (q (w 0xc024866901fe 0xfcc02782210276 0x154424688770af2 0x29ea024c00d059e) (w 0x2f6427187851066 0x11ec06b89f707ee 0x1234036800d0072 0x1f42a88049066a))) (q (q (w 0x13c110804905c2 0x15442bc848d07e6 0x1260068877059e 0x21dc04682cd04f9) (w 0x4aa006c00d0092 0x34029858b0a56 0x3430e809f0d4e 0x3430e81148093)) (q (w 0x13c6b28048809f 0x10a42f54049801a 0x1260278049086e 0x12443b808d05b1) (w 0xb62024c00d0c3a 0x1874024887701ea 0x2340954049801a 0x18743248877009f))))) (q (q (q (q (w 0x234029865d001a 0x27c43b81f101d2 0x1f6024800d0c3a 0x187404f88770205) (w 0x14c21984ab001a 0x27c02481f10236 0x3403e82d30c3a 0x3430e8877038a)) (q (w 0x12457786a68093 0x13c353407d801a 0x13e2a8807d10ee 0x5a043c5570a55) (w 0x2f6404385210f42 0x13c27e82db00da 0x3bc2f0862305a2 0x21dc35380e901ea))) (q (q (w 0x1894006855100fa 0x1fc47a7404f8092 0x1a242cb81b1145a 0x29413c86b30226) (w 0x19c0248003095e 0x1a44ed86a500f2 0x20ac5c0810d001e 0x35d41fb84e30eae)) (q (w 0x123401c847b00e6 0x13c04f802101ae 0x1372034c017001a 0x1aec41087750472) (w 0x123c23d80690be2 0xe401080d705b6 0x2e0400b8073091a 0x1a6006804f013e)))) (q (q (q (w 0x1e1403780bb09c5 0x1b43698833143e 0x12431280690dd6 0x35c16d833108f6) (w 0x3404f80211702 0x1cc027848d0072 0x319c4194069802e 0x1f7c6ba80e507ee)) (q (w 0xb8401789bd00da 0x8408680d700d2 0x123401c809f1702 0x124312804f08f6) (w 0x2572006c003001a 0x111425c40218fe2 0x38c1bd80b10802 0x1eb413e811f0136))) (q (q (w 0x8fc18183570e9e 0x35c20e88d505a6 0x255426e84db098a 0xb9417380c5092e) (w 0x287c3c286bd05b6 0x29d441a88330f7a 0xac403686911b66 0x6cc2e2800300f6)) (q (w 0x24c442886c1051e 0x18c00b8025001a 0x179c3278020805f 0x1b041478b8d0be2) (w 0x18c00b8025001a 0x1b8c5bb4021805e 0x179c231821d180a 0x170c17e805305e2))))))) (q (q (q (q (q (q (w 0x35c16b82d303e2 0x84410877509ba 0x15dc3538393072e 0x37f413e827b0136) (w 0x235424b802f051e 0x6cc0398955098a 0x5c01286c1018a 0x2b6a010c00d00c6)) (q (w 0x23bc3df8035053a 0x2074516895907de 0x10c44ae84c11286 0x40201ac07b175a) (w 0x18943278465164e 0xd42f3843916f2 0x24c44aa84c511aa 0x1a9c1c9838d004a))) (q (q (w 0xc01785250aee 0x209c3b28d7105ee 0x136c1fb88290ff6 0xb6c35e88210eea) (w 0x6cc00b80730042 0x1b04062828f00c6 0x28b45bc4021801a 0x125c010809b103e)) (q (w 0x1b044aa84c511aa 0x340318017004a 0x441f9809a8043 0xb44148851d0216) (w 0x299413e82ad05ae 0x845ce86c105da 0x18c00b8025001a 0x17c41fb8552801b)))) (q (q (q (w 0xbe01280be8043 0x1e344e08ad7049d 0x5641248bc70fee 0x5c0018bb50c96) (w 0x341b08015051e 0x2f1a01ac0631482 0x14d455588330492 0xc657806d001a)) (q (w 0xe60318035002e 0xe414781370d59 0x18c01a8caf0e0e 0xa3c1b78148806b) (w 0x2cbc3388361039e 0xd413082ed00da 0x18c00b864b001a 0xe605e8016806b))) (q (q (w 0x72024cb9912b9 0x3401c401d8992 0x259c0dd86e48073 0x13e3578017006a) (w 0x1fec5168ab51291 0x2a5c12a883711ea 0xd84001807b0632 0x25fc02789810be6)) (q (w 0x1a601a824d001a 0x1be516803519fd 0x4143fb8bc7017d 0x17cc034828700de) (w 0x25fc02783611302 0x28a027c035001a 0x1fac11387750c0e 0xfec1fe8a9b04de))))) (q (q (q (q (w 0x22441488210fee 0x1fc45e385850a06 0x5c0db8207090a 0x23dc42089af00c6) (w 0x1ec2b3823b11e2 0x3401a8b410006 0xd842cf804f0932 0x18c75e4069801a)) (q (w 0x1a6006806900df 0xf2a037c00d00dd 0x28b421a807380aa 0x8ba03cc06900c6) (w 0x89c3ba815f0c0e 0x2a6c3fb87d30fd6 0x20a441081cd020e 0x34c1b48bc7104e))) (q (q (w 0x126401a8b41002e 0x167c037828f06c2 0x25a4027806908ae 0x18c03c8855001a) (w 0x1a65e387da809f 0xc2a3869d0869 0x13f40f4828e80df 0x29dc7208db3106a)) (q (w 0xc03d806f00da 0x3412480351682 0x13c3578017003e 0x1e66d7804e80df) (w 0x1a742e0406f80de 0xf841b28547128a 0x1aa4027806f00f2 0xd6c01a800d0006)))) (q (q (q (w 0x1be1ec8c05009f 0xc036802f076d 0x13c006803506b6 0x6cc2a3810680f3) (w 0x1efc4a18063002e 0x1bc03c802f12b2 0x1b0401a8003001a 0xbe0278605009e)) (q (w 0x3437c833506a1 0x3a0436f404f806a 0x2a5c41a8ae31b5a 0x34027836100da) (w 0xc01a8017003e 0x256c024895680df 0x1bc012800d0d82 0x1b454b8833143e))) (q (q (w 0x3401a801f009e 0x115c1474049802e 0x13c00680490072 0x1a4147403980c6) (w 0x26ac516817514ae 0x24dc03180170bea 0xc01c893b1272 0xe0178035001a)) (q (w 0x151c03686390379 0xd449b800d1272 0x31f43578017005e 0xbc4998003051e) (w 0x5d44f684e4801b 0xd44998931001a 0x1abc00b8025005e 0xe0018b2d0006)))))) (q (q (q (q (q (w 0xa246008c2713f9 0xc025807b04da 0x5bc122870e801b 0xa4c1b2827b002e) (w 0xc3c18982db05be 0x12c35482dd1012 0x1a12017c2530006 0x33cc5334035886a)) (q (w 0x399c0da40398ac6 0x2946f0803f04fa 0x126359800303e6 0x13e40f84cb1aed) (w 0x1314260881d11a5 0x1a6099819080c7 0x273c032406380c6 0x18c325406f8296))) (q (q (w 0x255403485c080c7 0x5c012881d128a 0x78c01b407980c6 0x1db42d68083128a) (w 0x18941b6859d0ea2 0x32c422685710316 0x19412d8c01136e 0x1d943be87771422)) (q (w 0x1e543c98791051e 0x169436882dd0bba 0xc4c206818f04a6 0xc025807b053a) (w 0xde49986af12d6 0x1f640e80691809 0x2ed4478803711ae 0x255201bc06300f2)))) (q (q (q (w 0xd842b88649099a 0x2f643c88a110db2 0x235c0d4806f05ba 0x1b44189803700fa) (w 0x1abc4b580030096 0x2ed4478893300f2 0x1fec296403780c6 0xd92031c2dd0f2e)) (q (w 0x1e43548037074a 0x7600e8b92806f 0x1be29e850109bd 0x256203cc0a10615) (w 0x2f64157820b048e 0x114088805b018a 0xdc025806d0d5e 0x1d9a03ec00300f6))) (q (q (w 0x1a7402d89310366 0x20cc50f8ee11936 0x5c012801f1126 0x12c036803700fa) (w 0x38c4498407d8006 0x5c02481b3004a 0xa4a024c0030096 0x1a9469185990782)) (q (w 0x1e41598497137a 0x9a45ec8049008a 0x1b401b800300fa 0x28b406a8c04808b) (w 0xd2c04f8d828093 0x1e605286b1134e 0x1f65ef85631c25 0xf1c003805700dd))))) (q (q (q (q (w 0x2b7c1df82091836 0x2144016862f0186 0x122c23f868b0d1e 0x1e403e82af0912) (w 0x1fec20186af0222 0x20cc41b8ae30f0a 0x12403d8893106a 0x53c516828f0a6a)) (q (w 0x1b42e28037008a 0x2de2016c0030096 0xe9400b8045804a 0x3ac1594057805a) (w 0x17fc06c815b02f2 0xf9400b81b3004a 0x28b408886b10de2 0xdc00180571936))) (q (q (w 0x15e0168015051e 0x33b413f8e67095d 0x1acc0f9800307d6 0x69c1ae407d814a) (w 0x72c4d38283013e 0x1ac4378807d007e 0x15c0f986b3014a 0x32016c003005a)) (q (w 0x2b9c0064057860a 0xc9c1af8056801b 0xd202bc06d0006 0xdc1594035805a) (w 0x83a041c035145a 0x14d427d88930d9a 0x1ec136835f051e 0xc9c03680170096)))) (q (q (q (w 0x7c02b40878006 0x13145a588d0803f 0x12c3be84210f1a 0x156202bc07b0006) (w 0x8a41168057104e 0x5414785470a06 0x7e0018017003e 0x1b4193800d0d8d)) (q (w 0xc35781210de2 0xd4516835f006e 0xb4516801f005a 0x45a006c037006a) (w 0xa54060824b0de2 0x9ec05389c9072a 0x5ac0b881a504fe 0x13c2d986a5025e))) (q (q (w 0x3435886b30106 0xdc0018035145a 0x16cc3f2400d805a 0x20b43928a2d0d66) (w 0x9449882df0ece 0xc02580170366 0x340168ea6806b 0xb650c88ea801b)) (q (w 0x2d04357836115d1 0x27443bf89d9003e 0x1ec136800d006e 0x7e1af80030096) (w 0xf5c26c82b5058d 0x1ddc3f38d7b13ea 0x17cc3ed84890916 0xd844e18b73005a)))))))) (q (q (q (q (q (q (q (w 0xc4419389390a8e 0x12c136800d003e 0x7e03d81930006 0xb63578547010d) (w 0x1f9c2bf87271af5 0x1c04b87a5147a 0x127c04484890916 0x23e42f989dd032a)) (q (w 0x23dc188802d06c2 0x7c47588411196 0x345a083d906be 0x1ec13684d5006e) (w 0x7e51680030096 0x2b5c016cb1f005d 0x1abc1b0895d0be6 0x24c446a88ef006a))) (q (q (w 0xbe006803712b6 0xa4c09f80c1009d 0x2b8c2c7818b052e 0x1b429a853b106a) (w 0xd8401b8b410006 0x106c2514035801a 0x137426d815d06fe 0x7fc23d809f0002)) (q (w 0x29c0d3830d10be 0x5e41ce827f04f6 0x1dd46b485810afe 0x1afc41388210fa6) (w 0x5c75e8503000a 0x1acc2d980350de2 0x7c516802f0d62 0x2d04001804b09aa)))) (q (q (q (w 0x99a000c037001a 0x16006801500ca 0x17cc33d8b7d0afd 0xf43ce825706a6) (w 0x9400b86af06c2 0x20043e787470ff2 0x12c13686a30f02 0x1ec01b8b410006)) (q (w 0xa3c000847f001a 0x112200fca2d000a 0x136c06f8383088a 0x1f4c3c28a61199e) (w 0x20d4419827516be 0x88c29a853b1c6e 0xe94359835500da 0x372c149830f027e))) (q (q (w 0x28b41a3808b02ba 0x5c3578361003e 0x126401284ff08fe 0x12c002828f0002) (w 0xdc0068b410006 0x260401681048003 0x25fc49b86af06c2 0x1601b88f5001a)) (q (w 0x94c13385471301 0x5c12482df051a 0xc02588f5000a 0x28b401b8937001a) (w 0x1601b800111b6 0x25fc1b080631301 0x31541dc8286803f 0x7c35780170492))))) (q (q (q (q (w 0x26fc14f8a2d11ea 0x24dc46d800500f6 0xdc001804b0002 0x1a1421a8001801a) (w 0x5414740018002 0xfc03c8072800b 0x250a00fc00103e6 0x5c75e8025039a)) (q (w 0xabc03d402d86c2 0x12c03680490a4e 0x2d0414780010006 0x7c02d868b001a) (w 0xa3c01683a5006e 0x44400f803700b6 0x2d82017c00d0002 0x1b4024807b003a))) (q (q (w 0xd84001804b074a 0xdc02d828f005a 0xbc235800d003e 0xdc2df80010222) (w 0x14d4417401d8d66 0x2e4c47786f100da 0xc02589310232 0x1ac400683610222)) (q (w 0xa3c000801d145a 0x2a2016c03700b6 0x62c149830f0976 0x14d4157807b0156) (w 0x11fc00b86f100da 0x16c147802d004a 0x2d0408880030096 0x7451686b1001a)))) (q (q (q (w 0x1f2006c001006e 0x400e800d03f6 0x5c00f80448003 0x600086af1936) (w 0x10d2006c4a300dd 0xbfc057401d945a 0x12c036851f015a 0x207459880170006)) (q (w 0x284c0008a3900f6 0x76000801d086a 0x27b416d8a0d051d 0x4509801719da) (w 0xc8c36b8833143e 0x1ec00e8b3100da 0x65c00080030096 0x1b43818618803b))) (q (q (w 0x7e0008b310d62 0x284c00f80690869 0x17fc0a4401f8002 0xaf423c8e24805b) (w 0x291c26e845f01c2 0x2084017c8330eea 0x216c2ff87f1178e 0x140c016862f0c6a)) (q (w 0x65c001804b090a 0x5ac58e402d802e 0x13c2ca8693025e 0x1ac435989ed0066) (w 0x40018a2d103a 0x28e426284688067 0x2074598806d002e 0x44201ac0011426)))))) (q (q (q (q (q (w 0xcc1478035005a 0x20745098b3100da 0x400e801f1472 0x200fc945003b) (w 0x284c12f402d9662 0x207401680011472 0xaba00ec01d003e 0x5c5ec802517be)) (q (w 0x1b4001804b0d5e 0x722001c05b018a 0x1ec00080031426 0x2d62001c01d103a) (w 0x59c35a80710346 0x42d68325195e 0x394c50481c8803f 0x7e00f80010b72))) (q (q (w 0x400f8a390101 0x4598801d0006 0x9450980168007 0x400e80031286) (w 0xc1ec8c048007 0x762608002802f 0x284c12f8b2d0001 0x6000802d003a)) (q (w 0x403484810005 0x36c1b14001802e 0x2194494898b01c2 0x13409c40038002) (w 0x268200bc77303fa 0x5c150401d8002 0x3a244c540178ee6 0xa4a00fc001132e)))) (q (q (q (w 0x50400a801700be 0x16545a34017868a 0x1ac1a280990482 0x42012c017002a) (w 0xb4416c8093021a 0xa6c03b823d0356 0x5400b8067004a 0xec02c4017868a)) (q (w 0x1b8c10d40258b6e 0x37841ff881e805b 0xb40b6812d08b2 0x4012864f0da2) (w 0x12840184025814a 0xf3c4c185630972 0x37c07083990776 0x1dd426d84dd07ee))) (q (q (w 0x209c41087bd15c6 0xb7c506843b08e2 0x1b9c4cb812d17a6 0x121401289e10dde) (w 0xa144b6854f1342 0xa3c3278d2b127a 0x3b3400080c7002a 0x2f4c26d40258002)) (q (w 0x25b4242854f132e 0xb60008015051e 0x4242738a17030d 0xcf2018c6fb0c9e) (w 0x395a010c9f70042 0x35ac67486e90852 0x8443278e970d96 0x28ba019c60d0de6))))) (q (q (q (q (w 0xb41fb8d030b2a 0x1bec12e87530eae 0x25b4242864f1a56 0x260c2b18015051e) (w 0xcc023893d0062 0x374c49e40358002 0x2201bc001008e 0x1f5468185eb0dba)) (q (w 0xb44a783f708e2 0x1d4c66687570982 0x1bec01b825d006a 0x25b4242864f1a56) (w 0x260c2b18015051e 0xcc023893d0062 0x97471240358002 0x17c46e8800117a6))) (q (q (w 0x260c2428563006a 0x265c695803112da 0x541478047127a 0xc600080330c9e) (w 0x371201ac32d1401 0xd44c18a5d062e 0x35c416983790692 0x209c3e98bad0c1e)) (q (w 0x137406b864f0042 0x2e3441087750a9e 0x17c400a8bd3051e 0x860008033132e) (w 0x11c01080010425 0x9601289288043 0x9742b184851c49 0x265c4c18bd312da)))) (q (q (q (w 0x9201ac0470002 0x17c40108035008e 0x400a828f0066 0xf22012c0011092) (w 0x1a3427684d31872 0x1844010802501f6 0x86018835b002a 0x15e40c483331b05)) (q (w 0x9ec15685e90d4a 0x179c2bc881e804b 0x20843ba802d07ee 0x29401282db0d7a) (w 0x11c4cb8bd31092 0x3b3200ac001002a 0x9600088490192 0xcc010864f002a))) (q (q (w 0x260a00ac0011342 0x447040218002 0xce000895e8063 0x253a01ac00112d9) (w 0x44cb40378002 0xf600087048077 0x244a01fc0011321 0x44c540458002)) (q (w 0x12e000893c8093 0x23ea026c00110c9 0x4424404f8002 0x1660008c4080af) (w 0x3bc202dc0011d99 0x46bc405f8002 0x196000828a80c7 0x30d2033c0011d51))))))) (q (q (q (q (q (q (w 0x40df40698002 0x1b6000843e80d7 0x15a2038c00104b9 0x42a740738002) (w 0x6000872080ef 0x7201dcbff0075 0x15c43314079804a 0x1f62d8809c80f7)) (q (w 0xf6a040c05101ed 0x6c26340198032 0x1d62d480748037 0xe3a041c5b704b1) (w 0xc7425f40878a06 0x22e246828e8113 0xa3a046c40b051d 0x103c147408f8822))) (q (q (w 0x24e203828e8123 0xa3a04ac519051d 0x3b4147409781e6 0x27628d828e8133) (w 0xa3a051c517051d 0x13d414740a981ea 0x2b6279828e8157 0x105a057c4f9051d)) (q (w 0x135400840b789aa 0x3e26a800e8023 0x15cc7b088150371 0x17cc01f40bb8aea) (w 0x9cc001403f8092 0x126400e40bd86e6 0x2fc1158032817f 0x30601f80650de6)))) (q (q (q (w 0xe1a061c833158d 0x124c1b6839f077a 0x7740ef80df0946 0x159416082c30b9a) (w 0x17ec2fe8339063e 0x37c06d82a2818b 0x18fc32085c709be 0x77c244800c8193)) (q (w 0xb22067c5d509b6 0x38da069c6a109b2 0xb2205ec4dd017a 0xdb406f84e30d42) (w 0x171c0648505063e 0x14d431f86410b92 0x87a064c7850eee 0x10ec6748037016e))) (q (q (w 0xafc15c836d018a 0x1b3c18f837b01be 0x13f4282800d00de 0x175406781dd03be) (w 0x19401f85650be2 0x20d43f387850eee 0x17ec2fe80c90db6 0xc4c29a804d0092)) (q (w 0x3606083650096 0x135c36782db0589 0x173406980bd09fa 0x1ddc3c280c9001a) (w 0x17ec2b2804d0be2 0x14d403280490bfa 0xd9402583130562 0xd9402580c30182))))) (q (q (q (q (w 0x121401a400d8182 0x2f6063805680df 0x2f401882f919d9 0xcc00683730066) (w 0xa944d4400d80ca 0x2f602480210002 0x2aa060c0951a35 0x2ae5b18b3f1e3e)) (q (w 0x30e0568bcb015d 0x22c06180ab0949 0x22c04a80c10952 0x19401985f1001a) (w 0xfc03280331442 0xfe25d8034801b 0x26a006c0bf0019 0xd2007c011001e))) (q (q (w 0xfdc0564011948e 0x24604885e680cb 0x1b2037c06f1c49 0x1ea04ac0b30162) (w 0x242004c00903ea 0x2203dc5710cc2 0x396c05780ad027a 0xb5a004c07b011a)) (q (w 0x179a03dc5770152 0x179a047c08f0aee 0x27c405440918262 0x102204dc099011e) (w 0xaf426e40ab8a0e 0x24c03040ad8d42 0x1540cd812e8127 0x5a402d40b1813e)))) (q (q (q (w 0x21dc08182808167 0x33b40598ce8817f 0x15a059c057014a 0x2cc5ad830919da) (w 0x30605281688167 0x136c245848908a5 0x5fc3ae87a30e4e 0x2ba061c5810afe)) (q (w 0x168a062c4ad1946 0x71a063c5ab033a 0x2bc04bc09b012e 0x330c4fb408d811a) (w 0x151422284da8137 0x3262d580fc815f 0x128c2848217199d 0x6e1d0801b06ea))) (q (q (w 0xca059c0b30039 0x2b2c2e8403f807e 0x34e05c8056819f 0x25e04c8bad012d) (w 0x26dc2e882050979 0xee059803a8133 0x99206ac44f0bcd 0x17a40f38697046e)) (q (w 0x113c4f480fc81af 0x17a42f380d70b52 0x17c412485710c9a 0x35606a869481b7) (w 0x38e32a86fb03ad 0x236051860f0119 0x8a072c60b0575 0x2e0c179883302ca)))))) (q (q (q (q (q (w 0x39e059861a8047 0x20fa01ec0b30079 0x2cc02f40e98166 0x1ce059807280bf) (w 0x7a014c0b30051 0x2cc016401f8166 0x51c19f855e805b 0x113c064405d80ba)) (q (w 0x15c46a385e701aa 0x4a426d40b38c9a 0x35619782d08193 0x3ae04e80a300a5) (w 0x19206bc64d01ad 0x1f9c35c85cf09fa 0x11c02f4065943e 0x26ec56f81e081db))) (q (q (w 0x3be31385f50a2a 0x154443b8061103d 0x396072836c81e7 0x24e21c80930959) (w 0x37b40528a95103d 0x1d605d807481eb 0x15c402880a30011 0x133c04840098116)) (q (w 0x182028c64d0ae2 0xab478c80a703de 0x15c400485e9011e 0x6843768c388013) (w 0x330c063800b00c2 0x15c42f385e9011e 0x30e400540618c9a 0x12b46b189b50712)))) (q (q (q (w 0x2eb430880a7013a 0x2e326808b00c2 0x13f40458cd31111 0x23e26780e280c3) (w 0x28da048c08b139d 0x29e0e980a30162 0x24a058c19d0555 0x1a6431281490146)) (q (w 0x74c04f84730762 0x16ac26780830492 0x1292049c0b104c6 0xc02058c42f085a) (w 0xb5423a81550486 0x2c602a80a50162 0xdc40508153001d 0x3424156820d0506))) (q (q (w 0xbb40028a1b066a 0x6140548080801f 0x28c1d680530b96 0x22c6c184ab013a) (w 0xd0c5a7409d814a 0x16a405d802b0143 0x48c2f880b28057 0x15e403d40a98d72)) (q (w 0x31e04586a680f7 0x38e05d80550d4d 0x204075808b0189 0x3160ab87448103) (w 0x9ea051c0a3056d 0x35617680d5055a 0x35c416b82ad017d 0x236045808d012e))))) (q (q (q (q (w 0x31c05f82ad00f5 0x14203dc08b05da 0x26c51240518106 0x74a041c571062e) (w 0x200204dc1430146 0x132051c17b0926 0x29c02d404d808e 0x2fe243803a814f)) (q (w 0xd405f80f30091 0x8405380470116 0x29e00e804706ca 0x2b8c72184b714a1) (w 0x29fc03588350efa 0x13c0c9803500ee 0xdcc1b2802100f2 0x1ae02380a7008a))) (q (q (w 0xcbc6fb80c501a9 0x1aa053ce8105da 0x144c04c409b8136 0x34000812300e6) (w 0x1fa401085630092 0x13401d8827063a 0x302c5718835008e 0x26c027807b0092)) (q (w 0xd9401080a7008a 0xfc023806b06b6 0x534650403f808e 0x374044845b1056) (w 0x18243058ba30dae 0x392035c03b009a 0x287c3e58ca900ba 0x182403588331072)))) (q (q (q (w 0x17601d804d0c16 0x280405680a3069d 0x1f4c3ba8ba30dae 0x2f1c41388211066) (w 0x14d42818563171a 0xec02686450c86 0x1ac268805c80d7 0x14d428186430c8a)) (q (w 0x1ae023803b06e6 0x2bc50583dd00b9 0x15bc2c681790926 0x1e1413d83390846) (w 0xb6c17187d315c6 0x182c30488351066 0x1ac0a486d30f42 0xdcc29a85030ac6))) (q (q (w 0x176023803b009a 0x28443ba80ad148d 0x283441388210e8e 0x33b401a82db090a) (w 0x842b1805d0062 0xdcc1b285350a06 0x1e4023803b009e 0xfe00e803f0cea)) (q (w 0x17600e8e8100ad 0x13f46c1403f807e 0x21c04580771c62 0xec023837306ca) (w 0x287c195849a80d7 0x1e543c983f10fa6 0x32b475281510552 0x1e24065806b0062))))))))) (q (q (q (q (q (q (q (w 0x158c00e8079009e 0xd9418982df0042 0xec01f804b06e6 0x2f2035c047009a) (w 0x2740408037012e 0xd402b8047014a 0x74023836500d6 0x207c17b802880e7)) (q (w 0x76a014c0a519da 0xa4676862505b6 0xd9401a850300ae 0xa603c80470076) (w 0x350402187710045 0x45c18833143e 0x158c0148049001a 0xac401f804b0042))) (q (q (w 0xd94039854100d6 0x11c01d804d006a 0x3d402b4001803a 0xb2011c0790002) (w 0x5f40bd8a630006 0x1c43a38ac10f8a 0x140c01a8485001a 0xe01d8047000a)) (q (w 0x8c00181c100ad 0x1242b58079009e 0x11c0008021002a 0x18f40364023803a) (w 0xff41c580df01c2 0xb42428a63093a 0x5c1b9803500ee 0xf5c41087750ad6)))) (q (q (q (w 0x140c35c88290fd6 0x3400280210092 0x1340238001002a 0x29a402740298076) (w 0xdc1ea81990962 0xff413782710062 0x1bc26284c107f2 0x11401a8077005a)) (q (w 0x12c2b586750052 0x20843ba882715c6 0x1fac1eb882b0f96 0x140c01186b91052) (w 0x3400280210092 0x1340238001002a 0x16a000c01d0076 0x192011c00100ea))) (q (q (w 0x13a433882990826 0x1a6441982db0c4a 0x1dc0588a7f0906 0x1141b98323006a) (w 0x3a0404982630b56 0x12402a84cf06ca 0xec0008051001a 0x140c0374029808e)) (q (w 0x14400680690052 0x4740802300e2 0x22014c0470076 0x42f8800d0c9a) (w 0xb6c6764009808e 0xc8c00480770906 0x114740837306ca 0x11c01d80290046))))) (q (q (q (q (w 0x19342888dd88013 0x1af409185f105b6 0x220c4198a1f178e 0x3c400485030a6a) (w 0x29400083650052 0x8c0228e8106e6 0x13a004c0470076 0x5404780690006)) (q (w 0x474080230012 0xc4c0084003808e 0x11c1b2804b06e6 0xbd4506800a8013) (w 0xb7c0048833143e 0x664025800106e6 0x26023803b0006 0x120c2f880b30019))) (q (q (w 0x33b403182db00ee 0x66401e800901c6 0x11c00183650002 0x36c71940098076) (w 0xd94025800100b2 0xdcc001803d0012 0x1a9a005c0470076 0x1f4c03040118176)) (q (w 0x11453b8e41106a 0xd403b80490022 0x404580db011a 0xf400483650096) (w 0x11c01d800b0006 0x209c6b680488023 0x5e427480a90106 0x46f080a10056)))) (q (q (q (w 0x140c0058003007a 0x8e023803b0022 0x15c405985a901ad 0x11472085f1001a) (w 0x4428185350046 0x12c000803d0016 0x11c00483650006 0x10f46f040018076)) (q (w 0x2e3441387d30076 0x540068049000a 0x15c01d80470002 0x1c467982f48003) (w 0x11c01d806906e6 0x6000801c8007 0x4076400980ce 0x128c04282768017))) (q (q (w 0x298c20d837f1c4a 0x5ec01a802d090a 0x1dd403c804f02fa 0x1fc42b188211536) (w 0xa1401080d90bfe 0x13400580050a06 0x3600480470076 0x4605c84c50061)) (q (w 0x1c200ac0d300b5 0x13140378031001e 0xd42ff80050a06 0x2401d80470002) (w 0x540058563001f 0x2e0238021001a 0xd402d8011001d 0x5841e3400f808e)))))) (q (q (q (q (q (w 0x1e0c50081350582 0x33643e98ae30ff6 0xe441388291042 0x299c16f8311172e) (w 0x12c010837300e2 0x17fc00680450016 0x24026805f000a 0x4600080470076)) (q (w 0x1c9c1bf827101a1 0x154c0bd806f1536 0x130403b80d90a06 0x158c2ff800d008a) (w 0x1401a84850042 0xec004804d00be 0x940278001008e 0x138200ac0470932))) (q (q (w 0xec283847f0192 0x189c06680ee8047 0x4d403680230802 0x89c3ba87710f6a) (w 0x1c57187fb0fd6 0x209c414882108a6 0x9c413783a1074e 0x141c0558a9b0d72)) (q (w 0x4415880150066 0x17c2ff8563000a 0x114005804b0042 0x11c01d8009001a) (w 0x1624003c001009a 0x242ff803a8017 0x460488006801b 0x2f1c4108635005d)))) (q (q (q (w 0x17fc3f885030292 0xec02684850a82 0x11c1b280350012 0x74023801106e6) (w 0x46008801c802b 0x14d42b88a7b062d 0x86003804706ca 0x20cc010807f0065)) (q (w 0xd942ff8535178e 0x2401d804d002a 0x302008c011008e 0xc407c80e9086e) (w 0xd401684c507ee 0x20843ba865f0ae2 0x400880050fe2 0xec0048047000e))) (q (q (w 0x122008c05b003a 0x2af200ac011008e 0xec01a836503ee 0x760238009002a) (w 0xec3f88005800a 0x378402b40218012 0x209c3e98d9d02f2 0x8600a803b0042)) (q (w 0x1f400d817d009d 0x58c1b9807104ea 0x1c0268005008e 0xea4011401b803a) (w 0x9c404a834f042e 0x6c00b8045004e 0x18ac0558163006a 0x1dd43de847f0c5a))))) (q (q (q (q (w 0x2aa465a80371042 0x48c41387d31b3a 0x1a42838a9b0742 0x13400580210066) (w 0x4400e8047000a 0x54004800d0076 0xeb4119826a8017 0x6a43dc8077013e)) (q (w 0x1f419d829501ea 0xec0028035090a 0x740238007001a 0x11c00e8069001e) (w 0x1f4001400f8022 0x3c0258cd1009e 0xd4242800b06e6 0x11c00e80070022))) (q (q (w 0x1400680090076 0xb9419488888007 0x1fdc5bd87d30fce 0x2c56b82530ff2) (w 0x9bc02e804b0562 0x143400b804504e2 0x2400a804d0a16 0x11c002803b001a)) (q (w 0x14a007c01d0022 0x74416d83e3147e 0x2dc0ec8041003e 0x2d40bb85a1117a) (w 0x13c2d8819d0306 0xc540098575001e 0x17400580e709fa 0x400880470006)))) (q (q (q (w 0x85a000c007000a 0xd34061817f0eb6 0x1dd46ce852d019a 0x20a441087d30ff6) (w 0x9bc0008123104e 0xf6401a800b00d2 0x12c00b80450932 0x34002800300ba)) (q (w 0xec00a8009009a 0x600e80470022 0x142c0b0852d0031 0x2b0410187f90a1a) (w 0x406787471c4a 0x1a4001805d0096 0x2401a84850016 0x34002803b002a))) (q (q (w 0x2aa000c011008e 0x1c7c20f80350036 0x20843ba80691536 0x1fec55c89f5044a) (w 0x1fac41387d31b3a 0xcc28381231052 0xec002800b0002 0x240238015001a)) (q (w 0x9c3b740038022 0xac400b8201008a 0x2ae44fa81610006 0x1f4c3fd87eb1b3a) (w 0x2a6c41388291042 0x401985070246 0xd4242800b00d2 0x4400e8047009a))))))) (q (w 0x1401d80150012 0xb6 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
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
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475975 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1060 6),(R Z1875 u5 5),(R u50 Z2765 50)⟩,⟨⟨(R u1 Z376 1),Z3953,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R u57 Z2072 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u6 Z642 6),Z4063,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u90 Z1519 90),(R u48 Z2331 48),Z3305⟩,⟨⟨Z872,Z4154,Z872,Z872⟩,(R u1 Z1649 1),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3579⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3873,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1105,(R u6 Z1923 6),(R Z2804 u114 114)⟩,⟨⟨(R u90 Z459 90),Z3976,(R u90 Z459 90),(R u90 Z459 90)⟩,Z1382,Z2152,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z694 7),Z4081,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1546,Z2372,Z3333⟩,⟨Z931,(R u50 Z1701 50),(R Z2644 u123 123),Z3633⟩⟩,⟨⟨⟨Z190,Z3905,Z190,Z190⟩,(R u71 Z1152 71),(R u7 Z1967 7),Z2821⟩,⟨⟨(R Z522 u107 107),Z4003,(R Z522 u107 107),(R Z522 u107 107)⟩,(R Z1450 u61 61),(R u48 (R u44 Z2228 44) 48),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4101,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1571,Z2394,Z3386⟩,⟨(R Z977 u52 52),Z1754,(R Z2697 u114 114),Z3733⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3931,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1204,(R u71 Z2004 71),Z2844⟩,⟨⟨Z599,Z4029,Z599,Z599⟩,Z1490,(R Z2301 u61 61),Z3246⟩,⟨⟨(R u1 Z798 1),Z4121,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1610 u64 64),Z2488,Z3508⟩,⟨(R Z1025 u5 5),Z1828,Z2739,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3840,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1073 6),Z1884,(R u50 Z2770 50)⟩,⟨⟨Z391,Z3958,Z391,Z391⟩,(R Z1345 u59 59),(R u57 Z2081 57),Z2890⟩,⟨⟨(R u70 Z661 70),(R Z4067 u107 107),(R u70 Z661 70),(R u70 Z661 70)⟩,(R u90 Z1525 90),Z2336,(R Z3315 u112 112)⟩,⟨⟨(R Z894 u114 114),Z4158,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u65 Z1670 65),Z2594,Z3602⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3877,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1118 7),(R u70 Z1940 70),Z2808⟩,⟨⟨Z469,Z3980,Z469,Z469⟩,Z1392,(R (R Z2166 u108 108) u122 122),Z3052⟩,⟨⟨(R u7 Z701 7),Z4087,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1553,(R Z2378 u112 112),Z3351⟩,⟨Z939,Z1715,Z2679,Z3645⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3912,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1158,(R u7 Z1976 7),Z2830⟩,⟨⟨Z548,Z4013,Z548,Z548⟩,(R Z1454 u61 61),(R u48 (R u44 Z2234 44) 48),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u48 Z749 48),Z4107,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1576,Z2422,Z3425⟩,⟨Z990,Z1769,Z2704,Z3756⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3935,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1213,(R u48 Z2025 48),Z2849⟩,⟨⟨Z612,Z4034,Z612,Z612⟩,(R Z1502 u26 26),Z2306,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z814,(R Z4127 u107 107),Z814,Z814⟩,Z1617,(R u57 (R u50 Z2497 50) 57),Z3515⟩,⟨Z1032,Z1838,(R Z2748 u125 125),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1091 70),Z1895,Z2783⟩,⟨⟨(R u65 Z405 65),Z3967,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1365,(R u121 Z2100 121),Z2902⟩,⟨⟨(R u70 Z670 70),Z4073,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1535,(R u48 Z2343 48),Z3319⟩,⟨⟨Z905,Z4162,Z905,Z905⟩,(R u65 Z1679 65),(R Z2617 u52 52),Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1127 7),(R u70 Z1947 70),Z2812⟩,⟨⟨Z490,Z3987,Z490,Z490⟩,Z1428,(R u44 Z2172 44),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R u71 Z714 71),Z4091,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1562,(R u48 Z2383 48),Z3373⟩,⟨Z949,Z1730,Z2683,Z3665⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3917,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1178,(R u71 Z1991 71),Z2835⟩,⟨⟨(R (R Z577 u92 92) u108 108),Z4019,(R (R Z577 u92 92) u108 108),(R (R Z577 u92 92) u108 108)⟩,(R (R Z1476 u89 89) u125 125),(R u48 (R u44 Z2241 44) 48),Z3211⟩,⟨⟨(R u48 Z758 48),Z4111,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1582,(R (R Z2431 u107 107) u112 112),Z3443⟩,⟨Z1000,(R Z1794 u107 107),(R Z2722 u61 61),Z3776⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3939,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1232 57),Z2043,Z2855⟩,⟨⟨Z619,(R Z4038 u107 107),Z619,Z619⟩,Z1510,Z2317,Z3291⟩,⟨⟨(R u65 Z830 65),(R Z4131 u107 107),(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1634 u92 92),(R u121 Z2525 121),Z3524⟩,⟨Z1039,(R Z1849 u108 108),Z2753,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3863,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1099 70),Z1905,Z2794⟩,⟨⟨Z428,Z3972,Z428,Z428⟩,(R (R Z1373 u92 92) u123 123),Z2117,Z2908⟩,⟨⟨(R u70 Z677 70),Z4077,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1541,Z2361,Z3325⟩,⟨⟨Z925,Z4166,Z925,Z925⟩,(R u65 Z1685 65),Z2633,Z3619⟩⟩,⟨⟨⟨Z163,Z3885,Z163,Z163⟩,(R u71 Z1142 71),Z1952,Z2817⟩,⟨⟨Z501,Z3994,Z501,Z501⟩,Z1436,(R Z2196 u59 59),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z723 71),Z4097,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1566,(R u48 Z2388 48),Z3380⟩,⟨Z953,(R Z1745 u114 114),Z2693,Z3690⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3921,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1193,(R u71 Z1999 71),Z2839⟩,⟨⟨Z584,Z4023,Z584,Z584⟩,(R (R Z1480 u89 89) u125 125),Z2294,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z789 u112 112),Z4117,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1586,(R u48 (R u44 Z2442 44) 48),Z3481⟩,⟨Z1004,Z1799,Z2730,Z3784⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3946,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u90 Z1312 90),(R Z2062 u112 112),Z2863⟩,⟨⟨(R Z628 u69 69),Z4044,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u90 Z1514 90),(R Z2327 u125 125),Z3297⟩,⟨⟨Z845,Z4137,Z845,Z845⟩,(R Z1639 u92 92),(R u121 Z2532 121),Z3572⟩,⟨Z1048,Z1860,(R u50 Z2758 50),Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1063 6),Z1880,(R u50 Z2766 50)⟩,⟨⟨(R u1 Z379 1),Z3954,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R (R u90 Z1321 90) u92 92) u122 122),(R u57 Z2074 57),Z2886⟩,⟨⟨(R u6 Z647 6),Z4064,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u90 Z1520 90),(R u48 Z2332 48),Z3308⟩,⟨⟨(R u90 Z873 90),Z4155,(R u90 Z873 90),(R u90 Z873 90)⟩,(R u1 Z1653 1),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3589⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3874,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1110,(R u6 Z1925 6),(R Z2805 u114 114)⟩,⟨⟨Z460,Z3977,Z460,Z460⟩,Z1383,Z2161,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z695 7),Z4084,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1547,Z2374,Z3335⟩,⟨Z933,(R u50 Z1705 50),(R Z2645 u123 123),Z3639⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3906,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1153 71),(R u7 Z1968 7),Z2823⟩,⟨⟨(R Z525 u107 107),Z4007,(R Z525 u107 107),(R Z525 u107 107)⟩,(R Z1451 u61 61),(R u48 (R u44 Z2229 44) 48),Z3199⟩,⟨⟨(R u71 Z732 71),Z4102,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1572,Z2395,Z3388⟩,⟨Z978,Z1760,(R Z2699 u114 114),Z3735⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3932,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1207,Z2005,Z2845⟩,⟨⟨(R Z601 u5 5),Z4030,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1491,(R Z2302 u61 61),Z3247⟩,⟨⟨(R u1 Z800 1),Z4122,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1611 u64 64),(R u57 (R u50 Z2490 50) 57),Z3509⟩,⟨(R Z1027 u5 5),Z1829,Z2742,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3841,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1074 6),Z1886,(R u50 Z2771 50)⟩,⟨⟨(R u65 Z396 65),(R Z3959 u107 107),(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1346 u59 59),(R u57 Z2083 57),Z2892⟩,⟨⟨(R u70 Z664 70),Z4068,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u90 Z1526 90),Z2337,(R Z3316 u112 112)⟩,⟨⟨Z898,Z4159,Z898,Z898⟩,(R u65 Z1673 65),Z2607,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3878,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1120 7),(R u70 Z1941 70),Z2809⟩,⟨⟨Z474,Z3981,Z474,Z474⟩,Z1393,(R (R Z2167 u108 108) u122 122),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z704 7),Z4088,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1555,(R Z2379 u112 112),Z3352⟩,⟨Z942,Z1720,Z2680,Z3651⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3913,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1163,(R u7 Z1977 7),Z2832⟩,⟨⟨Z554,Z4015,Z554,Z554⟩,Z1456,(R u48 (R u44 Z2235 44) 48),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z751,Z4108,Z751,Z751⟩,Z1578,Z2424,Z3427⟩,⟨Z993,Z1773,Z2706,Z3762⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3936,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1214,(R u48 Z2028 48),Z2850⟩,⟨⟨Z613,Z4035,Z613,Z613⟩,(R Z1506 u26 26),Z2307,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u65 Z821 65),(R Z4128 u107 107),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1621,(R u57 Z2499 57),Z3517⟩,⟨Z1034,Z1841,(R Z2750 u125 125),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3860,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1093 70),(R Z1900 u69 69),Z2787⟩,⟨⟨(R u65 Z412 65),Z3968,(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),(R u121 Z2107 121),Z2903⟩,⟨⟨(R u70 Z673 70),Z4074,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1538,(R u48 Z2345 48),Z3320⟩,⟨⟨Z907,Z4163,Z907,Z907⟩,(R u65 Z1681 65),(R (R Z2618 u52 52) u59 59),Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3882,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1129 7),(R u70 Z1949 70),Z2813⟩,⟨⟨Z493,Z3989,Z493,Z493⟩,Z1429,(R u44 Z2175 44),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R u71 Z717 71),(R Z4092 u107 107),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1563,(R u48 Z2384 48),Z3375⟩,⟨Z950,(R Z1742 u114 114),Z2690,Z3668⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3918,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1181,(R u71 Z1993 71),Z2836⟩,⟨⟨(R (R Z578 u92 92) u108 108),Z4020,(R (R Z578 u92 92) u108 108),(R (R Z578 u92 92) u108 108)⟩,(R (R Z1477 u89 89) u125 125),(R u48 (R u44 Z2242 44) 48),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z771,Z4112,Z771,Z771⟩,Z1583,(R (R Z2433 u107 107) u112 112),Z3454⟩,⟨(R Z1001 u92 92),(R Z1796 u107 107),(R Z2725 u61 61),Z3778⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3942,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1234 57),Z2049,Z2857⟩,⟨⟨Z622,Z4039,Z622,Z622⟩,Z1511,(R Z2323 u125 125),Z3292⟩,⟨⟨(R u65 Z834 65),Z4134,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1635 u92 92),(R u121 Z2528 121),Z3550⟩,⟨Z1041,(R Z1850 u108 108),(R u50 Z2754 50),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3864,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1100 70),(R u6 Z1912 6),(R Z2800 u114 114)⟩,⟨⟨(R u90 Z450 90),Z3973,(R u90 Z450 90),(R u90 Z450 90)⟩,(R (R Z1374 u89 89) u123 123),(R u44 Z2128 44),Z2909⟩,⟨⟨(R u70 Z679 70),Z4078,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1543,Z2362,Z3327⟩,⟨⟨Z926,Z4167,Z926,Z926⟩,Z1687,(R Z2641 u123 123),Z3620⟩⟩,⟨⟨⟨Z187,Z3886,Z187,Z187⟩,(R u71 Z1144 71),Z1958,Z2818⟩,⟨⟨Z503,(R Z3995 u107 107),Z503,Z503⟩,Z1439,(R u48 (R u44 Z2224 44) 48),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4098,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1567,(R u48 Z2390 48),Z3382⟩,⟨Z963,Z1746,(R Z2694 u114 114),Z3710⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3927,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1194,(R u71 Z2000 71),Z2840⟩,⟨⟨Z590,Z4026,Z590,Z590⟩,Z1481,(R Z2297 u61 61),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z790 u112 112),Z4118,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1587,(R u48 Z2444 48),Z3491⟩,⟨Z1013,Z1800,Z2733,Z3786⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3950,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R (R u90 (R Z1317 u89 89) 90) u92 92) u122 122),Z2064,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z633,Z4045,Z633,Z633⟩,Z1516,(R Z2328 u125 125),Z3299⟩,⟨⟨(R u50 Z849 50),Z4138,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1640,(R Z2537 u114 114),Z3574⟩,⟨(R Z1051 u69 69),Z1866,(R u50 Z2759 50),Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3837,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1065 6),Z1881,Z2767⟩,⟨⟨(R u1 Z385 1),Z3955,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1322,(R u57 Z2076 57),Z2887⟩,⟨⟨(R u6 Z653 6),Z4065,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1522,(R u48 Z2333 48),(R Z3313 u112 112)⟩,⟨⟨(R u90 Z876 90),Z4156,(R u90 Z876 90),(R u90 Z876 90)⟩,(R u1 Z1655 1),(R (R u50 Z2566 50) u58 58),Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1113 7),(R u70 Z1935 70),Z2806⟩,⟨⟨(R u90 Z463 90),Z3978,(R u90 Z463 90),(R u90 Z463 90)⟩,Z1384,(R (R Z2164 u108 108) u122 122),(R u121 Z2942 121)⟩,⟨⟨(R u7 Z697 7),Z4085,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1549,(R Z2376 u112 112),Z3339⟩,⟨Z935,(R u50 Z1707 50),(R Z2646 u123 123),Z3641⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3910,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1155 71),(R u7 Z1971 7),Z2824⟩,⟨⟨(R Z526 u107 107),Z4009,(R Z526 u107 107),(R Z526 u107 107)⟩,(R Z1452 u61 61),(R u48 (R u44 Z2230 44) 48),Z3200⟩,⟨⟨Z739,(R Z4103 u107 107),Z739,Z739⟩,Z1573,Z2396,Z3390⟩,⟨Z980,Z1763,Z2700,Z3737⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3933,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1210,Z2011,Z2846⟩,⟨⟨(R Z602 u5 5),Z4031,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1496,Z2303,Z3257⟩,⟨⟨(R u1 Z804 1),(R Z4123 u107 107),(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1612 u64 64),(R u57 (R u50 Z2493 50) 57),Z3510⟩,⟨(R Z1028 u5 5),Z1832,Z2745,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1086 70),Z1889,Z2781⟩,⟨⟨(R u65 Z399 65),(R Z3960 u107 107),(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1347 u59 59),(R u121 Z2096 121),Z2896⟩,⟨⟨(R u70 Z667 70),Z4071,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1531,Z2339,Z3317⟩,⟨⟨Z902,Z4160,Z902,Z902⟩,(R u65 Z1675 65),(R (R Z2615 u52 52) u59 59),Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3879,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1122 7),(R u70 Z1944 70),Z2810⟩,⟨⟨Z484,Z3985,Z484,Z484⟩,Z1394,(R Z2168 u122 122),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u7 Z706 7),Z4089,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1560,(R Z2381 u112 112),Z3353⟩,⟨Z945,Z1721,Z2681,Z3661⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3914,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1168,(R u7 Z1978 7),Z2833⟩,⟨⟨(R Z575 u108 108),Z4017,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1457,(R u48 (R u44 Z2236 44) 48),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u48 Z752 48),Z4109,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1579,(R (R Z2429 u107 107) u112 112),Z3434⟩,⟨(R Z998 u92 92),Z1775,Z2710,Z3763⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3937,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1229 57),Z2034,Z2853⟩,⟨⟨Z616,Z4036,Z616,Z616⟩,(R u90 Z1508 90),Z2311,(R Z3262 u123 123)⟩,⟨⟨(R u65 Z824 65),(R Z4129 u107 107),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1623,(R u57 Z2502 57),Z3519⟩,⟨Z1035,Z1844,(R Z2751 u125 125),Z3809⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3861,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1095 70),(R Z1901 u69 69),Z2788⟩,⟨⟨(R Z417 u89 89),Z3970,(R Z417 u89 89),(R Z417 u89 89)⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),(R u121 Z2109 121),Z2906⟩,⟨⟨(R u70 Z674 70),Z4075,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1539,Z2348,Z3321⟩,⟨⟨Z913,Z4164,Z913,Z913⟩,(R u65 Z1682 65),Z2624,Z3616⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,(R u7 Z1130 7),(R u70 Z1950 70),Z2814⟩,⟨⟨Z495,Z3991,Z495,Z495⟩,Z1430,Z2181,(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨(R u71 Z720 71),Z4093,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1564,(R u48 Z2385 48),Z3376⟩,⟨Z951,(R Z1743 u114 114),Z2691,Z3670⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3919 u107 107),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1184,(R u71 Z1994 71),Z2837⟩,⟨⟨(R (R Z579 u92 92) u108 108),Z4021,(R (R Z579 u92 92) u108 108),(R (R Z579 u92 92) u108 108)⟩,(R Z1478 u125 125),Z2276,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z777,(R Z4113 u107 107),Z777,Z777⟩,Z1584,(R u48 (R u44 Z2436 44) 48),Z3456⟩,⟨(R Z1002 u92 92),(R Z1797 u107 107),(R Z2726 u61 61),Z3780⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3943,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1235 57),(R Z2059 u112 112),Z2859⟩,⟨⟨Z625,Z4042,Z625,Z625⟩,(R u90 Z1512 90),(R Z2325 u125 125),Z3294⟩,⟨⟨(R u65 Z837 65),Z4135,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1636 u92 92),(R u121 Z2529 121),Z3555⟩,⟨Z1043,(R Z1851 u108 108),Z2755,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3866,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1102 70),(R u6 Z1915 6),(R Z2801 u114 114)⟩,⟨⟨Z451,Z3974,Z451,Z451⟩,Z1380,(R Z2142 u58 58),Z2910⟩,⟨⟨Z682,Z4079,Z682,Z682⟩,Z1544,Z2363,Z3328⟩,⟨Z928,Z1693,(R Z2642 u123 123),Z3625⟩⟩,⟨⟨⟨Z188,Z3902,Z188,Z188⟩,(R u71 Z1148 71),(R u7 Z1962 7),Z2819⟩,⟨⟨Z506,(R Z3996 u107 107),Z506,Z506⟩,Z1440,(R u44 Z2225 44),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4099,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1569,(R u48 Z2392 48),Z3384⟩,⟨(R Z973 u52 52),Z1747,(R Z2695 u114 114),Z3719⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3928,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1200,(R u71 Z2002 71),Z2841⟩,⟨⟨Z593,Z4027,Z593,Z593⟩,Z1483,(R Z2299 u61 61),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z792,Z4119,Z792,Z792⟩,Z1598,(R u48 (R u44 Z2446 44) 48),Z3495⟩,⟨Z1019,(R u44 Z1801 44),Z2736,Z3787⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3951,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R (R u90 (R Z1318 u89 89) 90) u92 92) u122 122),(R u57 Z2067 57),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u6 Z638 6),Z4046,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1517,Z2329,Z3301⟩,⟨⟨(R u50 Z858 50),Z4139,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u1 Z1644 1),(R u50 Z2551 50),Z3575⟩,⟨(R Z1053 u69 69),Z1869,(R u50 Z2760 50),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3839,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1069 6),Z1883,Z2768⟩,⟨⟨(R u1 Z386 1),Z3956,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1344 u59 59),(R u57 Z2080 57),Z2889⟩,⟨⟨Z656,Z4066,Z656,Z656⟩,Z1523,Z2335,(R Z3314 u112 112)⟩,⟨⟨(R u90 Z882 90),Z4157,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1661,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3876,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1116 7),(R u70 Z1938 70),Z2807⟩,⟨⟨(R u90 Z466 90),Z3979,(R u90 Z466 90),(R u90 Z466 90)⟩,Z1385,(R Z2165 u108 108),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u7 Z700 7),Z4086,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1550,(R Z2377 u112 112),Z3341⟩,⟨Z937,(R u50 Z1710 50),Z2678,Z3644⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3911,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1156 71),(R u7 Z1974 7),Z2829⟩,⟨⟨Z527,Z4011,Z527,Z527⟩,(R Z1453 u61 61),(R u44 Z2232 44),Z3204⟩,⟨⟨(R u48 Z746 48),Z4104,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1575,Z2398,Z3401⟩,⟨Z981,Z1768,Z2703,Z3739⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3934,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1212,(R u48 Z2019 48),Z2847⟩,⟨⟨Z610,Z4033,Z610,Z610⟩,Z1497,Z2304,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u1 Z806 1),(R Z4126 u107 107),(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1613 u64 64),(R u57 (R u50 Z2496 50) 57),Z3512⟩,⟨Z1031,Z1837,(R Z2747 u125 125),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1089 70),Z1892,Z2782⟩,⟨⟨(R u65 Z403 65),Z3961,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1348 u59 59),(R u121 Z2098 121),Z2898⟩,⟨⟨(R u70 Z668 70),Z4072,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1534,(R u48 Z2341 48),Z3318⟩,⟨⟨Z903,Z4161,Z903,Z903⟩,(R u65 Z1676 65),(R (R Z2616 u52 52) u59 59),Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3880,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1124 7),(R u70 Z1946 70),Z2811⟩,⟨⟨Z486,Z3986,Z486,Z486⟩,Z1395,(R (R Z2169 u108 108) u122 122),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z709,Z4090,Z709,Z709⟩,Z1561,Z2382,Z3372⟩,⟨Z947,Z1724,Z2682,Z3663⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3916,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1172,(R u71 Z1988 71),Z2834⟩,⟨⟨(R (R Z576 u92 92) u108 108),Z4018,(R (R Z576 u92 92) u108 108),(R (R Z576 u92 92) u108 108)⟩,Z1468,(R u48 (R u44 Z2240 44) 48),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u48 Z755 48),Z4110,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1581,(R (R Z2430 u107 107) u112 112),Z3441⟩,⟨(R Z999 u92 92),Z1778,(R Z2721 u61 61),Z3775⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3938,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1231 57),Z2040,Z2854⟩,⟨⟨Z618,Z4037,Z618,Z618⟩,Z1509,Z2315,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u65 Z828 65),(R Z4130 u107 107),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1629,(R u57 Z2503 57),Z3521⟩,⟨Z1037,(R Z1847 u108 108),(R Z2752 u125 125),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3862,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1097 70),(R Z1904 u69 69),Z2793⟩,⟨⟨Z421,Z3971,Z421,Z421⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),(R Z2112 u107 107),Z2907⟩,⟨⟨(R u70 Z676 70),Z4076,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1540,Z2360,Z3323⟩,⟨⟨Z916,Z4165,Z916,Z916⟩,(R u65 Z1684 65),Z2627,Z3617⟩⟩,⟨⟨⟨Z161,Z3884,Z161,Z161⟩,(R u71 Z1139 71),(R u70 Z1951 70),Z2815⟩,⟨⟨Z496,Z3993,Z496,Z496⟩,Z1433,Z2185,Z3158⟩,⟨⟨(R u71 Z721 71),Z4096,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1565,(R u48 Z2386 48),Z3378⟩,⟨Z952,(R Z1744 u114 114),Z2692,Z3689⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3920 u107 107),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1186,(R u71 Z1997 71),Z2838⟩,⟨⟨Z580,(R Z4022 u107 107),Z580,Z580⟩,(R (R Z1479 u89 89) u125 125),Z2285,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z787 u112 112),Z4114,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1585,(R u48 Z2437 48),Z3467⟩,⟨(R Z1003 u92 92),(R Z1798 u107 107),Z2729,Z3783⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3944,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1237 u26 26),(R Z2061 u112 112),Z2862⟩,⟨⟨(R Z627 u69 69),Z4043,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u90 Z1513 90),(R Z2326 u125 125),Z3295⟩,⟨⟨(R Z840 u89 89),Z4136,(R Z840 u89 89),(R Z840 u89 89)⟩,Z1637,(R u121 Z2531 121),Z3559⟩,⟨Z1045,Z1852,Z2757,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3868,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1103 70),(R u6 Z1918 6),(R Z2802 u114 114)⟩,⟨⟨(R u90 Z457 90),Z3975,(R u90 Z457 90),(R u90 Z457 90)⟩,Z1381,Z2150,(R u57 Z2927 57)⟩,⟨⟨Z686,(R Z4080 u107 107),Z686,Z686⟩,Z1545,Z2365,Z3331⟩,⟨Z929,(R u50 Z1696 50),Z2643,Z3632⟩⟩,⟨⟨⟨Z189,Z3904,Z189,Z189⟩,(R u71 Z1150 71),(R u7 Z1965 7),Z2820⟩,⟨⟨Z512,Z3997,Z512,Z512⟩,Z1445,(R u44 Z2226 44),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4100,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1570,Z2393,Z3385⟩,⟨(R Z976 u52 52),Z1752,(R Z2696 u114 114),Z3722⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3930,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1202,(R u71 Z2003 71),Z2843⟩,⟨⟨Z596,Z4028,Z596,Z596⟩,Z1485,(R Z2300 u61 61),Z3245⟩,⟨⟨(R u1 Z795 1),Z4120,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1609 u64 64),(R (R u48 Z2459 48) u64 64),Z3496⟩,⟨Z1022,(R u44 Z1804 44),Z2738,Z3789⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3952,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R (R u90 (R Z1319 u89 89) 90) u92 92) u122 122),(R u57 Z2070 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u6 Z641 6),Z4047,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u90 Z1518 90),(R u48 Z2330 48),Z3303⟩,⟨⟨(R Z866 u26 26),Z4153,(R Z866 u26 26),(R Z866 u26 26)⟩,(R u1 Z1647 1),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3577⟩,⟨Z1057,(R Z1874 u5 5),(R u50 Z2764 50),Z3832⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
