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
private def s2068104 : Store4 := (node (node (node (node (node (lf 286739) (lf 69823216705567) (lf 1135039063399416012) (lf 1187975)) (node (lf 47832446984211) (lf 1663051) (lf 16712007864) (lf 11274764328)) (node (lf 56628540153895) (lf 120960574849172) (lf 3195163) (lf 15704342614)) (node (lf 132504104607917) (lf 761937) (lf 3375473) (lf 132504104607917))) (node (node (lf 1237127) (lf 9445602264933595545760) (lf 61030076833871) (lf 14630838362)) (node (lf 1286173) (lf 14027432139) (lf 210015244632126) (lf 704566)) (node (lf 1400875) (lf 598041) (lf 3391803) (lf 131957099724906)) (node (lf 35737953558569) (lf 130857454854342) (lf 3449251) (lf 35737953558569))) (node (node (lf 918828892453732484) (lf 5167980613) (lf 140203773485263) (lf 442385)) (node (lf 4228112411) (lf 14966989007) (lf 141304358904001) (lf 16643981370)) (node (lf 11879686315) (lf 6241869909) (lf 3227975) (lf 11879686315)) (node (lf 136902151184537) (lf 1080992019110232232) (lf 3539327) (lf 136902151184537))) (node (node (lf 1187977) (lf 127007083520195) (lf 141303419363561) (lf 17046683665)) (node (lf 4362346521) (lf 5839167571) (lf 3416479) (lf 126457259802696)) (node (lf 12819243183) (lf 1135028616360984732) (lf 3539297) (lf 12819243183)) (node (lf 16980123837) (lf 62129722712109) (lf 14227767301) (lf 16980123837)))) (node (node (node (lf 1089541) (lf 139650795946142) (lf 1135039063399170220) (lf 442375)) (node (lf 720660063086346376) (lf 12175256455500821782594) (lf 208915598770236) (lf 11274993704)) (node (lf 126455515504774) (lf 12617996332616565440534) (lf 3424553) (lf 17046683734)) (node (lf 8855301943827497320592) (lf 811075) (lf 3482023) (lf 8855301943827497320592))) (node (node (lf 40134926082057) (lf 4765294659) (lf 69826438291535) (lf 15704580202)) (node (lf 85837127663781805736280084) (lf 14027432133) (lf 141304358887647) (lf 16107044918)) (node (lf 10994520702001000833058) (lf 50033349713947) (lf 3309885) (lf 136355548954736)) (node (lf 35737953443865) (lf 130857387475110) (lf 3375485) (lf 35737953443865))) (node (node (lf 9961593105864873607174) (lf 117111478853827) (lf 8855513644349823500462) (lf 13422362641)) (node (lf 12819112095) (lf 14966972615) (lf 141303956250817) (lf 116561118134336)) (node (lf 11879686309) (lf 68725718605909) (lf 3293515) (lf 11879686309)) (node (lf 1414164371881811994) (lf 13355938164705535475786) (lf 1187973) (lf 1414164371881811994))) (node (node (lf 1812111379) (lf 1646665) (lf 9445818464107210014928) (lf 105563317338136)) (node (lf 864779649745649808) (lf 6107619411) (lf 3383707) (lf 138551887888456)) (node (lf 12819226791) (lf 8523604059) (lf 3457381) (lf 12819226791)) (node (lf 16980091037) (lf 7584194637) (lf 15435874309) (lf 16980091037)))) (node (node (node (lf 1220741) (lf 11806208975238779568160) (lf 62129856929871) (lf 12885426183)) (node (lf 828750302635262088) (lf 129207314800843) (lf 141304224653533) (lf 131952670539816)) (node (lf 10920724719606218145828) (lf 712777) (lf 3244331) (lf 136354072559706)) (node (lf 1351829) (lf 195720318304324) (lf 3424627) (lf 1351829))) (node (node (lf 7379454313395251101828) (lf 5570617411) (lf 132507192090831) (lf 16644104312)) (node (lf 14832345243) (lf 15906611405) (lf 140754603065534) (lf 12885426234)) (node (lf 15704899755) (lf 12765570287405265141786) (lf 3440961) (lf 139654620758136)) (node (lf 12953526441) (lf 136904835915945) (lf 3473789) (lf 12953526441))) (node (node (lf 1433759) (lf 954875284410613892) (lf 1974385) (lf 1187926)) (node (lf 14966579355) (lf 1712209) (lf 3162371) (lf 128655746220096)) (node (lf 8707709976289488486564) (lf 139103053766869) (lf 3473751) (lf 8707709976289488486564)) (node (lf 35738222026797) (lf 130857723322570) (lf 11275378728) (lf 35738222026797))) (node (node (lf 46731190509587) (lf 128107132035269) (lf 9445818464106941382832) (lf 119856968712216)) (node (lf 2751766563) (lf 1744981) (lf 3260685) (lf 126458065109076)) (node (lf 62126769446959) (lf 69825364451415) (lf 3457383) (lf 62126769446959)) (node (lf 69823350956091) (lf 8389500973) (lf 16107217008) (lf 69823350956091)))) (node (node (node (lf 188423) (lf 141300197744825) (lf 62129856897071) (lf 14228185172)) (node (lf 50031738740763) (lf 5167996997) (lf 140754468700348) (lf 475190)) (node (lf 6789194545579406164104) (lf 696393) (lf 3424567) (lf 131956831289446)) (node (lf 1396146674501730326) (lf 1892455) (lf 3252619) (lf 1396146674501730326))) (node (node (lf 9887797121271134814212) (lf 111063963566275) (lf 140203907735727) (lf 17046757502)) (node (lf 14832345237) (lf 6375989319) (lf 141304359002353) (lf 14630469690)) (node (lf 3288703013) (lf 999920078253801626) (lf 3178821) (lf 3288703013)) (node (lf 16711622825) (lf 132506789159081) (lf 3383707) (lf 16711622825))) (node (node (lf 139273) (lf 56630687899719) (lf 13577312605488510795824) (lf 16107044881)) (node (lf 1318945) (lf 101553901283135817486237712) (lf 3227907) (lf 139650862661696)) (node (lf 4228243499) (lf 139103053717709) (lf 3318163) (lf 4228243499)) (node (lf 68723839311901) (lf 130857655943338) (lf 12885426181) (lf 68723839311901))) (node (node (lf 14295474325) (lf 8560226109437932765320) (lf 141303956185273) (lf 136349643374616)) (node (lf 94569275629700) (lf 121510330671253) (lf 3211535) (lf 138552693194836)) (node (lf 91880723694654925561987088) (lf 139652943691934) (lf 3441003) (lf 91880723694654925561987088)) (node (lf 34638576148527) (lf 139104127639757) (lf 16912523388) (lf 34638576148527))))) (node (node (node (node (lf 9518817198302440767492) (lf 140200686117039) (lf 1135039063399415980) (lf 10200743943)) (node (lf 47832447049751) (lf 58829979623499) (lf 140754200363192) (lf 105564391079976)) (node (lf 56628540137507) (lf 6376054855) (lf 3490077) (lf 16107044950)) (node (lf 132504104607913) (lf 1585318752055590944) (lf 3408241) (lf 132504104607913))) (node (node (lf 1368199) (lf 9445602264933595480224) (lf 61030076833839) (lf 15435874311)) (node (lf 4093878299) (lf 13758980293) (lf 210015244501054) (lf 14630469686)) (node (lf 58827831877675) (lf 991257) (lf 3440955) (lf 136355146301546)) (node (lf 35737953558553) (lf 130857454854310) (lf 3473785) (lf 35737953558553))) (node (node (lf 253969) (lf 5704851525) (lf 140203773485231) (lf 1187894)) (node (lf 6375858207) (lf 16040730831) (lf 141304224751857) (lf 16912449594)) (node (lf 11611234469) (lf 6241869901) (lf 3342663) (lf 11611234469)) (node (lf 136901614182553) (lf 1117020816129196200) (lf 1105925) (lf 136901614182553))) (node (node (lf 1319057) (lf 927851487757353094) (lf 132507192074417) (lf 92369177608216)) (node (lf 106113677910169) (lf 6107603027) (lf 3449251) (lf 128656283091016)) (node (lf 11745452199) (lf 1826911) (lf 3375461) (lf 11745452199)) (node (lf 139101174472877) (lf 8389501035) (lf 14228168788) (lf 139101174472877)))) (node (node (node (lf 303109) (lf 1581121) (lf 1957999) (lf 1105974)) (node (lf 828750302635278484) (lf 12175328513094859710530) (lf 208915598639164) (lf 119858042454056)) (node (lf 1384489) (lf 712789) (lf 3457321) (lf 126458467762266)) (node (lf 8855301943827497287824) (lf 811043) (lf 3539313) (lf 8855301943827497287824))) (node (node (lf 110512261243017) (lf 5033730115) (lf 69826438291503) (lf 16107044871)) (node (lf 10805813403) (lf 15906513101) (lf 141304358756543) (lf 16643981366)) (node (lf 10994736874783114616866) (lf 12765570287955625001034) (lf 3350935) (lf 138554572243056)) (node (lf 66524816023593) (lf 136905372803303) (lf 3391869) (lf 66524816023593))) (node (node (lf 1302663) (lf 117111747289283) (lf 9372026984762365821102) (lf 14227767313)) (node (lf 14966595743) (lf 16040714439) (lf 1157564759124345024) (lf 12885606464)) (node (lf 15906250925) (lf 8389369941) (lf 3342667) (lf 15906250925)) (node (lf 1414163272302936090) (lf 13355938164705535475754) (lf 10200743941) (lf 1414163272302936090))) (node (node (lf 1812127763) (lf 44535120453701) (lf 9445818464107210014896) (lf 109961363914776)) (node (lf 2617548835) (lf 5839151123) (lf 3178765) (lf 139651399532616)) (node (lf 16040452263) (lf 6376087583) (lf 3359079) (lf 16040452263)) (node (lf 1135012671898615964) (lf 7584194605) (lf 15436128358) (lf 1135012671898615964)))) (node (node (node (lf 1351813) (lf 11806208975238779502624) (lf 62129856929839) (lf 12886007872)) (node (lf 1269787) (lf 129207314768067) (lf 141304224522429) (lf 136350717116456)) (node (lf 10920724719606218145800) (lf 991319) (lf 3309873) (lf 138553095848026)) (node (lf 103366442385556) (lf 195720318304292) (lf 3473779) (lf 103366442385556))) (node (node (lf 237585) (lf 13356277955) (lf 140203907735783) (lf 16912449543)) (node (lf 10805813397) (lf 5436465227) (lf 140754602934462) (lf 13422362682)) (node (lf 1417261) (lf 122610379350219) (lf 3473729) (lf 139654889193596)) (node (lf 12953526425) (lf 128108608430249) (lf 3506557) (lf 12953526425))) (node (node (lf 1695903) (lf 954875284611965060) (lf 1657386792662171728) (lf 14630469649)) (node (lf 12819095703) (lf 7583965263) (lf 3187075) (lf 131954281152576)) (node (lf 3288719403) (lf 121510733455517) (lf 3359067) (lf 3288719403)) (node (lf 68723839311931) (lf 130857723322538) (lf 1089590) (lf 68723839311931))) (node (node (lf 10537345173) (lf 128106595131529) (lf 24831082578) (lf 126454038577176)) (node (lf 3020234789) (lf 51132995625029) (lf 3293453) (lf 128657088397396)) (node (lf 35737416605737) (lf 140202699612367) (lf 3539303) (lf 35737416605737)) (node (lf 35738356211743) (lf 139104396091627) (lf 16643981317) (lf 35738356211743)))) (node (node (node (lf 319495) (lf 141300197744801) (lf 69826572574799) (lf 704519)) (node (lf 50031738707987) (lf 7315497035) (lf 139104060407996) (lf 12885426230)) (node (lf 8560118005452542083208) (lf 991317) (lf 3473719) (lf 136354877866086)) (node (lf 11437260579666835849238) (lf 1612349146651181126) (lf 3375481) (lf 11437260579666835849238))) (node (node (lf 1417373) (lf 1613893) (lf 140203773485287) (lf 10200743953)) (node (lf 14832607389) (lf 7449731143) (lf 141304359002305) (lf 15435874362)) (node (lf 7315267629) (lf 120960977551514) (lf 3195205) (lf 7315267629)) (node (lf 16711622809) (lf 136904835670185) (lf 3408255) (lf 16711622809))) (node (node (lf 270353) (lf 56630687883331) (lf 1657386792661942320) (lf 16643981329)) (node (lf 4362346527) (lf 132505178595529) (lf 3293443) (lf 116561655005256)) (node (lf 4228243495) (lf 139103053717661) (lf 3473761) (lf 4228243495)) (node (lf 11658630518499585654812) (lf 1941613) (lf 12885991488) (lf 11658630518499585654812))) (node (node (lf 954848893111279748) (lf 1044945627757707400) (lf 17181909224) (lf 138548666662936)) (node (lf 1368103) (lf 14765695172) (lf 3244303) (lf 139652204838996)) (node (lf 106114751783085) (lf 778333) (lf 3457387) (lf 106114751783085)) (node (lf 34638576148511) (lf 139104127639725) (lf 17046683653) (lf 34638576148511))))) (node (node (node (node (lf 1597575) (lf 140200686117023) (lf 1080994218401956012) (lf 10201653272)) (node (lf 84023517438318590189256710) (lf 58829979639883) (lf 2072701) (lf 109962437656616)) (node (lf 56628540203047) (lf 5839052823) (lf 3227941) (lf 16643981398)) (node (lf 7084346957107568115856) (lf 843875) (lf 3441009) (lf 7084346957107568115856))) (node (node (lf 1630343) (lf 9445602263833815416992) (lf 69826438324303) (lf 15436144742)) (node (lf 4093911069) (lf 14832738507) (lf 1720444884026638398) (lf 15435874358)) (node (lf 58827831894059) (lf 8120770585) (lf 3522875) (lf 138554169589866)) (node (lf 31339772715033) (lf 127558852591782) (lf 3187075) (lf 31339772715033))) (node (node (lf 385041) (lf 5704884293) (lf 140203773452495) (lf 475153)) (node (lf 10805829787) (lf 14966972619) (lf 141304224751809) (lf 17046683706)) (node (lf 12684992683) (lf 8389369947) (lf 3162443) (lf 12684992683)) (node (lf 34638710399019) (lf 1925227) (lf 1089543) (lf 34638710399019))) (node (node (lf 1450129) (lf 1035941177416278150) (lf 141303419347177) (lf 10200989720)) (node (lf 106113677893785) (lf 5704933443) (lf 3482023) (lf 131954818023496)) (node (lf 12819226795) (lf 6376087639) (lf 3391845) (lf 12819226795)) (node (lf 139101174472861) (lf 7315742797) (lf 1089622) (lf 139101174472861)))) (node (node (node (lf 565253) (lf 35738222010417) (lf 62129856929895) (lf 475143)) (node (lf 828746454143238280) (lf 129207314784459) (lf 1711436585126035516) (lf 126455112319016)) (node (lf 26940786663461) (lf 5839167561) (lf 3162411) (lf 128657491050586)) (node (lf 1515669) (lf 7181492323) (lf 3359091) (lf 1515669))) (node (node (lf 6198790635083801870468) (lf 5570601027) (lf 132507192090855) (lf 16107233392)) (node (lf 10537361557) (lf 14832738501) (lf 140203773386943) (lf 16912449590)) (node (lf 129204361732267) (lf 12765570287955625000986) (lf 3375425) (lf 139654083887216)) (node (lf 66524816023577) (lf 132506789404873) (lf 3416479) (lf 66524816023577))) (node (node (lf 1433735) (lf 117111747322053) (lf 9372026984762097385646) (lf 14228267092)) (node (lf 10671579287) (lf 16040845519) (lf 1157564758855909568) (lf 119859653066816)) (node (lf 15906218149) (lf 8389369885) (lf 3211601) (lf 15906218149)) (node (lf 1414164371814563866) (lf 13355938164155175485482) (lf 10201636888) (lf 1414164371814563866))) (node (node (lf 5570224147) (lf 5436416071) (lf 8892402629997261095088) (lf 116558433779736)) (node (lf 2885984291) (lf 6107586627) (lf 3195149) (lf 14227783764)) (node (lf 16040583343) (lf 8523604055) (lf 3408231) (lf 16040583343)) (node (lf 1564735) (lf 68727060930605) (lf 15704342533) (lf 1564735)))) (node (node (node (lf 1613957) (lf 11806208975238511067168) (lf 69826572574823) (lf 13422362631)) (node (lf 50029859676187) (lf 981897982156300482) (lf 140754468831452) (lf 138549740404776)) (node (lf 10920724719606218129416) (lf 712729) (lf 3359031) (lf 139652607492186)) (node (lf 1396149973103861798) (lf 195719646969892) (lf 3506547) (lf 1396149973103861798))) (node (node (lf 368657) (lf 13624713411) (lf 132507192058031) (lf 16912539772)) (node (lf 14832378013) (lf 5436465223) (lf 140203706269886) (lf 14227767354)) (node (lf 3288703019) (lf 122060556427466) (lf 3522881) (lf 3288703019)) (node (lf 16711688377) (lf 136905372803273) (lf 3539325) (lf 16711688377))) (node (node (lf 1695919) (lf 1630279) (lf 1657386792662171696) (lf 15435874321)) (node (lf 14966579351) (lf 7583965261) (lf 3195139) (lf 136352327729216)) (node (lf 3288719399) (lf 139103053766861) (lf 3391835) (lf 3288719399)) (node (lf 68723570860061) (lf 1071986469458493610) (lf 475141) (lf 68723570860061))) (node (node (lf 117108525703317) (lf 1044949476249747652) (lf 2039929) (lf 128653061865496)) (node (lf 10773096719422698307588) (lf 6241820741) (lf 3326221) (lf 131955623329876)) (node (lf 62126769446957) (lf 140202699612319) (lf 3359083) (lf 62126769446957)) (node (lf 69823350956087) (lf 132507057873101) (lf 16644087928) (lf 69823350956087)))) (node (node (node (lf 581639) (lf 7121298999747529801888) (lf 69826572574767) (lf 1106006)) (node (lf 10404368998033204142098) (lf 5436448837) (lf 2089087) (lf 13422362678)) (node (lf 8560118009301034123400) (lf 696345) (lf 3522871) (lf 138553901154406)) (node (lf 1396149973036613654) (lf 1612349146651181094) (lf 3408249) (lf 1396149973036613654))) (node (node (lf 1679517) (lf 4899512387) (lf 131407411994831) (lf 10201735192)) (node (lf 1302559) (lf 7449862223) (lf 141304358969585) (lf 15704342586)) (node (lf 4094009381) (lf 122060489179290) (lf 3342661) (lf 4094009381)) (node (lf 106115288604825) (lf 1117024664621465800) (lf 3441023) (lf 106115288604825))) (node (node (lf 401425) (lf 56630687948871) (lf 1657386792527724592) (lf 16644186232)) (node (lf 35736342732825) (lf 941365585509941392) (lf 3326211) (lf 13422477384)) (node (lf 7449600047) (lf 995415378645057692) (lf 3490145) (lf 7449600047)) (node (lf 12953559213) (lf 7584194667) (lf 13422362629) (lf 12953559213))) (node (node (lf 30238650343447) (lf 1044949476249747592) (lf 140754200363192) (lf 139648178307096)) (node (lf 30239724216359) (lf 14765695124) (lf 3326223) (lf 14630469718)) (node (lf 106114751766697) (lf 6376104017) (lf 3539307) (lf 106114751766697)) (node (lf 69823216705591) (lf 139104396091597) (lf 17046741118) (lf 69823216705591))))) (node (node (node (node (lf 13020217476) (lf 105565935485086) (lf 1135037413930401964) (lf 11275395112)) (node (lf 10604437638) (lf 58829979607107) (lf 208915598770268) (lf 116559507521576)) (node (lf 95668787273862) (lf 52232641470535) (lf 3309861) (lf 16912449622)) (node (lf 8855234388183685070992) (lf 876643) (lf 3457393) (lf 8855234388183685070992))) (node (node (lf 1122313) (lf 1597507) (lf 69826438324271) (lf 15704342535)) (node (lf 6241624093) (lf 15906480331) (lf 1720444884026638398) (lf 15704342582)) (node (lf 58827831861283) (lf 1794139) (lf 3277117) (lf 139653681234026)) (node (lf 66524279136297) (lf 1071984270166769830) (lf 3219847) (lf 66524279136297))) (node (node (lf 647185) (lf 97926090784102505085681668) (lf 140203773452463) (lf 12885426193)) (node (lf 10805829783) (lf 16040714443) (lf 141304224686273) (lf 109964048269376)) (node (lf 15906218155) (lf 6241869853) (lf 3195211) (lf 15906218155)) (node (lf 1414164371881812010) (lf 61030076801099) (lf 1089553) (lf 1414164371881812010))) (node (node (lf 1712273) (lf 1035941177349128326) (lf 132507057856689) (lf 10201022488)) (node (lf 725166411895472272) (lf 5704933395) (lf 3547567) (lf 136352864600136)) (node (lf 16040452267) (lf 6376087631) (lf 3424613) (lf 16040452267)) (node (lf 16980091053) (lf 8389533805) (lf 14630821978) (lf 16980091053)))) (node (node (node (lf 1122437) (lf 11806208975238779568176) (lf 69826572574827) (lf 1105978)) (node (lf 828750302635278472) (lf 120410416439491) (lf 1711436585126035516) (lf 128654135607336)) (node (lf 31338833174565) (lf 8120885333) (lf 3195179) (lf 131956025983066)) (node (lf 1548437) (lf 6913024067) (lf 3391859) (lf 1548437))) (node (node (lf 7379382255801213173892) (lf 5033746499) (lf 140203907735787) (lf 16643981319)) (node (lf 12684861595) (lf 15906480325) (lf 140754603065566) (lf 17046683702)) (node (lf 11678351531) (lf 12765570287955624935450) (lf 3408193) (lf 138555109113976)) (node (lf 66524279021593) (lf 136904835915977) (lf 3441021) (lf 66524279021593))) (node (node (lf 1695879) (lf 918844288368394372) (lf 9372022478413690945710) (lf 704529)) (node (lf 12819095707) (lf 8781650092566125297862) (lf 1157563659344281792) (lf 126456722931776)) (node (lf 15906349229) (lf 121510733455565) (lf 3424597) (lf 15906349229)) (node (lf 1548349) (lf 131407546245323) (lf 11274616837) (lf 1548349))) (node (node (lf 5570256915) (lf 128106595147973) (lf 9445818464107209818288) (lf 10201251864)) (node (lf 1351717) (lf 6107586579) (lf 3244301) (lf 119860995244116)) (node (lf 1450033) (lf 8523603999) (lf 3424615) (lf 1450033)) (node (lf 35738356244535) (lf 8389501005) (lf 15704563818) (lf 35738356244535)))) (node (node (node (lf 1105927) (lf 11806208974138999439392) (lf 62129856897103) (lf 13422878792)) (node (lf 50031738724379) (lf 1053955576194228418) (lf 140754468831420) (lf 139649252048936)) (node (lf 128104447385737) (lf 5839069209) (lf 3408183) (lf 128658296356966)) (node (lf 1396149973103861782) (lf 195720318058532) (lf 3539315) (lf 1396149973103861782))) (node (node (lf 630801) (lf 13624729795) (lf 140203907735759) (lf 17046683655)) (node (lf 12684861589) (lf 5302214727) (lf 141304359002361) (lf 704570)) (node (lf 3020251173) (lf 122060556427418) (lf 3547567) (lf 3020251173)) (node (lf 12416524441) (lf 136905372803241) (lf 3359103) (lf 12416524441))) (node (node (lf 927837191354318982) (lf 56630151028807) (lf 13577312605488510795824) (lf 15704342545)) (node (lf 14966841503) (lf 7583965257) (lf 3219847) (lf 138551351017536)) (node (lf 4228259887) (lf 139103053766813) (lf 3490139) (lf 4228259887)) (node (lf 68723839311917) (lf 129758144315562) (lf 1089594) (lf 68723839311917))) (node (node (lf 14295441557) (lf 936859236700815496) (lf 25233924152) (lf 131951596797976)) (node (lf 11611218085) (lf 12544200348022960848916) (lf 3162383) (lf 136353669906516)) (node (lf 62126769446953) (lf 122610177917086) (lf 3391851) (lf 62126769446953)) (node (lf 69823350956063) (lf 132507057873069) (lf 16912449541) (lf 69823350956063)))) (node (node (node (lf 1122439) (lf 9445602264933595545776) (lf 69826438324327) (lf 14630469639)) (node (lf 10604478619) (lf 6241755205) (lf 210015244632158) (lf 14227767350)) (node (lf 8560118009301034107016) (lf 991305) (lf 3359035) (lf 139653412798566)) (node (lf 1515577) (lf 1612345298024710182) (lf 3424633) (lf 1515577))) (node (node (lf 1679533) (lf 5704818755) (lf 131407411994799) (lf 11274616849)) (node (lf 2080595991) (lf 14027448523) (lf 141304358969537) (lf 16107044922)) (node (lf 7315365933) (lf 1810525) (lf 3211591) (lf 7315365933)) (node (lf 136902151184553) (lf 1117024664621465768) (lf 3473791) (lf 136902151184553))) (node (node (lf 663569) (lf 98530627489893313900199942) (lf 132507192107241) (lf 16912449553)) (node (lf 4362346525) (lf 1080978823360118928) (lf 3350935) (lf 119860189937736)) (node (lf 11879702699) (lf 1135028616763637916) (lf 3514795) (lf 11879702699)) (node (lf 12953559197) (lf 68727060930667) (lf 13422862408) (lf 12953559197))) (node (node (lf 47832447000599) (lf 1044949476249731208) (lf 17181909176) (lf 11274731560)) (node (lf 56628003282983) (lf 14295793812) (lf 3227927) (lf 15435874390)) (node (lf 132503030833321) (lf 6376005665) (lf 3285391) (lf 132503030833321)) (node (lf 69823216705583) (lf 139104396091565) (lf 1105937) (lf 69823216705583))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cd637b830b0e09 0x1cd418d83130dd9 0xc4c18f86dc8e6f 0x1ce603b82fe863f) (w 0x16ba39dc23507a1 0x1cfe243873d89c6 0x13e23a0c4f90091 0xc02484d50b4e)) (q (w 0x1d1608181050e87 0xcd23a3c1fd0941 0x1d2e148874986e6 0x1d361fd83f90081) (w 0x166c3a7c5b90a29 0x16942754751832a 0x1d4e001803909a2 0xa3aac29307ad))) (q (q (w 0x10341ce44d189a2 0xe426b84ec8eaf 0x12ca27cc4f909db 0xd540204759896e) (w 0x1d7608081948eb7 0x15a23afc07f032d 0x1d861c8856989ca 0x146c3b1c5890ae1)) (q (w 0x1d9e0ca839d0ecb 0x20604180810e89 0xf32041c2a70929 0x12f425742a7870e) (w 0x15d62dc8574879b 0xf8c1e447458b52 0xf741e54769870e 0x169429c476b870e)))) (q (q (q (w 0x54c094476d8a8a 0x13541c480028253 0xa94041438989ae 0x135e17184728107) (w 0x1023b7c3850725 0x16e42b54771855a 0x15062cc85408ee7 0x1dd60da84c908f9)) (q (w 0x147a3bbc5a10b79 0x16242d1451f89d2 0x1dee1c283948ef3 0x1df62cf85a10b09) (w 0x16da3bfc7730b35 0x6e424047818b72 0x1e16262847e8f07 0xe8a3c3c1e30081))) (q (q (w 0x1de428547898816 0x1e2e1b484a28ef3 0x122a3c6c4e10ad9 0x1e3e1a284e10b56) (w 0x11f23c8c5ad0b55 0x142a3c9c3b1037e 0x74c24544e589ca 0x1e561f3876e8a17)) (q (w 0x1282280c5a70a01 0x1e0a15ec4a3057a 0x166c23b47978776 0x167a3ccc5b709d2) (w 0x16e4296479b89c6 0xed423d45158a2a 0x1dde3bb84a08f3b 0x15923cfc3ff0081))))) (q (q (q (q (w 0x1e6424f45658b5a 0x1e860da847e8f33 0x15a3d1c3ab08f5 0xdb425147a582d2) (w 0xe1420a839c8f4f 0x1eae1c2839e8f53 0x10543d6c3850735 0x1ec61fe879e8f5f)) (q (w 0x1dee006800b0ef5 0x127a284c5a10a11 0x78424c47b38852 0x1ede1f384868f6b) (w 0x137e02484df09f9 0x13f60e983e70911 0xe343dcc2590735 0x1ef61db84ca8f77))) (q (q (w 0x4523dfc7730ac5 0x6ec24047c182ee 0x1f160dd847e8f87 0xdb43e3c1f50945) (w 0x1f2e21783cc8f93 0x12023e6c7810b51 0x1f3424347cf833e 0x1f4e0dd847c8fa3)) (q (w 0x1e7a3eac1fd0f4d 0x22a3cfc0b50562 0xb6c238408b80ee 0xd5c3ad47d7886e) (w 0x125424b81e30eb7 0x1f660f2849883c7 0xffc1fe875b0082 0xab412847db83c6)))) (q (q (q (w 0xa5604182948fbb 0x1ec23c3c1e50f0d 0x1f7e24c849706b6 0x1f8611a82a304a1) (w 0x12922a2c5a50a89 0xa0c3a944a583e2 0xcac04b809b050e 0x1f8e0918127065a)) (q (w 0x1f961c8873f0acd 0xf8c24347e78486 0x134626984d08fd3 0xe2269c73f0b3d) (w 0x7cc10a44eb89d6 0x13e4024459f81b6 0x13562d384d489f3 0x1cfe0ca87770a31))) (q (q (w 0xe423f5c3e30911 0x1fb61c383e5048a 0x121a3f7c101073d 0x7bc0cb47f18696) (w 0x107c1ce47f380fe 0x1fde16b845c8feb 0x159a3fcc2d708a5 0x43422a473d8e7a)) (q (w 0x1ff639e87ea8ff7 0x103c3ffc36d093d 0x200e20f839a9003 0x1e2a273c4e70a69) (w 0xa5c19e453583e2 0x201620584ae8f17 0x1152403c40f093d 0xc2c326480982ee)))))) (q (q (q (q (q (w 0x95413b464d8ca2 0x20360bb81129017 0x1636274858d08e5 0x203e1c281030739) (w 0x16f4408c5a10add 0x14662d085189027 0x1e342c748158b7a 0x1e360808473073a)) (q (w 0xe4240bc1010739 0x16f424f481987b6 0x127a271c56f09c6 0xe341cd481b882a) (w 0x134c23b481d881a 0x207e3e6849e89a7 0x1eda410c0770121 0x1ede2db84e90b52))) (q (q (w 0x16dc411c5b90b01 0x16a2412c4530b6f 0xe143f748278ee6 0x13842d584869053) (w 0x13a42d4848689c3 0xedc23d44e98ad6 0x20ae18986508b57 0x18c03081bb1041)) (q (w 0x208418a863c9043 0x1934328882b0cba 0x19463a283ca8c9b 0x121a32ec3510e6d) (w 0x157c2ae482187be 0x16242b8839a8abb 0x13ee27d80488ae3 0x2060cb80810329)))) (q (q (q (w 0x1282415c2590f59 0x16242c3482d83e2 0x114a418c533105f 0x14dc28e48338816) (w 0xf9c27487ae8a3b 0x20d626487a089d3 0x16fa41bc4bf08fd 0x16842b345718ae2)) (q (w 0x114c27085828acf 0x20e621d84ae89c3 0x11722a7c5a10a9d 0x12dc257483b82ee) (w 0x20fe3b28194907b 0x210600880150601 0x210e00880b70f61 0x1efe1cd87bf0721))) (q (q (w 0x164a422c235052d 0x169427b47618ec2 0xe141c3871689ef 0x21263188056908f) (w 0x135e121876109ad 0xbfa3b0c4bd0b55 0x1e92425c011002a 0x12f43d147a58046)) (q (w 0x40441f839a909b 0x1d9e1c68766907f 0x11ea2c7c58f08e5 0x7bc0ca484f897a) (w 0x81a429c1a110a3 0xaac16e485583c2 0x1af40e986d08557 0x10341ef845290af))))) (q (q (q (q (w 0xd64020485985ae 0x1ddc2b7485b86b6 0x1dde41287468adf 0x53c05780830081) (w 0x126442ec337066a 0xec202485f86a2 0x7c434d4861807a 0x100401f840290c7)) (q (w 0x100e3c885828803 0xe72432c4550912 0xba43774867870a 0x21ae1dd848290d3) (w 0x15aa436c3110db5 0x208e229856b9046 0x9da437c3e710c9 0x2ac073487185a2))) (q (q (w 0x9544384873818a 0xeec24048718476 0x5bc07d811890eb 0xe4c22a839d01de) (w 0x396072809090ef 0x121a43cc3df0de5 0xac047487b868a 0x21fe1ee86f290fb)) (q (w 0xa29dc5a70a75 0x16242ad44d589aa 0x20943ff455b8b0e 0xd14377458785ae) (w 0x22061ef8488904b 0x13ce01c855909e5 0x102024c4f70091 0x12621fac3f507ee)))) (q (q (q (w 0x15da27bc4970f3e 0xac04845778b5a 0x15ee2c4857a8f3f 0x1202167c291059d) (w 0xc4437645898762 0xa4421e83d09107 0x9ae1358452887b 0x1f82442c3f3092d)) (q (w 0xa8c42247e1802a 0x21ce0318872908b 0x94a009c01301f1 0x5412740f9802a) (w 0x94600a8250849f 0x3a2084c0230211 0x1940c440e980c6 0x21e01080868313))) (q (q (w 0x39a083c023020d 0x4d409440e780c6 0xbe00f802e8253 0x62a016c01f0059) (w 0x1940c2413580ca 0x1960328186830b 0xb7a008c01100f5 0x19c16e407b80ce)) (q (w 0xc600f8030830f 0x98a0c5c02504c9 0x941334253804a 0x5600a87dc84c7) (w 0xb62033c0670555 0x34123426580be 0x97e00e825e848f 0x5e2005c00b01e9))))))) (q (q (q (q (q (q (w 0x6404240f580ba 0x5e60e1887c810b 0x1f6a133c40d0f75 0x18c27b42ab898e) (w 0xb661c287be80c7 0xa16ec4d90005 0x137400142df89b6 0x136627880388007)) (q (w 0xe226dc4ef0071 0x140c054403989ea 0x13762c984728153 0x11ca277c59108e5) (w 0x165c23944f18b2a 0x13d62af855688e7 0x1492054c55f0151 0x16e42a944f78a6e))) (q (q (w 0x14862d685208a07 0x163a292c5ad0aa9 0x168427745378b5a 0x14362d2850c89df) (w 0x151a287c5a70a1d 0x166427f45478b4e 0x14162cc850489ff 0x136216ec59905b9)) (q (w 0x15642a444d98afe 0xb7e2ac82de8a93 0xe2001c52b0005 0x8400340398a56) (w 0x13e02780068043 0x1a295c5c3000d 0x7c0034017802e 0x8e0118006803f)))) (q (q (q (w 0x1a012c025000d 0x134003404b8096 0x154e2ff8006809b 0x1a2aac601000d) (w 0x183c00345578c42 0x157e30380068ab3 0x1a2bfc625000d 0x185c003458f8c0a)) (q (w 0x164e31480068b23 0x1a2cac639000d 0x18d400345978c62 0x168630580068b33) (w 0x1a2d2c613000d 0x187400345a78c32 0x1e31680068b5b 0xba002c00500ad))) (q (q (w 0x3c016402f801e 0xc60078030805b 0x5a004c0090a55 0x3c00f40178b8a) (w 0x7e2e38552801f 0x155a02bc5c90aa9 0x175c2ac452b8bce 0x15562e8855e8aa7)) (q (w 0x163a2abc5eb0afd 0x177c2c845598b9a 0x15fe2f785928abf 0x165a2c7c5fd0b29) (w 0x17e42cc45918bea 0x16562e985a08b27 0x169a2cbc5db0b49 0x17942d645998bc6))))) (q (q (q (q (w 0x1e2f880068b43 0x156e1c1855b08b9 0x83a2d2c0f30edd 0x68408081950a2a) (w 0x51c1ec45a783de 0xa4c11c414787a2 0x7bc0d0820e8b5b 0x170e1d784808b73)) (q (w 0xccc1a981470081 0xf440a384088b8b 0x9401183a88b8f 0x173601e809e8b93) (w 0x174638283150cf1 0x174e11a824b0b8d 0x19ba2ebc3130b41 0xf4a2edc3130646))) (q (q (w 0xd3c2e245df8282 0xd1437e45c58c9a 0x6a40d086648bcf 0x19fc0d186628bd7) (w 0x18401845eb8bd6 0x4e00981928063 0x1742030c0d5010d 0x11941e845d18bb6)) (q (w 0x12c1bc45ef88c2 0x1441bc45f1809e 0x1aba2fac2cd089a 0x17e634b871f1052) (w 0x1c822fec1fd0945 0xe422ffc3e707c6 0x1f1c34c4601870e 0xf8c1c846058d62)))) (q (q (q (w 0x18043934607908e 0x183e068809e8c17 0x1c9a309c40d0791 0x182e305861787c6) (w 0x186625185fd10c5 0x18760f881fd0d35 0x1c32302c6190c09 0xe343fa4621868a)) (q (w 0xf640a3812e8c4b 0x18b602a82c50c53 0x1a9a318c0cb01cd 0x7bc0e4463587c6) (w 0x13e231cc6bd0da2 0x9f23ddc2d505a6 0xf52160c2c10592 0xd9438a42c9825a))) (q (q (w 0xdb437e47bf8e12 0x1bfa3dfc7bf06d2 0xe1437847db870a 0x1fd61c2878c8fbb) (w 0x16ea414c30b0df9 0x21f62fe88638a6e 0x1d32443c1c108fd 0x222624a849903ca)) (q (w 0x222e35a830b0d6d 0x140c2ba87e30795 0x223618587068fc7 0x5dc2d3488f8df2) (w 0x1d343c384968b4f 0x22241ad83591123 0x22561d7847a9127 0x11f244bc09b0ea5)))))) (q (q (q (q (q (w 0x7fc27c48998756 0xc4c38341ff8402 0x226e0bb87f68403 0x170244ec1fd032d) (w 0xc2c436489f89ce 0x228e05d835c9143 0x1d0a2a2c54509d5 0x26617782ed0132)) (q (w 0x19f2452c1010c49 0x188c27c48a78642 0xc8433d48a98caa 0xbbc16e48ab8dd2) (w 0x22be21683a0915b 0xcea458c35105f9 0x22d604188b38c1e 0x217c45880b70082))) (q (q (w 0x126424a814f1082 0x1d3424b40b786a2 0xd541ab88909083 0x217424a485f9112) (w 0xdb4383485d8932 0x79445a87869123 0xf961f283ca83cb 0xb561f482d508a5)) (q (w 0x13ba45ac0050045 0x1fc33148b785c2 0x22ee1b686889173 0x1b3a3ecc3570fb1) (w 0xc2c36548bd882a 0x23060498336917f 0x45602c805d0229 0x230e36c81ef0d5d)))) (q (q (q (w 0x206a462c2e10e11 0xb9c26a481b86da 0xe2c1c442e585ca 0x12640f2885c85cf) (w 0x1d8c26e41e586a2 0xe2e189862e8713 0x1c2242ec36d0e09 0x1ac04e48c78622)) (q (w 0xd2c412406b817e 0x2fe1898708813b 0x8460e980e10421 0x11da412c2a1030d) (w 0x8423a8c1010ea2 0xfc42d248c983e2 0x233618d86869197 0x193a467c38b0c35))) (q (q (w 0x34419d48d18626 0x235604b832c91a7 0x235246bc1fd0ebd 0x234c19a48d5868e) (w 0x8cc137824e91a7 0x1c1c18886e891b3 0x237618a86ca91b7 0x1b1a46fc1f10945)) (q (w 0x1b2a470c6cb0622 0x14fc12f48e386da 0x239e0e085c291cb 0x23a634283110d11) (w 0x23404780b301d1 0x23ae19086e48167 0x1922476c3110dc9 0xc4430d48ef8622))))) (q (q (q (q (w 0x1eee02f87ba91e3 0x1c0a479c3110df9 0x15c43d948f586da 0x1bb212bc42904ae) (w 0xed424044298696 0x23de3c885168ae3 0x158205fc0bf0e61 0x231c375456189ce)) (q (w 0x8d4151824e91f3 0x6a4070821491f7 0x13b41f4845c91fb 0x1dba47fc7410f76) (w 0x1fee3d483e70ff6 0xd361a681d50915 0x1202480c1a91191 0x103c25049038756))) (q (q (w 0x241e2c18452920b 0x242602f805d08b5 0x1372485c82f08a5 0xb84343490d8ad2) (w 0x244627b85b4921f 0x244e2d485030655 0x16c248ac3e708b9 0x4dc095490b9216)) (q (w 0x604237412b81da 0x2466171832c922f 0x246e19283170e09 0x8248ec42d0745) (w 0xe343ab491f800a 0xae406187408eaf 0x248e25f88869243 0x1ea4492c56b08a9)))) (q (q (q (w 0x10541f3815b02ae 0x55c276892082af 0x128409e8241014e 0xe443bd84870912) (w 0x159c3c887810ede 0xf9c2c285830b02 0x56e00e8415070a 0xf9c0ad826d08a5)) (q (w 0x56e12c864f082a 0x159c417826b0721 0x56c24f85bd0b7e 0x56e20a838507ce) (w 0x29c27985070015 0x242409e80eb053e 0x1ea43fd84870912 0x20bc3b783910ef6))) (q (q (w 0x16fc2b388110f22 0xe141f385bd0b76 0xdb412f40eb882a 0x121a135c2b90452) (w 0xe442b485b106fa 0x114c26f854304d6 0x30c1c283e71212 0x56c00e84a102ae)) (q (w 0x1054075849f0572 0x14ec17a824682af 0xc0c12f426b853e 0x121c114826b0a7e) (w 0x160c2b387910722 0x56c15c81570b0a 0x3ac24f838507ce 0xdf42294157882a)))))))) (q (q (q (q (q (q (q (w 0xe6c27488110b0a 0x1054075849f02ae 0xe42075c3e7070a 0xa641234157921a) (w 0x12942db880882b7 0x76406e8216848f 0x9ae2b2858281bb 0x1bea136c1d30b4d)) (q (w 0x159c1c8437d8616 0x8cc13144a58b5e 0x79c0f4877089d3 0x10229dc497092a) (w 0x1d0a3b8c1e703d2 0x3a23bdc25b04ba 0xb1419d47fb8196 0x24362c685a8858b))) (q (q (w 0x178a490c3e7000d 0x12fc25945e38616 0x24a60808554924f 0x178e2f2884b0bc5) (w 0x24404680c701d1 0x16e60bb85b881d3 0x41a2f2c1c308fd 0x10d61d083a5086a)) (q (w 0x83a425c5d70b21 0x1e32052c215014a 0xcd23c6c40d071a 0x1d3c0cc492b86ea) (w 0x66628e8198925b 0x1562497c22b0511 0x24c62c881b30646 0xea2499c4250091)))) (q (q (q (w 0xed42414935820e 0x31c04349378992 0x24e609c820e818f 0x24ee0bb82d708b5) (w 0x14ba3d1c4c30f45 0x83c244893d8f22 0x12d423084b2927f 0x11041b984b488c3)) (q (w 0x250e16683d09283 0x131423e4945866a 0x25261b884a2928f 0x1a4a5c41f0941) (w 0x3cc088494d81d6 0x10ec258411182e6 0x1694078875282e7 0x82411045a58ede))) (q (q (w 0x6d42628499016a 0x12c02685d70b22 0x15623a9c5e303d2 0x2342af85a1062e) (w 0x3c009811d0776 0x862f180210046 0x1e42ac831d0b31 0x1d340f4802100e6)) (q (w 0x134105818900ae 0x862f183f307f6 0x8e2d0830b0b31 0x91a4a7c49105fa) (w 0xa541b486290816 0x253c24c875b0a56 0x154c0c681b90aaa 0x7a4026804f0042))))) (q (q (q (q (w 0x1d343a985970b1e 0xfcc00383fb00ae 0x24a2010c5e307b6 0x15b413c839d0776) (w 0xe1426b85370abe 0x18a4205843b0aae 0x1ec295829505c6 0xd6c3ad859904a2)) (q (w 0x165401084b70932 0x94026800f009e 0xfcc1fc83fb07b6 0x178c02b874d03d2) (w 0x18c11240219096 0x18e2f184c703c2 0x1ec400980b90931 0x60c0c084970bc6))) (q (q (w 0x15c26381e100c6 0x60e05a80e680c7 0x18c13cc1b51261 0x78413c821e80c7) (w 0x78405a8498852b 0xfe413c822487f3 0x104427d427983c2 0x1f4036845505ba)) (q (w 0x65c08680f101fa 0xe4c1c8822d032a 0x159429b882f0e9e 0x11dc2ce85a30b36) (w 0x165424b83db070e 0x6cc2c885550ab2 0x240cf81b50362 0x18c0038017003e)))) (q (q (q (w 0x21042bf829503da 0x178c0f0805704f2 0x1dc3d087368013 0x10140a6819301ce) (w 0x18c02584970562 0x89402b82791082 0x12642f181e10012 0xac4202400983c2)) (q (w 0x1ed424b80210296 0x26004806303c2 0x2600484c51095 0x17c200bc0af013d) (w 0xdc424f401f8bc6 0x15e03c82fc8043 0x102031c5e30e99 0x178c3ad40418bc6))) (q (q (w 0x1f62f182aa80db 0x1ec2073c5e30f0d 0x178c3ef410d8bc6 0xa562f183f484f3) (w 0x1722155c5e310b5 0x178c01243718bc6 0x13e2f1804e804b 0x1712025c5e30095)) (q (w 0x178c02643f58bc6 0xfe62f18888809b 0x22d20f2c5e303c9 0x178c0f144058bc6) (w 0x10462f1885e83c7 0x210226bc5e31125 0x178c48f452b8bc6 0x16662f187708aff)))))) (q (q (q (q (q (w 0x1bfa29dc5e30a75 0x1fc33945c58eba 0x17140ca81970202 0x18f40028558832f) (w 0xb1616283368b93 0x1b5c36188510d59 0x190c00285948bc7 0x18a625f87928be3)) (q (w 0x126231ec2030961 0x22b2321c06303d2 0x2ec020474d85da 0x6ec016474f8562) (w 0xec43c147538372 0x1b1445286bc8eb7 0xf741e447718d32 0x1a6c0e986988f0f))) (q (q (w 0x1ec611b83d08f27 0x23a3efc07705f9 0x218c4a4408f810e 0x145c3af484185d2) (w 0xd2c3f348518a6e 0x114c135839090b7 0x208242fc2d70486 0xdb427148898696)) (q (w 0x22b61f387e49127 0x85a45ac3e30725 0xa4c19a491f82ee 0x24c60e984889253) (w 0xa601481a90f81 0xfb61f6817508a9 0xe723e0c3f30929 0x7d41c281010ade)))) (q (q (q (w 0x25261f584ea8adf 0x128a4a7c1ab08ed 0x1e721b7c36f03ee 0x204c25349518992) (w 0x90c1a588ac92a7 0x255e25d87b492ab 0x1e7a4acc1b908fd 0x16e23cfc1b700ee)) (q (w 0x256e0e98931127a 0x11ea42dc38510b5 0x6642b9495d897e 0x1e2607d878892bf) (w 0x142a4b0c1d30b71 0x19343d24963868a 0x193400283708f4b 0x1934002859686e3))) (q (q (w 0x1934002855692cb 0x56e115815a92cf 0x200a4b4c43b0751 0xb343164803871a) (w 0x1e1e1c387868c5b 0x1dea454c5e91151 0xe143f3477b803a 0x181e1e286068fcf)) (q (w 0x5ac202c64d0809 0x1934002859292d7 0x25be0b6844892db 0x20724b8c4430961) (w 0xab41b043898712 0x1f8419e83350162 0xafc150807a92e7 0x25d618c86e0857f))))) (q (q (q (q (w 0x1bd44bbc3851159 0xe141c849798de2 0x15fe326857e92f7 0x25f60d181ef0421) (w 0x27a4bfc3e70d7d 0x260619e83350162 0x121a069c0d3040d 0x26161708983921a)) (q (w 0x1b2c1c2834b07ce 0x261e36786d30d92 0x15ba14bc2a5052d 0x1f3446f42a5883e) (w 0x2a24c5c9311313 0x1c446a81d506fe 0x135409482890136 0x1d04287854705ca))) (q (q (w 0x4dc16981530f76 0x114c22a823f01da 0xe1c45687ed0726 0x16bc2b385b307c6) (w 0x1da42d48503105e 0x1fa42d8857b0ed6 0xa043b440718696 0x2a640f87e88137)) (q (w 0x4de41687cd1261 0x12ba06dc0db0f75 0xb7c2834153886e 0x40c00541d58016) (w 0xac04742df8202 0xb96066809e811f 0x1f363b185bf1035 0x104632684c50821)))) (q (q (q (w 0x190e32686430929 0xd541ab85990a55 0x142a943558c9a 0x59c09747ed8c9a) (w 0xcea097c3d707a2 0x254c3d4481b869e 0x204c433481f882a 0x106447f44a7894e)) (q (w 0x1d8c1cf839d0576 0x6540e8851b105e 0xe142cf820f014a 0x18cc2fb81010d86) (w 0x41a107c1770cbe 0x41e1d283a102d6 0xb920b5c31b0d55 0x142aa45f78162))) (q (q (w 0xd2c3f448ff8c9a 0x1cc0d9801292a7 0x232449e8930931b 0x53c0a68192931f) (w 0x1cb40fa86d2829b 0x1f9e1f187e69323 0x19341b983751091 0x212632688489327)) (q (w 0xbf245ac3871169 0x1024cac077016a 0x265e3268353069e 0x10140028025074d) (w 0x193403143a78c9a 0x106326804080c7 0xb2017c64d005d 0x1934036402d8c9a))))))) (q (q (q (q (q (q (w 0x1f6326807c80db 0x432073c64d01cd 0x193413c410d8c9a 0x1016326884284f3) (w 0xaaa14ac64d0529 0x193400242ab8c9a 0xfe632683f8800b 0x78a0f2c64d03c9)) (q (w 0x193405b41e38c9a 0x135e32684d6816f 0x1662295c64d0a55 0x193429d45998c9a) (w 0x1d4e32687528a77 0x24e2326c64d0e9d 0x111c258474f827a 0x210e03b85d0888f))) (q (q (w 0x166249cc3e710f5 0x126424a899987fa 0x26760bb88fc9337 0x18924cfc4c509ad) (w 0x24c2271c41f09c6 0x16624d0c7f70806 0xd6624b849506b2 0xd624d1c3b5109d)) (q (w 0x1024ccc2791332 0x24ca0eec1df03ba 0x5240c44427884e 0x14ba08dc11d0236) (w 0x4760e982110f1e 0x142c0e4833f1181 0x62600285a08293 0x163a3c7c17710c9)))) (q (q (q (w 0xcfc17d458f800a 0x230648881c890cb 0x85204bc097112d 0x3dc0c940db81b6) (w 0x244621d84b4912f 0xb1616288450675 0x79e0f383ff092d 0x15b21c4c38d0711)) (q (w 0x1dfc23b49338aee 0x334043477f90ce 0x269615883d0819b 0x1aa435388590d49) (w 0xc7433749a78d3a 0xc5433649a98dda 0x1c0a4d4c9a90616 0x1c224d5c6f50616))) (q (q (w 0x138c390437d86fa 0x99a4d6c72d0e32 0x1c1c392871d0f9a 0x23d439649af8e66) (w 0x26c61b686fe91eb 0x129a448c8910e65 0x9ac42c44a78202 0x1bac393871f0c16)) (q (w 0x1ba44d7872a84d7 0x26be04485d090b3 0xce2421c84305f9 0xb8435a49b386e6) (w 0xb8438149b58d6e 0xe341ce49b78dea 0x1b9c18887049373 0x2b404f46e7863e))))) (q (q (q (q (w 0x26f607586be9377 0xce606b80cf0671 0x21ba4dfc4e71339 0x1cb40bb840d03a6) (w 0x1c7c36287270db2 0xf4a4e0c6970e66 0x26c24e1c16d02ca 0x128c25088f5082a)) (q (w 0x1a1c207856e938b 0x1a7c36486f50de2 0x1dcc3ab49c78de6 0x1abc30581010ac6) (w 0x1ccc38f87270e5a 0x204c45247578d2e 0x1c941ee872a9393 0x227c48049cb8bfe))) (q (q (w 0x273e191867c939b 0x274606b80cf066d 0xfe01e803f03d5 0x7ae13882a901f1) (w 0x1be24e9c5cd01f1 0x3ac394431b8636 0x11bc255837893ab 0x5840b6805503d6)) (q (w 0x16c449841eb80a2 0xe440ab8569136a 0x211c11d85ff130e 0x1c1c170878c936b) (w 0x1c7439586ad0d2a 0xeec4da87250df2 0x274c1018737075e 0xde419a49b580a2)))) (q (q (q (w 0x26d402880550fc2 0xde24dac7e10676 0x275e02889d380aa 0x1f8419a81eb1369) (w 0x274c255849483d7 0x1443f081eb066a 0x1cb41c3895483d7 0x1bec39386eb0e66)) (q (w 0x142e68250936b 0x26cc00280228b9b 0x8243f087490b9a 0x8e0f587e10672) (w 0xbf20f5c3b11269 0xb1406787499376 0xaa40c340238046 0x8cc129418784e2))) (q (q (w 0x27364e688de9367 0x1baa4ecc26f1365 0x9ac39649db8622 0x8d4027426b8e66) (w 0x92437349dd908a 0x278602a820693bf 0x1b1c36782670da5 0x204c40149e38d96)) (q (w 0x1bac186870893cb 0x1a842e2868893cf 0x1aec20a86be8b8b 0x1aec3b8868093d3) (w 0x1c7445286948ee3 0xf42452c7250d5a 0x173419d49eb82da 0x18b419a45cd8fc2)))))) (q (q (q (q (q (w 0x1f8419c89eb0b9a 0x1cbc4ea871a8673 0x1cec02645cd8e62 0xcda4eac02302da) (w 0x142eb47498e92 0x11fc0da820693db 0x1d2425589ed0b22 0x27444ea874b000a)) (q (w 0x4ba3a5c0230672 0x23ec19d809f0076 0x4bc124801e825f 0x8c19c89d10e96) (w 0x8c19c89d10e92 0x2c4067809e8047 0x4be04489a88163 0xd8404380b9016a))) (q (q (w 0x21e058833d01ae 0x1f9219cc0b10679 0x211c3f243619396 0x1bcc18787008e97) (w 0x9cc3f080868fcb 0x21e01182ad01f2 0x12ac4e8c599092d 0x82406b89d293ab)) (q (w 0x27564ea80d713a7 0xcf24f7c4c5110d 0x1f84058808713aa 0x1ca2043c023055a) (w 0xcf24eac72f115a 0x14442289f1813e 0x8c043835300aa 0x33c422833c93e7)))) (q (q (q (w 0x211419c49f580a6 0x130421b891693ef 0x16c42438200886f 0x272c4ea83910ad2) (w 0x11141d9893493f3 0x81c21b89f9108e 0xb1c4f843b3867e 0xecc10384bf095e)) (q (w 0x9bc13889f313ee 0xd4c156823b049e 0x27d4011899706a2 0x8d419c43b3810e) (w 0x211a1d9c0230766 0x11bc4fc44378752 0x27b44c9493582c2 0x12b425580d7126a))) (q (q (w 0x6e41e0493586e6 0x11bc02682490752 0x1a4fbc47f02c2 0x25b412783b5115a) (w 0x10dc49a89f7000a 0xdcc4ec87a5030e 0xecc06b84ab095a 0xd44156833f0476)) (q (w 0x245a043c023010e 0x1d2c42c43b38992 0x3244d744379396 0x21c4fa82088957) (w 0x23ec19c474b93e6 0x35c04389d28f4b 0x1d7435540878e96 0x1e6c23b86930e36))))) (q (q (q (q (w 0x1d4434a474b8a32 0x1d46356871d0e5e 0x270c10380d30955 0x245a069c42f079a) (w 0xbe44cb80d30982 0xab4217873b04a2 0x21c3d2827104e6 0x1f8419c40d38046)) (q (w 0x259c4bb80068957 0x24d6167891792da 0x26be02589c3040d 0xebc49a8441122d) (w 0x26bc10282031096 0x236419f823b01a6 0x9241a88271055a 0x8c04387a50956))) (q (q (w 0x12c4e1820881a7 0x1e94255824901a6 0x12069c0870046 0xfd2104c0150c5a) (w 0x35c104801f095a 0x8c069833313d6 0xb34002401f810e 0xccc4f5801f0e76)) (q (w 0x8c04380d301ae 0x1c74133872a803f 0x8e39286e90e0e 0x19b2043c31d0cf9) (w 0xa4c19c40d38642 0xce600881928413 0x81c255c4bf0f41 0x1ada48bc04b0f4b)))) (q (q (q (w 0xb3422649358ffe 0x1ada4d7c33307a2 0x274e35989c38622 0xb3e1b98441059d) (w 0x1c824f5c0d713e9 0x160c22a872b0fd2 0xe442b485650b62 0x1c8c1c389d493e7)) (q (w 0x27d64ef873693ab 0x12924fbc3b5049d 0x107c39049f9908e 0x103c38b49fb8e32) (w 0x215a4fdc9fb082a 0x21124fec48b0fd2 0x27fe19a874900a6 0x1b5c0d381ef0ea1))) (q (q (w 0x1b0c39786950d5a 0x28061a880148ea3 0x280e35e81f10da1 0x23ec12782ad0669) (w 0x1a9c31a8600940b 0x1ab420f87468c6b 0x281e361871d0e4a 0x23604880c70119)) (q (w 0x1f82063c03d1165 0x26ea504c33513fe 0x7f434f40d181a2 0x1c0450187a69417) (w 0xcd4068833a9407 0x1b643ff86ca941b 0x283e50682fc8fff 0x1a623a5c74b0b79))))))))) (q (q (q (q (q (q (q (q (w 0x26ea508c6b103ea 0x27fc16282fd06ea 0x22ce45983349427 0x5412887e1007a) (w 0xb1e1638844942b 0x27fc16280d105f9 0xf4c0b1837081a3 0x5cc1ba84a912d2)) (q (w 0x183a21ec911087a 0x93c502881b007a 0x110c16449ff91f6 0x259c4a6858e8593) (w 0x17f4352458f92da 0x59c1eb494d8d76 0x7bc3644a1787a2 0x7bc3544a198d3e))) (q (q (w 0x21b43764a1b8da6 0x1b2c0f785c490db 0x1d0a2e2c6b70d42 0x7ec09385d90c22) (w 0x7240e581ef03f2 0x1b3c48f868c83f3 0x116c09d845283f7 0xcec1b988448277)) (q (w 0x22f436945d9866e 0x22f614889428e87 0x4b6096817b02a1 0x24d20bdc2911289) (w 0x1bea48fc7ff105a 0x217439848c5918a 0x1b0c1a586b490bb 0x230e46186c4926b)))) (q (q (q (w 0x19d24a1c3df08a9 0x1c94368868f1202 0x204c50349458d7a 0x1d0c24f48a5914a) (w 0x142c3694a0791be 0x121c42b83df0d7e 0x4044294a1d8916 0x11dc0d588cc90a7)) (q (w 0x26264c4850a919b 0x1bb2214c4290e0d 0x228645086dd0632 0xc2c37f89770e05) (w 0x25e437c4a1f911a 0x7bc3524979943e 0xc5c3334a1f8d9e 0x17c2510c6b30d6e))) (q (q (w 0x155c511c00704da 0x1554026804b0b2e 0x9c413780d1059e 0x23dc285426f8776) (w 0x1b4c354827190a6 0x256a167c9770d22 0x1a3436786a507ce 0x9bc19f82cf0e32)) (q (w 0x9be1dd823b0aa6 0x68428c8531041d 0x9bc2c9420f83de 0xf415688b284df) (w 0x9bc167c8fb049e 0x206c1ba809e84df 0x27dc23088fb007a 0x212c50a826f076a))))) (q (q (q (q (w 0xc5433d426f803e 0x9ba2abc7070aa7 0x1252137c84b0956 0x212c25b80b7002a) (w 0x9bc1d782ce802b 0x26ea00ac84b002a 0x2834162884500a6 0xb3e40a819c84df)) (q (w 0x159c27386071289 0x165e45285bd0b82 0x1ab42b7c4150add 0x1c7439586950dae) (w 0x13c025858e9037 0x23de00a88a5809a 0x280c302841f1361 0x283a2cbc597123e))) (q (q (w 0xed44fb82ad11f6 0x23de4258a1511ee 0x285447b83af13fd 0xc2c37f484b9096) (w 0x166415188b291ef 0x212c500849b03d2 0xf4450b844c8547 0x1c0415286a0889b)) (q (w 0xa9637f86890d96 0x1bca3fec7fd0c0d 0x7d4352484b8696 0x264435449458d9e) (w 0xf7c328888092b7 0x25de04889a88ca3 0x264639187fd0e5d 0x1cca4ffc9fb093d)))) (q (q (q (w 0x1b9a500c7270ffa 0x1f343dc43b98772 0x1b8c380872113f6 0x123e6c7170e4e) (w 0x5ee469817b142e 0x280e35581f50da9 0xea24fac9f50545 0x1b620b3c16302ce)) (q (w 0x1b143998a0103a6 0x31e06380f88753 0xa8c11a817b01a1 0xea62cb83a89403) (w 0xdd425884390009 0x2804063459786e6 0xa8c11a89f5076a 0x272c4238390818f))) (q (q (w 0x8ec4ff85bd0ace 0x8cc11d81eb0eae 0x28061dd88a08eaf 0x112a4f1c9e30da1) (w 0x28043ab4a15859a 0x275c1b18a1501a2 0xa8c11a817b13ea 0x284c07c40c7818e)) (q (w 0xf62ec860f007a 0x9cc12480cd025d 0x283430780ab007a 0x8d40bd80c70bb2) (w 0x234c00b403d8546 0xf0200bc49b0676 0xf419a40c783d6 0x5e1518235002e)))))) (q (q (q (q (q (w 0x1201ec9df0545 0x3361b98375088e 0x1b8434e88530d8d 0xc44097c6b30d0a) (w 0x16f40bdc5190b8a 0x67c47c833b923e 0xde406582230326 0x102c23181450286)) (q (w 0x1cec3aa88bd0bde 0x27dc1d58333003e 0x3e44cb82f9076e 0x5c4fa82ad076a) (w 0x1fec04483a8888f 0x8ec2238061106a 0xd4c1db80310756 0xed407c835105f2))) (q (q (w 0x111e00b89f5055a 0x27dc22384bd0b2d 0x27d400b82ad003e 0x165e39d82a2888f) (w 0x9ac3e689fb0151 0x17d42cb884710b2 0x111c1b1833f0476 0x9ae00b82a30492)) (q (w 0x165e11184790439 0x25fc1f389890da5 0x16ec3c888db090e 0x165c2ecc8f9123e) (w 0x5140a083790196 0x1cec3aa88bd0816 0x111c1b1833f003e 0x265c151824913ea)))) (q (q (q (w 0x28540f545ef802e 0x111c4fa826b0bde 0x275c00b82ad11b2 0x17d44d7875684d7) (w 0x94407c83bb075e 0xd8c15689d704d6 0x94622389f5002e 0xa920f1c4c503c5)) (q (w 0x25da135c9c70616 0x166423c81510322 0x78c3fd81350a76 0xeec1d789af0262) (w 0xd444eb80f904e6 0xab4128806d06ae 0x64622389f5002e 0x211c45584a5091d))) (q (q (w 0x1fec0e7808b1396 0x3dc41b819300c2 0x141e082c90372 0xcfc11d80150492) (w 0x27d41ba83730666 0x5c4cb82f906a6 0x236a030c4470322 0x9462b485b1090e)) (q (w 0x1af436884e712c1 0x18d42da868f0e42 0x236c1288a1d0c02 0x93c4e580cd097e) (w 0x1841d783b1087a 0x5c156833f0476 0x276400f89f5088e 0x25e2030c19106e6))))) (q (q (q (q (w 0x8ec03080f9075e 0x111c00b82ad067e 0x12dc4e8406193ea 0x5c156819100c2) (w 0x4044d6406193ea 0x33634887190d52 0x3e20c8c14507ad 0xebc07c4251876a)) (q (w 0xb260e986c4854b 0x147c48f81cb0d89 0x72e24585a90f02 0xb2648f82c90ffd) (w 0x1a3438f8945032d 0x20442e2812f1056 0x1e4c16485bd0a32 0xcec39943338396))) (q (q (w 0x2240c9819f0666 0x1417280c50b2e 0x118c09081450286 0x1d5450b840b0862) (w 0xd4c19f801f0e76 0x27dc1a8899705f2 0x5c15683b70062 0x23ec030833d0126)) (q (w 0xea2199c03d076a 0x61c22780890766 0x27c0298051018a 0x8ec19e833305ca) (w 0xd444cb82f906a6 0xed41db803111f6 0x22601e8061002e 0x27c029844d086d)))) (q (q (q (w 0xa8c11a8249067a 0xd441a9833f0476 0x22603080170112 0x1d540a281430325) (w 0x27c02980510892 0x11e400a8235067a 0x2242598461096a 0xd4c17c8997007a)) (q (w 0x560308017003e 0xf634381010d3d 0x26e2044c2d70db5 0x1bfc38086a10202) (w 0x187446141438d12 0x540308972830f 0xb9600a87368547 0x158c2c6826b1189))) (q (q (w 0x5440778847072a 0x113409a81310b32 0x8ec04f805300a2 0x1f8419e835700da) (w 0xab407c83bb04a2 0x78c0308015002e 0xb943ac82a305ca 0x56030801f0546)) (q (w 0x31a07cc38713e5 0xeac1d883af0896 0x72c3db82c8818f 0x165c2ec88f51122) (w 0x102c09081450282 0x7c063873b0eaa 0xd444cb83ab067e 0x144029809311b2))))))) (q (q (q (q (q (q (w 0xcf4127809f018a 0xa941a988fb00c2 0x27d41d78017055a 0xe1c31c40c7802a) (w 0xe5c0778151039e 0x16a42b3851f0c6a 0x272c50e83610b5e 0x1b5c0bb80f88397)) (q (w 0x72c39286950e56 0x12fc20581351396 0x244425984b50262 0x24c04f8051018e) (w 0xcfc00f823b067a 0xd4c1d888fb0756 0x1841528351132e 0xab400a89f5075e))) (q (q (w 0x200c3914017802e 0xb74288401f8e36 0x31e4cb830080c3 0x113207cc7d10941) (w 0xa4c11c83d10596 0x4d61b981528263 0x25120a9ca030e61 0x128c24f895b082a)) (q (w 0x31e03c80c68397 0x1742128c38f0735 0xa8e39b826b8e72 0x1aa2152c1d30f1d) (w 0x1a7a164c6bf0e8e 0x5ae4fd874702d6 0x1fa419f809b0669 0x1c0204dc5770f22)))) (q (q (q (w 0x5c17d42dd8626 0xc1c118825e85cb 0x150429b82318572 0xae407f801b09f6) (w 0x200c320894b0186 0x166c08087630f02 0x1dfc3cc859d0b46 0x1c1a183c41f08ee)) (q (w 0x200c0878303116a 0x8c426e43338c4a 0x7406184fb0a82 0x151c29f40c38572) (w 0xf94117825f0512 0xc0c0618159054e 0xdec3f440c38572 0x30a0acc7911122))) (q (q (w 0xccc2b185690aea 0x15b42dd88031296 0x211c134832702b2 0x1ce418d40c3883e) (w 0x22d41ca867b0476 0x138c2de810f0ace 0x5660d7841f093e 0x211c0ac86410185)) (q (w 0x1ce436440c3834e 0xe54365823b061e 0x138c2de810f0ace 0x1f433488e3093e) (w 0xc1c0d581af0186 0x30e20f884704d2 0x43e46683510fbd 0x29c15b8545125d))))) (q (q (q (q (w 0x1fac3b4829f027a 0x159c05488b50c0e 0x16ec2bb87910b7a 0x43c33140a9893e) (w 0x1a5403e8683035a 0x20443cd88030152 0x22ec24f87990b7a 0x107c06185cf0c7e)) (q (w 0x2512061c3c3064e 0x7dc0ed410f80fa 0x128c212842703fe 0x136429384eb093e) (w 0x56639c8672827b 0x11dc17a81af0de2 0x29c09e85bd0f36 0x1fac079823b053e))) (q (q (w 0x1e4445a86070fd2 0x17a431186550aca 0x11dc0d386a4814f 0x1e6c4a7413d8b3a) (w 0x128c36785bd035b 0x29c38e810f00fa 0x30c34689b1027a 0x9141f7839080fb)) (q (w 0x8ec40c8014814f 0x1ce419186748187 0x43e2ce85650186 0x1a3c23b81a70d4d) (w 0x211c03e87e5021e 0x7400d839e80fb 0x3fc2158866821f 0x4f615a839a81ff)))) (q (q (q (w 0x6be180804b1375 0x7de02d805d0429 0xa8a0ffc3230c75 0x265c02b422f802e) (w 0x8c61fb829500af 0x1f603e8737045e 0x29c144c73d0fe1 0xfc414440a787de)) (q (w 0x1f439a42899196 0x7a135c01704d6 0x17cc054849f1026 0x1c6c391841f0cb6) (w 0xa9e1a882fa853f 0x67c0f6874b0bf9 0x77c11282230d56 0x1ecc13242b78d82))) (q (q (w 0x1e042ae854d0706 0xa242d485b309da 0xe143f8834b014e 0x29c02b86f6814f) (w 0x262c36a82b701b2 0xfdc14a80a110ba 0x17cc1e1826908a2 0xf6c349871b0cb6)) (q (w 0x1cbc135846708ca 0xa7a050c07d0d82 0xc9c39780a110ba 0x166424c407d80fa) (w 0x1f41ff83fd00da 0x51a03ec26b08ca 0xee403e40a18526 0x29e0db867880fb)))))) (q (q (q (q (q (w 0x107c24f80a913c9 0x2a62ee86490dc6 0x46206cc36d0db9 0xc0208cc1b101ee) (w 0x43420280af058a 0xd4413c87c1092a 0x51e0a68014815f 0xf5203ec07d017d)) (q (w 0x1c1a132c46f104a 0x1be2135c70301d6 0x265a13cc6f501d6 0x1f7c03b8739028e) (w 0xa2618986fe828f 0x1734144831304d5 0x5344cb429f80fa 0x2fe14f80be856f))) (q (q (w 0x9da14fc3550c85 0xabc15142b980f6 0x125424c8599058b 0x2fc03e84cd0cba) (w 0x464096810885eb 0x1b424880f702fa 0x392096c29f03c2 0x4b424d806300e6)) (q (w 0x1ce0d881e10056 0x1b41ab80f70671 0x3960d881e106a2 0x64c50682930011) (w 0x15c39b412d83c2 0x39424d806307f6 0x1f41df83bd00e6 0xc0e05f82f503c2)))) (q (q (q (w 0x58c10f849102a1 0x5f408c810902d2 0x6c40f0806d01ee 0x1f8411b82768213) (w 0xb140204119857e 0x464004415181ee 0x5440c988b300ee 0xac084849b10c2)) (q (w 0x176c004c1e10362 0xef41df82f50606 0xa7a08cc0bf00fa 0x20bc43b4151899a) (w 0x16f42df85671022 0x1c8c1ee86c1105a 0xe1405f86d502a2 0x46438d8729082a))) (q (q (w 0xef41df802b036e 0x21744ff416380fa 0x3bc1c985630f02 0xafe1ed871b070a) (w 0xa042dd85770f0d 0x22cc03b816b058b 0x218415f81930d82 0x1cc084849b0e46)) (q (w 0x6dc015816303c2 0x105405f83bd077e 0x46438d807d0e52 0x1f40a880be80e7) (w 0x24bc2a485068213 0x1d3c15a81518016 0x203c1e48453053a 0x139c1c88393003e))))) (q (q (q (q (w 0x159c4088577105e 0x16f42dd85bf0b82 0x1aac0a981a31296 0x1b5438d8415070a) (w 0xc9c084872307ba 0x1f439483bf0216 0x7e08c80730cf2 0x1e0436087470d55)) (q (w 0xf6c07783930ac6 0x6c409681e10936 0x22cc16287468213 0x1c8c43086c10d56) (w 0x784072849b0212 0xe1420a8073003e 0xefc08c871b0e52 0x13200fc0bf00fa))) (q (q (w 0x152428940738526 0x55422a40e5925e 0x1d8c417841910ce 0xef400489ce8213) (w 0xefc17a83030e62 0x2605f801f00fa 0x7e35b82110d95 0x5c03ec7390bb5)) (q (w 0x10208cc737017f 0xec063405780ae 0x1cdc1188118818f 0x4b64dd83008233) (w 0xf8c49889530d91 0x54e4fe89351096 0x2fe39b8465017d 0xabc03b814d080d)))) (q (q (q (w 0x562ed819f002a 0x27f419f87df0bb5 0x55608c859d0f22 0x55423b801500f9) (w 0x5639b82010232 0x1f604f80050f15 0x540aac0af0e6d 0x46416e4015817e)) (q (w 0x466402809a817f 0x2426084390c79 0x4641b9837513da 0x2400a84c1017e) (w 0x5426080af0402 0x67c0a340158012 0x542ce84770bb6 0x6bc19b40158e6e))) (q (q (w 0x30c432850a817f 0x1c6c1c285650f22 0x1a4a061c0150e5e 0x30c28b88530772) (w 0x5436a871b0d56 0x2122061c0150d82 0x214c3554163826a 0x6be21c84b082d7)) (q (w 0x1cda118c4611326 0x80c0b140c38186 0x30c2608015040a 0x30c26082310012) (w 0x55200ac0150012 0x5600a80090972 0x26ea061c12d066d 0x4b619b8301019e)))))))) (q (q (q (q (q (q (q (w 0x55601e81950d3d 0x2ae06280ab013d 0x58e42987650fdd 0x5ac38d423184b2) (w 0xabe1a9809e82d7 0xa44004844107a1 0x171c1588334856b 0x242208291056a)) (q (w 0x23c2ed42b5802a 0x133c047c2190436 0xac2ed421980a6 0xb0c165821b84ee) (w 0xefc0048219096a 0xad42008017077a 0xac4054219802a 0xafe49886d2856b))) (q (q (w 0x215c1e4840d0d7e 0xb163c885770912 0x23e2678205011d 0x51413b875504c5) (w 0x24410e82f9029e 0x176c0de802b01c6 0x265c1a7817d00f6 0x38e25a844313da)) (q (w 0x38c49583cf05c9 0x38e25a844313da 0x38a0a2c17d0439 0xef410c84cf011e) (w 0x23e0048015077e 0xd3c03e82030969 0x86400480c306a6 0x133c0478401002e)))) (q (q (q (w 0x81425a40e3802a 0x54267800901c6 0x176c15a839a81c7 0x1ec2d788110512) (w 0x211c19f834f090e 0x30c20080171396 0x38c205844900a2 0x5c10c83bd077e)) (q (w 0x80400a808f0802 0x38e14689a4811f 0x1cda0bec9b70a6d 0x74c369408f811e) (w 0x121c245897f07ce 0x100400b821a837b 0x80622082c30596 0x33c19e83cf045d))) (q (q (w 0xefc100896f13da 0x23c25984af02da 0x23e0048015077a 0x11220b6c38d0c25) (w 0x12a028c05300a2 0xd443a482019252 0x86e04782198e6e 0x1cda047c65d011d)) (q (w 0x27c2117c4bb03ca 0x2782131c053051e 0x2824151428980a6 0x3d2047c21b011e) (w 0xacc09280e581ca 0x1af413386b681eb 0x86e35d86bf0d66 0x1b4435388530d1d))))) (q (q (q (q (w 0x214c348428f8e2e 0x1c6415ac6d30d52 0x1a0440486b08587 0x106443742cb8d7e) (w 0x22dc38242dd82e2 0x8b4037806085cb 0x71c27780ed0256 0x17cc35581ef0392)) (q (w 0xa4c2c840618c5e 0x23c00a80e30b8e 0x24c40f788c081c7 0x7b425a422d83a6) (w 0xc0e1a5898485eb 0x15c10280c50289 0x15e0ee81b10e92 0x1c1402b83030ded))) (q (q (w 0xa34355822d0daa 0x38c19b83350126 0x1c6c1c283bf0012 0x1ca439783e70d82) (w 0x15e10c808f002a 0x5b414e82b302a1 0x15ec093879508a6 0x19440ba8567105e)) (q (w 0x21bc2d785b11322 0xe14397893103a6 0x1c8c1ee871b081a 0x15c36a80e38cba) (w 0x1ca436083bf0216 0x5160478327002a 0x96c0e4820d0101 0xb4c38286ab103a)))) (q (q (q (w 0x13dc2c1845308aa 0x15f42bb85191022 0x24c140816d0af2 0x17cc0a28337066a) (w 0x1c6c206865b0c5e 0x1b5417a872307ba 0x23c360872900ae 0x3d2040c009002a)) (q (w 0x1e540b6876b0272 0x16bc2d885670af6 0x1cbc4ea8821053a 0x10341ee845508a6) (w 0x87207ac7290e46 0x64c4dd8205018a 0x220407781b1039e 0x15ec2b385b10f2a))) (q (q (w 0xcd414087690af2 0x5bc07a833f066e 0xc9c04d858308aa 0xf7420686c10216) (w 0x1cbc10587290e46 0x204117871b018b 0x541df800900ae 0x1841c84057811e)) (q (w 0xb742b3851f0f2a 0x24c40e985af0b52 0x1b04394872f07ce 0x1b5438d8385002a) (w 0x732030c08f078a 0xb9409080930a46 0xa4c3aa81ef067a 0x124437b804b0d56)))))) (q (q (q (q (q (w 0x1b0414f820106a2 0x212436a871b070a 0x15c00484430882 0x38c030c061011e) (w 0x1b041df810b0daa 0xc9c04780150e52 0x5b417285788103 0xcd43a482810dee)) (q (w 0x14438d83850102 0x1ca439183dd00ae 0x186047801500c2 0x4241cd82eb0ef5) (w 0x196c2f987051306 0x20442d8871b070a 0x203c1f384870b5e 0x16bc40880bd0d56))) (q (q (w 0x1ca41f3833f090e 0x2124205871b002a 0x15c00484410886 0x1642040c08f0e5e) (w 0x20604780811252 0x81404084bb0965 0x2422084431092 0x2060308057011e)) (q (w 0x11540b6813901c9 0x97408482450ede 0x55c2b185810af2 0x1634277838909ba) (w 0x79437b870505c2 0x42c00483270976 0x102c38d8385077e 0xf74030820b00ae)))) (q (q (q (w 0x5439480810e46 0x18404080c5011e 0x1c6c00a8009077e 0x17dc19e4009811e) (w 0x8c43434057866a 0x18636486db0d3e 0x2282040c7b9025d 0x24e004808f876a)) (q (w 0x15dc28e8769051d 0x1ab205ec56d0ae6 0x1ba434a86d70462 0x204404040c58d86) (w 0x16bc4fe40818a32 0x38e42380c50102 0xf8c3b487451261 0x1aec38b871d0d9e))) (q (q (w 0x1c1c05e814281cb 0xa0407280e30d6e 0x1f410280cf067a 0x4b419f834f06a6) (w 0x10e422f80170126 0x12cc09a84af0816 0x241db83b5097a 0x1b8c20f86ea817b)) (q (w 0x38e50586b4819f 0x158c20f87730bf1 0x3961f1860705b2 0x50a07ac8930f71) (w 0x107c04d856d1056 0x2a2090c009076e 0xed409080a981b2 0x1c02090c3270012))))) (q (q (q (q (w 0x2a409081458622 0x48600483b5064e 0x5463dc809b0ad9 0x1e44175834d0b49) (w 0x90411e84dd0aca 0x17e4072856d0ec6 0x198431b85fb0d2e 0x1c2436286eb04b2)) (q (w 0xed409087270c2e 0x2f40048847076e 0x39600483b511b6 0x1f14367898f0ce5) (w 0x48623f819f036a 0x4820d8c3110dfd 0x1c7c38b871d07c6 0x2f400480e50d76))) (q (q (w 0x1bc448081588243 0x1ff42da824309ce 0x1b3c1f181d31262 0x1c7c38b86e10e3a) (w 0x5c07286bb0d1a 0x2f409084c908ca 0x2f600483b7076a 0x1fba072c90f0d11)) (q (w 0x1992090c7d51026 0x19920acc66902c6 0xe1418b82590242 0x72618b866282c7) (w 0xc84337416382c6 0xedc443816303cb 0x58e4e180090992 0x1f540cdc8150335)))) (q (q (q (w 0x7f4080807f034a 0x1b74443869d0cd6 0xedc0b186850d66 0x58e00484c9076a) (w 0x23603b81bb0119 0x9641c2831702b1 0x56418a866282b3 0x240428a885282b3)) (q (w 0x1a2436586a10cde 0x3644e6866a8403 0x8040ac86850d8e 0xed44e98031011a) (w 0x240498163076e 0x1a5409086ac81b3 0x1ba43838259070a 0xedc1da80d90d86))) (q (q (w 0xed44f340d98012 0x2f43e580d90df6 0x1fc0cc41218012 0x40433e8573034a) (w 0x1a5c357808d0bf2 0x48438482590e12 0xedc01880d90dd6 0x2f400487cb076a)) (q (w 0x69428c819681b3 0x25340fe86730b7a 0x24c4d886a5011a 0x36435d868d0e3e) (w 0xedc01880bd0f96 0x9e2049c009076a 0x24c05ec26b0616 0x1a7c13686c881b3))))))) (q (q (q (q (q (q (w 0x214a090c6f50d0e 0x1aa40be86d30a2e 0x68435041598d22 0x146418585c50d12) (w 0xf9c4c389310b5e 0xdf4255812102b2 0x24c06c8009070a 0x223c0048a011116)) (q (w 0x58e4de86c481b3 0x5f634382a50d91 0x666404856b102d 0x1a4435489c90591) (w 0x87426542018e42 0xcf40a5847f10e6 0xa4c098818d031e 0xbec4cb88a50412))) (q (q (w 0x24c004873905fe 0x4c412488a48263 0x332098c0930782 0x103439340cd91ea) (w 0x24941cd418f93f6 0x165c0b780cd031e 0x8dc19e88730162 0x98c03d827704aa)) (q (w 0x11fc26581dd114a 0xb406389cb108e 0x5c17d834f0e72 0x24c1e081310802) (w 0x802066c0d90012 0x27044fd881b01d6 0x5bc0da80cc82df 0x36400480930262)))) (q (q (q (w 0x9402782b8819b 0x1eb441381bc82df 0x6940f7883e841b 0x19ec36b86ad070a) (w 0x249c10686c30d2a 0x16b425a82550816 0xcfc1a7816f0412 0x83639c82fb005a)) (q (w 0x1fc080892d0ac5 0x16541c28391034a 0x2342d085550ab2 0x5c124827307b6) (w 0x12d2106c20d0476 0xcf4058809f00a2 0x98c03d8277046e 0x12bc144896e80a3))) (q (q (w 0x1440b7409f8966 0x1ce417d802d069e 0x8342008017018e 0x2404983c1019a) (w 0x98c0c5405181b2 0x31c45280cd8b5a 0x83600483bb0126 0x92c20482f90299)) (q (w 0x23ec5028017066a 0xeec049820d0433 0x542106c0090372 0x1cb43758709031e) (w 0x2a40a8826a843b 0x1f3442c821d13f6 0x24c1068847064e 0x2402883bb01b2))))) (q (q (q (q (w 0x102c48b84b48153 0x248416b833f09c2 0x134003855f0186 0x31c066804b0b26) (w 0x30e00483bb0126 0x12c027804d00f9 0x1bc07681d480fb 0x74c0f7822d038e)) (q (w 0x43c4f189a70ede 0x159c28f800d0436 0x16a44fc856d0b06 0x121c4c182c50b5e) (w 0x24cc0b6400d908e 0x3439587250046 0x98c0c582390502 0x4cc41b807d044e))) (q (q (w 0x42c19f834f132e 0x86406189cb018e 0x2a400483bb0372 0xbec04980d900a2) (w 0x1441dd81b90432 0x3606c80090126 0x8e40880810285 0x14639584150e65)) (q (w 0x1c0a037c3190dc9 0x21e40be407d91da 0x2a647b86f08103 0x200437f40c7801a) (w 0x1c5c4fd809b0b76 0x1c6438f80c70262 0x336006871d0126 0x27ec16b809b120d)))) (q (q (q (w 0xeec10686e10e2e 0x1c7c0638009019a 0x1c74049871907ce 0x51c33940cd801a) (w 0x139c23c81ed133a 0x102c2da84af096a 0x12ac36782a51262 0x36638c83e70d1a)) (q (w 0xeec0dc82190185 0x3435d871d01b2 0x24c06380cd0012 0x12bc2c188328187) (w 0x3b61f384bf0232 0x146433981a30ebd 0x24c40f785af0e72 0x1c5c35280ed0d9e))) (q (q (w 0x1b8410c82d70186 0x1bfc06c83bb0372 0x31c1f380cd0d76 0x1c7404987190012) (w 0x1b44cd400d801a 0x129a049c4c303ce 0x1a0c3a1861d06da 0x30e36c86cb0d36)) (q (w 0xdf2063c30b0d3d 0x214c28d87630f52 0x1a82063c0c70202 0x31e06387090ade) (w 0x1054416838510c5 0x30c063869701ca 0x1a642b786b08187 0x30e06186c50d02)))))) (q (q (q (q (q (w 0x3404984111356 0xf7440440c78012 0x1cb44fd8200819b 0x1f14008814c81b3) (w 0x6d43ec87b500da 0x30c008c1e3098a 0x3404980c701b2 0x2450080a90012)) (q (w 0xa7c008809e80db 0x2403684b70126 0xc743344009801a 0x5c031826e80db) (w 0xbf419b82fb015a 0x26006800906a2 0x11ea006c1b50905 0xe1448640638012))) (q (q (w 0x27e36c88c50a16 0x1cca056c30b0d41 0x1454480409f813e 0x1a1c33686c902aa) (w 0x30e37c86fb1432 0x198a063c1c30901 0x139c464866510a6 0x142c2d785b50a32)) (q (w 0x1a5a036c34b00da 0x1b436c86af04e2 0x2f41be406d8696 0x6ec03680c2817b) (w 0x25f2036c19f0372 0x1fca061c5b509ce 0x9e437d40d98346 0x3b628a80d881cb)))) (q (q (q (w 0x11ea087c2890969 0x130c23d4119896e 0x4ce1ee885e8263 0x1b2433680d90d3d) (w 0x1f0c4d441438dda 0x17410b41478012 0x53c326414d80b6 0x54614c892e829f)) (q (w 0x63a0aac2091251 0xbe4137417d8732 0xee01d898c8317 0x5ba0c7c0050b1d) (w 0x127448f416f801e 0x34606882fa83ab 0xea0bec45102f9 0x12744e2403b83be))) (q (q (w 0x1c244c486ca83bf 0x1bca0f1c4850852 0x142af41e7881a 0x82620681328403) (w 0xde406a80cb02f1 0x32e01583bb0582 0x12f40d740d59142 0x6be0e0893682f3)) (q (w 0x25c2106c9a91142 0x19c23542038406 0x237c375406788e2 0x14dc2dd830d0d8e) (w 0x6fc435421785c2 0x16ac4d180608433 0x482030c6ed097a 0x18603088a10f2e))))) (q (q (q (q (w 0x146434385311339 0x11f433681430372 0x48650c86c90fa6 0x4840cc83bb0d0d) (w 0xf7445086c90d3e 0x1bd414f86f3081a 0x18437c8093096e 0x1b4047848080c3)) (q (w 0x1b637d82790df2 0x1b6c4d480cb0079 0x1bd41b1881f1106 0x24c36486fb03e2) (w 0x1860a3806100da 0x146414787e7025d 0x1b72036c1530b5e 0x9941ed885b0606))) (q (q (w 0x12c4103816102ca 0x1b61a5806d085e 0x1b4062c0c50e0d 0xdcc2d584bd1346) (w 0x24c25e814706ea 0x236c10b81e280db 0x27e1a5809e8243 0xb8404f88630c31)) (q (w 0x2054429409f83c6 0x1b5c35686950c32 0x484065809f0e66 0x1b404983631352) (w 0x9b4344406d828e 0x56418586cb0d42 0x1b444688a10f2e 0x27e0dc886a8127)))) (q (q (q (w 0xf7436e81990d12 0xa7c380840d0412 0xc2c36587030d42 0x24e0368093096e) (w 0x26a2065c30b00c1 0x1464429868901aa 0x1b2c35081cb0b7a 0x51c1b180cb0e12)) (q (w 0x222c030806d0126 0x18605483850152 0x2f2036c1af1351 0x2a4255820d0022) (w 0x31a008c73700c2 0x5c422a40618776 0xb5c41182668127 0x96c12840a9881a))) (q (q (w 0x31e07286f0817b 0x1c9a042c1a30109 0x1c7c39686eb0412 0x35637d80cb908e) (w 0x39619e8297066d 0x207a090c3190d39 0x1afa01ec0e3007a 0xaa403d40e38586)) (w 0x97c27d04f6 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725355524),(2,113262785314974),(3,16107716720),(4,128108541493467),(5,1315075283132653602),(6,140754200363201),(7,1589385),(8,15436832980),(9,846777896559509652),(10,1117025214377279707),(11,129758010237125),(15,96721149681891875026829337),(16,1720444884026613847),(17,8539473868596352996704601762488418),(18,1630402),(20,89464679944441726964629529),(22,11275534473),(23,13423018121),(24,13423149193),(28,15089778950057228369924),(29,106114147655833),(30,64079267117603394664775764),(31,138552223989949),(32,13691617436),(36,14351918195407746891782),(37,1589407),(38,1589423),(39,1695938),(40,9372081028500267327591),(43,122060489179287),(48,136902687924377),(49,1153058409241362651),(50,1080961229026328744),(51,77380144857964063674138800),(53,1270064574820999191),(54,1121528812595126465),(55,131954818023509),(56,2535581008154745324392071835992068),(57,129207314768047),(61,131955422773452),(62,16107765872),(64,4746608791865785890963264035782715),(65,140754468577483),(66,688320656146126612370754297874),(67,139648178307157),(68,954873079749312593),(69,959367886438342806),(70,136903493099656),(71,136905372803284),(73,13577312605488510672943),(75,15121510078609214046209153087049875460),(76,15121652085187000624538223610226065412),(77,15385584476995955048555),(78,119860995530845),(79,140754200109225),(80,1071985918628880557),(82,11806208975238511067165),(83,1116994423755833368),(84,4169450608248899690569),(85,1319067),(86,696374),(87,1153060609002791125),(88,14832623771),(89,7084378473507591471240),(91,140754468692181),(94,1612349146651091011),(95,8191345281055881461954),(97,14056981969858187419673),(98,76169706198134617581346914),(99,9372081028507381694548),(101,76775645036653103243313237),(102,13577312605488443564073),(103,9371999941715869622344),(104,128657626194133),(105,116558433779785),(106,76775645036653104049225854),(108,11437373174605591011353),(109,3568273052854499934299202544631279802908721156),(110,96718677547953526690521113),(113,11438062316067214393456),(114,8634076146023695663258),(115,139101912703165),(116,7084378472408079827080),(117,69827377897575),(118,11843201544227201146905),(122,4685968447312663076937),(124,4686036005156035461182),(127,1612358492499599401),(131,127558852591784),(132,1914091971288031279),(134,139104396091548),(135,1148548761763045568),(136,10920765256401179451430),(138,1333096278779002897),(140,140204713124072),(141,594281343638898662748470952072),(142,37782289463146641447387161),(144,13422469174),(148,1342104578082299938),(149,1342130966160039973),(150,8191345281055881461951),(151,8855482103757322895496),(152,139104932995304),(153,4169459615447818870857),(154,1153061708514418895),(155,4686036005156035239995),(157,1657386792661942317),(158,13208364209366475874383),(162,15704342601),(164,7708093142835769205414487828955195),(166,1441187618913452049),(167,15906611389),(168,1486237360290619461),(170,1058467972921188543),(171,59380205240388),(173,1459212463790161989),(177,1144046255136890938),(179,127006881996971),(181,93700901641088210332770345),(182,13355951675504417628234),(183,1080976074245439682),(185,1153061708111863998),(188,1148554810351927471),(189,15533194447941786730552),(190,1144042955796766823),(193,121506840690840),(194,864788446912544936),(195,139650862145595),(196,113261375897686),(197,1053962723623739541),(199,76776087785532470439821470),(200,1062978718233239725),(203,93700237206988899412795433),(205,14130485214428430385174),(214,231455318351913),(215,1121528811856863385),(216,15435874377),(222,1711499812682047580),(228,756688306121023528),(234,210019606847598),(238,13691789501),(239,1720507014486941758),(242,10201251913),(243,8634031051746929598548),(245,9187550533527279288494),(251,1441187619047669777),(252,427426556495008514277295351661830611288080),(253,6490940583621243767063377816780832),(255,10201538577),(256,927851486079336520),(257,1153061708111552687),(263,6308453345996339169626806790053929),(264,96718677547956825963823129),(268,1153058407294967977),(291,314470926191660839755829436457),(295,112163609419970),(297,113263121064130),(299,4685936919366223913033),(303,12027664488512367419458),(306,5192893617573557370555400063418538),(307,13208377722364716834889),(309,1135039056016367702),(310,37783101291024319775170601),(324,13893107903),(327,93700385132293735796523067),(330,132507057873052),(337,2031812),(338,37783101322573157069447209),(339,139102919499972),(341,139103053717676),(343,995415928467603611),(346,93700606322072636573409339),(347,8744752106866795282580),(350,210015244378174),(351,114856808165305007630811195),(355,131407344656581),(357,111230030706484759472472122),(359,1724912745834659862),(362,202317723713613),(367,10773362440047520178213),(371,1769969080590188548),(385,563009333626593365),(399,1638521),(428,140754468831445),(439,210015244263455),(440,1071983718733037726),(452,508965588677836870),(453,16643710983),(467,8781695141206715383966),(486,1148554810352320734),(502,13577366650333440778285),(506,8781708647608557986005),(508,1153060608600146113),(512,138554573168874),(513,3121521),(520,1139547610694770881),(538,1085495069048881320),(569,28991832146),(597,17114800321),(616,14351864145614343290884),(617,563016481123303480),(618,14499438098204019703812),(619,1153060608600088769),(621,14610163604140780027908),(622,28454961234),(623,15089787958356128956422),(624,4612194985665668808784),(626,3481897),(627,3547457),(628,126457663250629),(631,28253634642),(632,28723396690),(633,14942204997467551956996),(634,3514715),(636,1582216129875072045039775274549252),(637,14610172612439680614406),(638,1711436585461358651),(639,3252503),(640,3219739),(641,3383643),(642,3252517),(644,3449129),(645,1711436584052072507),(646,3186987),(647,3219755),(650,2629943),(652,3449143),(654,3547447),(656,3416379),(658,3416411),(661,1153060608599883932),(666,1720444882751332411),(667,27985199186),(675,3219787),(679,3449173),(681,138548666662999),(683,16912679036),(685,34156139324222143325405216),(686,3514721),(688,2892097),(690,3416421),(691,3449189),(696,136905372541112),(699,3416427),(701,3481963),(703,113261375897751),(707,4685981961960506974281),(708,136904701313193),(710,27716763730),(719,11806208971939909074975),(723,34155954726159423440871465),(731,3137905),(732,96718234826097957422948393),(737,136904701452472),(738,11438017259178608476216),(739,9298240007917838893258),(740,927837191354384408),(744,2031768),(745,76171182144862936817508547),(747,1589369),(751,1071986469458288813),(753,11438116338367457591334),(754,140754199847065),(755,119855156797526),(757,92369177813049),(760,113261375897654),(767,131957099831405),(768,195720318378052),(770,210019606847582),(773,13135225823437870047300),(784,1053962167961600093),(788,1148554809680863401),(790,15772410063),(792,122606352302232),(801,140754468823260),(883,2031816),(923,2031828),(924,14295793817),(927,4685968424769855873062),(928,14462598659850004201478),(931,1720444884026351671),(934,14647124667723489001476),(936,9298276032313925369980),(937,16711622793),(941,16711999657),(942,11437445230550160171049),(943,11437373172956122243097),(944,140204444623017),(945,3481959),(947,33249408106538926386634790),(949,1630365194897940522),(950,2711877),(952,13209012799739687927866),(954,136905372795073),(955,38387564232380472663433271),(956,3088681),(958,3088753),(960,3383679),(961,16712007849),(962,139104932602040),(963,1630365194897940554),(964,127558851878951),(966,4169446102448839516201),(968,3416445),(970,1603350194404778020),(971,16711753897),(973,3449209),(974,140754200436937),(975,959377232891216025),(976,17181909185),(977,139104932995303),(978,1148554806996353182),(979,210015244443710),(980,1612358493171146790),(981,196819494158374),(982,196819964190790),(983,1612358493171146822),(984,1071986469458469059),(989,279798931323641768027426439172),(990,77682855991273379860054185),(991,17047437407),(993,16712007833),(994,17181909145),(995,1720444882952658999),(996,1720444882482896951),(997,1148554810352296158),(999,16712007737),(1002,1720444882482847799),(1003,77380661380308926490812592),(1005,15435849814),(1006,126458065084500),(1007,14765695129),(1009,37726237701609613682603340368872850858710633857028),(1012,208915598762076),(1013,208915598762044),(1014,113261375897658),(1015,13208332681418425950249),(1018,495452589362962473),(1019,1657386792527667248),(1020,1657386792662171721),(1026,140754602934383),(1027,1720444884228071518),(1028,13577312605488510672937),(1030,89464679908407982143356936),(1031,1612349146650828835),(1032,3449191),(1034,3137847),(1035,13208364209366475661353),(1037,76171182108810497278075004),(1040,1711436585461702748),(1044,14630469717),(1045,1612349146651091017),(1047,3481969),(1048,3023169),(1050,16712081601),(1051,140204444229816),(1052,1153061708111864030),(1053,13577312604387119996969),(1054,1148557009912447198),(1056,572011034853433406),(1057,16644800725),(1058,128656686538949),(1059,15705358435),(1060,1117005968963780728),(1062,140204444623079),(1063,140204444623080),(1064,29621892683356498305671193),(1065,11437445232199628939305),(1066,1139515721770188958),(1069,563009333962121289),(1072,131957302050973),(1075,196819964190758),(1076,981901272838471763),(1078,14228717652),(1080,905298297328558149),(1082,136902688047273),(1085,208915598770267),(1086,4685914399168258334775),(1087,1053958868621434964),(1090,1153060609002922172),(1091,140754200043673),(1092,1711436585461702741),(1093,1736762),(1095,16913170556),(1098,140754200355017),(1099,846777896626626708),(1100,1153058409979633848),(1101,13577312604386650234921),(1102,11437553315291949621270),(1103,3137857),(1104,1736904),(1105,995415378645057725),(1107,139648178307145),(1108,569483248557709473859642834972),(1109,138551888117884),(1110,563012082405703748),(1111,1085496718383702214),(1112,139102919499924),(1114,195721459228708),(1116,6198790603742216781847),(1119,12885598272),(1121,139650862661695),(1123,17046683721),(1127,2031623),(1128,991249),(1129,120960977551519),(1130,12765570287405265018909),(1131,93696436884974090198638617),(1133,16913072252),(1134,12885426201),(1135,1720444882952659003),(1136,13423345728),(1138,14462634706242028232770),(1139,1121523314298724505),(1140,13423149096),(1141,131954818023449),(1142,131954818023511),(1143,13422485521),(1144,598023),(1145,14630469705),(1146,139654083772511),(1148,17047289982),(1149,13624737989),(1150,11806208975237974138905),(1151,927837192025522216),(1153,136905372786872),(1154,1720444884228071486),(1156,202317723713553),(1157,1715933587817988176),(1160,1148547113099706558),(1161,14056842373115293614154),(1162,1657393389933035568),(1164,12765570287955625025562),(1165,16643596313),(1166,1085496718383702182),(1169,140204444229785),(1172,1058467972988494019),(1176,1711436585125814331),(1180,208915598811227),(1181,13577312605486161862697),(1182,3121473),(1183,37782916652445147639250992),(1184,1148547112294277310),(1185,13577366650333441122352),(1187,1139547610493231288),(1188,117269973957713831009583108),(1191,206716306726953),(1192,136905372541121),(1194,563012082405646409),(1195,140204712886465),(1196,17181909161),(1198,140204444549313),(1199,1616823056242884630),(1200,96718677764131257345040425),(1201,1711436583984963643),(1202,927847088032825408),(1203,1035941175671111782),(1204,1148547113099509926),(1205,131405465313438),(1206,1135020367473262716),(1210,126457259802709),(1213,195720318345284),(1214,11806479192865622122521),(1216,122060489179294),(1217,563009333626634322),(1220,4686035996358868475963),(1223,38388006945207401528623129),(1225,9408956492909703970936),(1226,117108794171545),(1227,121510733455532),(1228,140754468872405),(1230,11806425149670294888473),(1231,1139547610694721729),(1232,37783101313546716361220144),(1233,140204444623049),(1236,1736856),(1240,126452360855647),(1241,113263121064133),(1242,76776087785534669865943166),(1247,15975389310328653553689),(1249,598074),(1253,138554573144173),(1254,38388006882157006745313305),(1257,1638458),(1261,139651399532631),(1262,15705137349),(1268,1080990362929848378),(1269,1053962722549948575),(1270,113261375897721),(1271,139104932602009),(1277,1080992568865448047),(1278,1711496514147164252),(1282,999919527222878402),(1283,115461271246285942704291899),(1286,120960977551509),(1287,120960977641674),(1288,105561639608378),(1293,1080969471201894459),(1295,1035933474257100859),(1296,13423018042),(1297,39881018530299157776836461846986186793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2068104,get4 s2068104 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2068104 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19aa069c31901a5 0x34e06986db063a 0x13e20a1c8150c09 0x51e2f686270cae) (w 0x19da0a9c88701a5 0x1bfa0acc67301d6 0x105439f417184d6 0x102c07c41998202)) (q (w 0x72e1c683ca81f3 0x1b820acc1590cf5 0x25ac1d040cf819e 0x98408341e3874a) (w 0x1b9420786e28413 0x85e201883a841b 0x170a099c3870265 0x8764d4821b8376))) (q (q (w 0xf62113c21b1141 0x257c3f7422d887e 0x96408081a500fe 0x8c62008016845f) (w 0x172411bc3150311 0x5c0c682fe8473 0x2dc23d847f0802 0x8f619086e0831b)) (q (w 0x1a92062c0c50e39 0x19cc36786bb12fa 0x16bc2da802309ce 0x27f40bd85ae8047) (w 0x1a0c117869a82f7 0x1b3c33486cb0d8e 0x31419f817a8483 0x17ac06880af108e)))) (q (q (q (w 0x19c1db88470482 0x268c21c817902c2 0x19e3e284ab031a 0xf342588375040d) (w 0x17c411788fe81a3 0x259c2e482010312 0xcfc01189fc82f3 0xdd425989eb025a)) (q (w 0x268c42380c502f2 0x19c068840b015e 0x145410840238956 0x1d8401140c58ebe) (w 0xdd43d240238f8a 0x8c22484af0962 0xdcc031402380ce 0x23ec1ec40238046))) (q (q (w 0xfdc4cb82fb00c7 0x3440b2816104ca 0x10bc25881350956 0x1eaa033c0231346) (w 0x174c02640d18ec6 0x12b410383f505f6 0x12ac23d800906ea 0x4b601180b700ce)) (q (w 0x23fc0028a230fd9 0x110c4b6896512ce 0x12cc258894106ea 0x12ac0338023025a) (w 0x19a2011c959016e 0x30c498406791ba 0x1afc076897c8187 0x3b633b86a90e06))))) (q (q (q (q (w 0x1adc096c3150ccd 0x1a7418b86a0826b 0xc4433541658186 0x59609a81650cde) (w 0x1a820bcc3e701d9 0x30e061817b862a 0x19942d387970cc5 0x4d40e980c30ce6)) (q (w 0x30e076817902ca 0x155a0b2c3150e0d 0x12dc25580670186 0x1202011c023097a) (w 0xadc0dd8739002e 0x19e3ef80770376 0xc5433440238046 0x19ac18a86dc8187))) (q (q (w 0xc84188866e82f3 0x81e18a8700831b 0x84633183150d11 0x1c0a120c5670f29) (w 0x1bfa121c677062a 0x2812122c673062a 0xdd400242518466 0x13a4097425986e6)) (q (w 0x1a744b086b284b7 0x139c47481770fee 0x27f42d885b5105e 0x1b4a12ec8ab11c2) (w 0x974076c72b01da 0xa9c17d89cb067e 0x12ac01180670b12 0x99625e889884c7)))) (q (q (q (w 0x98a135c445021d 0x8c2131c02304ca 0x99423f8481096e 0x972118c2630046) (w 0x12ac0dc80ed1396 0xbec19f82a70462 0x976011884d00ce 0xd44200801703c5)) (q (w 0x5c05b840083c7 0x78c50740b788f2 0x8c1b983751366 0x41a0f1c25d11f6) (w 0x2dc0f182510372 0x213412e82310046 0x1cc50640b78046 0xdd41fa83710602))) (q (q (w 0x2dc011843b06e6 0xe840b481ea80e7 0x9ac0aa825312d2 0x18a083c43b1222) (w 0x1cc1b889b302ce 0x10ec083837306ea 0x18e01184ab016e 0x5bc03d826104e9)) (q (w 0x4ba039c2fb069e 0x1cc124800f004a 0x1ec3a9827e80e7 0x13203dc2fb069e) (w 0xe9c03d80b78492 0x170c1b983750952 0x8c1d7847b1346 0xebc039407b80c6)))))) (q (q (q (q (q (w 0x9ac03180231346 0x8e01184ab00f6 0xf8c39740638dce 0x12e405740738e46) (w 0x2be19f89fc80f7 0x3de0bf80f7023d 0x5ac06c80a70d25 0x50423640a78d56)) (q (w 0x20ac35b410787aa 0x8c421411f8d66 0x50612c85d6825f 0x2dc0aac0230545) (w 0x5060a0816980c6 0x5460ad876d02a1 0xcfc1a888ad0e5d 0xe1c0aa823b025e))) (q (q (w 0x8c0a087230e52 0x5ae0c588b08283 0x9244ee804b1301 0x5060a0815500c6) (w 0x14e02982911301 0x8c0b485d71325 0x5be03181550492 0x212205bc0b700c5)) (q (w 0x50412480530bae 0x5bc05b802300c6 0x554124804b02aa 0xeb400a405380c6) (w 0x11a40c08406802b 0xb1c42282db0fae 0xabc07240b78982 0x27ac25a40e58492)))) (q (q (q (w 0x4bc031815501ca 0x3960b7810f02de 0x11dc36080a70da9 0x16bc28c879b0b8a) (w 0x1e7c0cf8751015e 0xcf402b80ab0116 0x1ec0728433058e 0x18c0aa802300a6)) (q (w 0x8c2e8816f025e 0x2ac058822280af 0xcd419e89970302 0x55412681dd016e) (w 0x540b780570982 0x14c03d80630046 0x1ee4f6884880af 0x1ec16d8291020d))) (q (q (w 0x10bc4cb8353052a 0x14c00a8169025e 0x12c02b802300c6 0x14c02b842f0142) (w 0x1bd200ac12f132e 0x5439b40238112 0x15e10e88a080a7 0x5402980638022)) (q (w 0x14e0e98148802b 0x1152044c10510cd 0x36a045c17507c2 0x106404440a1814a) (w 0x20604086f88113 0x74c4b0893d0919 0x1a7c37a8687014f 0x1a055c6f90d6a))))) (q (q (q (q (w 0x177c2354007800a 0x20437a40af87ee 0x2c618a867c8103 0x2de0f084c5092d) (w 0x24206dc2e30e29 0x1e603c81bb132a 0x1bf2048c1710e11 0xd72072c2e305c2)) (q (w 0x541bc41058562 0x86c476410786ee 0x4be0a78358821f 0x27438983410df1) (w 0x5061f48948813b 0x1aea0a4c3210d65 0x127a0aac6bf0f5e 0x1232028c73300a2))) (q (q (w 0x61c0ca416983a6 0x5c6072886882df 0x5d635181f50d99 0x5fe46181871421) (w 0x3960b880e50dd9 0x961d58025115d 0x19c20b8c2330869 0x62a0c0c6fd062a)) (q (w 0xbf417d8171004a 0x240c0dd83ab0302 0x155c19f8057068a 0x1e0c3d189030376) (w 0x179c38341718756 0x1b142f580c4830f 0x1abc39987090cfa 0x1c4a062c17f0db2)))) (q (q (q (w 0x7a0c5c73306d2 0x1e9c337849d02fe 0x16a42da878109ce 0x9200fc49d02fe) (w 0xf6c457842d0f62 0xeac3ba848713fa 0xeac3ba801f02e2 0x7e48181bb033e)) (q (w 0x1992012c3210dbd 0x213c33e417182f6 0x240c0dd83ab062a 0x2134384417b803e) (w 0x1a8a00fc01f02f6 0xdb41b286af002a 0x194c00a866082f7 0x8d40c8804083bb))) (q (q (w 0x53e0a780bb055a 0x64614284210791 0x255c05b88610209 0x1bec1a58732820b) (w 0x11fc3de848083c7 0x88e263888483d7 0x14007857f0165 0x3e11c820b000b)) (q (w 0x259441b8785031d 0x114403d85c3001e 0xc540dd85c8801f 0x3e03d800f0312) (w 0x3c10083110311 0x8dc00285c8801f 0x1ec11b85c90376 0x6bc1888200800b))))))) (q (q (q (q (q (q (w 0x3c003807b0312 0x1600282370b92 0x1bba003c3dd0dc5 0x12c002400f9052) (w 0x1e12025c04f009a 0xb34259404d836a 0x1bd2027c2890962 0xd14270407b83ce)) (q (w 0x57425140b385ae 0x54366415d893e 0x36433941898db2 0x63e35d86cf0d4a) (w 0x320f3c0150df9 0xda4375400d898a 0x19f420786748403 0x8d6489887a8463))) (q (q (w 0x214c3624237868a 0x1c7c36c86af0d2e 0x146028871c8473 0x125a126c8750dbd) (w 0x70c2c4425190c2 0x1ba407586e084a7 0xc5438442598dca 0x12040e1825d8cfa)) (q (w 0x1c244ed82618776 0x9961a0871484c7 0x1d603a80bb05f9 0x114a05dc79d01a5) (w 0x132a069c417027a 0x4f6240847f076a 0x2e40da809f0025 0x8940b080648027)))) (q (q (q (w 0x9c13b40658442 0x12544518496813f 0x14ac1fd80128173 0x13140f083f9016e) (w 0x2de0f482508027 0x7c429a889f11f9 0xee01d810c82c3 0x1bea086c2050009)) (q (w 0x35c25740db81b6 0x23c09841e98962 0x3460688550811f 0x81638482e90e29) (w 0x1b6a128c1e50db9 0x1bc2135c6df05c6 0x23a137c70b05c6 0x724344427185e2))) (q (q (w 0xe1411786ec8393 0x1b6c343869f0cda 0x9c409883b5076e 0x8f2117c4c31332) (w 0x4c41d58673076a 0xc4046422f845e 0x8bc1da83b7047b 0x41a047c08f0262)) (q (w 0x5cc41c80d7009e 0x4c613286fa81af 0xa9a0acc1590cf9 0x2a438f416b82d6) (w 0x86c00840a98dd6 0x5ac450417382d6 0x3240c1417382e6 0x26a2064c225043e))))) (q (q (q (q (w 0x1a820b5c16b02e6 0x6fc265417382f6 0x1cb20bdc47b0902 0x5ea054c7270152) (w 0x1c620bdc16b002a 0x27ec12c80f50b0e 0x2444e588470152 0x5ec1dd801502d6)) (q (w 0xc4406740a98eb6 0x18418a8672819f 0x1d6c00a841f019e 0x33e3ad841f0dfe) (w 0x235207ac067114d 0xe4094836b05de 0x14f4286804909a2 0x43c38141298a72))) (q (q (w 0x12641ad852a821f 0x146403082b482f7 0x1cb447a88df0b7a 0x1c6435f87c5096e) (w 0x1cac0c1c6d3021e 0x8be40a875c844b 0x6ec24e84850279 0x258c35f4265844a)) (q (w 0x5438782250da6 0x145c3c882650e5a 0x896030810f01c6 0x58c0fe88410e05) (w 0x1c643c2872b070a 0x20dc39686a9021e 0x42112c2250382 0x894387826580ce)))) (q (q (q (w 0x1c3a03ec07d021e 0x43e1b288f5002a 0x87c05a814b0081 0x10624b82b10442) (w 0x1b2a05ac1670459 0x1bfc35b868904da 0x1a6a0b3c6a10e0e 0x17ac3348683034a)) (q (w 0x4760f7811c843f 0x192055c0ab0d91 0x1c0a032c1b5097e 0xc54335422182ce) (w 0x1fe440486c6844b 0x9b620187f6845b 0x12bc25984410219 0x1a72086c4bf0406))) (q (q (w 0x1c2a101c67f1136 0x19da0ccc68b0332 0x281c4f4427180fa 0x62c0284273893e) (w 0x62e03e824280a3 0x1bc435a807b0101 0x206208816a80f7 0x2ea0c8c38d0321)) (q (w 0xe1406940bb85e2 0x886105822081a7 0x20ea121c4b70961 0x29405080490282) (w 0x9ca024c1770b3e 0x15408d40a586d2 0xac1dd827b04b6 0x3ec0e186bb023e)))))) (q (q (q (q (q (w 0x10540aa87a904aa 0x2942de88110d7e 0x1b1413286b9011e 0x1844e9402b8d76) (w 0x58c3c286c28237 0x1ada08fc1c1035e 0x25426f4141862a 0xcb4145854b0072)) (q (w 0xe0417480bd0656 0xf7422d86b705a6 0xb2c0bb80ff07d6 0xb5409a802b0d02) (w 0x16fc4088525105e 0x1ac405285bd0b76 0x10542ea86450c1a 0x58c36183690d7e))) (q (q (w 0x1aca015c6c50d76 0xf743b887f90432 0x16fc35e8811105e 0x127c26284d70b7a) (w 0x105444583690056 0x58c36186c50d7e 0x99409a402b8d76 0x66a015c02b0d72)) (q (w 0x1ac40bf86050342 0x1aec34c81010d8a 0x1adc030812c8073 0x16f44a88604812b) (w 0x270c35986b706da 0xe2015c6c50056 0xc541828667023e 0x40401588110f56)))) (q (q (q (w 0x270c35980950d02 0x1adc35d86c506da 0x268c510402b8d32 0x256255802a8073) (w 0x2960bd812f0c85 0x142440680270119 0x24e408081a10b5e 0x222c25b86c30d32)) (q (w 0x1a0401580150d72 0x1afc04a86b10d76 0x199c3e281410cce 0xac01c80278282) (w 0xac01384bd0f8a 0x199c3cb8148804f 0x8f2013c0270236 0xe6129802b8436))) (q (q (w 0x9e4458027026a 0x3a204ac3e30ce9 0x1b8a03cc07700f2 0xf8c38040bd87c6) (w 0x3fe40a87d481d3 0x3a208dc31501d1 0xc44074411f8626 0x17fc1da87c2825b)) (q (w 0x46c04a812d017a 0x1ce242811f00e6 0xba411b83c71305 0x16dc0104095868a) (w 0x2f617488508043 0x46e1b2836d0311 0x26d208fc7911271 0x1bac07a801502d6))))) (q (q (q (q (w 0x1cb40be871f075e 0xebc47c40f5802a 0x4b6396817d0e3e 0x1c74395840d0e49) (w 0x37c0ec81fa825f 0x5dc41d859f0f76 0x188c2f486cf0342 0x3cc35284ab0d1a)) (q (w 0x159c41784e7116a 0x24e42d785b10b6a 0x1c7c34680150e16 0x27ec1dd840d0826) (w 0x37e4e583af025e 0x5dc08982d1013d 0x12ac36881a11076 0x1a9c080839f04aa))) (q (q (w 0x188442388ad0476 0x16c441788110a12 0x5438689390b5e 0xebc38b83bb0d1e) (w 0x4bc4fd80df0e4e 0xe0a04fc9cb075e 0x150c16884df06d6 0x954114825f04ee)) (q (w 0xe4418a87ab0476 0x16cc2b388110aba 0x1b4c24380e10b5e 0x9c432c862b04d2) (w 0x1aa408084ab068a 0x108c21080150e1e 0x1cb43488719005a 0x272c04f807d0e42)))) (q (q (q (w 0xeec4fd8847025e 0x23ac138409f875e 0x1b8a070c09f01bf 0x6c4097c6e1081a) (w 0x4d42068144826b 0x38604f80e1025e 0x2284097c1bb00f1 0xb5c10b41358062)) (q (w 0x19c433581419272 0x1eec0f982028293 0x20ec4ce80dd01e6 0x159c41784e7116a) (w 0x24e42d785b10b6a 0xc8430a86df0bba 0x5dc09a81490352 0x4bc190866881bb))) (q (q (w 0x37436383190d92 0xc8433840dd8062 0x1be409788aa826b 0xc406e86e90632) (w 0x4bc0e440dd9396 0x1a141c389550d0e 0x104c01880dd0d2a 0x376070809f0762)) (q (w 0x37a0a4c26d1041 0x1b4206ec09f01ba 0x1b8c347870d0282 0x27c06e87210e4a) (w 0x37607089cb0762 0x4b406fc40f01bd 0x37606e84ab013e 0x27c06e81450dc5)))))))) (q (q (q (q (q (q (q (w 0xc6403386f281bb 0x384190823081c3 0x27c3718721002a 0x27c06f40e181ba) (w 0x27e06e80f501c2 0x792064c14b0191 0x1b7418c86ed011a 0x6d4064408d8062)) (q (w 0x18c424c849700ca 0x12dc05b8855009e 0xc44046405580aa 0x8f4082804e80cb) (w 0x41c25b816b00aa 0x90c25b81e9107a 0xec404f840b025a 0x1034367404f875e))) (q (q (w 0xa2202ac6d30da2 0x20f408382430416 0x102c04f84b703d2 0x27bc33a408d825a) (w 0x62c2068701062a 0x13c04f808d00aa 0xc544f7867280ab 0x13c02a86ff013e)) (q (w 0x90c0f481070512 0x102c09684b7107a 0xc84138404f813e 0x1561d7820d081e) (w 0x27ec1d781450419 0x13c4fd8055009e 0x8c202ac7c3009f 0x103c24e8055040e)))) (q (q (q (w 0x132c027847a811b 0x2de0da8480813f 0x1202046c08d0315 0x15412240c9809e) (w 0x62c206820681bb 0x37c3e1867481bf 0x3740c5840d009e 0x13c4ae86ea81bb)) (q (w 0x23e2032c065011a 0x37404680650c52 0x37e129825c80cb 0x234375808d118d) (w 0x3d61ef814881c3 0xc8434482530cdd 0x20842d8882f1076 0x61c36582d707be))) (q (q (w 0x41638086dd0e0e 0x8f2083c3110449 0x374096c8a104a6 0x46400a8105020e) (w 0x13c0c580dd01c2 0x6ec33d406580ca 0x37403285c3062a 0x23410d80b081c3)) (q (w 0x38408c806501ba 0x5ac39940e1809e 0x121404f4105802a 0x25204fc0e10416) (w 0x19d433883df06ca 0x62c0708015062a 0x225202ac055013e 0x239c0584095897e))))) (q (q (q (q (w 0x30a04fc4850996 0x225404f84bf0436 0x15403280dd011a 0x6d42e1405581c2) (w 0x30e0dc80c8813f 0x30c34480a7004d 0x62c38083df0d96 0x1c2400a86fd068a)) (q (w 0x2543508055011a 0x234384806501ba 0x464383406580aa 0x13c02a870900ca) (w 0x1efc3f1404f811a 0x18dc36c88090b02 0x1cb41ee86610bf6 0x4c406d8715070e))) (q (q (w 0xeec06a40558d2e 0x1c7a032c2f10762 0x1abc37583af0f1a 0x36c03286970632) (w 0x196393872d05e2 0x5ac00883af1369 0x412032c2f100ca 0x236393872d1112)) (q (w 0x25639688890e65 0x4cc375821b010d 0x32c393872d009e 0x13c02a8026810f) (w 0x21c130800d0e4e 0x1e3434b400d85e2 0x15635787270e5a 0x194046800d0129)))) (q (q (q (w 0xac058400d8e4e 0x19637d80df0e12 0x5ac102810b00a9 0x98c34b40558e3e) (w 0x1b6202ac06500aa 0x15942c18809016e 0xbec11d80170c02 0x1c5419f80a90d2e)) (q (w 0x13c20089390fd2 0x15439983df0df6 0x36393872d001a 0x1c7c13387970dd5) (w 0x16bc408875b0e12 0x5e393800d0e5a 0x19639688090db1 0x2462043c7f90e59))) (q (q (w 0x140c02a83410f7e 0x198409380970b52 0x1e1c14386370506 0x1dac091816b0e2a) (w 0x342d8857b0e5a 0x17ec013804f0e4e 0x36c1b587e280ab 0x12041d780110e2a)) (q (w 0x18dc37d81e300e2 0xe1c1ee86610bf6 0x4a40ad40718e66 0xb4c03882f102a2) (w 0x21c4a184530dd6 0x8ac14c8027024a 0x182c0da80f101e6 0x1543998065116a)))))) (q (q (q (q (q (w 0x1a5c1ee876b0f0e 0x1c9c396804f002e 0x159c33085fb0c6e 0x16c42bd882f0b5e) (w 0x3600685a90a06 0x4200bc02108b5 0x21ec11d87150e72 0x1c7c2b185a912f6)) (q (w 0x19c102402187ce 0x1c24181858d0df6 0x4c39983e70042 0x9740d7872d001a) (w 0x3638f838511f2 0x1cb2009c2410b5d 0x122010c08f133a 0x4f42b881830112))) (q (q (w 0x312024c1a10376 0xaec024867d0042 0x14c4088839f102e 0x146441784e50ec6) (w 0x5fc08081a10a36 0x3436c86af0472 0x17ec31b871f070a 0x3647c86970cc2)) (q (w 0x972010c2090095 0x3647c800d0436 0x1c0a009c0131271 0x19dc36986a901b2) (w 0xbdc03482e68093 0x8fc1454055915a 0x1d042a380550532 0x128c0ae841b0182)))) (q (q (q (w 0x1e042d7854f093e 0xcb41f384870b52 0x19618e815880ab 0xbf417f814f049d) (w 0x1c63be845c80d3 0xedc033802f01ed 0x21e0758660805f 0x192a006c2630019)) (q (w 0x92417f408d80ee 0x1924188864e812b 0x25e468865b075e 0xa840c280e70445) (w 0x11ac23480af02be 0x10b41f983d307a2 0x44c07d891c814f 0x11dc057c5a309ca))) (q (q (w 0x6ac04b805d00b2 0x196c05384c70c8e 0x29e04b810b011e 0x2c648487890225) (w 0x11dc2d1882f09ca 0x196404b805d00b2 0x69c32040c1814e 0x18ea060c0c10187)) (q (w 0x267c0e0864b063a 0x15840fb40c5928e 0x341b481f10706 0x126c24b833f096e) (w 0x326322805b00be 0x139c10a81ef0c81 0x3241ed845d0b16 0x191402e805b00be))))) (q (q (q (q (w 0x142441780b08193 0x17402c85310a66 0x3240ee40b1812e 0x8540a681f1039e) (w 0x17402d86450162 0x31432380a70cb2 0x1f3c04b80c10cb6 0x29e04b80c10cb6)) (q (w 0x2c623b87790229 0x1912038c07108ed 0x11742c1879109fa 0x17c00f865907ce) (w 0x191c053865f00ba 0x25c057894e8183 0x30432d81ab00b2 0x1962057c05d0c8e))) (q (q (w 0x168c41780af122a 0x197c02e805f129e 0x30432d8647014e 0x2be468865a814f) (w 0x25e04b80a7016e 0x197a053c07309a5 0x2de32c808f003e 0x17402f83df00e1)) (q (w 0x197c1a580f48183 0x316443805d098a 0x170c324823d0c96 0xcc02181470216) (w 0xd40238037008a 0x67c4818659012e 0x68432380c30cb6 0x69431d40c38c82)))) (q (q (q (w 0x162a061c6410186 0x19040f7863b137e 0xf7422b80c98c8a 0x114402787a10c8e) (w 0x25c0a3805d00be 0xdc02280330086 0x2de05b8035008e 0x86010891b0c91)) (q (w 0x841d683250c91 0x196a010c65b0216 0x196205bc0b703fe 0x51c32d80210182) (w 0x1140198043012e 0x30c01a8047006e 0x12fc33040218c76 0x3243c086470e8e))) (q (q (w 0x13c1ef84590b02 0x17c010801f0cb2 0x10c04b814700ba 0x11c01b80450066) (w 0x2dc3208645006a 0x191c0b086608043 0x5ac26284b70ca6 0x6b429840c180ba)) (q (w 0x16c064c1ef042a 0x30432d80c300ba 0x18ec05b80210cbe 0x30604b86450c82) (w 0x32e48285b71211 0x198432c840f03fa 0x30432384bb098e 0x51c05b80210cbe))))))) (q (q (q (q (q (q (w 0x1140198043012e 0x191401a8047006e 0x103c06540218c82 0x12ec26386610cb2) (w 0xec0388658816f 0x78405b849707b6 0x64a01dc05d00be 0x14dc0e782f3011a)) (q (w 0x29c1c383910fd6 0x16742b2879107c6 0x51c058847701de 0xdc02280330086) (w 0x25c0618035008e 0x12ec02040718042 0x7b40fe866112ae 0x1c432f81e10076))) (q (q (w 0x10c04b81470216 0x11c01b80450066 0x190432280c3006a 0x191a01dc0210366) (w 0x17402d803b0192 0xee32086450186 0x7bc48488310429 0x191a020c05d00b6)) (q (w 0x19640278041018a 0x8f448186490c96 0xec32d81bb0436 0x42c32286410042) (w 0xcc0218097028e 0xd40238037008a 0xc3432740218186 0x404320403b8c96)))) (q (q (q (w 0x22a402e80590226 0x11c01980370042 0x14240218045006a 0x74c32240418a62) (w 0xea020c041029a 0x15c4324803100f2 0x1040cf81a90c76 0x18ea01dc10b0416)) (q (w 0x193c2648317110e 0xec32389510c92 0x117408f85828077 0x77402e805f07ce) (w 0x21c01d8659093a 0xcc01b80211152 0x10c0228035008e 0x190201dc03b0cb2))) (q (q (w 0x16144088385102e 0x196420a80419212 0x22a401d865f011e 0x11c01980370042) (w 0x1660218045006a 0x22a404780410cb1 0x11c01980370042 0x197c0218045006a)) (q (w 0x12dc05240218076 0x1984010808f009e 0xce01d865f00b2 0xf6c05c808307a1) (w 0xcc32583410ab6 0x102c027883d06c6 0x17402d805f0042 0x540ee808f0cb2))))) (q (q (q (q (w 0x197c02c8661096e 0x193a010c0af0076 0x1844774033862a 0x234432d80210c7e) (w 0x86019863b0c9e 0xa2a019c3150df9 0x5cc24f40358a96 0x23c38840378e8e)) (q (w 0x7d4167403b8e1e 0x6c00c86110f8e 0x3ac31940418c6e 0x1040d780810c56) (w 0xc5430a86030c12 0x5431b836d0622 0x34418440418716 0x6c00c801d06ca))) (q (q (w 0x186c020861f05d2 0xc5410d86028033 0x185430d80190c46 0x25200cc8cf11e2) (w 0x15200dc04b00ee 0x16a43c08503100e 0xb8c1f38235090e 0x7601080190692)) (q (w 0x71c0e680a300d5 0x10e08d86ca8083 0x69434680eb0d21 0x11e01084da808b) (w 0x13ea02ac02109e5 0x1d0202cc0190042 0x26202dc0190042 0x135202ec0190042)))) (q (q (q (w 0x64001405f8032 0x1ae00c874c8007 0x282038c02103f1 0x8409440798032) (w 0x63c37f40198032 0x1ac1a380468043 0x24a023c331065e 0x1e400b406b8832)) (q (w 0x5dc1d181d10816 0x198c07d80fd0b72 0x6542e586690ce2 0x43c381401791ae) (w 0x124c0db889680f3 0x1b3a040c0770556 0x1c74339868d139a 0x1a8c0ba81988107))) (q (q (w 0x70c479824c810f 0x167a019c0330ce2 0x1bf2046c36f113e 0x24e29687810f92) (w 0x24c4ce802b0ce1 0x21c0fa88290dde 0x3434586cd0342 0xae02686a30066)) (q (w 0x20a4377823d0269 0x170c043c6df0066 0x1c4c075870b036a 0x4d2049c00d0056) (w 0x225436f8031025e 0x3ac38580930996 0xcc228802b0e26 0xae41486ef001a)))))) (q (q (q (q (q (w 0x21c09e81bb0301 0xee23a802b0076 0x221c33889510049 0xec015870f0992) (w 0xf9c0bb893e804b 0xee15280268057 0x604097801b0061 0x94255800f0066)) (q (w 0x115400c815a801f 0x10340b681cb05aa 0x24449c81e68033 0xc7a012c7070e06) (w 0x11d42e887370036 0x8b43fc86848067 0xebc1dd8220810f 0x242c0b44093890a))) (q (q (w 0x1b7416b880507ce 0xd941b180790126 0x9c00a800f068a 0x4bc0f240938086) (w 0xc4074885b0dda 0xedc3e586ff0dba 0xd9404983ab076a 0x24e1b18015001e)) (q (w 0x1efc1b183ab0011 0x5dc4d040958126 0xec41d786890dba 0x10c1b180270012) (w 0x1e4006836d0f7e 0x24c04a807907ce 0x3400a800e8127 0x1c0404ac36d06ca)))) (q (q (q (w 0x24e049847a812f 0x1bfa04cc0950d11 0xd8c0294095812a 0x145c3c8852103e2) (w 0x26400f89b110a6 0x3404984850996 0x9c0b980150086 0x1cc067813680a7)) (q (w 0x28600a800d012e 0x2844948a05017d 0x6e43cb802f132e 0x44013804306c6) (w 0x24c24280150996 0x54265801f00a6 0xb7a017c093090a 0x652029c39d07da))) (q (q (w 0xb7c000819d010a 0xdfc10940018016 0x40eb813908ba 0x14c20584b503da) (w 0x4c1c2810b06c6 0x139c2d788110a32 0x16428284ff0b6a 0x942d8882f00d6)) (q (w 0x1d6c04a8043090a 0x1efc25e870307ce 0x3c1b3836b0126 0x3c1b28173005e) (w 0xf9c01d4001805e 0x1efc25e80790086 0xbc00080990126 0x10c0e980268017))))) (q (q (q (q (w 0xac0d081728027 0x102c25a81ed0026 0x1e402183630016 0xbc04987bf097a) (w 0xda000c0010132 0x13c1b1809b0b76 0x9c24e87bf012e 0x3ac3ba88f48017)) (q (w 0x41b189b10012 0x171a004c49d0f7e 0xcfc1a781fd01f2 0x12c149892902e6) (w 0x2400f807907ce 0x12743df848506c6 0x18c3df4009804e 0x241b18001021a))) (q (q (w 0x41b1810d001a 0x4e25580008013 0x4c00680090015 0x2441a80008013) (w 0x20dc0e085528003 0x83c2f140098e0e 0x1b5c0d08101004e 0x1cac1d7871d0d5a)) (q (w 0xeec34a8009076a 0x22c00c400991b6 0x8a427a880f01a6 0x15b42c1857b0212) (w 0x13741c484f102ae 0x2392005c3850a6e 0x1eb440780d300be 0x19ea009c56d0b06)))) (q (q (q (w 0x2600481650f86 0x663e183af11b5 0x1ccc11e83b51035 0x9600c87c30012) (w 0x1d8c2df806700a1 0x221c264872b0f52 0x6438e8101004a 0x1a5400487330d5a)) (q (w 0x2403088da8013 0x3fc44e40098aae 0x107407e873e8033 0x26004888e804b) (w 0x15a015c2f11351 0x1214032402f85e2 0x3ac2f4801c806f 0x3c1b4803700fa))) (q (q (w 0x1b400682f10022 0x22fa00ec2f1005e 0xda400e80271312 0xbc40178011001e) (w 0x9a00ec00d0696 0xda418c86c71312 0x18a01bc34b001a 0xdc007403b85e2)) (q (w 0x54a01bc01d0076 0x1ba021c4c905e2 0x127c0218975082a 0x76a021c00d06d2) (w 0x1541c2852910fa 0x4fc18c85dd0dc2 0xcac196829b0146 0x1e4429284870916))))))))) (q (q (q (q (q (q (w 0x82c1a580430b76 0x484006836905c6 0xdc01d800f005e 0xc2c3ed401d803a) (w 0xd2c1f38982806f 0x474341403b85c6 0x1f1405d40438cc6 0xea028c01d097a)) (q (w 0x3c03e830b0fb6 0x7400a8051005e 0x2d4002401d8056 0x24a4180862d0466) (w 0x2b434f40058526 0x8ec45686ac8057 0x1f7c17f833f0102 0x162435486a5070a))) (q (q (w 0x1f143e18479076e 0x8f2017c02b00ee 0xac017803b8036 0x2834002402b82e2) (w 0x1c7c00a870a800b 0x3c0198710805f 0xce0068730801f 0x146004801d018d)) (q (w 0x1a2436e893b0e05 0xbfc125835e80a7 0xe1c33a405585fa 0x15e174831509de) (w 0x1712003c319000d 0xac0cb889d1172 0x41c1284059804e 0x18e25b87c480bf)))) (q (q (q (w 0x7e047801f0011 0x13c40480570b09 0x7c138845107ba 0x1d6c33486750cc6) (w 0x15e01c800f062a 0x139c18a89610cd1 0x87c0de80430b6a 0x2407683450eb6)) (q (w 0xac013800f0072 0xebc10f801680cb 0x139c28c80390f2e 0x9c3ea85bd0b82) (w 0x146402481070056 0x340bf87d50b7a 0x9c03280a5096e 0x7c01580570072))) (q (q (w 0x20bc04382be802f 0x22542dd85bf0f22 0x13c00484cb03aa 0x9c054816b1396) (w 0x12024c015001a 0x5e2002c29311a6 0xd4418884cb112a 0xe4024804b000a)) (q (w 0x1600f8017002a 0x1600282271352 0xac00a811d001d 0x225400f819f0996) (w 0x9c365866f0b86 0x5e10d8009000a 0x1b74376803903c9 0x14004801d002e))))) (q (q (q (q (w 0x1b740958028802f 0x140428783af0082 0x3ec205805b0746 0x22743a38905057a) (w 0x1464290878102de 0x14c4297852d0a12 0x23424e899d02c2 0x6840f8802502ee)) (q (w 0x23c38180270056 0x86c096401f8d96 0x1d6c344801f0cde 0x33200fc005002e) (w 0x964ce8533105e 0x9c337802b03de 0x1d6c34486cb0e06 0x23c06b804f0e02))) (q (q (w 0xcc0028017096e 0x1b72014c475003e 0x1bb4014821b0266 0x13c00287010e06) (w 0x7c01984b701ae 0xa600b808f08ea 0xac2c581ef137d 0xe444a866f00a6)) (q (w 0x12dc06b804f0052 0x1d6c344801f0066 0x9c23a86cb0e06 0x1600b808f000a) (w 0xcba003c00710fd 0x1bc200bc0470686 0x1efc43e8037007a 0xec03e801101ca)))) (q (q (q (w 0x14013800d011e 0x132c3e2401f8056 0x1b2404e850a8053 0xa42b8823d0022) (w 0x430285bb0f22 0x1400f8009003a 0x7e013800d0376 0x1f7a014c1bb03d5)) (q (w 0x25d2019c5e50102 0x5a01bc7dd070a 0xb5402e8003006a 0x22440782570276) (w 0x9bc2f08023082a 0xbb417782e304d6 0x1f4019803710fa 0x14944178029011e))) (q (q (w 0x16f42dd85bf1022 0x3c1b4802b0c0a 0x1400f826500c2 0x5e013800d078a) (w 0x2400fc01d10d9 0x2aa011c01700c6 0x2404e801d07ce 0x18403e87c5096e)) (q (w 0x540dd80230ae2 0xfc0344023802e 0x6c01881170326 0x120403b847f096e) (w 0x6ec00b8023025e 0x8e0a18058802f 0x8a014c81500b1 0x8e006817f043e)))))) (q (q (q (q (q (w 0x10a01ac01700bd 0xda40418605045e 0x9c015821f001e 0xde0bf800d0012) (w 0x19a2000c0010045 0x84108831510a6 0x8601580270a32 0x59c01085af0379)) (q (w 0x3c4d1834501da 0x60048001002a 0x340bf802903bd 0x1404780a5096e) (w 0x5c01a8797043e 0xd400b87970002 0x5c4d44015800a 0x1fd43414015802a))) (q (q (w 0x23c0278816802f 0x146c3b18001108e 0xac00a80050eba 0x7140384021843e) (w 0x1e1c3b581910652 0xbb417785210aee 0x219c00b83dd0ada 0x1b444d1804f1436)) (q (w 0x5401081ef02fe 0x5e0158101004e 0x8604789a3006d 0x15dc1c8815b0f0d) (w 0xc009853d0aca 0x2f400582ed05de 0x1a441ee87670206 0x1a3c0f78021009e)))) (q (q (q (w 0x5c34185cf0cc6 0x544238269043e 0x9c0158327000a 0x1e5c00040038f2e) (w 0x600a800502d6 0xf7422988710721 0xb414780e30712 0x74004808f009e)) (q (w 0x16342b184ef0b0a 0x211c01384730a3a 0xc1718015000a 0x63cb8001001e) (w 0x1c5c02780250e31 0x263c08e802e8007 0xc047800900e6 0x287c0d187970d1a))) (q (q (w 0x436786730056 0x600a8005004e 0x60008251020e 0x64c025807500a9) (w 0x19c01881170066 0x6ec097848100ee 0x2cc36d40038002 0x13c00489cb003a)) (q (w 0x4e43e802a8017 0x3c013800d0402 0x441358015108e 0x2c03180050006) (w 0xc0028011001e 0x5e00a800100fa 0x1dda010c0630001 0x84006802b000e))))) (q (q (q (q (w 0x3c005804f004e 0x5400180050022 0x403e801705ae 0x341b48246800f) (w 0x1ec43f8687096e 0x13c03e80270d92 0x1c03087c5002a 0x14008800f0002)) (q (w 0x341b480128017 0x741718009096e 0x9c008800f0016 0x143e28015108e) (w 0x4003801b0002 0x24001801e800b 0x6ec002808f0ae2 0x21d408340018002))) (q (q (w 0x2001c001037e 0x11400c4005813e 0x9c006815900fe 0xac00284ab0012) (w 0x41c026800112a2 0x962001c0010006 0x34264801b0072 0xc49189ef110e)) (q (w 0x1636e80038002 0x242003c4ab0001 0x1c0008951009a 0xc0028001013e) (w 0x743ee887c8007 0x9c04780090f7e 0x1600880e5001a 0x1402889ef1351)))) (q (q (w 0x872002c02b0002 0x12ac00180050006 0x13400440058002 0xc00286db003a) (w 0x9a445040038002 0xc4400140058006 0x24441a80008013 0x40038009009a)) (q (w 0xe40c680028003 0x1cdc000c0050002 0x1600085d08007 0x1400d80010dcd) (w 0x6 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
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
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  intro h44 h48 h50 h52 h58 h59 h61 h64 h89 h90 h107 h112 h114 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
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
  have u25 := (R u89 Z1216 89)
  have u26 := (R u90 Z1269 90)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u91 := (R u121 (R u90 (R u89 Z1246 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1249 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1251 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1252 89) 90) 121)
  have good : Claims4 f s2068104 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1550,(R Z2800 u114 114),Z3942⟩,⟨Z490,Z1852,(R (R (R Z3102 u108 108) u122 122) u123 123),(R Z4034 u93 93)⟩,⟨Z907,(R (R Z2168 u105 105) u122 122),Z3443,(R Z4127 u107 107)⟩,⟨Z1204,(R u48 (R u44 Z2446 44) 48),Z3826,Z1204⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1636,Z2818,Z3962⟩,⟨Z633,(R u70 Z1935 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R Z4067 u91 91) u107 107)⟩,⟨Z1004,(R u48 (R u44 Z2241 44) 48),Z3591,Z4158⟩,⟨Z1380,(R (R Z2641 u113 113) u123 123),Z3861,Z1380⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u50 Z1705 50),Z2846,(R Z3985 u91 91)⟩,⟨(R u7 Z700 7),(R u71 Z1993 71),Z3299,(R Z4087 u93 93)⟩,⟨(R u70 Z1086 70),(R u48 Z2330 48),Z3645,(R u70 Z1086 70)⟩,⟨Z1420,(R Z2696 u114 114),Z3886,Z1420⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1775,Z2890,Z4013⟩,⟨(R u48 Z758 48),(R u57 Z2067 57),Z3331,Z4107⟩,⟨(R u71 Z1144 71),(R Z2381 u112 112),Z3764,(R u71 Z1144 71)⟩,⟨(R u90 Z1520 90),Z2757,Z3917,(R u90 Z1520 90)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1586 u91 91) u93 93),(R Z2805 u114 114),(R Z3949 u91 91)⟩,⟨(R Z575 u108 108),(R Z1874 u5 5),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4038 u107 107)⟩,⟨(R (R Z950 u81 81) u91 91),(R Z2196 u59 59),Z3510,(R Z4131 u107 107)⟩,⟨Z1213,(R u57 (R u50 Z2496 50) 57),Z3830,Z1213⟩⟩,⟨⟨Z161,(R u1 Z1644 1),Z2823,Z3970⟩,⟨Z656,(R u70 Z1944 70),Z3245,(R Z4073 u91 91)⟩,⟨(R Z1025 u5 5),Z2294,Z3603,Z4162⟩,⟨Z1392,(R (R Z2646 u113 113) u123 123),Z3873,Z1392⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1721,Z2855,Z3991⟩,⟨(R u71 Z720 71),(R u71 Z2002 71),Z3308,Z4091⟩,⟨(R u70 Z1095 70),Z2335,Z3668,(R u70 Z1095 70)⟩,⟨(R (R Z1451 u25 25) u61 61),(R Z2721 u61 61),Z3902,(R (R Z1451 u25 25) u61 61)⟩⟩,⟨⟨(R u1 Z373 1),Z1799,Z2906,Z4019⟩,⟨(R Z789 u112 112),(R u57 Z2076 57),Z3341,Z4111⟩,⟨(R u71 Z1153 71),(R u48 Z2385 48),Z3780,(R u71 Z1153 71)⟩,⟨(R u90 Z1526 90),(R u50 Z2765 50),Z3927,(R u90 Z1526 90)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z1610 u64 64),Z2809,Z3953⟩,⟨(R Z579 u108 108),Z1892,Z3198,Z4044⟩,⟨(R Z973 u52 52),(R u48 (R u44 Z2228 44) 48),Z3521,Z4137⟩,⟨(R u90 (R u89 Z1303 89) 90),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3837,(R u90 (R u89 Z1303 89) 90)⟩⟩,⟨⟨Z190,(R u1 Z1655 1),Z2835,Z3974⟩,⟨(R u70 Z668 70),(R u70 Z1951 70),(R (R Z3259 u123 123) u125 125),(R Z4077 u93 93)⟩,⟨(R (R (R Z1056 u69 69) u81 81) u93 93),(R Z2302 u61 61),Z3616,Z4166⟩,⟨(R u90 Z1412 90),Z2682,Z3877,(R u90 Z1412 90)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1744 u114 114),Z2859,(R Z3996 u107 107)⟩,⟨(R u71 Z727 71),Z2011,Z3317,Z4097⟩,⟨Z1105,Z2361,Z3721,Z1105⟩,⟨Z1483,(R (R Z2747 u113 113) u125 125),Z3906,Z1483⟩⟩,⟨⟨Z428,Z1837,Z2910,Z4023⟩,⟨(R u50 Z849 50),Z2117,Z3376,Z4117⟩,⟨Z1172,Z2394,Z3789,Z1172⟩,⟨Z1538,(R u50 Z2771 50),Z3932,Z1538⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1620,Z2813,Z3958⟩,⟨Z596,(R u6 Z1912 6),(R (R Z3207 u122 122) u125 125),(R (R Z4063 u91 91) u93 93)⟩,⟨Z998,(R u48 (R u44 Z2234 44) 48),Z3575,Z4154⟩,⟨(R (R Z1346 u25 25) u59 59),Z2594,Z3854,(R (R Z1346 u25 25) u59 59)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z1687 u105 105) u113 113),Z2841,Z3978⟩,⟨(R u70 Z677 70),(R u7 Z1976 7),Z3292,(R Z4081 u93 93)⟩,⟨(R u6 Z1069 6),(R Z2326 u125 125),Z3632,(R u6 Z1069 6)⟩,⟨(R u90 Z1416 90),Z2692,Z3881,(R u90 Z1416 90)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1754,(R Z2883 u64 64),Z4007⟩,⟨Z739,Z2034,Z3321,Z4101⟩,⟨(R u7 Z1124 7),Z2372,Z3756,(R u7 Z1124 7)⟩,⟨Z1497,(R (R Z2752 u113 113) u125 125),Z3913,Z1497⟩⟩,⟨⟨(R u90 Z466 90),Z1848,Z3096,Z4029⟩,⟨(R (R Z894 u81 81) u114 114),Z2161,Z3384,Z4121⟩,⟨Z1184,(R (R Z2433 u107 107) u112 112),Z3805,Z1184⟩,⟨Z1545,Z2787,Z3936,Z1545⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1569,(R Z2801 u114 114),Z3943⟩,⟨Z493,Z1860,(R (R Z3103 u108 108) u123 123),Z4035⟩,⟨Z913,(R u44 Z2175 44),Z3456,(R Z4128 u107 107)⟩,⟨Z1207,(R (R u48 Z2459 48) u64 64),Z3827,Z1207⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1637,Z2819,Z3967⟩,⟨(R u6 Z641 6),(R u70 Z1938 70),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z4068 u91 91)⟩,⟨Z1013,(R u48 (R u44 Z2242 44) 48),Z3593,Z4159⟩,⟨Z1381,(R (R Z2642 u113 113) u123 123),Z3862,Z1381⟩⟩,⟨⟨(R u7 Z285 7),(R u50 Z1707 50),Z2847,(R Z3986 u91 91)⟩,⟨(R u7 Z706 7),(R u71 Z1994 71),Z3301,(R Z4088 u93 93)⟩,⟨(R u70 Z1089 70),(R u48 Z2331 48),Z3651,(R u70 Z1089 70)⟩,⟨Z1421,(R Z2697 u114 114),Z3896,Z1421⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z1794 u107 107),Z2892,Z4015⟩,⟨Z771,(R u57 Z2070 57),Z3333,Z4108⟩,⟨(R u71 Z1148 71),Z2382,Z3775,(R u71 Z1148 71)⟩,⟨Z1522,(R u50 Z2758 50),Z3918,Z1522⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1587,Z2806,(R Z3950 u91 91)⟩,⟨(R Z576 u108 108),(R Z1875 u5 5),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4039⟩,⟨Z951,(R u48 (R u44 Z2224 44) 48),Z3512,Z4134⟩,⟨Z1214,(R u57 (R u50 Z2497 50) 57),Z3832,Z1214⟩⟩,⟨⟨Z187,(R u1 Z1647 1),Z2824,Z3971⟩,⟨(R u70 Z661 70),(R u70 Z1947 70),Z3247,(R Z4074 u91 91)⟩,⟨(R Z1027 u5 5),(R Z2297 u61 61),Z3613,Z4163⟩,⟨Z1393,Z2678,Z3874,Z1393⟩⟩,⟨⟨(R u71 Z308 71),Z1724,Z2856,Z3993⟩,⟨(R u71 Z721 71),(R u71 Z2003 71),(R Z3314 u112 112),(R Z4092 u107 107)⟩,⟨(R u70 Z1099 70),(R u48 Z2341 48),Z3670,(R u70 Z1099 70)⟩,⟨(R (R Z1453 u25 25) u61 61),(R Z2722 u61 61),Z3903,(R (R Z1453 u25 25) u61 61)⟩⟩,⟨⟨(R u1 Z379 1),Z1800,Z2907,Z4020⟩,⟨(R u1 Z795 1),(R u57 Z2080 57),Z3372,Z4112⟩,⟨(R u71 Z1155 71),(R u48 Z2386 48),Z3784,(R u71 Z1155 71)⟩,⟨(R Z1531 u93 93),(R u50 Z2766 50),Z3928,(R Z1531 u93 93)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z1611 u64 64),Z2810,Z3954⟩,⟨Z580,Z1895,Z3200,Z4045⟩,⟨(R Z976 u52 52),(R u48 (R u44 Z2229 44) 48),Z3550,Z4138⟩,⟨(R (R u90 Z1321 90) u122 122),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3839,(R (R u90 Z1321 90) u122 122)⟩⟩,⟨⟨(R u6 Z255 6),(R u65 Z1670 65),Z2837,Z3975⟩,⟨(R u70 Z670 70),(R u7 Z1962 7),(R (R Z3260 u123 123) u125 125),(R Z4078 u93 93)⟩,⟨Z1057,Z2304,Z3617,Z4167⟩,⟨(R u90 Z1413 90),Z2683,Z3878,(R u90 Z1413 90)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1745 u114 114),(R (R Z2880 u52 52) u64 64),Z3997⟩,⟨(R u71 Z729 71),(R u48 Z2019 48),Z3318,Z4098⟩,⟨(R u7 Z1113 7),Z2362,Z3733,(R u7 Z1113 7)⟩,⟨Z1485,(R (R Z2748 u113 113) u125 125),(R Z3910 u91 91),Z1485⟩⟩,⟨⟨(R u90 Z459 90),Z1841,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),Z4026⟩,⟨(R u50 Z858 50),Z2122,Z3378,Z4118⟩,⟨Z1174,Z2422,Z3792,Z1174⟩,⟨Z1540,Z2781,Z3933,Z1540⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1623,Z2814,(R Z3959 u107 107)⟩,⟨Z599,(R u6 Z1915 6),(R (R Z3209 u122 122) u125 125),(R Z4064 u91 91)⟩,⟨Z1001,(R u48 (R u44 Z2235 44) 48),Z3577,Z4155⟩,⟨(R Z1347 u59 59),(R (R Z2615 u52 52) u59 59),Z3858,(R Z1347 u59 59)⟩⟩,⟨⟨(R u70 Z277 70),Z1693,Z2843,Z3979⟩,⟨(R u70 Z679 70),(R u7 Z1977 7),Z3294,(R Z4084 u93 93)⟩,⟨(R u6 Z1073 6),(R (R Z2327 u105 105) u125 125),Z3633,(R u6 Z1073 6)⟩,⟨(R u90 Z1417 90),Z2693,Z3882,(R u90 Z1417 90)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1760,(R (R Z2884 u52 52) u64 64),Z4009⟩,⟨(R u48 Z749 48),Z2043,Z3325,Z4102⟩,⟨(R u7 Z1127 7),Z2374,Z3761,(R u7 Z1127 7)⟩,⟨(R Z1502 u26 26),Z2753,Z3914,(R Z1502 u26 26)⟩⟩,⟨⟨(R Z469 u73 73),(R Z1849 u108 108),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4030⟩,⟨Z898,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3385,Z4122⟩,⟨Z1191,(R u48 (R u44 Z2436 44) 48),Z3806,Z1191⟩,⟨Z1546,Z2788,Z3937,Z1546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1570,(R Z2802 u114 114),Z3944⟩,⟨Z496,Z1866,Z3158,Z4036⟩,⟨Z916,(R u44 Z2179 44),Z3491,(R Z4129 u107 107)⟩,⟨Z1210,(R u57 (R u50 Z2490 50) 57),Z3828,Z1210⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1639,Z2820,Z3968⟩,⟨(R u6 Z647 6),(R u70 Z1940 70),(R (R Z3235 u61 61) u64 64),(R Z4071 u91 91)⟩,⟨Z1019,(R u44 Z2243 44),Z3596,Z4160⟩,⟨Z1383,(R (R Z2644 u113 113) u123 123),Z3866,Z1383⟩⟩,⟨⟨(R u7 Z286 7),(R u50 Z1710 50),Z2849,(R Z3987 u93 93)⟩,⟨(R u71 Z714 71),(R u71 Z1999 71),Z3303,(R Z4089 u93 93)⟩,⟨(R u70 Z1091 70),(R u48 Z2332 48),Z3661,(R u70 Z1091 70)⟩,⟨Z1430,Z2700,Z3897,Z1430⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z1797 u107 107),Z2896,(R Z4017 u91 91)⟩,⟨Z777,(R u57 Z2072 57),Z3335,Z4109⟩,⟨(R u71 Z1150 71),(R u48 Z2383 48),Z3776,(R u71 Z1150 71)⟩,⟨Z1523,(R u50 Z2759 50),(R Z3920 u107 107),Z1523⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1598,Z2807,(R Z3951 u93 93)⟩,⟨(R Z577 u108 108),Z1886,(R (R Z3182 u61 61) u64 64),Z4042⟩,⟨Z952,(R u44 Z2225 44),Z3517,Z4135⟩,⟨(R u90 (R u89 Z1298 89) 90),(R u57 Z2499 57),Z3833,(R u90 (R u89 Z1298 89) 90)⟩⟩,⟨⟨Z188,(R u1 Z1649 1),Z2833,Z3972⟩,⟨(R u70 Z664 70),(R u70 Z1949 70),Z3257,(R Z4075 u91 91)⟩,⟨Z1034,(R Z2299 u61 61),Z3614,Z4164⟩,⟨Z1394,Z2679,Z3875,Z1394⟩⟩,⟨⟨(R u71 Z309 71),Z1730,Z2857,Z3994⟩,⟨(R u71 Z723 71),(R u71 Z2004 71),(R Z3315 u112 112),Z4093⟩,⟨(R u70 Z1102 70),(R u48 Z2345 48),Z3690,(R u70 Z1102 70)⟩,⟨(R (R Z1454 u25 25) u61 61),(R Z2726 u61 61),Z3904,(R (R Z1454 u25 25) u61 61)⟩⟩,⟨⟨(R u1 Z383 1),(R u44 Z1804 44),Z2908,Z4021⟩,⟨(R u1 Z798 1),(R u57 Z2081 57),Z3373,(R Z4113 u107 107)⟩,⟨(R u71 Z1156 71),(R u48 Z2388 48),Z3786,(R u71 Z1156 71)⟩,⟨Z1534,Z2768,Z3929,Z1534⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z1612 u64 64),Z2811,Z3955⟩,⟨Z584,(R Z1900 u69 69),(R (R Z3205 u122 122) u125 125),Z4046⟩,⟨(R Z977 u52 52),(R u48 (R u44 Z2230 44) 48),Z3572,Z4139⟩,⟨(R (R Z1344 u25 25) u59 59),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3840,(R (R Z1344 u25 25) u59 59)⟩⟩,⟨⟨(R u6 Z256 6),(R u65 Z1673 65),Z2839,Z3976⟩,⟨(R u70 Z674 70),(R u7 Z1965 7),(R (R Z3263 u123 123) u125 125),(R Z4079 u93 93)⟩,⟨(R u6 Z1060 6),(R (R Z2323 u105 105) u125 125),Z3619,(R u6 Z1060 6)⟩,⟨(R u90 Z1414 90),Z2690,Z3879,(R u90 Z1414 90)⟩⟩,⟨⟨(R u71 Z313 71),Z1746,(R (R Z2881 u52 52) u64 64),Z4003⟩,⟨(R u71 Z730 71),(R u48 Z2025 48),Z3319,Z4099⟩,⟨(R u7 Z1116 7),Z2363,Z3735,(R u7 Z1116 7)⟩,⟨Z1491,(R Z2750 u125 125),(R Z3911 u93 93),Z1491⟩⟩,⟨⟨Z460,(R Z1846 u108 108),Z3052,Z4027⟩,⟨(R Z866 u26 26),(R u44 Z2128 44),Z3380,Z4119⟩,⟨Z1178,Z2424,Z3801,Z1178⟩,⟨Z1541,Z2782,Z3934,Z1541⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1634,Z2815,(R Z3960 u107 107)⟩,⟨(R Z602 u5 5),(R u6 Z1918 6),Z3211,(R Z4065 u91 91)⟩,⟨Z1002,(R u48 (R u44 Z2236 44) 48),Z3579,Z4156⟩,⟨(R (R Z1348 u25 25) u59 59),(R (R Z2616 u52 52) u59 59),Z3859,(R (R Z1348 u25 25) u59 59)⟩⟩,⟨⟨(R u70 Z278 70),(R u50 Z1696 50),Z2844,Z3980⟩,⟨Z686,(R u7 Z1978 7),Z3295,(R Z4085 u93 93)⟩,⟨(R u6 Z1074 6),(R (R Z2328 u105 105) u125 125),Z3641,(R u6 Z1074 6)⟩,⟨Z1418,(R Z2694 u114 114),Z3883,Z1418⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1763,(R (R Z2885 u52 52) u64 64),Z4010⟩,⟨Z751,(R Z2059 u112 112),Z3327,(R Z4103 u107 107)⟩,⟨(R u7 Z1130 7),(R Z2377 u112 112),Z3762,(R u7 Z1130 7)⟩,⟨(R u90 Z1518 90),(R u50 Z2754 50),Z3915,(R u90 Z1518 90)⟩⟩,⟨⟨Z480,(R Z1850 u108 108),(R (R Z3100 u122 122) u123 123),Z4031⟩,⟨Z903,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3390,(R Z4123 u107 107)⟩,⟨Z1200,(R u48 Z2437 48),Z3809,Z1200⟩,⟨Z1547,Z2793,Z3938,Z1547⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R Z1581 u91 91) u93 93),(R Z2804 u114 114),Z3946⟩,⟨(R (R (R Z526 u73 73) u91 91) u107 107),Z1869,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4037⟩,⟨(R (R Z945 u81 81) u91 91),Z2181,Z3495,(R Z4130 u107 107)⟩,⟨Z1212,(R u57 (R u50 Z2493 50) 57),Z3829,Z1212⟩⟩,⟨⟨Z141,Z1640,Z2821,Z3969⟩,⟨(R u6 Z653 6),(R u70 Z1941 70),(R (R Z3236 u59 59) u64 64),(R Z4072 u91 91)⟩,⟨Z1022,Z2276,Z3602,Z4161⟩,⟨Z1384,(R Z2645 u123 123),Z3868,Z1384⟩⟩,⟨⟨(R u7 Z287 7),Z1715,Z2850,Z3989⟩,⟨(R u71 Z717 71),(R u71 Z2000 71),Z3305,Z4090⟩,⟨(R u70 Z1093 70),(R u48 Z2333 48),Z3663,(R u70 Z1093 70)⟩,⟨(R (R Z1450 u25 25) u61 61),Z2712,Z3901,(R (R Z1450 u25 25) u61 61)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z1798 u107 107),Z2898,(R Z4018 u93 93)⟩,⟨(R Z787 u112 112),(R u57 Z2074 57),Z3339,Z4110⟩,⟨(R u71 Z1152 71),(R u48 Z2384 48),Z3778,(R u71 Z1152 71)⟩,⟨(R u90 Z1525 90),(R u50 Z2764 50),Z3922,(R u90 Z1525 90)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z1609 u64 64),Z2808,(R Z3952 u93 93)⟩,⟨(R Z578 u108 108),Z1889,(R (R Z3184 u58 58) u64 64),Z4043⟩,⟨Z953,(R u44 Z2226 44),Z3519,Z4136⟩,⟨(R u90 (R u89 Z1301 89) 90),(R u57 Z2502 57),Z3835,(R u90 (R u89 Z1301 89) 90)⟩⟩,⟨⟨Z189,(R u1 Z1653 1),Z2834,Z3973⟩,⟨(R u70 Z667 70),(R u70 Z1950 70),(R (R Z3258 u123 123) u125 125),(R Z4076 u91 91)⟩,⟨(R (R (R Z1051 u69 69) u81 81) u93 93),(R Z2300 u61 61),Z3615,Z4165⟩,⟨Z1395,Z2681,Z3876,Z1395⟩⟩,⟨⟨(R u71 Z310 71),(R Z1742 u114 114),Z2858,(R Z3995 u107 107)⟩,⟨(R u71 Z726 71),Z2005,(R Z3316 u112 112),Z4096⟩,⟨(R u70 Z1103 70),Z2360,Z3710,(R u70 Z1103 70)⟩,⟨Z1481,Z2729,Z3905,Z1481⟩⟩,⟨⟨(R u1 Z386 1),Z1828,Z2909,(R Z4022 u107 107)⟩,⟨Z845,(R u57 Z2083 57),Z3375,Z4114⟩,⟨Z1163,(R u48 Z2392 48),Z3787,Z1163⟩,⟨Z1535,(R u50 Z2770 50),Z3930,Z1535⟩⟩⟩,⟨⟨⟨Z88,(R Z1613 u64 64),Z2812,Z3956⟩,⟨Z590,(R Z1901 u69 69),(R (R Z3206 u122 122) u125 125),Z4047⟩,⟨Z993,(R u44 Z2232 44),Z3574,Z4153⟩,⟨(R (R Z1345 u25 25) u59 59),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3841,(R (R Z1345 u25 25) u59 59)⟩⟩,⟨⟨(R u6 Z257 6),(R u65 Z1679 65),Z2840,Z3977⟩,⟨(R u70 Z676 70),(R u7 Z1971 7),Z3291,(R (R Z4080 u93 93) u107 107)⟩,⟨(R u6 Z1063 6),(R (R Z2325 u105 105) u125 125),Z3620,(R u6 Z1063 6)⟩,⟨(R u90 Z1415 90),Z2691,Z3880,(R u90 Z1415 90)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1752,(R Z2882 u52 52),Z4005⟩,⟨(R u71 Z732 71),(R u48 Z2028 48),Z3320,Z4100⟩,⟨(R u7 Z1118 7),Z2365,Z3739,(R u7 Z1118 7)⟩,⟨Z1496,(R (R Z2751 u113 113) u125 125),(R Z3912 u93 93),Z1496⟩⟩,⟨⟨(R u90 Z463 90),(R Z1847 u108 108),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4028⟩,⟨(R u90 Z882 90),(R Z2142 u58 58),Z3382,Z4120⟩,⟨Z1181,(R (R Z2430 u107 107) u112 112),Z3803,Z1181⟩,⟨Z1544,Z2783,Z3935,Z1544⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1635,Z2817,Z3961⟩,⟨(R (R (R Z627 u69 69) u73 73) u93 93),(R u6 Z1923 6),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4066 u91 91)⟩,⟨Z1003,(R u48 (R u44 Z2240 44) 48),Z3589,Z4157⟩,⟨Z1375,(R (R Z2618 u52 52) u59 59),Z3860,Z1375⟩⟩,⟨⟨(R u70 Z279 70),(R u50 Z1701 50),Z2845,Z3981⟩,⟨(R u7 Z697 7),(R u71 Z1988 71),Z3297,(R Z4086 u93 93)⟩,⟨(R u6 Z1077 6),Z2329,Z3644,(R u6 Z1077 6)⟩,⟨Z1419,(R Z2695 u114 114),Z3884,Z1419⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1768,Z2886,Z4011⟩,⟨(R u48 Z755 48),(R Z2061 u112 112),Z3328,Z4104⟩,⟨(R u71 Z1139 71),(R Z2379 u112 112),Z3763,(R u71 Z1139 71)⟩,⟨(R u90 Z1519 90),Z2755,Z3916,(R u90 Z1519 90)⟩⟩,⟨⟨Z484,(R Z1851 u108 108),(R (R (R Z3101 u108 108) u122 122) u123 123),(R Z4033 u91 91)⟩,⟨Z905,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3425,(R Z4126 u107 107)⟩,⟨Z1202,(R u48 Z2444 48),Z3823,Z1202⟩,⟨Z1549,Z2794,Z3941,Z1549⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
