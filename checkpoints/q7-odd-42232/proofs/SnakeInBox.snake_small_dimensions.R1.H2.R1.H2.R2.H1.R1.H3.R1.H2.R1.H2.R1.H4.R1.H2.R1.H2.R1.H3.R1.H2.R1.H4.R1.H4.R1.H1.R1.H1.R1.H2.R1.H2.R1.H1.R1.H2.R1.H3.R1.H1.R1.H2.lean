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
private def s2105252 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 109963242962996) (lf 286725) (lf 286725)) (lf 12819226791) (lf 999917328870719638) (lf 3293443)) (node (node (lf 46731190509587) (lf 17047486590) (lf 46731190509587) (lf 46731190509587)) (lf 105015911276715) (lf 9371950412022486253726) (lf 3424565)) (node (lf 120409073901723) (lf 1613893) (lf 7584194667) (lf 3506533)) (node (lf 56628540137507) (lf 100344827939109294114947140) (lf 1859795) (lf 14362001415))) (node (node (node (lf 110512261243017) (lf 128655075131446) (lf 110512261243017) (lf 110512261243017)) (lf 1482805) (lf 136904298930377) (lf 3326221)) (node (lf 47830433718291) (lf 103916399665325) (lf 23891640388) (lf 3408193)) (node (lf 12684894365) (lf 12027736546106405347334) (lf 62129856897103) (lf 3441009)) (node (lf 1333088032240467976) (lf 14966989007) (lf 140754200363192) (lf 12482723857))) (node (node (node (lf 1679517) (lf 119860189937736) (lf 1679517) (lf 1679517)) (lf 170428463505430) (lf 999919527894007962) (lf 3375385)) (node (lf 117659959279767) (lf 8523341871) (lf 1071984270166999206) (lf 3490121)) (node (lf 12819095707) (lf 1477220814650114056) (lf 140203907735759) (lf 3416479)) (node (lf 128654538801323) (lf 8855378520966094717072) (lf 1933500) (lf 16107044881))) (node (node (node (lf 113261375897744) (lf 15034138710) (lf 113261375897744) (lf 113261375897744)) (lf 136901614297241) (lf 123710025195679) (lf 3211559)) (node (lf 119309428007061) (lf 4228358193) (lf 1080992019110232232) (lf 3424599)) (node (lf 2751766563) (lf 120410416455883) (lf 1657386792662171728) (lf 14362001413)) (node (lf 12684992677) (lf 972894631594852500) (lf 17249067257) (lf 136349643374616)))) (node (node (node (node (lf 172037) (lf 15033860148) (lf 172037) (lf 172037)) (lf 1450033) (lf 123709622509769) (lf 3449251)) (node (node (lf 46732801155093) (lf 139653412798566) (lf 46732801155093) (lf 46732801155093)) (lf 855787295844221082) (lf 141302345490593) (lf 3359031)) (node (lf 1286173) (lf 11953868503918762827780) (lf 13429734148749316948012) (lf 3424615)) (node (lf 88859811120685952352403462) (lf 15906513101) (lf 2039929) (lf 15704342535))) (node (node (node (lf 368657) (lf 109963645616186) (lf 368657) (lf 368657)) (lf 169328347742228) (lf 9150562459341049888920) (lf 3260687)) (node (lf 30238650327059) (lf 12685107357) (lf 195720318058532) (lf 3547567)) (node (lf 2214846491) (lf 127007486189767) (lf 69826438324327) (lf 3375481)) (node (lf 6789194545579406164104) (lf 16040714443) (lf 1040491) (lf 14227767313))) (node (node (node (lf 385041) (lf 131954818023496) (lf 385041) (lf 385041)) (lf 100617327796375) (lf 1567303803656044572) (lf 3490073)) (node (lf 18143619751945) (lf 105015911309487) (lf 136905372803303) (lf 3457357)) (node (lf 14966841503) (lf 128106595131529) (lf 131407411994799) (lf 3473791)) (node (lf 4094042157) (lf 14698602707) (lf 8523735103) (lf 17046683665))) (node (node (node (lf 401425) (lf 136353804124246) (lf 401425) (lf 401425)) (lf 136901614182553) (lf 140202833862863) (lf 3375401)) (node (lf 7969822186296669536392) (lf 175926021685280) (lf 13355938164705535279146) (lf 3391835)) (node (lf 3557138469) (lf 129207314784459) (lf 132507192107241) (lf 15704342533)) (node (lf 3288719399) (lf 52232641372183) (lf 141304358969569) (lf 102265856147496)))) (node (node (node (node (lf 188423) (lf 136351522422836) (lf 188423) (lf 188423)) (lf 7583703085) (lf 119311441666201) (lf 3383707)) (node (node (lf 99516339658901) (lf 136355548954736) (lf 99516339658901) (lf 99516339658901)) (lf 1548349) (lf 1153045214564909216) (lf 3506487)) (node (lf 6241394717) (lf 117111747322053) (lf 16175177933) (lf 3359083)) (node (lf 127005875364007) (lf 5436465223) (lf 3080313) (lf 10200743953))) (node (node (node (lf 368669) (lf 15033909306) (lf 368669) (lf 368669)) (lf 101716973625493) (lf 6241869851) (lf 3391763)) (node (lf 84022336846697872777953286) (lf 1564735) (lf 196819964190758) (lf 3162439)) (node (lf 6375596059) (lf 15503909063) (lf 110621361574202983892762670) (lf 3473785)) (node (lf 8560118009301034107016) (lf 8781650092566125297862) (lf 876603) (lf 14630469649))) (node (node (node (lf 647215) (lf 119860995244116) (lf 647215) (lf 647215)) (lf 828762948696850582) (lf 52232909938719) (lf 3211553)) (node (lf 1261025489527668744) (lf 140200551866527) (lf 136904835915945) (lf 3260753)) (node (lf 10625473221738958618640) (lf 7969930299079227113608) (lf 140203773452463) (lf 1187845)) (node (lf 7315365933) (lf 51132995510293) (lf 141304358887615) (lf 102264782405656))) (node (node (node (lf 1450129) (lf 128657491050586) (lf 1450129) (lf 1450129)) (lf 1116994424628641944) (lf 122610245099679) (lf 3506473)) (node (lf 50029725442067) (lf 1663173) (lf 130307900334251) (lf 3162463)) (node (lf 12081004709) (lf 15772377291) (lf 141303419363561) (lf 1187847)) (node (lf 7449600047) (lf 1540282755446259734) (lf 17248952545) (lf 15033761832)))) (node (node (node (node (lf 40134926082057) (lf 116560447045686) (lf 40134926082057) (lf 40134926082057)) (lf 12282405043) (lf 123709622493337) (lf 3195149)) (node (lf 98966516727957) (lf 33539064504349) (lf 15772475619) (lf 3277117)) (node (lf 10805813403) (lf 56630151028807) (lf 62129856929895) (lf 3285391)) (node (lf 1384489) (lf 6375989319) (lf 141303956185273) (lf 12080021521))) (node (node (node (lf 1286289) (lf 136351925076026) (lf 1286289) (lf 1286289)) (lf 846776247694688404) (lf 122060489244874) (lf 3162391)) (node (lf 118209782161559) (lf 8523341883) (lf 131407277777095) (lf 3342663)) (node (lf 10805829787) (lf 44535120453701) (lf 132507192090799) (lf 3187075)) (node (lf 102816082665643) (lf 123709085573321) (lf 2097388) (lf 15435874321))) (node (node (node (lf 1695889) (lf 131955623329876) (lf 1695889) (lf 1695889)) (lf 101717107974297) (lf 12913288357382577569822) (lf 3227941)) (node (lf 119307817394327) (lf 1144019321196298414) (lf 132506789159081) (lf 3473749)) (node (lf 1008894837687255184) (lf 8560262142083443753096) (lf 9372022478413690945710) (lf 12214255621)) (node (lf 15906218155) (lf 119311307530437) (lf 140754603065534) (lf 15033630744))) (node (node (node (lf 1234000593027235859) (lf 15436873830) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 105016045559963) (lf 140202699579551) (lf 3309867)) (node (lf 10404368998033204142098) (lf 1728711) (lf 1071986469458493610) (lf 3375461)) (node (lf 30239724216359) (lf 7315529805) (lf 8892402629997261095088) (lf 12214255623)) (node (lf 16040468655) (lf 999917878962176198) (lf 3187075) (lf 136350717116456))))) (node (node (node (node (node (lf 286739) (lf 116560312827956) (lf 286739) (lf 286739)) (lf 16040452263) (lf 123709622509781) (lf 3318163)) (node (node (lf 46732801122323) (lf 128658296356966) (lf 46732801122323) (lf 46732801122323)) (lf 105015911211163) (lf 141302345490649) (lf 3473717)) (node (lf 102265185861787) (lf 5167980613) (lf 7315742797) (lf 3539301)) (node (lf 56628540203047) (lf 13758980293) (lf 1859763) (lf 14630469639))) (node (node (node (lf 109961364504713) (lf 131953610063926) (lf 109961364504713) (lf 109961364504713)) (lf 33538661720085) (lf 123709622395033) (lf 3162383)) (node (lf 30238650343447) (lf 103916399665309) (lf 23891640356) (lf 3440961)) (node (lf 12684861589) (lf 14430052551) (lf 62129856897071) (lf 3457393)) (node (lf 1333091880732508168) (lf 16040730831) (lf 140754200232120) (lf 12483436602))) (node (node (node (lf 1679533) (lf 15034024008) (lf 1679533) (lf 1679533)) (lf 170427993604118) (lf 51133398294605) (lf 3408153)) (node (lf 1253401) (lf 8523341855) (lf 1044962122311188646) (lf 3539273)) (node (lf 14966579355) (lf 1477224663142154248) (lf 140203907735727) (lf 3359103)) (node (lf 1417261) (lf 14430150867) (lf 17181802684) (lf 16107315312))) (node (node (node (lf 1187857) (lf 126458199326806) (lf 1187857) (lf 1187857)) (lf 101716973658265) (lf 123710025162959) (lf 3227943)) (node (lf 119309428072601) (lf 4094042145) (lf 1117020816129196200) (lf 3473751)) (node (lf 3557072931) (lf 129206509478091) (lf 1657386792662171696) (lf 14630469637)) (node (lf 15906218149) (lf 117112082825364) (lf 17249067249) (lf 139648178307096)))) (node (node (node (node (lf 303109) (lf 126455917625396) (lf 303109) (lf 303109)) (lf 3288719401) (lf 136904298930391) (lf 3482023)) (node (node (lf 46732801187861) (lf 131957099724906) (lf 46732801187861) (lf 46732801187861)) (lf 855787295844155546) (lf 141302345441441) (lf 3408183)) (node (lf 2214830107) (lf 13758963909) (lf 16175177963) (lf 3457383)) (node (lf 100617059377319) (lf 15906480325) (lf 3080313) (lf 16107044871))) (node (node (node (lf 630801) (lf 116560715481146) (lf 630801) (lf 630801)) (lf 1387141674136010772) (lf 9150593986187843141784) (lf 3293455)) (node (lf 47830836371475) (lf 12685058221) (lf 1892455) (lf 3195205)) (node (lf 2214846487) (lf 127008023060679) (lf 61030076833871) (lf 3408249)) (node (lf 8560081976655523119240) (lf 14966972615) (lf 1040475) (lf 14228267092))) (node (node (node (lf 647185) (lf 136352864600136) (lf 647185) (lf 647185)) (lf 105015642742935) (lf 1826911) (lf 3162395)) (node (lf 1261025489527685140) (lf 105015911309471) (lf 132506789404873) (lf 3178833)) (node (lf 1318945) (lf 128107668971721) (lf 140203773485263) (lf 3539327)) (node (lf 7315267629) (lf 1761491) (lf 8523604031) (lf 17046839422))) (node (node (node (lf 663569) (lf 139652339056726) (lf 663569) (lf 663569)) (lf 833265998702641304) (lf 140202833862815) (lf 3408169)) (node (lf 7969822190145161576584) (lf 175926021586976) (lf 131407546245347) (lf 3244381)) (node (lf 88253503491431971867082756) (lf 14698537163) (lf 141303419363565) (lf 16107044869)) (node (lf 7449485359) (lf 188022797295686) (lf 141304358904033) (lf 116559507521576)))) (node (node (node (node (lf 319495) (lf 139650057355316) (lf 319495) (lf 319495)) (lf 7583703081) (lf 136903762043033) (lf 3211529)) (node (node (lf 117108525703317) (lf 139654083887216) (lf 117108525703317) (lf 117108525703317)) (lf 4094124085) (lf 1153045214564843680) (lf 3522871)) (node (lf 4093878293) (lf 116561924391109) (lf 16175177901) (lf 3342701)) (node (lf 100067236446375) (lf 6376005711) (lf 3080313) (lf 10201735192))) (node (node (node (lf 630813) (lf 126456320278586) (lf 630813) (lf 630813)) (lf 846777897163571364) (lf 12765570287955624935450) (lf 3522835)) (node (lf 84023517438318590189256710) (lf 4228341815) (lf 1612349146650951718) (lf 3211591)) (node (lf 4228112407) (lf 127008023109831) (lf 132507192090855) (lf 3506553)) (node (lf 1400875) (lf 1712209) (lf 745531) (lf 14630920282))) (node (node (node (lf 9961593105864873607174) (lf 15034122324) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 855785096552431766) (lf 69825364418639) (lf 3277089)) (node (lf 88520954929301) (lf 140200551833775) (lf 128108608430249) (lf 3342673)) (node (lf 123705863954585) (lf 8560226109437932765320) (lf 8855513644349823500462) (lf 10200743941)) (node (lf 11879686315) (lf 186923151433796) (lf 141304358756543) (lf 109961363914776))) (node (node (node (lf 1712273) (lf 131956025983066) (lf 1712273) (lf 1712273)) (lf 1116994424494424216) (lf 140202699612367) (lf 3522857)) (node (lf 50031738724379) (lf 1728709) (lf 130307900137643) (lf 3318163)) (node (lf 1368103) (lf 1679437) (lf 141303419347177) (lf 10200743943)) (node (lf 11879702699) (lf 122610110881991) (lf 141303956250849) (lf 126455112319016)))) (node (node (node (node (lf 79790579942186610048679940) (lf 119858981978166) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12550840499) (lf 136903762026697) (lf 3244301)) (node (lf 116558702772373) (lf 4094074925) (lf 1892579) (lf 3309887)) (node (lf 10537361557) (lf 56630687899719) (lf 69826572574827) (lf 3342703)) (node (lf 26940786663461) (lf 7449731143) (lf 141303956054201) (lf 12080783412))) (node (node (node (lf 1417361) (lf 139650460008506) (lf 1417361) (lf 1417361)) (lf 846777897163456660) (lf 122060489244826) (lf 3211543)) (node (lf 118209782210711) (lf 4228309039) (lf 131407277777063) (lf 3375433)) (node (lf 12819112095) (lf 40136939708425) (lf 140203907735783) (lf 3195259)) (node (lf 129205167038635) (lf 123709085556937) (lf 17181802684) (lf 15436226662))) (node (node (node (lf 1433759) (lf 136353669906516) (lf 1433759) (lf 1433759)) (lf 136901614297269) (lf 123710025195735) (lf 3309861)) (node (lf 101715631349909) (lf 1144019321196298398) (lf 136904835670185) (lf 3490133)) (node (lf 2617548835) (lf 1663051) (lf 1974385) (lf 12482723845)) (node (lf 11879686309) (lf 118761551708356) (lf 140754602934462) (lf 126454038577176))) (node (node (node (lf 1220629) (lf 15705309290) (lf 1220629) (lf 1220629)) (lf 103916399648939) (lf 8265145767599913156766) (lf 3326251)) (node (lf 102815008792731) (lf 1859783) (lf 1062978719843958954) (lf 3391845)) (node (lf 56628003282983) (lf 6241755205) (lf 9445818464107209818288) (lf 12482723847)) (node (lf 11745452199) (lf 999917878962176150) (lf 3195139) (lf 139649252048936))))) (node (node (node (node (node (lf 1161947396767268868) (lf 117659824472116) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 16040583343) (lf 136903762043093) (lf 3350935)) (node (node (lf 29139004497941) (lf 131956831289446) (lf 29139004497941) (lf 29139004497941)) (lf 102816351084699) (lf 123710025179297) (lf 3506485)) (node (lf 119857371906203) (lf 5704851525) (lf 7584194637) (lf 3359079)) (node (lf 88858040197222780681601030) (lf 15906480331) (lf 1728691) (lf 1835015))) (node (node (node (lf 109962438246537) (lf 136351656640566) (lf 109962438246537) (lf 109962438246537)) (lf 169328817643556) (lf 136904298930329) (lf 3211535)) (node (lf 47830836387863) (lf 12685107381) (lf 23891312676) (lf 3473729)) (node (lf 846764701413228692) (lf 15503794375) (lf 69826572574799) (lf 3482023)) (node (lf 1333091880732491784) (lf 13893198023) (lf 136904768684216) (lf 13422362641))) (node (node (node (lf 112161730035856) (lf 126457259802696) (lf 112161730035856) (lf 112161730035856)) (lf 1396149973036613654) (lf 51133398294557) (lf 3424537)) (node (lf 18143619768341) (lf 69823216672815) (lf 1071984270166769830) (lf 3162443)) (node (lf 12819095703) (lf 1477224663142137864) (lf 140203773485287) (lf 3383707)) (node (lf 3020251173) (lf 14698586323) (lf 2089087) (lf 16643981329))) (node (node (node (lf 139273) (lf 128657222615126) (lf 139273) (lf 139273)) (lf 136901614280873) (lf 140202833862871) (lf 3309863)) (node (lf 6789122479188201341064) (lf 1441185969645944864) (lf 1117024664621220008) (lf 3490135)) (node (lf 3020234789) (lf 14698520779) (lf 1657386792661942320) (lf 1835013)) (node (lf 15906349229) (lf 118761551593620) (lf 17249067233) (lf 98967321215016)))) (node (node (node (node (lf 565253) (lf 128654940913716) (lf 565253) (lf 565253)) (lf 7583703087) (lf 123709622509721) (lf 3514795)) (node (node (lf 83417800140907063963435012) (lf 136355146301546) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 846779546229620890) (lf 1153045214564909264) (lf 3424567)) (node (lf 2214830101) (lf 14295834821) (lf 15906726093) (lf 3506535)) (node (lf 127005338443943) (lf 1062963875027697860) (lf 3080313) (lf 16643981319))) (node (node (node (lf 237573) (lf 117660227125306) (lf 237573) (lf 237573)) (lf 103916265447603) (lf 1794139) (lf 3326223)) (node (lf 47832446984211) (lf 12685058205) (lf 61029808136231) (lf 3293509)) (node (lf 4228128799) (lf 14430101703) (lf 69826438291535) (lf 3424633)) (node (lf 8560118005452542083208) (lf 16040714439) (lf 1040443) (lf 14362001425))) (node (node (node (lf 385055) (lf 139651399532616) (lf 385055) (lf 385055)) (lf 855785096552530086) (lf 52232909938767) (lf 3244315)) (node (lf 1261021641035644936) (lf 140200551866551) (lf 132506789404841) (lf 3211601)) (node (lf 2214846489) (lf 128107132035209) (lf 140203773485231) (lf 57349)) (node (lf 4094009381) (lf 1794259) (lf 1720444884026638398) (lf 92369177608216))) (node (node (node (lf 1187977) (lf 15034171482) (lf 1187977) (lf 1187977)) (lf 1116994424628740264) (lf 122610245099727) (lf 3424553)) (node (lf 7969822190145161560200) (lf 175925887369248) (lf 131407546245323) (lf 3277149)) (node (lf 99517413531813) (lf 15772278987) (lf 132507192107217) (lf 16643981317)) (node (lf 4228243495) (lf 188022797295638) (lf 17249018097) (lf 117659019165736)))) (node (node (node (node (lf 581639) (lf 102266795671606) (lf 581639) (lf 581639)) (lf 132503030849705) (lf 123709622493385) (lf 3227913)) (node (node (lf 117110136316053) (lf 139654620758136) (lf 117110136316053) (lf 117110136316053)) (lf 4094124077) (lf 9445746397715736690848) (lf 3359035)) (node (lf 6241361941) (lf 1630279) (lf 1080994218401956012) (lf 3162479)) (node (lf 126455515512999) (lf 7449747535) (lf 3080313) (lf 11274616849))) (node (node (node (lf 630829) (lf 128655343566906) (lf 630829) (lf 630829)) (lf 846777897163571348) (lf 122610245066907) (lf 3195157)) (node (lf 100615985504407) (lf 4228341807) (lf 196819494158374) (lf 3227975)) (node (lf 6375596055) (lf 1035945575865450695) (lf 140203907735787) (lf 3539321)) (node (lf 10994520702001000833058) (lf 62127843418185) (lf 1702429935492874298) (lf 1835025))) (node (node (node (lf 1302673) (lf 126458065109076) (lf 1302673) (lf 1302673)) (lf 855784546461073558) (lf 69825364418591) (lf 3178789)) (node (lf 101715094462613) (lf 140200551833759) (lf 136905372803273) (lf 3375445)) (node (lf 123705863938201) (lf 8560262138234951729288) (lf 9372026984762365821102) (lf 11274616837)) (node (lf 11611234469) (lf 186923151433748) (lf 140203773386943) (lf 116558433779736))) (node (node (node (lf 1543675923) (lf 136354072559706) (lf 1543675923) (lf 1543675923)) (lf 1531963) (lf 140202699612319) (lf 3162411)) (node (lf 50031738707987) (lf 1859781) (lf 1071986469458690250) (lf 3342687)) (node (lf 30239321546787) (lf 5436448837) (lf 132507057856721) (lf 11274616839)) (node (lf 11879702695) (lf 122610110881943) (lf 1157564758855909600) (lf 128654135607336)))) (node (node (node (node (lf 79791760533807327459983364) (lf 15033876534) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12550856883) (lf 119311307448473) (lf 3260685)) (node (lf 1237015) (lf 4094074909) (lf 1925347) (lf 3350935)) (node (lf 12684861595) (lf 56630687948871) (lf 62129856929871) (lf 3375473)) (node (lf 26940786647049) (lf 7449862223) (lf 136904835801273) (lf 12214255633))) (node (node (node (lf 1679505) (lf 116561655005256) (lf 1679505) (lf 1679505)) (lf 1499191) (lf 122060489179290) (lf 3227927)) (node (lf 100066162573463) (lf 4228309023) (lf 131407143297191) (lf 3408201)) (node (lf 14966595743) (lf 44535120437257) (lf 132507192058063) (lf 3219847)) (node (lf 129205167055019) (lf 132506252353737) (lf 2097340) (lf 15704342545))) (node (node (node (lf 1695903) (lf 139652204838996) (lf 1695903) (lf 1695903)) (lf 101717107875993) (lf 123710025195727) (lf 3326245)) (node (lf 101715094446217) (lf 1144019321196232862) (lf 1117024664621465800) (lf 3359063)) (node (lf 2885984291) (lf 1486237360290627659) (lf 62129856946257) (lf 13422362629)) (node (lf 12685025453) (lf 972894631594852500) (lf 1153061708313116862) (lf 128653061865496))) (node (node (node (lf 29138736029715) (lf 16107962480) (lf 29138736029715) (lf 29138736029715)) (lf 103916399648923) (lf 9371954918371161129118) (lf 3375413)) (node (lf 120407194837147) (lf 1728715) (lf 1071985919098699946) (lf 3424613)) (node (lf 56628540153895) (lf 7315497029) (lf 9445818464106941382832) (lf 13422362631)) (node (lf 12819226795) (lf 972895731106496662) (lf 3219847) (lf 100067638165556))))) (node (node (node (node (node (lf 73733) (lf 119858847760436) (lf 73733) (lf 73733)) (lf 8781505959783715651750) (lf 119311441764505) (lf 3416479)) (node (node (lf 46731190542357) (lf 136354877866086) (lf 46731190542357) (lf 46731190542357)) (lf 855787295844221098) (lf 141302345490641) (lf 3522869)) (node (lf 119859250970779) (lf 5704884293) (lf 7584194605) (lf 3408231)) (node (lf 88859811084653856798556166) (lf 14027432133) (lf 15168323762) (lf 15435874311))) (node (node (node (lf 237585) (lf 139650191573046) (lf 237585) (lf 237585)) (lf 169328817643540) (lf 136903761928345) (lf 3244303)) (node (lf 47832447000599) (lf 12685107373) (lf 195720318058532) (lf 3522881)) (node (lf 1302559) (lf 118211393167559) (lf 69826572574767) (lf 3252619)) (node (lf 128105521160359) (lf 14966972619) (lf 1153058409375531192) (lf 13422960712))) (node (node (node (lf 253969) (lf 128656283091016) (lf 253969) (lf 253969)) (lf 105015642841255) (lf 1567303803656110108) (lf 3473689)) (node (lf 18143619768329) (lf 96114251522628260181950494) (lf 1071983720075411622) (lf 3244363)) (node (lf 14966579351) (lf 128107132035269) (lf 131407411994831) (lf 3441023)) (node (lf 3288703013) (lf 1745107) (lf 8523735135) (lf 16644186232))) (node (node (node (lf 270353) (lf 131955757547606) (lf 270353) (lf 270353)) (lf 136901614280857) (lf 123710025162911) (lf 3326247)) (node (lf 7969714099905612644488) (lf 175926021685296) (lf 1925227) (lf 3539287)) (node (lf 3557105701) (lf 15772262603) (lf 1657386792527724592) (lf 15435874309)) (node (lf 1433647) (lf 1761367) (lf 141304358969585) (lf 100066832859176)))) (node (node (node (node (lf 73735) (lf 131953475846196) (lf 73735) (lf 73735)) (lf 3288703017) (lf 136903762043081) (lf 3547567)) (node (node (lf 83418980732527781374738436) (lf 139653681234026) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 855786745484361882) (lf 1013431976446263456) (lf 3473719)) (node (lf 4093911069) (lf 14295867589) (lf 15906726061) (lf 3539303)) (node (lf 127005875314855) (lf 1695823) (lf 3080313) (lf 17046683655))) (node (node (node (lf 368645) (lf 119859250413626) (lf 368645) (lf 368645)) (lf 103916265447573) (lf 6376104027) (lf 3358995)) (node (lf 47832447049751) (lf 851282596235411612) (lf 196819964190790) (lf 3342661)) (node (lf 6375612447) (lf 15503843527) (lf 69826438291503) (lf 3449251)) (node (lf 8560118009301034123400) (lf 16040845519) (lf 876635) (lf 14362484822))) (node (node (node (lf 647199) (lf 117661971955796) (lf 647199) (lf 647199)) (lf 855785096552530070) (lf 69825364451415) (lf 3178785)) (node (lf 1261025489527685128) (lf 140200551866543) (lf 136904835915977) (lf 3244369)) (node (lf 2214830105) (lf 8560262142083443769540) (lf 140203773452495) (lf 139269)) (node (lf 7315234853) (lf 1744981) (lf 141304358887647) (lf 100065759117336))) (node (node (node (lf 1319057) (lf 126458467762266) (lf 1319057) (lf 1319057)) (lf 1116994424628740248) (lf 140202699612375) (lf 3457321)) (node (lf 1269787) (lf 1630405) (lf 131407546245291) (lf 3342685)) (node (lf 11544101029) (lf 129207314800843) (lf 132507192107185) (lf 17046683653)) (node (lf 7449468967) (lf 188022327394326) (lf 17249018081) (lf 119858042454056)))) (node (node (node (node (lf 1122313) (lf 109963377180726) (lf 1122313) (lf 1122313)) (lf 1080961229026328720) (lf 136904298930389) (lf 3178765)) (node (lf 117110136348821) (lf 4094124061) (lf 1153045214162190496) (lf 3391803)) (node (lf 6241624093) (lf 47834058006599) (lf 1957999) (lf 3211631)) (node (lf 126456052433063) (lf 5302214727) (lf 141303956185305) (lf 11275477032))) (node (node (node (lf 9887797121271134814212) (lf 131953878499386) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 828761849185206420) (lf 122610245001371) (lf 3227925)) (node (lf 118208171548823) (lf 4228341791) (lf 131407277777123) (lf 3293511)) (node (lf 6375858207) (lf 1646665) (lf 132507192090831) (lf 3162491)) (node (lf 10994736874783114616866) (lf 12396576851988690042896) (lf 17248919741) (lf 1835153))) (node (node (node (lf 1433745) (lf 128657088397396) (lf 1433745) (lf 1433745)) (lf 101717107974313) (lf 12913148743045081579550) (lf 3195173)) (node (lf 119307280507029) (lf 860289795624386718) (lf 136905372803241) (lf 3391829)) (node (lf 725166411895472272) (lf 8560262142083443769480) (lf 9372026984762097385646) (lf 12080021509)) (node (lf 12684992683) (lf 186922681532436) (lf 140754603065566) (lf 119856968712216))) (node (node (node (lf 1812111379) (lf 139652607492186) (lf 1812111379) (lf 1812111379)) (lf 11584834534455803985946) (lf 140202699579599) (lf 3244331)) (node (lf 10404224882845128286226) (lf 1663175) (lf 1071986469458690218) (lf 3514795)) (node (lf 56627600613411) (lf 6241787981) (lf 9445818464107210014896) (lf 12080021511)) (node (lf 12819243183) (lf 122609976533143) (lf 3162371) (lf 131952670539816)))) (node (node (node (node (lf 79791760605864921497911300) (lf 126456051843126) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 102266796671155) (lf 136903762026649) (lf 3293453)) (node (lf 30238247673875) (lf 11658617006051033448476) (lf 7315431461) (lf 3375425)) (node (lf 10805813397) (lf 12027664488512367419398) (lf 69826572574823) (lf 3408241)) (node (lf 1333091880732508196) (lf 14027448519) (lf 140754200363224) (lf 12215001142))) (node (node (node (lf 1417373) (lf 117661166649416) (lf 1417373) (lf 1417373)) (lf 170428463505446) (lf 120410617757850) (lf 3277079)) (node (lf 117658348617879) (lf 8523341879) (lf 1071984270166999238) (lf 3457353)) (node (lf 10671579287) (lf 1477224663142154308) (lf 132507192058031) (lf 3342715)) (node (lf 102266259734699) (lf 8265082710607389065360) (lf 17181802684) (lf 15704662122))) (node (node (node (lf 1695919) (lf 119861129461846) (lf 1695919) (lf 1695919)) (lf 136901614297257) (lf 140202833862875) (lf 3162407)) (node (lf 119307280490633) (lf 1144019320927797406) (lf 1117024664621465768) (lf 3408215)) (node (lf 1351717) (lf 1486246157188972619) (lf 62129856946225) (lf 14227767301)) (node (lf 15906250925) (lf 118761551708308) (lf 140203706269886) (lf 131951596797976))) (node (node (node (lf 46730922074131) (lf 16644833400) (lf 46730922074131) (lf 46730922074131)) (lf 103916399583387) (lf 9371954918370892693662) (lf 3391797)) (node (lf 120409073885339) (lf 1017928978064261316) (lf 1941613) (lf 3457381)) (node (lf 56628003266595) (lf 7315628109) (lf 9445818463007429755056) (lf 14227767303)) (node (lf 16040452267) (lf 999917878962077846) (lf 3227907) (lf 102266661453876))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xff244bc18f0985 0x97407548998172 0xbd417884f49137 0x227e2d98830913b) (w 0x1892450c62500a5 0x1402985fb0e7a 0x22960c081831147 0xfe2453c36b05fd)) (q (w 0x163443f48a98656 0x225e2c188969157 0x22b6287850d0089 0x22b42e0827f09f1) (w 0x16a4418887b01fe 0x11cc1d788810b5a 0xf143db843f0872 0xedc30286d2915f))) (q (q (w 0xdac457467b8cf6 0x22c638284ae915f 0x218442186110636 0x101c20e872910f2) (w 0x2642c585170aa2 0xf6c1f1821b0bbe 0x1140ec82f1050e 0xf1407f8385086e)) (q (w 0x1edc0808061059e 0x22ce2de85e110fe 0x63418a84b510f1 0x59c18087f105fe) (w 0x81c25184a102e6 0xfaa45ac4ff03be 0xc3c17f88b7862a 0x86c40488b5008a)))) (q (q (q (w 0x22e63db82870b06 0xedc36287390d95 0xc7418d835d86ba 0x14641f584e90ac2) (w 0x161c1b9849b10f2 0x6cc0dc8285008a 0x1c4437d87211172 0x181c30486dd0e0a)) (q (w 0x1ca4395872d0c22 0x11bc2e788610b16 0x21fc45984390896 0xb3c2f185e110fa) (w 0xf1445780610b7a 0x13fc21687b70f6a 0x16a444080ff0202 0x13a41ae85608d8b))) (q (q (w 0x184430487110e42 0xc6c45587290e5a 0x126c43c8519063a 0x21843da831505fe) (w 0x22ae394858a86bb 0x22ce36e88af8c22 0x16241ae88b987d6 0x17842ec435d90c2)) (q (w 0x144443e835d10fe 0x7fc02283730716 0x13fc3db81b30372 0xe2c17f435d859e) (w 0xfac45a8315008a 0x181c36e87050df6 0x162c394872b0c22 0x20242f085cf10fe))))) (q (q (q (q (w 0xa1c2c1821b0b7a 0x112c237886106ba 0x3fc21687b70872 0xd762d48881059e) (w 0xc1c18283910cf5 0x12842b0815b036a 0x12c425784e90946 0x1c1438886fb0e42)) (q (w 0x1cb430886070c12 0x21e42c687290e56 0x178428b855110fe 0x144c43e85bd0bbe) (w 0xe1421b80450386 0x79c167835d06b6 0x9d427f87b70f6a 0x214c2d4888101fe))) (q (q (w 0x17842eb41b58d8a 0x11cc1b5843886bb 0x4043db81b500c2 0x1a220dac5a91102) (w 0x1b16394867b8e8a 0x185a45ac591047e 0xdc2fb88bb8e72 0x22c45fc005117b)) (q (w 0x1ec1f188530106 0x894113816302d2 0x163439586070cfe 0x1e143b282a51012) (w 0xe2c1b982910f6a 0x4743db81e5008a 0x12741b884fa9183 0x23162fb80049187)))) (q (q (q (w 0x81a463c5190961 0x14641048879031a 0xecc2b085670a2e 0x59c18087f1071a) (w 0x1bec39082250942 0x18430386090cfe 0x1634239872b0e5a 0x11440483650872)) (q (w 0x140444082a7054a 0x1edc461887b0b52 0x9e408088c10522 0x1862103c27f023a) (w 0x1894460c0370bfa 0x15342a580609193 0x233624e84fa9197 0x21b415383690089))) (q (q (w 0x112467c7b70b56 0x1edc08e82a706ce 0x3fc45648d1919a 0x220446685ab10da) (w 0x814030854b0752 0x2202466c1410f6e 0x21b403085ab059e 0xdb63db837106da)) (q (w 0x2204469c5e10b79 0x230a46ac86d0b56 0x230e3db80ff115a 0x22b42e048d791aa) (w 0xff246cc7b701f6 0x21843ec83230822 0x1e404e80ad013e 0x17e42fb80050106)))))) (q (q (q (q (q (w 0xc1401b88430c2e 0xc041f18853060e 0x128c250816302d2 0x1844303862f0df6) (w 0x13fc2c687290e56 0x86c2e0881d1012 0x1e143b28585043a 0xdb427e48db8f6a)) (q (w 0x3bc46d8287119a 0x42446b887f093a 0x230c46c81050236 0x1edc45688d09187) (w 0x112461c8c3023a 0x13dc27e81e5070a 0xa342c2843e919b 0x234627d88ad0552))) (q (q (w 0x2342467c2a9119d 0x1edc2d5886d06e2 0xa9c02248d19186 0x1edc1b388d78552) (w 0x236e15488ac91b3 0xa2c46ec8d909f6 0x220446187b705a2 0x1edc46e48df91a2)) (q (w 0x23741b6828a91bb 0x220446f88cb09fa 0xdb646187b711a2 0xb3c030836311ad) (w 0x1edc467888105a2 0xdb42c1828d051e 0x236c27c43639186 0xa3c3db82d11196)))) (q (q (q (w 0x230c1b68583051a 0x10fc43648cb86c6 0xd8c46588810b56 0xd8e461836d0b02) (w 0x16ac43683cd087d 0x22f21b6c36304fe 0x20c45ec00502d2 0x1d941e388530116)) (q (w 0x89c0ad87b50f0a 0x1c1433f84b1044a 0x1ca439586110c0e 0x230e2f0887f0b16) (w 0xf52465c6111161 0x230c2dc48cf8106 0x13d428b854510f2 0x230e1b988090b02))) (q (q (w 0x161a468c49d0b0d 0x230c46848d78932 0xaa415288db008a 0x9ec14881bb0f6e) (w 0x9ee1b6888106c6 0xdb623a847300c1 0x13c42dd85d30511 0x173c2dd48c38b06)) (q (w 0xfac43048dd89de 0xeac030847911bf 0x128418082ff062a 0x184430386dd0df6) (w 0x21fc2c687290e56 0x112c3db85d90bc2 0x230c46e84f509fe 0x21b413d85ab1102))))) (q (q (q (q (w 0x230e1b181bd087e 0x220446185d30b79 0x9ec21f886d0b56 0x170427885869187) (w 0x177a140c28109e3 0x220414085c109de 0x230c220886d0b56 0x210a140c36304f6)) (q (w 0x9ec27848c38636 0xa061b18281050a 0xa1627a83af0871 0xd8c13d84ef0b81) (w 0x1584291805289df 0x1419083b70156 0x17dc31186b10d9a 0x185c30c85f90bfa))) (q (q (w 0x20240b18169006e 0xc14183815f0472 0xfac1f684a10946 0x182436e86fb0e42) (w 0x1cac39686110c0e 0xe3c429858b0e52 0x18422583c710fe 0x3ec08d85df11aa)) (q (w 0x1ed43c287650506 0x21842c2827b037a 0x13fc2d588810796 0x21f43db88ad0212) (w 0x160427784f50a16 0xd8c14083cd10da 0xc1c10888be8507 0x128c2b380ad02b6)))) (q (q (q (w 0x1c84120823f0942 0x181c30486890df6 0x1ca4395872d0c22 0xec443f83b30b16) (w 0x1e143b285d30bc2 0x8fa1d8c2b10f6a 0xc141e944f182fa 0x235605382408d9b)) (q (w 0xbe442983b10b79 0xec60848861078e 0x207246ec60b0dfd 0xb4416680610762) (w 0x142c43e82830512 0x13bc27a84ff115a 0xf3443685ab1102 0xa042c085850796))) (q (q (w 0xd8c0de87b704f6 0x9ec27985c084f7 0x9ee13d88d906c6 0xa0616884790bbd) (w 0x1a3c141c7250e15 0x1f64044880886c7 0x1684213826507aa 0xc1442184db0b3e)) (q (w 0xec636a86f90942 0x13be05780ad1149 0x1bec36ac7410e55 0x23862f185d691b3) (w 0xc0425248e38a82 0xb44167806091cb 0x23a60dc828a91cf 0x16142e081b50875))))))) (q (q (q (q (q (q (w 0x9ec43d85af10da 0x7fc080806091d7 0x1edc47582870512 0x9ec43d85af10da) (w 0x16bc103886c91d7 0x21b41e6827b10f6 0x23b613d887b0b5e 0x1844280871109d1)) (q (w 0x6cc1ad858f0e52 0x21b4476828f087a 0x178c43e85170b5e 0x176c2f0887f11d6) (w 0x9ec43d85a91102 0x161413e843a91db 0x23c61c285b891df 0x21b447588ef11d9))) (q (q (w 0x23ae13d887b0b5e 0xea4476c3cd0871 0x21ec2d7886d11d6 0x9e42de48eb84f6) (w 0x239c1d4843d11df 0x21b43db88eb0ba2 0x21ec2d488810b5e 0x81c43e48eb84f6)) (q (w 0x173c2de8543040f 0xdb40ff828f086a 0x16bc43685d50f6e 0x21ec2d4888111d6) (w 0x29c40e48f384f6 0x109c12f83ed0fb2 0x23d626d859f0b42 0x9541268261017d)))) (q (q (q (w 0x23e63a2866891ef 0x59c258819f0e0a 0xec247dc21302fa 0x1ec1f1885307a2) (w 0x19f437c82270942 0x22c447a88c28763 0x1fc41d886110dba 0x21fc47b881d11f6)) (q (w 0x145c147843511e6 0x218410184750896 0xa94404829108de 0x1142dc838b09fe) (w 0x7fc2de82a9054e 0x150c43e85cf0baa 0x23ac1b6855110f2 0x22043db85af10da))) (q (q (w 0xec613d887b0b52 0xec42c2827d087d 0xa9c02285b9070a 0x23ac2e785bd0552) (w 0x22042d7886d0f6e 0xec613d887b0b52 0x13a4263851910f1 0x6cc0fd858305ee)) (q (w 0x13fc2db828b0512 0x1edc1b682cf0762 0x162c39486110e22 0x17842d7886d10fe) (w 0x16a444085e310fa 0xd6e1ad827b10f6 0xaa415383650089 0x176421f835b0b82))))) (q (q (q (q (w 0x21b41d8836d059e 0x16a444087b70b5e 0x21b41e6827b10f6 0xd6e13d887b0b5e) (w 0x10d40dac1b50b81 0x21ec2d7886d06b6 0x81c43f44e984f6 0x16a444085e10bc6)) (q (w 0x16bc436835b086a 0x176413d887b09d2 0x1edc1b682cf0762 0x16bc43685a91102) (w 0x177a103c27b10f6 0xec42d4888104f2 0xd6e13d887b040e 0x10f41b088e70bbd))) (q (q (w 0xaa4153804506b6 0x22042d7886d0f6e 0xec413d887b0b52 0xf3421d435b840e) (w 0x81c2d7886d06c3 0x21b2103c27b10f6 0x9ec43d85af079a 0x21b41ad8207036a)) (q (w 0x6d613d887b0b5e 0x81e1c281d90089 0x18213dc5e70bad 0x57c11c435b840a) (w 0xeb41ad43b180f6 0xf0c20283fa86b7 0x13a618284a4886b 0xd12388c7450e09)))) (q (q (q (w 0x942458c3410722 0x22c2461c21904b6 0x19fa458c00d000e 0x23ae2c886d58daa) (w 0xfaa479c53b0af9 0x1ad247ac44d063a 0xe7425746b58e4e 0x165247bc31d07d6)) (q (w 0x1afc47ec60b0e62 0x240630686c091ff 0x19ba481c6fb0949 0x2411448fd91fa) (w 0x184434a49058016 0x241648287568d2b 0x189c331c7270cc5 0x43a680530312))) (q (q (w 0x1c9439840018e9e 0x1d3630389028313 0x2c3a7c5910e56 0xc642574903801a) (w 0x1cb439787208633 0x236646c8590920f 0x242625787110e51 0x1ca43a1c7450e85)) (q (w 0x243646e86829217 0x1b5a487c2650b49 0x1bdc34249118e82 0x1c9436c49138db6) (w 0x1b6a48ac3d70dfe 0x19fc11449178c1a 0x164439589198e82 0x11e42a180609237)))))) (q (q (q (q (q (w 0x181c395858e923b 0x1a1a490c6d7123f 0x23ac11246878c1e 0x248e1e2843a91d7) (w 0x1002492c5170981 0x624337447188e2 0x100c23283fa8313 0x19a40d049278786)) (q (w 0x19aa334c6890c22 0x241eb474d8e9a 0xf2c1fd4929801a 0x24b620584651257) (w 0x1762497c4050b45 0xc3c1ed49318a76 0x24d6305866e9267 0x24de10c825b049d))) (q (q (w 0x24e639882830961 0x1d5418d818f0ecd 0x19ac35e81a10682 0x1d741eb86d70c0e) (w 0x168c20b84210ebe 0x2400388c304b6 0x24ee2f7800d0016 0x10fa49ec2a50511)) (q (w 0x1cb42c6493f86e2 0x1a8a4a0c6a30c12 0x192a4a1c72d0e5e 0x1824396464b8e72) (w 0x1a243a2869e928b 0x251e19583fe8d3f 0x19224a4c4d50b3d 0x2536399894b8dee)))) (q (q (q (w 0x1bea289c5130089 0x1af635e894f8e82 0x19fa4a8c45b07f5 0x255635089538e82) (w 0x12ba4abc25b0b45 0x13242cf4959862a 0x2576100806092b7 0x24762ec891d0bb5)) (q (w 0x11dc4afc54f0bad 0x84c3a681a492c3 0x97c26a87550ed6 0x2c00385a30b3e) (w 0x63c260474d801a 0x259628f84b092c7 0xc6c4b3c51f095d 0x144e288851292d3))) (q (q (w 0x25ae006800b0949 0x19b24b6c91509d1 0x183c339466d8e5e 0x184438284b48ce7) (w 0x17bc3b2496f9156 0x1d8c1e4895092e3 0x102c496876f0b56 0x24b604e87610eca)) (q (w 0x694105831b0001 0x1d5445883410342 0x168c3a6825f0eba 0x19bc3ac800d0016) (w 0x344323860b0d7e 0x25aa000c0070012 0x1a0c105c60b0dfe 0x2c00482e30456))))) (q (q (q (q (w 0xd141d9849685c7 0x694338860d0d82 0x97c3ae875505c6 0x2c00385a30e9a) (w 0x52c4ab8757001a 0x63ac80010eca 0x230c0b9893b0ec9 0x1d7c20b876485c7)) (q (w 0x1a1430686db1252 0x2c00482290002 0x1d64171875712e2 0x27449680a7014a) (w 0x14c302862c8003 0x1bc2302c6f505c7 0x1444022462d8e72 0x19be18d84ae8c8f))) (q (q (w 0x191e15682ab0c8d 0x600089030ed9 0x692338c7110df1 0x1d1436e46c18426) (w 0x24a410586d88db7 0x1b8639786e08417 0x169213dc53504f5 0x1b741f546f18826)) (q (w 0x82c3af47118c22 0x1d3613385a28417 0xd023aac21b11ad 0x1c9435f475991fe) (w 0x22c649083d68d7f 0x15f2194c329097d 0x108443048c38a7e 0x102c41f48ff881e)))) (q (q (q (w 0x6ba47fc8ff1086 0x24342514903831e 0x24ee0448226925b 0xfaa4a8c57f0f85) (w 0x17e446249718636 0x25ce48a84a0918b 0x12824bac8d90941 0x2241ea4977860a)) (q (w 0x25ee2d487ca92f3 0x124a4bec16709d1 0x185c01b497f8896 0x260e2d887a29303) (w 0x25da4c2c18f04a9 0x178c47949878a02 0x1efa479c07300e2 0x178c3e149898b52))) (q (q (w 0x262e28b85190bb2 0x65a4c6c2930449 0x16443e3898f84be 0x12cc38286110e52) (w 0x6c428b8173062a 0x13642be81ab06a6 0x1cc038806d00ae 0x1a3c12149918956)) (q (w 0x1e7c38580a70c16 0x145c0b9825f0966 0x15f40d581b10636 0x107c26b87af0f26) (w 0x1cc038806d080a 0x27c05188a48967 0x264e3b8875100c6 0x1ebc4cac4030f6d)))))))) (q (q (q (q (q (q (q (w 0x12bc4ccc31b132f 0x176416689829337 0x101c27787ae933b 0x18c110826f0482) (w 0x9be3cf87710ea2 0x1e6c4cfc2a50b79 0x15415882d704de 0x262c3e5426f80ae)) (q (w 0x145c4ce826f0a52 0x9be29487cb0a56 0x12d2295c29305d1 0x266c137898b9332) (w 0x1ca430887050d12 0x1eac25987c70b22 0xc044c887a7060a 0x262a137c7bf02be))) (q (q (w 0x1c1413781a902e6 0x1b42c887290c22 0x1eac25987c700e2 0xc044c887a7060a) (w 0x22bc382426f82be 0x1bec13784a08967 0x22be04483d684df 0x1eca4c5c085044d)) (q (w 0x13fc2dc49918b5e 0x178c3e5426f84de 0x9be3df826f0b52 0x266615e80af0481) (w 0x1acc0298185063e 0x1dc403186250cc2 0x45c1ea462583d2 0xc2404086b3844e)))) (q (q (q (w 0x18643558005006e 0xe4431285fd0bf6 0x15842b183750672 0x1c1439084b1095e) (w 0x1cb430886090d12 0x1d44031858b0e52 0x66436b867f0ee2 0x6ac4c781b08c33)) (q (w 0x1c4036805709b6 0x1eac20b87b68c4b 0x1e9c4c7c3050d57 0x332312c4ab0c4a) (w 0x1400f830900fe 0x264c2fb86130d5a 0x1e7c2fc85fd0c06 0x195432b865b0f26))) (q (q (w 0x1e6c0b5826304ae 0xe440e381a90c32 0x5cc0ad83750672 0x12c425785610ac6) (w 0x183438287210c92 0x1cb439986110c12 0x18943e3858b0e52 0x1c403680630942)) (q (w 0x1bec0af87710ea2 0x1f0c28085190332 0x90a137c7bf04de 0x100c3c987af014e) (w 0x25ea2fec7ab0832 0x18663df860391e6 0xc54312c0a707dd 0x10241a987930f5e))))) (q (q (q (q (w 0x17f418287a70846 0x1eec26686188bfb 0x5cc2fe46ad84de 0x1cc038806d0356) (w 0x197a2fec30102be 0x4340c380371176 0x33406781c703d6 0xce419d85670ac2)) (q (w 0x1d44031815b07de 0x29c12180a70ee2 0x106420187930f5e 0x1e9c4bb83030f56) (w 0x66437d85fd09a6 0x1b74344849f0f76 0x182439087290c22 0x1ccc30686490e5a))) (q (q (w 0x232402945fd8b16 0x17ee39e85fa8e5b 0x89a2fec5fd0f6d 0x185c01b8085053a) (w 0x28400285f70bf2 0x22ee3b8875100c6 0x23260a780850195 0x1f41f7833b0199)) (q (w 0x185c2fc85f7000a 0x1ebc45d88c9006e 0x183436e8649132a 0x58c0b487ab0c22) (w 0x25dc18187290e66 0x1e9c2ca879b0f26 0x6a4269825704ba 0x17f43cf818f0356)))) (q (q (q (w 0x18c24f86ad0f86 0x1dc43a8807100da 0x1eec37d867f02be 0x14043e1433b84de) (w 0x12822fec4cd0942 0x180c3e1467f8a02 0x1efc37d85fd0cfe 0xcee13787bb0676)) (q (w 0x10143d383050f55 0x14542dc45fd881e 0x6c42cd86190c07 0x1eec19d87c709a2) (w 0x1b401e803b04de 0x260a137c15f00e2 0xa944c1433b8436 0x16e245dc2330d5b))) (q (q (w 0x132447949838bda 0x22ee19d88ba9327 0x18c03f8087117d 0x8e203fc7710ea2) (w 0x10843db499b8d5a 0x263e4c7899d8f4e 0x1c427f850112a1 0x1ec11b495180e6)) (q (w 0x1f0a4d0c33b07ae 0x128427f85011306 0x1d1432049a38f7e 0x263c4d146418d12) (w 0x26c11d498f8df6 0xc141eb49a38072 0x1edc20487a7134b 0x26a618384a0934f)))))) (q (q (q (q (q (w 0x1fc4d349ab8a06 0x5840b287ab1356 0x1bec36b87bf132a 0x90203fc26f0f2e) (w 0x1e8c15985910d8a 0x27405c82a50f3e 0x1bc03680e50476 0x8ec03d83d68477)) (q (w 0x101c3d387ab060a 0x57c03f87930822 0x1f1c0b3879b0dae 0x1fe1378797131e) (w 0x101c3d389770f55 0x5f425a423b8822 0x269e27f85c0932b 0x9c24d5c33b0471))) (q (q (w 0x9524d6c2390432 0x138c16e82710976 0xfd4232822d054a 0x124c4d689510af6) (w 0x13fc28087c30be2 0x15420487a712ee 0x1cc038806f00ae 0x1eac3cd87b70f7e)) (q (w 0x59c3d7807f132e 0x263c137879702be 0x17c42e1422d8df6 0x25dc27f85010f86) (w 0x8bc3db84090f4e 0x1eac3cd87bf045a 0x59c3d7807f132e 0x1fe37d826f0f2e)))) (q (q (q (w 0x8ec27f86ad0b81 0x1bec3df87af00fe 0x9bc3cb81670f36 0x8b6070899a80ff) (w 0x8be0b386ad0f35 0x8ee3df826f0f2e 0x8b411d809b0471 0x1e6c19d815f0072)) (q (w 0x1efc137879702ce 0x1e9c211809a845b 0x8b44d08237060a 0xe43d5833b0f6e) (w 0x1e6c36b815f0f7e 0x8b6137879702ce 0x90211dc5f10b71 0x170e05384e38566))) (q (q (w 0x643d384150f6d 0x8b236bc0cd0d5b 0x1ab613787970d5a 0xdc28183030941) (w 0x142fb85f90c2e 0x53c3db84150f4e 0x1b5c05086ad01a2 0x1dc43a8806300f6)) (q (w 0x5840b286fb0f7e 0x1ccc3068649045a 0x1fc13787970b22 0x1efc4d5898f0f8e) (w 0x1e5c0b3879b02be 0x2544d5407f84de 0x57c3df807f0f26 0x1e5c11681670f36))))) (q (q (q (q (w 0x9bc3cb822f04de 0x8b648f807f8f7e 0x13443e188c70f75 0x6a40d8817309ae) (w 0x2642117c07100da 0x1ebc3e585db08de 0x8fc05382b1057e 0x1e7c3c981730486)) (q (w 0x1e5c12f82690356 0x57c038806d02ce 0x8e2137c59d0b36 0x166e03d8503854a) (w 0x1f1c2fbc40b0f6d 0x644ce45f9845a 0x1ebc053859b019a 0x190c0af821b0bf2))) (q (q (w 0x96c3cf82650f2e 0x9bc3cd82670f26 0x1efc03f86070d16 0x1eba2cdc22d0f8e) (w 0xacc12080a70bee 0x1e7c3c9859b0f46 0x9bc3cd825b04ce 0x1fc303868b0f7e)) (q (w 0x1e6a133c22d0f8e 0x8bc3cb81671176 0x1c1c11687c704ce 0x1efc0af807f0c0e) (w 0x182437e84a280ff 0x99e2ac857c845f 0x16c43d182a50131 0x1a9a137c7bf0072)))) (q (q (q (w 0x30c13745598c1e 0x25dc182891484df 0x17de2f185b88b37 0x1f0c4bd85e30b75) (w 0x9bc3df84ff0a02 0x182603f84a28bf3 0x183e30386fb0945 0x1efa30bc58f0e56)) (q (w 0x185c3e3464392f6 0x9bc03f864311a6 0x9942d0426f8bf2 0x192614885c08bf3) (w 0x1f0c353c5f712f5 0x1bec25184ff0a02 0x181e2c5872b0c0e 0x181a356c41f0f8e))) (q (q (w 0x181e3e387bf00fe 0x25b236bc8d909d1 0x109c3d388bb860a 0x1e4c35687ab0c0e) (w 0x1fc3df807b04de 0x181e2f6895084df 0x112c356c5170bad 0x1b7438283eb095e)) (q (w 0x1aaa469c31b0bce 0x22ee3d3807f1176 0x240a48fc6db0cf9 0x25b6038806d04be) (w 0x15f43dd8517095d 0xc542dc851511e6 0x1b641eb830106a6 0x1bfc308860b0e0a))))))) (q (q (q (q (q (q (w 0xec4a884a30df2 0x1cc038806d007a 0x106c3d5807f0f7e 0x190c2f086431176) (w 0x165c26a860292a3 0xf401d88bb12a2 0xf401d86029177 0x234c3dd46038b2e)) (q (w 0x180c26a84c90f4e 0x1aaa301c6f90c22 0x1f0c26a87a709d2 0x1efc30184a30a02) (w 0x117c24944d580fe 0x1efc26a897a8c07 0x1aae109856289ab 0x181e28086070f85))) (q (q (w 0xbd43cd833b0b0d 0x1eac3c982f30112 0x1e9c20d842706a6 0x145c25783150636) (w 0x179c479857d0f76 0x22ec039807100da 0x1be430887050c86 0x1fc26a86070946)) (q (w 0x142c2bd433b8f7e 0x1cc038853509ab 0xa944ab82d68c0f 0x89a321c05700aa) (w 0x29c04483ed123e 0x184436e83ec9177 0x1b7645983ec8c23 0x89a459c0a707d9)))) (q (q (q (w 0x23ce1ea88d39226 0x247e39888dd12ed 0xf524a8c58f0a02 0x1a44120498f9242) (w 0x1b9405382b30c1a 0x264636d87288c1b 0x12924cbc2130345 0x96c3cd499b82ce)) (q (w 0x1bdc348499d8112 0xc5438849a18dca 0x26ae0c084b08e23 0x13a24d6c089131d) (w 0x26be0b38225121a 0x1a32384c72f0e11 0x5f4258468d8e5e 0x26ce04482289363))) (q (q (w 0x1e8a4dac4ff0941 0x13242be49b78b5a 0x26e603980710bda 0x8fa4ddc4130e99) (w 0x182e385860b0d1e 0xf824dec1670945 0x25413843e18602 0x145c2ec49bf84da)) (q (w 0x1c1411f84b10562 0x67c47c86898d12 0x23e628c84ae8e0b 0xa224e0c1670449) (w 0x140425149c38436 0x1282116c22d138b 0xd443d349c78602 0xc040af84a49393))))) (q (q (q (q (w 0x1c9438584ae9397 0xc6c385c3eb0dc6 0x2426484858a939b 0x189c02949cf8636) (w 0x904277823e8c4f 0x8b611687be93a3 0x9022ddc2910b75 0x29c45982bf1342)) (q (w 0x248649083d293a7 0x1c8a4eac3c307f1 0x640d047238e4a 0x39c3c949d782fa) (w 0x276e15282d693b3 0xbec4eec21f0b0d 0x278614186e293bf 0x278e2f1853b0bad))) (q (q (w 0x175a4f2c305067d 0x9242c349e78a8a 0x1a4e35486928493 0x1bf2322c72f0c89) (w 0x8742c346fd8e5e 0xc5418d89c893d3 0x159a4e4c07300da 0x141c25149eb8426)) (q (w 0x18a438c863e93db 0x89231fc0530162 0x1ce438a49ef8536 0x27c632388028e2b) (w 0x2042323c6471009 0x48c15683df080a 0x27c432385130786 0x144a323c5f70b7a)))) (q (q (q (w 0x19c425049f18246 0x106c4204671895e 0xc6c33849f390ea 0x2436486822493eb) (w 0x97c3f981670942 0xf6417a8587043e 0x884443859f0b42 0x16bc42343d98602)) (q (w 0x106c2d7888c8fe7 0x188a3f9c9f30fe6 0x16bc43a46238e72 0x1fcc2cf89f3911a) (w 0x144c15483d913ea 0x13fc14885e30602 0x14ec29a85f70ad2 0x16bc43d43d98a2e))) (q (q (w 0x21c42d8882e8fe7 0x105c28982a90fe6 0x27c41ec83e513e6 0x10fa1ecc5350bee) (w 0xbc428987f3823a 0x17dc4f883c507c6 0x16c441543d987b2 0x215c2fb85130552)) (q (w 0xf6629a83d913e7 0x27ca4efc9df0801 0x51420049f38a6a 0xf8c23c82ef0bb6) (w 0x27de43480610786 0x24360b3890d1379 0x20b429a85b110c9 0x167c20285130552)))))) (q (q (q (q (q (w 0x17dc4f889f70ad2 0x150c2f183d913e6 0x5cc34443d98a82 0x8c12f81ab0f9e) (w 0x894044815f0f9a 0x1d143928683044e 0x26bc25086f90dfe 0x13fc14888ff060a)) (q (w 0x15a42d0859f0ade 0x176a2b7c5e30bee 0x1f3603088e708f2 0x15f426b890d0f2d) (w 0x26be03980710bce 0x2243818687044d 0x1fc3d58793094e 0x167c20284130bfa))) (q (q (w 0xa943cd89af0ad2 0xa442fb84ff0c0e 0x1e7a4d7c5e70b7a 0x99412d879713ae) (w 0x19ac34182250f36 0x1bec37f87410e4a 0x1fc3c987a7094e 0x167c209840f0bfa)) (q (w 0x14ec2b487bb0b42 0x942253c4ff0bce 0x16741fa8219032a 0x15c02a864305ae) (w 0x15f426b82af0b7a 0x129c2eb85d91372 0x17dc2de8291135e 0xec03880730c0e)))) (q (q (q (w 0x16e201cc5e70072 0x10141ef41958aea 0x16bc3fa43f58786 0x142c48684a78fde) (w 0xb5c0fb857b09fe 0xb4c030459d8522 0x135c0ca859d0bfb 0x175c23b847908de)) (q (w 0x16762f380390bb2 0x190e11085fd04d5 0x15dc2be8511077d 0x97c16b81f7077f) (w 0x167c209840f0c86 0x11dc23c859d0b42 0x179c2eb85d908ca 0x15bc43c459d8072))) (q (q (w 0x102c2c483d90a76 0x17dc2b4859f0826 0x179c01c859d07ce 0x15be207894887b3) (w 0x179c2b783d90b79 0x8542a1857c87b3 0x15f623b88e2842b 0x16762a182cf0bb1)) (q (w 0x179c01c83d90f9a 0x257426243d98afa 0x13242ec847907e6 0x179c29d89e312b6) (w 0x10ea1f9c57d0072 0x150c030853b8282 0x11bc1e485db0bae 0x190e2be80390bce))))) (q (q (q (q (w 0x182e0be860b095d 0x6425086bd0681 0x205c3e786bd860a 0x1af43ed46fb9032) (w 0x1bec3058855108a 0x15a42d08265094e 0xc542dc851709fe 0x277c1fd84010826)) (q (w 0xac432183f30ade 0xb5401c857d11ce 0x175c0a2843504f6 0x1841e585e708f2) (w 0x210213dc57d0072 0x191c2d784a1060a 0xf9c34487450df2 0x13fc32183d90b12))) (q (q (w 0x15bc1df81950af6 0xe42eb84650afa 0x9ec0fb85430bce 0x142c253443582fa) (w 0x182e2d98870894f 0x15ec28584a7086a 0x175c23283bf032a 0x190c13d854303ee)) (q (w 0x179c01c856f0afa 0x20d421a87e8894f 0x6542bd850b094e 0x7dc2eb8465077e) (w 0x15f4473827b0a86 0x10d62f380390ade 0x10d441085af1035 0xefc0ca857b0a16)))) (q (q (q (w 0x7dc16985d708ca 0x15f4321827b0a86 0x10d62f380390ade 0x144c253c2ad0b79) (w 0xf641f984351016 0x15bc1df81950af6 0xe42eb84650afa 0x9ec0fb85430bce)) (q (w 0x175c23283bf09ae 0xe413d854303ee 0x24742be85e70ade 0xe62be80390bce) (w 0x8dc11981230135 0x9ee0a482dc832b 0xefe0208043055d 0xb621ecc39107d5))) (q (q (w 0x11216cc2db00b6 0x10e40f2811d11e2 0xf142de892305b7 0x10401f851487e7) (w 0x15be0c7824c886b 0x23322bdc7390d61 0x15f61478287023a 0x161a308c6110e51)) (q (w 0x16bc42b46438792 0x1a2619183f88c8f 0xa1a358c4db0b49 0x103c2d346bd8436) (w 0x109c2d346fb89b6 0x140442b46ff89b6 0x17ee2fd80048f9b 0xfc23e7c45b07f1))))))))) (q (q (q (q (q (q (q (q (w 0x233605382431342 0x187a473c44f07d5 0x8fa30fc0370de6 0x8fa48ec1f103de) (w 0x11942ed44ad895a 0x26be0ec81c09343 0xa1a311c62300a5 0x16a442b49b98376)) (q (w 0x275e0a18288937b 0x3b2340c72f0d01 0x10241a7472f8042 0x841ab434f8656) (w 0x27ce24c84c693bf 0x15ba4fbc333098d 0x74c10b49f9843a 0x85e038821683a7))) (q (q (w 0x55a0acc06f02b1 0x1cc1e0415780de 0x25b6268896c8783 0x74a303c5e30c0d) (w 0x7540b841d380e2 0x236004808c93f7 0x6a00fc007003d 0x1c00e401b800e)) (q (w 0xede03583b6803b 0xc82184c00d0611 0x5418f4321802a 0x6160098184863f) (w 0x2c20c3c013030d 0x2c0b540b18022 0x23e004808e82d7 0x2ca0a8c06702a1)))) (q (q (q (w 0x86c49e40b38022 0x1bfe13486fe927b 0x22924fec5190cdd 0x4427748a58026) (w 0x17fe2ff800489df 0xda002c6010009 0x186c01b46018c3a 0xde31080368c37)) (q (w 0x14a30ec62900a5 0x18bc03c40538c56 0x18a631980788c43 0xe0203cc63100f1) (w 0x1cfc2da43818d92 0x18be39b85b48c57 0xe022dac73b0b69 0x1bdc37243818e4a))) (q (q (w 0x18a635486288c63 0x1a5a310c7450c41 0x1d0437446338e82 0x1e63a080788d2f) (w 0x197a31cc7390c71 0x1ce433a465f8e72 0x18be39c862e8ceb 0x195a31ac73d0c69)) (q (w 0x1cf42da46578e7a 0x185639386148b6b 0x18f231bc7270c6d 0x1c9c32c463d8e4e) (w 0x17fe39385fe8cb3 0x1802354c7190da1 0x1c6430e46018e32 0x1ade37986b68c3b))))) (q (q (q (q (w 0x14a002c6f30009 0x1a7433340538de6 0x197634e865c8ccf 0x7a01bc69d006d) (w 0x3c00d401f801e 0x76007801c8037 0x6a00fc065003d 0x19400e401b80ca)) (q (w 0x74e0f981d2803b 0x5f411f869f05cd 0x76427e41f38566 0x7840b7469d89ea) (w 0x206a34fc237046a 0x92364c7d7014e 0x126c25f402580da 0x1b961e388d08da3))) (q (q (w 0x1ba62b8857309e9 0x692379c1430205 0x50c08246f78032 0x11dc23c80608e33) (w 0x16b42d5882e88f3 0x1c9e14989c08e4b 0x21da39bc38b0b71 0x1cee2d687398b66)) (q (w 0x1820f9c21303e5 0x133c2cf473d8f66 0x3d607a88be8e7f 0xb9a130c2610b45) (w 0x1c4439447418426 0x84c2b247118b1e 0x1ece05c824e8e8b 0x228a4ffc293044d)))) (q (q (q (w 0xfea500c17b02ee 0xf0c2038a038172 0x1ee43c3872c940b 0x2826202859e940f) (w 0x142628480370e25 0xe2c02282f10fe5 0x1c4e0f283c507c6 0x11447886f3087d)) (q (w 0xf141f987130246 0xfce2de85b903ca 0x16f42dc82db0875 0x1c4e0b384a885b7) (w 0xa643f9c08b044d 0x2836207873e9417 0x263a507c3050951 0x7bc0cf4a118106))) (q (q (w 0x1a40d24a1383d6 0xcac1fe4a1580ca 0xacc4134a178822 0x5dc00e81a09433) (w 0x16b444041778c2a 0x287618283409437 0x34250fc2910b79 0x146c4074087810e)) (q (w 0x147c4054a21901a 0xc1c3964a23901e 0x289e2d68812944b 0x332514c39b07d5) (w 0x600480070002 0x182515c07507d9 0x5f445a4a2d8f36 0xa6614c898a945f)))))) (q (q (q (q (q (w 0xc544c5c3430f49 0x28ce08d80989463 0x4c51ac1670341 0x18743294a37801e) (w 0x28ee0a1843e9473 0xf5251eca33087d 0x28ec21c4a3f8116 0x290614987409477)) (q (w 0xf7a51cca3902a1 0x185430d4a43878a 0x291e51983e2948b 0x68a524c2f107b5) (w 0x22a20f5c1eb03de 0x110c1e948a98812 0xc1c28287128887 0xedc01b86d29497))) (q (q (w 0x5400883ee949b 0x29461e183de949f 0x294e0378073092d 0x124a52ac1671429) (w 0x159252bc06f00e6 0x18252cc06b00d2 0xeda52dc46708c6 0x59c4e24a5d8d96)) (q (w 0x18163028456938b 0xe1c2cf83470781 0xf9424b84910742 0x83417343478bde) (w 0xe061da83808743 0x6da52fc0890199 0x89a0aec15d038a 0x2240e2c58f0daa)))) (q (q (q (w 0x29861f188568dab 0x1ac03283450f49 0x299618083da94c7 0x1302533c2ef07f9) (w 0x1f41134a698a66 0x63c12f81ac94d7 0x9040f6824294db 0x29c609f80bc94df)) (q (w 0x29ce23b854f0bbd 0x20c245ec1631179 0x6d444f4a75836a 0x29de1668286913f) (w 0xd1e0908123068d 0x123424b813d02ad 0xd1c0228389027b 0xd1e2dc85bd03ca))) (q (q (w 0x1aac53cc94f0e3d 0xa340fe89ae94f7 0x241c2c649af9386 0x75c14749c38ac2) (w 0x59c3fd4a7d8512 0x2a061de849694ff 0xf5a312c31b0c49 0x10fa469c08911a6)) (q (w 0xe2c0224a8381fe 0x2a162dc82a70552 0x223a543c3f30b7a 0xab40224a898b5e) (w 0xc744514a8b8556 0xfbc4f084b49147 0x2a3e04a8234951b 0x2942548c1690945))))) (q (q (q (q (w 0x4ec2ed4a518806 0x5660ac8157090a 0x1762242c307117d 0x1a8c1734a938a8a) (w 0x8be0b38213045e 0x67a54ac0890b35 0x9a42d14a978426 0xba254dc4131533)) (q (w 0x11a447149419282 0x2a760b3861691c7 0x8fa54fc3d10451 0x6f427b4aa1857e) (w 0x27be0b489ee9547 0x2a9646081351141 0x2a9e106891d0ac5 0x2aa608b811307a9))) (q (q (w 0xba4088810d07a9 0xddc1e94aab9552 0x13fc3244aad86ea 0x2ac62f285d6955f) (w 0x43e175810f05cd 0x2ace29284530b99 0x16324ffc08913fd 0x2bc1f649399272)) (q (w 0x2ade18e84ae956b 0xfb255cc6b50641 0x180434c4abb89de 0x2af61e283e28d33) (w 0x2afe2c7899107dd 0x2b061818377067d 0x190606686410485 0x16f2561c4d10b49)))) (q (q (q (w 0xacc2954ac58bca 0x26464c889708a57 0x114c563c31707d5 0x1fce14e87f29593) (w 0xa3a565c1c10519 0xa6c1134acd837a 0x18a60418628959f 0x894568c1c705cd)) (q (w 0x17cc4ad4ad38536 0x2b5e1bf83d295ab 0x25da4bfc14b12fd 0x7a41734ad989fe) (w 0x2b760ad822495b7 0x9520f6c1ed15b5 0xb342ef4adb82e6 0x177c2b885da95bf))) (q (q (w 0x2b860fb82168ae3 0x2b8e05c840d07f9 0x176a536c4d114d9 0x113c1f64ae58bc6) (w 0x2ba605d825495cf 0x67a48cc1671231 0xfb2107c20f02ca 0x25f2575c0a508a2)) (q (w 0x246a48ac305122a 0x15b4249491b82ce 0x25f609f80be8adb 0x25da576c5e50bb1) (w 0x178c2ec4aef929e 0x2bce1ca83b695e3 0x2a8e24c85491545 0x1cfa48ac0891229))))))) (q (q (q (q (q (q (w 0x29c065473f8842 0x2bde0b1822895eb 0x112405084310c41 0x180430d86ed0bfe) (w 0x1b541148aa902d2 0x2bdc48883d7060e 0x22fa554c08912a6 0xfba57cc16502c2)) (q (w 0x17fc1db80a10722 0x2bee01b861b0da6 0x17fc2b186cf15e5 0x32c06880a1033a) (w 0x22fa57dcafb0222 0x34406681110142 0x58457d8567033a 0x32a0b2c4a302ca))) (q (q (w 0xfb20cec3ed12fe 0x22f245fc3ef0732 0x17942dc48bd860e 0x115416185cc92ff) (w 0x12642a284c695f7 0x2bfe08e810295fb 0x262580c30112e9 0x236433f4b03883a)) (q (w 0x2c1e25989fc960b 0x18c3a888bd0455 0x22f42514b098ee2 0x2c2414885bf09fe) (w 0x253c488895307ae 0x16444d6872b088a 0x2243b880630ea2 0x1bc3014b098142)))) (q (q (q (w 0x2c2439e460380e6 0x1e4c0448603033a 0x15c02a80590846 0x252c39486db00e6) (w 0x1cb2301ca530e66 0xbf42c34b098422 0x48c04c42fd89fa 0x3400584a89617)) (q (w 0x2c3e0a380bc961b 0x1302588c79f00c1 0x2c562668b13831a 0x144a253c4a71159) (w 0x2c5e2de85b90552 0x2c661e1840507b5 0x84c2c689070ac5 0x243e268890e9637))) (q (q (w 0x11238dc2e30e35 0x8cc150c2a10546 0xa9435e42a38436 0x135c12f85a08d7b) (w 0x59c4968726963b 0x14c3328184925b 0x173457d831d0582 0x147c4b289670332)) (q (w 0x123c3e184df0896 0x1cc03780630be2 0x1cc414184ab0ee2 0x12940ad87290e86) (w 0xafc3d3830106ae 0x173418a831b1392 0x112c28f896512ce 0x1b42f8848f0f86))))) (q (q (q (q (w 0x1cac4a7807300de 0x1ca43a187310506 0xf7a4e4c58b0b12 0x16ac39e4b1f812a) (w 0x1edc4e48a529643 0x2c8e24787b69393 0x2c96039806f0896 0x1cc036871106ad)) (q (w 0x141457c4357964a 0xf5c08a84a1094a 0xc0418687ab07a6 0x1d4405088b706a2) (w 0x1dc4039806d00c6 0x1f0c2698797164a 0x28b2388c7bb0996 0xf5c3d580951336))) (q (q (w 0x1ec02b805500b2 0xc0445b83509337 0x1c443c980e71336 0x2c94039806f00da) (w 0x2743dd84d30f2e 0x1b6c3958911129e 0x27241ab858b0e52 0x162c39486db07da)) (q (w 0x2c9436e4357964a 0x3ae06080ea8e23 0xf5c03d808913b1 0x17024cdc06f00da) (w 0x13fc21f84fb04fe 0xf6c18084a105e2 0x1cf43d187bf078a 0x1642d585ad0b52)))) (q (q (q (w 0x26224ecc05700aa 0x26264e487bb0932 0x13a43d1815f0a05 0x29c3cf82190b5a) (w 0x1ec3cd80e70f26 0x1b418283d71336 0x1eaa4cdc09d00de 0x253c488899b13b2)) (q (w 0xd5c3d3858b0e56 0x2b221abc9890e22 0x149c2e647118db6 0x119452b42c5858a) (w 0x253c36f49898f5e 0xc6c18283eb0942 0x26243d5899b8f4e 0x1eda4e4c4170842))) (q (q (w 0x1b6c4b849d994a6 0x29e653c84a094af 0x2764564c5ef0f6d 0x2be624e87be93b3) (w 0x26da592c7cb0b52 0x127428a49b7854a 0xec01e8ac90b72 0x132430c4ac98ab6)) (q (w 0x132656487c30932 0x1642f6803904cd 0x1f0c039807100ae 0x15fa133c4c91592) (w 0x1cc03884eb0bda 0x15e2264cac90f86 0x99c264c4c90a16 0x2b243e1807300e2)))))) (q (q (q (q (q (w 0x1ebc264833a84cf 0x2764039807104ce 0x16e2133cac90f86 0x99c4ec85970ad2) (w 0x1c426a8ac90f86 0x99c4ec859700e6 0x25ea038cac90f86 0x1efc56487c30072)) (q (w 0x2764038833b0f5e 0x162a01ccac90f86 0x142c11d40719322 0xf8c24e826e84cf) (w 0x25d2137c58107b6 0x69c127433b89fe 0xbd413744c984aa 0x170414882e684df))) (q (q (w 0x1fa26ac4ff0abe 0x1cac4a784a3093a 0x13ae01c87c70b16 0x2243c984230f6d) (w 0x1cac488849f07ae 0x1f1c13787ab0b16 0x72c17345798072 0x1f1c2bc88ea8aff)) (q (w 0x13fc2e082910072 0x1e8c2d88af88af3 0x13ac27f85c1054a 0xd4427585790f36) (w 0xbec17a807300da 0x4540f78aa485f7 0x12bc25a83ef1582 0x25c40e783d307ae)))) (q (q (q (w 0x13a44bb83050636 0x1b6c47b82fb0f4e 0x253c48886bf0506 0x162c39587310e52) (w 0x1dc403187510f5e 0xe43e3826f0f56 0x1cc0378b2289d7 0x1edc2328b248af3)) (q (w 0x2c922bcc4eb0af2 0x1e9c4bb84ff12fe 0x1cac4a784eb0812 0x9bc3d585790b16) (w 0x13ae3db80390f8e 0x1efa2bcc5010c2d 0x13ac3dd849912a2 0x9bc3d582fb0f4e))) (q (q (w 0x1a9a2cbc0390f8e 0x1cac4a784a109fe 0x1efc2cb87c30b2a 0x1f1c27587bb0932) (w 0xbec3d383050072 0x2c8201cc26f0f56 0xd5c137c7af08b6 0x15c02a8059091e)) (q (w 0x1cf217dc07300de 0x1e8c10e85ab0c86 0x15c02a80590572 0x13544bb43578072) (w 0x1e9c3d583570b9a 0x1cac4a784090806 0x1cd42ac87290e86 0x1e4a1abc2fb0b16))))) (q (q (q (q (w 0x108c17581a3018e 0x63c3cb84e50426 0xc5425f84c702e6 0x147c1f583ed0f76) (w 0x1f0c01c85cd0a2e 0xa944d344eb8b12 0x1e5c1398b1b0b2f 0x5cc25887bb031e)) (q (w 0x8742c48255049e 0xae43d182b10b92 0x1cc414183ed013a 0x1ebc2c587290db6) (w 0x18f451580b08c33 0xfb4182862707ae 0x10643d387ab0e22 0xb0c30c80c30846))) (q (q (w 0xd5c3d784eb0582 0x24443b88063047a 0x1d0c39889350e56 0x1cd42ac87290db6) (w 0xd5e3e182fb0b16 0x1b5c450815b0bf5 0x1e9c3d580af015a 0x103421184190f5e)) (q (w 0x13ae3b880630ea2 0x25dc18a855d067d 0x1e9c3d58401060a 0x1ebc20484030792) (w 0x2742758793014e 0x14941208aa10e7a 0xafc16285cd0b56 0x1d0c33d83570f3e)))) (q (q (q (w 0x1cc4394894f0d7e 0xbec241858b0e56 0x1f0c02b805500b2 0xd5e33d88d485f7) (w 0x28e217dc2fb0f95 0xb9c1748aab041a 0x1392275c77100c6 0x69e26384bf034e)) (q (w 0x22cc1eb899d0f3d 0x1be438086db122e 0xa9416e89368c33 0x2743cf80890f36) (w 0x245c1f688b307ae 0x15437c87010db6 0x16f418284a100ae 0x1cc03784930896))) (q (q (w 0x10843d385b909fe 0x102c3d784250f26 0xb7652984170f56 0x15402c8a951459) (w 0x1eac3d384ff00ae 0xf5c03d869e8c87 0x276c48b896d0432 0x128454987010c32)) (q (w 0xec01e83050a2a 0x1ebc27f805700aa 0x1e9c32189930f56 0xf44e487ba807b) (w 0x10943c982dd0b7a 0x294c20584170842 0x1cc03784930896 0x65201ec5b909fe)))))))) (q (q (q (q (q (q (q (w 0x8641a984df04ae 0x1fc3cf83150c0e 0x22cc1f5830102be 0x1b6c3cd84a10946) (w 0x1cac3948603129e 0x1b43c984290b22 0x16e427f844b14a6 0x1cc037849308ca)) (q (w 0x1eac01e87c71312 0x1b4211899a80db 0x124c2258a530f56 0x16e427f807300de) (w 0x1e9a036c7bb1312 0x294c036841500e2 0x1cc03784930896 0xf43e387bb1312))) (q (q (w 0xb7610982ec80db 0x10a6158823f0f3d 0xb3412381bf05f9 0x15144f981730852) (w 0xe402b803b1526 0x1b6c1f583150c12 0x1cac394894f0cf6 0x294c036844b0b22)) (q (w 0xf43e385b909fe 0x2624039806f0926 0x1cac57787a68073 0x184c00f80d08077) (w 0x22f40b385fb0222 0x25e41eb822b15ee 0x108c3c980a10112 0x1dc403187510f4e)))) (q (q (q (w 0x252c39589531222 0x1cac4a789770e66 0x16f414885b909fe 0x112c52986db07da) (w 0x163c039806f0926 0xe02036c03d0f8e 0xf8c30d84470602 0x18c3a8807b010a)) (q (w 0xd7c11386eb0f56 0x17fc3e186c70e22 0x58c0b484e70a16 0x13fc3b8875100fe) (w 0x253c4a984a314d6 0x1e9c2c8872b0e62 0x106420a83c50f26 0x294c455806d0f56))) (q (q (w 0x10b43e585b909fe 0xf9c24085bd0522 0x124c01c805900aa 0xf43e3807300de) (w 0x1b64db879a807b 0xe42de87cb007a 0x15c02a805904de 0x1f2c039806f0926)) (q (w 0x13fc48f40398072 0xdc421c403d8b16 0x1e6c11c858500ff 0x1f1c01d858a810b) (w 0x1ec04480848077 0x28615f88d4810b 0x95c115caa91459 0x5943cb80a10f3e))))) (q (q (q (q (w 0x2141eb83d5060e 0x1dc4031875102be 0x19ec39887231222 0x1ccc4a587290db6) (w 0x162c395894f045a 0xec2118793066e 0x113c39e84ff0b6e 0x1f2c02a805700b2)) (q (w 0xbec225848f0f86 0x1bc03985e50be2 0x185c01c85ef0f8e 0xe42f787c709fe) (w 0x268c11583d482cb 0x1d44251815f010a 0x2444394877100c6 0x162c395894f045a))) (q (q (w 0xec2118793079e 0x113c39e84ff0b6e 0x1f2c02a805700b2 0xbec225848f0f86) (w 0x1bc03985e50be2 0x59401c85ef0f8e 0xa4436a87928077 0x16b43d182a5145a)) (q (w 0x17943e5803b0b82 0x1f1c02c805700aa 0x13aa031c0390bde 0xa4403180c30b96) (w 0x114c22a803b0b82 0x1cd42ac872b1222 0xbec3e587c30b16 0x17bc3e385e50be2)))) (q (q (q (w 0xf1403f403b8072 0x253c116803b0f56 0x113c39e858b0e56 0x1f0c02b805500b2) (w 0xbec225848f0f96 0x17bc3e385e50be2 0xee03780730072 0x170414886d500d9)) (q (w 0x1e9c20187ab15b2 0x1644395894f0812 0xec3d7840d0f26 0x1cc17d844b091e) (w 0x1f1c2f287cb00de 0xe601c85f10bde 0xee1c9839d0ac1 0x28a202ac0190d81))) (q (q (w 0x11541f64057873a 0x1bd422c4059814a 0xf342c3406385c6 0x1be1068b0880db) (w 0x2a82039c50b0b71 0x5f4258870f0d26 0x2962838980810b 0x248201cc0390f6d)) (q (w 0x19a41214165860e 0x8b60af86168457 0x128a123c71b0a61 0x86c2c3426f82b6) (w 0xbf64ac835085f7 0x170214fc699053d 0x5cc492435f854a 0x7340e4819e8703)))))) (q (q (q (q (q (w 0x10a61318236873b 0x9420cac2190329 0x111e10c80b904b2 0x116610e82cd0499) (w 0x2572275c3c30b0d 0xe403046038072 0x6fa194c32900c3 0x87453b460783f6)) (q (w 0x186629f8b148c13 0x2732321c767140d 0x4c50046698a32 0x1a9e00a88a28d33) (w 0x112360c00b1179 0x11e2363c0390236 0x2ec1fd44798072 0x1bd610180608dd7))) (q (q (w 0x67237cc14506b5 0x2354348894b0c62 0x154a0cec0a70112 0x15342ec4701840a) (w 0x1d462a585d68e37 0xb4c38d477188ee 0x1c9c4aa8a408e37 0x1e5e01080e88f27)) (q (w 0x27d23cdc18b0499 0x102c1fc479f860a 0x1e9e1e0848c8f47 0x175a3d5c5a91019) (w 0x2a9c31147af8a82 0x6040b547b79302 0x16cc3ff47bb82fa 0x1f0e2d7880c8f7f)))) (q (q (q (w 0x55a3e3c0ff0519 0x4fc08147cb823e 0x124c20483c09147 0x15442ef48bd8922) (w 0x11407e843a91d7 0xfc207ec03906d2 0x247e18d89fd13c2 0x249601c84a70b71)) (q (w 0x24de41b85b310e5 0x27424a8c1fd037d 0xafc2e649558566 0x25760a489d692b3) (w 0xb3c14381ff0bbd 0x130c37c84c092db 0x15b237cc03904a2 0x22b427b456b8ad6))) (q (q (w 0x5242fe44f78072 0xe42ec85d712c2 0x17f631a86508adb 0xffa150c0390541) (w 0x175c168835b017a 0x25ee01c84651342 0xd8e47c83630481 0xdb24c4c2bf1125)) (q (w 0x9743d9436d8072 0xa3c08e81049323 0x1844b681ff1327 0x2ec2ef83f9075a) (w 0x87449384650806 0x142c27c49278786 0x128c0e8822492db 0xe446d499b82d2))))) (q (q (q (q (w 0x22b601c88ac91b7 0xd6a022c0390089 0xe4011435b8072 0x81e01c82068047) (w 0x27c2289c0390a25 0xe42be499d8072 0xfce01c83f28afb 0xd1a16dc03905b5)) (q (w 0xe452d43478072 0x269e01c8a8a9347 0x2a1a4dbc0391509 0xe458b49c98072) (w 0x129e01c84a6939b 0x2b4201cc0390545 0x7442bf42a3839a 0x15fe2f889cc83a3))) (q (q (w 0x26fe11989bf0471 0xaa44ebc2a70089 0x161404b823893b3 0x27862a885d893b7) (w 0x16e4288c511134d 0xb4c47549f18b7a 0x16c42d7882e9403 0x28a62f289a0940f)) (q (w 0x27524dcc2a71371 0xda40224a2d880a 0x294e21d843901fe 0x13e252dc18f04a1) (w 0x118407e44f9837e 0x29de1e5840081fb 0x15440304a8588f2 0x10641ef4a878a9e)))) (q (q (q (w 0x131626984c49517 0x642ca894d0199 0x47c1e0848e8033 0x95c3cd411f8082) (w 0x76c10b479b8432 0x296a4a6c1af035a 0x55a54ac21904ae 0x95c2b74aa58242)) (q (w 0x12f45424aa78432 0x186a25ec0bb00b6 0x151c03046598cb2 0x53c0434aa98a92) (w 0x2b0619884c6810f 0x2b02564c2d515d1 0x2b465648a870936 0x94a543c0bb150d))) (q (q (w 0x2a1205ac2d5016a 0x2ac2196c061065a 0xc9444b4ad988d2 0x120c1ed4ae989a6) (w 0xf8c06b83da95df 0x2be60c5825281af 0xb4c584c2d500c1 0x2c5e0c58254962b)) (q (w 0x176a578c54315e1 0x25864b08b21962a 0x126c196824b098d 0xb4c16a85d10662) (w 0x2a1c1988a84865b 0x258419685df11d6 0xcb42a88478865b 0x258616980608ba3))))))) (q (q (q (q (q (q (w 0x2b422b6c5d10ad9 0x160c56045d18322 0x173c23c81910ba2 0xcb6196856d8ada) (w 0x17464e2850114f5 0x131a53dc5e313e1 0xcac2624a858936 0x3ce07980f4898b)) (q (w 0x18207ac69b058d 0xfe41fd8333016e 0xf1c2038b1e858f 0x1a6e2a285de87f7) (w 0x2a1e1f1807b0389 0x2b461e282f1087d 0x125a281c21b0a05 0xf3403f4b23870e))) (q (q (w 0x2c9609f80c080ff 0x8fa3e3c2a10f8d 0xaa402248a5914a 0x2ca64ec85c0964f) (w 0x8cc11c82630135 0x2cb62fa85b89657 0x1fdc4488a9d101d 0x223c33488888fef)) (q (w 0x2122334c84d1126 0x220a597c8850636 0x19a44354b318b52 0x2cce2d4888c8cd3) (w 0x219259ac4730879 0x27f44004b3792e2 0x27f64058805101a 0x10f259cc11b0205)))) (q (q (q (w 0x1f4259dc1490282 0x2cf641c882b0daa 0x224a59fc5a91115 0x1f825a0c88f160a) (w 0x274e434882513a6 0x224a48fc0a7123d 0x223a33fc88f0cfe 0x20d25a1c83b0b62)) (q (w 0x2d0e5a185ad0b52 0x23b2451c11d1145 0x2cdc44148ed88e6 0x98c11a4b37908e) (w 0x2d1e4fa8888968b 0xb5a11bc219046d 0x22cc3e84b4980be 0x247c42c4b4b905a))) (q (q (w 0x206441e88550faa 0x1d4a3eac857109e 0x288440940018002 0x20e42d688948ea7) (w 0xfe42098a70923f 0x2c1c4354a218802 0x223c42688931112 0x2d3e1788438969b)) (q (w 0x2d3a5a8c1c51025 0xa8411c4b53878a 0x2d5612c82368543 0x203a5abc2050bad) (w 0x95c11b49fd93fa 0x2d6e2d6885c96b3 0x180c0308205098d 0xa825aec14908da))))) (q (q (q (q (w 0x6ec27d42a18436 0xb3c239806096bf 0xb2410e8aca96c3 0x2214294888a9597) (w 0x147c28d8882910b 0x16b441c4885910a 0x2d960a18b3896c7 0x20a441689711065)) (q (w 0x10e45b2843e96cf 0x2dae15f881496d3 0x8ca5b6c5ad1061 0x6342634b6f82da) (w 0x97405f418d8aa2 0x1840c5824d04aa 0x2dc62d68832817f 0x147c5b9c5ad106d))) (q (q (w 0x7fc27d4b7596e2 0x16c44464b7789ea 0x9c6138869e96f3 0x205234fc2b304ed) (w 0x22cc3f14b4b9696 0x2d2c2d6886b104e 0x2252455c8ab0db6 0x2482455c8ab13a6)) (q (w 0x5aa4e9c8b1022a 0x2cf43ff46598cb2 0x2d2e04488b0967b 0x2dee40b8971103d) (w 0x15824cac31b1329 0x21f20e5c5650396 0x207216ec7f105ba 0x23234fc8310d3e)))) (q (q (q (w 0x16c443d4b7d9456 0x1f6a5c0c83116ff 0x10e23edc8631166 0xffa5c1c36f08ba) (w 0x116c1e4843b1146 0x86412b82329147 0xa161b78284970b 0x118421e81390925)) (q (w 0x2e1e09f84008273 0x20ea238c3c908e1 0x116c21c4a199432 0x28ec0814b898792) (w 0x1fd25c5c585087e 0x2e36410888303e6 0xf7a5c7c1910499 0x20c25c8c3c516d2))) (q (q (w 0x118421e4b939436 0x14643554b958202 0x21942d4886a972f 0x2e6e15f881e9733) (w 0x131a4c4c9891045 0x20825cec3ab075e 0x22ec3ee4b9f857e 0x6d25d0c82110ca)) (q (w 0x2ddc0304ba38bde 0xa161e68a3b050a 0x13925bbc2bf1049 0xc3c4eb418d831a) (w 0x7fc26349d78b82 0x24543ee4ba583f6 0x211c3fa880d10ae 0x208c45d87de922b)))))) (w 0x2bfa3efc85910ce 0x28ec2c3827d84fa 0xbd45d3c5c1087e 0x5d4c3cd05e2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18791727109),(2,1823976541990731780),(12,4464440851152175808532),(13,145138219417609),(14,145140366901257),(15,145140367032329),(17,13423018121),(18,13423149193),(27,15089778950057228369924),(28,918837140670292132),(29,1657386792527847503),(30,130300248760393),(34,13691617436),(41,14942214005766452543494),(42,10920981438528873594905),(43,188023938146383),(44,1540300897387798553),(48,13825851550),(49,311989605208896916046913601542),(54,15168397490),(55,2292105426830165765949484571869188),(56,544992186069606473),(57,17181843691),(60,1878015339741216787),(63,15772401883),(66,572017632728244265),(67,1261054626854281224),(70,10182836931263069331474),(71,10182981046451145187346),(80,1396185709312139289),(82,117269973957713831009583108),(88,10256632915856673923090),(89,10256777031044749778962),(90,9408668240539762811033),(95,64685132263725575643144350),(107,959382182505422999),(117,534854781291855223646099546248),(121,1845887458651552692312483112730628),(122,122106156644342787438133278),(126,71032693923596414051778719),(135,175926021586973),(143,594279229125663114352330514581),(156,9445746396065932329119),(158,9445746394416664510616),(168,1297054836638056472),(171,88521290514584),(172,9445881502952087322776),(174,1342130966160039973),(178,66526628192333),(181,10773132750418941878306),(187,983013855503596981728575774744),(194,10846928735012546469922),(195,10847144907794660253730),(196,3088681),(198,5172628539734807906794770336891055),(202,7822248250201748045976),(206,5192853994419858785923800360198169),(211,614090803816416128958354473145),(218,1835195),(226,66524480446484),(229,1657386792661942317),(232,175929175818285),(233,16107577515),(245,1333126515751460872),(246,175925887361063),(249,4169428064409286533161),(259,130305752391836),(261,1736709),(263,162730741145638),(266,77380661380308926557708457),(267,131953275027628),(277,2029326516585909895176),(278,11073953900),(279,4169450583507002105897),(283,828762948898160788),(285,16175169761),(291,2555858464789129534723152861593606),(292,1017928976788938903),(304,1153058408301519001),(307,16175161569),(311,195720317820963),(312,74960116246199239473037460),(317,1144036913717919918),(318,103915862605979),(320,1148548761293119647),(321,3481959),(322,1062978719844098250),(332,1387141124380139545),(335,188185324230183448801647394820),(336,918837140468826260),(337,175926021562405),(354,14093884491595489140783),(355,69823657410009292986499225),(364,139650796044470),(365,140752388317394),(366,11806997194241259044896),(369,15089787958356128956422),(381,124258908332213),(382,886430357797342332752749248615),(388,1459212463857270853),(396,1612349146651025481),(399,1468220762757857351),(400,1468229558850879559),(404,71939646596776409353797790),(406,140203236450487),(413,15905792068),(419,77380440014872594662203544),(423,70126220946838673564442820),(427,1860034479021023257),(429,131404995747998),(430,140204444598494),(431,15839223989),(432,14899962010),(433,34156102471254296716828694),(438,140202699612334),(448,1044962122310475815),(462,1333099027826548774),(464,1441214007326769199),(472,846776247693647893),(475,1513254010252525640),(479,112712626946228),(480,1080978823360118984),(492,1540282755446349903),(496,972894631594459205),(505,140752186941626),(506,136903627808916),(509,118211795656857),(532,6678523088336269287572),(538,131957302050973),(545,1531273906789916740),(547,968374537346662553),(556,1148520721666203814),(568,986406529182982294),(572,140202699579566),(578,1724175665335251888982071854546948),(595,140753395081397),(598,11437481281888174194743),(601,2941049),(606,77077839584549566758051999),(610,8781690628810659405990),(612,8597038522895112151190),(618,1441214010615504958),(625,170428262178838),(628,195718774595620),(629,124259244089522),(631,255041945107304749733985255428),(632,1396172513494884393),(635,1071985919098437788),(636,71939794188730202393526444),(641,102816485245076),(644,277331515939561721611654660100),(648,132507057496245),(649,16175177884),(661,1441184320042999840),(669,999919527893917855),(684,3547457),(693,8892407134146174632096),(694,1148544913539522743),(695,8523251547150365376681),(696,1148550411768807614),(700,66528037658660),(701,3187015),(702,71939757254703061325463722),(703,16175079611),(715,12550840429),(717,59379332751380),(718,1153061708514156719),(730,1769983929903431738),(733,17181802557),(737,1396163717200535577),(744,508967238213476393),(763,17114734828),(764,1153058409375244457),(765,1769933346462285828),(766,2367765),(767,1787947744971767812),(768,14794631044877875544068),(769,113262516822174),(770,235235811468354868127023104006),(771,102266125508775),(772,1148521271623344298),(773,128657491050555),(774,1544782504903761945),(775,27985281060),(776,207264250781718),(778,3252489),(779,8121057316),(780,1085494518957334697),(781,14610163604140780027908),(782,14794640053176776130566),(783,14942204997467551956996),(784,1860000941231734803),(785,14351918195407746891782),(786,12618036865012607672345),(787,14610172612439680614406),(788,15975263202939601338387),(789,1837537924313989178),(790,3187039),(791,1751969531393949754),(792,3514711),(793,3416379),(794,3219733),(795,3252501),(796,3186967),(798,3252503),(799,1582161660512826952449269436645382),(800,2029312998639262662664),(801,569483248557709473859642834972),(802,3449113),(803,128657088274516),(804,1933373),(805,3186971),(811,3219749),(812,1541591888941272553707278082113540),(814,3350821),(815,3186983),(817,3252519),(819,3350823),(820,628946084140262229470769823838),(822,3449129),(823,1612349146651091017),(824,495455339551440964),(825,3547433),(826,3186987),(829,3383607),(831,13135225826743652696132),(832,3449141),(835,3547445),(836,999917878962176201),(838,3449143),(841,3547447),(842,3383611),(843,3416411),(844,255039223659079492821659549700),(845,1148547113099706558),(846,1071985919098699949),(847,94908941818863002369474586),(851,2089303612203088261587729672962052),(852,3285329),(853,1657386792662171689),(854,140754602934383),(856,1121515067961442473),(857,12545173125540526399508),(858,3252551),(859,3318087),(862,104466155479210),(863,3481929),(864,210470662604424519479910858758),(866,3088695),(867,112161730027669),(868,8043600154838470156311),(870,186923151433801),(872,130857454854342),(874,544982288182976537),(875,66526158331940),(877,3383639),(878,66526762426390),(880,3449175),(882,15772328114),(884,9482711950605160300746),(885,8191327264458147291295),(888,1121523864993988761),(889,122608030023835),(890,131405465313438),(891,10920801280799883427865),(892,574474002033287802400930152614),(893,9445854480257496055977),(894,3449189),(895,1153058407294771353),(896,8855513644349823500479),(898,633902372935392136912942972964),(900,3449191),(901,495452590168531014),(904,1860056470931497033),(905,1603340845535633449),(906,3187055),(908,122610177507483),(909,1153061708111470767),(913,3481969),(914,14631256191),(915,169328750534697),(918,1582216129875072045039775274549252),(919,65289410679062857581273236),(923,17181548741),(924,139652607492155),(925,17047437371),(926,981897980142665818),(927,1153058409308496073),(928,1441214007326769193),(929,3383679),(930,1657386792661942313),(934,1153058408301502617),(935,8120729636),(936,1153061708111790287),(937,9372026982009962094644),(938,1058472920119468213),(940,544975691784421384),(952,1153061708111732943),(969,508940846713184297),(971,65289410679062857111486612),(973,855784546662473897),(975,4058770141606545367113),(977,9187491980683735875782),(979,633897843965326329546490347720),(981,128654941085748),(983,1153061708514443471),(985,7932955736791659724953),(987,33617994427942115373695103633691433075283809320964),(989,88255385108873683681992741),(991,102266661724212),(993,128654940790836),(995,66196215737755668879589533),(997,88521290481813),(998,1053958868621434964),(999,8302021240249378291910),(1002,39881586526911834102938031823738617940),(1005,103371644043178590817992759),(1007,4868308207292998783531895990222901),(1017,169330495365149),(1019,9150666023437828227180),(1090,1080992568865448047),(1099,8560329690579088072873),(1100,7969961829224420925593),(1101,65288746528717261354745992),(1102,130857723322565),(1103,1835099),(1104,14462598659850004201478),(1105,68010158000122906161946810),(1106,6287802016356451746225159397310468),(1107,8338914725097725542596),(1108,8523409194030192017609),(1109,76775940094462099585171550),(1110,15906726044),(1111,1531270607113986073),(1112,66526158290964),(1113,1540282755446136857),(1114,66524614680614),(1115,188029843783767),(1116,66526762426438),(1117,28412966877251568434323481),(1118,633897843965326328996734533792),(1119,188022327468054),(1120,14499483139698522718212),(1121,77380144830941916288123055),(1122,1751918947952803844),(1123,1612350796187099174),(1124,1261037034668236822),(1125,227056533954630),(1126,3468379737511575207961),(1127,1531274456545533971),(1128,15772303538),(1129,382843355748802585),(1130,1396163717401862169),(1131,129208120131762),(1132,2924665),(1133,130307900022971),(1134,3481957),(1135,1540354232225087558),(1136,140203907727582),(1137,140203907621071),(1138,23892369444),(1139,1540300897656692806),(1140,7010609527555657932954),(1141,1148544913472209071),(1142,140202431078602),(1143,140750307680411),(1144,17181548747),(1145,414377898989232148),(1146,1540287703517159503),(1147,1612476689999913039),(1148,1612350796187099206),(1149,4169459613245909671977),(1150,2433145),(1151,136903760986184),(1152,3514697),(1153,70126220762173494508462216),(1154,20671004677),(1155,3088753),(1156,66527836299334),(1157,3137913),(1158,59377654865961),(1159,1121523315305259177),(1160,3416405),(1161,2793781),(1162,70729982767761952366329962),(1163,3514709),(1164,229251731496980),(1165,66524010586132),(1166,170431751839791),(1167,139654621249656),(1168,66526628192324),(1169,122060489269402),(1170,17181794485),(1171,631417430156646070257620312247),(1172,22817710085),(1173,122060287959190),(1174,59377587757097),(1175,1153058408234655928),(1176,1153061708514517182),(1177,118761551708365),(1178,3481897),(1179,131956026589296),(1180,66527836299302),(1181,1387155418501259289),(1182,104466155479194),(1183,129207314825370),(1184,66524614721568),(1185,3088705),(1186,3449209),(1187,8523395679932774949014),(1188,1153058409979510985),(1189,3514649),(1190,72544109294885952004866184),(1191,3416421),(1192,105015844110507),(1193,3416373),(1194,6287802019077125154196576016580612),(1195,1153058408301519029),(1196,1720444884026638391),(1197,1153058409979633880),(1198,1004406083547447455),(1199,1153061707843354831),(1200,1148531167496429726),(1201,8781695141208057634985),(1202,1612358493171146790),(1203,1612358493171146822),(1204,13208440776058034905161),(1205,2916357),(1206,1085498367852232874),(1207,66527366266918),(1208,1540287703718486089),(1209,59379332710420),(1210,8121057348),(1211,195720318197833),(1212,1531274456545533977),(1213,633902377437122862257100210328),(1214,117658147291287),(1215,17114693857),(1216,14315015698961427202052),(1217,16712081644),(1218,8523251546600273944726),(1219,1603343596932210761),(1220,1144046258962169919),(1221,12101964876264102830088),(1222,169328750534692),(1223,66526628192276),(1224,7932955736241568293017),(1225,65893467783028445508092062),(1226,13208332675371313324073),(1227,1333127614860410888),(1228,170430141227039),(1229,195733739708461),(1230,132507057496213),(1231,17181401269),(1232,1153061707440644286),(1233,123710025162926),(1234,186922681573396),(1235,13691756725),(1236,195720318197837),(1237,1612349146650828835),(1238,544986138151395353),(1239,71637488735172821102510234),(1240,1612349146650828841),(1241,1387155418031357977),(1242,23892697156),(1243,140750710350011),(1244,1058450378587521197),(1245,1153058408234393753),(1246,128657088569428),(1247,614082641722238621718240624804),(1248,169328817643561),(1249,544997684701659216),(1250,1603343596931948585),(1251,23892369516),(1252,140752186941637),(1253,23892369573),(1254,17181843643),(1255,544996034964283465),(1256,6287802019077125167707374898692100),(1257,66526158290973),(1258,999917878962200774),(1259,1062966623269773468),(1260,13691756731),(1261,7859263338287885222045),(1262,1017928976990388404),(1263,70125667467947571359850649),(1264,1153061707843092655),(1265,140203907670238),(1266,1477227412391010374),(1267,1153061708111864030),(1268,124258908332215),(1269,1657386792527724585),(1270,195720653414436),(1271,20669964333),(1272,17181843637),(1273,1071985919434211494),(1274,4058770141606545268804),(1275,8781690634858913194150),(1276,8523251548799699968169),(1277,12080996517),(1278,886437612311621326649788104756),(1279,1387155418434150425),(1280,1148544913472151727),(1281,8191327264458147291289),(1282,999917329071923353),(1283,14631256171),(1284,1153058409375523029),(1285,1387155418434150429),(1286,1153058409308414153),(1287,1603340846676647972),(1288,544986138151395347),(1289,1333126515751460900),(1290,162730472669201),(1291,8523364151435908554902),(1292,1144016572148334655),(1293,17047486523),(1294,1477227411921223688),(1295,2097213),(1296,75263823593768775060996251),(1297,8855473082259450224692),(1298,14124629654013445671652665942165471236),(1299,139650056806452),(1300,140202833797310),(1301,1540282755445858323),(1302,1121518367436087494),(1303,544992183921860649),(1304,12101964941685715771400),(1305,98966449619093),(1306,1333094629511577608),(1307,162731278016519),(1308,193132549993065123368197554182),(1309,120410617757855),(1310,8080619771269286658197),(1311,1531274456545533981),(1312,11806425148020826218537),(1313,120411020501140),(1314,9777116656828877504516),(1315,7859258839086237180056),(1316,118761551708363),(1317,13134590733973505613865),(1318,200569863221943472370722406404),(1319,22951944199),(1320,123709488275604),(1321,8670969634171383144620),(1322,162731278016529),(1323,1860043277261791305),(1324,202317723713553),(1325,8523224525002509721750),(1326,1747441190875791432),(1327,10330559516384411435016),(1328,8634022090179890462804),(1329,180333329285137),(1330,118761551708229),(1331,972895731106488470),(1332,8892389116999288766630),(1333,1387141674135920659),(1334,9187518980837935972488),(1335,170427993677846),(1336,100065961246871),(1337,1148544913002586302),(1338,1835066),(1339,122060220711062),(1340,24764055620),(1341,17114734773),(1342,855786745484386458),(1343,1144006672784990245),(1344,9445818456959042003104),(1345,986403780672577693),(1346,130857387475110),(1347,7859258839082276978741),(1348,139653681234011),(1349,1013427028240834708),(1350,463918595072901142),(1351,7859159753297432559769),(1352,195720317935661),(1353,1153061708111863998),(1354,1040432131384615062),(1355,1333127614860410916),(1356,1153058408301404313),(1357,1153058408234295449),(1358,66527701671977),(1359,11363613230904304377892),(1360,170432825581606),(1361,1062978720179380399),(1362,103914654646424),(1363,1040435979809628329),(1364,131407411994782),(1365,1531399800871174173),(1366,186922681638989),(1367,892989),(1368,140203706294494),(1369,14093884491595019575358),(1370,1540282755446136863),(1371,1612349146651091023),(1372,1787985132394184775),(1373,6936839128509930919050210349023236),(1374,120410819035284),(1375,66526292525078),(1376,1071983720075550886),(1377,1121523315305283753),(1378,17114603708),(1379,1540282755446333513),(1380,9408807852129016660127),(1381,70729207950471510334210202),(1382,8670825501388973662362),(1383,169328347815956),(1384,120410819043482),(1385,1441321209710420013),(1386,1121528813870391512),(1387,1531283802394566724),(1388,140203706294479),(1389,855784546460942375),(1390,1387141674136035363),(1391,1148548761762881719),(1392,131954214576300),(1393,8302003222551192854681),(1394,140203907596478),(1395,1540300897656692758),(1396,1040442027123564713),(1397,1540281106178498585),(1398,140203706294462),(1399,9482639886412710297796),(1400,140203907334319),(1401,1513270503128268872),(1402,10330568524683647590420),(1403,169328347734036),(1404,7010591510958125162646),(1405,1720444884026581023),(1406,1148547113099509926),(1407,103916332368027),(1408,13221437548),(1409,8006846305223574782101),(1410,66528037658692),(1411,4464621031426389368905),(1412,1148531167496429742),(1413,103915929665685),(1414,23891640325),(1415,122607761555607),(1416,927841590474686518),(1417,8781695141208057569449),(1418,140201558532279),(1419,7010587004609718722710),(1420,136903627808964),(1421,544997684701659177),(1422,1153058409979240617),(1423,972894631594729625),(1424,1153061707239243959),(1425,9445746394416463519904),(1426,117659959255191),(1427,112162871140524),(1428,15839363259),(1429,64080005230596461482508444),(1430,1144050660902011104),(1431,8855473093253559672903),(1432,128658296528998),(1433,136355146358904),(1434,1148538315395907738),(1435,103371791689222865969561694),(1436,102265185853589),(1437,120410080796831),(1438,74961223073362758620119098),(1439,131957099847792),(1440,9372026982006338297924),(1441,17047568570),(1442,6936791021115222990996),(1443,628943057840675982739585441860),(1444,932350138709885086),(1445,544982288719847449),(1446,628946084140262229470769823865),(1447,122060489244869),(1448,9371756706654732124180),(1449,122060489269445),(1450,824258248618221716),(1451,1153061707239121071),(1452,824258248953856148),(1453,139652204494907),(1454,69823805015489279413502143),(1455,8707921672961711890605),(1456,9408843900718117511326),(1457,136351925133432),(1458,122608030015637),(1459,103371644043204984734203962),(1460,986403780672569493),(1461,837769594772381754),(1462,15033909375),(1463,6936804533563976687785),(1464,126456320483430),(1465,131953878622320),(1466,1080990366889402479),(1467,1116992771669819455),(1468,136355146301499),(1469,103371643980144688172294198),(1470,846834406221133245058214199317),(1471,15705309243),(1472,15705309370),(1473,1058469622188753103),(1474,846777347407683748),(1475,8191322758108935348379),(1476,123709756727498),(1477,986399381552259228),(1478,579425458335557319527531774011),(1479,8523251547150365376687),(1480,986407079945781434),(1481,17047486650),(1482,1013430326239125663),(1483,13577312604388932247593),(1484,139653681954902),(1485,1035927978377003071),(1486,1040455773703495846),(1487,1053942376886517823),(1488,4746613740603038102058592031440949),(1489,17249018043),(1490,1040455772025512107),(1491,1062973771571937482),(1492,15839486149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2105252,get4 s2105252 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2105252 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4a474c2a711d1 0x16a441d4313899e 0xae450c4bab906a 0x2ebe1b58060975b) (w 0xf6c1f180950855 0x2ece17b84009763 0xd2e249834b0921 0xf141f18b0307b5)) (q (w 0x3fc1b280449607 0x2ed61e6843b0872 0x21ea191c32305fd 0x11cc3d74bb78b52) (w 0x23b61b588ec9773 0xa325bbcb771129 0x294c21e858509e6 0xf1404b83e289e7))) (q (q (w 0x2ef623083609777 0x20aa5d5c5ad1755 0x14a441a4bbf8b5a 0x107451945299066) (w 0xe2c5d44bc1957a 0x2f1604e83fe9787 0x2ea25e3c1d502dd 0xf6a4dac301136a)) (q (w 0xe325e4c3c5082a 0x4c25a4bcb86d2 0x6ec02244b5802a 0x2f3e1bf84a0979b) (w 0x29d25e8c09d0195 0x2f4e1338a758b5a 0xa2414380ff1799 0x2f564d385c0979b)))) (q (q (q (w 0x2c9e5e689b9164d 0xbaa5ebc391095d 0x6925ecc06700d2 0xdc4191401d803a) (w 0x14b455b4323893a 0x86c3e38044956f 0x2f6e09084928f8f 0x61200dc01b0689)) (q (w 0xe544f24bdd95ba 0x160c14643958736 0xa9e15381bb16be 0x2eda00dc6130035) (w 0xf6a1cdcbd30afe 0xe6c5a14613878a 0x2b4455e439b97a6 0x16e4289899d023a))) (q (q (w 0x40c21e499d8b7a 0x2f4e0fe828896bf 0x15d62ba8bdb0a25 0x15ce2de85730b81) (w 0x2f6e1cd857f1101 0x2f6c5a182671101 0x107458f439b8736 0x2f6e3778448963f)) (q (w 0xf241914bdf806e 0x102422d86888647 0x267c5a146898792 0x1a241cd85f5124a) (w 0x2f2a344c39b09ba 0x269c2db8bcb8776 0x5543974be1924a 0x2f8e21182630122))))) (q (q (q (q (w 0x2ea45f0cbe10b81 0x86c5d54be5915a 0x170427f822d0466 0x2e2c5b4842897cf) (w 0xe3427f822d079a 0xeec1528be306ca 0x2f9c4d38bc3134e 0x10a61318be317ca)) (q (w 0x7f422e846100c1 0x3fc59387c709e6 0x2f54156803f0436 0x112c03f47c78082) (w 0xab61568b851156 0x2f5427f87c7045a 0x13742148be50082 0x8b6344839b09be))) (q (q (w 0x57c5d5821b1655 0x170427f84350c2e 0x10a41528b428853 0x8b61cd84df045a) (w 0x8b45e488d91369 0x8b653a839b09ba 0x24942fa8be317c9 0x2f943e38b628853)) (q (w 0xe6c26e89250bea 0x8b61168b33045a 0x1702259c4b312c9 0x2f7c1ea4689915a) (w 0x1ec0498859060e 0x1f0421680ff024a 0x2dcc0aa81090ed6 0x13fc25184a102d2)))) (q (q (q (w 0x253c48886890b82 0x22ae407858d0e56 0x2f32593c2930389 0x3ac030821d0592) (w 0x147c4da82fc81d7 0x12841bd864285fb 0x5a455983d51332 0x2e6c43182c50452)) (q (w 0xbf440f880b10aa 0x254c14187430cf6 0x1cc4394894f1222 0x3ac12e858d0e56) (w 0x1ec04985bd090e 0x112c22d845d08c2 0x8407f84f3024a 0xfc08480410846))) (q (q (w 0xbf2075c4ff02aa 0x1c8c14185610766 0x147c3958731129e 0x137c01084878b16) (w 0x2e2e1cd84dd0846 0x13fc0758b9b96e2 0x137c45586890b82 0x3ae116839b09ba)) (q (w 0x16f2455c2bf0481 0xe6c0758bab8bea 0x2f2c4ec8b7281d7 0x2f3646d8b729787) (w 0x2f342dc4bc39786 0x253c4da8bc30bea 0xe6c26e858d0e56 0x13bc1204bc381d6)))))) (q (q (q (q (q (w 0x20b440a8ab7057e 0x6a4451825d0b5a 0x25944b38173062a 0xa0c33d896b14b2) (w 0x1cc4394894f0e46 0x147c0ee81e10e56 0x22ac40a41dd8b16 0x1634394867b0b5a)) (q (w 0x39c12e809d03c3 0xabc0aa812301da 0x2f2c4ec8b7103ba 0x137c010822d1752) (w 0x13742118bc301d6 0x236c5cd40ed8736 0x2f0c07580ed09fe 0x7761cd8b2d01db))) (q (q (w 0x3b40ee88db16d9 0x161449f40eb81d6 0x118403081bd051a 0x2d8c07f84f308ba) (w 0x2eac2e088ad0a1e 0x2d8a076c39b01d6 0x2ea45e581dd93b2 0x13bc46d8b6289df)) (q (w 0x2d8c46d85b889df 0x3ac07684ef0bea 0x2cfa075c39b09ba 0x13fc1cd80eb1716) (w 0x3b607585c11662 0x2eda277c9530fe5 0x20d2076c0eb01da 0xbf42d683bb13b2)))) (q (q (q (w 0x1cac398894f0506 0x845c585010b1e 0x3b426f80eb167e 0x2cc41cd84dd0846) (w 0x3ac5db40ed81d6 0x3ae0758b3301da 0xa444ec85ad1679 0x3b65968bc90b82)) (q (w 0x2ea40768bcb1659 0xe6c26e822d01d6 0xbf62d487dc81db 0xa4417e86d51379) (w 0x2cb45e487ab0b82 0xe6c26e8ba901da 0x293217ec0eb045a 0xc1c0e384f38722))) (q (q (w 0x12842b1856112ce 0x1cc44a787230506 0x228e2c586170e56 0x10545e48349090d) (w 0x1e6419b88a31006 0x203c51188090eae 0xdc5ed88ce8693 0x2164243c3070d82)) (q (w 0x128c2508bc902d2 0x1cac4a78911136a 0x1f043b5878b0b1a 0xdd42794757885a) (w 0x29642b0896702d2 0xa0c4b584a30942 0x1cac398894f0e46 0x228e2c584f38a3e))))) (q (q (q (q (w 0x4241a483370eae 0x8b417e84ff115a 0x2eaa3abc39b09ba 0xbf45b98a4d91b6) (w 0xd2445187570736 0xbf427f88ad0212 0xe6c26e8337045a 0xc7c15e89d08693)) (q (w 0x197c2bd8623030a 0x7a41c883b70d96 0x12d44b3896502c6 0xcc25185630ac2) (w 0xa0c33d8027005a 0x1ca4279894f0e46 0x22140cc872b0e62 0xd243d58b3f0b16))) (q (q (w 0xcdc11682fd09fe 0xb61cd84df09ba 0x185c2508169090d 0x16343958911129e) (w 0x121e1868bc88693 0x13fc216834910aa 0x202c3b387870f72 0x20ca279c8ad0212)) (q (w 0x8b427985ad149a 0xb41cd82fd09ba 0x1702016c02d1662 0x13745d48bcb03ba) (w 0x2d8a0eec02d0736 0xbf61e4845b14a6 0x254c4bc8acf17bd 0x188a279c0891222)))) (q (q (q (w 0x7a41088981156e 0x1c7c02c89650ac6 0x147c27986df0e0e 0x216c0448973060e) (w 0x1f143c6876d085a 0x22b408484ff0fc2 0x143c17e848710d2 0x204407584dd03ba)) (q (w 0x221c1cd8891045a 0x1b0425040eb805a 0x236c2de41dd8946 0x3b42fa8b63045b) (w 0x2ccc016839b01d6 0x2f2c594402d805a 0xeec1a840eb9752 0xbf65b48abc81db))) (q (q (w 0xa944d3838b070a 0x121e1e285bd0b72 0x2482279c12b02a1 0x141401b86ef0892) (w 0x2d4404181dd0d82 0xa4c4c68a0b1336 0x1f2421680eb1076 0x2f2442e878f0ede)) (q (w 0x163c3958953129e 0x2ea45e58bd51026 0x26d419140eb9126 0x1cac0af894f055a) (w 0x10a43e385910c2e 0x3ac45684ff09be 0xe6c26e802d112a 0x714149862a855b))))))) (q (q (q (q (q (q (w 0x7741838083006e 0x26d42508bc910ba 0x185c3958169129e 0x42415688130b1e) (w 0x139c07584ff115a 0x1dbc3e484dd085a 0xb41cd88950f1e 0xab61af8b4281d7)) (q (w 0x188c0c28999063d 0xedc365865f0af6 0x158c47c820d0722 0xc8e39182830cf6) (w 0x1cc43948163060e 0x185c58289391386 0x217415688130b1e 0x1f2419b8ba91792))) (q (q (w 0x223c28c85010f1e 0x185c0af8b2a855b 0x223c28082a50436 0x22545a184351126) (w 0x2f241808b048853 0x223c44988950852 0x58c1ba83228853 0x24e44e187310e52)) (q (w 0x204c2c78617160a 0x140428c82ad0852 0x137c0cc80eb111e 0x1e3c3e484dd066e) (w 0x22241cd8893112a 0x20c36040eb805a 0xb40758880855b 0x3ae0bf84b0805b)))) (q (q (q (w 0x8a40bfc49f07ad 0x12c40f485628647 0x7a614187230a46 0x175a1cdc2d100c1) (w 0x17dc016442988de 0x12741b8828489bf 0x18ae2f1802c850b 0x2af229ac5350bad)) (q (w 0x142c26f46ef9672 0x1d5e1e884a489bf 0x5140a08bb30881 0x17623e3c46f0f57) (w 0x1f1c03048a385a6 0x10a45dc85710a86 0x17da214c3c908de 0x18ac2b4c5d70ad2))) (q (q (w 0x150c03047c7805a 0x266e2d88b6692e7 0x14462fb85110ae5 0x1f1c225899b166d) (w 0x1ca436d84df0852 0x10a6016862b0b16 0x16c440687270fe9 0x1cac4a985111062)) (q (w 0x137c21484d90b16 0x117c2b44429805a 0x10a6016862b0852 0x175a26fc6ad0cdd) (w 0x15c41688bb912e6 0x1446016862b0852 0xb3c1688bb900c1 0x15ce22f81b48ae3))))) (q (q (q (q (w 0x10a601684290a22 0x2de2288c5e30a69 0xb42f1883900e6 0x15c42ed44298852) (w 0xb3c57845358bc6 0xb4214853506da 0x14d637789228853 0x248c55e81411671)) (q (w 0x18ae0208b5e8ae3 0x10e2356cb530a69 0x19440a846ef81fa 0x20b458388348f8f) (w 0x248e41988371052 0x25ce02e805b0aa5 0x13d24cdc37b179d 0x184a4dacbd506d2))) (q (q (w 0x1745a449d19782 0x294e21a85c0949b 0x10f2583c07f1701 0x176c57f87010752) (w 0x179455889730b7a 0x219446a87dc9653 0x2cb62d887f49657 0xb403f8b29160d)) (q (w 0x22c15644298852 0x20e2583c3d5055b 0x4545ef4b318b62 0xb6e1e282da9667) (w 0x2cde1fc82f70871 0x24441e98b3307ad 0x2cde1e48b369667 0x222259cc42504c1)))) (q (q (q (w 0x1ec11b4b4996e2 0x2d7a5a8c15f046f 0x10402183690dde 0x141c2828b328ddf) (w 0xc1433789f50e0e 0x2174182884c9667 0xf1420b83da96a7 0x221428c888e96c7)) (q (w 0x175c526870096cf 0x14043554b718bb6 0x2cee59d8b5e96e7 0x2db449285ef1101) (w 0x2d0c21489250bde 0xe2409c862a96bf 0x16f42dc89a7070a 0x109c13041398bde))) (q (q (w 0x210c599886084c3 0xf02315c7650f6a 0x10f4249836f0696 0xabc28a811d0242) (w 0x16e42ba81e5077e 0x2d7c5c985ef0b7a 0x10d459d434b8852 0xea42f085db0b72)) (q (w 0x17842b445758e02 0x2c522b4c4290696 0x1f923b2c5db0a96 0x140440647e58d56) (w 0x1fb42e888649677 0x1d942ba47ed900a 0xd742f085690bb6 0x10f23b2c34b0852)))))) (q (q (q (q (q (w 0x17841ae85b909da 0x2d7e16b814109db 0x2dc42ed835d040a 0xd2c2b485e10eca) (w 0x9a42d2434b8852 0x26e08d809a8853 0x15a61e487ab00c1 0x16823b2c5e90b3d)) (q (w 0x9a42d347ab84d2 0x2ee42a185688b4f 0x20a22b4c5d70bb6 0x14445c04b79860a) (w 0x4ec2b585f68a23 0x2ee458a82d70a22 0xd742f085db040a 0x2d7c2f08b7105af))) (q (q (w 0x17841ae85db040a 0xd7416b85748a23 0x13b216bc5e10bb6 0xb5416b85bd15fe) (w 0xb5e2f085db0a22 0x17b403944ed9686 0xe1428a451189da 0x15d63ed881e8ad7)) (q (w 0xb5e5b682d71101 0x124c210836f0781 0x474090859f087a 0x16f42dc83bf115a) (w 0x13b416b85ef0272 0x12c209cc34b0a22 0x14bc2e642d78306 0x1484450434b8582)))) (q (q (q (w 0x3ae29180ea86df 0x10f6033806905d9 0x260445080eb1189 0x117c55840eb9182) (w 0x144613a8bac89db 0x2d9a297c14916c1 0xb3449345f78956 0x207e24d8b5c8fb7)) (q (w 0xd1a493c21b135d 0x2c343db4347882e 0x2bc05688a48f6f 0xbdc27e48a58482) (w 0x131c03081fd135f 0x11a42ec81490c06 0x17a4301c5d70932 0x17c44f84b5d8a8a))) (q (q (w 0x17de2ad85f693e3 0xa9a40fc331103d 0x17bc1a342a78a1e 0x2a462838a90868f) (w 0x277e21183bd13bd 0x54e21181530921 0x4e4598807f1119 0x17b426b87aa9663)) (q (w 0x1cc2d88ba08f57 0x2c762f38293163a 0x1cc27f892d1659 0x179c58e8b2d8b72) (w 0x295e52b867c963b 0x2cb258ec44b1639 0x214c58e87ab0bce 0x1eae4188a1b1662))))) (q (q (q (q (w 0x1f6414988bb1039 0x21ec38d8060963b 0x21842f08b1d0b62 0x11d423988530896) (w 0x16c44234b1d9662 0x156426a84a0965b 0x25c436f86e7129e 0x210c31582b3060a)) (q (w 0x2e32315c6ff103a 0xac428085d90a9a 0x2c443f38793125a 0x7cc3f847938526) (w 0x178443e862b0f26 0x1c6c59641f38526 0x25842ec462b80c2 0xc6c38585170f27))) (q (q (w 0x7cc2f082610c56 0x11d458e8861085a 0x1eac429844b08e6 0x22820f9ca1b1662) (w 0x20c2130c0af0b6a 0x16b443541f383e6 0x7ce0f988788b6b 0x2a02315c93b0fc5)) (q (w 0x142c5a147ab8842 0x2a062f785b912c3 0x1fec588c4db0b3d 0x108427f85ad125a) (w 0x295c315492d8bde 0x10942da85ad109a 0x2d6c49683c1092e 0xefc15781211502)))) (q (q (q (w 0x16f40f282910442 0x117422585ef0b72 0x16d659881f308be 0x2a4455b8afb1449) (w 0x1bf438487430942 0x147c2b087210e3a 0x1eac24b88370766 0x1e843ad877b0842)) (q (w 0x18ae27f85ef1076 0x20ac28585290f3d 0x25a441b452989fe 0x25c437182830a52) (w 0x424090862b1052 0x16e42de81e5055e 0x20ec41582210bde 0x16d4416806103ce))) (q (q (w 0x117c22e84610896 0x117c5a48b3103e6 0x21fc0f9cb3103e6 0x16d612e8af88a53) (w 0x2cc4294845f123d 0x1834459452983e6 0x20244928b7e8c1b 0x20c42948a1b0bc2)) (q (w 0x7d40cb452990fe 0x289a0d8c1b1035a 0x2d0a0fac13908be 0x4e422f85ef124a) (w 0x1ffa0fac1f50c57 0x8920fac1f50c56 0x1274036462b855a 0x1c76167839a80db)))))))) (q (q (q (q (q (q (q (w 0x12743d5c37109f9 0x10a2459c54d037a 0x2a32213c42709b6 0x10a600a80110026) (w 0x247e2c481b50a51 0x1e52452c2bf1149 0x16a4432492d94aa 0x289616885da9437)) (q (w 0x8341754a2788ea 0x84c3fd4a578576 0x29f653e81c09503 0x2202546c8850b99) (w 0x2a0c4564af9976e 0x247c1e48371050a 0x8b611685b8963b 0x27620fcc1f9035d))) (q (q (w 0x2cb65d385c106ca 0x2a34598c5a9173d 0x19060448640951b 0x207259dcb3b101d) (w 0x2a343a3868d1156 0x2c7658e8af89693 0x208441185d10fcd 0x2143fa4b5b8ffa)) (q (w 0x22145ad85a91106 0x2d7e53a8880810b 0x1bc258ecb1d1725 0x2dac2e646f184d2) (w 0x20225b0cb750b5a 0x20c442987d913fe 0x27fe04480d08fb3 0x11061e48a210881)))) (q (q (q (w 0xa32510c0bb00c1 0x103c3584b6797a6 0x1e243de872c8d63 0xea422047698ed2) (w 0x289c166870106b6 0x17841ae822d0bb6 0x2c74237813908de 0x179c2b44441923e)) (q (w 0x247c58e846f0882 0x2e5421281568883 0xe244788493091a 0x16f42dc82a913b2) (w 0x179e22085698bde 0x1104380c5ef0459 0x2fc2d48914923f 0x11741e6843f04f2))) (q (q (w 0x19a410e844108c2 0x27641c282a50896 0x17bc2de85b91672 0x2fe48f85e70882) (w 0x109454c84e10b3d 0x205c45d87d284f3 0x2e843ef8987107e 0x1f5437e870913fa)) (q (w 0xe143a38a8c870b 0x16f414882a504f2 0x19a405f84410bde 0x2fe2f3844b123e) (w 0x7d21c2c21b16cd 0x162405f81f383e6 0x6e45da40bf8882 0x2fc2bf844083eb))))) (q (q (q (q (w 0x2fe220858903e6 0x4f22f3c5ef1671 0x16f415489d90776 0x179c09ec4210bde) (w 0x1fea334c441017e 0x13fc0428813121a 0x16e411686ff0522 0x110405f85ef0b7a)) (q (w 0x2fc220813d0cd2 0x2142f7899e810b 0x17cc4a440858882 0x110405f8421010a) (w 0x216220858903e6 0x116c05fc5690271 0x2fa042c441010a 0x216042844108be))) (q (q (w 0x2fe1d483a5097d 0x4e626186f5097d 0x229a09ec51b10ad 0xbdc09c41f3865e) (w 0x10e421d8101065f 0x11061028554874b 0x200c40689871001 0x4f442c4555901e)) (q (w 0x17ce3f68866827b 0x21ac41388d50fc5 0x15a62b481b48cd3 0x13441e689e90325) (w 0x2e741d583af097e 0x1bfe2b4808500be 0x4e23eaca7d051d 0x10fa3efc47f0662)))) (q (q (q (w 0x17bc17b85bd04fa 0x10fa3efc7df0272 0x276413e87ed86ca 0xc4a13ec5ef0b7a) (w 0x10dc59682ff0716 0x1fb44ec4313810a 0x207c5d283130516 0x18413e847f0662)) (q (w 0x2142b485870fbe 0x9f42308af884fb 0x40449f85690dfe 0x9f61e686ff04fa) (w 0xc4e1d583af097d 0x10842b4c5ef0b3d 0x21424d827c8b3f 0x9f42a7835c84fb))) (q (q (w 0xb3c475435d810a 0x1bfc1ae80608dff 0x27821aec08504fa 0x2142f08061059e) (w 0xd7613e835d08e6 0x9f41ae85e1144d 0xd762a484fc84fb 0x15ba05fc0bf065d)) (q (w 0xcbe0c7825f0df2 0x257a3efc5491625 0x106c58847ed88e6 0x272458583e28837) (w 0x121e1e284870b7a 0x107c40fc9c90c25 0x107c54c4487890e 0xbc417a84fc90cf)))))) (q (q (q (q (q (w 0x229e11683f289fb 0x7e603086f503f1 0x208248ac21f0dc9 0x208e4118b5b0a32) (w 0x18248fc5e1090d 0x28042a784bb016a 0x1f944e287f0816b 0x126c4f444bb90f6)) (q (w 0x1fb451380608fcb 0x14ec2ef47ed8dfe 0x202454e87f08a77 0x23b403047f190fe) (w 0x184080843a91db 0x1bfc1e2849b03e6 0x4045d741f38ae6 0xf145a781f2927f))) (q (q (w 0xbdc17e41f38ae6 0x6342b9c3c505de 0x252624d81f3123e 0x1824cfc5011385) (w 0x252623984751292 0x4e405f82ef05f9 0x11d423981f3078a 0x267217ec49b1292)) (q (w 0x46407249498bc6 0x2c945d8826d0856 0xbbc0c883dd0206 0x1b442608b69087e) (w 0x941e2849b017e 0x3964a482fc817f 0x177c25b80b513b9 0x2af42b8842b01c2)))) (q (q (q (w 0xbc45d881f30c26 0x247c1e280e50872 0x40e2f282da816b 0x2d208cc5710bbd) (w 0x12ea05ac0e50206 0x1cac398894f0e46 0x1fe42e8881084db 0x1fdc136858d111a)) (q (w 0x2234280889084db 0x2cec2e08291038a 0x87c44b826d09fe 0x145c24d82f70b0e) (w 0x2af429a807b0a76 0x10e4178891f13c6 0x10e41788bb1078a 0x2d407281f3078a))) (q (q (w 0x2d60728103123e 0x247c2b9818d0271 0x2d424c836d03e6 0x2a4a072c47308ea) (w 0x12641ae86e903fa 0x39430c80bf06e2 0x7cc48f847506da 0x2fe05a85450932)) (q (w 0x2fc5a785710d35 0x2fe05a81f3078a 0x2fc072c45f00fd 0x1bfc49f40b5816a) (w 0xf14237843b0872 0x4662378118817f 0x46425c8b870d59 0x10e421d82f1017e))))) (q (q (q (q (w 0x2fe05a846f078a 0x11bc37f828111d9 0x153c24d83a48233 0x2fc23783c50232) (w 0xcc423840bf816a 0x10e41788535027e 0x11bc1e2843b017e 0x23a402240b5816a)) (q (w 0xdb417f843706ca 0x2af4309842b0126 0xcd422f891f078a 0x2fe05a846f08e6) (w 0x275c27f897510fd 0x3fc180891f08be 0x2fe29780bf15a2 0x1fc208cc9b70b79))) (q (q (w 0x57c2e084ff0362 0x27f411382290522 0x1cac39889530506 0x21fc5d884dd0b16) (w 0x10ac06b8583049e 0x10ac07080df07b6 0xf1455e83db00f6 0x247c297845f08de)) (q (w 0x2fc17a80b5017e 0x35e1498a86817f 0x248c398828313fa 0x6365d8887f0b16) (w 0x11bc05a891f078a 0x1bca0d8c0bf08be 0x6c45688aff14a6 0x1fd205fc0bf08ea)))) (q (q (q (w 0x220c4328847132a 0x2fe4a480be8363 0x17cc0d88501165d 0x12bc22c882304da) (w 0x177c28b86f503f2 0x162c398828310f2 0xb3c02d805f09ba 0x26420380e101be)) (q (w 0x46c16781f50d7a 0x247c55e86130a6a 0xbc402d843b016a 0x37e1e280bf0872) (w 0x37a0d8c2cf0bb5 0x81c2e040df9292 0x24fc21c41f384fe 0x2fc06f83c50876))) (q (q (w 0x7d4178818c83eb 0xf1405f8439016a 0xbc429a418d923e 0x18453883a915be) (w 0x2cdc2008407027e 0x10e417b843b031a 0x252406f83c5017e 0x37c48f887e81bf)) (q (w 0xdb205fc0bf0206 0x1c443040df9166 0x11bc22f884310f2 0x117c43f80b50896) (w 0x1fc05f4071923e 0xc34581407180e2 0x71c3dd40b580e2 0x21f428c88c70ac6))))))) (q (q (q (q (q (q (w 0xc24357865d103a 0x1cac4a784a10c2e 0x165439882830e46 0xdcc24d887b10f2) (w 0x7ec02282550b0e 0x1af449e897d0372 0x2d41108b1f0436 0xf141e784ff086a)) (q (w 0xb3c2378071066e 0x254c1138808816b 0x2af403d858d0e56 0x170414889d90622) (w 0xdb405a807106be 0x2fe19282fe816b 0x247c43f80b51701 0x10ec5a789d0816b))) (q (q (w 0x63605a8071078a 0x76414382cf175d 0xd7c21c81010ad6 0xf1410d843b054a) (w 0x2d65c080b5031a 0x2d4080c45f0205 0x20c406b8808816b 0x22b45ea40d790fe)) (q (w 0x2da41b480d71776 0x247c1e28abd01be 0x1fc05a40d7816a 0x404038830d01ae) (w 0x2d6496879880e3 0x1e42038c94900e1 0x25dc42440cf819e 0x37e0da8b8081af)))) (q (q (q (w 0x1eaa080c07110a5 0xfac18a8afd03f6 0x1b6c24c854d0896 0x11bc43080df0e52) (w 0x1ca081c87f0b16 0x864036418d8bc6 0xfb418e826080db 0x20cc416881507d6)) (q (w 0x1b6c46f41b98ef6 0x14a40fac58b0e52 0x112c23780df1166 0xc744aa41f980e2) (w 0x24a400a8879103a 0x6e433d872b1222 0x162c39486db0f6a 0x37c27388b30a52))) (q (q (w 0x1c4225846f03ce 0x11bc430842d0b8a 0x22cc41841b983f2 0x4ac31f41f981be) (w 0x1b542da8a2b05ba 0xc7414987d9038a 0x254c0f388791012 0x1ed439a85590e56)) (q (w 0xfb404e8015047a 0x22cc2c587290db6 0x7d443082d300e2 0x112c459846f0a52) (w 0x37c0dc806d00e2 0x634080810303f2 0x7f43d5406d81be 0x1c404284990a9a))))) (q (q (q (q (w 0x4042f08a928203 0x37c0368071010a 0x1c6008863e80db 0x72036c06d06d9) (w 0xa54460401d8426 0x230414a82e68203 0x2aea081cbd900de 0x150c470418d863a)) (q (w 0x7d632b816a8373 0x1b6036807f01bd 0x22c206fc3051095 0x1ec28141f9860a) (w 0x9861518616843f 0x540088abf0f01 0x231405688be84db 0x2c445f427f8c46))) (q (q (w 0x441f787808503 0x2ab40374295802a 0x296449485630ac2 0xb7635b865a85b7) (w 0xbde0c182bb047d 0x29ba0e0c1d50381 0x26042ff827f015a 0xa4c13b41d58c36)) (q (w 0xb5e29182d684ff 0x24444a9862b07a5 0x92e1258a8485fb 0x17e2188c4bd1591) (w 0x150c451433589a2 0xd962f2806c86bb 0xd94036845f0361 0x6e42a88b288363)))) (q (q (q (w 0x6e6036845f09da 0x6e21b6c5510bad 0x2d5c4d041b18362 0x5e451c82ea8373) (w 0x1fcc1a443a58426 0x1b422f87ec8693 0x176c0a08bbc87bb 0xd821f7c06d08be)) (q (w 0x117c1ee85bd15fe 0x2cd21b0c3ef00da 0x176c27683a911de 0x6c4030806d08be) (w 0x238c03043a987de 0x117c1b083a91652 0xd941f781b100da 0xd8616685da8363))) (q (q (w 0x1b60d880e500d9 0x3962c9890b12b1 0x9020d8ca9d0fe9 0xf5a1b2c12d0256) (w 0x78c02243a98d82 0x86c11a8039012e 0xf762f785b88073 0xfbe1d183af0929)) (q (w 0x11fa016c06d0059 0xbfa203c47b00da 0x217217fc5830b0a 0x2d441eb443787ae) (w 0x117e2d5889288b3 0x21b2237c4d10b41 0x66c32c4471913e 0x128c2b1826f038e)))))) (q (q (q (q (q (w 0x2a644e087fa8337 0x141405241c78bde 0x11ce1e183da814b 0x11d626b85ed1411) (w 0x51c23dc2ef1459 0x11cc53380bd817a 0xf0c2d1886704be 0xf0c533447f880a)) (q (w 0x28f45214495880a 0x5c412481a8896f 0x26401f82f5042e 0x11f402f83df0046) (w 0x16642f785e108ea 0x125405e80bb08fe 0x101426d82f1096e 0x112124c47b0786))) (q (q (w 0xc3c4d3847b96de 0x166410c83f5012e 0x125405e824908fe 0x1ce441d42499632) (w 0x21c225cc725096f 0x2c6225dc5a90b56 0xa9c48a44bd85de 0xfc38c847d074e)) (q (w 0xa9c5d48612854f 0x902153c03f115a 0x2d24440447d973e 0x27405b844b054e) (w 0xf0c25e83fd07f2 0xa9e2f085ef080a 0xfd4049830f0089 0xf6a153c2a71632)))) (q (q (q (w 0xfec15380b9092a 0x10141e184d10492 0x1252124c47f08ea 0x97c2028473017a) (w 0x92437884050b4a 0xff458783f8817b 0x206a124c2ef0786 0x1b2442f42a7857e)) (q (w 0x28642888b6a87eb 0x12562d6882e88eb 0x290a080c2970201 0x1b43e444bd882e) (w 0x126c19744c18f62 0x4e2197c4d10432 0x6a21fbc3f7028e 0x251a0e9c9fb03a6))) (q (q (w 0xc541ff44ed8812 0x173404e844b1212 0x13da288c2bf0482 0x25fa0ddc03f0376) (w 0x1c120f2cac503ca 0x14a60be821302ce 0x85a1b1c31b06c5 0x11940dc41df83be)) (q (w 0x22042f78a748373 0xa942de85e10bde 0xf7c1c586c6842f 0x147c439452f87b6) (w 0x11c229dc5cd0b56 0x2c24514457184fa 0x168a2b9c71b0ee2 0x2c44061822104d6))))) (q (q (q (q (w 0x21022ccc5ef0842 0x134404285a58b66 0x170c47f85a304d6 0x30c1e789a5102e) (w 0x23fc2b445d18cf6 0x20a440b85d10b86 0x19ec0448221134a 0x24ec34289170cfa)) (q (w 0x17bc2de8291045a 0x11a43a845698b32 0x90c3bc459980c2 0x2a2a2e8c0110026) (w 0x9643d945f3812a 0x21ac036885e8bf3 0xc8230cc5ad0b66 0xfb41f580b1009e))) (q (q (w 0xc8624c8a68809f 0x14f629f853d00c1 0xf941f183c30855 0x21c42bc88728a7f) (w 0x18fe2a480608c57 0x5ba09cc3130271 0xfdc1fc431383c6 0xcc41fc846307fa)) (q (w 0x16ac3f143f78936 0x19662d488708caf 0x196e43985af1115 0xa34143814105bd) (w 0x197656582888283 0x66e54885070335 0x1a1626d859f1101 0x18234dc2c91599)))) (q (q (q (w 0x151c4fb46ad8292 0x1b2610d828c8d6f 0x1b462908bd70ac1 0x5de30d81770909) (w 0x18207ec0fd1475 0x18229bc5370a72 0x11ac0304147828e 0x25cc1d7840688d7)) (q (w 0x14e62f085db0bb2 0x8d2234c46908d5 0x1e9a048c09104b2 0x1dec029446b8082) (w 0x182c41a46d58f42 0x5242eb460b940e 0x2a2443b46e98bb2 0x11a457246f18976))) (q (q (w 0x1b430546f395e2 0x27344c1850b0deb 0x17b44e689610bda 0xae441745ed9306) (w 0x1bcc1ae8b088e0b 0x1bd45a1435d91c6 0x1bd62d9886e8de7 0xd1a06cc0d904a5)) (q (w 0x5141ff43478bda 0x3ee07d895d0512 0x1eba0a2c9871081 0x11ac0ab428988ee) (w 0x4ec248446b8922 0x175a235c46b0277 0x23ec403447788ca 0x16bc3f78519042e))))))))) (q (q (q (q (q (q (q (q (w 0x7fc4c986088923 0x17641d789730aa6 0xd8610e82cd06c2 0x14e442082b106c5) (w 0xd8e20d83f510be 0x6d220dc8fb0fdd 0x154e167853988d2 0x298213cc42704f1)) (q (w 0x128c11382ad00f6 0x19c4383894f12a6 0x161417f8315095e 0x414478838b051e) (w 0x16f421a829113b2 0x145c4b9806103fe 0x1e242ed85d9075e 0x1bc42f088830f7a))) (q (q (w 0x182c10b880d0bda 0x102c42f42ff89fe 0x2b641d183ef033a 0xb44167815700c2) (w 0x85c40385e10562 0xa4414544278fae 0x1c6442f81ff1176 0x1764514844b08d2)) (q (w 0x10d43eb84270bb6 0x85c40383dd04f2 0x17b42f083611036 0x196c4288491036a) (w 0x17841b0881b10de 0x182c37885af0bda 0x219c23f8362884f 0x206c43785e10bda)))) (q (q (q (w 0x196c43785190836 0x17b42f083611036 0x85c2d788070de2 0x106a1b1c4270c16) (w 0x109c1b1834710ce 0x21bc403881b0a32 0xd8432d82170b5e 0x1bc42f6860b0bc2)) (q (w 0x13fc48687f486c7 0xd1c1ee829110ce 0x203437885e10b7a 0x182c0da860b042e) (w 0x106e1b1887a836b 0xe8c205819d10c9 0x55c0308ad907de 0x1f7415882d1059e))) (q (q (w 0xf7413c843505fe 0x196c29487f50836 0x6d442b8217101a 0x182c2f083611042) (w 0xd8c37888830bda 0x257c1b6839a82af 0x55c2a9819d8bb6 0x6d630586f10bc2)) (q (w 0x14e217fc26908dd 0x55c0ce81b513c2 0x55e30586f10bc2 0x2d0c5d1848704f9) (w 0x2f520abc15700da 0x2b0a020c041086a 0x76c0b8419d84be 0x1ac40118a6d1206))))) (q (q (q (q (w 0x204a0b8c4d104be 0xcc444c41b5857e 0x2d5213ec3cb0826 0x151c1944331812a) (w 0x11a2194c7df00c2 0x17a42ed85d90a9a 0xb44167859886c7 0x1662168c5e906c6)) (q (w 0x1f4a16ac71b05aa 0x2dec1f68971014e 0x6d43fe436d8aea 0xe8e2288ab4836b) (w 0x17e21f7c0211135 0x87434d441b8432 0x11be03687da884f 0xfda23fc70102ad))) (q (q (w 0x86404843f78796 0xdb61f3836c8123 0x66a1b0c06d06c1 0x12d4075419b806a) (w 0x121e2068a0281d7 0xf041cf846313a9 0x128c0b185fa873f 0x1c6c23485da8923)) (q (w 0x13a294c5e505aa 0x2940bb86390af6 0x2a7436b84a50a0e 0x13b2027ca4b02ce) (w 0x268a0bbc467016e 0xf2c22384870316 0x14e61da8344888f 0x154e0c78ae904a9)))) (q (q (q (w 0x121418380a90f6d 0xc041378bbb1056 0x12844558aa10546 0x253c391867b0ab2) (w 0x1cac39887290e6a 0x22b4084858d0c2e 0x145c29289b509fe 0x11d45b089590932)) (q (w 0x1e843bd89f1106e 0x17145a1823d0eb6 0x61a2bac8310e4a 0x2a8426a826f153a) (w 0x1cd44a7867b0ab2 0xafc2c6872b0e52 0x2a424845998a3e 0x198433286d509aa))) (q (q (w 0xafc3ad877b0b32 0x253c39a85590a4a 0xb140f0858d0e56 0x15d43ff823d106e) (w 0x2d0c13382bf0b9a 0x16f20f0c8310b8a 0x184c29a81230906 0x253c2508301157a)) (q (w 0x22b407e858d0e56 0xa141e284ff0a1e 0x17145a187251062 0xfbc3f440fd8b5a) (w 0x1b343e8804f1052 0xc8c5ef8a2b0112 0x1b741a4809d0a0a 0x120c0f0882d102a)))))) (q (q (q (q (q (w 0x1c94225848908b6 0x1d6c3d0877b0b56 0x1d0c39889351222 0x253c54887290db6) (w 0x163439589530fe6 0x13e2d685f1106e 0xc8c5ef864905f9 0x1dec2d583490a0a)) (q (w 0x2a44488875b0f42 0x1cac4a987f3129e 0x1ffc2f888370b1a 0x16b41ee883917aa) (w 0xfbe28f85108647 0x12262d683231055 0x17145a1807f0e49 0x143e04586b280ff))) (q (q (w 0xc8a0b2c99b02c9 0x16fc1e6804f0dde 0x1b04148861709fe 0xf54508892105fa) (w 0x244428787a10ef6 0x1b45a189531076 0x1d3a191c58f0e56 0xc8c5ef8169153e)) (q (w 0x1d6c3d0882f02ca 0x24444a9850f129e 0x2052288c58f0e56 0x20ec36e80ad0a52) (w 0x8a42d5842f0752 0x1e843bd85110a1e 0x162c39589531222 0x158c3548af2885f)))) (q (q (q (w 0x141c10886ed0ace 0x2f82108cbdf0892 0x16ac1088109115a 0x179441b883b0e4a) (w 0x1d6c3d0892513e2 0x10bc3ff42119052 0xc0418283d10422 0x10be2c587310e46)) (q (w 0x2f7c2d5897f1075 0x144625084ff039e 0x253c21789d3094a 0x1d6c3d0858b0e56) (w 0xcee19d85b8885f 0x179441d804f00fd 0x13fc53c404f8676 0x1bbc1788bd50422))) (q (q (w 0x1c941e4845b1712 0x1ffc49285e51076 0x13e217882d009e 0x274c395894f0a21) (w 0x1e8402786d70b16 0x23644cd404f8eb6 0x116c03f883a8677 0x54c030407f80da)) (q (w 0x179423281b90ee2 0x1fe03f87251076 0x17942b9809f1029 0x16ac218883b00f2) (w 0x45c0e683a917be 0x1fc3e88b3d1366 0x254c39182110ffe 0x162c39587311222))))) (q (q (q (q (w 0xc0418283d11052 0xcec217804f105a 0x1d6c3d0877b079e 0x48c456404f8b12) (w 0x1fe52885bd0b72 0x2b40a884910ca1 0x266446a824105d2 0x1cd44a7867b0ab2)) (q (w 0x1dec2c6872b0e52 0x15a4415409f8eb6 0x2d7413c87d1068e 0x8bc3f4809f1072) (w 0xa4441b89250ffe 0x27e29488150b7a 0x11941588117905a 0x22b408485d70bb2))) (q (q (w 0x54e039897f09fe 0x27c2ea88bd1059 0xac416c8a4d02a6 0x15a417f87d0813f) (w 0x12f43f4882b010a 0x20ec23a8725045e 0x4843ff809f06c6 0x16f449282910246)) (q (w 0x20dc28684ff0bde 0x27e45681090a16 0x16ac07e83491055 0x254c3ad87a10ef6) (w 0x54a090c58d0e56 0x1edc1ba89c30a2e 0x20cc41686d11332 0x48441d8a931342)))) (q (q (q (w 0x1dec49287ff02d2 0x185c45681090f42 0x19ec39882830e46 0x1cac4a784a10e52) (w 0x205428588370b1a 0x48627f809f1072 0x4d401d83070f6d 0x78445582a31056)) (q (w 0x1dec41d847501fa 0x1c8c30b88150f42 0x1ca433d87430e62 0x253c25087350ab2) (w 0x54e41b858d0e56 0x1e843bd804f160d 0x1cac4a784a11222 0x179430b89250ffe))) (q (q (w 0x13fc456810902a6 0x27c41c850b0b1a 0x20ac03f81168373 0x179409082b10372) (w 0x13fc04f883902a6 0x1fe45681090a16 0x86430b83b1131d 0x13c19187ff134e)) (q (w 0x143427f80fd1056 0x1fc294883b0e4a 0x1cfc5bc88d2813f 0x20ac04282910ffe) (w 0xfcc2de89250fa2 0x27c41c85ef0bce 0x1fc294883b0e4a 0x122204fc5b900ff))))))) (q (q (q (q (q (q (w 0x20a208bc221077e 0xc04182838d0776 0xda4415804f1242 0x170408b87ff17aa) (w 0xf7441c809f01fa 0x25fa027c72500fe 0x1bcc027883b00fe 0x1fe26c8214809f)) (q (w 0xd8a04fc04f1061 0xf243e7411785aa 0xe1c1cf41218656 0x5c6197817082a7) (w 0xc620dcc5ef0e7d 0x1c4c00d41cd8a5a 0x6e1bf83770922 0x260405281690951))) (q (q (w 0x4fe09f810483c3 0xfe405b849b0271 0x175a05bc3cb07fa 0x4e62f5859d08d2) (w 0x2a3a108c1670455 0x119c375421584b2 0x277c17783588457 0x8be01083bd0846)) (q (w 0x27a16ac39b0bb5 0x136c3b242ff8b5a 0x22442843198842 0xb440ab43238fae) (w 0x16cc2e187d6865f 0xcbc04f842500da 0x128219dc6e70d26 0xc6c337833f0aba)))) (q (q (q (w 0x206440b833f860a 0x253c35f82830676 0x105c21086df0dc6 0x1c1c26f85a48677) (w 0x24dc19d836d0896 0x1b42f484250842 0x2cca1a3c32f013e 0x1ec442088510a2e)) (q (w 0x253c4b585b30bae 0xcec1b6844b068e 0xcbc04f89370bd2 0x1b42128421082e) (w 0xcbc04f806d0dea 0x45c0ab433b8bda 0x102c30c85e90676 0x55a08bc32f013e))) (q (q (w 0x45e08b832f96ba 0x55c2d982d1009d 0x2b64374879285a3 0x175c16784688677) (w 0x17a419d43478bb2 0xd3406080e68677 0x22b40aa8123092e 0x11943b285bd12fe)) (q (w 0xcec374826b0bae 0x17a408b85a30632 0x17b427040c182ae 0x30408b8765065e) (w 0x1774526846a82ab 0x16cc30687d684d7 0x206a18cc61900da 0x27c036831905a2))))) (q (q (q (q (w 0x9e4135844b08ca 0xcbc1a3815509ae 0x17a408b87650676 0x24940ab40c18182) (w 0x55a060c0c10bd2 0x55a0aac4690a9a 0x81409d80610a96 0x30408b85e90bb6)) (q (w 0xdba060c0c102aa 0x54c58c41178a46 0x102c52880db092e 0x13fc1ee413b8bde) (w 0x1a1c50f81c682a7 0x21740a98a0f0e06 0x213440987fb02ce 0x102c2f78a9b0182))) (q (q (w 0x54c23f82fe82a7 0x102c2f785a30276 0x102c2f7874c8277 0x102c239413b8276) (w 0x2c8c1cf415385de 0x2c6452887cb092e 0x1e8c233813b0816 0x54e2f783c302a6)) (q (w 0x15440aac46905a9 0x71e2f283470a9e 0x240a135c4d312c5 0x17dc444427989a6) (w 0x244422c84a485a3 0x146c43842d5929e 0xb24030431990e6 0x212197c2870596)))) (q (q (q (w 0x1c04027433b903e 0xd260ab80c10e76 0x1c04210833b096d 0x6e62f781b902ae) (w 0x13f428b8549168d 0xcee180884d037a 0x70c08581b704fd 0x193c33c82af09e6)) (q (w 0x39c46280050246 0xb9404e80ad0296 0x21ac271817502f2 0x109409d882708ea) (w 0x1540cf87e30bce 0x24d433d86950d42 0x1c9c341867d12a6 0xa44409821302ce))) (q (q (w 0x1c042de8925013e 0x943b7878f0bde 0x139c0dc884d0ff6 0x224a002c55b02ae) (w 0x1644080050bda 0xf6c04988ad13ad 0x8aa012c3c707be 0x644030840d0796)) (q (w 0x7202ac0b904aa 0x59c4f6861b0c2a 0x39e1e286f0803b 0x1bca085c4ef0e55) (w 0x241c2b3413b924a 0x1afc53141758b16 0x102409041798e62 0xcec27f82848243)))))) (q (q (q (q (q (w 0x28ec5c4806110d6 0x55c1788b831722 0x22045b183c5082e 0x12da0dbc8810692) (w 0x21444081570e02 0x17bc2d041b9836e 0x6e426888810457 0x11fc41d41b9800a)) (q (w 0x204c3f188d30526 0x2d4c0dc826504d2 0x6dc42e8881000a 0x131a002c0050d0a) (w 0x1f020dbc4991552 0x25dc3d284cb02ea 0x1ea40bf806900d6 0x252c0688791012a))) (q (q (w 0x1cac399894f1222 0x66405a80670b22 0x6e603d8a1500ca 0x9fe2c689430879) (w 0x14cc2658a31098d 0xb9624c806500d6 0xc9457e85ad0f91 0x9fa19dc21b0f42)) (q (w 0xd8e11c834d8522 0x1afc17284e50676 0x57c0dc85910e62 0x2d40d18a1502e6) (w 0x16240cc806900ca 0x6e62c68731126a 0x1ed2172c5ad0009 0xdb6492833b8bde)))) (q (q (q (w 0x1ed21b7c1b90f8a 0x254c39387a10e02 0xdbc3cc80b50cd6 0x6e60dc87c50332) (w 0xdbe3e288fd14a9 0x24d40d181730641 0x1a4032858d0e62 0xc862f687c50372)) (q (w 0x24d452c83810345 0x1942c687310e46 0x1f040dc849900d2 0x2abc2b341b98642) (w 0x19b43528721087a 0x1a403580b5126a 0xdb419087c10332 0x28520dcc1b90f8a))) (q (q (w 0x10f20c4c58d0312 0x16bc26043218522 0x9643ce8bd9057e 0x3443c883210466) (w 0x1ccc39a894b0ab2 0x1da403280670b16 0x12401380470372 0x1ec014804b0056)) (q (w 0x55c3e2432186c6 0x55a190c1b90642 0x1e641b783638372 0x622190c32106db) (w 0xd8c3e2832102be 0xc8618683da8313 0x6240dc821b0de5 0x16ac3e4418986da))))) (q (q (q (q (w 0x5f60be879c8373 0x2d410b85ad0f41 0x2964390866d0332 0x190c2f687c10a3e) (w 0x12c013802b0312 0x1f2402380490052 0x1ed205ac7b50182 0xdba10bc7c90182)) (q (w 0x3443c84363816a 0x8e4119807b04b2 0x9fc39982911296 0x1f1403280670b1a) (w 0x28540af8219016a 0x23f43e2427f8f32 0x9fc0be40b5816a 0x1941b180b50346))) (q (q (w 0xac0c4864300d2 0x124014804b004e 0x27406740b5808e 0xd4418a8abe819f) (w 0x11404e83bb0616 0x108c0108be301d2 0xc140bc417d82da 0x5e63d487a50b16)) (q (w 0x1eb40bc817d16a9 0x5f605a8795088e 0xeec0ba84ff17a9 0x1ac11783590f82) (w 0x1e54211802100d2 0x14a43de4189816a 0x147c28081a38f92 0x1f04321817514b2)))) (q (q (q (w 0x1c8c0c484d909a6 0x162c45887310602 0xac013806b0052 0x1a40258049008e) (w 0x17cc0be807b0f52 0x17cc0bc80b50f2a 0xbcc17c835482fb 0x16ac0d141898042)) (q (w 0xb40ba87b10a02 0x62426c84d30f82 0x5f41e381790846 0x1e542c4806900d6) (w 0x134c4c5402d816a 0x12642638963062a 0x147c3de87b9031e 0x1e54032806b0a36))) (q (q (w 0x1afc52c8517016a 0xd3411a41798e46 0x1ccc4a580d100f6 0x95c03280670b2a) (w 0x1e4410c80b50f2a 0xc9c1e583f882fb 0x5f401687b48313 0xb605a879504ae)) (q (w 0x14ba0bec5b10ed1 0x231c0d1422f83b2 0x1cc414187b502f2 0x63c32181730b1e) (w 0x9c01580b50f2a 0x11c02480290096 0x1e842bf87b482f3 0x1cd42ac843d0526)))))))) (q (q (q (q (q (q (q (w 0x68e01687990b1e 0x5e60d181790f81 0x93412a825d019d 0x2d43ca806500ce) (w 0xac43d0821d02f2 0x156421e82eb0526 0x163c39987351296 0x1a4033802d0f32)) (q (w 0x33e4ec8ac4805b 0x5e62c9894317b1 0x17942b28517068d 0x1cc43d087c90e46) (w 0x5e42c682b3057e 0xb43ce806900d6 0x552035c7c10f6a 0x17ac09c859d0a82))) (q (q (w 0x1e84039817c8273 0xac01380290272 0x17c40258049008e 0xafc0bc402780d6) (w 0xb43ce80270f92 0x25c15040278f6a 0xae28c89c28053 0xb601382170f89)) (q (w 0x1eb405e89ff0f51 0x1a8c322868d0142 0x1e443ce82bf05d6 0x994134825f0f32) (w 0x1f14034806500ce 0xb405a8795004e 0x134411587b4805b 0x1e5401387c5005a)))) (q (q (q (w 0x3040dc402d816a 0x1f1401680850f62 0x85a016c7b5004e 0x11e01387c50b56) (w 0xb40ab833b114d 0x9c3e280470f62 0x1c007872c804f 0x291400f402d804e)) (q (w 0xb1a003c027000e 0xcbc0a0404788f2 0x1be2024c05b00ba 0x63c55382570936) (w 0x7dc498404b8432 0x1dd2032c4cb1186 0x544b74067946a 0x1e12034c78d0026))) (q (q (w 0x16b43bd406b8182 0x2d62f78784810b 0x1a205ec58b0f19 0x16cc3bd40c1816a) (w 0x55600882428283 0x26ec12d892f0329 0x1a4c009815482f3 0x1dfc274877c82fb)) (q (w 0x5e4497840f02be 0x5f43bc825b12ae 0x1c3c06084290f02 0x1ddc25a8707129e) (w 0x28743bf417980d2 0x3040078015125e 0x5f6214878100d2 0x1df20cac25f0ba1))))) (q (q (q (q (w 0x1e040ca86fb02fa 0x240403480c10852 0x12d438786930e1a 0x1c3c339817900ce) (w 0x19e009800f096a 0x1dd2034c4d10b4d 0x1de43bb80690422 0x4413e84131376)) (q (w 0x1e1c05a8013001e 0x19043bf406980ce 0x5c43bb8a090ef2 0x3c008833509a2) (w 0x19c3c380b50026 0x1e12034c0690ee6 0x2834202895b02a6 0x3060338787016a))) (q (q (w 0x1e143c5840b15a9 0xd043618673132e 0x1dd4060877f060a 0x2d4506877d00d2) (w 0x1e1c009800f002a 0x1b6c527406980ce 0x5418283410d76 0x1a43c0877f001e)) (q (w 0x3062f6878a816b 0x6740a9c9970ee9 0x23343bc8785082e 0x19c3c38013001e) (w 0x1b8c49a80c1016a 0x1a43c0801107e2 0x243c0a94171802a 0x1e1c009800f082e)))) (q (q (q (w 0x30606080b500ce 0x19cc0608a330875 0x12f418083410d86 0x1e0c3c28b63078a) (w 0x30c0b8844b089e 0x1a43c0800f002a 0x1a6035878f016a 0x207c060c5ab0f05)) (q (w 0x1dcc05a841f0bde 0x1e14035878f00d2 0x133c2cf878480d3 0x19c3c380690efa) (w 0x1a4136878c80d3 0x2da05ac3e700d7 0x2de269832b0822 0x1d620a9c3cb1151))) (q (q (w 0x11940a9877d060a 0x19c3c3800f002a 0x1e043bf80690f1a 0x1b142e84171816a) (w 0x5c43c241798b22 0x3c00a8a1c82e3 0x1ca433d815482fb 0x11b406041558026)) (q (w 0x14f412583cb0802 0x1844cb83330f16 0x4c00782c90596 0x3320cac0670f0e) (w 0x65420d8773043e 0x252c0b8878f0022 0x24d40d0815f0e66 0x1de400780130e62)))))) (q (q (q (q (q (w 0x5c43c7808502aa 0x3c0088a5e82ab 0x55451b8776832b 0x1e342c68731126a) (w 0x1a43c6826d00d2 0x2f603480bc82ab 0x1df20cec2bf0489 0x1b6c14a80b702fa)) (q (w 0x1e1c39887290d7e 0x5543ba877f00ce 0x440ce40b7817a 0x163c394867b0026) (w 0x1a43c681710f1e 0x118c29e8440817b 0xcac0a984c5036e 0x2a9c05d817d0efa))) (q (q (w 0x2f43bc818f152a 0x252c14a81950eee 0x1ca439986bf0db6 0x1dcc2c787850e62) (w 0x5c40aa8775016e 0x1e3403387870efe 0x16a43c440b780d2 0x134c0c784c30932)) (q (w 0x1e1c19280670f0e 0x34c1f240bd80ce 0x1e142258419091e 0xd0c1f883010766) (w 0x1ca435f86db0682 0x2e43c0858b0e62 0x1e340078011002a 0x1aa069c0b700d2)))) (q (q (q (w 0x252c066807b14a2 0x1dcc2ca87850e66 0x2dc007801101a6 0x1a43c680bd0efa) (w 0x55652880b681a7 0x1e044738abd0f05 0x334180807b02aa 0x4400a87850682)) (q (w 0x1cc435f80b7001e 0x1ccc4a587290db6 0x1e3405e877d0b1a 0x87404240bd80d2) (w 0x2f43b9825d14b6 0x216033878701a6 0x6843bb815f0661 0x16343988935146e))) (q (q (w 0x1a43c68013001e 0x302009c775016e 0x19e03387870242 0x1cc435f83e10681) (w 0x1df400c859500f6 0x100c009877300ce 0x2d43c083c70f0a 0x4400a80850eea)) (q (w 0x2dc034878d001e 0x2dc2378140801f 0x3c3c7806d0f06 0x1e340bc806b0f0a) (w 0x16cc41d400f80d2 0x4e49284ba8023 0xca200ac6b70c7d 0xbea00cc4d30932))))) (q (q (q (q (w 0x9c34c40678796 0x1ae013898080d3 0x186a042c0271181 0x9c01b40b5804e) (w 0x2de013861e806f 0x14a05ec0270c01 0x1872029c00f004e 0xb8a060c00f004e)) (q (w 0x188a069c00f004e 0x189a090c027001e 0x22820a0c00f004e 0x23120aac00f004e) (w 0x3c2ff4171801e 0x5f601386a682f3 0x656013800f160d 0x1eda0cec027053d))) (q (q (w 0x3ca0d0c027001e 0x1812079c00f004e 0x25520d1c027001e 0x7720dbc027001e) (w 0x2f7a0dcc027001e 0x3c15641dd804e 0x9c5994211804e 0x3c013806e842f)) (q (w 0x87e01388a480df 0x3aa115c0270a11 0x9c03840eb804e 0x91600782da80e3) (w 0x936013800f05f9 0x96e013800f0749 0x18e007802700c5 0x752081c00f0205)))) (q (q (q (w 0x6320eac00f004e 0x9c242418d804e 0x3c123425f801e 0x9c0524247804e) (w 0x4060138100814b 0x45a0cdc0270335 0x78208bc00f004e 0x3c00d41e1804e)) (q (w 0x6e013801c801f 0x85a00ec7bb0949 0x5c403540278ec6 0x9960cb894c842f) (w 0x2102134c5ab0009 0x12ba136c86f12e2 0xe6a13ec9ab02fa 0x2ac4514854d0a96))) (q (q (w 0x225449c888884ff 0x18416587d4852b 0x48452e429f843a 0x2fe24d80be8543) (w 0x612156c2190429 0x101a163c1410cc6 0x21b216dc05f00b6 0x14940aa42e38692)) (q (w 0xbee12e872e85f3 0x6b60d681db035d 0x11c20d7cb0510f9 0xdc454141db80da) (w 0x25da17ec3c50d12 0x85a193c9e50aba 0x4fa10bc0830116 0x7ec0c94329823a))))))) (w 0x7ee17a85868327 0xde1db80370da5 0x331821e 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18791727109),(2,17047691390),(3,2804229382568962916361),(7,59157298673058875914757690298671972356),(8,139650460008539),(9,140752119570559),(10,72241988732144509844242590),(12,1058472919515340958),(13,59156649685468858364303382586671169540),(14,881501563356358177856818610215),(15,145140367032329),(17,13423018121),(18,1058464673983586457),(19,539776013341577529591786545225),(20,7859231812540737814685),(21,4464621031976413749328),(22,23576857594774246886965257),(27,24483625881584896529629188),(28,71636714043979869497786549),(29,1657386792527847503),(30,130300248760393),(32,131957100290205),(34,13691617436),(35,77077544369090394806665369),(36,9371792768990681841823),(37,1044962119425368233),(39,15101018170),(41,222656339492894),(42,571996308160226807578705150105),(43,188023938146383),(44,1540300897387798553),(48,13825851550),(49,4649007398022665322526),(50,77380661380308376802107567),(51,124259243876533),(52,31132717731821227151081476),(53,1747438439814627332),(54,2089179),(55,34155032438489284604035076),(56,23576045938027306682605586),(57,17181843691),(60,1878015339741216787),(63,77380661380295731948413097),(66,1769956437951479812),(67,1261054626854281224),(70,10182836931263069331474),(71,10182981046451145187346),(72,846777347407585433),(77,116558635663509),(79,1523770),(80,1396185709312139289),(82,1747458785141817348),(88,10256632915856673923090),(89,10256777031044749778962),(90,1783467236833591300),(91,1823999633479925764),(94,1805985234970443780),(95,1040446976201138372),(96,220457316237342),(103,140202833707195),(105,224855362748446),(107,13135162754350449524821),(108,65591236305604590248927385),(111,1117002666804420677),(114,572023680512278583),(115,139653681946835),(117,59485244978699422901577367967076859908),(118,68010047270111171422224520),(121,27505866567068587129004036),(122,122106156644342787438133278),(125,534855084039845997809774092445),(126,117110471647353),(128,1769956439092584452),(129,65304815943805186527097967171147628548),(133,207263646523421),(135,175926021586973),(139,1765473183786131486),(140,17181483195),(143,594279229125663114352330514581),(144,213860246470686),(156,140203907621051),(157,17181393077),(158,8855491114250145751124),(159,119857237680279),(160,217708537167902),(162,107602441626900188975808597),(163,122609372348567),(168,1297054836638056472),(169,1040455223880638665),(170,215509513912350),(171,2040042),(172,9445881502952087322776),(174,1342130966160039973),(178,195721190613069),(181,10773132750418941878306),(184,213857293451268),(186,544997684567212080),(187,8523409190180961378457),(188,218255339962372),(190,255041944849009797557095907332),(191,1531283802394238996),(194,10846928735012546469922),(195,10847144907794660253730),(196,999917878962151625),(198,846782120179434922793580683268),(201,100067035119783),(202,12544200348022088310821),(205,911231467481445165681302798340),(206,22971841336692315527544836),(208,500954801041260631199203132893817993412636),(209,3505286745255513014302),(211,614090803816416128958354473145),(214,8560118007651766681736),(215,1080987063992279108),(216,8633832897761170505781),(218,1144014372990345268),(219,93695551441268997701951492),(220,13134568215973757943826),(221,1071985919098577069),(224,128654538793125),(226,66524480446484),(227,140203236532411),(229,1657386792661942317),(230,1612358492499861577),(232,175929175818285),(233,72542338389438828110987400),(234,56830784582206824040038046447016574980),(237,2089184),(238,3431499763460834820100),(239,131957301584046),(240,960749069052707266935260413956),(242,17114603693),(244,1914091971288031279),(245,1333126515751460872),(246,175925887361063),(249,914333540170301595),(250,14499375053308271304738),(252,66526158331924),(253,14094475442),(259,130305752391836),(261,1736709),(263,162730741145638),(264,382843905034723349),(266,7859159752747676745881),(267,25692477810625045602672644),(271,93696436957047078875750404),(277,33853944816841030470172676),(278,17181794491),(279,8744729585569922113691),(283,828762948898160661),(285,16175169761),(290,7464768567526741948844504399462428),(291,38085258972482823352860702),(292,7969961830873621250200),(293,8781690619464139595927),(294,15384998935372755279893),(301,53171411936819234062960055222343532568),(303,25692219515670119061798916),(304,1441218408460304429),(306,594281345040851216748778954888),(307,16175161569),(308,17047691355),(309,8781690634857973473449),(310,103371644061219377069637719),(311,195720317820963),(312,74960116246199239473037460),(316,69822882502625414641688712),(317,1144036913717919918),(318,7261375016048990631702390764617732),(319,9408897947214261444795),(320,846835010425752607643494711314),(321,3481959),(322,15839617243),(324,1153061708514386127),(330,9372063008604333916198),(332,1387141124380139545),(335,8634004070835928023194),(336,2988723862498156331038),(337,175926021562405),(339,981884782848458815),(342,959370087005331609),(354,14093884491595489140783),(355,23576045938032805247467550),(360,9371999958209550753903),(362,15385413320422663561284),(363,1612350795918270511),(364,139650796044470),(365,123160269340847),(366,2679077),(369,16711893082),(370,17047691323),(379,170431214968879),(380,14462819373070820950046),(381,65289410674559257953902740),(382,1058466323251036347),(383,1523839),(388,1459212463857270853),(392,77077839584549566758142111),(393,15906177189),(396,8855491117548680634458),(399,1468220762757857351),(400,118761551708361),(401,8043735262827290992661),(403,107606499518782136507768902),(404,119859452272791),(406,140203236450487),(407,7600905337914900496554),(408,6490571643031756479145388080988164),(415,886472674627851054566368518217),(419,1153061708313141435),(421,1720444883556876335),(423,70126220946838673564442820),(427,1860034479021023257),(429,131404995747998),(430,1153061708514468023),(431,15839223989),(432,77380661375806427918459063),(434,170427993563167),(450,846779546430988442),(458,1477241706377764937),(462,1333099027826548774),(464,1441214007326769199),(465,1540281106178695199),(475,1513254010252525640),(479,112712626946228),(480,1080978823360118984),(492,1540282755446349903),(503,7748648056709221968883638703284279),(506,8043744286523381202967),(507,1044962122244227287),(509,118211795656857),(525,968378385771700377),(531,1058448729051619482),(538,131957302050973),(539,12544930000984536023060),(545,1531273906789916740),(559,139654083772507),(564,140202833862830),(570,139650460467263),(571,1153061708313141463),(572,140202699579566),(573,61662153604879651886669980),(574,93700384916085215393669142),(579,8302034750498168823961),(586,119859250716762),(595,140753395081397),(598,11437481281888174194743),(601,572023680713678886),(604,17047437498),(605,15705260159),(612,8597038522895112151190),(618,1441214010615504958),(625,170428262178838),(629,124259244089522),(630,8523409194030191943830),(632,1396172513494884393),(633,1297054836503805975),(635,1071985919098437788),(636,71939794188730202393526444),(638,130857655902378),(641,102816485245076),(647,1531393203801333789),(649,16175177884),(660,140203504967863),(661,1441184320042999840),(663,8744729585569922121883),(667,132507192090782),(668,12101573061447455899656),(669,115461271192207011437330494),(671,74961665916828715658182804),(681,8523301090044801261718),(682,107603253436816251594113076),(684,3547457),(693,1080994218401947820),(694,1148544913539522743),(695,8523251547150365376681),(696,136904231780539),(700,66528037658660),(701,3187015),(702,71939757254703061325463722),(703,16175079611),(715,12550840429),(717,59379332751380),(718,1153061708514156719),(730,7010587002960048496790),(733,17181802557),(737,1396163717200535577),(761,1013427028241064089),(766,2367765),(769,9445881514501926084833),(771,102266125508775),(773,15705260218),(775,27985281060),(776,207264250781718),(778,3252489),(779,8121057316),(784,1860000941231734803),(786,12618036865012607672345),(788,15975263202939601338387),(789,8855491117548277809188),(790,3187039),(791,1751969531393949754),(792,3514711),(793,3416379),(794,3219733),(795,3252501),(796,3186967),(798,3252503),(803,128657088274516),(804,1933373),(805,3186971),(811,139648178020376),(812,128657491222618),(814,70729097265501269090730138),(815,3186983),(817,3252519),(819,3350823),(820,93701122929993591508942910),(823,1612349146651091017),(826,3186987),(829,3383607),(831,13135225826743652696132),(832,3449141),(835,3547445),(836,15772123292),(838,3449143),(841,3547447),(843,3416411),(846,1071985919098699949),(847,94908941818863002369474586),(853,1657386792662171689),(854,122609372487854),(858,3252551),(862,104466155479210),(863,3481929),(867,112161730027669),(868,846779546430947482),(870,186923151433801),(872,13578415989046484197455),(875,66526158331940),(877,3383639),(878,66526762426390),(880,3449175),(882,15772328114),(888,17047568602),(889,1917114),(891,10920801280799883427865),(894,3449189),(895,1148544913472184495),(896,136904970084539),(898,981886981871714367),(900,3449191),(901,495452590168531014),(904,1860056470931497033),(906,3187055),(910,140201558532283),(913,3481969),(914,14631256191),(915,169328750534697),(923,17181548741),(926,981897980142665818),(928,1441214007326769193),(929,3383679),(930,1657386792661942313),(937,9372026982009962094644),(938,1058472920119468213),(939,1603332600339136533),(971,65289410679062857111486612),(973,855784546662473897),(975,4058770141606545367113),(991,102266661724212),(993,128654940790836),(995,1765429197884588056),(997,88521290481813),(998,1053958868621434964),(1002,8633932013241554550938),(1010,127007687401655),(1017,169330495365149),(1090,1080992568865448047),(1100,7969961829224420925593),(1102,130857723322565),(1110,15906726044),(1111,1531270607113986073),(1112,66526158290964),(1114,66524614680614),(1115,188029843783767),(1116,66526762426438),(1119,188022327468054),(1124,1261037034668236822),(1125,227056533954630),(1127,1531274456545533971),(1128,15772303538),(1130,1396163717401862169),(1131,129208120131762),(1133,130307900022971),(1134,3481957),(1138,23892369444),(1139,1540300897656692806),(1141,1148544913472209071),(1144,17181548747),(1145,414377898989232148),(1146,1540287703517159503),(1147,1612476689999913039),(1148,1612350796187099206),(1154,20671004677),(1156,66527836299334),(1160,3416405),(1161,2793781),(1164,229251731496980),(1165,66524010586132),(1166,170431751839791),(1168,66526628192324),(1170,17181794485),(1171,8744810636617776013466),(1172,22817710085),(1173,122060287959190),(1177,118761551708365),(1178,3481897),(1180,66527836299302),(1182,104466155479194),(1184,66524614721568),(1186,3449209),(1189,3514649),(1191,3416421),(1192,105015844110507),(1193,3416373),(1196,1720444884026638391),(1198,1004406083547447455),(1199,1153061707843354831),(1202,1612358493171146790),(1203,1612358493171146822),(1204,13208440776058034905161),(1205,2916357),(1206,1085498367852232874),(1209,1080995317913796767),(1210,8121057348),(1211,195720318197833),(1212,1531274456545533977),(1213,633902377437122862257100210328),(1215,17114693857),(1218,8523251546600273944726),(1219,1603343596932210761),(1220,1144046258962169919),(1222,169328750534692),(1223,66526628192276),(1224,7932955736241568293017),(1228,170430141227039),(1231,544997684701651024),(1233,123710025162926),(1235,13691756725),(1236,195720318197837),(1237,1612349146650828835),(1238,544986138151395353),(1239,1071985919098675370),(1240,1612349146650828841),(1241,1387155418031357977),(1243,140750710350011),(1244,1058450378587521197),(1246,128657088569428),(1247,614082641722238621718240624804),(1248,169328817643561),(1249,544997684701659216),(1251,23892369516),(1253,23892369573),(1255,544996034964283465),(1257,66526158290973),(1259,1062966623269773468),(1260,13691756731),(1261,7859263338287885222045),(1266,1477227412391010374),(1267,1153061708111864030),(1268,124258908332215),(1269,1657386792527724585),(1271,20669964333),(1272,16175079605),(1273,1071985919434211494),(1274,4058770141606545268804),(1276,8523251548799699968169),(1282,999917329071923353),(1285,1387155418434150429),(1288,544986138151395347),(1289,1333126515751460900),(1291,8523364151435908554902),(1293,128657222787158),(1295,2097213),(1296,968387181864665239),(1297,8855473082259450224692),(1298,1153061707239088287),(1300,140202833797310),(1301,1540282755445858323),(1303,544992183921860649),(1305,98966449619093),(1311,1531274456545533981),(1312,11806425148020826218537),(1315,7859258839086237180056),(1316,118761551708363),(1317,13134590733973505613865),(1320,123709488275604),(1323,1441214006856900640),(1330,118761551708229),(1333,1387141674135920659),(1337,1148544913002586302),(1338,1835135),(1339,122060220711062),(1341,17114734773),(1343,1144006672784990245),(1344,1144006672785481777),(1346,130857387475110),(1347,7859258839082276978741),(1348,139653681234011),(1349,1013427028240834708),(1352,195720653479981),(1354,1040432131384615062),(1355,1333127614860410916),(1358,66527701671977),(1360,170432825581606),(1361,1062978720179380399),(1362,103914654646424),(1363,1040435979809628329),(1365,1531399800871174173),(1366,186922681638989),(1368,140203706294494),(1369,14093884491595019575358),(1371,1612358492499927119),(1372,1787985132394184775),(1376,1071983720075550886),(1378,17114603708),(1379,1540282755446333513),(1383,169328347815956),(1385,1441321209710420013),(1387,1531283802394566724),(1389,855784546460942375),(1390,1387141674136035363),(1392,131954214576300),(1393,8302003222551192854681),(1395,1540300897656692758),(1396,1040442027123564713),(1397,1540281106178498585),(1398,140203706294462),(1399,9482639886412710297796),(1402,10330568524683647590420),(1403,169328347734036),(1405,1720444884026581023),(1408,13221437548),(1413,103915929665685),(1414,23891640325),(1418,140201558532279),(1419,7010587004609718722710),(1421,544997684701659177),(1424,1153061707239243959),(1427,66524413337620),(1429,93700385060214147364929591),(1432,128655075303487),(1437,1080992565509857332),(1439,131957099847792),(1440,9372026982006338297924),(1442,6936791021115222990996),(1445,544982288719847449),(1446,628946084140262229470769823865),(1449,1144030867007455301),(1452,824258248953856148),(1455,2080992),(1458,122608030015637),(1459,846779546229661850),(1465,1657386792662163497),(1467,1144050657008746559),(1470,846834406221133245058214199317),(1474,846777347407683748),(1479,8523251547150365376687),(1483,13577312604388932247593),(1484,139653681954902),(1487,1053942376886517823),(1496,614085967227612881314211463349),(1503,116560715833428),(1506,999917878962077719),(1507,11476992165),(1512,1261090910939324436),(1514,15839363253),(1518,762659922461388436947371098151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2105252 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x110a19ac49913d1 0x1d4120433b860e 0x7460e882608683 0xbb21a1c0850f8d) (w 0xba2096c2e7025a 0x1ca433d82bd06ca 0x28921a4c7350ab2 0xa242ce806108f2)) (q (w 0xbf42db82848513 0xbf62f284a6850b 0x8b2029c05301e9 0x4dc36e40f5850a) (w 0x21d2142c0af0482 0x270a1a6c2e30b16 0x1c8c02b803b07b2 0xee39486db0e62))) (q (q (w 0x1bca1aac2850341 0x1ce43685f100e6 0x1ca1acc5290de5 0xbea039c87304ea) (w 0x138c3eb881b083a 0x5e4420807500fa 0x1284183830310a2 0x19dc33a80b7014a)) (q (w 0x1d603d87630cf2 0x1dc07c81790c99 0x1d40ae82770252 0x434149876302c6) (w 0x1fbc10685b10296 0x2b4c17482e71482 0x19ec319894f00e6 0x89c39a85590e52)))) (q (q (q (w 0x1cac4a9898d0526 0x14a44364073869a 0x21dc159881b0de6 0x1ce13a80730e0a) (w 0x11a203ac15b058d 0xd1c1b085db0aa2 0x95203bc5e50a52 0xebc0c78549028e)) (q (w 0x2c5c194828680fb 0x1f42ab81ff084e 0x156c10e83af0de2 0xa1c194825480fb) (w 0x8740ff8203084e 0xa3c154813e816f 0x2adc03a40f9850e 0x217c437851f0962))) (q (q (w 0xc8c12e899113f2 0x1d610e823d0fde 0x552094c26f047d 0x2b40be413f857a) (w 0x5764d18486828f 0x1ab20ffc3c71265 0x27044034203840a 0x50c4ae893d0522)) (q (w 0x2dc03e80610fde 0x1d0c4ac881b043a 0xd34395872912a6 0x12e41d785170896) (w 0x17c443988770976 0x25141a6407d8b9e 0x15fc25c40b78e8e 0x8b425d42778b8a))))) (q (q (q (q (w 0x1f603e85c50972 0x1ca41c8867b036d 0x206c2c98909133e 0x1d8c03988070f36) (w 0x21d42808b1b0fde 0x1b6c0c641b785c6 0x206c39489391212 0x6dc4178077069a)) (q (w 0xb8c43a885f0ec6 0x1534437887110e6 0x119423485430aa2 0x145c225807d10ee) (w 0x67203ec3af0406 0xe742508a9d06ea 0x22b44f587410212 0x63c27a87ef09fe))) (q (q (w 0x21bc4f9849902e6 0x15642d4853b10e2 0x253c39189350e86 0x1cac39887290e6a) (w 0x21d443b87630b1a 0x1f4225855b05c6 0x15fc43941b784ea 0xb7c1d383ab036e)) (q (w 0xac4234873d04f6 0xb2424a41b78292 0x80c2bf82d88407 0x50213dc1b710ee) (w 0x13fc0948179158e 0x27c440342878aee 0x1cac4a98727051f 0x133413642b3905e)))) (q (q (q (w 0x2b414382b30fde 0x19ec36d84e3015e 0x16443958729129e 0xac42258763066e) (w 0xb4c40d81f703ce 0x119442f82cf105e 0x1f40db827b0ba6 0x21ba0f3c2e310ea)) (q (w 0x1fc03287ef145e 0x206c0f38841077a 0x21d413d85d305a6 0x1960db82b105c6) (w 0x20bc039813b100d 0x1fe0db85d3059e 0xc6443784991581 0x2de05b89590a76))) (q (q (w 0x21dc24082031036 0x17c100806500fe 0x112c1588149036e 0x112c05b406580fa) (w 0x119443b82bf00fa 0x1a4c39a834c80ff 0xafc03f8173047e 0x21ba03fc46510ee)) (q (w 0x21d40b981910966 0x6f432c40b785c6 0x87405b825501f2 0x268c032807f1036) (w 0x1254439846510ee 0x21da03fc46510ee 0x1fc2f884650026 0x1cc2bf882e8027)))))) (q (q (q (q (q (w 0x1fc0098807016f 0xd5c01287d68027 0x27a4241881b054e 0x1264009885f045a) (w 0x185a03fc5ad105e 0x61c175815b0abe 0x198c329825b02a2 0x2aac0a080c11542)) (q (w 0x25641ab80af1566 0xcd440d82a7058a 0x21c403f88510dba 0x15642d685a9105e) (w 0x1cd448887430cf6 0x112c1a6872b0e52 0xb8c43a801310be 0x140a03fc8730956))) (q (q (w 0x30612c893d0136 0x57c0608167100d 0x5cc0c9819f049e 0x1b7418a809d098e) (w 0x21c42be83c71172 0x24d42d685a9105e 0x1fbc109858d0e62 0x4c42f807d0896)) (q (w 0x160403282e310ea 0x2a8440d40f98b0a 0x12fc26384c902e6 0x1ca418a809d0cf6) (w 0x21d42c788b90dba 0x16042c280f905c6 0x19403e844b00fe 0x1fe439801310be)))) (q (q (q (w 0x14ec2588adb054d 0x18441418743013a 0x147c2c587310e52 0x161443982e310ea) (w 0x4c42f844b00ca 0xc8207cc07f10de 0x95c403413b882a 0x1a40ad87ef1366)) (q (w 0x8f43b1807102fa 0xdec1db4069863a 0xb1c4c783d70e8a 0x94c03480031456) (w 0x2bec06981730da6 0xc7404e84b10696 0x1c8c14187430db6 0x232c308891112a6))) (q (q (w 0x162c39587310e52 0x2104032813b10a2 0x112c439851f139e 0x1fc437801310be) (w 0x8f407c82e310ea 0x21bc28f80e51036 0x112c171887500fe 0x1f4576400390e6)) (q (w 0xc43b801380ca 0x1962f5835c8007 0x4c43b82770005 0x4e1e383208007) (w 0x1f5a034c435055d 0x257c590407191aa 0xf1c46b407d8bca 0x4e20a801280ff))))) (q (q (q (q (w 0xfa442f40f990a2 0x394484824107de 0x19ec3a182a70a3e 0x21d440d858d0e52) (w 0x9dc439413b85c6 0x31408683428293 0xba4113834906e6 0x1cac4a9829113b2)) (q (w 0x19ec12087350ab2 0x106401240c58e52 0x21bc199811e82fb 0x100c1f78a5107fe) (w 0x314344817d07ea 0x2a44120882f013a 0x3e4001876300e6 0x1cac4a7855b047a))) (q (q (w 0x16a443888510cf6 0x5242c687290e86 0x3161718875057e 0x19ec0be80a10fad) (w 0x163439485a910e2 0x294442f82e310ea 0x21440628807012e 0xd7c392411f8e4a)) (q (w 0x314403811f115a 0x18aa062c5a910e2 0x2e1401c815f0a1a 0xa94171887504ae) (w 0x1a2428680288073 0x1aac37b831902be 0x24d401c87ef0426 0x13fc39887d70e46)))) (q (q (q (w 0xa941af858d042a 0x3e442082e310ea 0x21cc062881b043a 0x16b441788510afe) (w 0x21bc4b4885e8053 0xf1c1ed88d70806 0x206c10e83010976 0x16343988283018a)) (q (w 0x3e4420857f10e6 0x21d42d6882f10a2 0x170427f84a105c6 0x21d42c6872b129e) (w 0x264528403985c6 0x147c337885f140a 0x21cc062881b0006 0x1cc414188510afe))) (q (q (w 0x3e442080290b1a 0xe415482e310ea 0x1fa014c5ad105e 0xa443786f1043a) (w 0x31440d85c510a2 0x1bca014c5ad105e 0x2b1417e8039854a 0xa443b807f92fe)) (q (w 0x124c20c8158818b 0x33c1548389091a 0x2b142f28073105e 0xa443b800312fe) (w 0xa6062880710a2 0x21cc14780b710e5 0xdec3f9806a816f 0x3161ea8acf07ae))))))) (q (q (q (q (q (q (w 0x2484252816903b9 0xf4456781dc819f 0x185c14d822a81f3 0x3e41ea8195049a) (w 0x24444a78165019e 0x21da08fc9530fe6 0x1d406241498bb6 0xec307812102ce)) (q (w 0xa0c48883cf0ec6 0x163c39589530e62 0x21d401480b710be 0x127c114407585c6) (w 0xf52062c9d30116 0x31406780f9049a 0x2764403837300ea 0xb041618705054a))) (q (q (w 0x253c1588763054e 0x163c39589531222 0x287c01482e310ea 0xac400181490b7a) (w 0x1b2c01383b6819f 0xec4e18121155a 0x163c39589110a3e 0xb8c43a80b710be)) (q (w 0x140a013c4ff0052 0xc6434483130236 0x21bc55387ef0d56 0x24f42e084ff004e) (w 0x1c8c158855b054a 0x21d405b858f0e62 0xb0c16082a705c6 0x33c2f288770e0a)))) (q (q (q (w 0x5265568174804f 0xb0415382b100e9 0x179443b87050586 0x1d60138807019e) (w 0x5544bc8a110501 0x31404281dd0c76 0x1d8c03a8a910a0a 0x1cac4a98911129e)) (q (w 0x217c2c787290db6 0xa41718875016e 0x21dc16182c1057e 0x9c40380cf0bca) (w 0x4cc09b83ec804f 0x9f44f3886e80eb 0x15c43b85e50c56 0x295c03782231566))) (q (q (w 0xf540a882eb05d2 0x1d8c04281dd0ca2 0x1cc4141855b0006 0x244455586db0e86) (w 0x90405688d51332 0x9c56987290cf6 0x1cac4a987350ab2 0x21d405b885f0b1e)) (q (w 0x6e2067c02905c6 0x1564555894f0a0a 0x9c12080ad0e6a 0x244406787290cf6) (w 0x2dc42f858f0e56 0x33e01482e310ea 0x163c395894f02c9 0x4ce17188750052))))) (q (q (q (q (w 0xbac1f6845500dd 0x84074814b013a 0x1fbc559825d05f6 0x210400d862f0846) (w 0xc1403d83230af2 0x24841ea8979032a 0x1d8c548806b03ba 0x24d44a78073079e)) (q (w 0x1ca436d87430e62 0x244439a85591556 0x2dc42f858f0e56 0xb8c43a8029004e) (w 0x33e09980cf1036 0x25fc074c35f0971 0x206a09bc0cf100e 0x201c12b826300e2))) (q (q (w 0x9c394867b019e 0xb8c43a885f0b16 0x25dc151803680e3 0x1d8c4f581598946) (w 0x2aac3988723129e 0x1564013872b1222 0x4dc27f803b0e6a 0xa442f80b70b16)) (q (w 0x206a0b4c2e310ea 0x7741aa83d5046e 0x1c4251815f0546 0x2aac01d81690fde) (w 0x33c40380270ec6 0x1c8c3958911129e 0x1564394867b0e62 0x217c05b858b0e6a)))) (q (q (q (w 0x13fc17188750052 0x21d2013c133026e 0x3a401482e3007a 0x261c43889250bca) (w 0x21d42c5872b129e 0x210401480b705c6 0xf6013800302a6 0x1c60a680a30195)) (q (w 0x32e0af85970945 0x1b4409481f502a9 0xac40e885970946 0x1f5c04d8071127a) (w 0x1ec40d826305ae 0x32c2818b850466 0xa0c33d894b0ab2 0x1ccc39a894f0e46))) (q (q (w 0xd3439587310e52 0xa41e7821b054a 0x8841718875016e 0xf601e886f0332) (w 0x21dc2f289250c15 0xf4067c82f0b5a 0x21bc2808b96807b 0xc294807d10e2)) (q (w 0x2dc2c687310e46 0xb8c43a803d0fde 0x147c2cb86aa80fb 0x2dc2c687310e46) (w 0x12e443b82e310ea 0x3a601e87ef00fa 0x2dca094c3cb0ea9 0x21bc09488710632)))))) (q (q (q (q (q (w 0x1c8c013855b01d2 0x21d405b858d0e62 0x1f425c887705c6 0x9a03ec03d0fde) (w 0xa9456240e98252 0x3a432c88770267 0x4ce09980ce81d3 0x4cc43b82a709e1)) (q (w 0x206c06780e910de 0x1634394867b00fa 0xb8c43a803d0fde 0x20c00781dc807b) (w 0xc145a588b11242 0x1d8c0a98841001f 0x1cac4a780270006 0x201c2c687310d7e))) (q (q (w 0xb8c43a8029007a 0x21040e681a280fb 0xbdc29d8409026a 0x90403e886f0276) (w 0x8f415f8ad30fe6 0x254c01383e70ab6 0x1d0c39882830e56 0x1cd42ac87290cf6)) (q (w 0xa401e88070b1a 0x21dc1718875016e 0x253c548800e80fb 0x163439886bf0e56) (w 0xf44038763001f 0xb8c43a8841016e 0x42c2c640cf8052 0xb8c43a80cf01d3)))) (q (q (q (w 0x33e01e88070052 0xf440380e90051 0x121a085c2e310ea 0x102449541338796) (w 0x7741d981ca826f 0x26b45a5837b091e 0x1d8c28f81330fae 0x163439887230006)) (q (w 0x2dc014803d100e 0x1f440d82e310ea 0x9c067840910ee 0xdec07c413b8216) (w 0x2e43eb89ad1696 0x9c001876309da 0x201c2c6872b12a6 0xb8c43a8029007a))) (q (q (w 0x42c067807d1036 0x1f5c1918bd08217 0x4ec09981370296 0x206c067810b10de) (w 0x9c1e7800300fa 0x201c2c687331296 0xb8c43a8029007a 0x156c166807680fb)) (q (w 0xf44038073105e 0x512067c07d016e 0x1794438897b0812 0x253c00180c304fe) (w 0x9c014858d0e56 0x2dc039882f00fa 0xf440382e310ea 0xd6c5e282408053))))) (q (q (q (q (w 0x28a455889730562 0xa43eb840d04fe 0x156c00180cf1036 0x9c2c687290cf6) (w 0x201c039882f00fa 0xb8c43a80b7007a 0x10341e58046816f 0x1bfc01380290fae)) (q (w 0x20bc03e8003016e 0xcb401e880700e6 0x21b4013807d016e 0x185c0af89da8007) (w 0x269c048847a804f 0x44c05240298432 0x59c54e891b044a 0x160028894807b))) (q (q (w 0xa7a023c2690005 0x11a02ec05d00b6 0x1784116404781ea 0x55c3808571008e) (w 0x1ce2d9809e808f 0xb940368003008e 0xa023c047013e 0x1c8c5cb407d80da)) (q (w 0x163428987311126 0x13fc44487fb111e 0x33e16b827c816f 0x3c4184808100f1) (w 0x15840e580a5003a 0x1abc3698655076e 0x51c18e80d30242 0x253c0c18181019e)))) (q (q (q (w 0x1e61dd8352803b 0x221a040c04709b9 0x11c3f040cf808e 0x3c6023881081a7) (w 0x21a207ac04710b5 0x11c215410b808e 0x4ce023884a8227 0x209209bc0471121)) (q (w 0x11c446413b808e 0x51e02385f4828b 0x21fa0a5c0470ed9 0x11c3fc4153808e) (w 0x5a6023827282af 0x26fa0c1c047034d 0x11c5d84191808e 0x67e0238b768327))) (q (q (w 0x9c206fc04701bd 0x11c29f41a7808e 0x11e0238294836f 0x9420e5c5a90289) (w 0x26ba0e6c0b904ba 0x7340fe82050b06 0x2b8c4d1818b0b6a 0x2e605c83cb090e)) (q (w 0x9e40d68ae10add 0xa0c5c18f15d2 0x134c0c5418f8872 0x16bc001418b8042) (w 0x874197406d80da 0x5624c8014835b 0xa203bc13900ed 0x3412f402984b2)))))))) (q (q (q (q (q (q (q (w 0x260048216801b 0x120e6cb410009 0x93447941e7969a 0xbe017819a83eb) (w 0xa0cdc3c50005 0xf3400141f78792 0x8061b4800283fb 0xa101c3710005)) (q (w 0x1174001420588b6 0x85e2308002842b 0xa07fc0ff0005 0x10ec001422986d6) (w 0xe21f8002846f 0x412083c42d020d 0x10b42404105885a 0x1de1668076847f))) (q (q (w 0x6b2017c031005d 0xeec1dc81d313b2 0xc6211802106a2 0x10244d1818900c1) (w 0x158c1bc85648313 0x8b43e1807c83a7 0x93603e87bf0bca 0x9462a285e50c05)) (q (w 0x182126c24d1011 0x29cc2ef88eb0622 0x1f3442c42538ada 0xccc1258a7684ab) (w 0x92e58a854f0ada 0x12036c06d0289 0x89c078425b8b52 0x9a60e5800484bf)))) (q (q (q (w 0x9b60c78b650005 0x5fe044817f1365 0x8d411c8257178d 0xa9435e893d0136) (w 0x1b245b381c084e3 0x514036825a8383 0x9ce0fe818e84b7 0x362125c24b04a5)) (q (w 0x124c2468aa501c6 0x38e08a81dc81b3 0x93a08ac4ff0475 0xa11dcb8f1442) (w 0x8540c7425381fe 0x7f4101800284ef 0xc5c1f8427981fe 0x13d4100804484f7))) (q (q (w 0x9fe29382f884fb 0xa062d48b2b1041 0x1bb2143c2f107c5 0x46c143428f817a) (w 0xa2a08dc19b0d12 0x21ea103c003040e 0xaec09f41af835e 0x23e1a0808e827f)) (q (w 0x20d41af82271675 0x13fc2e082910b5a 0x96c2c6872b12a6 0xe0c0c74115822a) (w 0x66c1ef83e30906 0x8dc1c18aee850f 0x66c1438a330006 0xa560a7806e8517))))) (q (q (q (q (w 0x9ea14fc5af0335 0xf1c2c3427b88a6 0xa9e04b85128547 0x51a159c5ab03cd) (w 0x14dc4b642c58a26 0x120c178818e859b 0x66c1ef83e3059f 0xb4e2f280050b56)) (q (w 0x9b216cc40303fd 0x269c2d5819b0402 0xb4c04b8689054a 0x24940a985e5000a) (w 0x16ac0cd415384b6 0x6dc17983de85c7 0xbde0a385bc85cb 0xb1217cc5ab0009))) (q (q (w 0xf8c1ed80970806 0x13fc58082c58786 0xbee0a985bd0b82 0xb92124c24907b5) (w 0x2c040c941138226 0xbec2e084ff02a6 0x144c27f8153004e 0x9e2e085bd028e)) (q (w 0x1ca433d8b310501 0xbcc1f242818b2a 0x25604a84190be6 0x270c0ba851d00dd) (w 0x334038814f067a 0x20ec281807b15ea 0x19ec4a584e302be 0x1ccc05383030af2)))) (q (q (q (w 0x734447886b0e52 0x1f8c3b7884d1126 0x2541408595104e 0x54c2e089f109fe) (w 0x9da013c02705f6 0x120c29740718452 0x6b40f981d9031e 0x1042de892700e2)) (q (w 0x1bcc0cd85c113e2 0xa8a066c0270b56 0x27c406681e70936 0x51a066c0270432) (w 0xab40668113054e 0x3362e085bd004e 0x3341e181fb0589 0x9c10c85bd0b82))) (q (q (w 0xf1c4e38192804f 0x1654395894f09fe 0x9c2e08ac502a6 0x23e419c802a819b) (w 0x21ec421887d10f2 0x77c0cb81aa8057 0x16c0828b668227 0x8c4132414f80fa)) (q (w 0xc4c0c841138226 0x2040db814f0226 0x13ac011849b05ea 0x2b1410d80cd07f6) (w 0x9c53d80410b82 0xae01581ae8047 0x64a011c0230de5 0xf1c10c858705ea)))))) (q (q (q (q (q (w 0x104125802a8083 0x8642ca87310506 0x2b142e084ff0046 0x8e0a9802714f6) (w 0x54c1e38b0107c5 0x1704344809709fe 0x5b40d340238046 0x16ac54440278472)) (q (w 0x1062d580108057 0x1702040c0130045 0x25c04082f70a26 0x25e2d588808103) (w 0xf8a066c2f10005 0x8c04083c7061a 0x8c56281da8047 0xf8c14387368047))) (q (q (w 0x170c43540818336 0xe401141139076 0x80413680808073 0x2064d382a50336) (w 0x44e3f18113104d 0x1654394867b0b56 0x269c152815305b2 0x20601180390102)) (q (w 0x163c39586330d3d 0x50c07782cd0366 0x66c100818f0006 0x269c152829102a6) (w 0xe449281470046 0x20604080970102 0x20604081db00fe 0x21ac18b844d07d5)))) (q (q (q (w 0x1ca436d85ab109a 0x53414a40978b2a 0x1bca077c2e705d2 0xa9404082190dca) (w 0x16ac5a040818046 0x20420c81fe829f 0x13e20a9c023134e 0xc16d81430a6e)) (q (w 0x14340cd8201031e 0xe449281470082 0xfec0a982ab054a 0x8e01189a70102) (w 0x204011809503b5 0x209c042813e8047 0x159c2e4851d076a 0x2624170829d0ac6))) (q (q (w 0x16a43344039836a 0x1cc439180390083 0x253c58687290cf6 0x11f201cc58d0e56) (w 0x1f74410888f014e 0x1ca433d80410103 0xb3c1ef40418b1a 0x6d41038a33150e)) (q (w 0x66c01c80410562 0x14540e1843509fe 0x1ca433d80810516 0x28442640398b1a) (w 0x19ec01c88170fa6 0xe65cc858d0e52 0x814040ca33046d 0x219204ac19b14a2))))) (q (q (q (q (w 0x11d408985a90082 0x16f42e080390083 0x1634394867b012a 0x291c00140398046) (w 0x276414588f1136e 0xe402080a18336 0x2542c687290cf6 0x2bbc11b40398046)) (q (w 0x94c07f82f10083 0x3f408941438336 0x16f43448143028f 0x2542c787290cf6) (w 0x51a01cc0390046 0x1ca433d80390142 0xe601180950b1e 0x2c9c41d402b8056))) (q (q (w 0x54e1da89c2828f 0x25c15d81a1048e 0x19a4548862515d6 0x2134449882710d6) (w 0x1cac4a788130fc6 0x1b6c33d87310e46 0x13fc2d5858f0e52 0xe434485c10212)) (q (w 0xae011802b09ce 0x484464837300d5 0x25c05382bb13b2 0x44c3348a9115d6) (w 0x1f8c449882710d6 0xe401585ab1026 0x1b6c33d872b129e 0x1ccc4a580010e52)))) (q (q (q (w 0x922000c0230b1e 0x600084030786 0x27c03d829304bd 0x1a242de814305a6) (w 0x14e2015c02301e2 0x89c07780c90606 0x52c015829105d2 0x8c07881370266)) (q (w 0x1a8c13d85a9028a 0x16ac4a986bf0c62 0x1a2c34786910d1a 0x4cc08588d5014e) (w 0x252015c13b01a6 0x67c002802b0b56 0x1bca000c0230002 0x4015c2670afe))) (q (q (w 0x51c40940018026 0x128204fc5ab0073 0x1ec18085a9022a 0x16ac0cd8a8b07b6) (w 0x2992053c0010832 0x29c44781cd053e 0x10642c6872b129e 0x29240c740a78002)) (q (w 0x5f407e40c98336 0x23a089c0a70002 0x71408684f30bfa 0x20ec12082930a56) (w 0x204c413817d08ea 0x1cd433d85590226 0x8c1e7858d0e52 0x23e05380010186))))))) (q (q (q (q (q (q (w 0x29e17882f509f5 0xbfa061c2af03ae 0x400281cb02fa 0x22b40614001811e) (w 0xac000408f8d12 0xe2c1e38a868003 0x9344bf81e50a2a 0x456282910046)) (q (w 0x44e2d9804e8187 0x2b1403e80c311b6 0x1ca061c00112fe 0x1f4061806d11b6) (w 0xac000897f158a 0x12408280708003 0x1140ec828d035a 0x28cc32e4049843a))) (q (q (w 0x124021838b07c6 0x3bc32b4043843a 0xe3c3ea82b108be 0x1f2c249823f00be) (w 0xe241f18a3300ba 0x16dc4ec811906e6 0x8c02182910142 0x2c3421a8001043a)) (q (w 0x8c04c404989fe 0x19fa02ec5c10552 0xf8a038c94f0b56 0x284038830100ba) (w 0x253c07380490b82 0x162c39a85590e56 0x1a22024c6f30046 0x17611680a10286)))) (q (q (q (w 0x124000821d11a1 0x120c1ef4071878e 0x102039c26d031e 0x16f403982f10236) (w 0x47406683e28083 0x2bbc04040738246 0x75c2dc80a707c6 0x10403982af115a)) (q (w 0x3f401c40418046 0x1ba01cc0710046 0x25c4e18563076a 0x145c07e8893109a) (w 0x16c09381bf09fa 0xf7c2458125020e 0x2c3401c807b07c6 0x1704084803f09fe))) (q (q (w 0x1cac4a785bd0d12 0x1042c587310e46 0x2c2c01cc04900e2 0x8fc06c403f8046) (w 0x16dc02f805b0782 0x1a743038951037e 0xbd417884fd113a 0x2940a980b480b7)) (q (w 0x58c14c817902e2 0x20ec11289ef14d6 0x1dbc449884d0fc6 0x16c28b80fd1026) (w 0xa441df803f07c6 0x254c00080410072 0x124011858b0e56 0x3f4008403980e2))))) (q (q (q (q (w 0x4603880390336 0xe62e0822f0359 0x85401c830f13b1 0x417880c90006) (w 0xe008841907b6 0xc3f280250565 0xe00884190002 0xc136808f029d)) (q (w 0xf6c049830105e2 0x4420c80231516 0x10d40214003878e 0x16ac050805d0b82) (w 0x13fc4eb4011800a 0xc04067851f13ea 0x2a2c1ed80930fca 0x1409980110832))) (q (q (w 0x417f810b026e 0xb8c0118003000a 0xe0098003000a 0x27a2008c25d0315) (w 0x100c1e183db05ea 0xbe4011809e8027 0x2944009809500f6 0x4e01180010006)) (q (w 0xf0c1ed82ef1131 0x400180130806 0x14a403440038056 0x2b1403b81e512fe) (w 0x8c000800300ca 0x12741b384f48003 0x22040008a748007 0x600081db0002)))) (q (q (q (w 0xe82009c29d0149 0x166c42b4023856a 0x140c03d85a9108e 0x12842518b5302be) (w 0x170427f872b129e 0x96000858b054a 0x2d02015c09b124d 0x1fcc007403996a6)) (q (w 0x2414423888b10ae 0x155401c85ab0b52 0x162c3958953129e 0x4134802504d2) (w 0xe602c80d2804b 0x63a01fc41b04e1 0x1b72020c20503ee 0x12622880438256))) (q (q (w 0x1a22012c0250de5 0x8dc10080ff13b2 0x16610281f70082 0x73c0ee405b8b56) (w 0x1b5c06b805d93a6 0xc142d586cd02ca 0x244442488590ed6 0x42c7872b129e)) (q (w 0x196101827280bf 0x1840de827909ed 0x194034c217042a 0x145c2d58bbf0932) (w 0x15f2038c51f10aa 0x85403081bd0592 0x1ce10e8065042e 0x212040c8ad04f9)))))) (q (q (q (q (q (w 0x25da047c0a504c2 0x24e1058aab014a 0x24a04ac0a50941 0x59404740938242) (w 0x484049875d1556 0x253c293852504fe 0x1cd42ac872b1222 0x2bc36e408f8b16)) (q (w 0x1744bb409388aa 0x82c1e981650dae 0x205a02ec5ab060a 0x23c02e883f0126) (w 0x162c3958911129e 0x1264422408f8002 0x24444a7805d00e6 0x1762c585ab0e56))) (q (q (w 0x174027c5ad009d 0x1c4047851f0a2e 0x176012805f0002 0x2941db806f0acd) (w 0x23e2af897680e3 0x174049c05b009d 0x112c032405d804a 0x1ca43a185cd0b56)) (q (w 0x2c14740998b16 0x1b5c4e984490a0e 0x59418286cd12ee 0xde01b85648017) (w 0x27e122806f0a0e 0x176012805d0131 0xc5404e8183049d 0x126403988e715ce)))) (q (q (q (w 0x20ac40c8855043a 0x85c0304099909e 0x28603285490a8e 0x19bc2d5809910aa) (w 0x266000883d109e 0x484053c0a50489 0xc1438889d3015f 0x3262d5800a8187)) (q (w 0x205c2d5849d00e5 0x244406440738192 0x1a22064c72b129e 0x87415282710122) (w 0x1fcc0b2809e8123 0x211447b80911002 0x20fc40b85ab0142 0x403980c90eba))) (q (q (w 0x1cac4a98911129e 0x1b6c39882830e46 0x30c41440738e52 0x264039882d0eb6) (w 0x1c8c14186db0b92 0x1cac39887291222 0xae416182b10b16 0x2612039c2bf0582)) (q (w 0x18402a81690176 0x1562a485470476 0x8dc10080ff0089 0x24610281f70082) (w 0x162a039c05b00e5 0x1cc41588290192 0xae402f80250002 0xe14030405d80ba))))) (q (q (q (q (w 0x85440982a901fe 0x1940078081042e 0x3e24c81bb0ede 0x17e1d1891d048d) (w 0x19ec27384ab001e 0xe5428b87290db6 0x1ce2c587310d7e 0x25d418d855d13c9)) (q (w 0x274c03980819112 0x162c39886bf10d6 0x1c54298407390ba 0xcec07481e1123a) (w 0x6ec03380911026 0x1dbc27384ab0932 0x209c28b800110ba 0x222425683268123))) (q (q (w 0x253c41380730122 0x1ca433d872b1222 0x162c39886bf072a 0x2df2039c00110ba) (w 0x2bac228863503c2 0x14c412387170e2a 0x8d412b83128123 0x874152835f0a06)) (q (w 0x22bc1a182ea8133 0x83404c88131522 0x3c19d8091009a 0x253c3b784e70956) (w 0x1cd42ac87290db6 0x1cc435f83950a2e 0x1ec4e9886b00e6 0x1cac4888b53086e)))) (q (q (q (w 0x2134000885d0b16 0x1cc435f886b0102 0x2d4c42e884d0b16 0x88c17340818002) (w 0x4a4409808f0dae 0x1564395894f03f2 0x442e858b0e6a 0xbac0a6802c811f)) (q (w 0xf2c57187e3021e 0x15741938345062a 0x148c28385050abe 0x204047888912ea) (w 0x1564395894f00e6 0x1afc1ca8b530e6a 0x442e858b0e62 0x48404a402d909a))) (q (q (w 0x1dbc43589d300ea 0x204a039c1f110ba 0x2b8c3f182711696 0x21409f8827043a) (w 0x1414193831513a6 0x1cc1e589750a0e 0x1dbc1ca802d0562 0x1cc435f872b129e)) (q (w 0x21342c587290db6 0xb60008b5310ba 0x1b5a007c0a1001d 0xb9c283819d0446) (w 0x25c1d1806f048a 0x1ca436d87310e46 0x244419d87350ab2 0x542040c58b0e56))))))))) (q (q (q (q (q (q (q (q (w 0x1b5c11189410092 0x2a4445780bd0ca6 0x20441380991026 0x1ec444800f0676) (w 0x21ac21b89d30cde 0x1cac488894f0ede 0x21342c587310506 0x9d40008b5310ba)) (q (w 0x88c1a44081805a 0x2d2c31c80b30dae 0x19c409824103c2 0x253c3b788270682) (w 0x162c394867b0e56 0x21744e981f907ce 0x2e453f408f8002 0x204c5a587e30dae))) (q (q (w 0x16419d808f0252 0x162c39589110932 0x204a047c00110ba 0x7e403d80090a06) (w 0x141436b815f02b6 0x22244ba84b10a0e 0x21342c587310506 0x23c04040919126)) (q (w 0x2060008b53109a 0x23e15d8097015d 0x1b5c0a8822305d9 0x25c05e806f0ca6) (w 0x2644098a91115e 0x3c19d808f104e 0x10dc4e9807500f6 0x24444a7876f10d6)))) (q (q (q (w 0x1b6c39887230e56 0x162c39a85590e52 0x45a9885d109a 0x61a007c081005a) (w 0x1b5c121815b02ce 0x20c31c865f0166 0xaf440981e11696 0x1dbc41380670576)) (q (w 0x1ca433d872b129e 0x274c0fc83e70b16 0x1f8a033c00110ba 0x2d2c0de83cb02ba) (w 0x4a402a88130afa 0x16419d8067043a 0x126404082b1001e 0x9401680910956))) (q (q (w 0x21342c5872b1222 0x1745a9885d1126 0x253c005400f8002 0x16cc2c5872b1222) (w 0x442e8893109a 0x2e02e800f1076 0x126403280a100d1 0x23ca016c5ab001f)) (q (w 0x13a02ac00903ba 0x2c0028025005a 0xf4c07183d680bb 0x1c1c28385051222) (w 0x147c2d5866f0f3e 0x140a5805d019e 0x4cc08580df026e 0x176000800b01ea))))) (q (q (q (q (w 0x2c00280930049 0xc2c03c400b80ba 0x7040f186c7064a 0x98c5a280210466) (w 0x2fa012c4d30436 0x15ac2d5838b03fa 0x940158027008a 0x86c00084d30096)) (q (w 0x1c2012c435054a 0x2c6c3f540278d96 0x2ab40ac404b827a 0x2acc3fa89eb1556) (w 0x1c8c3a185590b52 0x1ca439a894f1222 0x12c2c5872b0e62 0x2cfc0128a1b0416))) (q (q (w 0x12e27f800b0002 0x2e7c3f3851b1635 0x2f1c11980c11312 0x12c15882bf0d7a) (w 0xa9410d800b004a 0x22da012c00109fe 0xecc24783510896 0xc0413187fb13d6)) (q (w 0xac06d80e101ba 0x1b6c28182330942 0x1ca40af894f0e46 0x162c2bc872b0e62) (w 0x94447889310d6 0x13fc152821b0016 0x961af82690002 0x2acc556820d0541)))) (q (q (q (w 0x1d0c2b0856315f6 0x1cc439489110e46 0x22144de858b0e56 0x17601d82a08097) (w 0x162c39887230ac2 0x1af40ec804506e6 0x12c15882c30582 0x286c442843509fe)) (q (w 0x2c0008337167e 0x98c015404b804a 0x15e40af85030466 0x12c4478893016e) (w 0xa9410d8001086a 0x96134835f004a 0x185c25081dd0329 0x2a442d581650a1e))) (q (q (w 0x1cac4a7891112a6 0x82c09e87530b16 0x834556805c8097 0x1d0c2b1856115f6) (w 0x1cc439489110e46 0x12c4de858b0e56 0x12e50d8b3f066e 0x3e202ec0751555)) (q (w 0x263c4a985af0fe6 0x185c18382110e56 0x21744098b410b1a 0x9a4025876f111e) (w 0x19e1708adc8097 0x16ac0ee864903e9 0x13fc2838505018a 0x1cac488892912a6)))))) (q (q (q (q (q (w 0x95459f825b0b1e 0x4005804b1676 0x14044494069804a 0x940258069111e) (w 0xfa012c00b0002 0x134c0b7403f8436 0x1141dd838b069e 0x12e1af843503c6)) (q (w 0xac06a83cb142d 0xd7c02585030466 0x1b3a015c2a50436 0x12e18f83b70d6a) (w 0x15844b386d1060e 0x253c39182830942 0x220c2c5872b0e62 0xcdc00085a910ae))) (q (q (w 0x221459f81cb07ce 0x400580250056 0x134c1fb40698b2e 0x6c4406406f8812) (w 0xd42038c1cb0b52 0x145c3a283b311ca 0x6940b98017150a 0x1fd41098167152e)) (q (w 0x1c8c49a8b3f0a02 0x16343958731129e 0x1bc038825b1676 0x1ae200bc4090656) (w 0xfbc18f81850cce 0x1d0c33d89670da2 0x58c391828303d2 0x185c49c87310e52)))) (q (q (q (w 0x16a4441880d0b1e 0x1c40cc888507ce 0x102419b8b3f0396 0x2c0128069002e) (w 0x1e61e58ae280e3 0xc54410817f0fba 0x1404441896707de 0xa0c3a1867b167e)) (q (w 0x1cc4394891112a6 0x95459d858d0e56 0x1a400b807104b6 0x2c01284090002) (w 0x5ac16e831e802f 0xbc5b984af0da2 0x56c4a787230506 0x185c023872b0e62))) (q (q (w 0x223c28080050b1a 0xac444889305a2 0x2c19b80010442 0xae00b802507ce) (w 0x158425786d10095 0x1c8c14182d11112 0x1fec398830700de 0x204c54e858d1682)) (q (w 0x217444985010056 0xf9c00b8005111e 0x2c19b8001004a 0x85403040178de6) (w 0x3fc0328b6712ba 0x96152821b0d12 0x47a015c0170b56 0x203c2c7872b0b56))))) (q (q (q (q (w 0x43b588590056 0x2152025c01709ce 0x2d2032c001005a 0x2a4445c81651572) (w 0x218c3b38a231556 0x16ac2e385c9001e 0x1cd44a789110ab2 0x147c19b858b0e56)) (q (w 0x147c01580650a4a 0x19602580170016 0xb1c137801315b9 0x254c4a78121007a) (w 0xcc2009c58d0e56 0xb04106856503a6 0x24e455b821f0026 0x16ac57d800f10aa))) (q (q (w 0x1d0c33d85591522 0x1cd44a787230506 0x163439587310e52 0x1d7c427802b1006) (w 0x5c00583370002 0x2c201ec0650096 0x22fc4d688cf01ca 0x27c0ee863d08a6)) (q (w 0x1a654887f3016a 0x1c61dd82010719 0xc0410e89b9008a 0x274c45682b1036a) (w 0x2adc04f81091556 0x2c19b80691016 0x59400780010416 0x24444a785ab15f6)))) (q (q (q (w 0x1a636d874312a6 0x4e00981a301c9 0x7a422b862d0149 0x4e49c80130696) (w 0x6e4052857b063d 0x173409881350c52 0xa0c25780130586 0x197c1708bdc8027)) (q (w 0x3942e687450aca 0x1b441cc8391014a 0x12bc49c801300a2 0x16ac3f9800f10c6) (w 0x15640348761100a 0x254c39182830e86 0x1cc43948735129e 0x2c19b858b0e56))) (q (q (w 0xf4032804b002e 0xdf456b40138056 0x147c01680ce807b 0x12e00b8013026e) (w 0x48404280a51351 0x74c01b405182aa 0x77446780ea806f 0xc1c28284a080cb)) (q (w 0xdc390870900ca 0x2a443f98051041a 0x16ac4a7891112a6 0x244c555406595f6) (w 0x237402840698fe6 0x9c05380350db2 0x1a609085cb00d2 0xc04163815b0949))))))) (q (q (q (q (q (q (w 0xeec100838d0426 0xedc45680450aca 0x2a4402880330212 0xce09086cb066e) (w 0x1aac2b18067058d 0x1c0c34387f3014a 0x173415889b90066 0x16ac19b812100d2)) (q (w 0xa6c01b403395f6 0xb0410681ed021e 0x87c09d821d0066 0x1a84383871f12ca) (w 0x33c19b80650d16 0xce0a585ab001e 0xcc229831d0e15 0x2c2d5800f019e))) (q (q (w 0x407a8137002e 0x141c01b403381e2 0x8340878563008b 0xb400b40658582) (w 0xe601c810a805b 0x8401889cb0351 0x84c0ab803904ba 0x1fcc02880370412)) (q (w 0x407a833700ca 0x1bf454886e10d02 0x25940b984af062a 0x2adc10f813b026e) (w 0x1c2406780f10d1a 0x1564016814b0216 0x1d1c3a4874b0e46 0x42c025802b0066)))) (q (q (q (w 0x40a009c00b0026 0xae55580a51352 0x3a009c013009d 0xb627384ab00be) (w 0xc6456835f1025 0x48401381090a1e 0x22242918165050a 0x253c002876f005a)) (q (w 0x1b6c33d89531222 0x1d402482ea805b 0x83c0b3819c8067 0x7bc5098aab0e82) (w 0x84c019824703e2 0x3c135833b0ff6 0x1dbc27384ab0932 0xe628b8275000a))) (q (q (w 0x12615280cb1709 0x1b742af80ab0371 0x1ac31784510066 0x2a44287816500a2) (w 0x254c488894f0ede 0x15c39a85590e56 0x21742c587290db6 0x12e291800510d6)) (q (w 0x4840298aab004d 0xcec3fd82130066 0x12c40980250092 0x209c01c88890a46) (w 0x139c19b8057005a 0x1cac488894f0ede 0x1b6c39889350e46 0x162c39a85590e52))))) (q (q (q (q (w 0x9d4002886b10ba 0xd7c0458812804b 0x42422288ad07aa 0xb6007800110ba) (w 0x58c57b87570865 0x192c0b8881301ee 0x294056839706be 0xec45f88b909fe)) (q (w 0xcec016809f089a 0x2c19b800f0746 0x254c488894f0ede 0x1cc4391872b0d2e) (w 0x21742c587290db6 0x9d400280011126 0x18c287801c8073 0xbc0b2828503aa))) (q (q (w 0xb5c4d588f7031a 0xe44448047095e 0x24444a7876f066e 0xa0c391872b12a6) (w 0x1ca436d867b0e62 0x14435885d0b16 0x5c0098893004a 0x2a0200ec0010016)) (q (w 0x1409380330032 0x1fec16585528067 0xe44551874500c2 0x22fc45c84ff013a) (w 0x27c1c7844d0076 0x3c016833b0066 0x24443b7800b066e 0x1b6c39887230e56)))) (q (q (q (w 0x162c39a85590e52 0x14000889310ba 0x14c5558050801f 0x7b414e8036805b) (w 0x9743cb4033841a 0x1f8c03d809d0846 0x11445758af70dba 0x1ac330862f030a)) (q (w 0xb40b2850f010a 0x66402488130066 0x254c488876f066e 0x209c13a87350ab2) (w 0x1ca436d828311ee 0x1c8c395894f005e 0x21ac42e858b0e62 0x1740164033800a))) (q (q (w 0x1fec109817b006e 0x11c47b802f0066 0x74413800f1112 0x139c0058337004a) (w 0x24444a7876f002e 0x1cc414187230e56 0x1cd42ac87290db6 0x224c435885d0b16)) (q (w 0x9d400980050002 0x24740e88050801f 0x11d44138aab050a 0x188200ec0050ede) (w 0xc1c00681dd01e6 0x1f8c21b898f018e 0x8cc11c825900f6 0x83c148815f02c2)))))) (q (q (q (q (q (w 0x8c5098aab05d6 0x1dbc15a81ef03d6 0x1cc449a89110e52 0x86410987350ab2) (w 0x1cac4a987271026 0x8e002885d0b16 0x2aac08080a50291 0xadc09687170e2a)) (q (w 0x84c01182470a62 0x12ac24c826b0ff6 0x1cac488876f09ce 0x15c28b87350ab2) (w 0x21742c587290db6 0xa2011c00510d6 0x22b440987e30006 0x9c0848a0b010e))) (q (q (w 0xac00f8073060e 0x45c0a081210c2a 0x24444a7876f066e 0x1cc4391872b12a6) (w 0x1cd42ac87331296 0x1ca436d80570a2e 0x14435885d0b16 0x66401188890a46)) (q (w 0x1ec0af8b588007 0x77426a83d50946 0x95c16a83070b66 0x7d2012c911129e) (w 0xa4c2d9816503ba 0x2aac0e880251026 0x253c3b78003056e 0x1cd42ac872b1222)))) (q (q (q (w 0x20ec002885d0b16 0x14401a80268007 0x4444c740258242 0x9e14b82ed021a) (w 0xadc175812f0085 0x1fec1098027004a 0x8c44485230006 0x2c19b8057003a)) (q (w 0x1cac488894f0ede 0x1b6c33d87310e46 0x162c39a85590e52 0x4449886b10ba) (w 0x912001c83b000a 0xa1400ec09f0a0a 0x1dbc23a88271556 0x840764023800a))) (q (q (w 0x1f8c18a84230052 0x7c4448087095e 0x5043fd8615154e 0xc0415882b50426) (w 0x274c55580271026 0x1dbc19b801d1416 0x84c022401d800a 0x1c45ea401f9636)) (q (w 0x6142d9826f09fe 0xc0418380850cc2 0x8f44a7825705aa 0x2b740b280548043) (w 0x8440982930b66 0x1fec00c804703a2 0x13415b8aab003e 0xcdc011801d024e))))) (q (q (q (q (w 0x24444a7876f0016 0xa0c391872b12a6 0x252c394867b0e62 0x162c39a85590e66) (w 0x4449886b10ba 0x3c001883b000a 0xf5200cc0170026 0x13cc0ee852b011a)) (q (w 0x2d432886370b66 0x2aac2e180ad010a 0x20ec3b78475104e 0x1f8c0bf8812803b) (w 0x22e2008c011152a 0x222200fc3910726 0x1d143fd801111ee 0x141404e801d003e))) (q (q (w 0x6401d88bf0a0e 0x244400b800b0006 0xa0c391872b12a6 0x1ca436d867b0e62) (w 0x21742c587350ab2 0x14000889310d6 0x5a001c00f0026 0x13c007c00300b6)) (q (w 0x622009c8930023 0x6601f82cb0592 0x1aac0bb817f0fc5 0x5cc2638517002a) (w 0x204c3fd8167152e 0xcac24c812900de 0x1cac4a989110026 0x163439889350e46)))) (q (q (q (w 0x217400580170006 0xc200ac00f0002 0x442e81090fe6 0x157c00684a0803b) (w 0xbac0e481810152 0xd941a488b50482 0x148400e8025057a 0x1cac4a9894f066e)) (q (w 0x1564394867b0e46 0xb5c42e876f0e6a 0x4c00a8889104e 0x42c687310506) (w 0x36007800b002e 0x2d9c16f80fb0d11 0x8cc131809b127a 0x86c15280cb0a06))) (q (q (w 0xff200ec001129e 0x7e12083cb013a 0x1414004822705c2 0x254c1c886d10aca) (w 0x1ca433d87230e56 0xa0c25783151356 0x7a004c58d0e62 0x1fcc0048025057a)) (q (w 0xc543fd801d1026 0x11c25789b1005e 0xcdc41382d7001a 0x254c4a780130812) (w 0x1cc414187230e56 0x2c2c687290cf6 0xc000885d0ede 0x3c00a8889002e)))))))) (q (q (q (q (w 0x26b422281b88013 0x254c488894f02fe 0x34419d8006801b 0x2e43f1814d0112) (w 0x22400d40078332 0x1c3fd89191496 0x204c54887f3004a 0xcdc29085230032)) (q (w 0x1cac4a98911129e 0x252c39889350e46 0x1dbc02c858d0e66 0x562003c88910ba) (w 0x158c2228a6b05c2 0x3419d86d10ac2 0x1e43f1817f135a 0x12bc18a80191026))) (q (q (w 0x544448009000e 0x164007876f10ba 0x254c488894f0026 0x1cc414187230e56) (w 0x42c687350ab2 0x1e00580170006 0x80c0204009809e 0xc003883b0b66)) (q (w 0x12001c009002e 0x15fc001c0030022 0x1bca004c04f000f 0x111451f400b800e) (w 0x8442dd8226801b 0x254c4a784a30942 0x3c01e822a801f 0x1c41d8a0b13de)))) (q (w 0x1644395891112a6 0x142c27385f10ab6 0x204c000885d0ede 0x2c004800313e2) (w 0x7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,213),(1,17047494777),(2,17046683768),(4,17047494783),(6,1531273906789720093),(18,61151708623725171578425162954159915012),(40,7220817619041424732943491440803844),(54,17114677368),(59,140202833567927),(62,2089050),(63,17114603701),(137,15101018203),(156,140203907621051),(227,140203236532411),(237,2089184),(278,17181794491),(294,17114234932),(296,140203505017057),(321,3481959),(324,1153061708514386107),(363,1612350795918270511),(415,886472674627851054566368518217),(428,140202833559735),(465,1540281106178695199),(571,1153061708313141463),(803,128657088274516),(829,3383607),(863,3481929),(877,3383639),(889,1917114),(910,140201558532283),(913,3481969),(1146,1540287703517159503),(1160,3416405),(1191,3416421),(1205,2916357),(1300,140202833797310),(1352,195720653479981),(1455,2080992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2105252 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (w 0x2d7c00180090009 0xa002c07f0007 0x16002800783b6 0x1bca004c5e30511) (w 0x2e0018251038e 0xe8c16b88f50049 0x20844328883067e 0x191c00685af1116)) (q (w 0x1afc14186db12d6 0x1ca44a789110e46 0x3e2c8872b0e62 0x400781390de5) (w 0x14001824d00fa 0x10343ee400f8016 0x14404e80a307fe 0x220c548824105ae))) (q (q (w 0x342d7888b1042 0xa0c33d896b0c8e 0x1cc4394894f1222 0xe3c1d685910e56) (w 0x1f400080090e3a 0x11940058005049a 0x28a415885e508ee 0x63798003001e)) (q (w 0x1608985e50459 0x6001807d0002 0xc000807706b1 0x1f4002800300da) (w 0x70006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u33 := (R u97 Z1640 97)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2105252 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4051,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1153 71),(R Z2222 u123 123),Z3325⟩,⟨⟨Z428,(R Z4146 u48 48),Z428,Z428⟩,Z1465,Z2434,Z3566⟩,⟨Z622,Z1693,(R u50 Z2754 50),Z3782⟩,⟨Z913,Z1926,(R u121 Z2942 121),Z3959⟩⟩,⟨⟨⟨Z187,Z4072,Z187,Z187⟩,Z1269,Z2266,Z3380⟩,⟨Z478,Z1512,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3615⟩,⟨(R u70 Z673 70),(R Z1769 u33 33),Z2812,Z3828⟩,⟨(R (R Z975 u28 28) u52 52),(R u71 Z1993 71),(R (R Z3100 u122 122) u123 123),Z3987⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4104,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R (R Z1345 u25 25) u28 28) u59 59),(R Z2328 u125 125),Z3432⟩,⟨(R (R Z526 u67 67) u73 73),(R u32 Z1543 32),(R Z2642 u123 123),Z3658⟩,⟨(R u71 Z726 71),(R (R Z1823 u44 44) u52 52),Z2840,Z3875⟩,⟨(R (R Z1053 u69 69) u81 81),Z2060,(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126),Z4007⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),(R Z4124 u48 48),(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,Z1411,Z2412,Z3500⟩,⟨Z569,(R u32 Z1589 32),(R Z2696 u114 114),Z3719⟩,⟨(R u50 Z849 50),Z1880,(R (R Z2880 u52 52) u64 64),Z3919⟩,⟨(R u70 Z1100 70),(R Z2167 u122 122),(R u126 Z3291 126),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4055 u48 48),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1163,Z2254,Z3333⟩,⟨⟨Z437,Z4157,Z437,Z437⟩,(R Z1477 u125 125),Z2471,Z3572⟩,⟨Z633,(R Z1715 u33 33),(R Z2777 u62 62),Z3787⟩,⟨Z924,(R u70 Z1947 70),Z3052,Z3969⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4078,(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),Z2273,Z3386⟩,⟨Z486,(R u126 Z1517 126),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3620⟩,⟨(R u7 Z688 7),Z1778,Z2817,Z3858⟩,⟨Z998,(R u71 Z2000 71),(R u61 (R u57 Z3116 57) 61),Z3993⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4109,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1362,(R (R Z2353 u48 48) u62 62),Z3437⟩,⟨Z538,Z1571,Z2678,Z3675⟩,⟨(R u71 Z732 71),Z1841,Z2845,Z3884⟩,⟨(R u6 Z1071 6),(R u121 Z2102 121),(R u61 Z3226 61),Z4013⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4129,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1421,Z2416,Z3508⟩,⟨Z577,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2723 u49 49),Z3735⟩,⟨(R u50 Z863 50),Z1886,Z2886,Z3929⟩,⟨(R u7 Z1116 7),Z2188,Z3296,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4060,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u32 Z1178 32),Z2258,Z3341⟩,⟨⟨Z459,Z4162,Z459,Z459⟩,Z1481,(R Z2484 u110 110),Z3578⟩,⟨(R u6 Z648 6),Z1730,(R u126 Z2793 126),Z3801⟩,⟨Z942,(R u7 Z1965 7),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3979⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4082 u48 48),(R u6 Z261 6),(R u6 Z261 6)⟩,Z1309,(R u61 Z2286 61),Z3403⟩,⟨Z495,Z1534,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3642⟩,⟨(R u7 Z701 7),(R u97 Z1786 97),Z2832,Z3862⟩,⟨Z1003,Z2005,(R u61 (R u57 Z3123 57) 61),Z3997⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4114,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1372 u123 123),Z2395,Z3470⟩,⟨(R (R Z553 u28 28) u44 44),Z1576,Z2682,Z3692⟩,⟨(R Z761 u48 48),Z1847,Z2850,Z3900⟩,⟨(R u6 Z1077 6),Z2135,Z3246,Z4018⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4135,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1426 u96 96),Z2421,Z3514⟩,⟨Z587,(R u97 (R u65 Z1673 65) 97),Z2733,Z3750⟩,⟨(R (R (R Z896 u66 66) u81 81) u114 114),(R u97 Z1895 97),Z2890,Z3940⟩,⟨(R u7 Z1130 7),(R (R Z2195 u44 44) u59 59),(R u126 Z3304 126),(R Z4040 u48 48)⟩⟩⟩,⟨⟨⟨⟨Z161,Z4066,Z161,Z161⟩,(R u121 Z1246 121),Z2262,Z3373⟩,⟨(R (R Z468 u66 66) u73 73),Z1487,(R u121 Z2525 121),Z3602⟩,⟨(R u70 Z661 70),Z1752,Z2807,Z3823⟩,⟨Z951,(R u7 Z1976 7),Z3096,Z3983⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4087,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1320 u122 122),(R (R Z2323 u110 110) u125 125),Z3422⟩,⟨Z510,(R u32 Z1538 32),Z2626,Z3651⟩,⟨(R u71 Z714 71),Z1800,Z2836,Z3866⟩,⟨Z1032,Z2042,(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126),Z4003⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4119,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1404,(R Z2406 u48 48),Z3491⟩,⟨Z560,(R Z1582 u96 96),Z2692,Z3712⟩,⟨(R Z791 u96 96),Z1851,Z2858,Z3909⟩,⟨(R u70 Z1093 70),Z2145,(R (R Z3259 u123 123) u125 125),(R Z4024 u48 48)⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),(R Z4141 u48 48),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1457,Z2427,Z3524⟩,⟨(R Z602 u5 5),(R u97 (R u65 Z1681 65) 97),(R Z2750 u125 125),Z3775⟩,⟨Z903,(R u6 Z1921 6),Z2908,Z3949⟩,⟨(R u71 Z1146 71),(R Z2217 u123 123),Z3318,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4052,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1155 71),Z2250,Z3326⟩,⟨⟨Z431,Z4153,Z431,Z431⟩,Z1468,Z2467,Z3568⟩,⟨(R (R Z627 u69 69) u73 73),(R u50 Z1705 50),(R u50 Z2759 50),Z3783⟩,⟨Z916,(R u70 Z1938 70),(R u121 Z2943 121),Z3961⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4073,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1286,Z2267,Z3382⟩,⟨Z480,Z1513,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3616⟩,⟨(R u70 Z676 70),(R u97 Z1774 97),Z2813,Z3829⟩,⟨(R (R Z976 u28 28) u52 52),(R u71 Z1994 71),(R (R Z3101 u122 122) u123 123),Z3988⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4105 u48 48),(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R (R Z1346 u25 25) u28 28) u59 59),Z2334,Z3433⟩,⟨Z527,(R u32 Z1544 32),(R Z2644 u123 123),Z3660⟩,⟨(R u71 Z727 71),(R (R Z1824 u44 44) u52 52),Z2841,Z3880⟩,⟨Z1057,(R u121 Z2093 121),(R u126 (R (R Z3210 u110 110) u122 122) 126),Z4008⟩⟩,⟨⟨⟨Z315,Z4126,Z315,Z315⟩,Z1415,Z2413,Z3501⟩,⟨Z572,(R u32 Z1601 32),(R Z2697 u114 114),Z3721⟩,⟨(R u50 Z854 50),Z1881,(R (R Z2881 u52 52) u64 64),Z3921⟩,⟨(R u70 Z1102 70),(R (R Z2168 u110 110) u122 122),(R u126 Z3292 126),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4057,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u32 Z1168 32),Z2255,Z3335⟩,⟨⟨Z440,Z4158,Z440,Z440⟩,(R Z1478 u125 125),Z2480,Z3574⟩,⟨(R u6 Z635 6),(R u97 Z1720 97),(R u126 Z2781 126),Z3789⟩,⟨Z929,(R u70 Z1950 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3971⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4079,(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R Z1295 u28 28) u58 58),Z2274,Z3388⟩,⟨Z487,(R u126 Z1525 126),Z2594,Z3633⟩,⟨(R u7 Z691 7),Z1780,Z2818,Z3859⟩,⟨Z1000,(R u71 Z2002 71),(R u61 (R u57 Z3117 57) 61),Z3994⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4110,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1365,Z2382,Z3441⟩,⟨(R (R Z550 u28 28) u44 44),Z1572,Z2679,Z3689⟩,⟨Z739,Z1842,Z2846,Z3886⟩,⟨(R u6 Z1073 6),(R u121 (R u97 Z2104 97) 121),(R u61 Z3227 61),Z4014⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4131,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1422 u96 96),Z2418,Z3509⟩,⟨Z578,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2727,Z3745⟩,⟨Z866,(R u97 Z1889 97),Z2887,Z3931⟩,⟨(R u7 Z1120 7),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3298,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4062,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u32 Z1181 32),Z2259,Z3352⟩,⟨⟨Z460,Z4164,Z460,Z460⟩,(R u32 Z1482 32),(R Z2485 u110 110),Z3579⟩,⟨(R u6 Z650 6),(R (R Z1745 u66 66) u114 114),(R u126 Z2794 126),Z3817⟩,⟨(R (R Z945 u67 67) u81 81),(R u7 Z1967 7),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3980⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4084,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1317 u122 122),(R Z2298 u41 41),Z3410⟩,⟨Z496,(R u32 Z1535 32),(R (R Z2617 u49 49) u52 52),Z3644⟩,⟨(R u7 Z703 7),Z1789,Z2833,Z3863⟩,⟨Z1004,Z2011,(R u61 (R u57 Z3124 57) 61),Z3998⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4115 u48 48),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1373 u123 123),Z2399,Z3472⟩,⟨Z554,Z1578,Z2683,Z3696⟩,⟨Z772,Z1848,Z2855,Z3903⟩,⟨(R u70 Z1086 70),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3247,Z4020⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4136,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1427 u96 96),Z2422,Z3515⟩,⟨Z590,(R u97 (R u65 Z1675 65) 97),Z2736,Z3756⟩,⟨Z898,Z1905,Z2896,Z3943⟩,⟨(R u71 Z1139 71),Z2201,Z3307,Z4042⟩⟩⟩,⟨⟨⟨⟨Z162,Z4068,Z162,Z162⟩,(R u121 Z1249 121),Z2263,Z3375⟩,⟨(R (R Z469 u66 66) u73 73),(R u32 Z1492 32),(R u121 (R u97 Z2528 97) 121),Z3611⟩,⟨(R u70 Z664 70),Z1754,Z2808,Z3825⟩,⟨Z952,(R u7 Z1977 7),Z3097,Z3984⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4089,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1321 u122 122),(R (R Z2325 u110 110) u125 125),Z3424⟩,⟨Z519,(R u32 Z1539 32),Z2627,Z3652⟩,⟨(R u71 Z720 71),Z1803,Z2837,Z3867⟩,⟨Z1039,Z2048,(R u126 (R (R Z3206 u122 122) u125 125) 126),Z4004⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4120,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1405,Z2409,Z3495⟩,⟨Z565,(R Z1583 u96 96),Z2693,Z3713⟩,⟨(R u1 Z795 1),Z1852,Z2859,Z3911⟩,⟨(R u70 Z1095 70),(R (R Z2164 u110 110) u122 122),(R (R Z3260 u123 123) u125 125),Z4026⟩⟩,⟨⟨⟨Z421,(R Z4142 u48 48),Z421,Z421⟩,Z1459,Z2430,Z3525⟩,⟨Z609,(R u97 (R u65 Z1682 65) 97),(R Z2751 u125 125),Z3776⟩,⟨Z905,(R u6 Z1923 6),Z2909,Z3951⟩,⟨(R u71 Z1148 71),(R Z2219 u123 123),Z3319,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4053,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u71 Z1156 71),Z2252,Z3328⟩,⟨⟨Z433,Z4154,Z433,Z433⟩,Z1471,Z2468,Z3569⟩,⟨(R (R Z628 u69 69) u73 73),(R u50 Z1707 50),(R u50 Z2765 50),Z3784⟩,⟨Z919,(R u70 Z1941 70),(R u121 Z2944 121),(R Z3963 u48 48)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4074,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),Z2268,Z3384⟩,⟨Z481,(R u126 Z1514 126),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3617⟩,⟨(R Z682 u110 110),(R u97 Z1775 97),Z2814,Z3830⟩,⟨(R (R Z977 u28 28) u52 52),(R u71 Z1997 71),(R (R Z3102 u122 122) u123 123),Z3991⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z4107,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R (R Z1347 u28 28) u59 59),Z2336,Z3434⟩,⟨Z528,Z1552,(R Z2645 u123 123),Z3661⟩,⟨(R u71 Z729 71),(R (R Z1825 u44 44) u52 52),Z2843,Z3881⟩,⟨(R u6 Z1063 6),(R u121 Z2096 121),Z3211,Z4009⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4127,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1416,Z2414,Z3505⟩,⟨Z574,(R u32 (R Z1608 u28 28) 32),(R Z2699 u114 114),Z3722⟩,⟨(R u50 Z858 50),(R u97 Z1883 97),(R (R Z2884 u52 52) u64 64),(R Z3923 u48 48)⟩,⟨(R u70 Z1103 70),(R (R Z2169 u110 110) u122 122),(R u126 Z3293 126),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4058,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u32 Z1172 32),Z2256,Z3337⟩,⟨⟨Z442,Z4159,Z442,Z442⟩,(R Z1479 u125 125),(R Z2482 u110 110),Z3575⟩,⟨(R u6 Z644 6),(R u97 Z1721 97),(R u126 Z2787 126),Z3791⟩,⟨Z931,(R Z1952 u110 110),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3973⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4080,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1296,Z2276,Z3390⟩,⟨Z490,(R u126 Z1526 126),Z2613,Z3639⟩,⟨(R u7 Z694 7),(R u97 Z1783 97),Z2823,Z3860⟩,⟨Z1001,(R u71 Z2003 71),(R u61 (R u57 Z3118 57) 61),Z3995⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4112,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1370 u123 123),Z2393,Z3445⟩,⟨(R (R Z551 u28 28) u44 44),Z1573,Z2680,Z3690⟩,⟨(R u32 Z745 32),Z1844,Z2847,Z3895⟩,⟨(R u6 Z1074 6),(R u121 (R u97 Z2107 97) 121),(R (R Z3236 u59 59) u64 64),Z4015⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4132 u48 48),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1423 u96 96),Z2419,Z3510⟩,⟨Z579,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2729,Z3746⟩,⟨Z882,(R u97 Z1890 97),Z2888,Z3933⟩,⟨(R u7 Z1127 7),(R (R (R Z2193 u41 41) u44 44) u59 59),(R u126 Z3301 126),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4063,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1196,Z2260,Z3353⟩,⟨⟨Z463,Z4166,Z463,Z463⟩,(R u32 Z1483 32),Z2486,Z3589⟩,⟨(R u6 Z651 6),Z1746,(R Z2802 u114 114),Z3818⟩,⟨(R (R Z947 u67 67) u81 81),(R u7 Z1968 7),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3981⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4085,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1318 u122 122),Z2315,Z3413⟩,⟨Z506,(R u32 Z1536 32),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3645⟩,⟨(R u7 Z704 7),(R Z1797 u67 67),Z2834,Z3864⟩,⟨(R Z1025 u5 5),Z2023,(R (R u61 Z3129 61) u62 62),(R Z3999 u48 48)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4117,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1374 u123 123),Z2401,Z3488⟩,⟨Z556,Z1579,Z2690,Z3707⟩,⟨Z778,Z1849,Z2856,Z3905⟩,⟨(R u70 Z1089 70),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3257,Z4021⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4137,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1428,Z2424,Z3517⟩,⟨Z599,(R u97 (R u65 Z1676 65) 97),(R Z2747 u125 125),Z3757⟩,⟨Z900,(R u6 Z1918 6),Z2897,Z3945⟩,⟨(R u71 Z1142 71),Z2203,(R Z3315 u96 96),Z4043⟩⟩⟩,⟨⟨⟨⟨Z163,(R Z4069 u48 48),Z163,Z163⟩,(R u121 Z1255 121),Z2264,Z3376⟩,⟨Z474,(R u32 Z1493 32),(R u121 (R u97 Z2531 97) 121),Z3613⟩,⟨(R u70 Z667 70),Z1763,Z2809,Z3826⟩,⟨Z963,(R u7 Z1978 7),Z3098,Z3985⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4102,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1322,(R (R Z2326 u110 110) u125 125),Z3425⟩,⟨(R (R Z521 u67 67) u73 73),(R u32 Z1540 32),Z2639,Z3653⟩,⟨(R u71 Z721 71),Z1812,Z2838,Z3868⟩,⟨Z1045,Z2054,(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126),Z4005⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4122,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1409,Z2410,Z3496⟩,⟨Z567,(R Z1584 u96 96),(R Z2694 u114 114),Z3716⟩,⟨(R u1 Z798 1),(R (R Z1874 u5 5) u33 33),Z2862,Z3915⟩,⟨(R u70 Z1097 70),(R Z2165 u110 110),(R Z3261 u125 125),Z4027⟩⟩,⟨⟨⟨Z424,(R Z4143 u48 48),Z424,Z424⟩,Z1460,Z2432,Z3563⟩,⟨Z610,(R u97 (R u65 Z1684 65) 97),(R Z2752 u125 125),Z3778⟩,⟨Z907,(R u6 Z1924 6),Z2910,Z3955⟩,⟨(R u71 Z1150 71),(R Z2220 u123 123),Z3320,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4054,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1158,Z2253,Z3331⟩,⟨⟨Z434,Z4155,Z434,Z434⟩,(R Z1476 u125 125),Z2469,Z3570⟩,⟨(R (R Z632 u69 69) u73 73),(R u50 Z1710 50),(R u50 Z2766 50),Z3786⟩,⟨Z921,(R u70 Z1944 70),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3967⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4076,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),Z2269,Z3385⟩,⟨Z484,(R u126 Z1516 126),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3619⟩,⟨Z686,Z1777,Z2815,Z3854⟩,⟨Z986,(R u71 Z1999 71),(R Z3103 u123 123),Z3992⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4108,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1359,(R (R Z2352 u48 48) u62 62),Z3436⟩,⟨Z532,Z1560,(R Z2646 u123 123),Z3665⟩,⟨(R u71 Z730 71),Z1837,Z2844,Z3883⟩,⟨(R u6 Z1069 6),(R u121 (R u97 Z2098 97) 121),(R u61 Z3225 61),Z4010⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4128,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1417,Z2415,Z3506⟩,⟨Z575,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2700,Z3724⟩,⟨(R u50 Z860 50),(R u97 Z1884 97),(R (R Z2885 u52 52) u64 64),Z3927⟩,⟨Z1110,Z2170,Z3295,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4059,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u32 Z1174 32),Z2257,Z3339⟩,⟨⟨Z443,Z4161,Z443,Z443⟩,(R Z1480 u125 125),(R Z2483 u110 110),Z3577⟩,⟨(R u6 Z647 6),(R u97 Z1724 97),(R u126 Z2788 126),Z3792⟩,⟨Z933,Z1958,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3977⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4081,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1307,(R u61 Z2279 61),Z3401⟩,⟨Z493,(R Z1528 u96 96),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3641⟩,⟨(R u7 Z695 7),(R u97 Z1784 97),Z2824,Z3861⟩,⟨Z1002,(R u71 Z2004 71),(R u61 (R u57 Z3122 57) 61),Z3996⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4113,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1371 u123 123),Z2394,Z3469⟩,⟨(R (R Z552 u28 28) u44 44),Z1575,Z2681,Z3691⟩,⟨(R u32 Z751 32),Z1846,Z2849,Z3899⟩,⟨(R u6 Z1076 6),Z2117,Z3245,Z4017⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4134,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1424 u96 96),Z2420,Z3512⟩,⟨Z580,(R u97 (R u65 Z1670 65) 97),Z2730,Z3749⟩,⟨(R (R (R Z894 u66 66) u81 81) u114 114),Z1892,Z2889,Z3937⟩,⟨(R u7 Z1129 7),(R (R (R Z2194 u41 41) u44 44) u59 59),(R u126 Z3302 126),Z4039⟩⟩⟩,⟨⟨⟨⟨Z141,Z4065,Z141,Z141⟩,(R Z1213 u96 96),Z2261,Z3372⟩,⟨Z466,(R u32 Z1484 32),(R Z2487 u110 110),Z3591⟩,⟨(R u6 Z653 6),Z1751,Z2806,Z3820⟩,⟨(R (R Z950 u67 67) u81 81),(R u7 Z1971 7),Z3095,Z3982⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4086,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1319 u122 122),Z2317,Z3415⟩,⟨Z507,(R u32 Z1537 32),Z2621,Z3649⟩,⟨(R u7 Z706 7),Z1799,Z2835,Z3865⟩,⟨(R Z1027 u5 5),(R Z2033 u48 48),(R u126 Z3199 126),(R Z4000 u48 48)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4118,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1403,(R Z2404 u48 48),Z3489⟩,⟨Z557,(R Z1581 u96 96),Z2691,Z3708⟩,⟨(R Z786 u96 96),Z1850,Z2857,Z3907⟩,⟨(R u70 Z1091 70),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R Z3258 u123 123) u125 125),Z4023⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4139,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1449 u25 25),Z2425,Z3521⟩,⟨(R Z601 u5 5),(R u97 (R u65 Z1679 65) 97),(R Z2748 u125 125),Z3763⟩,⟨Z902,(R u6 Z1920 6),Z2907,Z3947⟩,⟨(R u71 Z1144 71),Z2214,Z3317,Z4044⟩⟩⟩,⟨⟨⟨⟨Z164,Z4071,Z164,Z164⟩,(R (R Z1263 u73 73) u81 81),Z2265,Z3378⟩,⟨Z477,(R Z1506 u62 62),(R u50 Z2560 50),Z3614⟩,⟨(R u70 Z670 70),(R Z1768 u33 33),Z2811,Z3827⟩,⟨(R (R Z973 u28 28) u52 52),(R u71 Z1991 71),(R (R Z3099 u122 122) u123 123),Z3986⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4103,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R (R Z1344 u25 25) u28 28) u59 59),(R (R Z2327 u110 110) u125 125),Z3427⟩,⟨(R (R Z522 u67 67) u73 73),(R u32 Z1541 32),(R Z2641 u123 123),Z3656⟩,⟨(R u71 Z723 71),(R (R Z1820 u44 44) u52 52),Z2839,Z3872⟩,⟨(R (R Z1051 u69 69) u81 81),Z2059,(R u126 (R (R Z3208 u110 110) u125 125) 126),Z4006⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4123,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1410,Z2411,Z3498⟩,⟨Z568,(R Z1585 u96 96),(R Z2695 u114 114),Z3718⟩,⟨Z845,(R (R Z1878 u5 5) u33 33),Z2863,Z3917⟩,⟨(R u70 Z1099 70),(R (R Z2166 u110 110) u122 122),(R (R Z3263 u123 123) u125 125),Z4028⟩⟩,⟨⟨⟨Z425,(R Z4144 u48 48),Z425,Z425⟩,Z1462,Z2433,Z3564⟩,⟨Z616,(R u97 Z1687 97),Z2753,Z3780⟩,⟨Z911,(R u6 Z1925 6),Z2911,Z3957⟩,⟨(R u71 Z1152 71),(R Z2221 u123 123),Z3321,Z4049⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
