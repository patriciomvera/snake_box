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
private def s2105252 : Store4 := (node (node (node (node (node (node (lf 1161964988953313284) (lf 16107315312) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 3288719403) (lf 188022797295686) (lf 141304358887647)) (node (node (lf 29139004497941) (lf 15034024008) (lf 29139004497941) (lf 29139004497941)) (lf 136901614280857) (lf 123710025195727) (lf 3162395)) (node (lf 2214830107) (lf 175926021586976) (lf 1117024664621465768) (lf 3539273)) (node (lf 56628540153895) (lf 120410416455883) (lf 8855513644349823500462) (lf 3359103))) (node (node (node (lf 109961364504713) (lf 139648178307096) (lf 109961364504713) (lf 109961364504713)) (lf 1450033) (lf 123709622509781) (lf 17249018081)) (node (node (lf 30238650343447) (lf 126458199326806) (lf 30238650343447) (lf 30238650343447)) (lf 855787295844155546) (lf 9371954918371161129118) (lf 3408169)) (node (lf 2214846487) (lf 116561924391109) (lf 1062978719843958954) (lf 3490135)) (node (lf 26940786663461) (lf 13758980293) (lf 141303419363561) (lf 14630469637))) (node (node (node (lf 1679533) (lf 117659824472116) (lf 1679533) (lf 1679533)) (lf 33538661720085) (lf 136904298930377) (lf 3547567)) (node (node (lf 1253401) (lf 128658296356966) (lf 1253401) (lf 1253401)) (lf 12685058221) (lf 7315431461) (lf 3359031)) (node (lf 14966841503) (lf 127008023109831) (lf 62129856929895) (lf 3359079)) (node (lf 8560118009301034107016) (lf 13893198023) (lf 3080313) (lf 14630469639))) (node (node (node (lf 139273) (lf 131953610063926) (lf 139273) (lf 139273)) (lf 1396149973036613654) (lf 122060489179290) (lf 3326223)) (node (lf 7969822186296669536392) (lf 105015911309471) (lf 1071984270166999238) (lf 3522881)) (node (lf 1466535) (lf 128107668906183) (lf 132507192090831) (lf 3457393)) (node (lf 3288703013) (lf 14430150867) (lf 876635) (lf 12483436602)))) (node (node (node (node (lf 565253) (lf 17046839422) (lf 565253) (lf 565253)) (lf 7449468967) (lf 122610110882003) (lf 140754603065566)) (node (node (lf 83417800140907063963435012) (lf 136352864600136) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1116994424628740248) (lf 140202833862871) (lf 3211553)) (node (lf 4093878293) (lf 1613893) (lf 1925227) (lf 3178833)) (node (lf 10847144912193109417990) (lf 119860593524939) (lf 1974385) (lf 3539327))) (node (node (node (lf 630801) (lf 116559507521576) (lf 630801) (lf 630801)) (lf 7583703085) (lf 123709622509769) (lf 3162371)) (node (node (lf 47830836371475) (lf 139652339056726) (lf 47830836371475) (lf 47830836371475)) (lf 4094124085) (lf 123710025179297) (lf 3522857)) (node (lf 4228112407) (lf 47834058006599) (lf 62129722712109) (lf 3342685)) (node (lf 1333091880732508168) (lf 15906480325) (lf 9445818464107210014896) (lf 16107044869))) (node (node (node (lf 647185) (lf 128654940913716) (lf 647185) (lf 647185)) (lf 1387141674136010772) (lf 9150593986187843240088) (lf 3293449)) (node (node (lf 1261025489527685140) (lf 131957099724906) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 4228341815) (lf 195720318058532) (lf 3506487)) (node (lf 2214830105) (lf 1646665) (lf 69826572574823) (lf 3506535)) (node (lf 129204361732267) (lf 16040714439) (lf 141303956185305) (lf 16107044871))) (node (node (node (lf 1187977) (lf 116560715481146) (lf 1187977) (lf 1187977)) (lf 855785096552530070) (lf 51133398294557) (lf 3195157)) (node (lf 50029725442067) (lf 140200551833775) (lf 1071983720075411622) (lf 3195205)) (node (lf 1351717) (lf 128107668906181) (lf 132507192058031) (lf 3408249)) (node (lf 7315234853) (lf 1744981) (lf 17248919741) (lf 14228267092)))) (node (node (node (node (lf 581639) (lf 109961363914776) (lf 581639) (lf 581639)) (lf 16040468655) (lf 122609976631447) (lf 140203706269886)) (node (node (lf 117110136316053) (lf 15034122324) (lf 117110136316053) (lf 117110136316053)) (lf 4228341787) (lf 122610245099727) (lf 3227941)) (node (lf 10537361557) (lf 5167980613) (lf 131407546245291) (lf 3375445)) (node (lf 100617059377319) (lf 5436448843) (lf 1657386792662171696) (lf 10200743941))) (node (node (node (lf 630813) (lf 128654135607336) (lf 630813) (lf 630813)) (lf 1080961229026328720) (lf 119311441666201) (lf 3227907)) (node (node (lf 84023517438318590189256710) (lf 131956025983066) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4094074925) (lf 1013431976446263456) (lf 3326251)) (node (lf 10805829783) (lf 56630151012419) (lf 13429734148749316948012) (lf 3342687)) (node (lf 128104984289445) (lf 6376005711) (lf 9445818463007429755056) (lf 10200743943))) (node (node (node (lf 1302673) (lf 102266795671606) (lf 1302673) (lf 1302673)) (lf 846777897163571348) (lf 1794139) (lf 3260685)) (node (node (lf 88520954929301) (lf 139654083887216) (lf 88520954929301) (lf 88520954929301)) (lf 4228309039) (lf 196819964190758) (lf 3440955)) (node (lf 123705863938201) (lf 1477224663142154308) (lf 69826572574767) (lf 3342701)) (node (lf 12550791339) (lf 62127843418185) (lf 140754200363224) (lf 10201735192))) (node (node (node (lf 1543675923) (lf 126456320278586) (lf 1543675923) (lf 1543675923)) (lf 101717107974313) (lf 52232909938767) (lf 3211543)) (node (lf 102815008792731) (lf 1144019321196298398) (lf 136904835915977) (lf 3211591)) (node (lf 10773132750418941878276) (lf 7969930299079227113608) (lf 131407411994831) (lf 3506553)) (node (lf 15906218155) (lf 186922681532436) (lf 17181802684) (lf 14630920282)))) (node (node (node (node (lf 79791760533807327459983364) (lf 126454038577176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819226791) (lf 999917878962176150) (lf 141304358969585)) (node (node (lf 116560313417877) (lf 136353669906516) (lf 116560313417877) (lf 116560313417877)) (lf 103916399583387) (lf 140202699612319) (lf 3227943)) (node (lf 12684861589) (lf 117111747322053) (lf 131407411765419) (lf 3359063)) (node (lf 15503581351) (lf 6241755205) (lf 132507192107241) (lf 12482723845))) (node (node (node (lf 1417361) (lf 100067638165556) (lf 1417361) (lf 1417361)) (lf 12550856883) (lf 123709622493337) (lf 3416479)) (node (node (lf 118209782210711) (lf 15705309290) (lf 118209782210711) (lf 118209782210711)) (lf 103916399665309) (lf 1153045214162190496) (lf 3424565)) (node (lf 12819095707) (lf 98531217785703672605851654) (lf 16175177933) (lf 3424613)) (node (lf 8560118009301034123428) (lf 7449862223) (lf 15168323762) (lf 12482723847))) (node (node (node (lf 1695903) (lf 119858981978166) (lf 1695903) (lf 1695903)) (lf 1499191) (lf 122610245001371) (lf 3211535)) (node (lf 101715094446217) (lf 8523341855) (lf 128108608643271) (lf 3375425)) (node (lf 1400997) (lf 128106595147973) (lf 69826438291503) (lf 3342703)) (node (lf 1053944579064430763) (lf 132506252353737) (lf 1153058409375531192) (lf 12080783412))) (node (node (node (lf 29138736029715) (lf 139650460008506) (lf 29138736029715) (lf 29138736029715)) (lf 136901614297257) (lf 69825364418591) (lf 3408153)) (node (lf 102265185861787) (lf 4094042145) (lf 136905372803241) (lf 3375433)) (node (lf 98967590600869) (lf 8560262142083443753096) (lf 140203773452495) (lf 3195259)) (node (lf 12684992677) (lf 117112082825364) (lf 8523735135) (lf 15436226662))))) (node (node (node (node (node (lf 73733) (lf 16643981329) (lf 73733) (lf 73733)) (lf 3288719399) (lf 188022797295638) (lf 141304358887615)) (node (node (lf 46731190542357) (lf 126457259802696) (lf 46731190542357) (lf 46731190542357)) (lf 136901614182553) (lf 140202833862875) (lf 3244315)) (node (lf 2214830101) (lf 175925887369248) (lf 1080992019110232232) (lf 3162443)) (node (lf 56628540203047) (lf 129206509478091) (lf 9372026984762365821102) (lf 3383707))) (node (node (node (lf 109962438246537) (lf 98967321215016) (lf 109962438246537) (lf 109962438246537)) (lf 3288719401) (lf 119311441764553) (lf 17248952545)) (node (node (lf 47830836387863) (lf 128657222615126) (lf 47830836387863) (lf 47830836387863)) (lf 846779546229620890) (lf 9371954918370892693662) (lf 3424553)) (node (lf 4228128799) (lf 1630279) (lf 1071985919098699946) (lf 3539287)) (node (lf 26940786647049) (lf 15906480331) (lf 141303419347177) (lf 1835013))) (node (node (node (lf 112161730035856) (lf 119858847760436) (lf 112161730035856) (lf 112161730035856)) (lf 169328817643556) (lf 123709622395033) (lf 3383707)) (node (node (lf 18143619768341) (lf 131956831289446) (lf 18143619768341) (lf 18143619768341)) (lf 12685058205) (lf 23891640388) (lf 3408183)) (node (lf 8191210140627843104918) (lf 117661570236615) (lf 69826572574827) (lf 3408231)) (node (lf 1400875) (lf 14966972619) (lf 3080313) (lf 1835015))) (node (node (node (lf 270353) (lf 136351656640566) (lf 270353) (lf 270353)) (lf 105015777091735) (lf 120410617757850) (lf 3358995)) (node (lf 7969822190145161576584) (lf 140200551866551) (lf 1071984270166999206) (lf 3547567)) (node (lf 1859751) (lf 119310502125705) (lf 132507192090799) (lf 3482023)) (node (lf 4094042157) (lf 14698586323) (lf 876603) (lf 13422362641)))) (node (node (node (node (lf 73735) (lf 92369177608216) (lf 73735) (lf 73735)) (lf 7449600047) (lf 119311441748167) (lf 140754603065534)) (node (node (lf 83418980732527781374738436) (lf 139651399532616) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1116994424628641944) (lf 123710025162911) (lf 3277089)) (node (lf 6241361941) (lf 4899512387) (lf 13355938164705535279146) (lf 3244369)) (node (lf 11745435815) (lf 128656686547147) (lf 62129856946257) (lf 57349))) (node (node (node (lf 237573) (lf 117659019165736) (lf 237573) (lf 237573)) (lf 7583703081) (lf 136904298930391) (lf 3187075)) (node (node (lf 47832446984211) (lf 15034171482) (lf 47832446984211) (lf 47832446984211)) (lf 4094124077) (lf 141302345490641) (lf 3162411)) (node (lf 6375596055) (lf 56630151028807) (lf 7315742797) (lf 3162463)) (node (lf 1333091880732491784) (lf 1062963875027697860) (lf 8892402629997261095088) (lf 16643981317))) (node (node (node (lf 385055) (lf 131953475846196) (lf 385055) (lf 385055)) (lf 103916265447603) (lf 9150562459341049888920) (lf 3178765)) (node (node (lf 1261021641035644936) (lf 136355146301546) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4228341807) (lf 195720318058532) (lf 3522871)) (node (lf 10625473221738958618640) (lf 44535120453701) (lf 62129856897103) (lf 3539303)) (node (lf 12550774955) (lf 16040845519) (lf 141303956185273) (lf 16643981319))) (node (node (node (lf 1319057) (lf 117660227125306) (lf 1319057) (lf 1319057)) (lf 828762948696850582) (lf 1567303803656110108) (lf 3227925)) (node (lf 50031738724379) (lf 140200551833759) (lf 136905372803303) (lf 3293509)) (node (lf 3020234789) (lf 128106595131529) (lf 140203907735759) (lf 3424633)) (node (lf 7315365933) (lf 51132995510293) (lf 2097388) (lf 14362001425)))) (node (node (node (node (lf 1122313) (lf 116558433779736) (lf 1122313) (lf 1122313)) (lf 11745452199) (lf 122609976533143) (lf 17249067257)) (node (node (lf 117110136348821) (lf 126458065109076) (lf 117110136348821) (lf 117110136348821)) (lf 11584834534455803985946) (lf 140202699612375) (lf 3309861)) (node (lf 12684861595) (lf 5704851525) (lf 130307900334283) (lf 3391829)) (node (lf 127005338443943) (lf 5436448837) (lf 13577312605488510795824) (lf 11274616837))) (node (node (node (lf 630829) (lf 131952670539816) (lf 630829) (lf 630829)) (lf 12282405043) (lf 136903762043033) (lf 3293443)) (node (node (lf 100615985504407) (lf 136354072559706) (lf 100615985504407) (lf 100615985504407)) (lf 4094074909) (lf 1153045214564909216) (lf 3178801)) (node (lf 12819112095) (lf 56630687883331) (lf 16175177963) (lf 3514795)) (node (lf 128105521160357) (lf 7449747535) (lf 1859795) (lf 11274616839))) (node (node (node (lf 1433745) (lf 109963377180726) (lf 1433745) (lf 1433745)) (lf 828761849185206420) (lf 6376104027) (lf 3293453)) (node (node (lf 101715094462613) (lf 139654620758136) (lf 101715094462613) (lf 101715094462613)) (lf 4228309023) (lf 1612349146650951718) (lf 3277117)) (node (lf 725166411895472272) (lf 1477220814650114056) (lf 69826438324327) (lf 3162479)) (node (lf 15772016811) (lf 12396576851988690042896) (lf 140754200363192) (lf 11274616849))) (node (node (node (lf 1812111379) (lf 128655343566906) (lf 1812111379) (lf 1812111379)) (lf 101717107974297) (lf 69825364451415) (lf 3227927)) (node (lf 120407194837147) (lf 1144019321196232862) (lf 136904835915945) (lf 3227975)) (node (lf 12148088997) (lf 8560226109437932765320) (lf 131407411994799) (lf 3539321)) (node (lf 11879686309) (lf 118761551708356) (lf 1933500) (lf 1835025)))) (node (node (node (node (lf 79791760605864921497911300) (lf 128653061865496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040452263) (lf 972895731106496662) (lf 141304358969569)) (node (node (lf 1237015) (lf 139652204838996) (lf 1237015) (lf 1237015)) (lf 105015911211163) (lf 140202699579599) (lf 3309863)) (node (lf 846764701413228692) (lf 13691846853) (lf 1071986469458690250) (lf 3408215)) (node (lf 15503646887) (lf 7315497029) (lf 141303419363565) (lf 13422362629))) (node (node (node (lf 1679505) (lf 102266661453876) (lf 1679505) (lf 1679505)) (lf 1499315) (lf 136903762026697) (lf 3449251)) (node (node (lf 100066162573463) (lf 16107962480) (lf 100066162573463) (lf 100066162573463)) (lf 12685107381) (lf 15772475619) (lf 3473717)) (node (lf 14966579355) (lf 118211393167559) (lf 16175177901) (lf 3457381)) (node (lf 8560081976655523119240) (lf 14027448519) (lf 2039929) (lf 13422362631))) (node (node (node (lf 1695919) (lf 15033876534) (lf 1695919) (lf 1695919)) (lf 170428463505446) (lf 120410684874907) (lf 3244303)) (node (lf 119307280490633) (lf 69823216672815) (lf 131407277777095) (lf 3408193)) (node (lf 1466533) (lf 110514274869385) (lf 110621361574202983892762670) (lf 3375473)) (node (lf 1417261) (lf 8265082710607389065360) (lf 1040491) (lf 12214255633))) (node (node (node (lf 46730922074131) (lf 116561655005256) (lf 46730922074131) (lf 46730922074131)) (lf 136901614297241) (lf 12913148743045081579550) (lf 3424537)) (node (lf 119857371906203) (lf 1441185969645944864) (lf 132506789159081) (lf 3408201)) (node (lf 1368103) (lf 1663051) (lf 140203773452463) (lf 3219847)) (node (lf 15906218149) (lf 118761551593620) (lf 8523735103) (lf 15704342545))))) (node (node (node (node (node (lf 172037) (lf 16644186232) (lf 172037) (lf 172037)) (lf 7449485359) (lf 188022327394326) (lf 141304358756543)) (node (node (lf 46732801155093) (lf 128656283091016) (lf 46732801155093) (lf 46732801155093)) (lf 833265998702641304) (lf 123710025195679) (lf 3277083)) (node (lf 4093911069) (lf 4765294659) (lf 1117020816129196200) (lf 3244363)) (node (lf 10846928735012546469894) (lf 129207314784459) (lf 9372026984762097385646) (lf 3441023))) (node (node (node (lf 237585) (lf 100066832859176) (lf 237585) (lf 237585)) (lf 7583703087) (lf 136903762043093) (lf 141303956250849)) (node (node (lf 47832447000599) (lf 131955757547606) (lf 47832447000599) (lf 47832447000599)) (lf 855786745484361882) (lf 9371950412022486253726) (lf 3457321)) (node (lf 6375612447) (lf 47833655337027) (lf 1941613) (lf 3244381)) (node (lf 1333091880732508196) (lf 14027432133) (lf 132507057856721) (lf 15435874309))) (node (node (node (lf 253969) (lf 15033860148) (lf 253969) (lf 253969)) (lf 169328817643540) (lf 136904298930329) (lf 3211529)) (node (node (lf 18143619768329) (lf 136354877866086) (lf 18143619768329) (lf 18143619768329)) (lf 851282596235411612) (lf 23891640356) (lf 3424567)) (node (lf 1318945) (lf 126457663258823) (lf 62129856929871) (lf 3424615)) (node (lf 1342104577880981547) (lf 16040714443) (lf 3080313) (lf 15435874311))) (node (node (node (lf 401425) (lf 139650191573046) (lf 401425) (lf 401425)) (lf 105015642742935) (lf 999919527894007962) (lf 3391763)) (node (lf 7969822190145161560200) (lf 140200551866543) (lf 1044962122311188646) (lf 3391811)) (node (lf 1859755) (lf 128106595147913) (lf 140203907735783) (lf 3252619)) (node (lf 7315267629) (lf 14698602707) (lf 745531) (lf 13422960712)))) (node (node (node (node (lf 188423) (lf 100065759117336) (lf 188423) (lf 188423)) (lf 11879702699) (lf 122610110881991) (lf 140754602934462)) (node (node (lf 99516339658901) (lf 117661971955796) (lf 99516339658901) (lf 99516339658901)) (lf 1116994424494424216) (lf 140202833862863) (lf 3178789)) (node (lf 6241624093) (lf 5167947843) (lf 131407546245347) (lf 3260753)) (node (lf 12282306727) (lf 128657491869899) (lf 62129856946225) (lf 139269))) (node (node (node (lf 368645) (lf 119858042454056) (lf 368645) (lf 368645)) (lf 91882494582086001678942224) (lf 123709622509721) (lf 3195139)) (node (node (lf 47832447049751) (lf 126458467762266) (lf 47832447049751) (lf 47832447049751)) (lf 4094124061) (lf 141302345375905) (lf 3244331)) (node (lf 6375858207) (lf 56630687899719) (lf 7584194637) (lf 3211615)) (node (lf 128104447402149) (lf 1695823) (lf 9445818464107209818288) (lf 17046683653))) (node (node (node (lf 647215) (lf 136351522422836) (lf 647215) (lf 647215)) (lf 103916265447573) (lf 9150593986187843141784) (lf 3195149)) (node (node (lf 1261025489527685128) (lf 139653681234026) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 4228341791) (lf 1892455) (lf 3359035)) (node (lf 123705863954589) (lf 40136939708425) (lf 62129856897071) (lf 3359083)) (node (lf 15772000427) (lf 8781650092566125297862) (lf 141303956054201) (lf 17046683655))) (node (node (node (lf 1450129) (lf 119859250413626) (lf 1450129) (lf 1450129)) (lf 855785096552431766) (lf 1567303803656044572) (lf 3277077)) (node (lf 50031738707987) (lf 860289795624386718) (lf 132506789404873) (lf 3342661)) (node (lf 3557105701) (lf 128107668971721) (lf 140203907735727) (lf 3449251)) (node (lf 11879686315) (lf 186923151433796) (lf 17181802684) (lf 14362484822)))) (node (node (node (node (lf 40134926082057) (lf 119856968712216) (lf 40134926082057) (lf 40134926082057)) (lf 12819226795) (lf 999917878962176198) (lf 17249067249)) (node (node (lf 98966516727957) (lf 128657088397396) (lf 98966516727957) (lf 98966516727957)) (lf 105016045559963) (lf 122610245099679) (lf 3162407)) (node (lf 10805813397) (lf 5704884293) (lf 130307900137643) (lf 3473749)) (node (lf 127005875314855) (lf 6241787981) (lf 1657386792661942320) (lf 12080021509))) (node (node (node (lf 9887797121271134814212) (lf 136350717116456) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12550840499) (lf 123709622493385) (lf 3318163)) (node (node (lf 118208171548823) (lf 139652607492186) (lf 118208171548823) (lf 118208171548823)) (lf 11658617006051033448476) (lf 1153045214564843680) (lf 3375413)) (node (lf 14966595743) (lf 56630687948871) (lf 15906726093) (lf 3375461)) (node (lf 128105521225897) (lf 6375989319) (lf 1859763) (lf 12080021511))) (node (node (node (lf 1695889) (lf 116560447045686) (lf 1695889) (lf 1695889)) (lf 846776247694688404) (lf 6241869851) (lf 3326221)) (node (lf 88520954912905) (lf 8523341879) (lf 196819494158374) (lf 3309887)) (node (lf 1008894837821505680) (lf 1477224663142154248) (lf 61030076833871) (lf 3211631)) (node (lf 129205167055019) (lf 123709085573321) (lf 140754200232120) (lf 11275477032))) (node (node (node (lf 1234000593027235859) (lf 131953878499386) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 136901614297269) (lf 52232909938719) (lf 3277079)) (node (lf 120409073885339) (lf 1144019320927797406) (lf 128108608430249) (lf 3293511)) (node (lf 12148121765) (lf 8560262138234951729288) (lf 140203773485263) (lf 3162491)) (node (lf 12685025453) (lf 118761551708308) (lf 17181802684) (lf 1835153)))) (node (node (node (node (lf 110512261243017) (lf 131951596797976) (lf 110512261243017) (lf 110512261243017)) (lf 16040583343) (lf 999917878962077846) (lf 141304358904033)) (node (node (lf 30238247673875) (lf 119861129461846) (lf 30238247673875) (lf 30238247673875)) (lf 855787295844221098) (lf 140202699579551) (lf 3326247)) (node (lf 1302559) (lf 14228717765) (lf 1071986469458690218) (lf 3424599)) (node (lf 127005875364007) (lf 7315628109) (lf 132507192107217) (lf 14227767301))) (node (node (node (lf 1417373) (lf 109963242962996) (lf 1417373) (lf 1417373)) (lf 1532083) (lf 119311307448473) (lf 3482023)) (node (node (lf 117658348617879) (lf 16644833400) (lf 117658348617879) (lf 117658348617879)) (lf 12685107373) (lf 1892579) (lf 3506485)) (node (lf 12819095703) (lf 127007486189767) (lf 1080994218401956012) (lf 3506533)) (node (lf 8560118005452542083208) (lf 14966989007) (lf 3080313) (lf 14227767303))) (node (node (node (lf 113261375897744) (lf 126456051843126) (lf 113261375897744) (lf 113261375897744)) (lf 170428463505430) (lf 122060489244874) (lf 3260687)) (node (lf 119309428007061) (lf 96114251522628260181950494) (lf 131407277777063) (lf 3440961)) (node (lf 1859749) (lf 119311039013063) (lf 132507192090855) (lf 3408241)) (node (lf 3288703019) (lf 8855378520966094717072) (lf 1040475) (lf 12215001142))) (node (node (node (lf 46731190509587) (lf 117661166649416) (lf 46731190509587) (lf 46731190509587)) (lf 101716973658265) (lf 12913288357382577569822) (lf 3473689)) (node (lf 119859250954395) (lf 175926021685296) (lf 136904835670185) (lf 3457353)) (node (lf 30239724216359) (lf 12175256455500821782594) (lf 9372026984762366017742) (lf 3342715)) (node (lf 15906349229) (lf 1761367) (lf 8523604031) (lf 15704662122))))) (node (node (node (node (node (lf 303109) (lf 17046683665) (lf 303109) (lf 303109)) (lf 4228243495) (lf 1540282755446259734) (lf 140203773386943)) (node (node (lf 46732801187861) (lf 131954818023496) (lf 46732801187861) (lf 46732801187861)) (lf 1116994424628740264) (lf 123710025162959) (lf 3178785)) (node (lf 6241394717) (lf 1450199766641705027) (lf 1117024664621220008) (lf 3457357)) (node (lf 10847144907794660253702) (lf 129207314800843) (lf 9372022478413690945710) (lf 3473791))) (node (node (node (lf 368657) (lf 102265856147496) (lf 368657) (lf 368657)) (lf 3288703017) (lf 119311441764505) (lf 1157564758855909600)) (node (node (lf 30238650327059) (lf 136353804124246) (lf 30238650327059) (lf 30238650327059)) (lf 1548349) (lf 141302345490649) (lf 3506473)) (node (lf 6375596059) (lf 56629748359235) (lf 7584194667) (lf 3277149)) (node (lf 1333088032240467976) (lf 15906513101) (lf 141303419314353) (lf 15704342533))) (node (node (node (lf 385041) (lf 126455917625396) (lf 385041) (lf 385041)) (lf 169328347742228) (lf 136903761928345) (lf 3227913)) (node (node (lf 18143619751945) (lf 139653412798566) (lf 18143619751945) (lf 18143619751945)) (lf 1564735) (lf 23891312676) (lf 3473719)) (node (lf 2214846489) (lf 126458200178887) (lf 62129856929839) (lf 3457383)) (node (lf 1342130966160048171) (lf 14966972615) (lf 3080313) (lf 15704342535))) (node (node (node (lf 663569) (lf 109963645616186) (lf 663569) (lf 663569)) (lf 855785096552530086) (lf 51133398294605) (lf 3522835)) (node (lf 1269787) (lf 140200551866527) (lf 1071984270166769830) (lf 3178821)) (node (lf 1017911383730471076) (lf 128107132035269) (lf 132507192058063) (lf 3375481)) (node (lf 4094009381) (lf 119861130461395) (lf 1702429935492874298) (lf 14227767313)))) (node (node (node (node (lf 319495) (lf 102264782405656) (lf 319495) (lf 319495)) (lf 12819243183) (lf 122610110881943) (lf 1153061708313116862)) (node (node (lf 117108525703317) (lf 119860995244116) (lf 117108525703317) (lf 117108525703317)) (lf 1531963) (lf 140202833862815) (lf 3195173)) (node (lf 10805813403) (lf 5704818755) (lf 131407546245323) (lf 3342673)) (node (lf 15503532199) (lf 1679437) (lf 1657386792662171728) (lf 1187845))) (node (node (node (lf 368669) (lf 15033761832) (lf 368669) (lf 368669)) (lf 132503030849705) (lf 136903762043081) (lf 3219847)) (node (node (lf 84022336846697872777953286) (lf 128657491050586) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 33539064504349) (lf 1153045214564909264) (lf 3309867)) (node (lf 10805829787) (lf 47834057990211) (lf 7584194605) (lf 3318163)) (node (lf 128105521160359) (lf 5436465223) (lf 9445818464106941382832) (lf 1187847))) (node (node (node (lf 9961593105864873607174) (lf 139650057355316) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 846777897163571364) (lf 9150593986187708924056) (lf 3244301)) (node (node (lf 1261025489527668744) (lf 136355548954736) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 8523341883) (lf 196819964190790) (lf 3391803)) (node (lf 123705863954585) (lf 44535120437257) (lf 69826572574799) (lf 3391851)) (node (lf 129205167038635) (lf 1712209) (lf 136904835801273) (lf 10200743953))) (node (node (node (lf 1712273) (lf 15033909306) (lf 1712273) (lf 1712273)) (lf 855784546461073558) (lf 1826911) (lf 3162391)) (node (lf 10404368998033204142098) (lf 1144019321196298414) (lf 132506789404841) (lf 3162439)) (node (lf 3557138469) (lf 128107132035209) (lf 140203773485287) (lf 3473785)) (node (lf 12684992683) (lf 186923151433748) (lf 2097340) (lf 14630469649)))) (node (node (node (node (lf 79790579942186610048679940) (lf 15033630744) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040452267) (lf 8191327264458147414166) (lf 17249067233)) (node (node (lf 116558702772373) (lf 131955623329876) (lf 116558702772373) (lf 116558702772373)) (lf 103916399648923) (lf 140202699612367) (lf 3211559)) (node (lf 12684894365) (lf 97926090784102505085681668) (lf 131407411962059) (lf 3490133)) (node (lf 12282355879) (lf 7315529805) (lf 1657386792527724592) (lf 12214255621))) (node (node (node (lf 1286289) (lf 139649252048936) (lf 1286289) (lf 1286289)) (lf 1482931) (lf 136904298930389) (lf 3350935)) (node (node (lf 118209782161559) (lf 15436873830) (lf 118209782161559) (lf 118209782161559)) (lf 103916399665325) (lf 9445746397715736690848) (lf 3391797)) (node (lf 10671579287) (lf 98530627489893313900199942) (lf 15906726061) (lf 3391845)) (node (lf 6789194545579406164104) (lf 7449731143) (lf 1728691) (lf 12214255623))) (node (node (node (lf 1433759) (lf 117659958689846) (lf 1433759) (lf 1433759)) (lf 846777897163456660) (lf 122610245066907) (lf 3162383)) (node (lf 101715631349909) (lf 8523341871) (lf 1612349146650951718) (lf 3350935)) (node (lf 1008894837687255184) (lf 1477224663142137864) (lf 69826438291535) (lf 3285391)) (node (lf 15772115115) (lf 123709085556937) (lf 136904768684216) (lf 12080021521))) (node (node (node (lf 1220629) (lf 136351925076026) (lf 1220629) (lf 1220629)) (lf 101717107875993) (lf 69825364418639) (lf 3375385)) (node (lf 120409073901723) (lf 4228358193) (lf 136905372803273) (lf 3342663)) (node (lf 99517413531813) (lf 8560262142083443769480) (lf 140203773485231) (lf 3187075)) (node (lf 15906250925) (lf 972894631594852500) (lf 2089087) (lf 15435874321)))) (node (node (node (node (lf 92369178460297) (lf 136349643374616) (lf 92369178460297) (lf 92369178460297)) (lf 8781505959783715651750) (lf 999917328870719638) (lf 17249018097)) (node (node (lf 47830433718291) (lf 15034138710) (lf 47830433718291) (lf 47830433718291)) (lf 855787295844221082) (lf 8265145767599913156766) (lf 3375401)) (node (lf 2214846491) (lf 14228750533) (lf 1071986469458493610) (lf 3473751)) (node (lf 1384489) (lf 100344827939109294114947140) (lf 132507192107185) (lf 14362001413))) (node (node (node (lf 1679517) (lf 116560312827956) (lf 1679517) (lf 1679517)) (lf 1482805) (lf 136903762026649) (lf 3514795)) (node (node (lf 117659959279767) (lf 17047486590) (lf 117659959279767) (lf 117659959279767)) (lf 12685107357) (lf 1925347) (lf 3522869)) (node (lf 14966579351) (lf 127008023060679) (lf 1957999) (lf 3539301)) (node (lf 8560118009301034123400) (lf 16040730831) (lf 3080313) (lf 14362001415))) (node (node (node (lf 1187857) (lf 128655075131446) (lf 1187857) (lf 1187857)) (lf 170427993604118) (lf 122060489244826) (lf 3293455)) (node (lf 7969714099905612644488) (lf 105015911309487) (lf 128108608413863) (lf 3473729)) (node (lf 1400999) (lf 128107132035271) (lf 140203907735787) (lf 3441009)) (node (lf 3020251173) (lf 8855446076609906966672) (lf 1040443) (lf 12482723857))) (node (node (node (lf 46732801122323) (lf 119860189937736) (lf 46732801122323) (lf 46732801122323)) (lf 136901614280873) (lf 123710025195735) (lf 3490073)) (node (lf 1286173) (lf 175926021685280) (lf 1117024664621465800) (lf 3490121)) (node (lf 56628003282983) (lf 12175328519692063694914) (lf 9372026984762366017710) (lf 3416479)) (node (lf 1433647) (lf 52232641372183) (lf 1720444884026638398) (lf 16107044881))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x106a46ac09107ed 0x63c27248d7816e 0x236e2f2886e91b3 0x196246ec659009d) (w 0x4027862d0ef6 0x1052470c18311bf 0x16fc45e48e3867e 0xe1c24b845c91cb)) (q (w 0x14dc29a804291cf 0x17cc14c851e91d3 0x21bc45c80f511d2 0xf2c45f85df0bb6) (w 0x1fd4231845d092e 0x18dc38748eb87c6 0xe4c1a586b107a6 0x130c2c78183038a))) (q (q (w 0x1d7c12d84cf0a16 0x1b043a0874d0e6e 0x150432186390c76 0x22dc3b387690ed6) (w 0x22ec45e84bd0b7e 0x184c292885b0b72 0x17cc16382e30c2a 0x76c15e829d0bde)) (q (w 0x3d4021823d0396 0x176c2f188bf10de 0xf0c1c088b908be 0xeb4475837b070e) (w 0x1ac61f187f50fe6 0x1002475c741099d 0x8f414e48ed8646 0x23c63bb870891df)))) (q (q (q (w 0x23ba381c3d30e06 0x174477c2e503a2 0x22fc07b87f50d62 0x1d9c2de48f38bb6) (w 0x1c6447bc64311eb 0x22fa47dc40111f3 0x195a47ec5db11de 0x163c02783d311e2)) (q (w 0x227c2a08183015a 0x59c25e841f116e 0x5ec04d83150626 0x1d7c12d825d0986) (w 0x18e431d86c10e6e 0x1d9c3b4876b0c86 0x23c63f987c30b7e 0x22f447fc6130c11))) (q (q (w 0xb1c171885b11e2 0x7ec29d829d1176 0xe04021823d0396 0x125c22e83c1078a) (w 0x1fd447e805d075a 0x22fc07a80f70a4a 0x23c647988910bb6 0x23ce29281690989)) (q (w 0x1d9c47ec7830d81 0x240e2e1825b1203 0x241616382e310b6 0x241414e85e90c19) (w 0x22e42ed88bf08ae 0x24163fa80f511d2 0x1740b6818b105d 0x117415d8497108a))))) (q (q (q (q (w 0x3dc0bd890511e2 0x23a445c85db117e 0x18a2482c7f501ea 0xf4c00087090eee) (w 0xc3c189807f066a 0x1d7c44884010b1e 0x190c31d83f90e32 0x9143b3876b00ee)) (q (w 0x1504422889f0b7e 0xa9c15d846f0926 0x12f4478845d116e 0x131448281670b66) (w 0x1e8c35b87370986 0x22fc29287f30f86 0x3d447488b90bb6 0x1ddc32549058fea))) (q (q (w 0x242601a8629120f 0x18e4482490b8002 0xe3c14c85bf0ed2 0x7f402183a30752) (w 0x2482c1130fea 0x18ac03f890d8c52 0xf4c1fc87091122 0xd2c03b8309075e)) (q (w 0x914261858f060a 0x1adc39b875f099e 0x190c31c863b0e82 0x16fc3b387690ed6) (w 0xaec0218845071e 0x22e42a08527057a 0x1e8c25e84bf116e 0xa9c3fa87f30f86)))) (q (q (q (w 0x24462a084d0921f 0x5b4417818f116e 0x18e43a086b70486 0x16fc3b387690c86) (w 0x5ec15382bb108a 0xf1410d805c9227 0x244c45c851d0a42 0x24143fa890f02ce)) (q (w 0x241614c811301ee 0x244e01a862f0c99 0x15d402e49158cb2 0x12fc29049178aee) (w 0xaf41c280429233 0x246e3fa85dd1156 0x24760bd816902cd 0x1d0435b84d10486))) (q (q (w 0x1d9c3b486430c72 0x184c306491f8b7e 0x15bc45b891f117a 0x4ec25f851d0a7e) (w 0xa5c15d884501f6 0x22fc15382950226 0x23a2490c8ab0bba 0x24642ee88ab01ea)) (q (w 0x1742ba83c5117e 0x248e09c87f5043a 0x22fc492c6130bdd 0x59a493c8ab0bba) (w 0x10c02e81fb0432 0xe8c49380f5070e 0x4e4491851d0a46 0x8f425f87f5053a)))))) (q (q (q (q (q (w 0x96c48e84c4924f 0x190c31c86c10e6e 0x14942df87670ed2 0xb8c28e892990b6) (w 0x8f414e82c71246 0x12fc45585dd117e 0x1472493c927117a 0xa74491892b91d2)) (q (w 0x12fc49380f5047a 0x23a449049238fea 0x248649181130fea 0x148c0fe83a30085) (w 0x23a448c49278a3a 0x249c48b88bf1236 0x44c49080f7097e 0x118a490c7f51246))) (q (q (w 0x23a415f82a30b6e 0xafc48d49238a42 0x24b611e82a29237 0x177445589231236) (w 0x10a491c9210fea 0x23a2497c2bf057a 0x8f41524931857e 0x248c45f892105ce)) (q (w 0x245c498851c9267 0x1fd449188bf1266 0x24ba491c921125a 0xb9c172805d0706) (w 0xa943fa891b117e 0x248449185b50546 0x245c498851e9237 0xa8c15287f505ce)))) (q (q (q (w 0x246c49089230b6a 0x177423188aa922f 0x16cc48d8917117e 0x242248bc9211246) (w 0xfba484c00102de 0x12ec2dc491b80fe 0x18e435b82449243 0x126424b805c9247)) (q (w 0x24ce200889e925f 0x96a49ac32d1101 0xc4c1f649378302 0x24ee052825c9273) (w 0x245a49ec63d0e75 0x1274308491783ae 0x1d8c3a3493f85ce 0x21124a1c6c71283))) (q (q (w 0x9fc1f78817010a 0x13f42e885d3088e 0x1cd426183131102 0x2ac47047118e22) (w 0x1dfc3b44945815a 0x18224a4c737128f 0x25362b5894b8c2a 0x1c0a4a7c4bd0b71)) (q (w 0x163c1c8837d0626 0x1cdc3af850b0986 0x190c31c863b0e9a 0x149c3b387690ed6) (w 0xe4618484c686fb 0x1c0e17382e500b9 0x16dc2f988f108bd 0x245c45c85e11156))))) (q (q (q (q (w 0x85c07b805c92a3 0x1fd44a8829d053e 0x245c45c85e11156 0x178448288aa92a7) (w 0x247a4aac9171172 0x90c0b489550b66 0x16fc3b486390d6e 0x3dc02e857b116e)) (q (w 0x178445587f50532 0xa9c29f85db117e 0x245c45c82bb108a 0x1d363a6850a92ab) (w 0x17043b386430a4e 0xa9423081c306f6 0x14fc2f088ab12aa 0x22f44a986151176))) (q (q (w 0x176c45f860d0c26 0x117a4aac9171172 0x17aa4abc5b7052e 0x255c4aa49598746) (w 0x22e42f088ab12a6 0x247c4224953922e 0x247e15382bb0532 0x247c14e81c306f9)) (q (w 0x190c3a084cf0666 0x184c45e88e50ece 0x16dc1f2860d113e 0x117423088bb0b66) (w 0xf142b58891116e 0x254c1d686b10af2 0x22fc2f088ab0fe6 0x14fc48b88b90bb6)))) (q (q (q (w 0x1ac614a85ee86fb 0x180c38183c508c2 0x178445587f506fa 0x245c45c85db117e) (w 0x15b448788ba86fb 0x16e430085ef057e 0x24bc10b82a508ae 0x178445586070fea)) (q (w 0x22e42ed88bf06fa 0x29442d48e5922e 0x111c13c8403102e 0x243e27e85d10ba6) (w 0x9bc133827b0179 0x254e3c1869e923f 0x5b426881a50e82 0x1c424aac22b0302))) (q (q (w 0x1dc1fc889107d6 0x1ad439a82450986 0x23ac48789348e23 0x20bc38886430e32) (w 0x22f448f885b12aa 0x14fc152845711ca 0x227c10d849908de 0xaec42282a70926)) (q (w 0x10c2f583a90a4a 0x85c2f782bf057a 0x15b445d86010c0e 0xdf4497857b116e) (w 0x22fc3fa85e11156 0x1c4648b88b90bb6 0x1c442db829708c5 0xaf402185eb0746))))))) (q (q (q (q (q (q (w 0xdf430085ef057e 0x22fc2f088ab0fea 0xdf648b88b90bb6 0xa92388c541116d) (w 0xb9411e88e583a2 0x1fd42f088ab125e 0x245c45c85db117e 0x23c647885f291d7)) (q (w 0x178445588eb08ae 0x2412487c9171172 0x18e435b824302d2 0x22f445d85bd0ed2) (w 0x176c45f86130c2a 0x178445588eb08ae 0x243c15d8845054e 0xdf430589171172))) (q (q (w 0x22fc3fa892f05ca 0x22e42f088ab0bb6 0xa5c4874905922e 0x254214bc8eb120a) (w 0x22e42f088ab12ae 0x1842475c297122e 0xdf42ed88bf052a 0x241648b88b9052e)) (q (w 0x11841c087030c21 0xafc15e8043120a 0x22fc2f088ab0fea 0xdf448b88b90bb6) (w 0x15043a64905852e 0x13a43b388b70c86 0x17cc1e085250b7a 0xdec38181c302be)))) (q (q (q (w 0x118414f82a30b66 0x178445587f508be 0x22ec30988bd11d6 0xdf448286090c2a) (w 0x22e42ed88bf052e 0x5ec0b3474d922e 0xa6c49448f391e6 0x17cc30882c705c6)) (q (w 0x184c45e88eb0b66 0xa5c1be89050c12 0x22e43a685db117e 0x24143a688f1122e) (w 0x245c45c85e11156 0xe8c0f88042852f 0xdf630c86088537 0x9523a6c21d00b9))) (q (q (w 0x23c603b88eb82d2 0x24160c784f309c9 0x172487c1d70a45 0x1d3248bc57b0792) (w 0x109420c474d8792 0xc4c263491f87c2 0x24d63c187409253 0x25461a983af06ad)) (q (w 0x255e119827504d5 0x2546004800312a1 0x170c4a3c9470d6d 0x25762b285ae92b7) (w 0x257e1f084230835 0x258623883350801 0x1392379c7650de5 0xee42674963867e))))) (q (q (q (q (w 0x171a4b2c3350802 0x1bfa4b3c63d0ede 0x1cdc26349698c7e 0x259e4b386a492d7) (w 0x91a4b6c33f12bd 0x1b324b7c007000a 0x25bc3ca46cd8c86 0x1a663b2869892df)) (q (w 0x1e2c02781890cb6 0x1d8c3b741898f1a 0x1e3631c896a8f17 0x25c62e1896b8ed2) (w 0x133a4b9c009000e 0x124c20f432b8656 0x1dac3b6875e92eb 0x25264a485c292ef))) (q (q (w 0x25e626789350ecd 0x1d9c4bdc7830f01 0x25fe49e86ba92fb 0x1c4a4c0c27f0bad) (w 0x1ccc35e49838efe 0x1d8c38a49858e2e 0x1c5a4c3c3f10e76 0x1adc12349898c7e)) (q (w 0x170c3b4898b8efe 0x12742b6805c931b 0x18e43b485c0931f 0x1afa4c9c7131323) (w 0x256c12146bf8c82 0x26561f1845e92b7 0x1b024cbc53f09c5 0x125420f499991ee)))) (q (q (q (w 0x1e2e3c586a49337 0xf8421084890831 0x267e47e86b4933b 0x1b04321869f034d) (w 0x1e363c686a08d3f 0x2686004800507e1 0xeec2e8835f0689 0x186c24484b7083a)) (q (w 0x10942ea435f8856 0x26962b2860a9347 0x9a24d3c63d0d49 0x1e724d4c23304ea) (w 0x250426849ab87e2 0x1e924d7c76f135b 0xd4c3c9832d032a 0x18e435086fb034e))) (q (q (w 0x1e743cd83f10e26 0x9d42ea84370882 0x1c002800312ae 0xa7a37dc6210012) (w 0x13ac3d449b18576 0x6040d587a50456 0x16fa4d9c0070006 0x26d636e863b0ed6)) (q (w 0x26de3b5876d0db9 0x1a023c0c8f70f01 0x18ec3b546818eee 0x1b043c186d89373) (w 0x26f618c83f29377 0x17424dfc33f0839 0x1ccc33f49c189ee 0x10a4e2c7711387)))))) (q (q (q (q (q (w 0x1dfc39b453b8a76 0x272623f8418938f 0x1b6c4e5c77f0d6d 0x273e13a85d4939b) (w 0x17424e8c323099d 0x86402e49d389d6 0x182c4c7860c93ab 0x275e2bc8608931f)) (q (w 0x1e340d549d98936 0x13dc3c987a90456 0xc2ea85d104f2 0x138a3c6c009000e) (w 0x152426849db832a 0x277e2a484ce93bb 0x14e429d49e1865a 0x2400384c68a77))) (q (q (w 0x27964c3892893c7 0x1aa2351c76d0d45 0x1d0426a46a98c82 0xd7a4f3c8f50c86) (w 0x18243a684db0266 0x122420e85d10c1a 0x18843d1435f8f1e 0x27261f289c893d3)) (q (w 0xd7c3d685dd0f42 0x1e7c4f487a30856 0xcb40c4435f8136 0xd4c0d381ab0446) (w 0x9e43cd879312a2 0x2400385d50f1a 0x18f437e86a50f2e 0xc00280cf0cfa)))) (q (q (q (w 0x18f439d89e28313 0xbe412486bb0447 0x12e217cc007000a 0x18fc37f8357079e) (w 0x1e4c17c81ab0d4e 0x17543c682790f36 0x1e5400480070006 0x6243d18145139e)) (q (w 0x1bec3d141898f2e 0x1e8a17cc95702f6 0x1c5c4d0879d086e 0x91c0c486bd0c7e) (w 0x1e544f48007000a 0x294051879705f2 0x19820c4c09b06be 0x1cc417cc04f0c6e))) (q (q (w 0x18de3bb872a86bf 0x2632330c5390085 0x133a33ec007000a 0xb0433046a5865a) (w 0x5ec26b46618586 0x6244b987aa89af 0x1a9e49a87348313 0x69a37dc22b0355)) (q (w 0x1e0c38c46ff9366 0x268411187148e57 0x1c563b6871c8447 0x1bfe00380030dfd) (w 0x175a1bec55f06f9 0x1c64200471d8866 0x88c3ce478d8c86 0x26aa4a8c43f0447))))) (q (q (q (q (w 0x27a43d54957887e 0x26ce14085d29357 0x18fc2e8871712ad 0x26cc3ca82470d7a) (w 0x1c5e0048007000a 0x1e4a4abc2810ba9 0x9ec14187970dfe 0x1adc31c85d50d42)) (q (w 0x25444ab8795048e 0x26ac00380050e2e 0x1bfe3d581890f22 0x9aa38bc17b04b5) (w 0xcec20e47938336 0x1d8c37e4797890e 0x26ae4c983f092a3 0x1bfa4d9c18d04d5))) (q (q (w 0xcf427046ff92e6 0x27a62b485ae92e7 0x27ae2178441113d 0x27ac440842b10f9) (w 0x27b64ac838893d7 0xc7a4f7c195037d 0x25fc26249f18742 0x27d6042824493e7)) (q (w 0x10024fbc5b11001 0x18ac48649f9865a 0x27ee4c384c2921b 0x130a4fec9490985) (w 0x2141f749ff8626 0x280e2ed88089403 0x12d2502c16d1251 0x192c01a4a0788de)))) (q (q (q (w 0x282e2f187e09413 0x27fa506c19504dd 0x18544ae4a0f8a4e 0x20024aec06f00da) (w 0x14fc2a0860b0c2a 0x284e15482429423 0x170c402842f068d 0x134c3a086430ece)) (q (w 0xdcc29f817b0646 0x15427d85af0376 0x1334037806d00d2 0x18f4363825e942b) (w 0x134c3ee8747014a 0xcb429f817b04f2 0x1f442d781bb0382 0x109421f84f90fda))) (q (q (w 0x134e037806d00d2 0x17c04e80a111c1 0x1fd250bc7af0f1e 0x286e3f68a198842) (w 0x287e2678a1d865a 0x288630582e31415 0x97421389450fd9 0x1e3c02f823f0512)) (q (w 0x17ba511c7dd0f5e 0x288c3ec8a258576 0x14c02882c705da 0x154c50888089447) (w 0x155429f8a211446 0xbfa2aac5531012 0x287426a4a118552 0xc2c50f8555143b)))))))) (q (q (q (q (q (q (q (w 0x1d9c32187410d82 0x1fa426988050b86 0xc2450a87e50626 0x28722aac7fd02d2) (w 0x1d042aa81b702f6 0x1a42e187670c86 0x1fa4269880500da 0xc2450a87e50626)) (q (w 0x23dc3a044d382d2 0x1cdc26984c28aab 0x23de04283f089a7 0x17aa50ac5e10fe1) (w 0x2022269c4d30a4a 0x1ff426985db0c2a 0xb4c056825c89a7 0x13c0c28337143b))) (q (q (w 0x17c32c86970de2 0xfba32cc2030f5e 0x1f4378c245021a 0x1ba40008035062e) (w 0x1964317862d0c9a 0xc141c9834b075e 0x1344267858f0b22 0x18ec36087410ebe)) (q (w 0x16f43b3876b0c86 0x1adc3d7878f00be 0xdca326c19f0e26 0x15421784fd068e) (w 0x1fd232cc06f00d2 0xc4c374c7e9086e 0x133432c87e5143f 0x1ec06546598612)))) (q (q (q (w 0x400d831700f7 0x285c31486450dd6 0x1f74315862f0c6a 0x1a3434786930fa2) (w 0x1f640b8827d04e2 0xebc0f081b70c9a 0x5ec18283930696 0x1344267858f0b22)) (q (w 0x18fc3a0875f0cfe 0x1dac3b886430c76 0x196440285bd0ece 0x1b4034805f0986) (w 0x1cdc0b487af0f1e 0x20042938541033e 0x97a269c7fd09a6 0x10843e887ed014a))) (q (q (w 0xc0a317c7e90872 0x280a31ac1e703c2 0x19663fe864d92ba 0xc8c375c0a50809) (w 0x10a41b987d10fda 0x18bc18987e50886 0x1fe427786588c5f 0x5ec3174a1789a6)) (q (w 0x1bc03680690376 0x1a52317c30902d2 0x40c0c38035120e 0x32c06681e1040a) (w 0xd2c1a685970b1e 0x1ebc3c7805f080a 0x1fb4052825f014a 0x1fa421c84210fa2))))) (q (q (q (q (w 0x13d43f289ff0622 0x1fe40cf87370c5e 0x190c38c86c10982 0x1dac31d875f0ece) (w 0x16f43b8863f0cfe 0x1dae48a804e8c5f 0x1fd2316c77b0c59 0xacc122462f8c5e)) (q (w 0x18ac32580350102 0x17c04f80010c52 0x322483c7af0f1e 0x32a48ac1490102) (w 0x1e4202834d869a 0x192c31586290002 0x1fb44838915006a 0x18fc38c867f1432))) (q (q (w 0x1dc40b787e90c86 0x27fc188830b0ece 0x1f942e387d90fa2 0x6dc27a827104ee) (w 0x18bc3ee81950376 0x17c2608a171002 0x1ebc3c7806d00d2 0x1fe439b86b702d2)) (q (w 0x149c400462f89a6 0x130a277c4ef0986 0x193440046b78a4e 0x1ff439b84ef0d6e) (w 0x13be26987f90c5e 0x10943f283130fd1 0x14f42f5462f885e 0x7042e686590c9b)))) (q (q (q (w 0x1fe4277880509e6 0x1a401d803909a6 0x17aa269c16900da 0x8d450544ef8c26) (w 0x282e15d8a0a920f 0x187c2f54a17849e 0x288e275895c9443 0x95250bc907142d)) (q (w 0x11043fa4a279416 0x287e50f8a298fca 0x1b4292852713ed 0x1dc12949f780de) (w 0x2002515c90707e2 0x130c29285271442 0x1e0c33b4a2d8ffa 0x287c51646778d82))) (q (q (w 0x25c12b4a1f8e6e 0xc4c1f84257806e 0x1fd421487e5145b 0x28c618a84c2945f) (w 0x28bc03b823704a5 0x5b43ec81690fd2 0x134c3ea87131432 0x1f944ff87e89433)) (q (w 0x1352517c431084e 0x14942f94a338302 0x28de4838254946b 0x28e612a82330515) (w 0xbcc14584dd04dd 0x122412582bb0a0a 0x28e44fb85ad081e 0x149c4008623096a)))))) (q (q (q (q (q (w 0x10a43f289ff0a4a 0x1b4035805300a2 0x1f643fa87fd00de 0x1fb450c8a1b0fd2) (w 0x134c3ea816902da 0x17d2125c737143e 0x149429388010c46 0x1fd421487e513fe)) (q (w 0x1f643fe824b049a 0x1fb450c8a1b0fd2 0x1cdc26987d502da 0x149450585f28497) (w 0x1ff43f6824b145e 0x1f540b687d90e6e 0x374513424b89a6 0x5b450587d88beb))) (q (q (w 0x1ff426987d51417 0x286404b82549433 0x241c0b480370bea 0x134c3ea816d0fb2) (w 0x110c04b45f58ffa 0x28ac12983130fca 0x1fa448387f50bea 0x1c4c0b487fd006e)) (q (w 0x134c3ea816d0fb2 0x1c4e31185ea8beb 0x294483c2c904b9 0x286e21a87f49433) (w 0x32c513c0150fca 0x1f5451385f49457 0xc941a94a2789a6 0xc442614a2f8616)))) (q (q (q (w 0x18ac32580350a56 0x1f9451780010c52 0x33c0a487f5086a 0x1dc515809f144e) (w 0x1ff43d7878f00be 0x1bf42fa816b0e6e 0x18fc33f876f0c7a 0x134c3ea85c30ee2)) (q (w 0x28dc50f88050496 0x5b43ec81690ffa 0x28da125c4d30faa 0x1ff412587d10122) (w 0x17d40b687d902d2 0x1f5450584d30faa 0x2644125c7fd09a6 0x200448887f889a7))) (q (q (w 0x7040bd84f909e6 0x7060368069036e 0x202430684931429 0x29416382d50fda) (w 0x1f440bd825f04b6 0x9e414181bb0fba 0x1b4034816d0faa 0x14ae2e785cd02d2)) (q (w 0x1dc2e6c2bb04a9 0x18a621587f48beb 0x28a2315c4d3100a 0x2942fa80cb002a) (w 0x5a411a862b0fda 0x1f7413f87d50cf2 0x1f6414087d104ea 0x92c31c86c30a56))))) (q (q (q (q (w 0x17d626988050ffa 0x97405286290fd9 0x1f442fa87e10592 0x1f6413a82810fba) (w 0x18e436187fd0a56 0xa0626988050496 0x1f540b68a170fb1 0x134c40282810382)) (q (w 0x5a412586390e86 0x1ce426241c18ffa 0x154c267424b8c76 0x14ae2c385ae8503) (w 0x178c3f082bb0129 0x1b822c3c7fd006e 0x3042c345f58c82 0x27fc18989868b0f))) (q (q (w 0x18ae30a85ea8c53 0x200450186150bd9 0x161c3fe85250a4e 0x18f60e084c48c77) (w 0x190631c87370989 0x1ff2325c5c10ed2 0x66c27246799406 0x1b860cd84e88cff)) (q (w 0x19e4492864b1009 0x161e31d85870382 0x17ca31dc27f0ba5 0x18ac50146fd854e) (w 0x14942938801124b 0x1da431c8737098a 0x10fc40286398b7a 0x1ff40e086389323)))) (q (q (q (w 0x25244944639900a 0x1f9418989e49417 0x26443f48639088e 0x1ff403b85870fa2) (w 0x187c4fb45878382 0x264629f86088c73 0x1d0420084cf08de 0x1c6619686190e32)) (q (w 0x19324f2c72b0d69 0x19362e4803b0072 0x13ac3f287190ff1 0x1cd4321864d09ee) (w 0x1f9449486e88c9b 0x1314293880109ee 0x19360e087fd0c9a 0x280a374c4830969))) (q (q (w 0x1642326c7fd0c9a 0x18e440047198456 0xc7c1b946398a4e 0xc8c19687e50876) (w 0x16bc3fc853f099e 0x1a401d861912ba 0x1d0433c806f00da 0x18e426287350c86)) (q (w 0x18e63fe81c10c9a 0x157c321c5330b59 0xbb2326c06f00da 0x14c02882bb139e) (w 0x100c4f282448cf3 0x100a4aec0a5010a 0x29420148f991f2 0x26164c2824493cb))))))) (q (q (q (q (q (q (w 0x24f44ff49f787de 0x17042938a158ede 0x287e4c983ee942f 0xb2431f86c904b9) (w 0x1d9a31fc721014a 0x8ac0d44a278e56 0x28ae0b684c69453 0x28be39087330d91)) (q (w 0x146a3c6c3230f19 0x21450f4a378976 0x90c4bf89289473 0x1db43a24a3b82da) (w 0x1b163b686c48e8b 0x91a51ec18109a1 0x14942614a3f810a 0x290e2ef87e09483))) (q (q (w 0x1312522c43312ad 0xc241fb4a4782da 0xa1c048828a87ef 0xb1c29f860a850f) (w 0x1b043a0825b09a2 0x1d060d289530d83 0x133a487c4bf121d 0x5b412149538a82)) (q (w 0x292e1f185b89493 0x1312526c09b04b9 0x134e2698a4f8a4e 0x238a528c3090985) (w 0x5a42634a5387c2 0x1d1c2674a558612 0x1d1e200871f0ec6 0x25e42de4a57865a)))) (q (q (q (w 0x196e32d804e92f3 0x296612e894504b5 0x17b2269c4d30ff9 0x28bc12e45ed854e) (w 0x296e05289e505aa 0x10524c9c99307d9 0xd3c0d54a5d87c2 0x1d863b1876094bf)) (q (w 0x29860c08015034d 0x1f42531c18f09c5 0xaec1764a6581be 0x29a64a0871e94cf) (w 0x29ae30a85650c11 0x1b2a536c56f0c11 0x108c52946cb8dc6 0x19ee3b6867a94a7))) (q (q (w 0x16e239cc76d0e71 0x8ac2cb4a6f8472 0x29ce29784c494e3 0x19d253ac2c70c21) (w 0x13c057865d0eae 0x29de15882428ceb 0x20fa3a9c7770ea5 0x19844204a798cc2)) (q (w 0xfd4212884c94f7 0x14ec1f081190586 0x18ac2f78a7914f6 0x29ee08c853a94f3) (w 0x1a9e26786a70985 0x29f6459843b10fd 0x90a53fc32d0d4d 0x10ec18d497f92fe))))) (q (q (q (q (w 0x2212540c8c50ba2 0x17844654a838bc2 0x29f653e8a830876 0x22ca32bc7770cad) (w 0x1744541c8cb0bc2 0xc245408a7f14fa 0x14e42cc85250c2a 0x14fc2b2855f0c56)) (q (w 0x2a062f088b894fb 0x2a0445785e310d9 0x2a0c21b853b057e 0x18ac53d8a7d07f6) (w 0x44c2314a7d8abe 0x14e41f1838b0a76 0x157c2b58a7d0c56 0x2a061c5846094fb))) (q (q (w 0x14ec15f85e310d1 0x29f4541c8950c56 0x157c5414a7d8abe 0x183409e841e9507) (w 0xfd4211849d068a 0x2a16453805d07c2 0x25fe0b6897f148d 0x21ac2af85e31145)) (q (w 0x1744212853b057e 0x18ac53d8a850b32 0x15b430a8a7d1506 0x1b02523c5650ad6) (w 0x9e40dd880d02f6 0x2140b4880b0042 0x1d8c35d82450486 0x130c39a873b0f06)))) (q (q (q (w 0xa9c4f583131476 0x174c2e8859f0a4a 0x167e30a862b0b32 0x174381849d0c19) (w 0x13e44bf87d4901b 0x1bc03686190b5e 0x1cfc35f82449477 0x1fa43e884c9010a)) (q (w 0x1094219862f0382 0x1f6451d85990ba2 0x18ac292864d0576 0x28ee30c85ef054e) (w 0x9d43ea8a610fb9 0x1aec12187d904fe 0x1cec3bf87630d42 0x1f443f284c90e6e))) (q (q (w 0x10cc217862f0382 0x16643fc85d30ba2 0x132629286190aca 0x8cc13581630b71) (w 0xbb42e7840f0812 0x17bc02980510cf2 0x182430585af058a 0x17bc1538a3b0992)) (q (w 0x1b4037864d0c56 0xde30c80370072 0xfd2204c5a50bd5 0x20c2207c3e1084a) (w 0x25fc264c82d0bc2 0x83c2d685250a66 0x1722e7c2a705da 0x10242e7862f85d2)))))) (q (q (q (q (q (w 0x126c24e849309f2 0x186401b860b0c12 0x8fc31782848b9f 0x16bc29c83da8cf3) (w 0xbb410783db8b52 0x10cc217867904f2 0x12742e785d30ba2 0x182430584890936)) (q (w 0x22da2d4c0370c32 0x16ec52385650b3e 0x16642e884330856 0xdc2d483fd0c56) (w 0x10bc4e0459f8c32 0x16a42cf85ee8b53 0x15b42d7459f8c32 0x126c4a6422f845e))) (q (q (w 0x15b4172860a8b9f 0xdc2cf880d0cf3 0x139a2cfc5cf0c32 0x182c24e840d13aa) (w 0x159453589d309d6 0x10362e780370c32 0x1742b2c13908bd 0xf9430686090ada)) (q (w 0x173c01b86190926 0x174c33082848e6f 0x186431585ef0b32 0x173c02e849d0c12) (w 0x10cc17580370c32 0x18642d48345083a 0x17424e840d027a 0x20ea330c5cf006e)))) (q (q (q (w 0x174c13f88490bc6 0x1c0c2cf866109f2 0x17424e861906fa 0x21fa1bec5cf006e) (w 0x29e42f084c30626 0xff436087830e6a 0x149439b859f0b76 0x16a41ed84090b5a)) (q (w 0xdc30484890b9e 0xdf4107856d0c32 0x14cc26446618302 0x1b062f288ae8993) (w 0x16b429984c90cc2 0x182424483db0812 0x1cdc1be856d041e 0x186401b85a90b9e))) (q (q (w 0x21cc33088268993 0x10242d685330992 0x83c304848907b6 0x173c381837d0ada) (w 0x132630c80370b52 0x132442f85e110b1 0xf6c20485ad0a66 0x83c17486090912)) (q (w 0x173c39b837d0ada 0x132630c80370b52 0x14ec330c2c30bdd 0x167c20684c9108e) (w 0x16a41ed84090b5a 0xdc30484890b9e 0xdf4107856d0c32 0x182424483db09f2))))) (q (q (q (q (w 0xdc1be856d041e 0x263c2e786190b52 0xde2e780370c32 0x25a1bec2c904b5) (w 0xf6e129824f0232 0xb12204c14105e5 0x1002206c03f0082 0xb8407d44c9875e)) (q (w 0x167e11c829d0546 0xbba2d4c4bd0cfd 0x247a177c2f100ae 0x10a178c13d0282) (w 0x11740fe811312b2 0xf8c2f789950b5b 0xfc01e853c8b9f 0x1c0e0cd826e8cff))) (q (q (w 0x1bba39bc19504cd 0x44c49346ef8eee 0x16e239dc2a5053a 0x124c308480d87ca) (w 0x28ee2f08894931f 0xa72523c2350539 0x10bc2ec4a6183ae 0xf5c2584a7989fa)) (q (w 0x2a0e00e837894fb 0x2a160b0815f0539 0x2a1e27e84470bb1 0x2544c5271129) (w 0x11fc20a462d8c5a 0x97c51784069517 0x11cc2004a2f814a 0xd43978652951b)))) (q (q (q (w 0x82c104825a8ca7 0x2a46244860c951f 0xa7232bc657009d 0x176c44a4a93839e) (w 0x2a5e09d829e952b 0x1ae23a7c77f0e9d 0x7407246b98eda 0x2a661f284148edb)) (q (w 0x146a54dc4bb09d1 0x2a761c384bb0ae2 0x13a254fc3870a35 0xe1c22e4aa18682) (w 0x2a9611c87369547 0xe2a0f6c1ed0461 0x1ac0aa4aa78742 0x8c6036823082ab))) (q (q (w 0x54a0abc06b02ad 0x1bc1ee415380d6 0xf7e03783de87bb 0x7b2326c6150c99) (w 0x1404441ed80da 0x6e001801a8113 0x6200bc003002d 0x12f448240198006)) (q (w 0xf4e03383d2920b 0xce218bc009062d 0x4419b43398022 0x6160078184866f) (w 0x2ba0c3c00f030d 0x1c0b840af801a 0x22e002808a82e3 0x8b20a5c0630295))))))))) (q (q (q (q (q (q (q (q (w 0x34058422d80ca 0x26c611a89b08163 0x2a1a381c23b0e05 0x15043524a878506) (w 0x238600788e09553 0x24a2c00d1289 0x18cc00046318c62 0x18ce32880348003)) (q (w 0xd2327c64f0069 0x197402740358caa 0x13e32f804e8ca3 0x1d232ac66300e9) (w 0x199403a465d8cce 0xc1e372830680eb 0x179a1cfc707073d 0x1dd42f3465f8efa))) (q (q (w 0x179e3bc85e68cc7 0x1c821cfc763073d 0x1b8c32e46658e66 0x19563c186548cbb) (w 0x1d2333c77f0d9d 0x1dfc18340758efe 0x19be3bb866e860f 0x1aaa34ac7770d29)) (q (w 0x1ddc33146ab8eee 0x19a63bd86688cc7 0x179a347c77b0d1d 0x1d9432345e78ef6) (w 0x19ae3b2866a8c8f 0x1a42339c7650ce5 0x1d9431846918eca 0x1b3e3ab870c8c63)))) (q (q (q (w 0x1942319c7570c65 0x1cbc32446518eae 0x1b8e39786f48c93 0x13a000c72f0001) (w 0x1b5c34e404f8e5e 0xd636b80348d3b 0x5a00dc00b0035 0x2c00c40178016)) (q (w 0x6e030801a8033 0x6200bc061002d 0x8340f6401980c2 0x8360b584c483db) (w 0x60412d89bb05f9 0x7c429146d78592 0xb2417e46e58a36 0x205405288588deb))) (q (q (w 0x1c3607c84628e0f 0xfd41f98093154e 0x1a4011472187c6 0x16e40ae824e8047) (w 0xc641b8472f846e 0x1d5e09f80bc8e67 0x1d8e2d085a30a35 0x12fc3b2c2370b71)) (q (w 0x161402b84a28eeb 0x4ec07c47778796 0x1dee1e383468ef3 0x59a3bec19909d1) (w 0x6aa3bfc2170436 0x4ec07d4783802a 0x1cee0eb873a9377 0x2aae2ef85dd10d9))))) (q (q (q (q (w 0x2282556c2a91491 0x26b2557c8a30ade 0x17aa4d6c76f0302 0x179445a4ab18752) (w 0x1b5a55ac5df1567 0x1fc402e46d78456 0x2ade27885d08fe3 0x1752076c0ed1215)) (q (w 0xf241a14ab984f6 0x2af611582fc9577 0x1e362e0878d0ecd 0x1b9a55fc22b0b29) (w 0x2dc13446e78dde 0x2b0e15482449583 0x109c562c0b70831 0x1f143b54ac787c2))) (q (q (w 0x10942e84ac98fee 0x14c401a87509597 0x1d464cf8aac8a63 0x10ec4cfc3a90635) (w 0x2b361f183f507f2 0x2564567c77908c5 0x173c56681190086 0x17bc2f581fd07c6)) (q (w 0x2b361e18aa68b9f 0x17bc2f585ad08bd 0x2b460b684ca8b5b 0xabc569c0870489) (w 0x12fc0e6851c855f 0x2b5e2178ab695ab 0x287a56cc3130995 0x8240d24adb80fe)))) (q (q (q (w 0x1940d54add840a 0xb244324adf80c2 0x2b8e2ef88be95c3 0x17ba572c31306a5) (w 0x20c0674ae7854e 0x21242a1884a8107 0x212c2a4884695d3 0x2bb618a876a95d7)) (q (w 0x1002577c5df109d 0x12ec27143b7876e 0xc0c480ca95e3 0x1c42014189800a) (w 0x2bd63ec805c95e7 0x1f8a481c1811205 0x44404a4af786aa 0x2bee0cb826695f3))) (q (q (w 0x3c57ec16d034d 0x19443454aff8016 0x2c0609d84628ca3 0x16e2581caf908c5) (w 0x2c1e11d8b05897e 0x1172584c08707dd 0xf041c54b019602 0x2c361ac831a9617)) (q (w 0x52a587c2a91579 0xf8c1fa46518ca2 0x2c4e21383f49623 0x2c561f0842307e5) (w 0x193a192c3250801 0x2be41fc4b178c8e 0x2c6e1d0831a9633 0x8240d44b1d87e6)))))) (q (q (q (q (q (w 0x8ec57d4205840a 0x238e21488e295f7 0x2b42233c46707d9 0x1c3a58fc3150a5a) (w 0x1012590c3d3006a 0xfd2591c011001a 0x1bc25c4b2587c2 0x5b456f4b2780d6)) (q (w 0x1ac03784b49653 0x19c03285949657 0x2cbe38483d2965b 0xd0a527c16d149d) (w 0xd7c23d4b318782 0x2cce0fe82c486bf 0xe942e8836707b9 0xfec25c84b3077a))) (q (q (w 0x89417e43bd8c42 0xe7e1e8839e966b 0x71a59bc0850195 0x251c12241df83be) (w 0x2ce604289478b82 0x1f8a59dc6230bdd 0x2cf6033806106ae 0xd1259fc30907e5)) (q (w 0x138a5a0c41b078e 0x1e41224b438aba 0x974103825e968b 0x2d2609b80ba968f) (w 0x2d2e24d85790c21 0x21ba5a6c7f500b9 0xa5c46d4b4f852e 0x2d46171829c91b7)))) (q (q (q (w 0xef608b81190779 0x12bc25c813502a5 0xef402183a716a7 0xef62f585ef03fa) (w 0x1c645aac9c70eb9 0x16cc59f84c296af 0x2d6e09784b096b3 0x2d762c789770b7d)) (q (w 0x1b0a5afc16d106d 0x12e2491c25d1246 0xcb43754b6187b2 0x2144c283f08dd7) (w 0xafc1d48042930b 0x17bc5b1c5eb057a 0x17844664b658b9e 0xb04161804296cf))) (q (q (w 0xccc19a88de96d3 0x101453484d496d7 0x2dbe048825096db 0x2c925b8c16f0989) (w 0x4cc3064b258842 0x55e0ab81530952 0x242a254c3c308c5 0xd0a5b9c315061e)) (q (w 0x15bc3054b7589e2 0x2de62a4895496ef 0x8ac12586dd05f9 0x214314424b82da) (w 0x1bd611586f496f7 0x17525bec22b0349 0x2e062198b7f8506 0xbfa5c1ca410be5))))) (q (q (q (q (w 0x12344a649b5936a 0x2e1e0b6864a970b 0x96a5c4c3eb048d 0x75428e4b8b85aa) (w 0x29de0b78a76971b 0x2e3e489812b11b9 0x2e461128a8f0b21 0x2e4e086810907dd)) (q (w 0xbfc083810307dd 0xe541f64b959726 0x149437e4b978726 0x2e6e30b86089733) (w 0x416180810505f9 0x2e762a784770bfd 0x16fa561c0851585 0x2b420149af935e))) (q (q (w 0x2e8619a84ce973f 0x100a5d1c6f30671 0x18cc3694ba5928a 0x2e9e1f183f88da7) (w 0x2ea62e08a270809 0x2eae188839506a1 0x19de065867704bd 0x17ba5d6c4f30bad)) (q (w 0xb245084baf8c2e 0x289e51389f89423 0x10025d8c6170c19 0x2ed623b8bb38652) (w 0xbd2569c2b315a5 0x7541524bb7843a 0x2eee15882449773 0xbf232ec07f0cb9)))) (q (q (q (w 0xac41218bbd83c2 0x2f0631289d2977f 0x281a5e1c39d07d9 0x14944ff4a07828a) (w 0x81c10182fc978b 0x2f1e1718610840f 0x2f2630885a10c19 0x18325e5c20f0461)) (q (w 0x11cc2014bcd8c2a 0xc2e18584c6979f 0x6924c5c16d1315 0x100a113c22702d6) (w 0x28125e8c0a308ea 0x26324c3c313130e 0x167425a498d82da 0x281630b860a8b3b))) (q (q (w 0x182a5e9c9c713fd 0xecc1e94bd58c2a 0x12ec2b98b8c8767 0x261e0428986971b) (w 0x32255bc441156d 0x115432a4bd7814a 0x1c9c318846d013e 0x2e4c0b786330c9e)) (q (w 0xc3c18a8b39048e 0x2144e5898307e2 0x27c1d7840497b3 0x193c387863107a6) (w 0x1c2c1d94bdb806a 0x27c0d186310b22 0x2f6c08380c9019e 0x41c04f890a97b7))))))) (q (q (q (q (q (q (w 0x165c0d180cf0196 0x5ae262816b17b6 0x68e2018a070191 0x281e20283b50805) (w 0x242618a830f1211 0x17fa5edc6170bd5 0x13a25eec47905b2 0x3e25efc4bb0ade)) (q (w 0x7d41184be18226 0x2f964e384c297c7 0x2525f3c30913f9 0x252435b4be9887a) (w 0x2fb62aa8aa897d7 0x17c3c789090491 0x24242624bef8f5e 0x2fbc15385f10a4a))) (q (q (w 0x271c4c189cb07e2 0x170c51c876908d2 0x2143d7805f0f1e 0x1ac3744bef813e) (w 0x2fbc3f846e980de 0x1f4404286e90346 0x14c02880550886 0x270c3b3872b00de)) (q (w 0x10025f7cb270ee2 0x8a43b54bf1860a 0x1ba630b86e897e7 0x20ea5fac9371141) (w 0x211c41c884b0dae 0x46404a4bf79046 0x9ac09e80bc97f3 0x2ff62db8bfb84ce)))) (q (q (q (w 0x12a61f184a91329 0x2ffe00480070995 0x25b4600c13f0175 0x1f7402e496d94a6) (w 0x30160c984e29807 0x301e1ec8435095d 0x14ea330c66111d1 0x30262f785eb057e)) (q (w 0x302e1f0842507e5 0x8ac2df89770b21 0x303e2798980981b 0x10a3acc2f90eb1) (w 0xae40214c1183fa 0x8d412782b7856e 0x93c08c8c108573 0x75c2904c1184a6))) (q (q (w 0x291e15d8a469827 0x305627c82790ba5 0x27ce0b689f31559 0xb5c027869b0309) (w 0x67c2ff8bdd066a 0x11bc2a489dd13be 0x188c25888010a02 0x1ebc037806b00be)) (q (w 0x25ec3b78941099a 0xb543f283770ece 0x277c2ff8323065a 0x12c4400846f0a92) (w 0x1bc03580690c46 0x1d9c4bd876f1282 0xfd260bc5bd0b76 0x17743f84c198122))))) (q (q (q (q (w 0x1fd460b8b269837 0x307625887f4982f 0x307e037806b08de 0x1bc034878d06ed) (w 0x14fc370478d983e 0xb1c3814c218976 0x1ff41ac8c210bfe 0x1f7447683710bb6)) (q (w 0x307c0378069014a 0x2bd2610c09b0ff2 0xfc43f480911456 0x1dc029805100aa) (w 0xc2447683709847 0x30843e880df1846 0x307c037806b00d2 0x26c3fc84f50faa))) (q (q (w 0x25ec3b48983138e 0x1e342de87670e56 0x1d9c3958403182e 0x23e23c6cc1f0b7a) (w 0x2fc0714c17983e 0x1dc0428a64983f 0x2996035806907e2 0x1fc41f1831b07e5)) (q (w 0x14402a803b0bba 0x5a42e64c2180a6 0x8cc2ef89290fc2 0x37c3e880a50fba) (w 0xfc453280770fb2 0x26c03580690626 0x299461087e894cb 0x16f43b489c71306)))) (q (q (q (w 0x1e3660b878d0fca 0x17fa532c72b1769 0x138a16dc2db0aa2 0x122459547178e2e) (w 0x271c38d4b2b8fda 0xcb418984010986 0x2cac3f48bb58fca 0x1fd260bc4370882)) (q (w 0x1cac4fc4c21964e 0x2d565aa84c29847 0x3084612c6210fe9 0x176c25f87fc9843) (w 0xaec5214c279012 0x17ac25f853c9487 0x162401c803b184a 0x12ec2758658984b))) (q (q (w 0x14aa275cc251002 0x14c02a861f006e 0x3094400806f00da 0x187c2d844eb89d6) (w 0x2004037806d0a1a 0x14cc2d5450d984a 0x1b4275850d8a1a 0x13ae612880100de)) (q (w 0x13ac3f6850d0c71 0x2004610806f00da 0x16642f544eb984a 0x20042758c210b92) (w 0x1bc0368643184a 0x20042758c210b92 0xdc50144eb984a 0x1fb43fe8c251002)))))) (q (q (q (q (q (w 0x200461084eb0c72 0x289c2de4037984a 0x1436299871289d7 0xfcc1fc84bf0b0d) (w 0x286c18d452b8b66 0x20022c3c03b0a56 0x16ae01b880517d6 0x18ac2d8c52513f9)) (q (w 0x20143c688090b56 0x161c2958309006e 0xaec39046398ffa 0x18ac3ec86230942) (w 0x14940b685eb0be6 0x14402a84c3098e 0x25242c3852b0612 0x10542d584fb0faa))) (q (q (w 0xc2401b880506b2 0x161c01d852b0636 0x18e43f687fd0b66 0x14fc30a85ae8b57) (w 0x1b414084cf1012 0x1fe4191855500de 0x1bc0348377067e 0xec295831b0b0e)) (q (w 0x1a9a036c037100a 0x1b440085410a4e 0xddc191833f0ff2 0x1a431c87ed0b56) (w 0x14ac18d830900de 0x1b63fe85870076 0xa0613781af04d1 0xbf2036c4bf00d9)))) (q (q (q (w 0x14942c685f3054e 0x15560f282fc8a57 0x18f22c3c6230fe9 0x161c2f585250a66) (w 0x20142de8769138e 0x12fc2694587806e 0x1a41b885871002 0x271c01d831f00de)) (q (w 0x201403685bd0ed2 0x1542668347006e 0x42c1048b8e89a7 0x133c26a84051756) (w 0x27e40f483ed07e2 0x24a44ff8313065a 0x1cac4b284d30fca 0x271c4c189511282))) (q (q (w 0x16f43b4876f0ece 0x1ebc02f878f0fda 0xdc402806d0fd2 0x1bc0358c1c89a7) (w 0x1fd42448c268b0f 0x309a2c3c4d30b0e 0x27fc2d5c52517b6 0x271c26984290fca)) (q (w 0x1fa42c385bd0ed2 0x1fd401b880500da 0x161e293864a89a7 0xdc40285ab0c95) (w 0x134c3fc84bb0382 0x13641b845ab8fea 0xc7c037806906f2 0x134c3fc803b00da))))) (q (q (q (q (w 0x285c3fe44d98b56 0x1f9426987f90976 0x201403687e909b2 0x149449245ab806e) (w 0x171c3b489c70986 0x12ec3fe85ab1002 0xdc40284d30ff2 0x1fa426c87e50626)) (q (w 0x11fc60d403780da 0x12c43c6806d8fda 0x1ac029805100aa 0x20343f844d380de) (w 0xb3c3f082390bba 0xdc029805100aa 0x17fc29589fe89b3 0x10843f287e909b2))) (q (q (w 0x25ec3b489c70852 0x16f43b985f50ece 0x3143e844d989a6 0x8ac22183010352) (w 0x5ec0ca87d50a0e 0x1fe419184e109d2 0x14fc2a484010806 0x16ec40080370bfe)) (q (w 0x16be15d8a348b57 0x6543ea828d181a 0x9a40bd84d10ff2 0x17ec11c85bb04de) (w 0x26c16787e1058e 0x1cac3b789410806 0x18e63f685bd0ece 0xfc43398af3015d)))) (q (q (q (w 0x299420183130cb6 0x110c21c87e50fd2 0xb5c16c86390182 0x96426c87ed0b56) (w 0x1da44c187af00be 0x1cac4bd876f134e 0x16f43b985f50ece 0x237a26cc80109a6)) (q (w 0x1f9405680ab064a 0x1e3c21684430fda 0xd422d5c7af00be 0xc4c4ff83230b16) (w 0xf943f287e9083e 0x2943f684290842 0x1fc404d85ab0fa2 0x17fc2ee854f04ba))) (q (q (w 0x13643ee82d505b6 0x25444bd88fd0e56 0x1da43b78767138e 0x15426984a70b7a) (w 0x2024400805300a2 0x2e54112865089a7 0x1ebc02f82fd05fe 0x13840d7850689b3)) (q (w 0xbcc4d445ab89d2 0x1f7404287d90576 0x100c4f283f10136 0x1cd439e872b1312) (w 0xc4c261805300a2 0x1ac25a846f0bde 0x1f942f5852500de 0x1fb422287d10882)))))))) (q (q (q (q (q (q (q (w 0x2c9c21b87e90856 0x1545bd8af48c73 0x1f94292805300a2 0xf9c2dc46438fd2) (w 0x14f45bb8a670466 0x14c02880390076 0xe63218a23006e 0x17bc01c8c170ff1)) (q (w 0x11143e886390dd2 0x2c9c21584370882 0x1bc03584b508de 0xf6a01cc5eb0a4a) (w 0x8cc1b9850104e2 0x7043ee83230c9a 0x2794200830902d2 0x1cac3ec84c3098a))) (q (q (w 0x1da43b38bef138e 0x1a43e8844b0b86 0x17ac292846f164e 0x1bc03584b50912) (w 0x1fa401c88051656 0x1a42218bb480d3 0x12d42378b270fd2 0x17ac292806f00d6)) (q (w 0x1f92034c7f91656 0x2c9c034843509d6 0x1bc03584b508de 0xe440287f91656) (w 0xf9e115830280d3 0x66c163825b0fb9 0x2ddc2b78a9b02f6 0x1cac20083230c7a)))) (q (q (q (w 0x1da43b389c711fa 0x2c9c034846f0b86 0xe440285eb0a4a 0x2cac037806b096a) (w 0x1da45e987e480d3 0x191400d80ce8897 0x24240b6862d020e 0x28041f88249061e)) (q (w 0x110c3e8809f010a 0x1ebc02f878f0fca 0x270c3b489cb1306 0x1da44e389ff0ee2) (w 0x17bc15385eb0a4a 0x11bc593872b0806 0x1704037806b096a 0xe7a124c039100a))) (q (q (w 0xfe4327846b0612 0x17c3c780770102 0xdfc12287250fd2 0x18c4400870514ca) (w 0x7040b785090a66 0xc9429287af0f1e 0x272c2628b450e56 0x170c3b4876f138e)) (q (w 0x10d41f187d10fca 0x23d412487e90872 0x17ac292846f164e 0x17bc15384511012) (w 0x15402883fd094a 0x1bc03584b500d2 0x1f6201cc039100a 0x202401c80819486))))) (q (q (q (q (w 0x15403680690bde 0x1ac25a805300a2 0xe6034880900de 0x1a62de85251429) (w 0x1b63ec823704a9 0x706402844b0b79 0x1b603b808500d9 0x2bd2124c2d51275)) (q (w 0x1f74138837f97b2 0xc3c0b587d50492 0x1b41f883ef062a 0x1ebc02f878f02d2) (w 0x23f43b787611306 0x1dc44e187670e56 0xd242de8769138e 0x17a40e084430fa2))) (q (q (w 0x14402980550a4a 0x11bc25888011012 0x1bc30b862309a6 0xe4310880500d6) (w 0x188440285250c96 0xdfc1f7416b8072 0x13140b4806d04ae 0x1d9c3d7805f0f1e)) (q (w 0x16f43b489c71306 0x70422187d107d2 0x14c02a85250bd2 0x134c23784b100a2) (w 0x1ac03786170c46 0x5ac01c8621100a 0xa9c59c87d080bf 0x177c3f082bb15ea)))) (q (q (q (w 0x185c404805f0be6 0x201402a805300a2 0x1362036c0390c42 0xa9c03680c10bfa) (w 0x11dc23c805f0be6 0x1dcc2fa87691306 0x134c40488010b7a 0x188440286170c46)) (q (w 0x1d9457c405f8072 0x10d41f1831b07f2 0x17c3f48439132a 0x15401d84730fe2) (w 0x202401b805300a2 0x188c269846f0962 0xe431088050c2e 0x20201bc06b00de))) (q (q (w 0x2f142f982a71672 0x10a43f284210fd2 0x1f442e18769138e 0x12c401b87ed085a) (w 0x1ac03784d308de 0x188440286171012 0x163a01bc0390c46 0x1cc201cc3b10772)) (q (w 0x5437d403b806a 0x14e1dc83b680a3 0x15605184790805 0x17e17c873108f9) (w 0x1ae17a815f0549 0x17aa036c22517e5 0x1b2c5c5406f8a66 0x2060c084d10e96)))))) (q (q (q (q (q (w 0x1fd2051c52f1411 0x5e40b34037806e 0x7060b6897082d7 0x16e212bc3151325) (w 0x1a7c12f437f8466 0xede0b4864a873f 0x16e2225c7590ab5 0x634133446b846a)) (q (w 0x134e1f28974894b 0x147226cc09104a9 0x10f41fa45fd83ae 0x18f64e883708c73) (w 0x17ca15ac6d30569 0x5ec4cb46438576 0x79c0f181a48c9b 0x24413e82528ca3))) (q (q (w 0x1a7e11983da8cb3 0x8cc05b827304d5 0x8e417182668da7 0x102e20585d08dd3) (w 0x275237dc3e10b71 0xdc02e4705806e 0xd12392c9730e43 0x8e45a847318782)) (q (w 0x1d6625f8c128e7b 0x2b223b2c4bd0ef9 0x150452b477d8f4a 0x1e3e0088b6a8f1b) (w 0x15fa3d7c0071211 0x10a2bec57d00b6 0x1722bfc0370222 0x106202ec037093a)))) (q (q (q (w 0x86c39047d18172 0x1f6609e874c8fab 0xdd41bb83a5063d 0x270c33281a28fbb) (w 0x294042893b0d92 0x1f8610e85808347 0x18223f2c5770c15 0x1fb624d87e98aea)) (q (w 0x2c3a3f2c2e90fc9 0x148a3facaad139a 0x64413347f98386 0x200609e82ec8ffb) (w 0x1052402c31314fd 0x63c0de48098856 0x24261ee84ae91bf 0x1822492c5db1091))) (q (q (w 0x2e4432b49738ad6 0x6040b849759412 0x26a64b28a58932f 0x21224e6c5e51075) (w 0xcec20a49d18bc2 0x280e07a82a293ab 0x54a2b2c1410ac9 0x176c4274a15822a)) (q (w 0x286e09b80f8942f 0x12cc25a842907b9 0x289e2bd86109447 0x117a4b1c4f512c5) (w 0xdc1c2804301e6 0x290e1e08388946b 0xcb45548a69080d 0xdc33085ea94af))))) (q (q (q (q (w 0x21d42f288b094cf 0x2b2632588b294d3 0x259457ac2c914b1 0x229c49d881e964f) (w 0x17fa595c5c310c6 0x10d418d4b5185aa 0x90a5b5c3f507f2 0x1afc12d81a505ee)) (q (w 0x1cd439f88fd0d52 0x2dee0c0816d098e 0x184254bc141152d 0x2e3e172829d042e) (w 0x2e461e283e508b9 0x9ac27287d909c5 0x166c2ce47d9806e 0x107c21880ba8b37))) (q (q (w 0xdc495459d882a 0x27640a0862e9257 0x18be01b860b0c12 0xada334c6690d11) (w 0x2ec20e42b7806e 0x2a4430482e70e9a 0x9724ecc0370912 0x23424a1c9531286)) (q (w 0x1f541374bab85aa 0xdc4974bb58c16 0x2f1613b8ac0925f 0xa945e9c11301f5) (w 0x1c845c7821717b3 0x2e430884150792 0x8e44ce84890842 0x14cc28f499d87c2)))) (q (q (q (w 0x13140f58242971f 0xdc4984bef82de 0x23a601b88e89263 0x10a493c037124d) (w 0xdc3a64043806e 0x8601b80208e9b 0xa6a00fc037003d 0xdc48b429b806e)) (q (w 0x14ee01b853a922f 0x1cea53dc03714f5 0xdc2e7473b806e 0x16b601b85ac8b9f) (w 0x2da21dec0370779 0xdc5b14b69806e 0x2d9601b8b6496c7 0x19825f9c0371811))) (q (q (w 0xdc15c4661806e 0xde01b8c108573 0x3f42d6861715dd 0x212207ec83b0ef2) (w 0x23a430b8a17942e 0x3f415e85f30bde 0xfd418c808f0afe 0x72c14e40fd87e6)) (q (w 0x10f407e4c09857a 0x79c5de40fd908a 0x15560f58554977b 0x15e430883c709d1) (w 0x188c5f94c118b66 0x93c1438254982f 0x306e30a8bf2850f 0x22740eb85e11145))))))) (q (q (q (q (q (q (w 0x96a60ec3e107c6 0x16dc2d9864b123a 0xf841718857058e 0x30742df876711fa) (w 0x183430b889e923b 0xa7415282bf1376 0x30742db83e3123a 0x5a44ad491d87c2)) (q (w 0x291c0b382a71082 0x1344301817b053a 0x14fc2ba8aaf13da 0x149c451851d0eb2) (w 0x16cc452891d0a4a 0x1dbc4a083e30b6e 0x306c1f08c1d0b7e 0x24742ee88a8923b))) (q (q (w 0x24761f083e3113a 0x27b615f82bd0085 0x2abe2db809304a9 0x21aa60dc57b0c15) (w 0xf8c44e891d0bca 0x74c390491d87c2 0x138c55d84e483a7 0x14e629c8b689577)) (q (w 0x2ff260ec5ef0bd6 0x17844364bfd831a 0x185c5484c218bc6 0x2a4e15e8a92984b) (w 0x10a613c42514b9 0x30a622e80f5070a 0x117a615c3e3132a 0x6541354c299852)))) (q (q (q (w 0x147c0b2851a985b 0x5840ad81ba985f 0x28d62428a3482b7 0x30c62bc857b0e41) (w 0x139a619c43907e9 0x271406544e789ea 0x12c200ac0150b8e 0x271601f811507ba)) (q (w 0x1ff611982710ff9 0x6fc0de81f30461 0x8cc1388c2c986b 0x30e608b8152986f) (w 0x12f439085791541 0x9c439b4c3b8336 0x1a443274c3d8466 0x15cc2b88720987f))) (q (q (w 0x20e0a480829883 0x310e0a0821d0e41 0x2e46184c458796 0x31262468b9a988f) (w 0x9b2625c4a707e5 0x644137426d8322 0x275621189d4989b 0x1c825eac56d17a9)) (q (w 0x31461748c4f85d6 0xbac61d4c538c1a 0x311c3814c5585d2 0x30ea623cc550c22) (w 0x18bc623849d0af6 0x9bc2098764893b 0x180402e823b033a 0x127624d849d0c0a))))) (q (q (q (q (w 0x149c5ab462f988e 0x185460e4b57949e 0x311e25e84e89877 0x3b2273c33f09cd) (w 0x1b5416e40eb81d6 0xb762138c1881db 0x16d412946d5923a 0x315e2b7861098ab)) (q (w 0x251a46fc17311bd 0x118a62cc3f900ee 0x316e1f184a9154e 0x12e22e6c2350b99) (w 0x4dc05f4c5d874a 0x280e15b8a0298bf 0x17ca470c8e104b5 0x2fac4244c61852a))) (q (q (w 0x2caa631c84d1096 0x59a595c6c30ed2 0x12f452544df89be 0x319663084609497) (w 0xe04633c9ed0be5 0x1adc4514c6998ca 0x9f404b4c6b914a 0x31be127825518db)) (q (w 0x17aa638cc6108c5 0x176c4694c738c4e 0x2e1c4254c759196 0x16e263bc833119e) (w 0x1e344634c79847a 0x31ee44588d1119a 0x31f6461832d110d 0x231c63fc5db1181)))) (q (q (q (w 0x31ee63d88a89903 0x213c46981c1106d 0x320e2ed88ca8383 0x31a66348481052d) (w 0xbcc642c49708c1 0x27c418f803f01f2 0x321e634805b00b2 0x2072644c9f91145)) (q (w 0x322e44b884b11ee 0x38407181150131 0x32360b085b8822b 0x2aa441e4c8f89d2) (w 0x2aa642388411092 0x59a648c36907e9 0x3e42544c9382e6 0x31a4643831b007e))) (q (q (w 0x44407c4c9580b2 0xf8c25483f5192f 0x321c64a836900b2 0x16dc0b34c6998d2) (w 0x1c1407c821508c6 0x4e42304c878e42 0x321e6438c958282 0x3e423086050bd5)) (q (w 0x14040b9840c9933 0x326e2f985eb0c46 0x5e41778621139d 0x1d942518c9b09fa) (w 0x118464c846307ca 0x10439080f9043a 0x27c464a803f190e 0xc741ac8369063e)))))) (q (q (q (w 0x85428e4c8798d2 0x2ce44074c99843a 0x117264dc87710d2 0x27c401f8c9d959e) (w 0x321e64385b3063e 0x234264fc5db1191 0x31c2650c8cd17d6 0x32844694c718b66)) (q (w 0x189c14a85f09947 0x17c61f2847f08c6 0x229c4318a5b103d 0x328c4b585bf14b7) (w 0x13ec2f880bf01c2 0x59c0b481790366 0x8f4321809918e2 0x744382846f0eb2))) (w 0x50439082df05ca 0xbe3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994134176776196),(10,4464440851152175808532),(11,145138219417609),(12,145140366901257),(13,145140367032329),(15,11275534473),(16,13423018121),(17,13423149193),(26,15089778950057228369924),(27,8744675526429528965284),(28,1657386792527847503),(29,12949956637506920382468),(33,13691617436),(39,14942214005766452543494),(40,10920981438528873594905),(41,188023938146383),(42,1540300897387798553),(46,1148540514956066990),(47,311989605208896916046913601542),(52,130300248760393),(53,628930063954456742795341447322),(54,2292105426830165765949484571869188),(55,17181843691),(58,1878015339741216787),(61,10330559500991047294984),(64,572017632728244265),(65,1261054626854281224),(68,10182836931263069331474),(69,10182981046451145187346),(81,117269973957713831009583108),(87,10256632915856673923090),(88,10256777031044749778962),(117,1845887460767726323996291728719876),(118,122106156644342787438133278),(126,64383048432312453115879476),(130,175926021586973),(138,65289816507438526035574920),(165,1297054836638056472),(169,88521290514584),(170,123156108132508),(171,9445881502952087322776),(173,1044933531653185672),(181,68310950437828386891301030),(184,1315079681447624741),(194,1324087980348211239),(195,1324114368627277863),(196,18790686725),(209,5192853994419858785923800360198169),(224,9372062981119361925188),(233,129206442090654),(239,1342130966160039973),(246,16107577515),(258,1333126515751460872),(259,175925887361063),(262,195720317870121),(273,1736709),(275,162730741145638),(278,11216124826914795126824),(279,77380661380308926557708457),(280,131953275027628),(292,1396185709312139289),(293,4169450583507002105897),(299,66526628192333),(310,7010591510958125162646),(320,8597038522895112151190),(323,614082641722238621718240624804),(331,1835195),(333,130305752391836),(343,1387155418434150429),(346,188185324230183448801647394820),(347,112162871140533),(348,918837140670292132),(365,14093884491595489140783),(366,968391031967359129),(375,139650796044470),(376,1121514519010992287),(380,15089787958356128956422),(387,1878041731241902147),(389,195717969240100),(395,11953868503918762827842),(402,1540282755446284355),(405,1612349146651025481),(411,12027664488512367419458),(412,12027736546106405347394),(422,84627500917452312196333588),(431,235235811468354868127023104006),(446,170428262178854),(447,124258908299445),(456,23892369444),(463,2029326516585909895176),(473,1513270503128268872),(475,11073953900),(478,77380440014872594662203544),(489,1513254010252525640),(493,7822248249102035091608),(494,1080978823360118984),(495,1080987069898670284),(499,1441214007192395808),(507,972894631594459205),(516,1144036913717919918),(517,9445854489604284637383),(518,112712626946228),(519,136903627808916),(549,2555858464789129534723152861593606),(563,1531273906789916740),(565,124258908332213),(590,1148544913539522743),(594,855785096552530089),(596,120410819125402),(612,1540282755446349903),(617,1148538315932745878),(619,1612380483202375750),(620,7859159751647963676825),(623,70428452406237132378947748),(627,8781690628810659405990),(629,544992186069606473),(631,17114800364),(646,16175161569),(661,1441214010615504958),(664,277331515939561721611654660100),(668,132507057496245),(669,16175177884),(682,175929175818285),(690,120410617667743),(702,1144046262788374758),(703,112161730027669),(707,66528037658660),(717,8892407134146174632096),(718,67103316034430050258829470),(719,8043627195683929669788),(724,127558852591799),(725,614090803816416128958354473145),(726,140752388317394),(727,12550840429),(728,15905792068),(742,102816485245076),(743,1153058408503091386),(755,1769983929903431738),(758,17181802557),(760,12455216693169423482855828917530379420241915400815463946584132),(762,3547457),(766,1071986469458690235),(788,59379332751380),(789,17114734828),(790,1769950938648330244),(791,140203236450487),(792,1787965337157812228),(793,14794631044877875544068),(794,175924880646176),(795,3187039),(796,959382182840967316),(797,1153058409375244457),(798,886430357797342332752749248615),(799,1544782504903761945),(800,27985281060),(801,15839223989),(803,3252489),(804,3318025),(805,8121057316),(806,1044962122310475815),(807,14610163604140780027908),(808,1333099027826548774),(809,14942204997467551956996),(810,1860000941231734803),(811,14351918195407746891782),(812,7859128224800700661913),(813,14610172612439680614406),(814,15975263202939601338387),(815,1837537924313989178),(816,140753395081397),(817,1751969531393949754),(818,3514711),(819,3416379),(820,2367765),(821,3252501),(823,3186967),(825,3252503),(826,1582161660512826952449269436645382),(827,2029312998639262662664),(828,1153061708514156719),(829,3449113),(830,8120606725),(831,131957302050973),(832,3186971),(839,3219749),(840,3252517),(842,3186983),(844,3252519),(846,3350823),(847,7822248250201748045976),(849,3449129),(850,1612349146651091017),(851,495455339551440964),(852,3547433),(853,3186987),(856,140750307680411),(859,195720653922372),(860,3449141),(863,3547445),(864,128657491050555),(866,3449143),(869,3547447),(870,3383611),(871,3285329),(873,968374537346662553),(874,7933059317931808071766),(875,4169428064409286533161),(880,1071983720075411639),(881,3318087),(882,1071985919098699949),(883,2679109),(884,1148520721666203814),(885,12618036865012607672345),(887,3187015),(888,12545173125540526399508),(889,3252551),(890,11806425146921314607145),(893,124259244089522),(894,1933373),(895,188421),(897,127006345191574),(898,113262516822174),(899,8043600154838470156311),(902,8080619771269689360540),(904,1035951067181736043),(905,16175169761),(906,3449175),(907,93700532715274969096372279),(908,1657386792662171689),(910,1121523864993988761),(912,13825851550),(914,71939646596776409353797790),(917,3383639),(919,115461338890421),(920,126457461932231),(921,65289853509026811628535944),(923,8523251547150365376681),(924,3449189),(925,8781708649255744790706),(926,1148521271623344298),(928,633902372935392136912942972964),(930,3449191),(931,495452590168531014),(934,131404995747998),(935,3416427),(936,170978017976361),(937,3187055),(939,122609909039255),(940,129758144315579),(944,3481969),(945,9482711950605160300746),(946,130857387475119),(949,1582216129875072045039775274549252),(950,65289410679062857581273236),(954,15772303541),(955,76775645059171102991573206),(956,122608030023835),(957,126458804224199),(958,569483248557709473859642834972),(959,1076484567702298788),(960,3137657),(961,10920801280799883427865),(965,3088681),(966,4169446102449645084745),(967,255041944849009795357267329028),(969,1040432681274720406),(971,8302007728900203421846),(983,210470662604424519479910858758),(1000,8191327264458147291295),(1002,131405465313438),(1004,574474002033287802400930152614),(1006,8560262144282467025032),(1008,8855513644349823500479),(1010,1153061708111470767),(1012,1153061708111790287),(1014,1153061708111732943),(1016,981897980142665818),(1018,508940846713184297),(1020,1071985919098699819),(1022,855784546662473897),(1024,860289795624386711),(1026,4058770141606545367113),(1028,9187491980683735875782),(1030,124259512541362),(1130,7969952822025031950489),(1131,7969961829224420925593),(1132,1044962122311188649),(1133,1835099),(1134,14462598659850004201478),(1135,8560329682882372378760),(1136,51509674117993261889263134031764127748),(1137,8523409194030192017609),(1138,855786745484402842),(1139,1148547112294301903),(1140,15906726044),(1141,846776247694557221),(1142,188029843783767),(1143,140200350539951),(1144,846776247693647893),(1145,13135149257849648267303),(1146,3375225),(1147,1531270607113986073),(1148,66526762426390),(1149,66526762426438),(1150,3383607),(1151,140204444598494),(1152,3088695),(1153,544992183921860649),(1154,136904701427881),(1155,170428262178838),(1156,633897843965326329546490347720),(1157,188186834870841032338734891012),(1158,1751936540138848260),(1159,130857655943355),(1160,1612350796187099174),(1161,14499483139698522718212),(1162,1261037034668236822),(1163,1148549312122773662),(1164,129758144315562),(1165,1531274456545533971),(1166,117112149319766),(1167,1121518367436087446),(1168,129208120131762),(1169,2287666511357753344020),(1170,128654941085748),(1171,8781708649255677542556),(1172,195718774595620),(1173,1071985919098437788),(1174,103366643761306),(1175,140202699612334),(1176,130307900022971),(1177,1540354232225087558),(1178,3383655),(1179,1396172513494884393),(1180,186923151433801),(1181,1396163717401862169),(1182,3481957),(1183,1148548761293119647),(1184,3481959),(1185,34156102471254296716828694),(1186,2089303614319446410256819423412228),(1187,66524480446484),(1188,2924665),(1189,140203907727582),(1190,140203907596495),(1191,15503868082),(1192,3481929),(1193,1612350796187099206),(1194,4169459613245909671977),(1195,1153058408301502617),(1196,17181548747),(1197,66524480446500),(1198,28412966877251568434323481),(1199,968391031363518614),(1200,1540287703517159503),(1201,8523413693780588830886),(1202,1612476689999913039),(1203,2433145),(1204,3514697),(1206,8523364153085176234136),(1207,20671004677),(1208,8120729636),(1209,1153061708514443471),(1210,33617994427942115373695103633691433075283809320964),(1211,3088753),(1212,66527836299334),(1213,3383679),(1214,3137913),(1215,59377654865961),(1216,1121523865061073065),(1217,3416405),(1218,382843355748802585),(1219,382846104058011673),(1220,3514709),(1221,229251731496980),(1222,66524010586132),(1223,1148548761561784510),(1224,140754602934383),(1225,66526628192324),(1226,122060489269402),(1227,88255385108873683681992741),(1228,2547833),(1229,8080642293666678038678),(1230,631417430156646070257620312247),(1231,15906439365),(1232,22817710085),(1233,1153058408234655928),(1234,1153061708514517182),(1235,3481897),(1236,487341180215405703909801521443724932988932),(1237,66526158290964),(1238,1697917539570868265),(1239,66527836299302),(1240,104466155479194),(1241,828762948696875158),(1242,66524614721568),(1243,3088705),(1244,3449209),(1245,122610177507483),(1246,972894631594926281),(1247,8523395679932774949014),(1248,1153058409979510985),(1249,3514649),(1250,594279229125663114352330514581),(1251,3416421),(1252,1013430327178879126),(1253,3416373),(1254,102266661724212),(1255,1153058408301519029),(1256,128654940790836),(1257,1153058409979633880),(1258,8191322759759008489673),(1259,1153061707843354831),(1260,633902377437122862257100210328),(1261,8781695141208057634985),(1262,1612358493171146790),(1263,1612358493171146822),(1264,13208440776058034905161),(1265,2916357),(1266,1540282755446136857),(1267,66527366266918),(1268,77380144830941916288123055),(1269,136903760986184),(1270,13691756731),(1271,70126220762173494508462216),(1272,14228742341),(1273,59377587757097),(1274,1387155418501259289),(1275,414377898989232148),(1276,1540287703718486089),(1277,59379332710420),(1278,8121057348),(1279,195720318197833),(1280,1531274456545533977),(1281,66196215737755668879589533),(1282,140203706294462),(1283,188022327468054),(1284,14315015698961427202052),(1285,66526158331940),(1286,8523251546600273944726),(1287,1603343596932210761),(1288,1441184320042999840),(1289,169328750534692),(1290,88521290481813),(1291,139653681676340),(1292,1396163717200535577),(1293,102265051635863),(1294,170430141227039),(1295,66526628192276),(1296,16712081644),(1297,633897843965326328996734533792),(1298,17181401269),(1299,1148544913472209071),(1300,1333127614860410888),(1301,195717633581097),(1302,186922681573396),(1303,3468379737511575207961),(1304,195720318197837),(1305,1612345296145539113),(1306,71032693923596414051778719),(1307,1071986469458731210),(1308,544986138151395353),(1309,128657088274516),(1310,1612349146650828841),(1311,1387155418031357977),(1312,23892697156),(1313,119860459299015),(1314,1153058408234393753),(1315,104466155479210),(1316,169328817643561),(1317,127008291594418),(1318,170434436251703),(1319,1603343596931948585),(1320,23892369516),(1321,1040453574143418569),(1322,23892369573),(1323,34156102471267492534231062),(1324,51509674140279809521464314398301536260),(1325,74961296842309260108824670),(1326,999917878962200774),(1327,89463499352823209046384676),(1328,1058450378654703794),(1329,1071984270166999209),(1330,1860056470931497033),(1331,17181794485),(1332,131956026589296),(1333,140203907670238),(1334,1153061708111864030),(1335,124258908332215),(1336,1657386792527724585),(1337,195720653414436),(1338,140203706269759),(1339,20669964333),(1340,9445854480257496055977),(1341,132507057496213),(1342,8302034751047589240992),(1343,4058770141606545268804),(1344,8634076146023695745178),(1345,70125667467947571225632921),(1346,104466222637223),(1347,1153058407294771353),(1348,1053958868621434964),(1349,8302021240249378291910),(1350,1540300897656692806),(1351,170431751839791),(1352,1153061707440644286),(1353,1058450378587521197),(1354,128657088569428),(1355,1004406083547447455),(1356,999919528296767686),(1357,1071985919434211494),(1358,1062978720179642575),(1359,8781713157805590667471),(1360,8781690634858913194150),(1361,1058467972921311439),(1362,8523251548799699968169),(1363,128656686538949),(1364,886435798775245886824387584052),(1365,14631256191),(1366,169328750534697),(1367,7859263338287885222045),(1368,17181548741),(1369,139652607492155),(1370,17047437371),(1371,1153058409308496073),(1372,1153058408301519001),(1373,8560329705974331408550),(1374,1441214007326769193),(1375,1657386792661942313),(1376,7932955736791659724953),(1377,1387155418434150425),(1378,8191327264458147291289),(1379,999917329071923353),(1380,1117012561603805220),(1381,1153058409375523029),(1382,128657827389637),(1383,8228234260655132590236),(1384,1603340845535633449),(1385,169330495365149),(1386,130857723322541),(1387,1153058409308414153),(1388,1603340846676647972),(1389,544986138151395347),(1390,1333126515751460900),(1391,162730472669201),(1392,1144014369366466619),(1393,17047486523),(1394,1477227411921223688),(1395,2097213),(1396,8855491096657959706676),(1397,8855473082259450224692),(1398,14124629654013445671652665942165471236),(1399,139650056806452),(1400,1071985919501590694),(1401,1540282755445858323),(1402,51509674140279809521450803599419424772),(1403,12101964876264102830088),(1404,98966449619093),(1405,104465954169007),(1406,1333094629511577608),(1407,162731278016519),(1408,120410617757855),(1409,8080619771269286658197),(1410,15772303538),(1411,15772303543),(1412,1531274456545533981),(1413,128656552321223),(1414,128106796474565),(1415,11806425148020826218537),(1416,120411020501140),(1417,968391031967129748),(1418,118211795820740),(1419,9777116656828877504516),(1420,7859258839086237180056),(1421,13624737989),(1422,972894631594909896),(1423,13134590733973505613865),(1424,200569863221943472370722406404),(1425,22951944199),(1426,123709488275604),(1427,487341180215405703909801507932926050877444),(1428,162731278016529),(1429,15348808079693894058046),(1430,202317723713553),(1431,1747441190875791432),(1432,117661368910023),(1433,1067457028019355804),(1434,1441214007326769199),(1435,10330559516384411435016),(1436,544982288182976537),(1437,16175079612),(1438,180333329285137),(1439,118761551708229),(1440,69521462848593783112138902),(1441,8892389116999288766630),(1442,1387141674135920659),(1443,170427993677846),(1444,100065961246871),(1445,1148544913002586302),(1446,123159128162462),(1447,1835066),(1448,1720444884026638391),(1449,9445746394416664510616),(1450,24764055620),(1451,508967238213476393),(1452,1603406276410908780),(1453,8302034751047790223515),(1454,544997684701659216),(1455,1144006672784990245),(1456,9445818456959042003104),(1457,140750710350011),(1458,1153058408503091397),(1459,139653681234011),(1460,13691756725),(1461,1013427028241252500),(1462,463918595072901142),(1463,7859159753297432559769),(1464,195720317935661),(1465,210470662272342588258800156676),(1466,9187528014428490023111),(1467,1153061708111863998),(1468,4685981958108659228713),(1469,463908148705927209),(1470,1333127614860410916),(1471,1153058408301404313),(1472,1153058408234295449),(1473,23892295748),(1474,140203907621071),(1475,66527701671977),(1476,11363613230904304377892),(1477,170432825581606),(1478,1062978720179380399),(1479,1085498367852232874),(1480,1076482371430834383),(1481,186922681475101),(1482,1531399800871174173),(1483,186922681638989),(1484,892989),(1485,140203706294494),(1486,14093884491595019575358),(1487,1540282755446136863),(1488,1612349146651091023),(1489,14647174204573161676866),(1490,56826586140753354088908871572736049156),(1491,120410819035284),(1492,66526292525078),(1493,1144046254264148023),(1494,1121523315305283753),(1495,17114603708),(1496,140202833854654),(1497,1540282755446333513),(1498,633902376736029476273035395222),(1499,1144045709810909342),(1500,8670825501388973662362),(1501,169328347815956),(1502,175926021562405),(1503,1441321209710420013),(1504,1121528813870391512),(1505,1531283802394566724),(1506,7932955736241568293017),(1507,1148548761762881719),(1508,1148550411768807614),(1509,131954214576300),(1510,140203907596478),(1511,1540300897656692758),(1512,1540281106178498585),(1513,119859452297371),(1514,140203907334319),(1515,10330568524683647590420),(1516,65893467783028445508092062),(1517,17114693857),(1518,1720444884026581023),(1519,1148547113099509926),(1520,103916332368027),(1521,131954080358574),(1522,27985281092),(1523,13221437548),(1524,8006846305223574782101),(1525,66528037658692),(1526,4464621031426389368905),(1527,195733739708461),(1528,1540282755446251587),(1529,17181843643),(1530,93700237486225270851952681),(1531,594280738954618922648581144628),(1532,103915929665685),(1533,7896035226496384942232),(1534,7896156824236415328408),(1535,23891640325),(1536,122607761555607),(1537,927841590474686518),(1538,8781695141208057569449),(1539,9445818456959444754633),(1540,104466155454637),(1541,136903627808964),(1542,544997684701659177),(1543,1121523315305259177),(1544,9408879925118163730598),(1545,1062978719843958971),(1546,1153058409979240617),(1547,16175079611),(1548,972894631594729625),(1549,1153061707843092655),(1550,17181843637),(1551,534854781291855223646099546248),(1552,14631256171),(1553,1860043277261791305),(1554,140202833797310),(1555,1121518367436087494),(1556,8670969634171383144620),(1557,8670969634171584471212),(1558,8523224525002509721750),(1559,130857723322570),(1560,140203773452446),(1561,1013427028240834708),(1562,72544109294885952004866184),(1563,1040432131384615062),(1564,103914654646424),(1565,17114734773),(1566,1040435979809628329),(1567,10810134324956612395012),(1568,131407411994782),(1569,131406606483647),(1570,16040845503),(1571,130857387475110),(1572,140203706294479),(1573,9482639886412710297796),(1574,7010587004609718722710),(1575,1148531167496429742),(1576,140201558532279),(1577,1153061707239243959),(1578,1022418282630906004),(1579,1148547113099706558),(1580,7859258839082276978741),(1581,1053962723623739546),(1582,9445746394416463519904),(1583,117659959255191),(1584,129755191402651),(1585,9150666053125447122996),(1586,8707863122318265409723),(1587,15839363259),(1588,8707912661914502078655),(1589,13135162773048992120900),(1590,7822252752701058416789),(1591,64080005230596461482508444),(1592,8707885640316402262203),(1593,1144050660902011104),(1594,139654621642872),(1595,9150666023437828227180),(1596,15168323771),(1597,628946084140262229470769823838),(1598,8855473093253559672903),(1599,128658296528998),(1600,139653682085990),(1601,136355146358904),(1602,1148538315395907738),(1603,71335220526406349807411386),(1604,103371791617105891794075721),(1605,102767550059260947685310532),(1606,15168323751),(1607,1071983720075509958),(1608,8597142120531492380820),(1609,8338743570717216153766),(1610,120410080796831),(1611,102265185853589),(1612,1062978719843868847),(1613,74961223073347359283298357),(1614,986403780672569500),(1615,131957099847792),(1616,9372026982006338297924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2105252,get4 s2105252 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2105252 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13f43218c7102d5 0x1c8438281d10be2 0xda41b58c650282 0x27c418e803f0082) (w 0x8f46348309063e 0xb9c390416b990e 0x59a4b5c2e50be3 0x324418d4c6583a2)) (q (w 0x316c07c8c97007e 0x31c602b816b07c6 0x31c4643c4bf1931 0x50409c899498e3) (w 0x295e0528a569947 0x5ac6518c710e41 0x318462d4c7198d2 0x1c846438c7102d6))) (q (q (w 0x5ae634816b1946 0xc82630c3590639 0x2342190c367074a 0x233235bc8cd0d6e) (w 0x21ca634c8790bc6 0x31a4638c5df0bb6 0x286e0898a1a98d3 0x321e4428c891181)) (q (w 0x942644c72b0bb6 0x29fc4634ca584fa 0x94e1198252994f 0x203a654c05b05d9) (w 0x225a655c86b13ca 0x21ec449881314ae 0x204e44a888d10aa 0x20aa0c4c1890f21)))) (q (q (q (w 0x213a3c8c85717ea 0x177c4694a5795d2 0x10cc5a44ae990ee 0x22a25fac41f082a) (w 0x222c46888c717da 0x251c4274cad919a 0x177c122883a995f 0x32bc2df87691396)) (q (w 0x325c6484cb195d2 0xf8c22e845f1636 0x13dc27885849923 0xade15b825489ef) (w 0x1822659c27304a5 0x2aa44254cb5843a 0x32de13882529553 0x161265cc5df1135))) (q (q (w 0x8d415b4cbb870e 0x32f62498a98856f 0xf3265fc4fb0635 0x154c4644cc18902) (w 0x150c4604cc39186 0x2a9a661ccc30a92 0x331622e8c9100b2 0x1c82663cb1b08b9)) (q (w 0x2bee248849515f6 0x27c2664c5df10ed 0x325a665c45d198a 0x65c3904ccd8276) (w 0x9cc3ab4ccf84ce 0x33462db826f04ce 0x21c2669c62b18d1 0x3356433886b13f2))))) (q (q (q (q (w 0x15fa66bcc9704a9 0x28da66cc45f15aa 0x141658d85050aba 0x157622e8ccd08c5) (w 0x336e09b815f04dd 0x33760798ad50085 0x337e25f81cd0a41 0x338625f81d30a39)) (q (w 0x2142671c9f1185d 0x2b541624ce585aa 0xc645888b690232 0x1bc2f985a119c6) (w 0x1416669850506d2 0xf8c03789f10ec5 0x177c43747638b66 0xe845678cc699c7))) (q (q (w 0x141465f84fb007e 0x2a9a282ccd30ec6 0x33341fa4763878a 0x253a567ccc518b6) (w 0x5dc1274cbf846e 0x18443b1845c998b 0x15ec0c984e899a7 0x9bc13b80bc99cf)) (q (w 0x646390819104ce 0x1184258812f01f1 0x148458081d299d3 0x33ae25d8a9d13e2) (w 0x310428e815f09d1 0x33b625d8415092a 0x2f7c28e82130e41 0x2a745bb84990c02)))) (q (q (q (w 0x1de2677cc570976 0xc6c6638463007e 0x1612678c4f51636 0x324466c8cf380ae) (w 0x33d622e838707ea 0x7260e4818b02cd 0x21d267bc5df10e1 0x33dc2a48cf98bbe)) (q (w 0x12c40978c9099f7 0x117c1b4836713e2 0x33f62418cc708ba 0x33fe28d82170a41) (w 0x3e40e983cb08c1 0x33a62428ce89a03 0x1d92681c5e31195 0x2f842f94d058af6))) (q (q (w 0x332c24b8aa708c6 0x341c2828c729a0f 0x34262f1881a9a0f 0x207a685cbeb1129) (w 0xfc3864d0d92ba 0x31a2386c31f13e2 0x332c6838d0f8906 0x33b467784a29997)) (q (w 0x141c648836906b2 0x5ac54e8ceb19e2 0xa4a54ecccb0a0a 0x18046704ceb8592) (w 0x325c31384a919db 0x1c3458885eb1922 0x141454e84ff06d2 0x32ac42844a99996)))))) (q (q (q (q (q (w 0x21944f28820953b 0x1cac54e85df1152 0x296c46948f591ea 0x2da465848f591ea) (w 0x2c4403b855d070a 0x17ac64882a7094e 0x12a467e870d0be6 0x2ac3c744a99996)) (q (w 0x134426789070306 0x1aec35a894111fa 0x23144538863048a 0x251c3d5880310ee) (w 0x14fc07e80e304ee 0x1404097813715f2 0x33bc65e845f19b2 0x474282816b0932))) (q (q (w 0xa9c1b58b69161a 0x16455383850be6 0x2c6c1b48b1100ee 0x38e2548b0113e2) (w 0x189c2428b5b08bd 0xda41b385eb01c6 0x14142548b011636 0xd9e3b2872081c7)) (q (w 0x2a7442d89e51a11 0x100c04d80df0502 0x1d9c4e3872b18d6 0x12a628085bd0ed2) (w 0x307a386cd0310ed 0x12a404b824d199e 0x55420683670e1a 0x5ac18484970c02)))) (q (q (q (w 0x31841f285b70a0a 0xdac1b485f30bd6 0x3e4230846f063a 0xf8c4f8831f007e) (w 0x11846878c6901c6 0x27c418f803f01f2 0x1482254c0e307c6 0x16cc254851b1a02)) (q (w 0xf8c18f803f13e2 0x25c438644a981c6 0x160426e816702d2 0x5ac18484990c22) (w 0x15c02081d900b2 0x16dc2d9850518d2 0x38c1f1831f0952 0x26ac085899283b3))) (q (q (w 0x2a76164885494b7 0x5c25adc2c910c1 0x130c2978c3f987e 0x296c5ad8b2d12e2) (w 0x199c4e38293153a 0x16f43b787610ed2 0x270c0c4853f10de 0x1b42655c5bd0ee2)) (q (w 0xb24149893b0d8a 0x21dc453881f10c6 0x8fc0db827d1956 0x2f8c0738cdb033e) (w 0x33bc2308501081a 0x14140b583090932 0xa9c63083e50b6e 0x33a41b5838f0be6))))) (q (q (q (q (w 0xc7c01f831d06d2 0x57c0e1851b0642 0x27c40ec852102b2 0x15c07185b307c6) (w 0x326c41d41d98952 0x33a40ec86269937 0x27c401f83690952 0x17ac18f831d0642)) (q (w 0x38e28280e307c6 0x1dfa0ecc0851355 0x65c13744a98b6e 0x27e442e45058b6e) (w 0xb243c84cab90a6 0x28ca3c8c86b10ae 0x2fb442b4a33865a 0x214c430885d10be))) (q (q (w 0x118407980429963 0x163a28cc519039a 0x22ea0f2c59503ca 0x216a1f3c82f07ce) (w 0x1182665c86f19d6 0x22e2667c6110ec6 0x336e4378cd98bc6 0x2062282c5050e41)) (q (w 0x218a40cc8a113ca 0x20d44628ce98dae 0x118c24b8aa699d7 0x120422e4cf188be) (w 0x286c20e4cfd870e 0x233a50dc3e508be 0x21dc41a88c519d2 0x286e23f8a1a99d3)))) (q (q (q (w 0x341e1198271049d 0x12d2684c08f07e9 0x343e2428461025e 0x107a688c13708c1) (w 0x4fc6884d13826e 0x266e1f2899a9a23 0x9ba570cae110f1 0x16e268ac26701a6)) (q (w 0x11fc22e4d178476 0x2cc3904d1987ca 0x34760c0837c9a37 0x38a64ec5b71939) (w 0x1b5c4184d1f89de 0x325a690c85f1182 0x1b5c4324d2380b2 0x21e446388d1106e))) (q (q (w 0x13dc02c8d009a4b 0x13de67f851b0a42 0xfd20cec19d04cd 0x21ba67fc3e30aba) (w 0x13dc6344d0195c6 0x57462a44f78b66 0xc7427b85b90aba 0x32742f585cb1a3e)) (q (w 0x17cc1618b690742 0x2da41d08cff01c6 0x38c2f585c90be6 0x2bec3bb8ad489ef) (w 0x21c45bd88508eef 0x2fdc5718afb904e 0x46467a80430eee 0x2c4456784fd09e2))))))) (q (q (q (q (q (q (w 0x103418f831b07c6 0x187c31082a709ee 0x17ac2f985c90b96 0x5ac18480e31a3e) (w 0x13de658886281c7 0x1c822e4c4990e41 0x1c82254c3670952 0x32142e4477798ca)) (q (w 0x172614c81d1199e 0x2b3e07b848508c1 0x315607b8499199d 0x38a632c5410e31) (w 0x62c3bb4c9d8c86 0x75c1524cb18e42 0x228c2ed88a8999f 0x16dc2d98cb099eb))) (q (q (w 0x115c26e86109963 0x16cc2e482a502ce 0x30443bb4d1f8b6e 0x16cc62a8d1f150a) (w 0xa642304a858b6e 0x16cc26e83cb02ce 0xa6426f44dd8b6e 0x16dc2d98461079a)) (q (w 0xb5442e44dd89ba 0x2eae5d5886089bf 0x38c0b58cef1509 0x13d40bc8c6113e2) (w 0xc7c0208c9d063a 0x120426e4a8587c6 0x31cc56785b30952 0x13d40bc85f3150a)))) (q (q (q (w 0xc740718c9d09da 0x10463089f10642 0x2302254c3e3063e 0x250464584d117d6) (w 0x16f43b4876f1306 0x22644c2881e89bb 0x1db463184dd150b 0x1376280817b035e)) (q (w 0x1db463189711509 0x13740b381690366 0xa9422b86110a7e 0x2f6c2e48c5502aa) (w 0xda44f885b302d6 0xc7c01f8099063a 0x14042f982a707c6 0x32742db84a901c6))) (q (q (w 0x6b410f44dd8612 0x32c439081590362 0x31cc2be8acf1982 0x27c4190816b09ba) (w 0x140407183e318c2 0xf8c4f887590952 0x305c14b41ad81c6 0xc720d6c0e3035a)) (q (w 0x13bc0d641b189e2 0x213c5bd88648643 0x2dec42f44a9906e 0x12a42ed88491062) (w 0x2f4254c2691902 0x137604c815501ca 0x188426e8d110951 0xc2419085eb0b96))))) (q (q (q (q (w 0x6c41f285b702d6 0xdac1b4803f13e2 0x32740d6831d09fa 0x27c43ac83e3063e) (w 0x1c820d6c0e307c6 0x8f425e87770332 0xc7625e8c788363 0xc7e1e383cb09d1)) (q (w 0xc860d6831d01c5 0x30a4254c2bd0be5 0xa9226ec1ad01c6 0x172639084ef81ee) (w 0x10a3bbc2d510bd 0x117422f83a101ea 0x2ce45f5881a950b 0x1da44c18c8b1a16))) (q (q (w 0x34344534b7b8b7e 0x37c5bd889910c6 0x6445bdcc5f18c6 0x10c0aa83190132) (w 0x74414e82a7057a 0x11bc24b84830e42 0xdac1ac8cbd19a6 0xc2428084ff06d2)) (q (w 0x8f41908c9d02d6 0x6b467880f501ee 0x5ac669415581c6 0x2f543904c11835a) (w 0x3dc0b58c11092e 0x55407181ad19e2 0x2a166048a8482ab 0x54c5bd4c09847a)))) (q (q (q (w 0x317c10f81b5022a 0x11fc39081910316 0x26604c846f0902 0x63413381b302cd) (w 0xc2404c8c72822b 0xda42be8501047a 0xc6414c82a706d6 0x13fc58082bd0086)) (q (w 0x3024566846301ea 0x5ac64e832102aa 0x2662f980e3035a 0x8f40d6816b1509) (w 0x28ac41841b381c6 0x1da44e385db1092 0xc240e08c830b7e 0x22a20dac155193a))) (q (q (w 0x222c463846f13f2 0x7062df87670e56 0x234a1b4c18b043d 0x32243b341c18382) (w 0x12440e08c750b7a 0x16842d383690e42 0x13ec2f98b630532 0x2b342318b01036a)) (q (w 0x38c0b581b308de 0x2641908155035a 0x333a0aac4dd0133 0x8f453041ad847a) (w 0x1d6422c81ac8367 0x264071816b02aa 0x228c4ae881a8133 0x188414b415590be)))))) (q (q (q (q (q (w 0x26407185eb02d7 0x38e16a88628133 0x335a0dacce70a0d 0x261c40d41c197c2) (w 0x22144188849112a 0x21844ae881c8643 0x21e21b4c897114a 0x2b8222cc8730bb6)) (q (w 0x2442264491859e 0x107a26ec3f307f2 0xdb4259457d8e62 0x2fa41f9436d896a) (w 0x1c822d0c3e307f2 0x8f4152821f01ee 0x261e2ed88b88b4f 0x28ae17082df0e41))) (q (q (w 0x234a530c49712e5 0x145415140e381c6 0x2a1661484610b6e 0x2dee1f1809307f1) (w 0x2fa620f83610831 0x235621e83e311a9 0x105a04fc09f0f1d 0x105e1f2847f0852)) (q (w 0x302602c84851501 0x21a222cc5df08b1 0x1e3c2674c118bbe 0x21c42a9887298ab) (w 0x2e9c21e8af88aa7 0x4bc087815298bf 0x31d615982fe98c3 0x1072640c3a90131)))) (q (q (q (w 0x290404c4c898136 0x10d41f94a418612 0xe141d54c8b87c6 0x4400784d4993b) (w 0x33060e780429963 0x322667c39d0985 0x177c5a74cd38136 0x330266bc50d169f)) (q (w 0x330614f829d01ea 0x133a673cb690be5 0x1941804cef875e 0x640d54cf180c6) (w 0x2e862ab8ba08033 0x1cee25f823d0e75 0x280e11a8a030085 0xd5a685c1170969))) (q (q (w 0xcb41aa4017802e 0x343603380610fd6 0xbf2252c23b0949 0x191400b4d118552) (w 0x335c60b8986802f 0x347e1f183f28c8b 0x191666b864518d1 0x29ec0898c5b174d)) (q (w 0x17bc03785eb0a76 0x335e07c846094f7 0x14ea693c215053d 0x17ca2d2c5a51a16) (w 0x22fa685c5ef0b46 0x22fa694c645182e 0x19146948c690a1a 0x306621e8c188c8b))))) (q (q (q (q (w 0x32ea694c3d7095d 0x12fc66f8ad50392 0xde0bb8237006e 0x59a0e4c4bf02cd) (w 0x1ca42364ad583ae 0x30aa695c0351977 0x15fc65246e58dca 0x34641c28b69006e)) (q (w 0xf9423f823708be 0x5dc021403784fa 0x190c07a824f0746 0x9f401b8c690576) (w 0x11fc11b845f1a32 0x15fc475403787ca 0x339c29285370c96 0x5de64f838516d2))) (q (q (w 0x14dc2bf817304a9 0x34641c28b6919ce 0xf9423f823708be 0x9c40ae83da91d7) (w 0x277c460415d901a 0x105c2ed89410646 0x5742df8b490ede 0x346401b817711d6)) (q (w 0xf9423f823708be 0x322c1ac8a98806f 0xde01b842908fe 0x189c5338a2518d1) (w 0x13fc28080370c8a 0xf5c64e40378c8a 0x299c5b485e902bb 0x2340a8876c82ef)))) (q (q (q (w 0x17ca1acc44304fa 0x23a404c817782ee 0x93c11a8458882f 0x2a662f98525076e) (w 0x34a2652c381068d 0x32941d585e90ef6 0xf5c00e844306e2 0x2a645b48c8116d2)) (q (w 0x2a6613e8359082e 0xfc01e81d71405 0x12fc28a81669407 0x9540d7811108c2) (w 0xfc67382c3049e 0x23d42378237035f 0xedc47ac2c31a0e 0xfc67385251406))) (q (q (w 0x140427f8a99082e 0x31ba01bc0370c8a 0x192c0b48459046a 0x11662f985250cfe) (w 0xdc22c82bb18d1 0x290201bc6450a02 0x13fc01b8c8b1292 0x105a01bcb4f0c8a)) (q (w 0xd66533862706b2 0x189c20b8a031991 0xdc32284ff14ce 0x17ca01bc0371906) (w 0x34ac1f7441791d2 0x1dc0478897062a 0x1ffc22880f50236 0x33e40a880ff0f52)))))))) (q (q (q (q (q (q (q (w 0x149426284c302de 0x271c4c184170be6 0x116642585bf0ed2 0x330254cc2a9128d) (w 0x307c390823905be 0x1524520863c983f 0x130c1cc877c8c7b 0x5bc5ce83ef143a)) (q (w 0x137c45082db048e 0x18f442e88471126 0x272c4a0897b11fa 0x1dbc3b389c71306) (w 0x307c13b85bf0ed2 0x1dc04785ef0956 0x11bc23f8481090a 0x7407a8a850236))) (q (q (w 0xf407f803f0886 0x18f2255c52502a2 0x250426fc58f079e 0x1da43b789c70ec2) (w 0x7460fc5bd0a92 0x191427f84430a02 0x12ac652ccf71903 0x116420b85f30a4a)) (q (w 0xdc32284ff0a02 0x12ae16a825c88b3 0x1164694c6270bdd 0x27b467c44598c8a) (w 0x24c467c4d2d82ba 0x17aa696cd2d1a5f 0x290469686271a5e 0x13fc2df8769138e)))) (q (q (q (w 0x972696c4590c8a 0x2e8419982d5128a 0x9dc2ef886b10a2 0x5ec19181b71436) (w 0x278c59689dd13be 0x271c3b0894111fa 0x7e43b4876f0ece 0x286e2de854903ea)) (q (w 0x23f42ef84ab10a1 0x26c697c5bf0ece 0x46407280df04ee 0x33dc50d82c502a2) (w 0xdc04c815d13da 0x34b422c8501003a 0x39632284ff0886 0x39429289311949))) (q (q (w 0x31cc072cd2d08b2 0xf8c31c4a1b8c8a 0x286c4988ce28c73 0x24b2072c45901ca) (w 0x1204242872103aa 0x137a22cc0f5150a 0x1e1c39c87450ec2 0x116466444df8f0a)) (q (w 0x34a42f988e90a6e 0x332222cc64501ca 0x2640ae8a1b93da 0x2a144988cc8950b) (w 0x332449885ea950b 0x39422c8a850c4e 0x6da072c64509fe 0x320464f4459831a))))) (q (q (q (q (w 0x31fc292864501ca 0x2b4a542c0e50be6 0x2a144c34ca59396 0x27b44394a8581ca) (w 0x250431e85df07ae 0x17043b4876f138e 0x327c00e8c810a4e 0x110c542850101ca)) (q (w 0x39463f864509fe 0x18f407289868c7b 0x326a072c0e51906 0x17cc15389ed0bbe) (w 0x31ca31ecc731916 0x39404c863d02ba 0x18f632284ff006e 0x2a52542c5db1035))) (q (q (w 0x17cc1538a851672 0x18f46398c8b124a 0xdc32284ff0132 0xebc5904a8581ca) (w 0x277c18a81e11643 0x250426185910b1e 0x1da43b789c70ec2 0x307a639c5bd0c96)) (q (w 0x20fc21a8c8b06d6 0x1e543eb834918e6 0x1e564258aeb108a 0x1ebc01a8cbb1235) (w 0x5bc44b8c1f862a 0x290426284c31916 0x16fc3b489c71306 0x11443ff87a90f92)))) (q (q (q (w 0x5bc1c98b2098e7 0x130c596858f13be 0x1d844a089e3098a 0x15243b4876f138e) (w 0x31cc640c5bd1643 0x23a407f87950692 0x13fc01b8a850a4a 0x24c46944c738c8a)) (q (w 0x19145428cf91977 0x3fc3ca8c8118e6 0xdc542852511d2 0x1e5632284ff0692) (w 0x61419b82d314b1 0x1c2434a86ef0cae 0x80c1d783d3060a 0x163c65889df13ba))) (q (q (w 0xac01884c30b22 0x1d844a088fd004a 0x1dbc3b38b21138e 0x2be41fa402b8ed2) (w 0x330c0cf802a94b3 0x1e544928c9f0b7a 0xd2401b8a850a4a 0xae322850109fe)) (q (w 0x192c261816f183d 0x16fc3b48983138e 0x2d6463c8cf68f2b 0x1e5444983e3086a) (w 0x1f143fb852508a2 0x16fc3b489c70f4a 0x249647480ff108e 0x24942ef8cbb10e1)))))) (q (q (q (q (q (w 0x191454284ff006e 0xae0158c7f0056 0x2640ae8a1b0be5 0x2496015864509fe) (w 0xf9423f8c291991 0x28045dd8d2a9437 0x2a1604289831396 0x8a45048ba10cad)) (q (w 0x1544ee85910406 0x2a1438d87430eba 0x2144fd83150a92 0x1f2c3d584511132) (w 0x3fc292881f1006 0x6b24fdc8a711d2 0x177c2ff8877058e 0xdac4ca84df08de))) (q (q (w 0x10d45888c8b15f2 0x149429b8a1b13f6 0x213407284ff124a 0x19144678549006e) (w 0x130a01bc02b118a 0x17ba072c4c50f5e 0x189c664836b9262 0xac32280370c7a)) (q (w 0x319a015c02b1906 0xdc201bc09902ba 0x15745d344df87ae 0xaec5b483a90746) (w 0x18f61f185ef0bd6 0x264a492c1210295 0x1ca601a872908da 0x1fc07287af0a5a)))) (q (q (q (w 0x284c1578bef195e 0x114401b88790552 0x226c3e687ad100e 0x1da44e589c71916) (w 0x574673884f0b82 0x23d201bc8d10132 0x280c325816911d6 0x23a4292850106b2)) (q (w 0x13fc01588d3006e 0xaa432f415d8c8a 0xc5403f8035128e 0x130c645889b01ca) (w 0x1da40b789c71482 0x57442785c10c96 0xdc29288e901fe 0x201c27f84510a12))) (q (q (w 0x191446987cd0f5a 0x287419b40378056 0x1a543778657030a 0xc141d783d30e12) (w 0x23f42c88953044a 0x1d9c1c987611282 0x2fac4d78b5d0ede 0x233429385410b82)) (q (w 0xd24280819f006e 0x234c3e6880709fe 0xac463864511a2 0x57603f87ae806f) (w 0xae0158037117d 0x91c01bc4c107e1 0x1344101859086b3 0x80e4a087610a9a))))) (q (q (q (q (w 0x26a2322c08f0c71 0x124c304465f861e 0x23ae315802a8ddf 0x182247ac6150055) (w 0x325c5d3455f8abe 0x27ee172873a9353 0x15f2475c53311d5 0x4f409c846517d2)) (q (w 0xba43054a038926 0x15b450187209437 0x124c3778a611792 0x166431546ef87ca) (w 0xac47a85998c12 0x2a162b687209483 0x342a590c5e319a9 0x321a29cc62b0a72))) (q (q (w 0x1bbc520846f1642 0x16f43b3872b11d6 0x20c2520c02b11ea 0x21bc2f18849155a) (w 0x16f43b489cb0a72 0xac4758a4109f6 0x14e424185988a73 0x1a9229cc02b11ea)) (q (w 0x2a1430448eb9322 0x14e45e482e714c2 0x1c8247ac02b11ea 0x264617282e714c2) (w 0x14e447a8483052d 0x34343f145398056 0x18542af48f58fee 0x21dc0378d028abf)))) (q (q (q (w 0x14e629c802b0c2a 0x1832372c3870dc9 0x2f524c8c6151322 0x14e44c8892f05ca) (w 0x26a44ca45398056 0x2e9c09c8c969323 0x4ac02f49a9932a 0x4bc08780f89483)) (q (w 0x4be01f8cd6821f 0x324a542cc911321 0x4dc5f44b21846e 0xa025acc3e508be) (w 0x2f2639080b30466 0xf945018b910e41 0xcec65e4a03843a 0x143c07984609723))) (q (q (w 0x307e51a845c97df 0x52a54fc575153d 0x2fb44394c738d12 0x21c443a886710d6) (w 0x16402b858097db 0xe144748cdc98ff 0x117c542845d01e6 0x239c5a64c8187c6)) (q (w 0xac30882eb05d2 0x321e12e885a9907 0x2fa44c7809b058e 0x20e432f897097d3) (w 0x211c3da883f1082 0x215232fccf11426 0x224c3de888d164e 0x14b42618315061a))))))) (q (q (q (q (q (q (w 0x1aac32986b3045a 0xa4c08181c70d5e 0x344415482ff128e 0x197c4228bbd19e2) (w 0x117c073822d92de 0x2242359c2c703fe 0x15941764b2784ae 0x199c4e386110d66)) (q (w 0x1cac47e876f1282 0x21bc3b985f50ece 0x1ace3b489cb0a12 0x344411682010525) (w 0x2fa435942018552 0xac640853909fe 0x2c82116c76711fa 0x145407987210316))) (q (q (w 0xe1467388e90a26 0x8b422f88e708ba 0x16f4015819f1906 0x147454f81d28317) (w 0x116c3fc8292845b 0x51403b811b01ce 0x16cc15482ff128e 0x1dcc2fa8667108a)) (q (w 0x21bc08dc5bd0ed2 0xbac11688e90bd2 0x333a22dc2c70b66 0x18cc59385138732) (w 0x251c03980ef0d0a 0x2ef46788769138e 0x21142de87730bea 0x23f43b789410cbe)))) (q (q (q (w 0x1dcc2fa87670e56 0x16f43b489cb12de 0xa4c02180ff0a2b 0x10340e181ef023a) (w 0x17cc28e822d054e 0x1da44378667058e 0x46a0f7c4510b7a 0x21bc0f788e90bd2)) (q (w 0x116c16383e50b66 0x339c1c2851a8237 0x23a40b981ae83df 0x1824308811b03de) (w 0x32040c585b30b6e 0x25944a2411b8056 0x8b662f8d1e8317 0x2cb442e8c5510ad))) (q (q (w 0x2d6c16482cb00fe 0x271c4a38201153a 0x1dbc4a087610cce 0x17d43b3872b11fa) (w 0x1da44e5896f0ee6 0xccc0c542018b7e 0x134426782c904ba 0x211c3eb88391082)) (q (w 0x23f43b789410402 0x272c4b787670e56 0x14240c5c5bf0ed2 0x2d6411d822d10de) (w 0x339c1538be1023a 0x143c2dc80990be6 0x11740738517070a 0x14e427f819f08be))))) (q (q (q (q (w 0x452100c11b0a7e 0x180c20687210a32 0x15dc2ba85eb0be6 0x64430185ee88b7) (w 0x143c23080f30226 0x116e2ba845b11d2 0xa4428a810105fd 0x16f43b985f50316)) (q (w 0x14fc2848451054e 0x2fbc474418b823a 0x116c5a6818b0be6 0x16cc29c819f10de) (w 0x8041f183e50b6e 0xac08d85750aee 0x9c45e48bfc8317 0x70c665429187ca))) (q (q (w 0xe14230852101ce 0x23a46378ce7054e 0x180c1488173035e 0x1da4333818b14ce) (w 0x16cc2db83e30b7a 0x46c2bb85750402 0x143c5ed411b8056 0x2e6c08784610317)) (q (w 0x13fc08d861706da 0x14e428085390056 0x46e1748610821f 0x17ca100c0591951) (w 0x178c43745158cfe 0x197e0878cda8a2f 0x2f843f083c508c1 0x2e6c63f85ef0c1a)))) (q (q (q (w 0x24ec40d46b38c2e 0x347441947f99146 0x178c418485790c2 0x43c359865e928b) (w 0x22f2087c5390056 0x197e087802b1736 0x248e055807f1245 0xfbc0aec08702b9)) (q (w 0x2a7e2f18876953b 0xac5018c251179 0xa02501c65f021e 0x24d436c42818476) (w 0x8940c182fd09a2 0x193c18386308db3 0x272c12182af0982 0x1b643c784cf0e86))) (q (q (w 0xb2411688991246 0x4dc1bd828110c6 0x1eac22f845d0aca 0x47429f88030f96) (w 0x14bc2bb85750e42 0xaa429280990a5a 0x280c4538877109a 0x14e427f8501119e)) (q (w 0x43c32f802b118a 0x299c30b88bc860f 0x43c18389358056 0x272c157864e860f) (w 0xc3c18a87430c62 0x248c3c786a7099e 0x8b416486d91132 0x10c04c886303b6)))))) (q (q (q (q (q (w 0x4dc1c2850f0502 0x117c22e856501e6 0x14fc40187cb0f56 0x15dc2ba8721023a) (w 0x280c453884d0552 0x140427f8877119e 0x197c01588c50a72 0x43c49a8307021e)) (q (w 0x17cc20685188503 0x3940bd852502ce 0x90c157825b02d2 0x1d2c4e389cb0d96) (w 0x248c3c784cf0e86 0x116c43182c90db2 0x1f2c3d5884d0552 0x47429f88771006))) (q (q (w 0x229c2bb85750e42 0x207c362893a860f 0x6dc149827d0da2 0xdbc0e1815f01ce) (w 0xe1464e852108c2 0x339c1538be30592 0x23a463788630132 0x5cc30181af0522)) (q (w 0x2264453830714ce 0x16cc2db83e307ca 0xac2ba85770502 0x140443b88cf118a) (w 0x43c32f853909fe 0x34aa087c10f0e1a 0xf8c2d641af8216 0x1054398845c8503)))) (q (q (q (w 0xfb40d783f08523 0xf9414841af9306 0xc1e2228ab88523 0x94a22dccf7118d) (w 0x14660b4825380ee 0x1041c28c1f19ad 0x14b40d74539807e 0x1a9453f87430a5e)) (q (w 0xc4c44541af8626 0x10dc1f945ad9136 0x1504466460387c6 0x8043f0465f9986) (w 0x33ca368c60d0c12 0x187c60e46d980b2 0x248e29387188e1b 0x339a49acc9519ad))) (q (q (w 0x188445f4a03993a 0x299c3108ce314ce 0x4ba590cc69021e 0x2da41d183a71a1e) (w 0x4be31085ef0bd6 0x227a55cc4471571 0x1e8c3f98881035e 0xe1c1b683dc8f47)) (q (w 0x44c08b8461096a 0x7f420682c50a7a 0x18842f785eb0b4a 0xdb60878b211a02) (w 0x18342f5867f1269 0x24d63f083c50c26 0x183447f870d14ce 0x1c361b6810f0c26))))) (q (q (q (q (w 0x43c1b686130b31 0x8742ba8b4c8b33 0x208a590c60d05d6 0x149c42448238e32) (w 0x20ac5ab88a2964f 0x2c8449a482b9082 0x23fc30985990c1a 0x215a590c36d021e)) (q (w 0x21d4461884b0ea2 0x143c23047519066 0x20ce30988ff0bd6 0x87442bc2ed0272) (w 0x2c84368860d11fe 0x43c1b685990c26 0x1acc08988328b33 0x2f6c0fe85a5058a))) (q (q (w 0x184c38685990bde 0x175a087c10f06da 0x44404b436d8506 0x4f42be84648b33) (w 0xf9421787210272 0x169630d85d08afb 0x1482386c2830ba5 0xa0c2ec48c382b2)) (q (w 0x2c861cc8d2a8bb3 0x1834530856d0af9 0xc4c433457d8c12 0x2d6e2af8cda96b3) (w 0x2d6c099859b0c55 0x8745308c5105da 0x166e47f86130c1a 0x87442b86130da2)))) (q (q (q (w 0x18ae30988ff0c1a 0x183447f859b1269 0x2f84419459b8c26 0x18ac175859b0bde) (w 0x31a42cdc6130c1a 0x18ac30f806e8c57 0x20ce1d1853c8da3 0x20cc2f981130589)) (q (w 0x206640c885c90af 0x166e671859b117d 0x12d4220838707b9 0x44c08b85d108c2) (w 0x17bc2f5840d11d2 0x18ac2cd8621025e 0x1342097c10f0da2 0x15642ff459b8306))) (q (q (w 0x152c46e455985ae 0x153410384d08c57 0x217609788bc8da3 0x24d603180650605) (w 0x177c465855f11a5 0x10443ab4a618bc6 0x1d5e2418b9a8823 0x1b52248c28f0921)) (q (w 0x12f437046d587fa 0x197e266865e8dc3 0x26724fdc57713f5 0xf8416e499d85c6) (w 0x2d6e25e8c8e85bb 0xef208ac23b0229 0x306407e43bd886e 0x25d65ff897481fb))))))))) (q (q (q (q (q (q (q (q (w 0x97405680ab11c1 0x32641d18a4291c3 0x13a439082150a46 0x123430581410e0a) (w 0x290e30484830976 0x30725e4c56f0c36 0x162432f4be38c46 0xef631083bc8cbf)) (q (w 0x164a5b8c52f16e1 0x12ca1dcc3b90762 0x24522c9c443029e 0x133c3688d2b013e) (w 0x270c36d851316e2 0x272c4fb893d1282 0x2144fa86bb0d7a 0x222408e8593103e))) (q (q (w 0x15dc2ba81af0e42 0x234c3ab86170a7e 0x233c54f88cb1992 0x200c3d5845114c2) (w 0xaa44538899118a 0x27e42e812f10ee 0x1c3630f84f90e19 0x305403785e302a9)) (q (w 0x251242ec6190552 0x17ac037852513e6 0x217630c885d128b 0x2172530cc230d69) (w 0x18644a2485d88de 0x27c448885d0e1a 0x216a386c86f15c6 0x217640b82a912ba)))) (q (q (q (w 0x178c45c87e51699 0x11bc44f861310ba 0x27c24c84971122 0x25162f1888490bb) (w 0x271c2fa852b0985 0xc4c4fc871b0e46 0x216c44087a30592 0x15dc6904a9f950e)) (q (w 0x27cc16385270c16 0xaa460188250fea 0x1fd436b882e8feb 0xaa430988bb153e) (w 0x1c843f289448daf 0x182c1748b4c8feb 0x1fd419687470a7e 0x114436b86131572))) (q (q (w 0x125c24c885d113e 0x27c386889108de 0x179c46e46d795c6 0x1b5c43745e7815a) (w 0x1c362ef88a88daf 0x208236bc6d7116d 0x11045b047f593ea 0x25162998c6890bb)) (q (w 0x174254fc6210bd6 0x27cc41b8ab989fa 0x188422085250bbe 0x222c53087f493e7) (w 0x12e4222870d0bbe 0x2a7c65c89f307ba 0x8fc20682c5022e 0x17ac2f781fd054e))))) (q (q (q (q (w 0x120c240846f0c42 0x2bb2386c09f0dae 0x130c5b88ba117ba 0x1d6c39c874512f6) (w 0xf3c2a4858f0ebe 0x110442e84b910ea 0x21e43ef87990f72 0x20123adc5250c42)) (q (w 0x149443485330aa6 0x154c4f088748aa7 0x219c4fc871f1282 0xb1407f81170eb6) (w 0x18842f585ef03fa 0x7fc43c8869047e 0x11bc386886b0e42 0x1b5c2418481090a))) (q (q (w 0x1b5c241845b013e 0x154e45e845b813e 0x2ba2136c27704d9 0x116c04f85530906) (w 0x154e31f89e4813f 0x184c4228a6719b1 0x22f4437809f15c6 0x4bc2418aee813f)) (q (w 0x18845338c688c7f 0x18fc36bc12f0906 0x18fc36b883a8c7f 0x1b5e0ae82428c7f) (w 0xdb2386c61f17e5 0x2db21b6c44709fa 0x111e008800d001e 0x27a3adc2250b21)))) (q (q (q (w 0x23823fac5bb052e 0x2ca43e9485d85aa 0x27ce2ed88a293c3 0x1264530c2e70c19) (w 0x2b8e19984ce953f 0x2bb616882250601 0x17fa577c22b106d 0x261c45f4b619986)) (q (w 0x8f425f880c930f 0x2fa6382826a96db 0x17aa5b6cb6d0fe9 0x2dc4d9436b86d6) (w 0x84610881be9367 0x11925f7c1f902f1 0x176c3bb4bfd9692 0x19da5b0cb611807))) (q (q (w 0x2c9c4254677810a 0x1b14255885a964f 0x261a60acb610f0a 0x2d5c412498796da) (w 0x2db641c885f10c2 0x176c46080811061 0x22fa040ccc316da 0x261c6804c19969e)) (q (w 0x220450788b8930f 0xc245014c1d9176 0x280e26284c70a4a 0x17fa38ec2830e39) (w 0x307e67d85df19ca 0x224440b8ac31089 0xe941ef4ac390de 0x2ff21bac37706ea)))))) (q (q (q (q (q (w 0xf9420a84190e62 0x2ff604280ce87bf 0x1192611c23d1609 0x1c82232c3e517ea) (w 0x349c1514bf58172 0x9ec5f48ac098ab 0x1fec3b54be9816e 0x11923b5c7a70f8e)) (q (w 0xb8c3f0874d078a 0x23fc1b5860d153e 0x124c09784930c26 0x1742232c7f5130e) (w 0x119430c86ef0afa 0x11963fa89870926 0x12bc567844502a5 0x27b41d38959096a))) (q (q (w 0x18842f785eb057e 0x141230cc4650afb 0xdaa208c4111456 0x1bbe23285058c42) (w 0xa540c885db0641 0x1214240841108c6 0x11bc63d823908ca 0xc1c4f683a30576)) (q (w 0x119431085ef0bd6 0x17420c8c6ef0c32 0xc862228b7f0a06 0x21f4429895d1021) (w 0x2aa40aa8369141e 0x55640987390e8a 0xc840aa878516c1 0x18842f782a70576)))) (q (q (q (w 0x1bbc63d819108ca 0x31520aac61908de 0x116c31f4191846a 0x11942dd815506d3) (w 0x55460b846482ab 0x55623285bb06d2 0x2d4a183c621060d 0x17bc15f89ed07ae)) (q (w 0xc1c208c4410c42 0x20da22dc46502aa 0x1494040884f12fe 0x17ac1b58a87054e) (w 0x11940aa86210bde 0x554232841108b6 0x2043108a248103 0x18944e0408188ca))) (q (q (w 0x11940aa84410102 0x20623285bb06d2 0x11fc097c57d025d 0x4ba040c4650102) (w 0x20604084650906 0x4be27183c909c9 0x5561e283c109c1 0xda627287d509c1)) (q (w 0x13a41b3815f09dd 0x6640af85c88823 0x150c44a445b89c6 0x13be10e858288cb) (w 0xda4382874d09c5 0x18660e582a28b93 0x18961e283c10dc1 0x20fc4248a0f1079))))) (q (q (q (q (w 0x119444b463f9096 0x1bbe41588a488cb 0x22a4432893b1041 0x1f862be82968f4f) (w 0x16dc22b819b00d5 0xc7c646805b00b2 0x1d92035c7e10102 0x172410e84f10686)) (q (w 0xc7e39081d1054a 0x160c22d8b750821 0xc7c02b8141035a 0x8f44a7880d08ae) (w 0x1ae3f0808100d6 0xc7e1e383cb09c1 0x1742035c70d00d5 0x115e22084118c42))) (q (q (w 0x1ae04084bd00d5 0x138603584830af9 0x204035857911fd 0x160e1728a268afb) (w 0x1ac2c1857d1699 0x306a2bec4e10102 0x2043098b4d05ca 0x1ac2be849709c2)) (q (w 0x25ac2bd845a89c3 0x116e25e823d0e42 0x15f639083431a09 0x1ac2708613153d) (w 0x13861a1836880d7 0x275a2e8c5731809 0x10ec55c470d892e 0x2d945fc83f88877)))) (q (q (q (w 0x18f61f1863d0bde 0x10fc3f0cb651a3d 0x10fc5bf463d8c7a 0x2c6c4cf851e8feb) (w 0x204e1b585ce8a3f 0x84639087d50421 0x20ae1f18a591329 0x21845b6854110bd)) (q (w 0xdd61a3837490c3 0x20ba4c3c6130c79 0x208e45c8823149e 0x2d324a7c23b129d) (w 0x13824cac499092e 0x308a270c4970932 0x12642be49c187c6 0x12f40aa457d892e))) (q (q (w 0xc720aac72108ba 0x149c5ae431d87c6 0x29661be885a944b 0xe2a53dc61514f5) (w 0x215e42b80590082 0x1842140c6170501 0x1d844114a879352 0x208e3b4876f138e)) (q (w 0x232c41a8b571099 0x208e63b88230b7e 0x117c53588571321 0x215e1f1845d1636) (w 0xf8c22e8b1b09ba 0xa044c3857d063a 0x6d41b4457d8afa 0x12ec49789870686))))))) (q (q (q (q (q (q (w 0x6d624b84990afa 0x84c5bb85a30a39 0x12ec1a18bdf0e0a 0x24bc0da84e10ade) (w 0x15f425d84970932 0x331c4d48c56836b 0xc741f181b50427 0x124c54341b58afa)) (q (w 0x136c6898a8489c3 0x117c58d831d09c2 0x6d424983e308ba 0xf8c49f8154863b) (w 0x116a0aac4930b06 0x5542bc845f01ee 0x6d418e849307c6 0x203411b885682ab))) (q (q (w 0x6d42498155097a 0x1b9449f872082ab 0x15bc25d84930b06 0xc741f18212863b) (w 0x5560aa81b50926 0x25aa0dac3e318f1 0x2d8c2f74213892e 0xa9c0b2829c863b)) (q (w 0x272c4a08aa9048a 0x16d42de87690ede 0x2e9c03b88bd09ba 0x84c241849307c6) (w 0x5960aa81b5130e 0x22c336816f0c65 0x40c1fa844d0182 0xc0c4a3807715e6)))) (q (q (q (w 0x31ac47a867d12b6 0x254439585f518c6 0x1dbc3b38773138e 0x169c2de82210ed2) (w 0x291c5b18601117a 0x125c23783e307d2 0xe3c18484930906 0xa7415381630636)) (q (w 0x16d4497816503a2 0x261c0aa8213036a 0x6d61548c5882cb 0x2fb43b789411552) (w 0x84e26e88bd0b7a 0x124c0aa898707c6 0x1de222dc1650906 0x2cca26dcbe10a2a))) (q (q (w 0x136c62d44e18cfe 0x5960b2849908b6 0x1c840e8896b0539 0x28cc418445b847a) (w 0x136e46088a3110a 0x31f20b2ca7b02c9 0x208c37784db0a4e 0x84426786e910c2)) (q (w 0x22dc308853f0faa 0x13fc2de876f1282 0x36c172805700b6 0x291c04a842701ba) (w 0x264408882e503a2 0x5544c38ba71a3e 0x1174553805708be 0x44602d83e302ca))))) (q (q (q (q (w 0x442108c2e50c19 0xa6c2f9411194f6 0xe0439042998532 0x136a1c0c29d13da) (w 0x25044118c770e22 0x37406d876f186a 0x2be42de84f702c6 0x13745d38d1f09fe)) (q (w 0x16e42f9899f0a4a 0xa641c0829505c6 0x55407a80f7047a 0x4441f1845f08ba) (w 0x84a14ac165130e 0x11740aa82951636 0x84e4c383e302ca 0xf145e38b1b1321))) (q (q (w 0x109c09b87211692 0x117c1098291083e 0xf8c0b2845d0e62 0x44653d811102aa) (w 0x84e45186a51109 0x291c3b18af9174d 0x3d414c8bc705c6 0xa461f1845d08be)) (q (w 0x44414ac9871179 0x84e10988c08223 0x4460b282810221 0x220445b84eb113d) (w 0x55423784930906 0x5964c38483117a 0xe061f18cc71321 0x30ac20fc5370951)))) (q (q (q (w 0x2fda213c11102ca 0x25406d8c590376 0x2c1c5d383f302c2 0x7d40fc8b1b0b72) (w 0x23a425f85f3054e 0xe041c280f30086 0x4441f1845f08ba 0x109c0aa8165021e)) (q (w 0x157c08883e30eea 0xa0206dc11102ca 0x36c45e411182ca 0x118a06dc111130e) (w 0xf8c18c83a3045a 0x4444f6845a8223 0x44624c849701b6 0xb9408881d1148d))) (q (q (w 0x272c12288448223 0x2e9c03b85bf0ed2 0x17cc15389ed0632 0x1c8408880db0c86) (w 0x1682088c499092e 0xdca0aac03f0632 0x17ca0b2c501003e 0x12f42714373881a)) (q (w 0x336a0c9c4f50326 0xedc12a41118222 0x261c08888bc8703 0x109e05280ca8223) (w 0x5544f685b10be5 0x117c07a85a10612 0x12a608883e301b6 0x1a9c47e833311c1)))))) (q (q (q (q (q (w 0x231426185410e6a 0x229c5ad8863058e 0x27541e08bc7053a 0xa644f6823d075a) (w 0x3d41848aa70ec6 0x117c116845d02aa 0x200c3d580db07c6 0x261c46588cf0a4e)) (q (w 0x292a0aac1110952 0x714285422d846a 0x20720e2c5410406 0x216c0e288a5084e) (w 0x1a4c35586490036 0x22e432581710d1a 0x67c3a789c3116e 0xa1c3b4876f0ee2))) (q (q (w 0x1dc1bd85c703b6 0x1174292883303f6 0x190c58a8ba70522 0x8fc14783490576) (w 0x36c46a83e3046a 0x261c0888155045a 0xc242d886428223 0x336c14a81550222)) (q (w 0x55624182808223 0x6d442241118222 0x339a0dac8bd10de 0xe140da8b7b11d2) (w 0xf8c5d389c10aba 0x31320dac111130e 0x33b42f541c585d2 0x126424b864511d2)))) (q (q (q (w 0x3382116c0db0222 0x2f9459542818b62 0x33841648525050f 0xc24140887710c6) (w 0xa042bb87208503 0xf8c4e0822d160e 0x4440da8499092e 0xd9a116c9870926)) (q (w 0x239c65185c9161a 0xf8c62b84bb0ade 0xa0606d83190222 0x3e6021841f01f1) (w 0x108c5838a75050d 0x20ac2f985250a1e 0x261c07c86450226 0x36c18c83090222))) (q (q (w 0x8b422e845f036a 0x7467440f987c6 0x106403b8375128e 0x117c21e863901fa) (w 0x202a07ec10f07c6 0x1e440b688251432 0x1d9c4e588fd0486 0x2bec67585bd0ed2)) (q (w 0x6e4211875117ee 0x3f457c828907ea 0x7d40fc85b902c2 0x12fc58385f3054e) (w 0x4dc087804311d2 0x117c07c80f701e6 0xc64184811107c6 0x36c0da822d0502))))) (q (q (q (q (w 0xf8c55140db930e 0x36e088822d01b6 0x1dd2079c0771621 0x55406d811107c6) (w 0x3e64f087d681b7 0x184207ec01d0375 0x29ec06d411185ce 0x33606687ce81b7)) (q (w 0x227a0aacc1d1121 0x58645b888113f2 0x6d62f784e10bd5 0x336a0dcc9ff110d) (w 0x36c44841f5852e 0x8b652c886e83f3 0x11bc20083230ec9 0x7d43b3872b0aee))) (q (q (w 0xa1e668837e8503 0x16f42498281113d 0x18540374281917a 0x124c0cb82868523) (w 0xcd42f3428785d2 0x21ac42884010806 0x24ca14ac7b910e2 0xa662de87670e56)) (q (w 0x124c0fa89fb013e 0x2bd21b3c0db08de 0x22dc42d83350666 0x260c4d083758022) (w 0x1fcc14a88fd0ed2 0x27c2de87670e56 0x7fc0fa850913f6 0x17dc06d846f0926)))) (q (q (q (w 0xd9c249889f08a2 0x7d44fd886e852b 0xf9c090867486cf 0x251c59c826d15e6) (w 0x211419a82a91586 0x1da44e581ff116e 0x9643f987730bea 0x1cac201809b0022)) (q (w 0x27ec1bdc5bd0ece 0xa6444f82e901b6 0x11bc4fd8493013e 0x7d414a828701b6) (w 0xa1e0fc828106ce 0xa66249846f1265 0x9cc224801f0fb9 0x9a40b0886f06f6))) (q (q (w 0x1d9c39584030136 0x71428085b50b7a 0x125c1a384030136 0xa54174829908de) (w 0x16f43b3872b0b6a 0x7e414389fb013e 0x7d406d84930502 0x7d41488493113e)) (q (w 0x17245ba8bde82c3 0x126424b84930432 0x71606d80810976 0x2040e2861316ed) (w 0x26540fa816101b6 0x66115801882c3 0x16420e2cbdf19b5 0x8ac29283b90896)))))))) (q (q (q (q (q (q (w 0x64c45c882f0a3a 0x17dc25e83430a2e 0x15ec26681ff00b6 0x7143f987c3042a) (w 0x5842c18a270432 0x2b40e283230802 0x1d8447e872b04ba 0x22ec2e0876f0ece)) (q (w 0x29ac2c188bd10b6 0x289c1748219058e 0x244a0c9c3fd02c2 0xaac17e41c58556) (w 0xa06678806d1226 0xaac17e81dd0525 0xccc19a8ba483bb 0x23f45718af4850f))) (q (q (w 0x171c3b787671282 0xa562b6894a8523 0x290214cc1610c21 0xdd42008ba912ca) (w 0x250445b87f310de 0x260c4d088fd0ede 0x1d9c3958b230ed2 0x15dc08d83678b7a)) (q (w 0x5842fb845103ea 0x36c14b809f03fe 0x27e0fc819307fa 0x192a0c9c68f02e1) (w 0x2e4c50481eb03ce 0x16f43b489831342 0x21bc164885a83d7 0x1f0c3ca884486eb)))) (q (q (q (w 0x17d44488cf106f7 0x1da44e5896f0ee6 0x227c1f287750b7a 0x24ac28e80ff0a4a) (w 0x289c25d82c7042a 0x15dc04f80db08a2 0x227a1bfc16103ea 0x5a4501409f813e)) (q (w 0xd8c0df81bb0512 0x10641a2843106ba 0x23f412e809b09a6 0x1da43b38829138e) (w 0x224c42a85c51206 0xa261f280db021e 0x272c4b787f306f5 0x3fc3ba85bf0ed2))) (q (q (w 0x12fc670892b0a4a 0xf9402b805b08a2 0xa242bb898f042a 0x263c1638219041e) (w 0x15dc08d837f013e 0x58402d829703ea 0x15ec47f409f917a 0x58406d809f0102)) (q (w 0x46e1898888813f 0x4ba144c3131355 0x1732097c4bd031e 0xb9c5a6435d80ee) (w 0xdee5de864a86c7 0x440068ba90f7d 0x24340558a0686ff 0x2bc50343b98cae))))) (q (q (q (q (w 0x3420287be8783 0x2e5c03644198022 0x2cb44d085910b1e 0x8a42948590883f) (w 0x109e37186928847 0x124e0c182d104b5 0x22ec5a682eb1799 0x21bc5098844892f)) (q (w 0xee40558b468933 0xee63278a090c62 0x27c5a68387121d 0x4460b0811103ea) (w 0x27c5a680f70359 0x4442ba809f06c6 0x60c12d411183ea 0x2c8212dc37506ce))) (q (q (w 0x1bd41f783f10556 0x13d406f882f00ee 0x13a41a1836106ca 0x8b450c817b102e) (w 0x1d9c47e886f1176 0x260c4d087730bea 0x157c22885c10ed2 0x260c5ca84bb02c2)) (q (w 0x1dcc2fa8cf10ed2 0x1d9c47e87170b82 0xb1c42d84bb0b82 0x44417681331002) (w 0x7d40fc8299013e 0x23f412d88b6845b 0x44412dc5bd0ece 0x8b442d84510bee)))) (q (q (q (w 0xcd4148422d83f2 0x21a442a8893099e 0x14fc3ce87e70f7a 0x16f43b789410ade) (w 0x96c42d429181b6 0x44414885f708a2 0x8b60fa822d0ade 0x2d3212dcc4f18ad)) (q (w 0x27c308829185d6 0x96c45b429982c2 0x18b2155c161013e 0x1f74396801300f6) (w 0x100c224881708fa 0x8ec137809b0166 0x133c4b2817b0646 0x2d343d184d1023a))) (q (q (w 0x43c2fb8451092e 0x1dc44e187670e56 0xdfc4d082ab15c6 0x14fc3b4898303f2) (w 0x1dbc4a081110532 0x27c116825b0b7a 0xa4406d81f502c2 0x1ee44f822d013e)) (q (w 0x3212059c2a90525 0x16429181590382 0x239a087c3870aea 0x80411d810f0b66) (w 0x1ca2087c5750c22 0xabc3ca852d0982 0x22ec24c884502de 0x43c2af84510fe6)))))) (q (q (q (q (q (w 0x260c4d089cb02c2 0xdfc43785bd0ed2 0x44403d80db1122 0x15342cd407b83ea) (w 0x272c36b83ec821f 0x1ec45e41119306 0x3dc1f2845e80f7 0x58404f807b0e42)) (q (w 0xaf44b581b28383 0x9720fac3e51852 0x336a0fcc85b06ea 0x159462b41c18382) (w 0x1ec0e083e50e42 0x22da116c161013e 0x14fc148c32312f2 0xa66116807b131e))) (q (q (w 0x16fc3b388fd03f1 0x1c8414c899b0136 0x58403d809f03ea 0xa4426941c18382) (w 0x14fc39081c10172 0x27c03d822d131e 0x1ec1f287210aca 0x23f4643409f813e)) (q (w 0x2d2c16385bf0ece 0x27c1a084d30136 0x99462341c180f6 0xd042bc84d30382) (w 0x70604f807b1696 0x36c0b0894d02a9 0x27c2de8769138e 0x5542188b9082ab)))) (q (q (q (w 0xf7a0aac09f00f6 0x16720fac0db089e 0x5840aa81f50676 0x27c02c807b07ca) (w 0xf1422e41558382 0x27c03d83e5178e 0x239c66d816102aa 0x22f404f807b07ca)) (q (w 0x23fc2b78cda80f7 0x1ec03581610102 0x13cc31d407b81b6 0x36e2b68a1a813f) (w 0x8420aac61700f5 0x5860aa807b0906 0x1d5c14a857b0d65 0x18220e0c07b0906))) (q (q (w 0x5840e041f58af6 0x70665a8a9082c3 0x120c3ab821d0c19 0x2b4c3ca41f980f6) (w 0x1c344b5860c8423 0x3022116c07b0906 0x183409c8c9512b2 0x2a02132c07b0906)) (q (w 0x17bc5f0846112b2 0x1ec241870d045a 0x1ac4642422d84ca 0x120c3068757078a) (w 0x9940b0872100f6 0x1acc5c287208523 0x1ec241822d0522 0x5860aa826502c2))))) (q (q (q (q (w 0x29c2116c2e30c19 0xba412d4265879e 0x62c64a425b98ae 0x1834390807b0eae) (w 0x55403d848303f2 0x120c0aa87e902c2 0x2d4203dc16100f6 0x2d820aac5c512fa)) (q (w 0x2e1c41841618f02 0x48c090825c8317 0xa463118c0683f3 0x10a14ac7af07e1) (w 0x94415c809303f6 0x18842f54299846a 0xefc1e584b68557 0x17ac1d384b88573))) (q (q (w 0x5cc0c681bc85db 0xae03d802a8687 0xd8624f807b0945 0xfc21b1c3f11135) (w 0x177446843658a32 0xdd627985d286cf 0x30fa1efc8db1155 0x13142c881e10342)) (q (w 0x78618283368343 0x18845bf8a49106d 0x28e29680a28893 0x2b2a227c3e107e5) (w 0x309a23ec4f90c3e 0x2ec02c813f068a 0x125e5a0891e8907 0x1fd427982790906)))) (q (q (w 0xf8421d8acb0baa 0xf8424b4499884a 0x2c0c5884497884a 0x25401f831a893f) (w 0x109427e83f50947 0x25420744a987c2 0x129432182f2896f 0x2c341a283a900b6)) (w 0x5e7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1823994134176776196),(10,4464440851152175808532),(11,118486831746674119514849304),(12,89470251041299820634734616),(13,145140367032329),(15,11275534473),(16,13423018121),(17,13423149193),(21,136355080093915),(26,15089778950057228369924),(27,1531283802394238996),(28,1657386792527847503),(29,12949956637506920382468),(33,13691617436),(39,14942214005766452543494),(40,10920981438528873594905),(41,188023938146383),(42,1540300897387798553),(46,1148540514956066990),(47,311989605208896916046913601542),(52,130300248760393),(53,136903896236219),(54,2292105426830165765949484571869188),(55,17181843691),(58,1878015339741216787),(61,2089179),(64,136904634491092),(65,1261054626854281224),(68,10182836931263069331474),(69,10182981046451145187346),(76,129758010237125),(79,1153058409308135593),(81,14315182367881767813124),(87,10256632915856673923090),(88,10256777031044749778962),(89,11584834533905645518874),(102,10330861246014371799048),(109,1153061708514123951),(113,1144050657008746559),(114,881445952104505549421138804742),(117,1845887460767726323996291728719876),(118,122106156644342787438133278),(121,120411020501013),(124,162739801882641),(126,70125113921492577663877273),(130,175926021586973),(135,1612350795918270511),(136,1032469801194075023383621402630),(138,8597200656330323738793),(141,1117002666804420677),(151,127558852665513),(165,1297054836638056472),(169,88521290514584),(170,572023680512278583),(171,9445881502952087322776),(173,1044933531653185672),(174,25692219556204164505796614),(176,72544183289032224929685598),(178,5030631862445380626379100524970136),(181,17249018043),(184,1315079681447624741),(187,71335294340408090969014453),(194,1324087980348211239),(195,1324114368627277863),(196,18791727109),(197,8633832897761170505781),(200,846779546430988442),(201,1769943243812044837),(206,8523251547150365376687),(208,500954797045618511639514452023077033345028),(209,5192853994419858785923800360198169),(214,129205368479898),(215,2292184663154442202436387895115780),(216,1040444776170946718),(217,129205368488123),(218,1153053461707178164),(220,13135162754350449524821),(224,9445881507354227957935),(226,118779765956988535008526340),(228,1058443780376805540),(233,129206442090654),(236,544982288719847449),(238,11807330371545927622682),(239,1342130966160039973),(240,12027664488512367419461),(242,1657386792661942317),(245,14315218383487868837904),(246,16107577515),(247,8781713157805590667445),(250,1153061707843354799),(252,170427993563167),(256,113812272791734),(257,1914091971288031279),(258,1333126515751460872),(259,175925887361063),(262,195720317870121),(264,6247281772058539478965640878931972),(265,108207494967681382668419178),(273,1736709),(275,162730741145638),(278,1153061707239088311),(279,77380661380308926557708457),(280,131953275027628),(292,1396185709312139289),(293,4169450583507002105897),(297,828762948898160661),(299,66526628192333),(301,9408897950512796254391),(306,1657439569421631529),(310,7010587002960048496790),(320,534977052211652088029986547066041373081604),(323,6936839128509930887525012957429764),(324,66526158331924),(328,1085491220154327241),(330,6896229731067878753855875250782214),(331,1835195),(332,71636714043979869497786549),(333,130305752391836),(341,16712040673),(343,1387155418434150429),(346,188185324230183448801647394820),(347,918837140468826260),(348,9445809449759787311264),(365,14093884491595489140783),(366,118211795656857),(374,1153045214162165920),(375,139650796044470),(376,1121514519010992287),(377,345765603222500159560513645904926516519070),(380,15089787958356128956422),(387,136904298651801),(389,195717969240100),(395,11953868503918762827842),(398,17181483195),(399,1044962122311393487),(400,77380440014875344045146265),(402,1540282755446284355),(405,1612349146651025481),(411,12027664488512367419458),(412,12027736546106405347394),(417,8560118013150130151560),(422,84627500917452312196333588),(428,12545173138736813613076),(430,102816485244949),(431,235235811468354868127023104006),(432,1008928926440472734),(433,12544930000984536023060),(434,102765483893320848280944677),(435,139654083772507),(436,8560329705973794521246),(437,17181794491),(438,136902687924377),(441,129756130918580),(442,1153058409308160169),(445,1441218408460304429),(446,170428262178854),(447,14362288135),(448,6936791021113813442668),(456,23892369444),(463,2029326516585909895176),(473,1513270503128268872),(475,11073953900),(476,3813849393540614601612849593055706289086185476),(478,1121528263711826072),(480,846835010425752607643494711314),(489,1513254010252525640),(493,7822248249102035091608),(494,1080978823360118984),(495,1835226),(499,11806997194241259044896),(507,972894631594459205),(516,1144036913717919918),(517,9445854489604284637383),(518,112712626946228),(519,136903627808916),(520,136904768757976),(523,15772123292),(524,22952984583),(527,61151384105179070044934180040396210182),(529,1657386792662163501),(531,2679077),(541,1153058408100339881),(547,6912925703),(548,6247611106728605742460878182645813),(549,2555858464789129534723152861593606),(551,118761685950660),(555,136904768757961),(556,6789226074625289781384),(557,1148531167295135902),(562,8855491114250145751124),(563,1531273906789916740),(565,124258908332213),(574,1121528812796551337),(577,616563660731806546456424415383),(584,139650191056955),(585,170431214968879),(587,9187514494833447731350),(588,1153058408234655913),(590,1148544913539522743),(591,66196658576722972749758616),(593,900828239450275989),(594,104465954169001),(596,616564567426171255778903924888),(597,170432825581590),(603,9187446939737310593176),(612,1540282755446349903),(619,1612380483202375750),(620,7859159751647963676825),(622,614085967227612881314211463349),(623,68010047270111171422224520),(627,8781690628810659405990),(631,9372026984762365821119),(642,136904970084539),(646,16175161569),(649,23891517517),(655,1071985917353828522),(661,1441214010615504958),(664,277331515939561721611654660100),(668,71032693937112161206247610),(669,16175177884),(681,423386197688508441),(682,175929175818285),(684,1720444883556876335),(686,986403780672569493),(703,112161730027669),(707,66528037658660),(713,9445746397714729656473),(716,116558635663509),(719,8043627195683929669788),(722,1148554809748234456),(724,127558852591799),(725,614090803816416128958354473145),(726,1144030867007455301),(727,12550840429),(728,15905792068),(740,8560329705973794463902),(742,102816485245076),(743,1153058408503091386),(744,8671014676765800259753),(748,9445854489604351402137),(758,17181802557),(760,1148531167496462510),(762,3547457),(766,1071986469458690235),(769,1121520016971964612),(780,846779546229645466),(786,127007486206135),(788,59379332751380),(789,970579147049783329211019296774),(790,1769950938648330244),(791,140203236450487),(792,1787965337157812228),(793,14794631044877875544068),(794,175924880646176),(795,3187039),(798,140754200256725),(799,107603253436816251594113076),(800,27985281060),(801,15839223989),(803,3252489),(805,8121057316),(806,1044962122310475815),(807,14610163604140780027908),(808,1333099027826548774),(809,14942204997467551956996),(810,1860000941231734803),(811,14351918195407746891782),(812,7859128224800700661913),(813,14610172612439680614406),(814,15975263202939601338387),(815,1144042955796766823),(816,140753395081397),(817,1751969531393949754),(818,3514711),(819,3416379),(820,2367765),(821,3252501),(823,3186967),(825,3252503),(827,25691703047370650662649864),(828,1153061708514156719),(829,3449113),(831,131957302050973),(832,3186971),(839,3219749),(840,3252517),(842,3186983),(844,3252519),(846,3350823),(847,7822248250201748045976),(849,3449129),(850,1612349146651091017),(852,3547433),(853,3186987),(859,13135225826743652696132),(860,3449141),(863,3547445),(864,128657491050555),(866,3449143),(869,3547447),(870,3383611),(871,3285329),(872,13209309970786117189679),(873,968374537346662553),(874,968391030020972665),(876,1144046262788341919),(880,130857387475127),(883,2679109),(885,12618036865012607672345),(888,12545173125540526399508),(889,3252551),(893,124259244089522),(894,1933373),(895,188421),(897,127006345191574),(898,113262516822174),(899,8043600154838470156311),(905,16175169761),(906,3449175),(908,1657386792662171689),(910,1121523864993865881),(912,13825851550),(914,71939646596776409353797790),(917,3383639),(919,115461338890421),(921,65289853509026811628535944),(923,8523251547150365376681),(924,3449189),(925,130857655845051),(926,1148521271623344298),(928,633902372935392136912942972964),(930,3449191),(931,495452590168531014),(934,131404995747998),(937,3187055),(940,129758144315579),(941,1657386792662171695),(944,3481969),(949,579387977797812130688010534940),(950,65289410679062857581273236),(954,15772303541),(955,1053942376886517823),(957,126458804224199),(958,569483248557709473859642834972),(959,1076484567702298788),(960,3137657),(961,10920801280799883427865),(965,3088681),(966,4169446102449645084745),(967,255041944849009795357267329028),(969,1040432681274720406),(971,8302007728900203421846),(979,93701122929993591508942910),(1000,8191327264458147291295),(1002,131405465313438),(1004,574474002033287802400930152614),(1008,1153058408503115989),(1010,1153061708111470767),(1012,1153061708111790287),(1014,1153061708111732943),(1016,981897980142665818),(1018,1153058408100077721),(1020,93700385060214147364929591),(1022,855784546662473897),(1026,4058770141606545367113),(1028,9187491980683735875782),(1033,1153058409576882389),(1036,103371644043195086847918174),(1049,1080994218401947820),(1070,6287861445035046257876057496616964),(1121,1062978719843958949),(1131,7969961829224420925593),(1132,1044962122311188649),(1134,14462598659850004201478),(1135,8560329682882372378760),(1136,6287802019077125185725624316198916),(1137,8523409194030192017609),(1138,855786745484402842),(1140,15906726044),(1141,108208306737015008109715529),(1142,188029843783767),(1143,140200350539951),(1144,846776247693647893),(1145,13135149257849648267303),(1147,1531270607113986073),(1148,66526762426390),(1149,66526762426438),(1150,3383607),(1152,3088695),(1153,544992183921860649),(1154,136904701427881),(1155,170428262178838),(1156,633897843965326329546490347720),(1157,188186834870841032338734891012),(1158,1751936540138848260),(1159,130857655943355),(1160,1612350796187099174),(1161,14499483139698522718212),(1162,1261037034668236822),(1163,1148549312122773662),(1164,129758144315562),(1165,1531274456545533971),(1166,117112149319766),(1167,1121518367436087446),(1168,129208120131762),(1169,1657386792662163497),(1170,1297054836503805975),(1171,8781708649255677542556),(1172,195718774595620),(1173,1071985919098437788),(1174,103366643761306),(1176,130307900022971),(1178,21475328017),(1179,1396172513494884393),(1180,186923151433801),(1181,1396163717401862169),(1182,3481957),(1184,3481959),(1185,34156102471254296716828694),(1186,139654151905466),(1187,66524480446484),(1188,2924665),(1191,15503868087),(1192,3481929),(1193,1612350796187099206),(1194,4169459613245909671977),(1195,1153058408301502617),(1196,17181548747),(1197,66524480446500),(1198,28412966877251568434323481),(1199,968391031363518614),(1200,1540287703517159503),(1201,8523413693780588830886),(1202,1612476689999913039),(1203,2433145),(1204,3514697),(1205,140201558532283),(1206,8523364153085176234136),(1207,20671004677),(1208,8120729636),(1209,1153061708514443471),(1210,33618507613225018087701479953745158160681485336582),(1211,3088753),(1212,66527836299334),(1213,3383679),(1215,59377654865961),(1216,1121523865061073065),(1217,3416405),(1218,382843355748802585),(1220,3514709),(1221,229251731496980),(1222,66524010586132),(1224,8191340774156578275486),(1225,66526628192324),(1227,88255385108873683681992741),(1228,2547833),(1230,77077323017168709748220087),(1231,15906439365),(1232,22817710085),(1233,1153058408234655928),(1234,1153061708514517182),(1235,3481897),(1237,66526158290964),(1238,1697917539570868265),(1239,66527836299302),(1240,104466155479194),(1241,7932928714643804070041),(1242,66524614721568),(1243,3088705),(1244,3449209),(1245,122610177507483),(1246,972894631594926281),(1247,8523395679932774949014),(1248,129207314849979),(1249,3514649),(1250,594279229125663114352330514581),(1251,3416421),(1252,1013430327178879126),(1253,3416373),(1254,102266661724212),(1255,1153058408301519029),(1256,128654940790836),(1257,1153058409979633880),(1259,1153061707843354831),(1260,633902377437122862257100210328),(1261,8781695141208057634985),(1262,1612358493171146790),(1263,1612358493171146822),(1265,2916357),(1266,1540282755446136857),(1267,66527366266918),(1268,77380144830941916288123055),(1269,136903760986184),(1270,13691756731),(1271,70126220762173494508462216),(1272,14228742341),(1273,128657222787158),(1274,1387155418501259289),(1275,414377898989232148),(1276,1540287703718486089),(1278,8121057348),(1279,195720318197833),(1280,1531274456545533977),(1282,140203706294462),(1283,188022327468054),(1284,14315015698961427202052),(1285,66526158331940),(1286,8523251546600273944726),(1287,1603343596932210761),(1288,1441184320042999840),(1289,169328750534692),(1290,88521290481813),(1291,139653681676340),(1292,1396163717200535577),(1293,1153061708312797359),(1294,170430141227039),(1295,66526628192276),(1296,16712081644),(1297,633897843965326328996734533792),(1298,544997684701651024),(1300,1333127614860410888),(1301,113262516986039),(1302,186922681573396),(1303,3468379737511575207961),(1304,195720318197837),(1306,71032693923596414051778719),(1307,1071986469458731210),(1308,544986138151395353),(1309,128657088274516),(1310,1612349146650828841),(1311,1387155418031357977),(1313,9445881514501926084833),(1314,1153058408234393753),(1315,104466155479210),(1316,169328817643561),(1318,170434436251703),(1319,1603343596931948585),(1320,23892369516),(1321,1040453574143418569),(1322,23892369573),(1323,9372026982009962094644),(1325,66526158290973),(1326,999917878962200774),(1327,89463499352823209046384676),(1328,1153061707239088287),(1329,1071984270166999209),(1330,1860056470931497033),(1331,17181794485),(1332,131956026589296),(1334,1153061708111864030),(1335,124258908332215),(1336,1657386792527724585),(1337,195720653414436),(1339,20669964333),(1340,9445854480257496055977),(1342,8302034751047589240992),(1343,4058770141606545268804),(1345,70125667467947571225632921),(1348,1053958868621434964),(1349,8302021240249378291910),(1350,1540300897656692806),(1351,170431751839791),(1352,1153061707440644286),(1353,1058450378587521197),(1354,128657088569428),(1355,1004406083547447455),(1356,66524413337620),(1357,1071985919434211494),(1358,841827035144166993446876348422),(1360,8781690634858913194150),(1362,8523251548799699968169),(1363,128656686538949),(1365,14631256191),(1366,169328750534697),(1367,7859263338287885222045),(1368,17181548741),(1369,139652607492155),(1370,17047437371),(1371,1153058409308496073),(1372,1153058408301666473),(1373,8560329705974331408550),(1374,1441214007326769193),(1375,1657386792661942313),(1376,7932955736791659724953),(1378,8191327264458147291289),(1379,999917329071923353),(1380,1117012561603805220),(1381,1153058409375523029),(1382,128657827389637),(1384,1603340845535633449),(1385,169330495365149),(1386,8670987630975558926500),(1387,1153058409308414153),(1388,1603340846676647972),(1389,544986138151395347),(1390,1333126515751460900),(1391,162730472669201),(1392,1144016572148334655),(1393,1612349146651091011),(1394,1477227411921223688),(1395,2097213),(1396,139654621249656),(1397,8855473082259450224692),(1398,1441214006856900640),(1399,1144006672785481777),(1400,1071985919501590694),(1402,51509674140279809521450803599419424772),(1403,12101964876264102830088),(1404,98966449619093),(1406,1333094629511577608),(1407,162731278016519),(1408,120410617757855),(1410,15772303538),(1411,15772303543),(1412,1531274456545533981),(1413,128656552321223),(1414,128106796474565),(1415,11806425148020826218537),(1416,120411020501140),(1417,968391031967129748),(1418,118211795820740),(1419,9777116656828877504516),(1420,7859258839086237180056),(1421,13624737989),(1422,972894631594909896),(1423,13134590733973505613865),(1425,22951944199),(1426,123709488275604),(1427,1080992565509857332),(1428,162731278016529),(1430,202317723713553),(1431,1747441190875791432),(1432,117661368910023),(1434,1441214007326769199),(1435,10330559516384411435016),(1437,16175079612),(1438,180333329285137),(1439,118761551708229),(1441,8892389116999288766630),(1442,1387141674135920659),(1447,1835135),(1448,1720444884026638391),(1449,9445746394416664510616),(1450,24764055620),(1452,900822185760301114),(1454,544997684701659216),(1455,1144006672784990245),(1456,115461271264321235625959518),(1457,140750710350011),(1459,139653681234011),(1460,13691756725),(1461,1013427028241252500),(1463,7859159753297432559769),(1464,195720653479981),(1465,210470662272342588258800156676),(1467,1153061708111863998),(1468,4685981958108659228713),(1469,986405429537317021),(1470,1333127614860410916),(1472,1153058408234295449),(1473,23892295748),(1474,140203907621071),(1475,66527701671977),(1476,11363613230904304377892),(1477,170432825581606),(1478,1062978720179380399),(1479,1085498367852232874),(1482,1531399800871174173),(1483,186922681638989),(1484,892989),(1485,140203706294494),(1486,14093884491595019575358),(1487,1540282755446136863),(1488,1612358492499927119),(1489,14647174204573161676866),(1491,120410819035284),(1493,1144046258962169919),(1494,1121523315305283753),(1495,17114603708),(1496,140202833854654),(1497,1540282755446333513),(1498,633902376736029476273035395222),(1499,1144045709810909342),(1500,8670825501388973662362),(1501,169328347815956),(1502,175926021562405),(1503,1441321209710420013),(1504,1121528813870391512),(1505,1531283802394566724),(1506,7932955736241568293017),(1508,1148554809949610209),(1509,131954214576300),(1510,140203907596478),(1511,1540300897656692758),(1512,1540281106178498585),(1513,119859452297371),(1514,140203907334319),(1515,10330568524683647590420),(1516,65893467783028445508092062),(1517,17114693857),(1518,1720444884026581023),(1521,16175079605),(1523,13221437548),(1524,75263565298804501731590297),(1525,66528037658692),(1527,103915929796773),(1528,1540282755446251587),(1529,17181843643),(1530,968387181864665239),(1532,103915929665685),(1533,7896035226496384942232),(1534,10330559516384881221640),(1535,23891640325),(1536,122607761555607),(1537,128655075303487),(1541,136903627808964),(1542,544997684701659177),(1543,1121523315305259177),(1544,116560715833428),(1545,1062978719843958971),(1546,594281949503941168045306396694),(1547,16175079611),(1548,2080992),(1549,1153061707843092655),(1551,115461271246282647860666462),(1552,14631256171),(1553,15772303547),(1554,140202833797310),(1555,1121518367436087494),(1558,8523224525002509721750),(1559,130857723322570),(1560,140203773452446),(1561,1013427028240834708),(1563,1040432131384615062),(1564,103914654646424),(1565,17114734773),(1566,1040435979809628329),(1568,131407411994782),(1569,131406606483647),(1570,16040845503),(1571,130857387475110),(1572,140203706294479),(1573,9482639886412710297796),(1574,7010587004609718722710),(1575,1148531167496429742),(1576,140201558532279),(1577,1153061707239243959),(1578,846779546229661850),(1579,1148547113099706558),(1580,7859258839082276978741),(1582,9445746394416463519904),(1584,10805797016),(1586,13577312604388932247593),(1587,15839363259),(1588,17047568570),(1590,7822252752701058416789),(1592,15704998015),(1593,1765429197884588056),(1594,1441185969176051741),(1599,1080995317913796767),(1604,999917878962077719),(1611,102265185853589),(1613,74961223073362758620119098),(1615,131957099847792),(1616,9372026982006338297924),(1618,229253879078941),(1619,628943057840675982739585441860),(1621,103371643980144688172294198),(1622,628946084140262229470769823865),(1624,24025817095),(1625,824258248618221716),(1627,824258248953856148),(1631,15503868085),(1632,71032472495102539003814066),(1633,1080992568865448047),(1634,6936804533563976687785),(1637,94908941818863002369474586),(1638,122608030015637),(1640,67405510600343111440179366),(1641,1261090910939324436),(1647,129758144315565),(1650,837769594772381754),(1651,15839363253),(1655,1612349146651041871),(1656,21475344401),(1658,139653681954902),(1662,1058469622188753103),(1663,986407079945781434),(1667,846777347407683748),(1668,972894631594533017),(1674,7010587004609114611861),(1675,15168323767),(1676,123709756727498),(1677,927842140230459543),(1679,120411020501188),(1681,113811936993429),(1682,628946083992490100903155580988),(1685,28110846062271158846357508),(1687,837769594772856854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2105252 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1284252805b0811 0x12961d480990c86 0x2da4269ccc50085 0x18842078093094a) (w 0x2e417984150466 0x13f42e584f3092e 0x10941f084990c26 0x13f424b84830952)) (q (w 0x21e2179cc0b09e6 0x12a655584a59566 0x22ba26dc23d0c31 0x22fc270c5db0bba) (w 0x1045868c0a89d7 0x12841e18cde89ef 0x347a285c03d11d2 0xf4474850b0132))) (q (q (w 0x14563bb825c8a17 0x11bc2858c15117d 0x106c20a809b016a 0x188421283e109ee) (w 0x308c1b944f78c26 0x10c1d4809909d6 0x13dc605840f011e 0x266310861307c2)) (q (w 0xb7404c80b7092d 0x11f427e84f305e6 0x120c24b40998932 0x16e425f867e85bb) (w 0x15c118815b0be6 0xf42078bf90176 0x3004613835b096e 0x9e416e847d07c2)))) (q (q (q (w 0x1c7421289810bae 0x315417a40bb8132 0x56e11e89ed1982 0x177c43a89df10e1) (w 0x22fc60f87850e8a 0x2be4566815b05e7 0xf84588849f092a 0xc643108613084a)) (q (w 0xbca0adc46f05ba 0x11bc16e895f0646 0x8f414f42f3923e 0xbc418c82f313da) (w 0xc8c0ad84a10276 0xcec309891f0c42 0x11f405d82dd12be 0x26042eb82790932))) (q (q (w 0x302c04c871d084a 0x56e01f80948177 0x260460584a3081d 0x175c13c80bb12da) (w 0x26604c871d084a 0x216205dc489095d 0x1c1c44e42dd85aa 0x2b842488ce485e3)) (q (w 0xa7409c8bb685e7 0x177c436435b8546 0x71615681c486e7 0x201a23ec4371621) (w 0x6da241c7ef00f6 0x26fa248c15903da 0xc8c20e44958852 0x17fc04d846f12f2))))) (q (q (q (q (w 0x24aa24bc2d504ba 0x1cca0e7c03d039e 0x7f45ed449f87ae 0x5b43a044a1975e) (w 0x250a25bc1810456 0x7dc11844eb865a 0x7441728bd88463 0x12240e041d180f6)) (q (w 0x8f40e8845a8383 0x18845a741d18e42 0x17bc3098621117e 0xea42bf445b8576) (w 0x22c227bc3f307ea 0x142e2ff85dd0a92 0xbd228bc06b07bd 0xea41f9451980b6))) (q (q (w 0x1fb46278c248a53 0xa142ea455f8fca 0x110455c80c1047e 0x179443f45658c42) (w 0xa1427980810afb 0x214c50c89eb0baa 0x23f406083e9145a 0x28644f584108b07)) (q (w 0x28b443388530b06 0x1ad447e8085047e 0xdac4fa86bd1312 0x159431085ef054e) (w 0x1c8424687e88823 0x3c12f87b68acb 0x2446194583801a 0x16761398ac08b37)))) (q (q (q (w 0x1794454807b1139 0x12ec5a145a18bbe 0x15a42b387208b47 0xfe41f0844c8acf) (w 0x31c435b456987f6 0x22c22d3c769138e 0x1c822dac8af0b0e 0xc7c1b445cb8ae6)) (q (w 0xda604983f4863f 0x6640e98573043d 0x75c49641998e42 0x175e2ee8820843f) (w 0x23222f3c5db115d 0xbd2308c8b10bc2 0x4e6151829d0272 0x6865b8852f0341))) (q (q (w 0x18e627e8457117d 0xe2231dc2df1771 0xe8e28e85230746 0x2a82322c5b307ca) (w 0xf1429046498ae2 0x8d4151466d8a3a 0x18b418689128ceb 0x146602c85188c5b)) (q (w 0x19f62a58cef0b1d 0x4c6099813104dd 0x1c82349ca351601 0x2aea2b0c5610ac6) (w 0x4fc3904563897a 0x1a9e2478720827f 0x182c63f83cb06c1 0x1a9a1b0c6130c1a)))))) (q (q (q (q (q (w 0x9cc12846a7891a 0xfc484408d811a 0x1f7c3dc804e8d63 0x308436088728d67) (w 0x182c0a086088d7b 0x13845b388b48d83 0x2f543538bcc8daf 0x1b9603d86bc8dc7)) (q (w 0x187c5f98a210a66 0x288430f8bf3128a 0x1ba6167886c8c3f 0x2e1437180db189d) (w 0x1b8e3728c6881b7 0xef2372c5e51159 0x63c4b143bd8c3e 0xa7c09e841c831f))) (q (q (w 0x21fa09ec0f1152e 0x102c482429f941e 0xd04370440b89e6 0x74c32246ef98a2) (w 0x1bd624d897283a7 0x1ac625986b102a5 0x1ac4259c1330965 0x6b45e981b28d63)) (q (w 0x6b61f281d3188a 0x210a0e9c4890c11 0x20b42a0845b12aa 0x2f6439e47078bc2) (w 0xf2c63f8581042e 0x8e4171822d0c16 0x21fc16384ea845b 0x10ec178889d06c2)))) (q (q (q (w 0x10ee4aa882c86c3 0xb94275c6a7052d 0xc861b683208b03 0x182c1e58c7f03a1) (w 0x187c36b86130c1a 0x10ac44e41d18d7a 0x31241df82b90346 0xb9c17281530e42)) (q (w 0x116c4218613058e 0xa9c150436d902a 0x26ec44e821712ba 0x182c612846f0d4e) (w 0x19fc40a836d0c1a 0x116c42182ab0642 0x187c309822d10b2 0x18444478707052e))) (q (q (w 0x184c1168859115a 0x1af436b85e10c3e 0x1fd424c836086db 0x216445686130c3e) (w 0x184445685410876 0x187c309822d10b2 0x116c2f088430dae 0x10ea1b0c36d0d7a)) (q (w 0xdb41b083bd0fea 0x22b442188590a82 0x8b4308845b0bc2 0x1b5c30f86bd0c26) (w 0x14944bf883086c3 0xef415582a70fea 0x212436b86130bde 0x1af414b86bd08b6))))) (q (q (q (q (w 0xdb61b088b8852f 0xefc21581a31145 0x54c3908c490572 0x206c16382e705ca) (w 0xaac190867f03a2 0x184425b883106da 0xa5c44a845b1092 0x1af4309822d10be)) (q (w 0xd8436b88c10c3e 0x275c0fa85f08347 0x16040fac60d03a3 0x1af436b86130346) (w 0xae61418374852f 0x7d414b8c1b09d5 0x1af436b86130346 0x5ac31e806a8347))) (q (q (w 0x1ae0d1807b18d2 0x213a0b5c2791759 0x104c38141a385aa 0x50411d8be883eb) (w 0x10cc46b8341158a 0x10cc56288d703ea 0x7d42db879283eb 0xfea0fac27b016e)) (q (w 0x244659427b811e 0xd862148796852f 0x174439085710e49 0x182c2bb86a686db) (w 0x15921bac61b0c1a 0x186c1ba82e705ca 0x1f94175856485cf 0x27e4052881085d7)))) (q (q (q (w 0xefe40c8cab0806 0x2e7a0d1c1a31071 0x15bc51b441388ea 0x1266119859c8877) (w 0x267225bc2390c75 0x141403544eb80f6 0x236119808c8acb 0xefa2c0c23b1365)) (q (w 0x1ec11643bf87fa 0x68601981a0845b 0x2b122ceccb11215 0x121c52e45d1885a) (w 0x130a1ddc3dd0776 0x1a9c30643dd8c5a 0x184630b82eb0fca 0x18b624580b50929))) (q (q (w 0x9ba1abc3d106ad 0x25d231dc1950476 0x21a45b98315014e 0x12ac5de830916f6) (w 0x1d8447e85f50986 0x1dbc3b38773138e 0x3fc2df864b0ed2 0x153c0f7852511d2)) (q (w 0x307c5a884bb0a7e 0x1ee45f1887505e6 0x31a412c87990fbe 0x7be4378aab0bee) (w 0x2e2c2958b87030d 0x1d9c3b988fd0bea 0x18f62a482d50b7e 0x29c0908c7507b9))))))) (q (q (q (q (q (q (w 0x1a5c34d86b30a56 0x1e643ef87b90c7a 0x1dcc2fa854f05aa 0x16fc3b489c716e2) (w 0x96443a82db1a5e 0xb542ff81ef1076 0x21bc2fb8c690a1a 0x46425385ee83df)) (q (w 0xc245d38d1f1322 0x16fc3b489c70986 0x149429b88e90d26 0x339c41d42db87c6) (w 0x1dc2ae8947070a 0xfd425385388abb 0xf8c2ae83e316d6 0xb6c2f982a70bd6))) (q (q (w 0x17dc6348aab10de 0x1bf408842db8bbe 0x84429683591a56 0x1e643ef87b90bba) (w 0x2b4c4e38b711306 0x21d42df87691396 0x21dc673883b0c46 0x125a1acc5df0556)) (q (w 0xd6443444978a92 0x272455543598bbe 0x12fc68b88508abb 0x177c2ae809b0956) (w 0x17dc6348aab07ca 0x203c18981d88abb 0x1574214842d10ce 0x17043b388fd0bbe)))) (q (q (q (w 0x18f604386f08abb 0x7aa12bc51304ad 0x264c088830f121a 0x1f7c3dc83ef15b6) (w 0x271c12b89830f32 0x25c20f5c5c10ed2 0x7ac695816f1712 0x271c3cc87df04ae)) (q (w 0x1da44c189cb0c7a 0x184442846938b82 0xa5443c88f90156 0x18f412385dd08a6) (w 0x260c3ef87b90d26 0x114e2de87691396 0x165c2c886cf0765 0x11b429782290e4e))) (q (q (w 0x23a40bb42299a56 0x2aac2ee822901fe 0x2f8c30b887510f2 0x219c3cc87df14ce) (w 0x5dc229883a82ef 0x1d84184831307d6 0x21e2114c5bd0ede 0x7a469585dd17b6)) (q (w 0x131c1d9c4c30a4a 0x1da44e3822914b6 0x8a63cc87df0b7a 0x21e2229c5b10bd5) (w 0x114c30b855d8aba 0x5dc2928b5488a7 0x346429c89f119ce 0x21e455583e508fe))))) (q (q (q (q (w 0x114c41d8a670c2e 0x114e114886b07d2 0x296c3b489c70765 0x1f7c2298a0b0b7a) (w 0x252428943b38f32 0x20ec03d855c88a7 0x1fb42c987208a27 0x21e430b84890382)) (q (w 0x21420e0c5131556 0x1d430b855f013a 0x34ac2ee845510f2 0x28fc08681e7052a) (w 0x20ec0e0880f1936 0x260c4e5876102ee 0x219c2de87690ede 0x21ac184831307d6))) (q (q (w 0xfa422982290766 0x16ec3cc87df0f72 0x17ac08c88e8813b 0x1a22086cb250bde) (w 0xbfc055814b07ba 0x17d450e893b04ba 0x1dcc0b789c711fa 0x16fc32587690ece)) (q (w 0x5de3cc87df0f72 0x203c1de841110d1 0x5dc43b8bc90642 0x299c41d824b104e) (w 0x21442f782a710ea 0x70643581778c22 0x18243058489058e 0x2f6c29288e901fe)))) (q (q (q (w 0x288c43541e780de 0x8040f381770c0e 0x203a0bbc2c705de 0x21a404084110572) (w 0x2aac125847d104e 0x5dc1ba887905e6 0xa9c08c81171076 0x149431085ef14ce)) (q (w 0x3fc29988750a6a 0x844434417791d2 0x1f7c3dc85dd05b6 0x16fc3b489cb0f32) (w 0x2d7429f81e68423 0x19f450e89750726 0x2ddc548887110d6 0x20ec0b7821110f2))) (q (q (w 0x3fc3ef87b914ce 0x25043b0864b11d2 0x130c3b388fd0ede 0x21d42df8769138e) (w 0x5dc43b88510a66 0xc544ba41e78a4a 0x2ef4434812b0072 0xbcc16d81ef0956)) (q (w 0x21443ef87b910f2 0x25ec3b787610c96 0x1dcc2fa876711fa 0x16fc3b489c70986) (w 0x27454e41ef90ea 0x130c4c187df0f72 0x299c41d8769138e 0x3fc0f786170c96)))))) (q (q (q (q (q (w 0x14cc2df852511d2 0x702108c17710ee 0xb1c1088869021a 0x21dc0f7861703ce) (w 0x3fc299852502ee 0x23c450f410d91d2 0x20ec5b482330c96 0xb6c434809d03d6)) (q (w 0x184443c85350a4a 0x2d644c24177821a 0x204153883b156e 0x17bc533880f10d2) (w 0x21dc31083070b9e 0x184443c8aab02ee 0x5de2f5810d821a 0x70611f840d06b1))) (q (q (w 0xc4c1d583d710cd 0x21a404e89930612 0x70441d8ce7070a 0x21dc0bb82db0be6) (w 0x276555810d0556 0x27443c810d17b5 0x13ec117409d8dc6 0x5de04e886e821b)) (q (w 0x2a2a0e0c2eb06e9 0xeea0f3c33f07ca 0xda45a981eb874a 0x7be21b83e11816) (w 0xcaa108c621156d 0x2b4400b42298aae 0xcc1ce839507ba 0x28c0b784ca802f)))) (q (q (q (w 0x4dc07d422f9412 0x92e2d988d8826f 0x105405a84bd063d 0x1c8205ac24b0836) (w 0x11ea14ac4870916 0xee09586ff0076 0x187433c86a70c11 0x17624d805c8573)) (q (w 0x2dba175c16d073d 0x122c3e8431f84e6 0xd0e00e83428657 0x5da1acc5f10c19) (w 0x13f42d243698bbe 0x21444743758882 0xb9c0354395902a 0x179450c8814873b))) (q (q (w 0xe740bb844500f6 0x130a1cfc7230d96 0xcb435283510b16 0x215442983518626) (w 0x271c4a88941073e 0x10dc220871b0e3e 0x1d0c475857c873f 0x29a41cf83bf08de)) (q (w 0x1ec30d84450882 0x6ba1d2c39d02ee 0x1fbc43f888f0a7e 0x271c4f185e50c12) (w 0xe7c1df846f074a 0xe740bb8a690c36 0x1ec2228441086e 0xe740bb807b0dca))))) (q (q (q (q (w 0x704035439f8c3e 0x10ac2d0861b073e 0x1aa0e0c39d02ee 0x7060e0839d9792) (w 0x1ac2f282e70139 0x1b0450d872085cf 0xb94353439f9892 0xe7a1d2c60b0c12)) (q (w 0x2fc06f43b38c36 0x54408c84b906de 0x16942f78bdb11d2 0x1b0414286090912) (w 0x7042ea83750766 0x140a05fc06b0c36 0x7042d2839d0c3e 0x8043584285817e))) (q (q (w 0x154c40a42018c1e 0xdbe2d0807b0bca 0x1ec1b782e710b1 0x804237848902ee) (w 0xe9414284f90642 0x7042d283b3073a 0x1aa05fc0bf0c36 0x2fe05f861b14ce)) (q (w 0x806353857700d5 0x12cc390857500d5 0x70430d860d043a 0x2fe05f8201017e) (w 0x302a0e0c54d0c55 0x2c9406b84b903d6 0xaaa0f5c6210856 0x2b9c22442018a4a)))) (q (q (q (w 0x80456c873f0d7e 0x213c41b816d1136 0x18845c080bf1116 0x15941b442018856) (w 0x18842ea81eb0402 0x18844ab41eb8856 0x7ba0f5c1eb0856 0x113a0f7c1eb0c42)) (q (w 0x56c58642018856 0x2b2c0f781eb0402 0x31741dd415b881e 0x302c5928a150972) (w 0x202424581eb0856 0x56e31083e102b6 0x15ec0f7c6a706b1 0x80630b83a50af2))) (q (q (w 0x196a10ec4f513b5 0x27ba142c47108ea 0x197c46342ab89ea 0x260c1b284c685cf) (w 0x150c4574321938e 0x28ac14e43599162 0xdbe3f0808086cb 0xd6c09c821909c5)) (q (w 0x141404e4219853a 0xdd603580bf156a 0x1414220836f0949 0x846310821100d6) (w 0x329a1b7c6a5118d 0x75428f853f0ae6 0xd6a0eac3091116 0x71c059439d86ca)))))))) (q (q (q (q (q (q (q (w 0xb1449281db0202 0x408c86870d5e 0x2ac0a280df121a 0x241c0be82fb0136) (w 0x7ac43282f31152 0x6944108307088a 0x1b3436d830b00a2 0x272c49e89a711fa)) (q (w 0x5b455686bb0d6a 0x5dc153884f0456 0x188428285ef14ce 0x20dc01187ad0f9a) (w 0x1ac28482111116 0x187c46840018b12 0x9a2000c8bf0002 0x1c0a011c19d1a36))) (q (q (w 0x191c00c4051816e 0x660b68a730c9e 0x1da2059c3e30dad 0x299c37140df994a) (w 0xce437383168203 0x16f44bb859682fb 0x1dbc4a88b3c834b 0x79e21481e6838f)) (q (w 0x22a40ea85250eb1 0x33fc5808d190e42 0x10dc0358b1b19fa 0xdd445f860307c6) (w 0x141425241d5917e 0x75404088bf00d6 0x84631085d283d7 0x40f584f3117e)))) (q (q (q (w 0xaa42b2887883d7 0xa0c4278821130a 0x42d681eb04fe 0x18e40ea889b117e) (w 0x26f402140018002 0x12ec62084e883ab 0x13b40d287fe83d7 0x19403389ff0fc6)) (q (w 0x1f3c04887e7006e 0x271c4c189c3019e 0x18c2e187690ee2 0x2b7c030819f01f2) (w 0x26dc49a42fb80ee 0xc2e15383078b7e 0xbec11b833984aa 0x67c07c8adf02d2))) (q (q (w 0xbee2df876f134e 0x1fca1d9c5df0001 0xef653383bb8c42 0x1fca1dfc2fb1006) (w 0x272c55687df0a0a 0xefc3eb80f90d42 0xbee17d8803033e 0xefe40189671651)) (q (w 0x269c0d4817b0b45 0x19403085bf0ede 0xf7630f880305f6 0x269c596864d0351) (w 0x1842df876f0ec2 0x1ffc17d84bb00ca 0x2e642cb42fb87ba 0x1a8c36f875f126a))))) (q (q (q (q (w 0x19403380f9134e 0xef41ee87ff033e 0x2b7a17dc2fb1006 0x24d21dec5bf0f16) (w 0x178424143dd854e 0x9cc3ed8cf105aa 0x33c3e783dd049e 0x1dc43b989c30bea)) (q (w 0x1dac03080630b7a 0x11c012804505f6 0x1dc01380490052 0x1ac40143398672) (w 0x1aa19cc2fb0672 0x1f5c1df83dd85f6 0xef219cc339081f 0xf74401833902d2))) (q (q (w 0xbec11a86e28673 0x201a17dc40f0672 0x6043ed43398bba 0x116c2ef87de8303) (w 0x1d7c351819f01f2 0x187c3ff8549165a 0x9401482fb0efa 0x11402380270092)) (q (w 0x3e63f980bf100e 0xef640380bf0fe5 0x1f3a1dfc0f9077d 0x93c03b8273019e) (w 0x1dc415389c304aa 0x18403185bf060e 0x5a411980f91006 0x200a183c7d715be)))) (q (q (q (w 0x60207cc0f912ce 0xefc07c81a9060e 0xbec3be806500c2 0x9c02480250052) (w 0x33207cc045008e 0xc4c0e340cd8136 0x6063f387e30b7a 0x6a640386110ff5)) (q (w 0x6a20e3c1730cb1 0x6943f785270bba 0x13ec27a87ff0056 0x19c0e381810686) (w 0x1f4c11985bb00ca 0x13d457b402b81f2 0x12ec27489db0646 0x15243fd87f7032a))) (q (q (w 0x1f4c03080670a86 0x2544596853f01f2 0xc2c12841818ec2 0x1dc44e180cf00ee) (w 0x9c403080630b8e 0x1f3c11980f90fa6 0xc1e0b983da85f7 0x9c417d802b0fe5)) (q (w 0x1daa015c0f90fa6 0x7c427b42fb8bc6 0x60448881a88617 0x17043b789410fe6) (w 0x1f4c0ca877d02f6 0x124012802901f2 0x6060228047004e 0xaa43ef8c170fe5)))))) (q (q (q (q (q (w 0x17043b985f5126a 0x1ffa0d4c02b0fae 0x3320c0c1a90302 0x18c133826f04ee) (w 0x60407c87d300c2 0xaa416387df0472 0x270c2fa89350602 0x1f5c2e087710ee6)) (q (w 0xae03280630056 0x33c2066c9ed175d 0xe920c0c5c5136e 0x1d8430b85950a7e) (w 0xb543b787df100e 0x19c0c085bf0592 0x1fcc01587db00ca 0x15ac0f740678ffe))) (q (q (w 0x6a630e82b90cf2 0x6a43ef806f05f5 0x1140148025004e 0x19c3118049008e) (w 0x201c16a8180804b 0x1fcc01587db004a 0x9e2d98aba804b 0x2d72014c093056d)) (q (w 0xef4401402b8a82 0x2ff43f34045804a 0x1b1412487eb0132 0xb5418086dd0cf6) (w 0x9e43eb87cf0fb6 0x184031827f0506 0x1f4c012880300ca 0x1fca022c04501f2)))) (q (q (q (w 0x200c02284f30422 0x11607c87d3004a 0x2043f780bf0671 0x1fcc0128803008a) (w 0x200c2ee83bc808b 0xeec4094047804a 0x11c3f7804500d6 0x6a012c0251006)) (q (w 0xe0128003162e 0x15c02c83650271 0x11e0788416808b 0x9c4024c4bd0fb1) (w 0x83c4d24057987a 0x1eca030c4ed13d2 0x444f3406395fa 0x1f0a032c7cb001e))) (q (q (w 0x177c3dc4067817e 0x26631087c28103 0x19205fc5bd0f95 0x9dc2c040f18132) (w 0x60624385d081f3 0x97a0f7c5e50f71 0x268c34f420f801a 0x83a108ca4504ea)) (q (w 0x1eea133c6cb001e 0x10bc0b487bd1252 0x9d44e782111346 0x111c3df82670f6e) (w 0x1d0c4e3874b01e2 0x84603287b51962 0x444d18ae50f79 0x1efc03280f10016))))) (q (q (q (q (w 0x9e42c14267888e 0x29e413387ba84eb 0x3c422387bf04ea 0x1b2c3a4896900ca) (w 0x8440318cb10e96 0x2c658874b0d52 0x13cc2ec4063801e 0x19417587b280cb)) (q (w 0x10cc52287b70f6a 0x3c005800d03ea 0x19603187c50132 0x2b2c3db86770f79) (w 0x13cc205894f0f6a 0x3c005800d013e 0x1ec403187c50132 0x56c3e1406580ca))) (q (q (w 0x26456b842513a6 0x2f0204fc0630f8a 0x28a43e187c90856 0xc4c1a987010d52) (w 0x1943d9809f0f7a 0x4404c8ad70f76 0x18c3e2800f0016 0x1be43958b2280cb)) (q (w 0x2c008831306a6 0x26603287bf0f7a 0x1eca04fc61f0f91 0x10dc0b580f19452) (w 0x2c51787b70f86 0x26403187c5001e 0x101c38f89a7013e 0x4403287bf001a)))) (q (q (q (w 0x10dc60780f082b7 0x18c3e2800f0016 0x117a04fc09f0132 0x1c04354809f15f2) (w 0xf8c23e830906a6 0x11cc3e087c30c06 0x44060815b08de 0x26403287bf0016)) (q (w 0x1f02032c0670f9a 0x18843f0809f8bba 0x1943d88099087e 0x1963e180670f9a) (w 0x1eec27884570f85 0x19603187c500ca 0x19e032837f0f95 0x10c405a409987fa))) (q (q (w 0x238a05ac4f5067e 0x3c619f84f50496 0x56e2e189010b05 0x5ae03289990f95) (w 0x1f140b5862f0b05 0x5ae04c87bf00c6 0x7d6005801115c9 0x3c3b388fd041d)) (q (w 0x1f242b386e0841f 0xb843908a290682 0x1f14007800b05be 0xd74065421180c6) (w 0x3410884990f62 0x69c0b487711386 0x2c007876f134e 0x1f34040820f0f6e))))))) (q (q (q (q (q (q (w 0x3459b420f82d6 0x2bfc3da42118016 0x16fc3b789a7041e 0x1f2c1bf80650f96) (w 0x19405f420f80ca 0x92e16a8260817f 0x106405a81f50f75 0x1dbc3b389510e56)) (q (w 0x1ecc3de80630f8a 0x92a05ac0bf041e 0x1d9c47e800f001a 0x1f2c0b587cd0b82) (w 0x159c27740bf80ca 0x3c427381eb090e 0x2e40fa87bb067e 0x1edc0ca8c37187a))) (q (q (w 0x106410887b5017e 0x1dc44a8872b1386 0x17043e1876f0ece 0x83c3d980b50f62) (w 0x18c3e287bd02d6 0x16a205ac0650f96 0x18c3e284f5067e 0x12ec2ed87c6817f)) (q (w 0x1f1427a819509ca 0x3cc3e0416b80c6 0x1cac4e18a8d0196 0x170421a87670ee2) (w 0x2c00680110f86 0x1efc03287cb016a 0x9dc024802281e7 0x5ac19e80f30f62)))) (q (q (q (w 0x65427a823b017e 0xfea011c0630f8a 0x11bc21c84b101a2 0x101c18483cf0f86) (w 0x2544395835306aa 0x1efc2de876f0ece 0x2c0068011016e 0x12605a80650f96)) (q (w 0x32c03b8b2500cd 0x171c3e187711386 0x2c00680490f62 0x1f2c01187bb016a) (w 0x2c9405a404980ca 0x2a345d387c0817f 0xc2403b80bf0f7e 0x443e183530196))) (q (q (w 0x254405a800b001a 0x270c3b3872b0ede 0x8c3dd85bf0ee2 0x202011c0650f96) (w 0x1ec413b8c2d0472 0x18c3e280490046 0x1ed40b482968047 0x1dbc4d38aff034e)) (q (w 0x1f2c007800b0b7e 0x3e3d980b500ca 0x18c3e281e7013d 0x25441fb83528093) (w 0x542e380770ede 0x3c3d880490f76 0x1efc48e87c30842 0x4401187b30132))))) (q (q (q (q (w 0x1943e5800b001a 0x13ac0f7400b816a 0x1f3403d87c1016a 0x2e03387c30016) (w 0xfcc6848b630589 0x185c2508baf0b36 0x2c0ad400d8872 0x21e2005c0650f96)) (q (w 0xc244b8400f8bca 0x5632485ca8023 0x8e27a84bb06d9 0x244a024c0251411) (w 0x943274063804a 0xd6012803480cb 0x18ca033c0250ca5 0x940274081804a))) (q (q (w 0x9417c404f8016 0x2c32b40998016 0x9432d409f804a 0x9446e40b58016) (w 0x2c48640bf8016 0x56e005863081e7 0x2a720b5c0250f1d 0xad20d3c0250016)) (q (w 0x2c4ba41e7804a 0x9407541eb804a 0x2c1af40eb8016 0x2c57a41ef804a) (w 0x2c07241f5804a 0x9469540e5804a 0x94005815c841f 0x6be01281ae82bb)))) (q (q (q (w 0x1b6005802500d9 0x14c2108c02510b9 0x942ce424b804a 0x99e01288e084c3) (w 0x44213ac00b083d 0x17a088c0250016 0xa0202fc00b004a 0x941dc42798016)) (q (w 0x94143427f8016 0x2c0128b728503 0x94005844a8507 0x28e01280a2850f) (w 0x6820e2c0250389 0x940e041a1804a 0x9401d41c18016 0x8be012822e8077))) (q (q (w 0x5e0058025002d 0x2e00580250509 0x131a00cc0250031 0x1e840d74025932e) (w 0xa160798048835f 0x133a15ac5dd0001 0x75c0e442b782d6 0x15dc2ba85f08393)) (q (w 0x231a15ccb9b184a 0x2c52175c8d3135e 0x10f41fd42f98632 0xce605480f285f7) (w 0x2ea1a1c09f165d 0x66c01340bb8842 0x16dc0e3402787c2 0xd4e0138d16838f)))))) (q (q (q (q (q (w 0x8640eb81f10a79 0xd5668488e88433 0xd7625d85710a45 0x2c4a1afc233063d) (w 0x1a9c25a436d87c2 0xee611d8bfa86ff 0xeee05a86990309 0xea1bac3751155)) (q (w 0x9742aa83970762 0xb540828719157e 0x153c0f7403b8456 0xc04092803b0aa2) (w 0x1dcc3b088fd0bea 0x8ac2df876f0ece 0xdd445986231162 0x1db201dc8b505aa))) (q (q (w 0x7cc0df43bd84ee 0x2fac45d41bd837a 0x7ce2d983f4837f 0x16fa1dfc07b07bd) (w 0x245c3bd43db8b4e 0x354162849f074a 0x4d408c80430122 0x12bc09a8c39095e)) (q (w 0x7f402182ed074e 0x147209ac5e90232 0xcb429f84d511e6 0x7f62db85b30d4a) (w 0xa1603f80870509 0xe8a089c113026d 0x504382432d8a32 0xf4c01a870e87bb)))) (q (q (q (w 0x29ba1efc105006b 0x6340e443f78976 0x102e18a84668393 0x103e2b786ef18ad) (w 0xdea208c07104b9 0x18c639437b8aaa 0xbf409183028833 0xb4c0fc82fe8247)) (q (w 0x1dcc2fa876711fa 0x1c8402e8a60883f 0x248202ec6f50cf2 0x185c33044258466) (w 0x13e02780ec8857 0x147436c83c50fa9 0x29440b40ed8a42 0x17043b3872b080a))) (q (q (w 0x8f456a442f923a 0x97409688f88863 0x16f44594433815a 0x13245ae443786ea) (w 0x1dbc3b080530072 0x7aa01cc7670e56 0x1bc371443f8866 0x1b8a037c8ab0c46)) (q (w 0xa3c03744418c22 0x10f41de406f9162 0x1e4483881510b2 0x223c0ad887f00e2) (w 0x130c18a830d0622 0x1ab435580670146 0x19e03b87a10d5e 0x204051830d0985))))) (q (q (q (q (w 0x1a0c342868102b6 0xa4c08f807301de 0xaa43d0806703be 0x8942f181450206) (w 0xbfc17e8b0f105a 0x199c4e3806f177e 0x1dcc2fa876711fa 0x272c50982a9048a)) (q (w 0x22aa033c4370ed2 0xb2442c86e30c22 0xa3c03386e9116a 0x18342bd86a680cf) (w 0x185c30883a5045a 0x15cc09f826e80df 0xa72038c3cb032a 0x85c25b8c4d0226))) (q (q (w 0xf2c36b80710b0a 0x9ba038c5890472 0x86c25b829d0226 0x4da039c239042e) (w 0xeea03cc2a5057e 0x22b42a484d11742 0x9dc5e28aa5113a 0x8e412c882d072a)) (q (w 0x44e16980be81df 0x210a08fc0ab02d5 0x2a5c4d882a71492 0x1c4390882d0276) (w 0x2d4442c823900e6 0x1da43b389cb12f6 0xf2c29f846f086e 0x22c445a84e10952)))) (q (q (q (w 0x10da038c6010c46 0x12a2039c7851372 0x138209bc5f7182e 0x1c42fb84a906d6) (w 0x210c033886c80e3 0xccc47e81f4827f 0x25e45128767075e 0x210c3fe88590b8a)) (q (w 0x303441687a100ce 0x5ae1ba88b30a4e 0x26bc4bc872b0501 0x1bc21b88590ece) (w 0x22743d0816b10da 0x22bc45883751166 0x15b42bd8577115a 0x1c445a84890d4e))) (q (q (w 0xf2c621853f08de 0x2e1c1c981e680e3 0x2af407f86510986 0x20b429288e914e2) (w 0x12ec0bd81950a36 0x142c45788ad1536 0x269c4bd85f50bb6 0x1d9c3b989c70ec2)) (q (w 0x1e842df87690ede 0x16241ba88b3116a 0x5ae147807108de 0xf1c0b58c171161) (w 0x1fc420482f50786 0x5060a082c70d4e 0xbba0b5c2df06e5 0x50445a816b182e))))))))) (q (q (q (q (q (q (q (q (w 0x56c5d980b483bf 0x2f8c421415b864a 0x2b4055815a842f 0x1d9c47e872b120e) (w 0x7fc23787a10b86 0xb9443682e910b2 0x5040ef8489113a 0x22b2056c3751166)) (q (w 0x434030882d1206 0x2164056887f07b2 0x22cc0ef860505d2 0x1860a082c706ea) (w 0x21b403381011085 0x50430282e5015b 0x22b425d83a28203 0x1cc5a8850b06b2))) (q (q (w 0x40445a816b10b2 0x50402d821500c2 0x186038846f058e 0x1ce0338c1710d9) (w 0x1e611c807906c9 0x21b403880610e75 0x4062ed88af0bbe 0x9cc4d885990b99)) (q (w 0x1840388a04821b 0x36a030c101116a 0x53401140718c3a 0xbfc45782a7082e) (w 0x1dcc16e85f50bb6 0x51430b85bf116a 0x10d403084b1095e 0x298a06dc3751166)))) (q (q (q (w 0x17cc2928b5d0a7e 0x12ec1ba88b3054e 0x21b44f680468203 0x8840cc81430bbe) (w 0x184256810105fa 0x17d41eb83d5079e 0x16fc2ed88af0ee6 0x36c1ec88b105ba)) (q (w 0x2b2023c3751166 0x176c457804706d6 0x40633f82c4808f 0x2f6c0668c5716d2) (w 0x11a0a0cbaf0942 0x50445a82dd149a 0xf5c2df876711fa 0x216403080db07b2))) (q (q (w 0x992023c3751166 0x5142f984b10a4a 0xb7455e8301054e 0x22d206dc22b00c2) (w 0x1d842fa80db1762 0x22c42df876f0ee6 0x22cc21a80610522 0x11c416814186ea)) (q (w 0x1841484047911e 0xc741fd4143911e 0x2ebc30b8135015a 0x1845298435116a) (w 0x5362db8218815b 0xd540adc93b1029 0x12ec4988535029a 0x17dc2ed82ef115e))))) (q (q (q (q (w 0x294c44e8435015a 0x1d9c47e82c700c2 0xdd445988590b7e 0xbd40998a7c815b) (w 0x22bc2f98b8d13da 0x2f6c45a82ef0bb6 0x2eba099c43500c2 0x36c55e88b5054e)) (q (w 0x50c056813281b7 0x36a023c88f008e 0x5043b085f5058e 0x20b42df876f0ee6) (w 0x11c27684f51162 0x223c21a83751166 0x185c4eb8c52808f 0x36e03088b5015b))) (q (q (w 0x4c46308c550fe1 0x29f40eb853c8267 0x7c40ac80fd0266 0x8ec030836503da) (w 0x3f60ca84f5086a 0x17ca097c4f5025d 0x30e207ec12f01fa 0xc641eb81311506)) (q (w 0x18407e89ed14fa 0x65427a84350476 0x14fc578835881fb 0x19c02b8842825f) (w 0x13d40ca80fd10da 0xf42cf40578476 0x10c40eb8bef02f2 0xdcc52788af0976)))) (q (q (q (w 0x3f641688b11086 0x1cec274833d1455 0x14942c8853f06b2 0xdcc25e88b10c86) (w 0x271c3b0819b01fa 0x16fc11587690ede 0x22c406d8057105a 0x11c44783751166)) (q (w 0x11e44780610522 0x9aa02bc4a10dad 0x4c40a9827701a2 0xfec606882d031a) (w 0x15c29e8a7d0632 0x22bc33f85410476 0x22cc458843500c2 0x4fa02bc52506ea))) (q (q (w 0x15fc08c8093043e 0x3445f383fa81a3 0x14d447483751166 0x14dc02b8525086a) (w 0xaf409f405780ae 0x10401e841719ce 0x5e403c826c807b 0x59c5158585012a)) (q (w 0x249c07683c507f6 0xafc0eb87590632 0x177c436864313da 0x2f6c45a85f3097e) (w 0x22b402b803d0476 0x2f6c36b403d886a 0x223c0a18057007a 0x227201ec047115a)))))) (q (q (q (q (q (w 0x25e412e849707fe 0x25ec16e854902aa 0x21642df876711fa 0x105202bc3751166) (w 0xdd4459889d123a 0x7424f80cc80f3 0xb4c02f89e5102a 0x7d4436872b04ce)) (q (w 0x18421a88b500f2 0x22cc2df876711fa 0x2b8c19a87a106ea 0xc8c416818300f2) (w 0x1844bc8a3d09a2 0x16fc3b78941086a 0x2e6a03cc3751166 0x22d403c853f00c2))) (q (q (w 0x1e642c843500ae 0xf403c82911161 0x223c0308047115a 0x11e09b88b0807b) (w 0xe3c06181030831 0x27b417f8245083e 0x17d43b489cb054e 0x1d9c47e825d0ee6)) (q (w 0x23c18d83fa80f3 0x2712061c03f0872 0x2c9420e88ad0682 0x30c1788421092e) (w 0x21b404d8079082e 0x1e840338b7104ba 0x162412c803d00c2 0x223c47e8769138e)))) (q (q (q (w 0x1d9c4bd85db115e 0x22cc16a80470b7e 0x92440a404786ea 0x1d9c47e803d0186) (w 0x22741ba88b30b7e 0x11c4218093164a 0x190c5554079911e 0x11c421807911d2)) (q (w 0x16d2023c5db115e 0x341c14c81690a6a 0xaec1ba88b304e2 0x105c29a802880f3) (w 0x1c643c1835902d2 0x269c03c882d0456 0x14943b788150ec2 0xaec32185bf063e))) (q (q (w 0xf443f83751166 0x22c402388590472 0x177c436888f182e 0x5b452f8a708053) (w 0x2b2203cc22b15a2 0x3462f9852506ea 0x216411c81c909c1 0x149403c882d008e)) (q (w 0x1dbc3b089a70be6 0x22c42df8769138e 0x5a401e887f182e 0x21b4014884301a2) (w 0x1e61ba88b30bbe 0x227456380951649 0x216403085490d4a 0x223c60b88b1008e))))) (q (q (q (q (w 0xa42df876f1282 0xdd4459803d10fe 0x177c4368079057e 0x189451581148053) (w 0x9c3ac81d70a0e 0x8e429a84bb1242 0xa445686d701a3 0x223c60b807913da)) (q (w 0xdd402388590bee 0xa62ef886d007a 0x10ac01ec2bb0dc5 0x22d4023cbdb175e) (w 0x10e40ab40798052 0xafc1d384af096a 0x185c033886d019a 0x22d40308bdb175e))) (q (q (w 0x1e4421888f0052 0x85c03988b08053 0x2b4c02440739162 0xfbc5dd83f10732) (w 0x131c0b7820e80f3 0x2eec10740cd9326 0xac412540db87d6 0xfbc0d381110c96)) (q (w 0x271c12b80cd01b6 0x3f64e58ad31306 0x1e208ac60d1169 0x190404f816d01de) (w 0x260c1f487a10072 0x1da44e5876f1282 0xa4039889d0b82 0x91a03cc3751166)))) (q (q (q (w 0x3be52d80870982 0x33406d811107dd 0x210c1c7807901de 0xb6437482bb13da) (w 0xb1c3d082dd05ae 0x1da44e58983138e 0xa41ba88b30b82 0x18408a85ef15ce)) (q (w 0x6bc1e94115858e 0x2d7404f8b970e12 0x1da44c185490072 0x22cc039889d0b82) (w 0x4c6292802906ea 0x1c6429f873b06b1 0x4c44568c3d105a 0x162415d85f30a4a))) (q (q (w 0x17043b78761058e 0xb741ba88b300e6 0x22d437482d905ae 0x692098c1150c2e) (w 0xb1c03c4133972e 0x1ba416c82d705ba 0x210c08a8617116a 0x2b6c1e040798262)) (q (w 0x83c33880bf1402 0x2dc429680ef00c6 0x260c4e387a100f2 0x1d9c39587691396) (w 0x22cc039889d0b82 0xb5c16a802906ea 0x45430b88b505b2 0x100a03cc1311086))))))) (q (q (q (q (q (q (w 0x22b208ac129025a 0x185c2da82b714da 0x9045ce8053116a 0xc0417f8aed00da) (w 0x83c34483ef0296 0x162403087a100c6 0x1cac4bd876f1282 0x24ec50e8983172a)) (q (w 0x1d9c47e825d0156 0x1dcc2fa8079177e 0x22742e087691396 0xa41ba88b300e6) (w 0x271c29680e48253 0x2ac3b985f5172a 0x1d9c47e807904ba 0x17043b489830252))) (q (q (w 0xdd44598073113a 0x271c12b41298052 0x22cc01485c10ed2 0x11e4036412d86ea) (w 0x51404d83010806 0x9dc1de801d01c2 0x198c221882d173a 0xe542c3887f0032)) (q (w 0x28040d3831300ee 0x124107899307de 0x19c1f487a116e2 0x25ec3b789a7138e) (w 0x17d45ca87670e56 0x17043b489830ee6 0xa403c8073113a 0x4a442c83751166)))) (q (q (q (w 0x190c25440e1825a 0x3844218bdb0253 0x9f40ad88588263 0x23f4070884304e2) (w 0x22742de80790ece 0xd209bc3751166 0x4fe26289ff177a 0x1d844e387a114e2)) (q (w 0x1da44c18b950ede 0xe43b985f500f2 0x1cc2de81310a4a 0xdd44598029113a) (w 0xfbc12988588283 0x5a45de820f087e 0x5044168137098a 0x1e43d08b950072))) (q (q (w 0x260c4e380e11086 0x23f43b787610ed2 0x16f43b985f50ece 0x22cc014889d00e6) (w 0x4b4098852506ea 0xdd403488b280f3 0x299c30b81290052 0x1da44e38a0f115e)) (q (w 0x1cc1ba88b30b7a 0x184078887f0052 0x284064406980f2 0x16bc26240c9828e) (w 0x64c05f40e182d2 0xdec2d784c50cfa 0x166406489b1058e 0x216413e810f102a))))) (q (q (q (q (w 0x1734683824f00ee 0x25044e185f501c2 0x1dc43b989c70ec2 0xaec21b87690ede) (w 0x1cc01483e9046a 0x67c11f83751166 0x1af2034c069115a 0x177c45a861714ce)) (q (w 0x1a6034812990da 0x22bc456852718c9 0x1d840308611015a 0x20b403985bf0ede) (w 0x2b61ba88b300d2 0x1d842a485af0e31 0x22cc03985bf0ede 0x2b425488b506ea))) (q (q (w 0xd92096c069105a 0x12ec0cd81d70c92 0xd6449141318466 0x4b44568131115e) (w 0x1dbc3b080790b12 0xdd445980730b7e 0x2b425482bb116a 0xcb2056c069105a)) (q (w 0x5540eb81b30a7e 0xae41b588b50076 0x22cc03084bb0576 0x1a441683fd06ea) (w 0x4b603c80ad10b2 0x22d409bc2bb175d 0x4a2096c12d0bce 0xb7449b4137826e)))) (q (q (q (w 0x4b44568137116a 0x23f405688590252 0x1a441685bf0ece 0x4ba034c3751166) (w 0xdac01d81550a0e 0x19c43683fd0b12 0x179c5c5817b033e 0x26c5bc88ad092a)) (q (w 0x16fc3b388fd04ba 0x210c45a82d500e6 0x1e41ba88b300d2 0x5c107403b80c2) (w 0x7644d5899300fe 0x3c443f80178626 0x271c03c80610f42 0x16fc3b789510ed2))) (q (q (w 0x22cc01480691086 0x8a40f740ad86ea 0x142c214812b10fe 0x2b445680570926) (w 0x2b4c12e803b105a 0x162412c82d5177e 0x1da44e5807907fa 0x23f44bd876f1282)) (q (w 0x16fc3b985f50ece 0x1cc01480691086 0xee45a83751166 0x1da44e38b71002d) (w 0x5e2df876f12a2 0x1cc03488430f42 0xa41ba88b310fe 0x2b606f85be80af)))))) (q (q (q (q (q (w 0xa41ba88b300ae 0xa202bc0691086 0x22cc0348843015a 0x135c13740ad86ea) (w 0xd8420e8a2b0646 0x10a411c80b701bf 0x10a411c80de81e3 0x83c1e781e481bf)) (q (w 0x28e40ec83990962 0x1e842a480f1102a 0x1d84033886d00c2 0x210c2df876f1282) (w 0x22cc039802900d2 0x22d401d885906ea 0x2b403c80570852 0x7641cc80da8253))) (q (q (w 0x125405b88151472 0x272c03c80610f42 0x1a442185bf0ed2 0x21641ba88b30052) (w 0x2b605680570076 0x51440a839519a5 0x152409480f101be 0x216402b80ad115a)) (q (w 0xfa403088b50076 0x2504033886d00f2 0x16fc3b889c30ede 0x1cc01480691086) (w 0x1ba01dc3751166 0x19c436858905c6 0xec03980691086 0x2764214829e80af)))) (q (q (q (w 0x30415c8617115e 0x16fc3b489c700c2 0x21b401d80790052 0xdd4459807300ce) (w 0x972014c0691086 0x31fc163874d1912 0x10b415c8c251736 0x15c42c8029102a)) (q (w 0x1d9c47e858900c2 0x21b401d80790b7e 0x1cc034884300ce 0x3092014c3751166) (w 0xa403c861703a2 0x19c436803b00c2 0xa645580691086 0xee3258169155d))) (q (q (w 0x15e47485e9155d 0x8cc5b4808d09a5 0x19e25f85fc80c3 0x1a626286350505) (w 0x263412181090145 0x1d6a039c16d170e 0x446940798a8e 0x2b615a80288003)) (q (w 0x2b206fc4bf0861 0x184c1b540ad9382 0x14441ad40ad815a 0x1414056851681e3) (w 0x17940bb406b80d6 0x1ec014806b015b 0x4a60cb82948213 0x1ac0bb81090765))))) (q (q (q (q (w 0x42603d802880d7 0x1dbc468876118c9 0x20dc46685bf0a76 0xada096c525118e) (w 0x1f403a412f821e 0x28c01280e9062e 0x1a341e9858f03ca 0x26404f86ed0e1e)) (q (w 0x4bc08f83350666 0x1402012c9c70306 0x1ac283407580d6 0x26603584fe80fb) (w 0x207a074c06b1189 0x1ac426411f80d6 0x4de0358898825f 0x11320a0c06b114d))) (q (q (w 0x1ac444414380d6 0x53603588ce828b 0x232a0adc06b10c5 0x1ac313416780d6) (w 0x5be03587aa82d7 0x20d20bcc06b1179 0x1ac146418380d6 0x666035828a8327)) (q (w 0x2ba20d7c06b0b55 0x1ac26e41b380d6 0x38e03580e28393 0x46a0b2c06b02c9) (w 0x1ac2b4411b80d6 0x77e03582ea83a3 0x2035c06b01a1 0x176c0b340d18bbe)))) (q (q (q (w 0x2dc13b826a83cb 0x6f45e5873683db 0x6560ca823b0556 0xa20dec4610051) (w 0xf740f641f588ba 0x13d40ca41ed978a 0x17840144195803a 0x12f40c7407b80f6)) (q (w 0x7fe30b839e831f 0x29f210ac435093d 0x8e41b24217886a 0x5625d80148433) (w 0x182037c1a900dd 0x24141406184e6 0x5f6182817c8013 0x103a002c0050509))) (q (q (w 0x10d40ea421b893a 0x8b66288bb483ab 0x2121cca10001 0x4d45d74253995a) (w 0x44608889f6826b 0xa2016c02d0341 0xf9401441a187c6 0x99e1c2802884cb)) (q (w 0xa2135c3870051 0x1204014426d88fe 0xa1624280288507 0xa207bc0f70051) (w 0x117c01440f581ea 0xa623180288517 0xe22146c4510719 0x114407d429188a2)))))))) (q (q (q (q (q (q (w 0x1be171806e81f7 0xb209ac13517b5 0x27b410c402d805e 0xdc41eb83d50922) (w 0x1652017c443003a 0x422149c591072e 0x273430b836b13a2 0x185c52142998212)) (q (w 0xa64422429d8ade 0x100c5f883388533 0x1a34348809f0016 0x10ec1c18ce68017) (w 0x96c0af8cd0853f 0x16e410d829f18a2 0x12ec2b7851d0466 0x96e54488968437))) (q (q (w 0x136203dc07b02cd 0xc7a14fc2bb046a 0x2152c2390576 0x10f44de42ab8bb6) (w 0xade122812e856b 0xa2a15cc1e50001 0xaf65668aa71a46 0xb160fa8ccd0051)) (q (w 0xde0428037147d 0x26c42cc815904a9 0x112164c2bb148e 0x56433a42dd82b2) (w 0x59c03d82aa85c7 0xba6154817685cb 0x83a175c2830961 0x1494389410b8216)))) (q (q (q (w 0xbc65fa826885df 0x4a613781290839 0xb6a0cec19d05e1 0xb9c46842f198ce) (w 0xc3607a8028860b 0x101a18bc0f5043d 0x99c021431f8652 0x11bc0fa43258a36)) (q (w 0x176c3fc885e865b 0xce613581f48667 0xa821a0c0810e4d 0x17ca14dc0290536) (w 0x14f402183f50232 0x6fe0df88b88233 0x22a089c2d10225 0x914593408b8822))) (q (q (w 0xa9c2ef88730c86 0x1da44e585250be6 0xa8617782e50b7e 0xfe425383a103e9) (w 0x312a177c1a107ea 0x2be4014828b0742 0x1b21acc1a105de 0x251c000435b8292)) (q (w 0xc644f6800e86cb 0xa9c1b2807707f6 0x271c5c183658342 0x10d400085bf0ed2) (w 0xdd62f081a086e7 0xee218fc477063d 0x16e41f081c7031a 0x24c29d418d8466))))) (q (q (q (q (w 0xe1e2ee8252870b 0x5aa17dc31905f5 0x15845c743898a76 0x71e0e3859a871b) (w 0xe4e2538b1b03e9 0x17740d083f507f2 0x1dd21cac6170002 0x99c162439787c2)) (q (w 0x2da42ee81a10733 0xe5404984170576 0x299c0bc86170002 0x5cc0cc439f85ca) (w 0x24c128c25504a2 0x6821d0c237082e 0xb0c0ea83a38bba 0x41cf83a10582))) (q (q (w 0xb9453381790c2e 0xe7c1d1859a873f 0x299c0bc86170002 0x267c0e8439f85ca) (w 0x59c61d82aa8767 0xf060b585ee877b 0xf1601e807b077a 0xae21e3c1731a0d)) (q (w 0x2f6c15543cb975e 0x2da41f084210a52 0x1e3461880e88557 0x55c25a846f091e) (w 0x2f6c0ff83a716a6 0xaac0a080d10c2e 0x2da40a68167028a 0xf2c15d81770586)))) (q (q (q (w 0x7fe1cf83c5077a 0x4d4155c5dd0001 0xc640ea83fb0342 0xb0c0ff843505f2) (w 0xf141e58b690582 0xea45ed80d0826b 0x10e40bb8b6907f6 0x4d404882a506be)) (q (w 0x742068c39f078a 0x17cc20b899f0126 0x24c1d18b6a826b 0x17cc20b80010a6a) (w 0xe7c06881790c22 0x5e6308817883a3 0x6ca0ffc09105f5 0x3440e881790576))) (q (q (w 0x10841c440d1873e 0xf841fc83f30126 0x17cc2928be702f3 0x17ca0e8c0d10bde) (w 0x722152c3f3133e 0xbee29280d117ce 0x34401d81d10be6 0x17bc0b5853b0a4a)) (q (w 0x300c199403b8be6 0xcce2e3876711fa 0x24421c899f07f5 0x6942a2806c8713) (w 0x3240a4834f16ba 0x173403b8bd70196 0x270c483816910f2 0x294188858711fa)))))) (q (q (q (q (w 0x233445487670ee2 0x1eb444588d10486 0xccc2e388651042 0x17cc5f185250712) (w 0xee01d81d101a2 0x16a466185db0425 0x267c62581f51662 0x2f8c2f783c700fa)) (q (w 0x1dbc4a081a10be6 0xec2ee80d10b8e 0x12f401385b88193 0x13140b48d0700fa) (w 0x1da44e380c904a6 0x8cc0688be30b8e 0x9e01d85f30a4a 0x9c1d9838502d5))) (q (q (w 0x17cc2f7803b06be 0x9c4cf8178804f 0xd32013c5ef0be6 0x205c0df842f014a) (w 0x1dc44e1888110b6 0x72201dc91d0b8e 0xecc03b803b14a2 0x171c3b489c70a4a)) (q (w 0xec1db829e8077 0x149461d8baf01a2 0xaa01dc0270be6 0x22ec45b89530696) (w 0x6ea015c8b91102 0x3260b9823102c6 0x23bc06481990e5d 0x1bec01084bd0132)))) (q (q (q (w 0x8d401d86d507c2 0x9c61d85f301a2 0xae01581be8043 0xee2010c0210dc5) (w 0xd4c0cd807d04e2 0x149417d802b0b66 0x30ec2e3876f1282 0x18bc015403b81a2)) (q (w 0x171c3b789410076 0x17cc292802106be 0x3440138c3b175e 0x9e5f383f88043) (w 0x14cc0b583890741 0xae01085f314ce 0xac01dc2330701 0x149420b809301a2))) (q (q (w 0x342015c0210be6 0x2662f9852517ce 0x2640e483b700ad 0x149453380d10daa) (w 0xac5d780210be6 0x840158baf026a 0xae2ee8b668043 0x328202bc5dd001d)) (q (w 0x7d4184846f02c2 0x6841c581b107e6 0x11409c80fb00b6 0x1040ba81cb09b6) (w 0x41846e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17046683768),(1,2804229382568962916361),(2,3136288802389744779285),(4,382843904430669842),(5,846839544045186157086352195588),(6,1148541614333509785),(7,139650460008539),(8,13221437476),(10,8818602140153620512926),(11,299615644982262919171550707716),(12,59156649685468858364303382586671169540),(13,145140367032329),(15,11275534473),(16,117111411671221),(17,1058472919515340958),(18,20942667490583848814755725175656078349927036424260643694297092),(19,959382179283935340),(20,115462278168666),(21,17047568475),(22,13578406981847363199015),(23,326708460858736989517572880673670455148697),(26,24483625881584896529629188),(27,12545173138736813613081),(28,13909390029261569187919),(29,6936800029962335625324),(30,15705022645),(32,2832521350169933644502422252493328423425638521),(33,13691617436),(34,9371792768990681841823),(35,17114603701),(36,1747438439814627332),(39,38084041293694983679098910),(40,1040449724174753945),(41,188023938146383),(42,1540300897387798553),(43,17047175259),(46,1153061708514386107),(47,4649007398022665322526),(48,918834941445611673),(49,1769956437951479812),(50,1783467236833591300),(51,130857723322555),(52,7221330133169270701154643591970820),(53,594282251772240032903401529527),(54,34155032438489284604035076),(55,140202833567927),(56,140203907621047),(57,117277168241966115906199556),(58,131957033582760),(60,1657386792527945775),(61,17114677368),(62,131957033337000),(64,1805985234970443780),(65,1261054626854281224),(68,10182836931263069331474),(69,767606243337821437649062395925),(70,846777347407585433),(78,15101018170),(79,213860246470686),(81,1747458785141817348),(86,1523803),(87,10256632915856673923090),(88,10256777031044749778962),(89,139653681946835),(90,217708537167902),(93,9445881507353758179536),(95,215509513912350),(97,1013427027569778841),(102,7220837427593468963084392733048836),(104,14295670904),(109,6247212441975988801440080076177412),(111,129205166981284),(112,195725620584613),(113,139650191523903),(114,13134568215973757943826),(116,15436021862),(117,27505866598602031528894468),(118,628946084214071732561583095975),(119,11363739344889084026909),(120,628945782019510293959347191986),(121,213859440934916),(122,102814874558554),(123,102815008776282),(124,118209782292633),(125,86871888846939),(126,1032478566902598595353573236740),(128,72544293987514917947080876),(130,175926021586973),(132,2089050),(133,3431499763460834762756),(134,64080079044598203315298468),(135,1612350795918270511),(136,1878051627853119541),(137,215509514051639),(138,188022327336991),(140,72544183225998878147444908),(141,109959216537669),(143,10201530392),(145,175925887369247),(148,557138307605672082567253606550),(150,628945177445897493207168565369),(151,12080578612),(152,71032915266498804355358901),(153,102763159288275454787166256),(155,14228062292),(156,76773726363573865208463530),(158,534855084039845997809774092445),(159,59157136450922666026787890048545292292),(160,14362280022),(161,1008925627905540248),(162,13422755912),(165,1297054836638056472),(166,16107110512),(169,88521290514584),(170,572023680512278583),(171,9445881502952087322776),(173,12214796342),(174,382843905034723349),(178,594280739766361240182206038168),(179,15704457322),(181,141304291786976),(183,983045),(184,1315079681447624741),(187,1523770),(190,30830707804499984368853061),(192,8302003222551796834457),(193,11275272232),(194,1324087980348211239),(195,1324114368627277863),(196,18791727109),(197,8633832897761170505781),(198,8338887689204699406505),(199,127008023060649),(200,846779546430988442),(201,101716906541208),(202,72544072477964496748748953),(206,69823399110542519138967730),(208,14295916634),(209,1144014372990345268),(211,12544200348022088310821),(212,140203907621051),(214,71032620118606270661353630),(215,72544330867512608388858041),(216,1040444776170946718),(217,17047175288),(218,1153053461707178164),(220,13135162754350449524821),(222,122059347935322),(224,1765473183786131486),(226,1769956439092584452),(227,1013427026294808729),(231,1071985919098577069),(233,1153061708313141463),(234,8301994215352139350172),(236,544982288719847449),(238,11807330371545927622682),(239,1144040757645918246),(240,12027664488512367419461),(242,15704514680),(243,22971841336692315527544836),(245,500954801041260631199203132893817993412636),(246,67405547471309412096090265),(247,3505286745255513014302),(249,124809067012244),(250,122059885199450),(252,170427993563167),(254,886472671197198046454587514953),(255,959379434062127257),(256,140203236532411),(257,1914091971288031279),(258,1333126515751460872),(259,175925887361063),(262,195720317870121),(263,3431499763460834820100),(264,767561211552129670150885924868),(266,8301994212603360493704),(267,8302034749398321799328),(268,927844889882189994),(269,9408902456312050671797),(270,8781690634857973473449),(271,129205234262170),(273,1736709),(275,162730741145638),(276,1612358492499861577),(278,77380661222655999551455382),(279,960749069052707266935260413956),(289,1144046262451945540),(292,1396185709312139289),(293,33853944816841030470172676),(296,6936795526364721774740),(297,76775645036653104183443582),(299,195721190613069),(301,1080992567657341012),(304,886396200772389714499414933508),(306,14430134362),(307,129206375243866),(309,129206509461594),(310,123710025162842),(314,7464768567526741948844504399462428),(316,65304815943805186527097967171147628548),(317,972894630655008921),(319,56830784582206824445915961162085924868),(320,846782120179434922793580683268),(321,123710025097306),(322,123710024704090),(323,38085258972482823352860702),(324,66526158331924),(325,122059884806234),(326,128656686538843),(328,113263389532251),(329,1657386792661917744),(330,123710025162926),(331,959367338091905177),(332,17114234932),(333,586847054237409545888239665242),(334,140203505017057),(336,8634089606238532616212),(338,972894631594885308),(341,17046634587),(343,1387155418434150429),(346,959382183109795993),(347,1387207649330167828),(348,17047568504),(350,70729908994305803467006042),(354,945866984905678938),(356,7822275273998535639192),(365,117110471647353),(366,9371792768990681800863),(369,846779546430906522),(370,1917048),(371,9371999958209550753903),(372,12482748469),(373,8302007725051912388698),(374,1153045214162165920),(375,9482639880914614779994),(376,1062966623739043961),(377,139650460467263),(380,118211795853513),(386,9372026982013317660783),(387,7822248249102035132568),(389,8744729585569922113691),(390,945866984972853338),(395,1058449279075721306),(398,17181483195),(399,12618144951404067364886),(400,15385413320422663561284),(402,71939794188743395593388122),(405,8302007728900404600991),(406,115462277685338),(411,12027664488512367419458),(412,1058467972317306970),(416,1571798054347177988),(417,2988723862498156331038),(424,886472674627851054566368518217),(426,8744815155612311240857),(427,12101573061447455899656),(428,77681785904452526425702490),(429,279798025736104221125657174020),(430,1058472919918264490),(432,1013428127551529110),(433,12544930000984536023060),(434,628938829810495715059436601397),(435,139654083772507),(436,1523839),(437,17181794491),(438,118211795427476),(439,108208232837395946498875465),(441,628941549893589847970851356725),(442,14295916651),(445,175929981124653),(446,170428262178854),(447,9445881507353288097952),(451,76775645036653104183443547),(452,8744770117965897441433),(454,1085496716369936542),(456,23892369444),(457,77681785922469675056799834),(458,9482639880914279235704),(459,129207046414517),(460,8670915583277662380122),(462,76775608017041075641663658),(464,8670929084730427482264),(465,14295916671),(466,1153061708313141435),(476,963871487609323672),(477,2877935295170020171806),(479,2089184),(480,139654084690108),(483,103366375415977),(489,1513254010252525640),(493,9372026982010364829764),(495,6490571643031756479145388080988164),(499,11806997194241259044896),(507,1058472920119468215),(517,186923084324941),(518,112712626946228),(520,1396149973036474387),(521,1540281106178695199),(523,15772123292),(527,207261968818207),(529,1657386792662163501),(530,1058472920119435445),(531,2679077),(537,1396182410777255967),(544,140202833559735),(556,6789226074625289781384),(562,8855491114250145751124),(565,124258908332213),(586,8523409194030191943830),(587,7748648056709221968883638703284279),(588,968378385771700377),(592,17114603693),(593,900828239450275989),(620,7859159751647963676825),(621,103366643785882),(623,68010047270111171422224520),(646,16175161569),(650,93700384916085215393669142),(652,139651869827254),(661,1441214010615504958),(669,16175177884),(684,1720444883556876335),(688,132507192090782),(689,1044962121505898662),(707,66528037658660),(716,116558635663509),(726,1144030867007455301),(727,12550840429),(740,8560329705973794463902),(742,102816485245076),(747,139648178020376),(758,17181802557),(762,3547457),(776,140203504967863),(780,846779546229645466),(786,127007486206135),(788,59379332751380),(790,8523409190180961378457),(795,3187039),(797,1040435979809530006),(798,1531393203801333789),(799,107603253436816251594113076),(801,15839223989),(802,8781708643209840279722),(803,3252489),(805,8121057316),(810,1860000941231734803),(814,15975263202939601338387),(817,1751969531393949754),(818,3514711),(819,3416379),(820,2367765),(821,3252501),(822,1062978719843999914),(823,3186967),(825,3252503),(826,846779546430947482),(830,13578415989046484197455),(831,131957302050973),(839,3219749),(842,3186983),(846,3350823),(850,1612349146651091017),(851,140202833862830),(859,13135225826743652696132),(860,3449141),(863,3547445),(866,3449143),(872,13209309970786117189679),(873,968374537346662553),(874,968391030020972665),(876,1144046262788341919),(881,1917114),(885,12618036865012607672345),(889,3252551),(894,1933373),(897,127006345191574),(905,16175169761),(906,3449175),(908,1657386792662171689),(912,13825851550),(917,3383639),(924,3449189),(925,130857655845051),(930,3449191),(931,495452590168531014),(937,3187055),(940,129758144315579),(944,3481969),(954,15772303541),(955,1053942376886517823),(959,1076484567702298788),(960,3137657),(979,93701122929993591508942910),(1026,4058770141606545367113),(1049,1080994218401947820),(1121,1062978719843958949),(1131,7969961829224420925593),(1135,8560329682882372378760),(1138,855786745484402842),(1140,15906726044),(1142,188029843783767),(1147,1531270607113986073),(1148,66526762426390),(1149,66526762426438),(1150,3383607),(1155,170428262178838),(1159,130857655943355),(1162,1261037034668236822),(1164,129758144315562),(1165,1531274456545533971),(1166,117112149319766),(1169,1657386792662163497),(1170,1297054836503805975),(1171,8781708649255677542556),(1176,130307900022971),(1180,186923151433801),(1181,1396163717401862169),(1184,3481959),(1187,66524480446484),(1192,3481929),(1196,17181548747),(1197,66524480446500),(1200,1540287703517159503),(1202,1612476689999913039),(1205,140201558532283),(1207,20671004677),(1213,3383679),(1217,3416405),(1221,229251731496980),(1227,88255385108873683681992741),(1232,22817710085),(1235,3481897),(1238,1697917539570868265),(1239,66527836299302),(1240,104466155479194),(1242,66524614721568),(1249,3514649),(1251,3416421),(1253,3416373),(1262,1612358493171146790),(1263,1612358493171146822),(1265,2916357),(1270,13691756731),(1272,14228742341),(1273,128657222787158),(1275,414377898989232148),(1278,8121057348),(1279,195720318197833),(1283,188022327468054),(1285,66526158331940),(1286,8523251546600273944726),(1288,1441184320042999840),(1291,139653681676340),(1292,1396163717200535577),(1295,66526628192276),(1301,113262516986039),(1304,195720318197837),(1308,544986138151395353),(1309,128657088274516),(1310,1612349146650828841),(1315,104466155479210),(1321,1040453574143418569),(1322,23892369573),(1323,9372026982009962094644),(1325,66526158290973),(1330,1860056470931497033),(1331,17181794485),(1335,124258908332215),(1336,1657386792527724585),(1339,20669964333),(1343,4058770141606545268804),(1350,1540300897656692806),(1351,170431751839791),(1353,1058450378587521197),(1354,128657088569428),(1356,66524413337620),(1357,1071985919434211494),(1363,128656686538949),(1366,169328750534697),(1368,17181548741),(1374,1441214007326769193),(1375,1657386792661942313),(1378,8191327264458147291289),(1382,128657827389637),(1385,169330495365149),(1390,1333126515751460900),(1393,1612349146651091011),(1397,8855473082259450224692),(1399,1144006672785481777),(1404,98966449619093),(1410,15772303538),(1411,15772303543),(1412,1531274456545533981),(1413,128656552321223),(1418,118211795820740),(1420,7859258839086237180056),(1421,13624737989),(1422,972894631594909896),(1423,13134590733973505613865),(1426,123709488275604),(1427,1080992565509857332),(1434,1441214007326769199),(1437,16175079612),(1439,118761551708229),(1442,1387141674135920659),(1447,1835135),(1449,9445746394416664510616),(1454,544997684701659216),(1455,1144006672784990245),(1456,115461271264321235625959518),(1457,140750710350011),(1460,13691756725),(1461,1013427028241252500),(1464,195720653479981),(1470,1333127614860410916),(1475,66527701671977),(1478,1062978720179380399),(1482,1531399800871174173),(1483,186922681638989),(1486,14093884491595019575358),(1488,1612358492499927119),(1489,14647174204573161676866),(1493,1144046258962169919),(1495,17114603708),(1505,1531283802394566724),(1511,1540300897656692758),(1512,1540281106178498585),(1517,17114693857),(1518,1720444884026581023),(1521,16175079605),(1532,103915929665685),(1535,23891640325),(1542,544997684701659177),(1544,116560715833428),(1545,1062978719843958971),(1547,16175079611),(1548,2080992),(1554,140202833797310),(1559,130857723322570),(1561,1013427028240834708),(1563,1040432131384615062),(1565,17114734773),(1566,1040435979809628329),(1571,130857387475110),(1573,9482639886412710297796),(1578,846779546229661850),(1580,7859258839082276978741),(1584,10805797016),(1587,15839363259),(1590,7822252752701058416789),(1611,102265185853589),(1615,131957099847792),(1616,9372026982006338297924),(1627,824258248953856148),(1631,15503868085),(1633,1080992568865448047),(1637,94908941818863002369474586),(1658,139653681954902),(1667,846777347407683748),(1674,7010587004609114611861),(1682,628946083992490100903155580988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2105252 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29401c817d0809 0x90c41088d110ca 0xfa43b3872b0bba 0x108c00581708133) (w 0xc144d680790c96 0x233412188d110ca 0x13344b085dd0312 0x2643b0872b1386)) (q (w 0x16fc3b787670ee2 0x7541c781a1123a 0xd2411f80410a7a 0x305c01084350126) (w 0x2e06886430a4a 0x318407d83d505d5 0x72c26d80450432 0x26c51587028083))) (q (q (w 0xc8c03a8405067a 0xe9c10a891d06f2 0x10429e81d50752 0x7c2e387670e56) (w 0x190c60b800b078e 0x10d411b809301a2 0xaf41f9400b8042 0x1b8a020c1a1058a)) (q (w 0x14ec2f9400b8016 0x2e049800b0782 0x3ea03cc5dd117d 0x2660e584db008a) (w 0x3260148acd0515 0x149401d823704a1 0x2e00580d10be6 0x10f4068801107f5)))) (q (q (q (w 0x8dc26c81690122 0x2e00580210023 0x2e0058baf077d 0x2a065c62506b9) (w 0x1494049803b0742 0x2c06885f3082e 0x2ac2005c0210022 0x460d083f905de)) (q (w 0xf0c02c8153042d 0x2d4c2f483ab051a 0x10d40ea83d70342 0x2da416182c10632) (w 0x21e450c88a88043 0x68402083f48077 0xf601e800a8083 0x68413382c50021))) (q (q (w 0x219202ccb690576 0x177401dc8210076 0xe5c2e3876711fa 0xf402c82bb01a2) (w 0x199c66540938016 0xe340e185c10ed2 0x7d4014813b01ce 0xa9c06881a104ce)) (q (w 0x5ac0058b690576 0x1e4049803d14ce 0xefc02380938126 0x16437140938126) (w 0x11c420041358576 0x177444588a90652 0x54e2e387670e56 0xbf417f814706b5))))) (q (q (q (q (w 0xd9c2eb815302c3 0x270c2fa8189026a 0x3442e387710ee6 0x2c5b4838f054e) (w 0xaec1cb86e2826b 0xb3c0bb41638016 0x68402c8cbf04a6 0x4d402b800b0576)) (q (w 0x2f8c00582bb02c6 0x66c0af80ec80b3 0x2f8c29a824d0772 0x75401083fb0b66) (w 0x16417c8319086a 0x2c5b482c30582 0xe641fa40218126 0x50c03c81a10082))) (q (q (w 0x840058b690576 0x1b8c1f08b0480b3 0xaec049823300b2 0x99c37140598016) (w 0xaec0d083f9058a 0x2c5b480590632 0x164010807880b3 0x123c05e822c8043)) (q (w 0x2d4c0ab84b5091a 0x185c5ed83a70176 0x1661198b690586 0x20bc03cc2710319) (w 0x2af437187750b66 0x22ec15d87730bea 0x8461d809300b2 0x83205dc00b054e)))) (q (q (q (w 0x1b4404f80490146 0x22ec41783e70292 0x45445b8961102e 0x86c2d9891d00f2) (w 0x62401e85350eea 0x250439589c30bea 0x1dc43b980bb138e 0x171c3b4876f0ece)) (q (w 0x2da41c782a701a2 0x8402c8c3b0212 0x3492010c00b0126 0x24640af856305b6) (w 0x328202cc07d07b6 0xa5c46180798bba 0x1c4c1848b1b00b2 0x441c483fb03e6))) (q (q (w 0xaec1538439038e 0x8436a81ff0122 0x460058b6901a2 0xa409d8561185d) (w 0x14d40d0826703ea 0xf4533816b00ae 0x2c5b480110576 0xefc1c48bda8023)) (q (w 0x2da401081ff0022 0x18c089400b8016 0x17ec2a283d110ca 0xbdc15985910b2e) (w 0x1e9a008c1a31756 0x1d8400880218bb6 0x2ffc3b388fd0ede 0x462df8769138e)))))) (q (q (q (q (q (w 0x217c46680a50a29 0x23f4010803d9036 0xfd2010c5bf0ece 0xa6c57c8c590726) (w 0x4401082c70346 0x76c33f85250342 0x23f401e83590a7a 0x222a008c5bf0ece)) (q (w 0x4442988110492 0x33d42df876711fa 0x9b457c828a8023 0x228a01ec1a1164a) (w 0xbcc01d85db0042 0x17bc2f980110043 0x16fc3b388fd007a 0x2c6401440118016))) (q (q (w 0x27b41ac895916c6 0x4401080598342 0xf42df876711fa 0x312c14540118016) (w 0x68418680f51636 0x24616d803a8043 0x23f42f784170042 0x2c01e85c10ece)) (q (w 0x16404840118022 0x17043b388fd0022 0x251a008c00b007a 0xac0084093854e) (w 0x2f654c88788177 0x7ac14383d116b9 0x1bac5e8815305a2 0x219445487a716e2)))) (q (q (q (w 0x213c410888b11a2 0x1dbc3b08769138e 0x17043b3872b11fa 0x17cc07f85250bba) (w 0x2ec2848011082e 0xe3c02440bb8016 0xb444f6809f122a 0x2dc45e88153014a)) (q (w 0x2194454803b0f4e 0x1774427882111a2 0x1da44e380110176 0x6243b3872b11fa) (w 0x2c2e087711386 0x2fe41f082a48023 0x4459284210016 0x1dc15482b68023))) (q (q (w 0x17bc010839502ee 0x2ee005812f082e 0x584063831106ad 0x2ec15382ff048a) (w 0x4bc0a6814502de 0xc7c2ed81670016 0x272c4a886650dba 0x1b1c36486c50bba)) (q (w 0x50449d80a50d86 0x2960ad811f028a 0x29405dc5dd0079 0x2c00880e30002) (w 0x143460b86e28023 0x322008c011014b 0x6841f983f515f2 0x4421a800b0056))))) (q (q (q (q (w 0x31e11e8c548057 0xa14390809100b2 0x2be4014828b04d6 0x10d400581a107ea) (w 0x24647e802b0022 0x32657c8bf9043d 0x16fc3b385dd0121 0xfec18483728123)) (q (w 0xec06483f501a3 0x1d9c47e8091109e 0x4421a800b0b7e 0x186408c402b8056) (w 0x1e201dc9ed047a 0x213a048cb150612 0x38e2ee80bd817a 0xf403b80910192))) (q (q (w 0x44005802b164a 0x32417482448057 0x59c0d083f500ee 0x1b0c4e585db0bba) (w 0x4bc08f84350492 0x24405d81408123 0x2c015815b0002 0x45c59d402b8022)) (q (w 0x188c1ec8b530972 0x4600884350056 0xc242ed82a10985 0x68461983f300ee) (w 0xae00884390bba 0x23341218375167d 0x1da44e3802b0123 0xae00884390b7e)))) (q (q (q (w 0x177405dc2670eb1 0x30c20b88e913da 0x68458e81f481db 0x4407682da8227) (w 0x2c6c60941178056 0x251c03b83fb03e6 0x30c20b88e9054e 0x19a404541358872)) (q (w 0x28444a38103124a 0xbcc43c825d0552 0x45c4278865026a 0x1d9c3b988fd0bea) (w 0x30400583e90b7e 0xc6a015c02b0022 0x3b41b4408b881a 0xac008800103ca))) (q (q (w 0x22e04584168057 0x2d82015c0a50055 0x25ec0d88aa7065a 0x4e404c876700b6) (w 0x7c411e85c1008a 0x27b408c85f303f6 0x30cc15a83f3011e 0xe8c01580110872)) (q (w 0x1142ee8040808b 0xbc2020c0110872 0x30cc15a808f11d2 0xac02085dd0342) (w 0xd5463340418022 0x24c20b4045856a 0x16e6198077011e 0xdcc20b830904f5))))))) (q (q (q (q (q (q (w 0x24402d809386ca 0x10e40058041109e 0xae4020c02b0022 0x10e4022836880b7) (w 0xe8c000802b0022 0x10602d80410002 0x294c14586d9192d 0x1474336829104da)) (q (w 0x23a425f81cd0a42 0x10c1f08439008a 0x16e1b6808f05f2 0x12e40a8853b0bd5) (w 0xac020862307b2 0xdfa008c0110872 0x16dc1d281570efe 0x256c62c81690b66))) (q (q (w 0x19fc1d483a716a6 0x2f6c250853d036a 0xa9c30b800b0532 0x2392015c011175e) (w 0x123435380fb12d6 0xe9c17684af029e 0x2c29e81b50cfe 0x185c5ed84a10212)) (q (w 0xac00685b70872 0x179404e400d8022 0x42400689310057 0x360088bdb175e) (w 0x3403d89310159 0x445ed8baf0212 0x2be45b5400d814a 0x8e402181f10546)))) (q (q (q (w 0x10604a83f88023 0x175a008c0110752 0x102048c36702c2 0x2c00885e9063a) (w 0x2332020c67f001a 0x2c04a40ad86ea 0x1ada04ac5f3057e 0xfe2060c9c70bba)) (q (w 0x1640608309012a 0x1da405980410be6 0x106371800b0b7a 0xdac02c8021082d) (w 0x87c57c80268043 0x10400585251262 0x1b440278090804f 0x2084463815317a2))) (q (q (w 0x1dbc4a088d11152 0x1dcc2fa87670e56 0x16f43b489c713c6 0x27b41c780918bba) (w 0xfdc01385f3054e 0x84147800d04b2 0x231a013c00b0082 0x32c2ee888b03fa)) (q (w 0x24204ac1d70432 0xa9c4f6838f00d6 0x84013891d012a 0x271c0068259051e) (w 0x16f43b789410ed2 0x2f2013c0410016 0x9c005809185b6 0x2f403b8b6a817b))))) (q (q (q (q (w 0x10420b803f017b 0xfc20680bc807f 0x3a01fc00b004e 0xfc007c1a105b6) (w 0xc2c10c4027804e 0x251c50b403f8be6 0xa9c4f685e90176 0x44c0148283007e)) (q (w 0x2c6c61980770016 0x10e41f9831d001a 0x12f45374029804e 0xe1c1aa87588083) (w 0x2c6c00680290082 0xa6013843907e6 0xa4162808b00f1 0xfcc04783091636))) (q (q (w 0x9c21c800b1866 0x1ac29f836e8053 0x3b44f689271116 0x2cc0eb80950186) (w 0x15c48e81a10b66 0x1da43b789c71282 0x9c01481a10b7a 0x19fc0084027801a)) (q (w 0x177402c80210be6 0x2ec4f640118002 0x149417285dd0be6 0xc24074854914fe) (w 0x4421c83f30082 0x5040a68001028a 0x9c000800d06d2 0x9c00083a30016)))) (q (q (q (w 0x32457c803a8023 0x1d2010c3f30632 0x35c06a837708b2 0xa0c0fa84b11616) (w 0x2640fd81f707aa 0x10401d8119007e 0x17cc0108045011e 0xc641fa823b13da)) (q (w 0x242010c43507e6 0x34005802100ee 0x6cc008843507ea 0x34008800b0042) (w 0x2b406480d0804f 0x10d400585dd109e 0xa601381a10022 0x2b201dc2770329))) (q (q (w 0xa41d1884f0126 0x9c00884350016 0x4400780268023 0x3e01381a10556) (w 0xf841f980210945 0x38a008cb250842 0xf403b82ab0016 0x340078b250022)) (q (w 0x12f42e440118016 0x1b8a010c34500fa 0x2b140f6802100b6 0x2c940cb8d1505be) (w 0x8ec19581810e42 0x4421083e111ae 0x3e052800d001e 0x12845ed86110201)))))) (q (q (q (q (q (w 0x3c0388baf00de 0x2d3c005c00b001a 0x2c1df800b117e 0x361658b348017) (w 0x176c44286291129 0x16b40b485cd00ee 0x1da44e384c3098a 0x16f415d85f30a4a)) (q (w 0x16b4650400f8016 0x225456980168023 0x176c4b788851192 0x271c31f80110bba) (w 0xae42de87691396 0x3e00582b9001e 0xb22008c055023d 0x9940fa40218932))) (q (q (w 0x48447c402784da 0x1b8a01ec4750053 0x27b420b400f801e 0x9c145826701ea) (w 0x106136803f84ca 0x7a410740458bba 0x282c0dc805594b6 0xc4c2ee893904ae)) (q (w 0x260c44388970f52 0x2c2e08769138e 0x27b418b804280af 0x73c02cc90f04ce) (w 0x177460884bb00b7 0x1ae2a488930a7e 0xc92038c5dd00b1 0x28c261407991d2)))) (q (q (q (w 0x282c02a89fe80fb 0xc4c11183ed04ae 0x12ec44140558bba 0x260c4e3805500b6) (w 0x1562de85dd0ed2 0x154045c5df0139 0x2c03585490a7e 0x165a02ac00f00ae)) (q (w 0x1ae05183d300da 0x1912047c0450115 0x11ac39d851903ae 0x99c2878c668123) (w 0x15c439080f7037a 0x24e25d805b0ae6 0x17fc2ee889308de 0x25044bd86a51822))) (q (q (w 0x22342de876f0ece 0xfa04cc00b10f6 0x30442ff85dd08de 0xfe04c87810016) (w 0x11b429780070681 0x24e44ff8a0b14b6 0x1652003c2570626 0x1b42978035806a)) (q (w 0x2f745ca809984ea 0x1c3cd887d173a 0x25ec2fa85dd04ae 0x1dcc4e389830ec2) (w 0x16f43b4876f0ece 0x23a41ce8066814b 0x75c07a89ed047a 0x9c145833904ce))))) (q (q (q (q (w 0x177404e846f04ca 0x1d9c4bd85df0bfe 0x15401f80a50b7a 0x9a201fc00f00ae) (w 0x2f3c191809b035e 0x8e425d805b151a 0x223443488551126 0x15c4142872080b7)) (q (w 0x224c04ec0930ae6 0x304435285dd00b6 0x16e005887b111a 0x29604f80a304e9) (w 0x2b61898a6514b6 0x260c059c5dd000d 0x105a05dc769138e 0x8e415d82c9011a))) (q (q (w 0x2b4c12b8098811b 0x220c4b2808d107a 0x21f442985dd013a 0x2c39d80bb0f36) (w 0x1da44e58983138e 0x1cac3b789410ec2 0x2b443340bd8ece 0x16c05e886b0f32)) (q (w 0x1d844a0872b0bf6 0x1da43b787671306 0xb3c16c82c70b7a 0x1c202dc2d505ae) (w 0x1c642a82391526 0x1440c980b91419 0x15cc2b8819d0e42 0x27c03983ba80a3)))) (q (q (q (w 0x224c11484d100e7 0x1c2056c87b0f3a 0x23441f80ad00a2 0x1da43b789cb1282) (w 0x2c42a85bd0472 0xb54059885280e3 0x99c07a8042811b 0x9b413280270516)) (q (w 0x23411c8a930bba 0x16f43b489c71306 0xb5c16a805b00e2 0x16f202dc2c705b2) (w 0x16c43488670176 0x15c007800b00aa 0x1c8201fc03f059e 0x213c15f80f50322))) (q (q (w 0x5c03c82850506 0x12ec0e787ad0126 0x104c5478286802f 0xaec04a842480ab) (w 0x16e15d813080af 0x16b44fe852500cd 0x1f2033c00b0a7e 0x22a452d8115013e)) (q (w 0x1c6105889b0f5a 0x282a00bc09d002d 0xbf429781e70482 0x54c209806d04ea) (w 0x1d9c395876f0ec2 0x260c20587730bea 0x52a03ec5bd0ed2 0x282c12089b5007a)))))))) (q (q (q (q (q (q (q (w 0x2dc447b80810d16 0x1f44328057109e 0x1a9446380170816 0x1eb4454836314b6) (w 0x25043b48983138e 0x226c44585bd0ede 0x19c147800b0b5a 0x236136809280fb)) (q (w 0x24632180f10121 0x107a04ac2bb046a 0x19bc0588a0b0482 0x213c12e822f03b2) (w 0x1eb44328411012a 0x1d9c47e8769138e 0x296c14483fd0b7a 0x2d7a056c00b1136))) (q (q (w 0x7644108a0b01f2 0x102c056805b109e 0x1da44c184bb011a 0x2b6005889b0b7a) (w 0x1dc00285cd109d 0x282c19381690512 0x27f4267852f0a5a 0x16f43b78941118e)) (q (w 0x1f2059c8d11116 0x2c2d6888b015a 0xb440a980a480fb 0x52c1208302814b) (w 0x204036868b1416 0x213c5b888f702a6 0x102c052886500ae 0xd8c52d8115002e)))) (q (q (q (w 0x260c4e387ad1152 0x1dbc4a087610ed2 0x1dcc2fa87670e56 0x16b444d888b0b7a) (w 0x5e03e80670016 0x282c12f816d030d 0x1fc33786950162 0xb4c427822f03b2)) (q (w 0x1eb4432809505a2 0x1d9c47e8769138e 0x296c14483fd0b7a 0x1cea02bc00b1136) (w 0x15c11c805b00a2 0xb1c00b808d0816 0x2cc26684bb00fa 0x1da44c1800f00ce))) (q (q (w 0x226c468888b0b7a 0x5e005803f0b5a 0x1da44c189c7000d 0x234444585e50b7a) (w 0x5c43c800b1136 0x3d40634007807e 0x73c03c8721057e 0x24c04e82850506)) (q (w 0xfe2ee80178976 0x146002820f13ed 0x4007803f0115 0x42c1f84057800e) (w 0x14bc296898307da 0x177435288050e86 0x5bc02b80e90a92 0x50408d814d0002))))) (q (q (q (q (w 0x2c0038137028a 0xaec02d809080af 0x3a02dc4bb046a 0x15c0038001011e) (w 0x9f400e88de800f 0x5cc2e6400f89ea 0x19fc005800f012e 0x15e384806a801f)) (q (w 0x19e2328c0d1051 0x29c45ca8b97027d 0x17d42ed8b9d1062 0x271c4c1876112f6) (w 0x1da43b787670ee6 0x27cc11180670b7a 0x1c0058c9f001e 0x150c60640678a4a))) (q (q (w 0x4345d58777104a 0xb545238159049e 0x1c0078067058e 0x2c29282bb046a) (w 0xdc423788ec801f 0x20dc53883cf0962 0x37406c830904fa 0x93c261809701ae)) (q (w 0x271c3b0872b0b9a 0x1da43b7876702d2 0x234445485bd0b0e 0x8d4003800f119a) (w 0x2c33f85250576 0xd0a007c6430572 0x2f745ce8b97044a 0x1d844bd858f0b22)))) (q (q (q (w 0x1da43b787671306 0x19e6618a950b7a 0x163c035c0390685 0xe3c2de876f0ec2) (w 0xb5c52381f10086 0x149403382c705b2 0x327c4f98cc30cfe 0x3c003800b0692)) (q (w 0x1734636824e80cf 0x2344096858702d2 0x2c33f8067119a 0x190c00782bb046a) (w 0x83c0d3400f8572 0x95c31e864b0986 0x260c4e58b710bba 0x295c2de8769138e))) (q (q (w 0x1aa033c22308ca 0x163c5ee8225172e 0x260c3b0897b0b22 0x16f43b4876f0ece) (w 0x327c1a48067152a 0x4545ca406793e6 0x178456980da80d7 0x5743b48a1f1396)) (q (w 0x32842df864b062a 0x1eb4466889b109e 0x442033c2b900ce 0x3bc2ee820f0dfa) (w 0x272c292852f0a5a 0x17043b489831342 0x2c9c12d8c9f05ca 0x3c005800700ce)))))) (q (q (q (q (q (w 0x233429388d080db 0x2c007806700da 0x8d4010400f800e 0x20cc07d80268043) (w 0x8d417181fb05ba 0x9e321867f0576 0x34c31683610361 0x9c2e6824f012e)) (q (w 0xaec11a86430cfe 0xf4c379870a804f 0x19f418a806783c2 0x2504261858f13be) (w 0x1da43b789c70ec2 0x176c44a88c10b7a 0x7941fe83490016 0x3c0138cc3193e))) (q (q (w 0x1b62d7800b000e 0x7942ed818b1091 0xf3c1c8837080f3 0x4c623853f157e) (w 0x5b45be81ab02f6 0x327c29388310456 0x1dbc4e38761134e 0xb9459385bf0ed2)) (q (w 0x10a419f818f00f2 0x61434e86f68027 0x19f424b830f066e 0x25ec47e84c313be) (w 0x271c3b089410406 0x26bc3b4876f0ece 0x2a542ed88c10b82 0x1e40cf8cc307fa)))) (q (q (q (w 0x10a41a48c9f03ca 0x1c007806d0026 0x28ac09440798016 0xdc40d80b706c2) (w 0x125c191885f0472 0x327c29388c113be 0x272c4a0897b11fa 0x1da43b787671306)) (q (w 0xb9412d8b270b7e 0x2c036801300f2 0x4e003800f0852 0x19f40b8842703c1) (w 0x25040168923099e 0x1da43b789c70ec2 0x16fc3258ca103be 0xb9c46685270002))) (q (q (w 0x8fc01388c711a2 0xff400383490016 0x19a013c013001e 0x231c2c784cf0cfa) (w 0x63c3b0894105ce 0x328441b876f062a 0x9c4278b870b7e 0x233444d88d10a4e)) (q (w 0x3c1fe80130002 0x1b8c00383490016 0x190c29b8058801f 0x144407a86748027) (w 0xaec3218013082e 0x9e00785dd0027 0x17043b485dd01f9 0x1ea444b80271096))))) (q (q (q (q (w 0x16600785090016 0x19e005803f1125 0x334032830f1745 0x2e545b888fb04ae) (w 0x5c45087a515d6 0x17d42ee85f90bf6 0x1da43b989c71306 0x153c2a483490b7a)) (q (w 0x1c2a4802700ce 0x1ca033c059001e 0x1b62df87691396 0x8942ca829307bd) (w 0x2b8c108806d05ae 0x5c44989af1742 0x17d45b885dd17ba 0x1d844a0897b11fa))) (q (q (w 0x1dbc3b38773138e 0x9c41f85bf0ed2 0xd24005879d111a 0x19c02c800f000e) (w 0x246c0aa80ae80e7 0x19cc23b8a071472 0x2b4c0328099041e 0x99c1d5407996e2)) (q (w 0x8e4549804307ae 0x23a416381a30612 0x26407f8b9514b6 0xd2403c88471742) (w 0x5c0058223000e 0x271c2ee8bdd04ae 0x1cac4bd89cb1306 0x1b40f781548087)))) (q (q (q (w 0x11ec31b80a280db 0x26bc03685590406 0x1e634a818480db 0xc04072822b0146) (w 0x4ac092825d0cba 0x12c16c85ff024e 0x1b64d785f500da 0x28c0aa8abf00f1)) (q (w 0x13433e83b5075e 0x228426789af00da 0x21042ee8ad3002e 0x23f42fa80430f3e) (w 0x272c3b0894112f6 0x1dbc3b38773138e 0x16400785bd0ed2 0x10e013807300ce))) (q (q (w 0x3a2026c39b1785 0x10c0a68549007e 0x28c5184059801e 0x19e05f809f00c6) (w 0x98201ac2930069 0x130a036c20f1236 0x2b8c03683150a5a 0x89401a875f0e8a)) (q (w 0x272c5b88ad300ce 0x2f742ee89c71306 0x165411583ba80db 0x2dc4033803107a6) (w 0xc604f87090692 0x2b4c05187190775 0x27c018873f0d7e 0xac401a403197ba))))))) (q (q (q (q (q (q (w 0xb5c1128207020a 0x277457182110062 0x1b0c36d87430eba 0x5c074834900da) (w 0x1d1a018c16f0bba 0x3a40188477066a 0x3c00385dd002e 0x4bc0058137029a)) (q (w 0x1b629780348063 0xb5c11281050b22 0xfe01f800e80e7 0x6da008c0110281) (w 0x9dc00e802f14aa 0x88411581830022 0x1cc5698067006a 0x1ae400581370692))) (q (q (w 0xc8c39c8b710e2a 0x5344ee817b099e 0x1b145d0821102b6 0x1d140748ae3025e) (w 0x17d401f816f0282 0x1e143c387890ec2 0x50402c80270062 0x9e2008c0070086)) (q (w 0x9e5ca80a31462 0x5a008c0110115 0xbe28484cd00aa 0xc64748643109d) (w 0x27c02b80ff0c7a 0x231c2a682570866 0x271c00087ad005e 0x1cac47e89cb1306)))) (q (q (q (w 0x45401e8300805f 0x89c0b681e6807b 0x82456e8b95157a 0x8ac01e82870416) (w 0x5c10e840b106e 0x1eb428484cd0976 0xfe29f828f0002 0x10e15d80e11a0d)) (q (w 0x23e42c680a901c9 0x1243318475007a 0x2dc431e825700ce 0x272c4c189c70f5a) (w 0x14c3b985f50ed2 0x226c2de87670e56 0x1262a680011152 0x27c0278b9500ad))) (q (q (w 0x102c41b822b007a 0x12442780130086 0x219401f88c70a9a 0x14241a48053005e) (w 0x1da44c189c70f5a 0x1cac3b789a70ec2 0x16f43b985f50ece 0xa3c00088a91136)) (q (w 0x190c043884e8027 0x3fc23488e907de 0xbe00b800b1136 0x28c055832f01e5) (w 0x11c401c8a0711f6 0x104c205802f0132 0x1eb40038349002e 0x1dbc3b087691306))))) (q (q (q (q (w 0x226c2de87670e56 0xfe000800b11a2 0x9fc02f863d0049 0xa0401682570866) (w 0x133c571810f12ca 0xd2401f88c703be 0x272c4c189c70f5a 0x1dbc4a087610ed2)) (q (w 0x16f43b3872b11fa 0x4c00088a91136 0x1c007801111a2 0x8c57740258016) (w 0xf6000811d007a 0x1c8441b82e10c75 0x26c1d78b8d157e 0xe450388fb0a4a))) (q (q (w 0xf404c83ad08e2 0xd2400b802f0816 0x1da44c187ad000e 0x1d9c395876f0ec2) (w 0x226c2de87730bea 0x5e000800b11a2 0xbe0278b9500cd 0x89410382b30069)) (q (w 0x18c34b8184807b 0xf412b863d007f 0xd240cf8043109e 0x17d44e589830f5a) (w 0x25044b288650ee6 0x271c01687670e56 0x16f43b787610ed2 0xf600088a91136)))) (q (q (q (w 0x5fc01a806b005d 0xb401e88370456 0x5c46381df12ca 0xd24009802510ca) (w 0x271c3d6800f000e 0x25043b087691306 0x17d43b3872b0ede 0x22a444d85bd0ee6)) (q (w 0x44000800b11a2 0xdec0334013851e 0x21945ca8433151e 0x5e00087ad05e6) (w 0x2410780eb0ca9 0x287c062830f062a 0x9cc03b882106c6 0xa9c0b4824f04aa))) (q (q (w 0x2b745ca8301044e 0xb2c1048205001a 0x269c4c187670f5a 0x8ac3b985f50ede) (w 0x272c556884f0466 0x444d85bd0ed2 0x7140518132801b 0x48c3aa8753172a)) (q (w 0x34143855b059a 0x12ec10e88370456 0x260c3d68509099a 0x14fc3b985f50ed2) (w 0x16f43b3872b00a6 0x3600088a91136 0xeac1b88383068d 0x110c030801d07ae)))))) (q (q (q (q (q (w 0x20c474884f1042 0xc5402b80ff055e 0x9c00d80710612 0x70405a809f0c8e) (w 0x260c4e387ad0692 0x1dbc3b087691396 0x1dcc2fa87711386 0x16f43b3872b00a6)) (q (w 0x153400088a91136 0x960cf800d118e 0x131403b8169196d 0x1794107852b07de) (w 0x271c1388321062a 0x83c08840279306 0x213c15485e504ae 0xb345ca837b004e))) (q (q (w 0x260c4e387ad004a 0x16f43b985f50ed2 0x9643c80011136 0x27c033803300ad) (w 0x40c0838a1e804f 0xa2017c2ad0606 0x9c1668301024a 0x9441b822b005e)) (q (w 0x5c00688c70a9a 0x1eb4003834900a6 0x1d843b48983138e 0x1d9c39588fd0ede) (w 0x226c2de87730bea 0x400588d11152 0x14b413a400d90f2 0x2e5421980178132)))) (q (q (q (w 0x43d682f310ca 0x18400e84de804b 0x133c41083230886 0x30f400d88c70106) (w 0x8ac05a88370c8e 0x213c18482c70596 0xabc52d8b95005e 0x43d68349002e)) (q (w 0x3034115806c802f 0xc8418a803e8037 0x14200ec25904e2 0x213c15485e504ae) (w 0x77c571837b003a 0x6c41b8023118e 0x47402582cd172a 0x1c1a48025002e))) (q (q (w 0x272c4c189c70f5a 0x1dbc4a087610ed2 0x1dc44e1876711fa 0x226c2de87730bea) (w 0x400588d11152 0x44009800d10f2 0x2241f74017801e 0x1794492820f1422)) (q (w 0x18c03286890cd6 0x21945ca8a190156 0x6e43c87ad05e6 0x30dc4108037109d) (w 0xec447d401d8076 0x25944634023875e 0x8c55f8837003a 0x14bc296809b0036))))) (q (q (q (q (w 0x3400b8039140e 0x272c4c1800f000e 0x1dbc4a087610ed2 0x17d43b3872b11fa) (w 0x22a444d85bd0ee6 0x44000800b11a2 0x114007400d8026 0x4e0458011801a)) (q (w 0x27c40b2401791a2 0x2dc13183cd060e 0x1c841b083d50676 0x8e401082e105be) (w 0x18b401b88208037 0x13a429f80150e32 0x20dc0b68b7d02f6 0x12ec02d818f109e))) (q (q (w 0x272c4c18017067e 0x1dbc4d387610ed2 0x1c007800d0b7e 0x56008800b1136) (w 0x226c07f8ad30061 0x24261401d8016 0xc040f180a70b1a 0xb4c0fc841f04ba)) (q (w 0xd242a5801d004e 0x1d843b489cb138e 0x1dcc2fa876711fa 0x2194087889b0f5a) (w 0x250400b8015118e 0x3c00585bf0ede 0x105a004c011000e 0x26c462a82f5027a)))) (q (q (q (w 0x1734127827d0b32 0x271c11a82bb01c2 0x5a406f401d8016 0xcc42968005048e) (w 0x1d843b489cb0cfa 0x16fc3b78941099e 0x10740d6841a800b 0xb4c12e809b06c2)) (q (w 0x2b4c0028027023a 0xc8c41b801d109e 0x133c51e817b005a 0x2194087800903be) (w 0x271c00b84290692 0x25043b087691396 0x16fc3b388fd0ede 0x2c44d87ad000e))) (q (q (w 0x54463800f001a 0xb7c14a40058022 0x392004c0210036 0x271c01b8a3908d2) (w 0xa00dc9cb1306 0x51c04280cf0816 0xe0cf80f91042 0x262c58f80850031)) (q (w 0x2b4c0138003106e 0x1534004884f16e2 0x271c1a4853f0a96 0x1d843b489cb1306) (w 0x1dc44e1876f134e 0x226c3d680410b7e 0xf541bb4003918e 0xb7c03a801f0b0a))))))))) (q (q (q (q (q (w 0x8402180090da6 0x28ac13740098852 0x6611c80b706c2 0x11a45a282f7027d) (w 0x102c33e858f0b22 0x208401b8a390036 0xc8c004884f0032 0xc0ef84cf02f6)) (q (w 0x226c00a88c7000a 0x5c02080110f5a 0x1da44e58983138e 0x17d43b789410ec2) (w 0x3400585bf0ee6 0x22c001c007001e 0x2619f8a9a800b 0x9c34782af132d))) (q (q (w 0xab40344011817e 0x440fc841f014e 0x14ac0ee84c3098a 0x994136828b01ce) (w 0x24463854b0bca 0x5c1a4853f151e 0x1da433389cb138e 0x1dcc2fa876f0ec2)) (q (w 0x241c179889b0f5a 0x21e4432837d02f6 0x1d9c47e8003000a 0x3c006800b0b7e) (w 0x15cc14a4011800e 0x9b2004c4950012 0x133c191841d0bca 0x5ec0088009118e)))) (q (q (q (w 0x2194483837d0136 0x23f43b789410852 0x3c00685bf0ece 0xc0028879000e) (w 0x17941328b06800f 0x34003800310f2 0x2001c005001e 0x305c001c0030026)) (q (w 0x1b8a003c08b000b 0x11a45844009800a 0x5742f68244801b 0x272c4e384c50986) (w 0x3c026824a801f 0x1443c82af14ee 0x170c3b489831396 0x14cc28486230b12))) (q (q (w 0x213c005889b0f5a 0x24003800317c6 0xc00380008007 0xe02380019832) (w 0xc002c3bf0001 0x1e30a805c8007 0x414e82010dc5 0x43c4b080268013)) (q (w 0x228c46083510826 0x342f088c910be 0x250439589e31476 0x271c4c1876112a2) (w 0x170c3b4876f0ece 0x3c0d486e2801f 0x414c81090016 0x206a007c0090006))))) (q (q (q (w 0x26c050841d085a 0x2dc412e810f00ce 0x1784464885f1182 0x23f44f18a3b001a) (w 0x1d9c4e389831282 0xf242e187690ede 0x2c003896b075a 0x2400182990212)) (q (w 0xb1c30b81d30912 0x1b8c000800f184a 0xac30b836a8007 0x40848003000f) (w 0xc03784408007 0x1c000807b0002 0x280010212 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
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
  intro h28 h32 h44 h48 h50 h52 h58 h59 h61 h64 h81 h110 h114 h122 h123 h126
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
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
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
  have good : Claims4 f s2105252 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z4008,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R u7 Z1113 7),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3245⟩,⟨⟨Z433,(R Z4105 u48 48),Z433,Z433⟩,Z1417,Z2410,Z3441⟩,⟨(R u6 Z635 6),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2695 u114 114),Z3660⟩,⟨Z907,Z1880,Z2855,Z3880⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4031,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1163,Z2250,(R u126 Z3302 126)⟩,⟨⟨Z480,Z4126,Z480,Z480⟩,(R Z1478 u125 125),Z2432,Z3509⟩,⟨(R u7 Z691 7),(R (R Z1745 u66 66) u114 114),(R Z2751 u125 125),Z3722⟩,⟨Z952,(R u70 Z1938 70),Z2890,Z3921⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4053,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1286,Z2266,Z3339⟩,⟨⟨Z527,Z4153,Z527,Z527⟩,(R u126 Z1525 126),(R u50 Z2560 50),Z3572⟩,⟨(R u71 Z732 71),Z1789,Z2807,Z3784⟩,⟨Z1003,(R u71 Z1997 71),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3961⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4073,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1347 u28 28) u59 59),(R (R Z2326 u110 110) u125 125),Z3390⟩,⟨Z577,Z1572,(R Z2641 u123 123),Z3619⟩,⟨(R u81 (R u65 Z832 65) 81),Z1833,Z2835,Z3829⟩,⟨(R u6 Z1069 6),(R u121 Z2093 121),(R u61 (R u57 Z3122 57) 61),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4014,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1129 7),Z2197,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z442,Z4110,Z442,Z442⟩,(R Z1424 u96 96),Z2414,Z3470⟩,⟨(R u6 Z650 6),Z1693,Z2700,Z3689⟩,⟨(R Z924 u17 17),(R (R Z1900 u69 69) u97 97),Z2859,Z3886⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4037,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u32 Z1178 32),Z2254,Z3317⟩,⟨⟨Z487,Z4131,Z487,Z487⟩,(R u32 Z1482 32),Z2468,Z3515⟩,⟨(R u7 Z703 7),Z1751,Z2757,Z3749⟩,⟨(R (R Z976 u28 28) u52 52),(R u70 Z1950 70),Z2907,Z3931⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4058,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1295 u28 28) u58 58),Z2272,Z3357⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4158,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u32 Z1535 32),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3578⟩,⟨(R u32 Z751 32),Z1799,Z2811,Z3791⟩,⟨Z1034,(R u71 Z2003 71),Z3095,Z3971⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4079,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1371 u123 123),Z2336,Z3413⟩,⟨Z587,Z1578,(R Z2646 u123 123),Z3633⟩,⟨Z845,Z1839,Z2839,Z3859⟩,⟨(R u6 Z1076 6),Z2117,(R u126 Z3199 126),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4020,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1146 71),Z2209,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z463,(R Z4115 u48 48),Z463,Z463⟩,(R u61 Z1444 61),Z2419,Z3491⟩,⟨(R u70 Z664 70),(R u50 Z1705 50),Z2730,Z3707⟩,⟨Z929,(R u6 Z1909 6),(R (R Z2881 u52 52) u64 64),Z3903⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4043,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1213 u96 96),Z2258,Z3321⟩,⟨⟨Z496,Z4136,Z496,Z496⟩,(R u32 Z1492 32),(R Z2483 u110 110),Z3525⟩,⟨(R u71 Z717 71),Z1758,(R Z2777 u62 62),Z3757⟩,⟨Z990,(R u7 Z1967 7),Z2911,Z3943⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4063,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1318 u122 122),Z2276,Z3376⟩,⟨⟨Z554,Z4164,Z554,Z554⟩,(R u32 Z1539 32),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3593⟩,⟨Z778,(R (R Z1820 u44 44) u52 52),Z2815,Z3817⟩,⟨(R u81 Z1041 81),Z2023,(R (R Z3099 u122 122) u123 123),Z3980⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4084,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1403,Z2393,Z3424⟩,⟨Z609,(R Z1583 u96 96),Z2681,Z3644⟩,⟨(R Z866 u17 17),Z1847,Z2844,Z3863⟩,⟨(R u70 Z1093 70),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u126 (R (R Z3208 u110 110) u125 125) 126),Z3998⟩⟩⟩,⟨⟨⟨⟨Z163,Z4026,Z163,Z163⟩,(R u71 Z1153 71),(R Z2219 u123 123),Z3295⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z4120,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,Z1462,Z2424,Z3501⟩,⟨(R u70 Z676 70),Z1730,Z2742,Z3716⟩,⟨(R u81 Z937 81),(R u6 Z1923 6),Z2886,Z3911⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4048,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u121 Z1255 121),Z2262,Z3331⟩,⟨⟨Z519,(R Z4142 u48 48),Z519,Z519⟩,Z1513,(R Z2487 u110 110),Z3566⟩,⟨(R u71 Z726 71),Z1769,(R u126 Z2793 126),Z3778⟩,⟨Z999,(R u7 Z1978 7),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3951⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4068,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1322,Z2317,Z3384⟩,⟨Z567,(R u32 Z1544 32),Z2623,Z3614⟩,⟨(R u81 (R u65 Z824 65) 81),Z1828,Z2824,Z3825⟩,⟨(R Z1054 u69 69),Z2054,(R Z3103 u123 123),Z3984⟩⟩,⟨⟨⟨Z424,Z4089,Z424,Z424⟩,Z1410,Z2401,Z3433⟩,⟨(R (R Z627 u69 69) u73 73),(R u32 Z1601 32),Z2691,Z3652⟩,⟨(R (R Z897 u66 66) u114 114),Z1851,Z2849,Z3867⟩,⟨(R u70 Z1100 70),(R (R Z2168 u110 110) u122 122),(R u61 Z3225 61),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4009,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1116 7),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3246⟩,⟨⟨Z434,Z4107,Z434,Z434⟩,Z1421,Z2411,Z3445⟩,⟨(R u6 Z644 6),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2696 u114 114),Z3661⟩,⟨Z916,Z1881,Z2856,Z3881⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4032,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u32 Z1168 32),Z2251,(R u126 Z3304 126)⟩,⟨⟨Z481,Z4127,Z481,Z481⟩,(R Z1479 u125 125),Z2433,Z3510⟩,⟨(R u7 Z694 7),Z1746,(R Z2752 u125 125),Z3724⟩,⟨Z963,(R u70 Z1941 70),Z2896,(R Z3923 u48 48)⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z4054,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),Z2267,Z3341⟩,⟨⟨Z528,Z4154,Z528,Z528⟩,(R u126 Z1526 126),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3574⟩,⟨Z735,(R (R Z1794 u67 67) u97 97),Z2808,Z3786⟩,⟨Z1004,(R u71 Z1999 71),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z3963 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4074,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1354,(R (R Z2327 u110 110) u125 125),Z3401⟩,⟨Z578,Z1573,(R Z2642 u123 123),Z3620⟩,⟨(R u81 (R u65 Z834 65) 81),Z1834,Z2836,Z3830⟩,⟨(R u6 Z1071 6),(R u121 Z2096 121),(R u61 (R u57 Z3123 57) 61),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4015,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1130 7),Z2198,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z443,Z4112,Z443,Z443⟩,(R Z1426 u96 96),Z2415,Z3472⟩,⟨(R u6 Z651 6),(R u50 Z1696 50),(R Z2723 u49 49),Z3691⟩,⟨(R u81 Z925 81),(R (R Z1901 u69 69) u97 97),Z2862,Z3895⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4038,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u32 Z1181 32),Z2255,Z3318⟩,⟨⟨Z490,(R Z4132 u48 48),Z490,Z490⟩,(R u32 Z1483 32),Z2469,Z3517⟩,⟨(R u7 Z704 7),Z1752,(R u50 Z2759 50),Z3750⟩,⟨(R (R Z977 u28 28) u52 52),(R Z1952 u110 110),Z2908,Z3933⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4059,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1296,Z2273,Z3372⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4159,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u32 Z1536 32),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3579⟩,⟨(R Z761 u48 48),Z1800,Z2812,Z3792⟩,⟨(R u81 Z1035 81),(R u71 Z2004 71),Z3096,Z3973⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4080,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1372 u123 123),(R (R Z2352 u48 48) u62 62),Z3415⟩,⟨Z590,Z1579,Z2678,Z3639⟩,⟨(R u50 Z858 50),Z1841,Z2840,Z3860⟩,⟨(R u6 Z1077 6),Z2135,(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126),Z3995⟩⟩⟩,⟨⟨⟨⟨Z141,Z4021,Z141,Z141⟩,(R u71 Z1148 71),Z2214,(R u126 Z3291 126)⟩,⟨⟨Z466,Z4117,Z466,Z466⟩,(R Z1449 u25 25),Z2420,Z3495⟩,⟨(R u70 Z667 70),(R u50 Z1707 50),Z2732,Z3708⟩,⟨Z931,(R u6 Z1918 6),(R Z2883 u64 64),Z3905⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4044,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u121 Z1246 121),Z2259,Z3325⟩,⟨⟨Z506,Z4137,Z506,Z506⟩,(R u32 Z1493 32),(R Z2484 u110 110),Z3545⟩,⟨(R u71 Z720 71),Z1760,(R u126 Z2781 126),Z3763⟩,⟨Z992,(R u7 Z1968 7),(R u121 Z2942 121),Z3945⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4065,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1319 u122 122),(R u61 Z2279 61),Z3378⟩,⟨⟨Z556,Z4166,Z556,Z556⟩,(R u32 Z1540 32),(R (R Z2617 u49 49) u52 52),Z3602⟩,⟨(R Z786 u96 96),(R (R Z1823 u44 44) u52 52),Z2817,Z3818⟩,⟨(R u81 Z1043 81),(R Z2033 u48 48),(R (R Z3100 u122 122) u123 123),Z3981⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4085,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1404,Z2394,Z3425⟩,⟨Z610,(R Z1584 u96 96),Z2682,Z3645⟩,⟨(R u81 Z873 81),Z1848,Z2845,Z3864⟩,⟨(R u70 Z1095 70),(R (R Z2164 u110 110) u122 122),(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126),(R Z3999 u48 48)⟩⟩⟩,⟨⟨⟨⟨Z164,Z4027,Z164,Z164⟩,(R u71 Z1155 71),(R Z2220 u123 123),Z3296⟩,⟨⟨Z474,Z4122,Z474,Z474⟩,Z1468,Z2425,Z3505⟩,⟨(R Z682 u110 110),(R (R (R Z1742 u66 66) u97 97) u114 114),(R Z2747 u125 125),Z3718⟩,⟨(R u81 Z939 81),(R u6 Z1924 6),Z2887,Z3915⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4049,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u121 (R u81 Z1257 81) 121),Z2263,Z3333⟩,⟨⟨(R (R Z521 u67 67) u73 73),(R Z4143 u48 48),(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,(R u126 Z1514 126),(R u121 Z2525 121),Z3568⟩,⟨(R u71 Z727 71),Z1777,(R u126 Z2794 126),Z3780⟩,⟨Z1000,(R u71 Z1991 71),Z3052,Z3955⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4069 u48 48),(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R (R Z1344 u25 25) u28 28) u59 59),Z2320,Z3385⟩,⟨Z568,Z1552,Z2626,Z3615⟩,⟨(R u81 (R u65 Z826 65) 81),Z1829,Z2832,Z3826⟩,⟨Z1057,Z2059,(R u61 (R u57 Z3116 57) 61),Z3985⟩⟩,⟨⟨⟨Z425,Z4102,Z425,Z425⟩,Z1411,(R Z2404 u48 48),Z3434⟩,⟨(R (R Z628 u69 69) u73 73),(R u32 (R Z1608 u28 28) 32),Z2692,Z3653⟩,⟨Z898,Z1852,Z2850,Z3868⟩,⟨(R u70 Z1102 70),(R (R Z2169 u110 110) u122 122),(R u61 Z3226 61),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4010,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1120 7),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3247⟩,⟨⟨Z437,Z4108,Z437,Z437⟩,(R Z1422 u96 96),Z2412,Z3446⟩,⟨(R u6 Z647 6),(R u1 Z1644 1),(R Z2697 u114 114),Z3665⟩,⟨(R Z919 u17 17),Z1886,Z2857,Z3883⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4033,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u32 Z1172 32),Z2252,Z3307⟩,⟨⟨Z484,Z4128,Z484,Z484⟩,(R Z1480 u125 125),Z2434,Z3512⟩,⟨(R u7 Z695 7),Z1748,Z2753,Z3745⟩,⟨(R (R Z973 u28 28) u52 52),(R u70 Z1944 70),Z2897,Z3927⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4055 u48 48),(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),Z2268,Z3352⟩,⟨⟨Z532,Z4155,Z532,Z532⟩,(R Z1528 u96 96),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3575⟩,⟨Z739,(R (R Z1795 u67 67) u97 97),Z2809,Z3787⟩,⟨(R (R Z1025 u5 5) u17 17),(R u71 Z2000 71),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3967⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4076,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1365,(R Z2328 u125 125),Z3403⟩,⟨Z579,Z1575,(R Z2644 u123 123),Z3623⟩,⟨(R u81 (R u65 Z837 65) 81),Z1835,Z2837,Z3854⟩,⟨(R u6 Z1073 6),(R u121 Z2102 121),(R u61 (R u57 Z3124 57) 61),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4017,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1139 71),Z2201,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z459,Z4113,Z459,Z459⟩,(R Z1427 u96 96),Z2416,Z3488⟩,⟨(R u6 Z653 6),(R u50 Z1699 50),Z2727,Z3692⟩,⟨(R u81 Z926 81),(R (R Z1904 u69 69) u97 97),Z2863,Z3899⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4039,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1186,Z2256,Z3319⟩,⟨⟨Z493,Z4134,Z493,Z493⟩,(R u32 Z1484 32),Z2481,Z3521⟩,⟨(R u7 Z706 7),Z1754,(R u50 Z2765 50),Z3752⟩,⟨Z981,Z1958,Z2909,Z3937⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4060,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1307,Z2274,Z3373⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4161,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u32 Z1537 32),Z2594,Z3589⟩,⟨Z769,Z1803,Z2813,Z3801⟩,⟨(R u81 Z1037 81),Z2005,Z3097,Z3977⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4081,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1373 u123 123),(R (R Z2353 u48 48) u62 62),Z3417⟩,⟨Z599,(R Z1581 u96 96),Z2679,Z3641⟩,⟨(R u50 Z860 50),Z1842,Z2841,Z3861⟩,⟨(R u70 Z1086 70),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u126 (R (R Z3206 u122 122) u125 125) 126),Z3996⟩⟩⟩,⟨⟨⟨⟨Z161,Z4023,Z161,Z161⟩,(R u71 Z1150 71),(R Z2217 u123 123),(R u126 Z3292 126)⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z4118,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,Z1457,Z2421,Z3498⟩,⟨(R u70 Z670 70),(R u50 Z1710 50),Z2736,Z3712⟩,⟨Z933,(R u6 Z1920 6),(R (R Z2884 u52 52) u64 64),Z3907⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4045,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u121 Z1249 121),Z2260,Z3326⟩,⟨⟨Z507,Z4139,Z507,Z507⟩,(R Z1506 u62 62),(R Z2485 u110 110),Z3563⟩,⟨(R u71 Z721 71),Z1763,(R u126 Z2787 126),Z3775⟩,⟨Z995,(R u7 Z1976 7),(R u121 Z2943 121),Z3947⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4066,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1320 u122 122),(R u61 Z2286 61),Z3380⟩,⟨Z564,(R u32 Z1541 32),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3611⟩,⟨(R Z789 u96 96),(R (R Z1824 u44 44) u52 52),Z2818,Z3820⟩,⟨Z1045,Z2042,(R (R Z3101 u122 122) u123 123),Z3982⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z4086,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1405,Z2395,Z3427⟩,⟨Z616,(R Z1585 u96 96),Z2683,Z3649⟩,⟨(R u81 Z876 81),Z1849,Z2846,Z3865⟩,⟨(R u70 Z1097 70),(R (R Z2166 u110 110) u122 122),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z4000 u48 48)⟩⟩⟩,⟨⟨⟨⟨Z187,Z4028,Z187,Z187⟩,(R u71 Z1156 71),(R Z2221 u123 123),Z3298⟩,⟨⟨Z477,Z4123,Z477,Z477⟩,(R Z1476 u125 125),Z2427,Z3506⟩,⟨Z686,(R (R (R Z1743 u66 66) u97 97) u114 114),(R Z2748 u125 125),Z3719⟩,⟨Z942,(R u6 Z1925 6),Z2888,Z3917⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4051,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 (R u81 Z1260 81) 121),Z2264,Z3335⟩,⟨⟨(R (R Z522 u67 67) u73 73),(R Z4144 u48 48),(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,(R u126 Z1516 126),(R u121 (R u81 Z2529 81) 121),Z3569⟩,⟨(R u71 Z729 71),Z1778,(R Z2802 u114 114),Z3782⟩,⟨Z1001,(R u71 Z1993 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3957⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z4071,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R (R (R Z1345 u25 25) u28 28) u59 59),(R (R Z2323 u110 110) u125 125),Z3386⟩,⟨Z569,Z1560,Z2627,Z3616⟩,⟨(R u81 (R u65 Z828 65) 81),Z1830,Z2833,Z3827⟩,⟨(R u6 Z1060 6),Z2060,(R u61 (R u57 Z3117 57) 61),Z3986⟩⟩,⟨⟨⟨Z428,Z4103,Z428,Z428⟩,Z1415,(R Z2406 u48 48),Z3436⟩,⟨(R (R Z631 u69 69) u73 73),(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2693,Z3656⟩,⟨Z903,(R Z1874 u5 5),Z2853,Z3872⟩,⟨(R u70 Z1103 70),Z2170,(R u61 Z3227 61),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4013,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1127 7),(R (R Z2195 u44 44) u59 59),Z3257⟩,⟨⟨Z440,Z4109,Z440,Z440⟩,(R Z1423 u96 96),Z2413,Z3469⟩,⟨(R u6 Z648 6),(R (R Z1661 u41 41) u49 49),(R Z2699 u114 114),Z3675⟩,⟨(R Z921 u17 17),Z1892,Z2858,Z3884⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4034,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u32 Z1174 32),Z2253,(R Z3315 u96 96)⟩,⟨⟨Z486,Z4129,Z486,Z486⟩,Z1481,Z2467,Z3514⟩,⟨(R u7 Z701 7),Z1749,(R u50 Z2754 50),Z3746⟩,⟨(R (R Z975 u28 28) u52 52),(R u70 Z1947 70),Z2903,Z3929⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4057,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),Z2269,Z3353⟩,⟨⟨Z538,Z4157,Z538,Z538⟩,Z1534,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3577⟩,⟨(R u32 Z745 32),(R (R Z1798 u67 67) u97 97),Z2810,Z3789⟩,⟨(R (R Z1027 u5 5) u17 17),(R u71 Z2002 71),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3969⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4078,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1370 u123 123),Z2334,Z3410⟩,⟨Z580,Z1576,(R Z2645 u123 123),Z3632⟩,⟨(R u81 Z840 81),Z1837,Z2838,Z3858⟩,⟨(R u6 Z1074 6),(R (R Z2112 u73 73) u97 97),(R (R u61 Z3129 61) u62 62),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4018,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1144 71),Z2203,(R Z3261 u125 125)⟩,⟨⟨Z460,Z4114,Z460,Z460⟩,Z1428,Z2418,Z3489⟩,⟨(R u70 Z661 70),(R u50 Z1701 50),Z2729,Z3696⟩,⟨(R u81 Z928 81),Z1905,(R (R Z2880 u52 52) u64 64),Z3900⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4040 u48 48),(R u6 Z261 6),(R u6 Z261 6)⟩,Z1196,Z2257,Z3320⟩,⟨⟨Z495,Z4135,Z495,Z495⟩,Z1487,(R Z2482 u110 110),Z3524⟩,⟨(R u71 Z714 71),Z1757,(R u50 Z2766 50),Z3756⟩,⟨Z986,(R u7 Z1965 7),Z2910,Z3940⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4062,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1317 u122 122),Z2275,Z3375⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4162,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u32 Z1538 32),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3591⟩,⟨Z772,Z1812,Z2814,Z3803⟩,⟨Z1039,Z2011,Z3098,Z3979⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4082 u48 48),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1374 u123 123),Z2382,Z3422⟩,⟨(R Z602 u5 5),(R Z1582 u96 96),Z2680,Z3642⟩,⟨(R u50 Z863 50),Z1844,Z2843,Z3862⟩,⟨(R u70 Z1091 70),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126),Z3997⟩⟩⟩,⟨⟨⟨⟨Z162,(R Z4024 u48 48),Z162,Z162⟩,(R u71 Z1152 71),Z2218,(R u126 Z3293 126)⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z4119,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,Z1460,Z2422,Z3500⟩,⟨(R u70 Z673 70),Z1715,Z2738,Z3713⟩,⟨(R u81 Z935 81),(R u6 Z1921 6),(R (R Z2885 u52 52) u64 64),Z3909⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4047,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u121 (R u81 Z1251 81) 121),Z2261,Z3328⟩,⟨⟨Z510,(R Z4141 u48 48),Z510,Z510⟩,Z1512,Z2486,Z3564⟩,⟨(R u71 Z723 71),Z1768,(R u126 Z2788 126),Z3776⟩,⟨Z998,(R u7 Z1977 7),(R u121 Z2944 121),Z3949⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4067,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1321 u122 122),Z2315,Z3382⟩,⟨Z565,(R u32 Z1543 32),(R (R Z2619 u52 52) u59 59),Z3613⟩,⟨(R Z791 u96 96),(R (R Z1825 u44 44) u52 52),Z2823,Z3823⟩,⟨(R u81 Z1048 81),Z2048,(R (R Z3102 u122 122) u123 123),Z3983⟩⟩,⟨⟨⟨Z421,Z4087,Z421,Z421⟩,Z1409,Z2399,Z3432⟩,⟨Z622,(R u32 Z1589 32),Z2690,Z3651⟩,⟨Z882,Z1850,Z2847,Z3866⟩,⟨(R u70 Z1099 70),(R Z2167 u122 122),Z3211,Z4003⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4029,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1158,(R Z2222 u123 123),(R u126 Z3301 126)⟩,⟨⟨Z478,(R Z4124 u48 48),Z478,Z478⟩,(R Z1477 u125 125),Z2430,Z3508⟩,⟨(R u7 Z688 7),(R (R (R Z1744 u66 66) u97 97) u114 114),(R Z2750 u125 125),Z3721⟩,⟨Z951,Z1926,Z2889,Z3919⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4052,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1269,Z2265,Z3337⟩,⟨⟨(R (R Z526 u67 67) u73 73),(R Z4146 u48 48),(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,(R u126 Z1517 126),(R u121 (R u81 Z2532 81) 121),Z3570⟩,⟨(R u71 Z730 71),Z1780,Z2806,Z3783⟩,⟨Z1002,(R u71 Z1994 71),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3959⟩⟩,⟨⟨⟨Z315,Z4072,Z315,Z315⟩,(R (R (R Z1346 u25 25) u28 28) u59 59),(R (R Z2325 u110 110) u125 125),Z3388⟩,⟨Z575,Z1571,Z2630,Z3617⟩,⟨(R u81 (R u65 Z830 65) 81),Z1831,Z2834,Z3828⟩,⟨(R u6 Z1063 6),Z2061,(R u61 (R u57 Z3118 57) 61),Z3987⟩⟩,⟨⟨⟨Z431,Z4104,Z431,Z431⟩,Z1416,Z2409,Z3437⟩,⟨Z633,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2694 u114 114),Z3658⟩,⟨Z905,(R Z1878 u5 5),Z2854,Z3875⟩,⟨Z1110,Z2188,(R (R Z3236 u59 59) u64 64),Z4007⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
