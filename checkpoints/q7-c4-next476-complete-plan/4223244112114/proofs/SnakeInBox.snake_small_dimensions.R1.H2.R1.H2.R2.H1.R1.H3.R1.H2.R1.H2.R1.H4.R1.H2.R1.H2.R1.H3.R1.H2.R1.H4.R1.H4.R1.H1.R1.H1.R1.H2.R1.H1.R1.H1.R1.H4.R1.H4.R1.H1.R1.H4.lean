import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s2448969 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139650191573046) (lf 286725) (lf 286725)) (lf 22542605918217) (lf 1646665) (lf 679987)) (node (lf 1695879) (lf 16040452263) (lf 16040845519) (lf 3195157)) (node (lf 18143619768341) (lf 31339638497305) (lf 423388948615282762) (lf 10200743941)) (node (lf 14966579355) (lf 139100905971869) (lf 557092) (lf 12215001142))) (node (node (node (lf 873787397950718084) (lf 16913006716) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994520702001000833058) (lf 8560262142083443753096) (lf 2089087)) (node (lf 3422724115) (lf 3959873587) (lf 5704933395) (lf 3227943)) (node (lf 7969822190145161576584) (lf 101716973658265) (lf 68725718605901) (lf 14630469637)) (node (lf 8264866511433774596240) (lf 140200686117047) (lf 60480320782378) (lf 16644186232))) (node (node (node (lf 1237127) (lf 128657491050586) (lf 1237127) (lf 1237127)) (lf 3020251173) (lf 1679437) (lf 16980582593)) (node (lf 46731190542357) (lf 270246767524986900) (lf 119311307415701) (lf 3277119)) (node (lf 1286173) (lf 270248416591036442) (lf 6510338079) (lf 10201653272)) (node (lf 29139809902627) (lf 5570601027) (lf 13429788191944845393964) (lf 139648178307096))) (node (node (lf 1679505) (lf 1433647) (lf 1695823) (lf 3178761)) (node (lf 1237015) (lf 30239992635415) (lf 136904298930389) (lf 3195245)) (node (lf 1302559) (lf 68723570810925) (lf 1144037465621479582) (lf 15033491552)) (node (lf 1368103) (lf 117111747322053) (lf 13503584176538449985582) (lf 116560312827956)))) (node (node (node (node (lf 548883) (lf 119859250413626) (lf 548883) (lf 548883)) (lf 252227970163572744) (lf 40136872591368) (lf 2089143)) (node (lf 927837191354318982) (lf 11879702701) (lf 53331750395977) (lf 3227927)) (node (lf 252219172996694036) (lf 11511025036863824265240) (lf 423388398255423514) (lf 12080021509)) (node (lf 8191210140627843104918) (lf 69823216705591) (lf 901158) (lf 1573009))) (node (node (node (lf 303109) (lf 123158724870216) (lf 303109) (lf 303109)) (lf 129204361732267) (lf 12175328513094859710530) (lf 8523595838)) (node (lf 5570224147) (lf 3959840787) (lf 6107586627) (lf 3244331)) (node (lf 10404368998033204142098) (lf 9150449853405433594024) (lf 53332555767837) (lf 15704342533)) (node (lf 1335331) (lf 140200551866543) (lf 130857723322538) (lf 17046839422))) (node (node (node (lf 79790579942186610048679940) (lf 128657893703776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315234853) (lf 5436448837) (lf 2040001)) (node (lf 83418980732527781374738436) (lf 103916265447573) (lf 118761551593620) (lf 3227973)) (node (lf 4093911069) (lf 105015911211163) (lf 6376087583) (lf 12080701492)) (node (lf 3020234789) (lf 13624713411) (lf 139104127639757) (lf 12886278184))) (node (node (lf 918828892453732484) (lf 3154468903) (lf 7449731147) (lf 3195149)) (node (lf 2080579607) (lf 279253966913847318) (lf 136903762026649) (lf 3162479)) (node (lf 2080595991) (lf 106115557187757) (lf 53332690051105) (lf 16644104312)) (node (lf 3691323431) (lf 1630279) (lf 17114718415) (lf 136351522422836)))) (node (node (node (node (lf 1335429) (lf 138550948364346) (lf 1335429) (lf 1335429)) (lf 128105521160359) (lf 128107668906181) (lf 16712016089)) (node (lf 401425) (lf 11879686313) (lf 14027448521) (lf 3277083)) (node (lf 88520954929301) (lf 136901614297269) (lf 122060489179290) (lf 12482723845)) (node (lf 10625473221738958618640) (lf 69823216672799) (lf 15638012073) (lf 14228267092))) (node (node (node (lf 1351813) (lf 139651399532616) (lf 1351813) (lf 1351813)) (lf 102816082649251) (lf 120410282221763) (lf 17114718399)) (node (lf 10403094675) (lf 31339638579221) (lf 51132995624981) (lf 3162419)) (node (lf 120407060603027) (lf 34638710399019) (lf 68725718556701) (lf 16912449541)) (node (lf 2886000675) (lf 9371806279240076607646) (lf 1941613) (lf 102264782405656))) (node (node (node (lf 6198790635083801870468) (lf 136355146301546) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12684992683) (lf 7315497029) (lf 3187075)) (node (lf 117108525670547) (lf 103366442524820) (lf 6376022039) (lf 3342667)) (node (lf 6241624093) (lf 103366643761306) (lf 8523603999) (lf 1572871)) (node (lf 95119098552483) (lf 5704818755) (lf 1135037413930401964) (lf 128654135607336))) (node (node (lf 647199) (lf 7449468967) (lf 14027448523) (lf 3326221)) (node (lf 84022336846697872777953286) (lf 855785096552431766) (lf 136903761928345) (lf 3187075)) (node (lf 6375596055) (lf 103916399665309) (lf 53332622835744) (lf 17046757502)) (node (lf 96218610196643) (lf 5302198343) (lf 16040927409) (lf 12886392886)))) (node (node (node (node (lf 1597575) (lf 14631305306) (lf 1597575) (lf 1597575)) (lf 8560118005452542083208) (lf 7969930299079227113608) (lf 8389492796)) (node (lf 1450129) (lf 3691421747) (lf 8265082710607389065360) (lf 3293473)) (node (lf 119307280490633) (lf 101717107875993) (lf 53332555817037) (lf 13422362629)) (node (lf 106113677893785) (lf 106115691405471) (lf 61030211084331) (lf 15033573472))) (node (node (node (lf 188423) (lf 136353669906516) (lf 188423) (lf 188423)) (lf 837765199746654370) (lf 129206509461699) (lf 2089185)) (node (lf 29138736029715) (lf 33538930286629) (lf 50583239802900) (lf 3309881)) (node (lf 120409073901723) (lf 34638576115739) (lf 6510338139) (lf 139271)) (node (lf 11476967587) (lf 7121298999747529801888) (lf 68726792478797) (lf 123155503644696))) (node (node (node (lf 630829) (lf 139654620758136) (lf 630829) (lf 630829)) (lf 12684992677) (lf 15906480331) (lf 3252619)) (node (lf 117110136316053) (lf 1499191) (lf 5503500310) (lf 3277149)) (node (lf 10805813397) (lf 33539064504349) (lf 140202699612367) (lf 14227767303)) (node (lf 774711505958748292) (lf 97926090784102505085681668) (lf 69826438324303) (lf 100067638165556))) (node (node (lf 1433745) (lf 11745452199) (lf 14966972619) (lf 3260687)) (node (lf 711652314142883974) (lf 66524279136309) (lf 1117015867454455960) (lf 139269)) (node (lf 12819112095) (lf 106115557138605) (lf 1013431976446263456) (lf 11275477032)) (node (lf 783718705347707014) (lf 113812943986883) (lf 1908945) (lf 123157516910646))))) (node (node (node (node (node (lf 155655) (lf 12886425658) (lf 155655) (lf 155655)) (lf 252227970163589156) (lf 44535120453641) (lf 671794)) (node (lf 1433759) (lf 16040583343) (lf 8781650092566125297862) (lf 3227925)) (node (lf 31337759301653) (lf 66524279119913) (lf 423388948615282714) (lf 10201636888)) (node (lf 12819095703) (lf 7084401006900703232156) (lf 7248314404) (lf 12482723857))) (node (node (node (lf 1089541) (lf 17047224446) (lf 1089541) (lf 1089541)) (lf 10994736874783114616866) (lf 1663051) (lf 69826438225983)) (node (lf 5570207763) (lf 3691405347) (lf 745555) (lf 3309863)) (node (lf 7969822190145161560200) (lf 136901614280873) (lf 68725718605853) (lf 14630821978)) (node (lf 8265006124671624773776) (lf 105015911309487) (lf 130307900137643) (lf 16912449553))) (node (node (node (lf 1368199) (lf 136354072559706) (lf 1368199) (lf 1368199)) (lf 7315234859) (lf 5167996997) (lf 2072801)) (node (lf 46732801155093) (lf 252230719546621972) (lf 14497259716) (lf 3309887)) (node (lf 4093878299) (lf 279255615845777434) (lf 69825498701903) (lf 11274616839)) (node (lf 2751766563) (lf 5033746499) (lf 16980484331) (lf 98967321215016))) (node (node (lf 1417373) (lf 3288719399) (lf 5436465223) (lf 3211529)) (node (lf 30238247673875) (lf 279253966913945638) (lf 123709622493337) (lf 3244397)) (node (lf 2214846487) (lf 68723570810909) (lf 1144037465621381278) (lf 15704342535)) (node (lf 30239321546787) (lf 918844288368394372) (lf 17114718443) (lf 119858847760436)))) (node (node (node (node (lf 548899) (lf 123157785346106) (lf 548899) (lf 548899)) (lf 97318121824421) (lf 43985364631560) (lf 17047683254)) (node (lf 1187857) (lf 106114751783081) (lf 12396576851988690042896) (lf 3277079)) (node (lf 252215324504653832) (lf 106115288719541) (lf 122610245001371) (lf 12080685108)) (node (lf 1318945) (lf 69823216705583) (lf 573478) (lf 13422362641))) (node (node (node (lf 565253) (lf 128656283091016) (lf 565253) (lf 565253)) (lf 102815948431523) (lf 12175328519692063703115) (lf 2089183)) (node (lf 3422773267) (lf 92484965266054652776169490) (lf 6107586579) (lf 3309867)) (node (lf 102815008792731) (lf 9150449853405433495704) (lf 68725987057741) (lf 15704563818)) (node (lf 2617548835) (lf 140200551866527) (lf 1071986469458493610) (lf 92369177608216))) (node (node (node (lf 79791760533807327459983364) (lf 136354475212896) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315365933) (lf 6241787981) (lf 1843393)) (node (lf 99516071190675) (lf 103915996881045) (lf 14295793812) (lf 3342661)) (node (lf 6241394717) (lf 104466222637226) (lf 69825364451407) (lf 12214919222)) (node (lf 3557105701) (lf 111063963566275) (lf 139104127639725) (lf 116559507521576))) (node (node (lf 647185) (lf 4228243499) (lf 6375989319) (lf 3244301)) (node (lf 3691192343) (lf 12819308727) (lf 136904298930377) (lf 3285391)) (node (lf 4228112411) (lf 106115557187741) (lf 53332622934096) (lf 16912449543)) (node (lf 3691307043) (lf 4899528771) (lf 17114718383) (lf 138550545711156)))) (node (node (node (node (lf 1597573) (lf 139650460008506) (lf 1597573) (lf 1597573)) (lf 6789194545579406164104) (lf 119310502109321) (lf 2072701)) (node (lf 663569) (lf 12953460909) (lf 14027432137) (lf 3178785)) (node (lf 119307280507029) (lf 106115288719529) (lf 14698496154) (lf 12483338298)) (node (lf 123705863954589) (lf 11732412989545260630046) (lf 136355079848104) (lf 14630469649))) (node (node (node (lf 1613957) (lf 119860995244116) (lf 1613957) (lf 1613957)) (lf 129204361715875) (lf 129206375243971) (lf 17114587327)) (node (lf 10403111059) (lf 33538661834789) (lf 46734814781461) (lf 3195187)) (node (lf 120409073885339) (lf 33539064487979) (lf 105180088500219139439820828) (lf 16912523388)) (node (lf 3422904355) (lf 12953575613) (lf 8389501035) (lf 12886147096))) (node (node (node (lf 7379382255801213173892) (lf 138554169589866) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906218155) (lf 7315628109) (lf 3195139)) (node (lf 117110136283283) (lf 101167217803412) (lf 5570617367) (lf 3178833)) (node (lf 10805813403) (lf 104466155389082) (lf 123710025195727) (lf 1572999)) (node (lf 99517145063587) (lf 5167980613) (lf 1957999) (lf 136350717116456))) (node (node (lf 647215) (lf 7449600047) (lf 14027448519) (lf 3162383)) (node (lf 87421443301523) (lf 1515577) (lf 1117015867454554312) (lf 3219847)) (node (lf 6375858207) (lf 139100906021045) (lf 53332488618016) (lf 10200743953)) (node (lf 100616656707747) (lf 598087) (lf 1941737) (lf 109963377180726)))) (node (node (node (node (lf 1335443) (lf 15033958496) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 8560226109437932765320) (lf 8389361724)) (node (lf 1712273) (lf 3959857203) (lf 696403) (lf 3178789)) (node (lf 119309428007061) (lf 106115288703145) (lf 68725987057755) (lf 13422862408)) (node (lf 123705863938201) (lf 140200686117051) (lf 60480388161610) (lf 15704342545))) (node (node (node (lf 319495) (lf 138552693194836) (lf 319495) (lf 319495)) (lf 1053937981860438178) (lf 129207314800843) (lf 2089153)) (node (lf 46730922074131) (lf 33538930286613) (lf 46734747664404) (lf 3178813)) (node (lf 120409073868947) (lf 279256166205636650) (lf 69825498701915) (lf 1187847)) (node (lf 11476983971) (lf 1597507) (lf 68726792478765) (lf 128653061865496))) (node (node (node (lf 9887797121271134814212) (lf 139654889193596) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906218149) (lf 14027432133) (lf 3260675)) (node (lf 117110136348821) (lf 34638441930791) (lf 6308806678) (lf 3342685)) (node (lf 12684894365) (lf 68723570860085) (lf 140202699612319) (lf 14228185172)) (node (lf 810740302977712260) (lf 112713432342723) (lf 69826438324271) (lf 102266661453876))) (node (node (lf 1695889) (lf 12819226795) (lf 16040714443) (lf 3293455)) (node (lf 819742003801809030) (lf 31339772715033) (lf 1794139) (lf 1187845)) (node (lf 14966595743) (lf 106115557138589) (lf 7315431461) (lf 12080021521)) (node (lf 819750800968704134) (lf 109964519030918) (lf 1908913) (lf 128655075131446))))) (node (node (node (node (node (lf 286727) (lf 109963645616186) (lf 286727) (lf 286727)) (lf 252224121671548936) (lf 44535120437257) (lf 2089209)) (node (lf 1695903) (lf 8781505959783715651750) (lf 1712209) (lf 3277077)) (node (lf 31337759301641) (lf 66524279119897) (lf 423388948615217178) (lf 11274616837)) (node (lf 14966579351) (lf 9298023808193998979228) (lf 7449665575) (lf 12483436602))) (node (node (node (lf 73733) (lf 116561655005256) (lf 73733) (lf 73733)) (lf 10994736881380318609451) (lf 58829979623499) (lf 8523726942)) (node (lf 1812127763) (lf 3691405331) (lf 680003) (lf 3162411)) (node (lf 1269787) (lf 106115288604825) (lf 53332555767885) (lf 15033171973)) (node (lf 8265006124671624741008) (lf 105015911309471) (lf 131407411765419) (lf 16912621692))) (node (node (node (lf 1630343) (lf 138553095848026) (lf 1630343) (lf 1630343)) (lf 7315267629) (lf 6241755211) (lf 2072769)) (node (lf 46732801187861) (lf 270245118056103956) (lf 118761551593620) (lf 3350935)) (node (lf 6241361947) (lf 105016045559963) (lf 69825498701855) (lf 11275395112)) (node (lf 3557072931) (lf 369335856072785987) (lf 15906726093) (lf 100066832859176))) (node (node (lf 1679517) (lf 4228259887) (lf 6376005711) (lf 3227913)) (node (lf 1677910035) (lf 279253966913945622) (lf 136903762026697) (lf 3309933)) (node (lf 4228128799) (lf 11658617006051033448476) (lf 1843297) (lf 15704580202)) (node (lf 2751782947) (lf 954873085387358340) (lf 16040943823) (lf 123157382692916)))) (node (node (node (node (lf 9518817198302440767492) (lf 128655343566906) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104447402149) (lf 43985364615176) (lf 2039929)) (node (lf 139273) (lf 11879702697) (lf 12396644407632502292496) (lf 3162395)) (node (lf 252219172996694024) (lf 101717107974313) (lf 14899962058) (lf 12214255621)) (node (lf 53328528793625) (lf 69823216705567) (lf 7382548518) (lf 13422960712))) (node (node (node (lf 1122437) (lf 136352864600136) (lf 1122437) (lf 1122437)) (lf 129204227498147) (lf 120410416455883) (lf 2089151)) (node (lf 5570256915) (lf 1482805) (lf 1744981) (lf 3211569)) (node (lf 120407194837147) (lf 1531963) (lf 68725987057693) (lf 16643981317)) (node (lf 2885984291) (lf 9371810785588751483038) (lf 129758144315562) (lf 98966247473176))) (node (node (node (lf 79791760605864921497911300) (lf 138553498501216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879686315) (lf 7315529805) (lf 1144052860462039232)) (node (lf 117108257235091) (lf 846777897163456660) (lf 118761551593620) (lf 3162443)) (node (lf 4093878293) (lf 104466222637210) (lf 69825364451359) (lf 12482723847)) (node (lf 3557138469) (lf 1613893) (lf 16980484301) (lf 119858042454056))) (node (node (lf 253959) (lf 7449468971) (lf 7449731143) (lf 3260685)) (node (lf 3691175955) (lf 105015642742935) (lf 123709622395033) (lf 3309935)) (node (lf 6375596059) (lf 139101174472891) (lf 53332622934048) (lf 16912539772)) (node (lf 3691372583) (lf 4899528771) (lf 140203773485231) (lf 139650057355316)))) (node (node (node (node (lf 1204359) (lf 13423345736) (lf 1204359) (lf 1204359)) (lf 8560118009301034123428) (lf 128106595131529) (lf 68726792364093)) (node (lf 1187977) (lf 12953460905) (lf 15101206733) (lf 3211553)) (node (lf 88520954912905) (lf 106115288719513) (lf 122060489179290) (lf 1572869)) (node (lf 106113677910169) (lf 106115691405495) (lf 1925227) (lf 14630920282))) (node (node (node (lf 1105927) (lf 123159530176596) (lf 1105927) (lf 1105927)) (lf 129205167055019) (lf 129207314784459) (lf 140203773386943)) (node (lf 84672462880915) (lf 33538661834773) (lf 51132995510293) (lf 3211577)) (node (lf 102815008776339) (lf 33539064487963) (lf 105181121517887267174711324) (lf 17046683653)) (node (lf 225203073663139875) (lf 12953575609) (lf 7315742797) (lf 116558433779736))) (node (node (node (lf 368657) (lf 139653681234026) (lf 368657) (lf 368657)) (lf 11879686309) (lf 14027432139) (lf 3219847)) (node (lf 99516339658901) (lf 103366241058964) (lf 6308905030) (lf 3211601)) (node (lf 10537361557) (lf 1548349) (lf 140202833862875) (lf 13422362631)) (node (lf 99517413499043) (lf 5704851525) (lf 8523735147) (lf 138549740404776))) (node (node (lf 9961593105864873607174) (lf 11879702699) (lf 14966989007) (lf 3211535)) (node (lf 100615582834835) (lf 31339772813353) (lf 1117015867454554264) (lf 1105925)) (node (lf 10805829787) (lf 139100906021037) (lf 15101321433) (lf 10201735192)) (node (lf 100617059377319) (lf 581699) (lf 15906709681) (lf 116560447045686)))) (node (node (node (node (lf 1597587) (lf 15705047146) (lf 1597587) (lf 1597587)) (lf 8560118009301034107016) (lf 8560262138234951729288) (lf 68726725247036)) (node (lf 1204243) (lf 3557187619) (lf 6107603027) (lf 3227941)) (node (lf 6789122479188201341064) (lf 106115288703129) (lf 68725718605909) (lf 14227767301)) (node (lf 123708011454617) (lf 106115691372719) (lf 60480388161578) (lf 15704662122))) (node (node (node (lf 581639) (lf 139652204838996) (lf 581639) (lf 581639)) (lf 1053944578930204834) (lf 129207314768067) (lf 17114603713)) (node (lf 46732801122323) (lf 33538661720085) (lf 414377900465750036) (lf 3277117)) (node (lf 837756402579759250) (lf 279256166205636634) (lf 6510338127) (lf 1105937)) (node (lf 93469629776035) (lf 4765294659) (lf 8389501005) (lf 136349643374616))) (node (node (lf 1286289) (lf 15906349229) (lf 15906480325) (lf 3293443)) (node (lf 6641530511650192507012) (lf 34638307680295) (lf 51682550005782) (lf 3318163)) (node (lf 12684861589) (lf 68723570860077) (lf 1144037465621479630) (lf 14630838362)) (node (lf 810742502000967812) (lf 117111478853827) (lf 8523735119) (lf 12886376500))) (node (node (lf 1302663) (lf 16040452267) (lf 14966972615) (lf 3326223)) (node (lf 819742003734659206) (lf 66524279136297) (lf 52233044189211) (lf 1089553)) (node (lf 10671579287) (lf 139101174472885) (lf 884804) (lf 12080783412)) (node (lf 819750800901554310) (lf 113263121064070) (lf 1712305) (lf 136351656640566))))) (node (node (node (node (node (lf 286739) (lf 116560715481146) (lf 286739) (lf 286739)) (lf 252227970163589128) (lf 43985364631620) (lf 2039991)) (node (lf 1695919) (lf 1369121227842879504) (lf 53331750412361) (lf 3162391)) (node (lf 18143619751945) (lf 66524279021593) (lf 414381199000682522) (lf 11275378728)) (node (lf 14966841503) (lf 1564735) (lf 901190) (lf 1572881))) (node (node (node (lf 172037) (lf 119860189937736) (lf 172037) (lf 172037)) (lf 102816082665643) (lf 12175256455500821782594) (lf 8523726910)) (node (lf 3422740499) (lf 3959840803) (lf 679955) (lf 3195179)) (node (lf 10404224882845128286226) (lf 136901614182553) (lf 68725987057749) (lf 15033475168)) (node (lf 8265006124671490523280) (lf 140200551866551) (lf 130857723322570) (lf 17046683665))) (node (node (node (lf 40134926082057) (lf 139652607492186) (lf 40134926082057) (lf 40134926082057)) (lf 4094009381) (lf 7315497035) (lf 2040033)) (node (lf 83417800140907063963435012) (lf 270246767524872212) (lf 14497259668) (lf 3178821)) (node (lf 2214830101) (lf 103916399583387) (lf 8523604059) (lf 12080021511)) (node (lf 29140078370853) (lf 13356277955) (lf 15906726061) (lf 102265856147496))) (node (node (lf 1679533) (lf 7449485359) (lf 7449747535) (lf 3178765)) (node (lf 30238650343447) (lf 252231819058266134) (lf 119311307448473) (lf 3342701)) (node (lf 6375612447) (lf 106115557187765) (lf 53332690051153) (lf 16643981319)) (node (lf 3154452519) (lf 954875284410613892) (lf 16040943791) (lf 128654940913716)))) (node (node (node (node (lf 1204357) (lf 136351925076026) (lf 1204357) (lf 1204357)) (lf 101716168335497) (lf 119311039013061) (lf 2040041)) (node (lf 270353) (lf 106114751766697) (lf 114912858317001) (lf 3195163)) (node (lf 252219172996677640) (lf 101717107974297) (lf 14899962010) (lf 12214902838)) (node (lf 53328528777241) (lf 69823216672815) (lf 16712016073) (lf 14227767313))) (node (node (node (lf 1220741) (lf 138551887888456) (lf 1220741) (lf 1220741)) (lf 129205167038635) (lf 129206509478091) (lf 17114587327)) (node (lf 10134659219) (lf 31339638579237) (lf 51132995625029) (lf 3309873)) (node (lf 102814874558611) (lf 34638710399027) (lf 68725718556749) (lf 16644087928)) (node (lf 3422855203) (lf 9371810785588483047582) (lf 130857655943338) (lf 100065759117336))) (node (node (node (lf 110512261243017) (lf 139653010145376) (lf 110512261243017) (lf 110512261243017)) (lf 11611234469) (lf 6241755205) (lf 3162371)) (node (lf 99516339626131) (lf 103366442524836) (lf 6376022087) (lf 3195211)) (node (lf 6241361941) (lf 855787295844155546) (lf 8523604047) (lf 12483354682)) (node (lf 88253503491431971867082756) (lf 4899512387) (lf 16980484269) (lf 123156577386536))) (node (node (lf 385055) (lf 4228243495) (lf 7449862223) (lf 3293453)) (node (lf 3691241495) (lf 12282290327) (lf 136904298930329) (lf 3252619)) (node (lf 4228112407) (lf 103916399665325) (lf 436900847076114464) (lf 17046683655)) (node (lf 88858040197222780681601030) (lf 5302198343) (lf 1958121) (lf 102266795671606)))) (node (node (node (node (lf 1335431) (lf 14228652116) (lf 1335431) (lf 1335431)) (lf 8560081976655523119240) (lf 8560262142083443769540) (lf 8389492828)) (node (lf 1319057) (lf 7084346957107568115856) (lf 15101206729) (lf 3277089)) (node (lf 119307817394325) (lf 136902151184567) (lf 53332555817045) (lf 1572997)) (node (lf 123705863954585) (lf 106115691405487) (lf 61030211084363) (lf 15033171985))) (node (node (node (lf 73735) (lf 128657088397396) (lf 73735) (lf 73735)) (lf 129205167022243) (lf 120410416439491) (lf 2089213)) (node (lf 1220629) (lf 29140480991253) (lf 50583239802948) (lf 3277113)) (node (lf 120407194820755) (lf 34638576115755) (lf 1826911) (lf 17046741118)) (node (lf 11208532131) (lf 12953559201) (lf 7315742765) (lf 119856968712216))) (node (node (node (lf 630813) (lf 138555109113976) (lf 630813) (lf 630813)) (lf 12685025453) (lf 13758980293) (lf 3227907)) (node (lf 117108525703317) (lf 846777897163456660) (lf 6308904982) (lf 3342673)) (node (lf 12684861595) (lf 33539064504365) (lf 123710025195679) (lf 13422878792)) (node (lf 99517413531813) (lf 5704884293) (lf 7449960495) (lf 139649252048936))) (node (node (lf 1302673) (lf 11879702695) (lf 13893198023) (lf 3244303)) (node (lf 100615985504407) (lf 31339772813337) (lf 1117012018828214424) (lf 1089543)) (node (lf 10805829783) (lf 139100906021021) (lf 15101272225) (lf 11274616849)) (node (lf 100617059360931) (lf 647239) (lf 1941681) (lf 119858981978166)))) (node (node (node (node (lf 1597603) (lf 16644571256) (lf 1597603) (lf 1597603)) (lf 1400875) (lf 8560262142083443769480) (lf 16980476092)) (node (lf 1543675923) (lf 3557187603) (lf 5704933443) (lf 3309861)) (node (lf 7969822186296669536392) (lf 136902151184565) (lf 51133398294557) (lf 14228168788)) (node (lf 7084274890716363292816) (lf 106115691372703) (lf 59380809154602) (lf 16643981329))) (node (node (node (lf 1122439) (lf 123159932829786) (lf 1122439) (lf 1122439)) (lf 1417261) (lf 1053955576194228418) (lf 2072825)) (node (lf 29139004497941) (lf 270246767524986916) (lf 50583239688212) (lf 3162431)) (node (lf 981871590655615122) (lf 279256166205571098) (lf 8523620447) (lf 1187975)) (node (lf 1351717) (lf 5033730115) (lf 8389500973) (lf 138548666662936))) (node (node (lf 1417361) (lf 8707709976289488486564) (lf 1062963875027697860) (lf 3350935)) (node (lf 7822122132367603810436) (lf 34638307680279) (lf 123709622493385) (lf 3178861)) (node (lf 846764701413228692) (lf 68723570860061) (lf 1008928926708908190) (lf 15033171975)) (node (lf 810742502202318980) (lf 117111747289283) (lf 8523735087) (lf 109963242962996))) (node (node (lf 1433735) (lf 12819226791) (lf 16040714439) (lf 3178773)) (node (lf 1253401) (lf 66524279136281) (lf 51133398278171) (lf 1187973)) (node (lf 12819095707) (lf 139100905971885) (lf 884772) (lf 12214255633)) (node (lf 1384489) (lf 113263053914246) (lf 1071986469257216176) (lf 138550679928886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x55409e807700d1 0x1f7242ec02f0162 0x132242fc7f105f2 0xc64090486181b2) (w 0x21961e485a690c7 0x19d2433c67500e9 0x3403a86530de6 0x21ae0f581ed10d3)) (q (w 0x189a436c3d51051 0xd9c1a6486f8712 0x21ce2ac850c90e3 0x172403448758876) (w 0x1bc436945c98b96 0x6fc2bf45cb8ce6 0x193c378866690ef 0x21ee006887980b6))) (q (q (w 0x10f42d6487d818a 0x2206327800c90ff 0x220e02d86550cd1 0x116403448858cea) (w 0x221e2d485af04ba 0x21e600681cd10f1 0xb8a436c86d1069 0x3ac172488983d2)) (q (w 0x223609d850e9117 0x223e1a681870a1d 0x21aa448c0b70971 0x222449c0ef01da) (w 0x16cc2cd48958506 0x2dc0df82d4912f 0x16ba44cc4bb0b02 0x11fc44a489b846e)))) (q (q (q (w 0x22761bc8068912b 0xafa44fc3d50b01 0x12ea450c29b06b6 0x11bc2c348a3893a) (w 0xb0a452c3f709aa 0xa6c453c029004e 0x22ae37786a09153 0x22b601580290b01)) (q (w 0x186a457c3f10b0d 0xa5410d48b18a36 0x22d629d86289167 0x18a245bc39b10e1) (w 0x9c45148b98a6e 0xf7c26148a38056 0x9c24d84ba9177 0x11b431248bd8056))) (q (q (w 0x14fc31448bf89aa 0x1a3e379868e9183 0x230e03a81290cea 0x2316314846f0c4d) (w 0x1a32463c187075d 0xf84261468d8de2 0x173e2e780689193 0x1892465c5370c49)) (q (w 0x150c2b888cd88ce 0x234613f8088919f 0x162a469c8bd0e39 0x17342e748d587e6) (w 0x173e2ee86248b9b 0x12ea46bc13b06a5 0xd6c19e48d98c02 0x23761c388c091b7))))) (q (q (q (q (w 0x197e03a865f0cf9 0x19f618d82950771 0x233246fc367059d 0xfcc2c348cd88ca) (w 0x19e437586c091c3 0x1ca2360c0750726 0xe2446048e38b66 0x239e023810e91cb)) (q (w 0x23a61e4845707cd 0x15f2366c6f10d99 0x30c16048eb87aa 0x23be2d9861691db) (w 0x2202478c3f309a9 0x149c30b48818ca2 0x23d6333805a91e7 0x162247bc34b0f09))) (q (q (w 0x78446a48f983c2 0x2fc16048fb8426 0x164446a878c91fb 0x254109821d03c2) (w 0xc6c3c448ff8132 0x18ec3c4490191fe 0x167422384269207 0x88425589058b42)) (q (w 0x7bc14f83890c06 0x1a9c36786a1001a 0x19dc32a86590ca6 0x9bc0b980750cea) (w 0xfb41f886250c4e 0x78410b85910f1a 0x25404585890b0e 0x7fc39d86fb0132)))) (q (q (q (w 0x73448187a90baa 0x1e74480877d038a 0x3ac1734655837e 0x1a8607584d88cb3) (w 0x194a442c88500e9 0x3ac08646538de6 0x181c3c0490185f6 0x16c0c787751202)) (q (w 0x3432786510cce 0x1cec37d808b094e 0x13a43ba84e10f32 0x18641aa82ce9203) (w 0x242618f8788920f 0x1e14485c2a10c05 0xb3c3d2890d86e6 0x181c3c08909120e))) (q (q (w 0x70c0e481bf1202 0xf4c2bd81cb0efa 0x13a43ba8047079e 0x19543bc83d50f22) (w 0x2ec060887a9203 0x241e39d86fb0116 0xc443c082a50c05 0x3404e80df05a6)) (q (w 0x16c33386510c9e 0x126c48384b90a52 0x1e643ba83d707a2 0x139427584f10f22) (w 0x17437f89010f1a 0x6fc39d86fb0116 0x72c3be81c30392 0x1862188c6550ef2)))))) (q (q (q (q (q (w 0x24063d284eb8b66 0x126c25d80b705a5 0x16cc31f87a49213 0x241a487c79d0afa) (w 0xc444874911893e 0x12dc2da89108623 0x15f2487c57d097e 0x1e22488c5b507ae)) (q (w 0x128443d491386fa 0x16c430f4915893e 0x24661e684ca922f 0xc3c16a890d0f01) (w 0xaa4301490d8236 0xf441b9800d0f0a 0x193c4868909059e 0x1e9402d86670ca2))) (q (q (w 0x1bec04585270a52 0x1e92484c49b0e76 0xb5448683550c3a 0x12e42bd80b705a6) (w 0x159427a8909096e 0x13d63c8849b037e 0x37c16a835509d5 0x1944327800d013a)) (q (w 0x12e4298805b0cce 0x1e342768775120e 0x16cc2be88eb07a2 0x1bec045805d0dfe) (w 0x1e44488849b0e76 0x244c3d2461d8f32 0x244427a89098c3a 0x72c3be83110f22)))) (q (q (q (w 0x19543bc81c90386 0x241a48dc79d037e 0x244448784b907a2 0x147c2898794920f) (w 0x193c328866700b6 0x274058800d087e 0x226406f83d1003a 0x1dd4483891b05aa)) (q (w 0x1bfc30e87a5121a 0x22c03d806100ba 0x126c0df873b0df6 0xc443c8891109ea) (w 0x7240e181cb0efa 0x18763ce86550ef2 0x13d430e8909059d 0x6fc3ce87911222))) (q (q (w 0x72c3be81c30392 0xc4618886550ef2 0x1df448989010f39 0xd5432a87790396) (w 0x72c3be81bf059e 0x1ea227ac6550ef2 0x180426b853f0c76 0x1e24185878105ce)) (q (w 0x8043c684df0f32 0x806179810b008e 0x102230ec4a51101 0xf4c2be464f87d6) (w 0x1e0418587888ca3 0x1df405b820101d6 0x1de427a83110396 0x1df40df82d50caa))))) (q (q (q (q (w 0x80632a87790396 0x1dd4333c0d905a9 0x72c3be81bf0402 0x80632a87790622) (w 0x1e942d989190af9 0x804164878906fa 0x72c3be831109ea 0x8063ce86550ef2)) (q (w 0x1e12188c5d50b11 0x14fc31244f586da 0x22662ea85868cab 0x1e92480c49b0971) (w 0x241e2d885b30c3e 0xa84484c49b0c05 0x243e0c68570921b 0x187a489c5b30afd))) (q (q (w 0x1754312491b86aa 0x18a248fc53f123b 0x174c2c34921870e 0x249624d84b69247) (w 0x135a493c3d5096d 0x126c26b492981d6 0x24b60e582c29257 0x186a497c1cb0b01)) (q (w 0x2dc480493186aa 0x24d624d88f09267 0x162249bc2990c05 0x7a42c4493983d6) (w 0x24f62d8857c9277 0xcaa49fc1cb0afd 0x248a194c32901b2 0xa6415f492387d2)))) (q (q (q (w 0x250e1ad861a9283 0xe1c4a2c3550771 0x21c43c249478c36 0x252e49883b89293) (w 0xb924a6c0e109b5 0xf342be494f81c2 0x254e20c878c92a3 0x135a4aac1bf0b01)) (q (w 0x18a24abc4a30a72 0x14e447849598712 0xcd4301495b8946 0x257e070811c92bb) (w 0x189a33bc67700e9 0x128c30149618ba6 0xffa4b2c29912c7 0x1ec20f842107ba))) (q (q (w 0x259e04d80950e7e 0x12fa4b4c3870c4d 0x174c2d4496b87aa 0x25be0a4856c92db) (w 0x254a4b8c387129d 0x26c04a83e907e6 0x25ce0f0858a92a7 0x1a2a4bac29b057d)) (q (w 0x1d407886790dd6 0x1ba637886e88d17 0x25de01780330995 0x19ca21fc3c9087d) (w 0xa6c30146738de2 0xa6c14c87ee92f3 0x25f612b838292f7 0x132601780330991))))))) (q (q (q (q (q (q (w 0x2252468c04311a1 0x15443144895874a 0x25bc30d497f8722 0x3ac26d496f8a5a) (w 0x260e1f984da9303 0x221a4c2c3670771 0x261e1a9834b02ae 0x169c28d84351065)) (q (w 0x20ec03485c50c36 0xee4322835506d6 0x17fa4c4c7910e3e 0x186403485b10926) (w 0xd541b583691076 0x1e4438f83b90c8a 0x263625188329317 0x18624c7c4390795))) (q (q (w 0x54c1a6499186aa 0x13c0bb83b70342 0x20942c8821b1316 0x14fc31289830ba6) (w 0x1e4414a864b106a 0x3841898609107a 0x54c034498b85de 0x17fc1db85c5069a)) (q (w 0x26240c58571090a 0x20d44c3853f045e 0xa542c8864b106e 0x1c7c2c485d30baa) (w 0x784304883d0f22 0x2626189898b05e2 0x7844c488d51049 0x2626189898b05e2)))) (q (q (q (w 0x262e0ba81530341 0x18924c9c2370695 0x172c03a49958a76 0x146c30b45cb8916) (w 0x266631d860a932f 0x4724c4c9890c92 0x6e40ee499b809e 0x99413182e2933b)) (q (w 0x1b2637786c8933f 0x268602d83d90cd6 0x185a329c6530019 0xf3420349a38a56) (w 0x269e28d8832934b 0x26a62a384a309a9 0x19be02d86dd0cdd 0x186c4d5c14f0581))) (q (q (w 0xd8c16049ad86c6 0x151431449af817e 0xb8a4d9c3911363 0x16a4dac27304e2) (w 0x185c1b183610a56 0xd8c30d49b78c32 0x1d24ddc52d1373 0x53c30d46738ce6)) (q (w 0x23e62e988f8937b 0x1a24dfc22f0695 0xd324e0c5c50b8e 0x16e402d49c38302) (w 0x1bcc33489b70b76 0x26ec2ec80750cea 0x19d602781228cd3 0x20d24dbc43b0a19))))) (q (q (q (q (w 0xe6c41e864b11ba 0x19c1c249899312 0x23a601988e8938b 0x262a21fc457087d) (w 0xc40ed498b812e 0x76601881d883b7 0xf8a0eec03103b9 0xcc1f343e38066)) (q (w 0x7e602181f887cf 0x68a0fec04303f9 0xc40ef41a3812e 0x3f602080fc83bf) (w 0x3ea0fdc04303f5 0x10407c40fb8082 0x68604b81a081f3 0x69a029c03f00a5))) (q (q (w 0xfc02841a7812e 0x69604b81a480a3 0xa5a0cfc097033d 0xbc06f42978132) (w 0x37601780dc81bf 0xf9224cc09b0931 0x1141fe43e58066 0xfee02283fa87fb)) (q (w 0x26721ffc04507fd 0x9c063499d849e 0x136012804c818f 0x1232245c0930915) (w 0x94024448d8126 0x96012804a8093 0x7ba025c02b07b1 0xe407841ef8076)))) (q (q (q (w 0x73e01481ce81e3 0x642064c0270191 0x2441434191811e 0xf660228894850f) (w 0x224a435c03b10d5 0x195c00648938072 0x196e32d800c8caf 0x16a006c65d0019)) (q (w 0x19ac02d465d8cda 0x16e338805a8cd7 0x1d2336c67900e9 0x1ac415540758cf6) (w 0xaae35982aa8ce3 0x1a9233cc6f10d0d 0x1bc435f467b8de2 0x19c637886708d0f))) (q (q (w 0x1a9a340c6f30d01 0x1bcc36746a58de6 0x1ac637986e08d4f 0x1992155c6f30555) (w 0x1bbc34146658dde 0x1a2637786888d07 0x195a34ec6ef0d39 0x1bac32d46578dde)) (q (w 0x1976375865c8cb7 0x1a62336c6eb0cd9 0x1b7400646998dba 0x1d636e8074801b) (w 0x8202dc6c500b5 0x20401040418082 0x1ace37a80208103 0x8201ac0350041)))))) (q (q (q (q (q (w 0x10c010403f807e 0x11602280208087 0x8203ec07d0041 0x1cf4010407f80fe) (w 0x1b1639f80208d7f 0x82367c75d0041 0x1d1401046dd8e9e 0x1bae3a080208dc3)) (q (w 0x82377c7490041 0x1d9401046f18eae 0x1bd63b880208de7 0x8239ec7690041) (w 0x1db4010473f8ec2 0x1d163a580208e83 0x823a4c7530041 0x5404440218eb6))) (q (q (w 0x5e00b8088802b 0x13200cc0190111 0xdc024404d806e 0x9601b80248093) (w 0x12201bc08d0099 0x2340124049811a 0x1360168052804b 0x2672028c02d00a1)) (q (w 0x8c35940538062 0xd637b80348113 0x1afa01fc02d007d 0x1bfc36246b38dfa) (w 0x1b1639186ce8d7f 0x1b82367c7130db9 0x1c0c37546dd8e0e 0x1bae38586ee8dc3)))) (q (q (q (w 0x1bca377c71b0de1 0x1cdc37a46f18e56 0x1bd6397873c8de7 0x1d0237fc7270e7d) (w 0x1c3c3a247238e66 0x1cce38b87488e57 0x15fa010c71f0041 0x94c2d7473d8392)) (q (w 0x10f41e542538b4e 0xb4412c81d88e7f 0x22823a0c0d305a6 0x134c17347458396) (w 0x7a4301858b0e93 0x1d3e032813c8e97 0x1fda3a0c01b0e81 0x3e23a9c7b701d6))) (q (q (w 0x17cc2d34757830a 0x1f42b1475b8bde 0x2142ae475d8102 0xbc169455d8ac2) (w 0x20c2b145618062 0x1d962d9857c8ec3 0x1da603d80770ac5 0x21523b6c1810279)) (q (w 0x22562be87718b66 0x1fc2450c9590fe1 0x2284401499d8712 0x212428d88409143) (w 0x272623e83fe938f 0x8e207dc18501f5 0x21c23c85af04a6 0x27364e085a69397))))) (q (q (q (q (w 0x273e11b89c10b51 0x274613e82810379 0x274e18380470411 0x1eaa4eac5b30ff5) (w 0x1eba4ebc2ff05fa 0x275e4eb87c5060e 0x276606d837b05a1 0x103e20784110bfd)) (q (w 0x107a4edc237130d 0x210a23ac47508fa 0xb8a4eec84b0a36 0x14e442349df8542) (w 0x151c41f49e1909e 0x1f124f0c9e10a7e 0x1f623e2c7c305f2 0x1f163e282fd0606))) (q (q (w 0x278e3e483030fb9 0x15b446785251109 0x279e14d896293cb 0x642347c68f10cd) (w 0x258c41949e98d26 0x27b614d890893d7 0x1d2a4f7c5390fc5 0xf5c25b474b8542)) (q (w 0x1a5a4f9c52513e3 0x1fe24fac1910cba 0x27b44f549f78c0e 0x1a3c09349eb8536) (w 0x5400b86c48d1f 0x15c23cac7950032 0x19aa4fcc093011e 0x196c34249fb8d06)))) (q (q (q (w 0xe2c442465b8192 0x7a418849fd871a 0xd5c0e382be93ff 0xd5e244856a838f) (w 0x21a2500c4850ad5 0x180a501c1e703ca 0xe343144a058952 0x170402d86e6940f)) (q (w 0x219c22888829413 0x24fc2e78a0b8b02 0x12ac32b4a0d8396 0x28165028603141f) (w 0x2202508c52506ad 0x1602509c49f0942 0x285616184b38966 0xc0c0e3c29b038d))) (q (q (w 0x14a42928882942f 0x286e23c843e9433 0x230a50ec645102d 0x1b6c29a48c384da) (w 0x15b42b8844b00b6 0x25d229ac7310f46 0x72c2c146db8396 0x2886322881e943f)) (q (w 0x72c49f85df1415 0x288e2da859c9417 0x289600c80150085 0xa6c1ac80c50581) (w 0x28a611685a8944f 0x1fc2515c3d50b05 0x23342b54a2d8c0e 0x1a543398a19145f)))))))) (q (q (q (q (q (q (q (w 0x2f425c4a318d26 0x28544bc4a338942 0x221250ac29b0396 0x9c41014a3584da) (w 0x244104426784ce 0x6444f24a37811a 0xf5425d49e59462 0x28e630388009463)) (q (w 0xb0a51dc1bb0471 0x72c18080c30536 0x127c2508652947b 0x29062ea8848947f) (w 0x1f72521c53f1255 0x28ba522c7eb0c8a 0x149c4a14a2f8a86 0x29260e28a3e948f))) (q (q (w 0x22fa525c54f0b9d 0xc0c36d48bf8a9e 0x293e2df88f4949b 0x15b24fbc2f513ed) (w 0x6442b84a5182ca 0x294e34a8867119a 0x4a252ac5bf1105 0x150c5294a578d22)) (q (w 0xe340e3888310ce 0x27d42b841c78716 0x150c51788cd0a56 0x18642958a5493eb) (w 0xd6c4b78a531286 0x1d9c396838b071a 0x15c252cc53f0f3e 0x219c0c88a5b890e)))) (q (q (q (w 0xc0452c4a5d8d2a 0x27d443343018606 0x129c26b49f59106 0x9244fa4a59813e) (w 0x26ec30c89750a56 0x1c143bb835b1286 0x7141114a5f8e86 0x19ec33481290682)) (q (w 0x197447a86250d22 0x14ac12480b90a7e 0x26ec30c89750582 0xa6c1ad8a5f1286) (w 0x1c143bb838b071a 0x2a40784a5f8e86 0x11b4530c4db09aa 0x1ddc52a8a5294c7))) (q (q (w 0x26ec29f87430e0a 0xd6c4a186190a56 0xd5a529c38b071a 0x27ec06443578a56) (w 0x295600b86f493f7 0xcec31382491469 0x1864295829b12ea 0x1b7251ac35b1286)) (q (w 0x197436c4a65802e 0x59408645338a66 0xfbc205410d82de 0x1d143eb43ef890e) (w 0x5a405281288db3 0x5a628d8942814b 0x15b4339814713d1 0x18a24f4c9f9145e))))) (q (q (q (q (w 0x1f3227ec33d09fa 0x149c4d3416982d2 0x219c2de8882934f 0x6400b86ea94cf) (w 0x1262534c77d002a 0x16fc30c445588aa 0x220c536c35d14d7 0x11344424a6f90ce)) (q (w 0x185c2b58a2f06ba 0x18a41c5838d0c36 0x29bc2e787ec94e3 0xe341c58a710a56) (w 0x1f9429f862912de 0x1fb43bd87470e12 0x29ce2df873c94df 0x29d6466846d0815))) (q (q (w 0x29de1c6838b10cd 0xd7430c82430675 0x29e61818a268487 0x29ee049808f0ae5) (w 0x1dac53ec6450ea1 0x285c53c88a913ca 0x18a41c5838d0606 0x2886510885693cb)) (q (w 0x20ea4f2c9f913ca 0x14fc4f28a79943a 0x29fe32287c893cb 0x27964f28a818faa) (w 0x23f614d835911f9 0x28f65408a3d14f1 0x27920e0c1c10585 0xd644d549e5947a)))) (q (q (q (w 0x28f64f688349357 0xcec05e816d1185 0x2f614d82c1067a 0x28f20b6c6451035) (w 0xa6c4d548c393ca 0xe240f489de9357 0x2796322881493bf 0x28f62a185451415)) (q (w 0xd644d589e90581 0x18a41c5838d0536 0x55405880dc86b3 0x136c080892c93d3) (w 0xa6c505846d119e 0x22a450b838d0c4a 0x18a44fc830311fa 0x1294301492d94fa))) (q (q (w 0x29d60238a749507 0x644349867914c1 0x233e312846d119e 0x2a162b8844b0ad9) (w 0x233c33686970322 0x22a41ac89f9038e 0xc0c1c5838d12b2 0x1a5a467c62914fa)) (q (w 0x28bc34bc1910cda 0xd640e385190ada 0xc0c314838b071a 0x14fc49688ce838f) (w 0x233e0c085128a33 0x283228cc51914fd 0x1dac314838b071a 0x285c29f87310f46)))))) (q (q (q (q (q (w 0x14643ea830311fa 0x19e4531867291fb 0xd6429a81910d26 0xe343128959142e) (w 0x1e8c3b586290716 0x1f5447e81c70606 0x14643b587a30e62 0x288429f88c3095a)) (q (w 0x140c2228508838f 0x287c1aa891686b3 0x132c1e683030db6 0x14663118586888b) (w 0xe2417284d10c05 0x14d60b6884c89a3 0x19e63a281c7838e 0x23142a289bb1469))) (q (q (w 0x1ddc27d8a5f0c52 0x19e40b487430e0a 0x294c3144169838e 0x71c181853f060a) (w 0x29343e7416982d2 0x5a60e3835b02d2 0x18a233cc7450fa5 0x19e4425853f0602)) (q (w 0x5a60b481c70fa6 0x14320e3c2510b51 0x181c4ce4301919e 0x1a4e51f86028cf3) (w 0x68a461c49b09a9 0x233e08f812102b2 0x26ec30c852b149d 0x5a247ec35b1286)))) (q (q (q (w 0x129426a49178c92 0x14fc33c8628925b 0x206a33cc169122e 0x27dc3a249178c82) (w 0x5a448b884d0f9e 0x2dc22241698cf2 0xc0c14d81cb0586 0x5a43eb885910b6)) (q (w 0x19e605b84ca888b 0x24b232dca590cb5 0x285441e474587d6 0x1f5c42c8303088a) (w 0x1904411444582d2 0x11160b4885b088a 0x28e2320c35b1499 0x190442c86d905ea))) (q (q (w 0x11160b487d7088a 0x1b6628789e90995 0xf2448bc45707c5 0x28360f2858893ef) (w 0x27f250ac4451489 0x11145374a1794da 0xd5c47a4a15942a 0x1b243354a2192de)) (q (w 0x28e61af861a946b 0xc0c40f4a4f8a5a 0x297e02d86d694a7 0x8241028263050d) (w 0xf401c84d88413 0xcc266871e94c7 0x72c51b4a6f805e 0x29f62ea8626946f))))) (q (q (q (q (w 0x166619d85990c4d 0x2a1e0d682410445 0x372544c64b1041 0x12742814a8b815e) (w 0x2a3e2598602951b 0x2a4e0e58a918586 0x1e2a54ac6431511 0x2a5e049808d081a)) (q (w 0x130a54cca951429 0x192c50a4a9b879a 0x2a7452986da953b 0x173a36dca9906b6) (w 0x674091454b8a96 0x5c00c80409533 0x22764ec889c953b 0xfae25283eb09b1))) (q (q (w 0x2a7e172826f05cd 0x2a86235817310cd 0x2a82551c31d11bd 0x180a552c03d1106) (w 0xd845354aa7853a 0x21e60e2887894d7 0x1e6400b80150dfd 0x110e221804a9553)) (q (w 0x2aae13481b10441 0x2ab61a6825106a5 0x2602557c92f0fad 0xf1c1ff453d8a7a) (w 0x2ac624b841e878f 0x1a2559c1330a25 0x21a21bfc37f0702 0xb421c0c3f507ee)))) (q (q (q (w 0x7342bf4ab581b2 0x2ae623c8512956f 0x186a55dc49b1251 0xf4443d4abd8a4e) (w 0x3a45014abf87ae 0x1a6c0e74ac18b16 0xa5410e469b9426 0x2212561c02d0062)) (q (w 0x63c2b94ac582ca 0x284c3014ac78916 0x30c47a82c3038a 0xc9437586e114d6) (w 0x44011800f0636 0xbcc37e86f70026 0x126c26580209593 0x25de4bb80209597))) (q (q (w 0x4c008800f0a4e 0x2b3e11a85a8959b 0x9cc4b78ac50ad9 0x1bf437b80230c46) (w 0x2b1651786250c52 0x219c1c789b50c4d 0x1862569c88315a3 0xe444334ad586b6)) (q (w 0x5440a6890095af 0x1124225892495b3 0x26c61c689b08897 0xb4a56dc3670695) (w 0x1584385431f863e 0xb5256ec2f305f2 0xdf6017803106fa 0xc7a56fc36d0695))))))) (q (q (q (q (q (q (w 0xd9218fc02f0062 0xb9a35ec65d0d7a 0x1c4c0f480eb0542 0xc741b386dd0dc2) (w 0x2b7416982d50636 0x4c008800f0062 0x291c4bb4ae1805e 0x2b8e0098011001e)) (q (w 0x2942572c0ef09ad 0x24dc3754a518a82 0x44007801315c2 0x1bd4019802f1596) (w 0x44009870f0c0a 0xefc2134033801e 0x19ca234c4691597 0xb8c29588f504d2))) (q (q (w 0x90c19d89b3118a 0xbcc1aa861b149e 0x8c01882d305aa 0xa8437e86f7005e) (w 0x1cdc389870f0712 0x2b8c37542698066 0x44007872704d2 0x2a62134c7130026)) (q (w 0xbe4381872f09de 0xbc01682f305ee 0xbc0168a9889df 0x114c05e85329533) (w 0x256446284fd1356 0x18644a182430c4e 0xa8437e86f70046 0x8205ec35b0712)))) (q (q (q (w 0x13bc05e44c98992 0x88a05ec5650e6e 0x186419d81e30b32 0xb5418d83550dba) (w 0x44007803105a6 0xe24121802f0026 0x14bc30b44ef8542 0x1aac27744fd8b7a)) (q (w 0xb8c4da817100ea 0x189c4ac88c505ca 0xe2415086fd0dee 0x2f4385873715ba) (w 0x1cba277c70f0066 0x2f438584ef063e 0x1c4c019870f04d2 0x842708a6e817b))) (q (q (w 0x126c0098011001e 0x9a638982a10c06 0x9a439388e50e25 0x9a638780330e6e) (w 0x5c44da869310cd 0x231417282e30356 0x8c16189590c4e 0xe2415086fd0dee)) (q (w 0x1bac39b80c305fe 0x4c008800f0dea 0x44009872306fa 0x440078977001e) (w 0x138c537431f8026 0x3c00980110042 0x1384460872689c3 0x2a4a270c7370712))))) (q (q (q (q (w 0x1bac17c84e10542 0xc7c38186f506fa 0x3c00880130e46 0xc944a7811c89c3) (w 0x1c9c0ce84e10e0e 0xc7c17c870311ca 0x9a437a837d0dd6 0xa841c480bd0e46)) (q (w 0x4c008800f0e26 0xcc39b802f005a 0x4941a640bd8e1e 0xc7e322872284d3) (w 0x13860098011001e 0x13be1728a9f15ad 0x28bc1b085bd15a5 0x186c30b89bb1366))) (q (q (w 0xa6437e86f70046 0x192c393459985f2 0xcc39b870f0b32 0x1964370459989c2) (w 0x2b0c10b832503c2 0x3c01882950b22 0xa6401680130022 0x2b34393465985f2)) (q (w 0x253e1928a988d27 0x26ae1c880e705c9 0x23d40e28a130975 0x14bc06182c307aa) (w 0x29be37e86f70046 0x1b844d78a6b0992 0x4c008800f129e 0x196438d82f90532)))) (q (q (q (w 0xfcc28c8982929f 0x138c37080eb05ca 0xa640098011001e 0x146632c871b05f2) (w 0x47446680e109dd 0x1c0c024819d081a 0x2b244418a6f0cc6 0x1c7c297853107aa)) (q (w 0xb40118a6b0a32 0xa6437e86f7005e 0xbe432c871b03fe 0x1cdc270870f129e) (w 0x166434985990066 0x185449f403389c2 0x72c14c84ef857e 0x28c301451985f2))) (q (q (w 0x1a0c1618a8f0192 0x1bf430b85bd0cd6 0x8c14c82bf06c6 0x72c28c82f914d6) (w 0x166622786168a33 0x18a232cc5bd143e 0x5c61c882e502e2 0x12c4e9899f050d)) (q (w 0x30c49b85810782 0x19ac35686c90a32 0xafc1b186591106 0x1bf40118a6b0586) (w 0x13840e582f90532 0x13862ec867285cb 0x3c01982e50db9 0xce38780130022)))))) (q (q (q (q (q (w 0xcc385836705a9 0xce05e802f0062 0xce01986490e5d 0x2f625185391251) (w 0xb9611a83a906a5 0xd4a28cc2790b51 0xea41a545d9846a 0x16162c284d48e1f)) (q (w 0x24a624e851d0971 0x1c5a4a7c51d0c35 0x119424540338066 0x118c24644658ae6) (w 0xa942508602933f 0x6744af84d8935f 0x13dc279849b07e6 0x1c7c38d802f005a))) (q (q (w 0x5940b38628833b 0x2a64276819c82cb 0x13ce169870a833b 0x13ca385c49b09b1) (w 0x1ccc0ce86e1060a 0x4c008800f0062 0x183425682f3005e 0x13ce1aa8abc833b)) (q (w 0x3c1be8abd0e45 0xdf61aa80130022 0x1c8c1b689ed0e25 0x3c1be86eb09e6) (w 0xc7a1bec0130022 0x180415884b90a4e 0xbc16686eb1212 0x4400780130062)))) (q (q (q (w 0x674393837d05e6 0x17942d3402f8e2e 0x149c492419d8876 0xbc303872e859b) (w 0x181c019402f8066 0x4401784c8863f 0x23ea1bec00f0026 0x139c264c71b052a)) (q (w 0x1c1c016803106fa 0x1bac18287030606 0xc7c37a82f30ac2 0x44007802f0042) (w 0x18a2017c7170026 0x1824019431f8a8e 0x13ce330804886fb 0x180c05081af0ce1))) (q (q (w 0x151c26b46718962 0xf3e1e785808e07 0x1b12381c4a30e05 0x17ec1dc47078a1e) (w 0xa0614085188e27 0x7e228cc13d0a1d 0x164456142818502 0xb601680310992)) (q (w 0x14fc53586591589 0x1c8c39386930dba 0x1c5c322864b005a 0x158437586090e6e) (w 0x4c00780110066 0x1b7436d86ea805b 0x18840098011001e 0xd8c05f82c68063))))) (q (q (q (q (w 0x8c50585c10993 0x17540e5858108a2 0x1bdc2ef88670d62 0x30c4bb45618dfa) (w 0x44007824b058e 0x79c36046938026 0x1a4c2b085890c4e 0xb6437e86f70062)) (q (w 0x1b7449f81cb0066 0x4c008800f0dd6 0x1b842a785510063 0xc2c0178313062a) (w 0x3c0168033062e 0x28d22b0c0130022 0x4241fa804b017e 0x5944c184db1256))) (q (q (w 0x8c018869301d2 0x15842c084510dfa 0x72c017893f1496 0xc5437083130dba) (w 0xcc18b830b0dd6 0x4c008800f005a 0x3c1be8736801f 0x462a68628801f)) (q (w 0x193a009c5230c35 0x15244954023808e 0x14e426a402d81d2 0x3c38b402f8946) (w 0xc60be80f8801f 0xe84019c31305e1 0x71414e82c2862f 0x7240e1887a86fb)))) (q (q (q (w 0x135c0b381088743 0x99c2c4416781d2 0x11ac26b456183ce 0x10ac1e2464f89b2) (w 0x2294215c3f5078b 0xf5c1e888788d27 0x1bf617c89408def 0x8e238bc5470c49)) (q (w 0x55c09e471b849e 0x1c9e22e83e28e3f 0x1722397c2991211 0x3c44345c9801e) (w 0x1a600780688e6f 0x27022e6c00f0b99 0x3c4c34879801e 0x1160078044910f))) (q (q (w 0x202021c00f0085 0x3c0204081801e 0x1f6007807c8083 0x1d724a0c00f1399) (w 0x3c03f475d801e 0x257e00789da80ff 0x28924bbc00f139d 0x3c54e4987801e)) (q (w 0xdfe007837e9383 0x24b2007c00f1139 0x54370489d877a 0x24b63ba80170032) (w 0x195a4e6cab90a1d 0x160a4e7c9af0546 0x1caa4edc02b0052 0x1e0400b80150032))))))))) (q (q (q (q (q (q (q (q (w 0x121c0a48884943f 0xd5e1ab856b0ada 0x1a3a328c5bd0ca1 0x1424280816b028a) (w 0x5ac13985ca8d1f 0x2a343148a2f0ad6 0x265425b83d707aa 0xa9c30145cb8a76)) (q (w 0x28d60a9813e944b 0x2b02507c4a9141d 0x136c2ee84a5094e 0x1412537c58709aa) (w 0x1a2546c51b0a76 0xb3c1b8c36f06e2 0x2a4e11b85ac951f 0x1d2248bc865122d))) (q (q (w 0xc2c16847498c02 0x26404b89849533 0x107c1e38420930b 0x2a763258788878f) (w 0x1df455cc0d9098d 0x145c2868794957b 0x254c1e688e9096e 0x1ec3c8849b09aa)) (q (w 0xe024a9c07900ee 0x9cc07480e5035e 0x1c0c4ca860309aa 0x22c37d84a3063e) (w 0xdcc4f449958e76 0x18430f850f10ba 0x122c2b8406180be 0x594560c98310bb)))) (q (q (q (w 0x220c36b886702de 0x292c46085df00b6 0x1e9432a896f0b7a 0x9244ca879500c2) (w 0x1ec2be85810b62 0x22c03c80770df6 0x131c54d80ff0e76 0x1ec3cc856312a6)) (q (w 0x19da030c62100ee 0x230432b899582de 0x129c25282710bba 0x135426d858b0b0e) (w 0x136e39d808b0df6 0xfcc3c6859112cd 0x7140e5877909b6 0x2a6c2c08abd0f32))) (q (q (w 0x158c030877512a6 0x1e64310807b00ee 0x2a743cc853f153a 0x48405780fc80c3) (w 0xb7c30141238246 0x70614e81c089b7 0x144a4a9c1fd042d 0x147430b49678276)) (q (w 0x2b0e36a848a957b 0x13e252fca5f0915 0x8940da4ac5819a 0x23d432b867b053a) (w 0x1cec04586fb0cd6 0xd8c4de82c69593 0x2b240f28656937b 0x1bec045866b0e76))))) (q (q (q (q (w 0x2b362de86169593 0xd42569c683018d 0x30c46c4ad78276 0x143246cc30511da) (w 0x10f428648ed8846 0x2b8643b82ce95bb 0x189a571c0df05a9 0x154426b4ae78bbe)) (q (w 0xe1c4b04ae981d2 0x2bae151860292c3 0x186a493c49b124d 0xe544c24aed8a62) (w 0x2bc60b784d695df 0x16c44c84af38c52 0x2bd600d813c9323 0x2bde39d808b0d81))) (q (q (w 0x23c233cc6790581 0x1df257cc4a30a8e 0x1df605b82c101b2 0x17c35f813b0471) (w 0x8dc09e46bf80f2 0x1dc02e86bf0036 0xd540df82ce80bb 0x1afe2d984eb0afe)) (q (w 0x296a02ec43d00b9 0x11342b94a5b8a86 0x1742874afb88a6 0x1ec29b853b0f2a) (w 0x2a743cc807900ee 0x2bfe324878895fb 0x1e22580c01d01b9 0xc7455a4b038c8a)))) (q (q (q (w 0x2a744608798960b 0x90c4da8a66960f 0x22c37d8617149e 0x2a743cc85270e76) (w 0x252a121c3890542 0xec42a1824305e6 0x1dc16c886f12b2 0x188404c809700f2)) (q (w 0x1e144d885270f12 0x1d6a121ca9d0f32 0x29c42ff85a915fa 0x23bc52785b10f3a) (w 0x26404586fb0c2e 0x2a743cc873b0136 0x174c4a386268137 0x90c3c0830b0136))) (q (q (w 0x1e2404c80970f0a 0x2c0c3d287990a4e 0xc2c577409b953a 0x16c42d4879c8487) (w 0x143c1a4861711de 0x174c29b853b0f2a 0x1ec1c386270c52 0x2a743cc807900ee)) (q (w 0x2a3402e87948763 0x1e403b807b0846 0x1760928a9d0f32 0x169c3adc5d31275) (w 0x251e1a5887100ba 0x185c47785b10f3a 0x1e041d8867d0ef2 0x25c04d83670486)))))) (q (q (q (q (q (w 0x2c0c3d285270f12 0xee204dca9d0f32 0x1e6404c809711ba 0x19ca121c789153a) (w 0x21bc15088f5136a 0x1cec04586fb149e 0xec654e87991366 0x1e041d889470f09)) (q (w 0xed418d830b0ef2 0x1e74517824305e6 0x16c42de85bf06aa 0x1e6430b861b11de) (w 0x1e2458187a5153a 0x25641c389488487 0x16a402e8afd0c52 0xe2447b405d8b4e))) (q (q (w 0xd542d18b07070e 0x2c0c3d285b10c32 0xec43b4850c8763 0x146c3ca862100ba) (w 0x1ec58187a50486 0x1e643c4807700f2 0xc6c4c2405d953a 0x21bc3bc83870f0a)) (q (w 0x1742e9875b0c4e 0x80454d405d8f12 0x26c3c8857f0afa 0x2c0c3d2879d0b66) (w 0x285c460405d80ba 0xc2c57787851496 0x14ac296805d0f02 0x1cec04586fb0486)))) (q (q (q (w 0x2c0c3d28a9d0f32 0xe4452e405d8f12 0x22040f182e3071e 0x2964064867f0d02) (w 0xa6437e82c3029a 0xc543bc87810396 0x1cec04586fb064a 0x1dc02e8a690f12)) (q (w 0x12b407f807b00f2 0x1e84273878d0e8a 0x1e64030853f15fe 0x25c408e409b953a) (w 0xb0c1aa80b70772 0x26404b80950dfa 0xd543be41e38532 0xe1c07083b9023a))) (q (q (w 0x84c0f082e305ce 0x78c0df81cb0ef2 0x26404b80950532 0x29a457f87a10f12) (w 0x1ec03c807700ba 0x53432d41e38136 0x77415f82c30352 0x1cec02f86fb037e)) (q (w 0x1ec03c807714d2 0xafc1ca89448403 0x1de422281cb0f0a 0x26404b820111fe) (w 0x17453487890c42 0x14fc03d807900ee 0x2652100ca9d0f32 0x22fc26b865704e6))))) (q (q (q (q (w 0xa7c14e88c10c4a 0x1cec04586fb0c02 0x90e54e87990a7e 0x26c0f182010f01) (w 0x1d1412184ad01fe 0x18429f84e70f1a 0x1e403b805d14d2 0x26e54e879900f6)) (q (w 0x22c37d8a6b1441 0x1745348a9d0f32 0x78e03d807900ee 0xe1c53b84f50771) (w 0x1cec04c80970116 0xfbc0f187a51182 0x220432986610092 0x3fc3c4873b0df6))) (q (q (w 0x14fc273878d0e8a 0xbcc54e879900c2 0x174534809b0606 0x1e8403d807900ee) (w 0x129c47841e395fe 0x6a40ee88fa8403 0xc0c3bc820103c6 0x1e3429f809b05e6)) (q (w 0x25402f806109ce 0x1e8454e87990132 0x1dc02e8a6915fe 0x2bda02fc07b00f2) (w 0xb7c0b782730536 0x230431288bf1212 0x1e6429f849b1256 0x1dc02e8a69153a)))) (q (q (q (w 0x17c3c8807b00f2 0xc4c1ca83b880bf 0x2b42030c099012e 0x1e0404ac2991356) (w 0xd5429580611106 0x22c37d86190c2e 0x1e644dd83050e76 0x22c04a4061953a)) (q (w 0x162204ac3050e76 0x25e2ef862704de 0x16042c581c503dd 0x122c08684050806) (w 0x6342a285710c52 0x1a8c04a809710ce 0x16c33788830dae 0x22c37d80610b7a))) (q (q (w 0x26ec0ff87890e76 0xc1458187a514d6 0x2a743cc805f0eea 0x1e403b805d14d2) (w 0x18657f87a100f6 0x19bc36189810725 0x28bc312852b08da 0x1c40398543118a)) (q (w 0x1e944dd8a6b00c2 0x22c37d87851606 0x17c3ba8a9d0f32 0x1e403b805d14d2) (w 0x150c2e7406180f6 0x1ce54e879900e3 0x1e9447e80970ce5 0x1844d880730c8a))))))) (q (q (q (q (q (q (w 0x1e2439d808b0df6 0x1745348a9d0f32 0x18603d807900ee 0x2fc05c89071591) (w 0xafc16183550496 0x188422286010782 0x1dd41828561153a 0x1e842c0845100be)) (q (w 0x1de449f81cb15fe 0x1dc02e8a6900c2 0x15c2039c07b00f2 0x282c245818d0a8a) (w 0xef41e785870bba 0x16c14f88810dae 0x29ac553860311ea 0x1cec04586fb1376))) (q (q (w 0x17c3ba8a9d0f32 0x24fc0e5858108a2 0x17453480610ef2 0x1cc03d807900ee) (w 0x1ce1b6861e80bf 0x24fc2d8805f0f4a 0x11143c287790f12 0x29a454e862100c2)) (q (w 0x1ec03c807700ba 0x17e14c82e680bb 0x19d2030c3f70a79 0x1de19084e701b2) (w 0x17602e89030f51 0xb5a03cc2370b51 0x6fc03dc4bf016e 0x130a045c89f07aa)))) (q (q (q (w 0xdcc30f409592a2 0x26e0dc81d88133 0x23c205cc32105a5 0x37205fc4070ace) (w 0x5c4c340dd8036 0x63602e88d0821b 0x1cca018c0b30061 0x17400b80150032)) (q (w 0x1074239842083c7 0x90e0dc871a8403 0x110a161c2791475 0xf455043b1877e) (w 0x101624089ca87df 0x280a221c08f0d2d 0xf41c044458076 0x11ce01486f68703))) (q (q (w 0x1b6a1d0c0290741 0x55403444f583fe 0x16dc55b453d80ba 0x13d615684f48acf) (w 0x86a086c05d0219 0x13c10e465b809e 0x107c22d83e68cff 0x1c8a34bc3ff083a)) (q (w 0x17400b8019002a 0x1b6e474850c8d47 0x1bde24f81c510f9 0x269c41a851d107d) (w 0x17400a89c08df7 0x2ce059813c8e37 0x1f6239dc1cb0f8d 0x22623adc7db0542))))) (q (q (q (q (w 0x5bc26e476987e6 0x88226ec5510c52 0x88a3bac8f50cf6 0x9641a541b38366) (w 0x1df629388ee8ef3 0x1f23c0c423112d 0x11c422a478581e6 0x1e26193867488ab)) (q (w 0x143a3c6c0d10169 0xbfc3ec479182fe 0x196e2c8865a8f33 0xd423cec5d50fcd) (w 0xe1c45c47a18266 0x1e460c387908f4b 0x2ca3d4c159033d 0x12742e540b382fa))) (q (q (w 0x4b428745cb8a2e 0x7c21c823a90fb 0x5400c86ce91a3 0x8e247bc05d002e) (w 0x23ee2d685a704fa 0x131c26584df07c5 0x23fe0c389c291fb 0x240e02e801914c9)) (q (w 0x16a2483c4310a19 0x1a522e4c05d0b92 0x4040c880c70d02 0x12e42b68a59028e) (w 0x1741b841478936 0x17400c8a5486e3 0x251e12c81dc928b 0x7342bf824b057d)))) (q (q (q (w 0x127c250886a9293 0x25c612586bc9297 0x1a239bc05d0e6d 0x174026406980ba) (w 0x14602e8050809b 0x21e22e6c05d0b99 0x174443487980ba 0xf6602e83d8910f)) (q (w 0x5200cc05d0031 0x17400b401580ba 0x250602e8940802f 0x25da4afc05d12bd) (w 0x1741bf497780ba 0x3e02e800e86ff 0x240a02ec05d151d 0x169c2d6827d0bca))) (q (q (w 0x17942f38014930b 0xb3c19482d4930f 0xddc1ba8068932b 0xdac1b48068934f) (w 0x8ce11980169383 0x1fc24e1c1d3059d 0x26fa4e5c7b305fe 0x10d40344a0386ea)) (q (w 0x143c28681331417 0xdec1bc8068942f 0x17ec2f9825e86f7 0x295606a82d09477) (w 0x812270c5db09c1 0x103252cc307008e 0x23ea4cfc409133e 0x1a743354a5d887a)))))) (q (q (q (q (q (w 0x5400c86f294cb 0x2a361ca834c94cf 0x2a3e26581130985 0x49a18ac31505e1) (w 0xdec52a41278d1a 0x10fc2894a5580d2 0x1bdc25b4a9b939a 0x1bde44f8a33097e)) (q (w 0xb5a533c01714cd 0xdc43d04a9d8636 0x16a42e288790f43 0x2ade21a89409543) (w 0x92c4424ac980d2 0x1ea42bc4ad18b7a 0x137c24b864b098e 0x2bbe1bb80688f53))) (q (q (w 0x37a57bc5271035 0x2bf616782d50642 0x20f257fc53f1095 0x2132581c84f059a) (w 0x1faa583c85b0a7e 0xb3a584c7d5125e 0x24fc3f64b0b8646 0x182a586c7d70ee2)) (q (w 0x187c3268b0f872a 0x14341a285530ab2 0x2c3442d4b118a26 0x2abe55787ec961b) (w 0xf92588c8e91621 0x7c5888b138b1e 0x27a40ea805c9623 0x68c26383290246)))) (q (q (q (w 0x18e41d380690736 0xf8c20884150b22 0x21400f8873085a 0x216a194c9cd0266) (w 0x1d9440e43a7912a 0x105453e8852882b 0x187c1c38b0f074e 0x16cc49f4895879a)) (q (w 0x143421d8894961f 0x2c444e683450652 0xca43d283a6912b 0x225423c8a93079a) (w 0x2c444e683450c3e 0x1f9c0e587d08653 0xe9a44ac5810eca 0x2c5629b8b118c52))) (q (q (w 0x2a4c4398b178a1a 0xca42c783e308ae 0x187c00f8387079a 0x144a194c9cd068a) (w 0xf9c0328b19827a 0x214474801b003e 0x126c4034b1b8652 0x2c7e18582ce963b)) (q (w 0xc4441b4b2186f6 0x6f430481fa9647 0x236e14d88da964b 0x20c2593c411098d) (w 0x4f44e64b2991aa 0x7c00d83e300ca 0x2042595c0850652 0x55409e4b2d942a))))) (q (q (q (q (w 0x36c0ea8068965f 0x2c3c4064b319642 0x5a60b488110f8e 0x6c4e68b2f098d) (w 0x2c6c5958411010a 0x6c58c43298652 0x61c0bf85109633 0x23a40328b191637)) (q (w 0x16a258cc01f07ce 0x6f2595c28304f6 0x5c0c6823112aa 0xf34474850d030e) (w 0x6f20c3cb190652 0x2cce13f8b198462 0x2a6a59ac6330a19 0x6c1f18065027a))) (q (q (w 0x2a6a59bc083003e 0x2cdc20884c7165e 0x2cac04181870036 0x61e1948791002e) (w 0x2ccc59bc3cd12a9 0x61c1948791002e 0xca60ea825e830f 0xf341c3862f1629)) (q (w 0x2cee0588b2e9673 0x2ce64748b390a19 0x21c59ec6430ac5 0x23a459c850d0c5e) (w 0x1d3c1f34b398106 0x1d3e2898019002a 0x2c5c4748b3f90e6 0x23a458d8387079a)))) (q (q (q (w 0x23a458d8b3e9683 0x2cfc32283ac967f 0x23a458d8b391682 0x2d061e68b14967f) (w 0x1bc25a1c85f103d 0x543518b458eca 0x2c6c1e688730032 0xf3458b4b4791d2)) (q (w 0x2ce45a388e9070e 0xd1430f4b17830e 0x2cfc4748b170a26 0xf2459383e2962f) (w 0x5fc59d850d08ae 0x18cc58b8b399536 0x2d1e2ea8852967f 0x20443e38b0f0fb5))) (q (q (w 0x158a587ca15101a 0x27dc2864b49810e 0xf3458a8b389697 0x2ce659f8b17070e) (w 0x2cfe40082f90fd9 0xeb239dc73b0fb5 0x143431785751692 0xecc263841113ee)) (q (w 0x2ce430f8a9b1676 0x2021d6cb170f22 0x2c521d9c43f0792 0x187c1c383cd166a) (w 0x4ec1d9850d068a 0xd161d681871536 0xb521d6c8a90e21 0x27fc3ea48a986f6)))))))) (q (q (q (q (q (q (q (w 0xb3a58ac8530ffe 0x259a007c30b001e 0x143258bc01508f2 0x1bca59ac88d0766) (w 0xa0c2d34b398c52 0x1d3e474874e9693 0x2d243a784050a19 0xd125a4c8e91636)) (q (w 0x2cec5934b2b9656 0x2d36286850f13ee 0x2d3248bc9170b4d 0xd145a487910c66) (w 0x18c47d4633830e 0x2d3e4fb8513027a 0xe1c5a783dd1671 0xd145a487910c66))) (q (q (w 0x245a319c537030e 0x27342408b3b164e 0x1e445a68633002a 0x2cac0c383451692) (w 0x245e4db80148c67 0xa0e141886500fd 0x64432c5371671 0xa0c2d386350902)) (q (w 0x23a458d89670a1a 0x18cc1a28187070e 0x8bc31885a88507 0x18d61a28633142e) (w 0x18d42d489610de5 0x2b744468a17045e 0x18d63198345030e 0xd242d6462f8c5e)))) (q (q (q (w 0x21924b0c9f70a26 0x61c1c3896107ba 0x18d45958b17068a 0x18bc14187910c66) (w 0xa0e492883a830f 0x6400b80151689 0xdec16843458d46 0x18ce1ad87dc8c5f)) (q (w 0xb4a31ac30f05a5 0x126c41d4791861a 0x25861a4851490cb 0xf8a4dbc53f1091) (w 0x23bc40e4b1b8b22 0x2cae31984ea964f 0x201259cc8d5105d 0x2cac40e48d591aa))) (q (q (w 0x143246acb3911aa 0x2ce64fb8b2b8c56 0x2d345a2c085087d 0x105236dc6db0a1a) (w 0xd125a4c821079a 0x2d221a2c5590ab6 0x1ea25a4c6370c76 0x1ea655c850d168a)) (q (w 0x20325a2c9d50af9 0x13444ac4b4f8eca 0xe245a744d18542 0xe243ff4b4f968a) (w 0x2c445a78b519022 0x25bc4fe4b4f874e 0x1d8c40688491496 0xa41248b470eca))))) (q (q (q (q (w 0x18a431285810afa 0x175440e4b53952e 0x2d4a5abc62516ab 0xf341f183a70882) (w 0xc2c5874b538a6e 0x21c0fc864d05e2 0x2cc0c0801b0ac6 0x23a428980650eda)) (q (w 0xf341d340b387ce 0x1e741858b5496b3 0x1db454d4b5b8c4a 0xbc40db82d301b6) (w 0x2c3c3a0875d0eae 0x5a60b48b5a8eaf 0x5a43ab8ab9161d 0x2d3c29b80b316b2))) (q (q (w 0xf345a984110b22 0x1b6c29b8b49030e 0x14dc3258b568167 0x1b6c05983cd074e) (w 0x83417840b39692 0x5a62c9830d0f22 0x2d523abc6451045 0x2c3e29b86250c8a)) (q (w 0x1d5a0c0c1811675 0x2cc36d8b49161e 0x1b6e4bd875a8167 0x1f23abcb3b05a9) (w 0x14f4058875b9452 0x18ac4bdc50f169a 0x169c21a88e9098e 0x2ce420880b30bc6)))) (q (q (q (w 0x2ce639d8580961f 0x251453486331499 0x293600a890311ee 0x144c3b6801b11f5) (w 0x194033850d1693 0x144a5a9c3e711d2 0x1cca5aac50d0302 0x36c06980691452)) (q (w 0x8e4068807e96b3 0x293435140d180d2 0x2d6411980d10452 0x179c0f14a4d8b52) (w 0x2d5421d83e1149a 0x164c2088b53098e 0x285459c4a4d8166 0x25ec2ab8b591673))) (q (q (w 0x131c52685ef079a 0x164c2088b5307c2 0x169a4bdcb0f0166 0x1d6c0344a4d91d2) (w 0x2d4e09681370eb7 0x2d4c28785570c99 0x2d2a5acc301086a 0x19403384571692)) (q (w 0x25ec5a4cb1b0b22 0x8cc2d4497b8166 0x22261c488888467 0x2ae439589d713bd) (w 0x1b7437a8a151642 0x5453388f70c96 0x8cc0688229049e 0x16a42638b550876)))))) (q (q (q (q (q (w 0x25ec5878a4d07c2 0x34605985930822 0x299c3a788cb1699 0x3442e985e70bca) (w 0xd02068cb0f0166 0x2d24068474f86b6 0x34c3ad40d18166 0x131c2ab8b3901b6)) (q (w 0x2c3c1e68b530a1e 0x104421a8b1b11d2 0x2cc068830113ee 0x1a4194807c8eb7) (w 0x131c06d80d306f6 0x17c42d2864b1672 0x27dc58d84110eb6 0x344180843511d2))) (q (q (w 0x25ec58780b3079a 0x1d6e50a880281a3 0x5741c182510b91 0x29341f084c706fe) (w 0x344322861f0bde 0x2d2405985930822 0x75c16740b38166 0x8a611485a881a3)) (q (w 0x7440de45c98bda 0xbe418287ae8bdb 0x169c13e85ac8f5f 0x2be057804084fb) (w 0x20f44008abb0f81 0x12ec0a784b691ef 0x275e53281ce92f7 0x1c224efc9f90f2d)))) (q (q (q (w 0x172403448a7914e 0x88a2e4c0150262 0x88e1a0833d04d6 0x10fa135c16b0251) (w 0x293628785130ab2 0x299621d85530a19 0x202a55dc30d059d 0x10c0194b0f8a7e)) (q (w 0xbf44444b498082 0x17bc5a948898542 0x2d6e24d883c969b 0x21625aec17d0a21) (w 0x6145ae4aff95fe 0x202c293880696bb 0xc6c1674b5f9022 0x1c6c1784b6186f6))) (q (q (w 0xb3441b4b63821a 0x18942ea88531092 0x2d962718ab8859b 0x2fa5b3c4450b15) (w 0x20f45ad892507e6 0x2da63198802817f 0x2cea5b5ca5106ad 0x2a6c21f8b6d810a)) (q (w 0x2c4c0594b6f96aa 0x18445aa84c69627 0x21c3b0461193ee 0x2c4c2c786108ec3) (w 0x2d7407c40b38166 0x18462f18ac881f3 0x2a8e1b38aa315c5 0x1432571cb19002d))))) (q (q (q (q (w 0x155c2884b138aaa 0x1a4c4e745118272 0x23d430186d10ce2 0x12ec0e4866b00b6) (w 0x249424d85810a62 0xd404486b30e46 0x165454989850042 0x1fd2338c32d09f6)) (q (w 0x1a4e3e5883713fe 0x25fc4c2c0971109 0x2d14531879b0b7e 0x2c5401487650afa) (w 0x1a4c2c0897b117e 0x7840fb8b230936 0x1c8a4e7c01715c6 0x273c571c6f10eca))) (q (q (w 0x259c1d3850d0aa6 0x164433886390a22 0xf9c220851107ca 0xab4474809912ce) (w 0xf344aa83cd0166 0x19c64748b2a8a23 0x255455180990c99 0xf344b383e700ca)) (q (w 0x2cc47485110ce2 0x1446293883687cf 0xf961f2858f07cd 0x216c4298769105d) (w 0x1bcc29b891c87cf 0x8bc11586f1166a 0x18e41b880690696 0x131c06980db07c2)))) (q (q (q (w 0xd2c16482128ce3 0x5c11881f1051a 0xc345b1476983a6 0x1b844c180eb0e56) (w 0x154c3b486ef00fe 0x1345a583010a6e 0x2ae433889f70b26 0x2cc0c384c701a6)) (q (w 0x8bc571430d87ca 0xdc4034834b0456 0x1b862d9881c8ce3 0xf9c1aa83670c32) (w 0x23a433e864c91d3 0xc043b48a9310e6 0x262c1f0804d0b26 0xc3433884570a26))) (q (q (w 0x2ae426380db01a6 0xf941e681870132 0x18443ae47698166 0x1da439187650de2) (w 0x19c403384570a1a 0x2cc04c8187079a 0xf9426380d301b6 0x2c4c305430d861a)) (q (w 0x27dc4b380f902d2 0xc3420884c116ca 0x3e60c383e50166 0x174c0b4c6250de5) (w 0x164c05c84f88c23 0xd9c582467192aa 0x130407c86708ed3 0xf941e6830d0822))))))) (q (q (q (q (q (q (w 0x8dc1a940f98c1e 0xf961068284861b 0x1046375892f0db9 0x1bf2338c22b0379) (w 0x1f9c3e887fb0396 0x18442d348e990a2 0xdd430f461192ce 0xbe4178872a925f)) (q (w 0x2556020804305e6 0x143c22b813300d1 0x21c59249cf8a1a 0x14344e7843f0456) (w 0xd12551c0b30c56 0x259c03f83cd0c6e 0x2b8e0598b351436 0x1bc4571891d0de5))) (q (q (w 0x2cd429b8a1b12ce 0x1de45514ae38166 0x2cc0c389cf0456 0x2c243b288e89547) (w 0xe14144828503ee 0x8c41a583550c76 0x4cc1e683450bd6 0x61c5518637149a)) (q (w 0x7de0598ae301f2 0x8c40f8828d0509 0x27dc43980170bd6 0x293409c81f70b22) (w 0x7de57180b3030e 0xdd41a2c8951611 0x273c2c8822b0696 0x3e40c383cd1696)))) (q (q (q (w 0xd12474c0b315c6 0x22021a2c0f9079a 0x1d144788a210152 0x1ca441588491306) (w 0x2a5c2d985bf0ec6 0x192c1f38a4d8c32 0xf341aa83851547 0x4cc29b8ae30352)) (q (w 0x2cc4748a1b0a26 0x19c2c881f701f2 0x2122584c3451636 0xa43b1882b16d6) (w 0x1d9413985bf0c2a 0x2a5c312857d0b02 0x2c441f38a4d1627 0x8c400b8553074e))) (q (q (w 0xd142c88b090696 0x2b8c0d48187079a 0x286c180853703ee 0xa121a2c0b311d2) (w 0x2d5c4114a4d83e2 0x23a429b83450c8a 0x274400b41f783ee 0x223412c841112be)) (q (w 0x10ec0c383cd0696 0x8bc28781390a1a 0x3e40fb80b3142e 0xd1628684571636) (w 0x156c09d82e5162d 0x144c1a385ac91d3 0x2b8e285834c93a3 0x169a308c5370c22))))) (q (q (q (q (w 0x61c30885e315c6 0x264c1a281f70166 0x18460fb80b3030e 0xdac2088b59162d) (w 0x8bc11a85a500d2 0xdae4e8850b06a6 0x269c1b588e90821 0xdae1e689d108ae)) (q (w 0x1046549850b0619 0xd1420880f906d5 0x18440c380b303ee 0x174c2f1816881f3) (w 0x259c28983470b56 0x184407c8b1b08ae 0x7dc1a284110a6e 0x2ce30781870166))) (q (q (w 0xc040ce827d0031 0x5a65ab83a681f3 0xb320fbc1c50b01 0x28ec11380190aa6) (w 0x2c341ed83dd00d2 0x7c1e6859303b6 0x7143ce41db8a6e 0x2c4c55186250b02)) (q (w 0xe9c5a0864d07ce 0xd1629b83cd0aa6 0xdae11383e504bd 0x24744158935106d) (w 0xe9c208c53707cb 0x641b5806907be 0xf340ed8591068a 0x76e2fd85ef030e)))) (q (q (q (w 0xb321a2cb610b25 0x154c326834507ba 0x1a4113824f0032 0xf92166c537079a) (w 0x14dc16683db07be 0xf340ed83a70696 0x14dc0b441db830e 0xf6c1ef8410859b)) (q (w 0xf341d382cd1382 0xc04289813303b6 0x18ac05983c901f2 0x76c497806883b7) (w 0x2cc1e485130266 0xd1630f81da859b 0x2d5c41880bf109d 0xdb459e85370aa6))) (q (q (w 0xb341ed83df068a 0x76c07c8301079a 0x1f2a05fc0b30792 0x2fa166c7e10396) (w 0x2d3a05fc1db0c6e 0x164c14a83b90626 0x2ce41858b4e83b7 0x192c38981db0b22)) (q (w 0xf340b441db8a6e 0x1db40a981db0a6e 0x3e4289801d0e3e 0x2cc05f83c90602) (w 0x23520b4c3cd030e 0x784106821105ae 0x17ac2c9828d050a 0x2204154890883b7)))))) (q (q (q (q (q (w 0x70c29288f5041b 0x1f5442682830392 0x20443b587a31076 0x16442c08029082a) (w 0xf3431d81db07ba 0x1c7c5aa83bb030e 0x1db4031823d0282 0x3e405f801d0a26)) (q (w 0xf241808019003e 0x5a42aa85590166 0xc0438f861e82d3 0x7405f81690a26) (w 0x203200ec0b30792 0x17e42bc40bf8b66 0x61e38f875682d3 0x76e14a83130771))) (q (q (w 0x2cc1e4801d0a19 0x2ce29b8b56803b 0x212200ec60f0039 0x149c3fa42118a22) (w 0x249441b423d8ff2 0x1f2c0f487f48507 0xd164ce8822850b 0xdae00c81390a29)) (q (w 0x621e4c53f0dfd 0x10dc04043e5886e 0xa740f281b48823 0x132c06c84f8836b) (w 0xe5418a44578986 0x142e2f38ace862b 0x2952288c0151289 0x10c403445fb863a)))) (q (q (q (w 0x1846287850d0266 0x1d5e3148a7d136d 0x2232208c41110e5 0x149c414476d962e) (w 0x23564178873904a 0x23a628985a306a1 0x1232497c9c11519 0x1026204840b0892)) (q (w 0x251618183070f59 0x26761ad829b0675 0xcec313821f12d9 0x197c36b840892db) (w 0x28ee098850e8813 0x2d8a52ac0db0995 0x1f4399807f0616 0x1f8417c87f49547))) (q (q (w 0x1f7c17c87f2959f 0x2b542d8896c95c7 0x3d4020496d86b6 0x218627388608083) (w 0x132a584c0e50701 0x10c403f4b1181a6 0x1e063c0850c9627 0x2c5e2ea86250a6e)) (q (w 0x67c20c81150989 0x17cc0ba8153003a 0x143c24b84df02d2 0x106658b881c822b) (w 0xef455584270b41 0x16042da86a50d4e 0x106441045b587de 0x2c661ca834a8833))))) (q (q (q (w 0x1aac32b82250369 0x26ec519866f0cd6 0x26f443d41b58a4e 0xf44484829d053e) (w 0x72c2df85bd112a 0x1f4441b8303127e 0x1e6c3b187290fce 0x13d43604225962e)) (q (w 0x21ee53e846b02e6 0x1b3402d806b1595 0x5441d886c70d96 0x13ac44b844f048e) (w 0x225448988ad11de 0x12b420084fb0baa 0x1b1e36b885c80d7 0x217629f864b1091))) (q (w 0x16c44e86cb0095 0x217432588491376 0x24fc2df85bd112a 0x1e6c39487e70fa2) (w 0x100411284ad00d6 0x35c4190b26 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(6,14942159955973048942596),(7,7859231815839407055012),(8,69825095778335),(9,68725584134173),(10,113261375897747),(11,113261375938718),(12,113262785314974),(14,129758010237125),(16,954869784503271508),(17,328800160690020377),(18,145140366901257),(22,50033483571225),(23,6510305350),(24,10403119255),(25,7121298996997744017558),(26,106663500726279),(27,145140367032329),(31,106663500726409),(32,873798943896707223),(33,106663836401810),(34,109414427410578),(36,145138219417609),(37,11953868503918762827842),(38,13423018121),(40,11275534473),(41,12080996517),(45,15089778950057228369924),(46,918837140670292132),(47,252231819259592726),(48,53331615997977),(52,13691617436),(53,41875712484232922005770226704577437817),(56,8523620431),(57,139104060186811),(58,14942214005766452543494),(59,7859218298442515480729),(60,1071986469458370723),(61,56826302738948395008434244),(62,106663500832914),(63,106664373272722),(64,113812473921682),(68,106663500726277),(69,6936804533558204604489),(74,14497259628),(75,1040431),(76,139104060137653),(77,94569476980901),(82,1270064574820999191),(87,106663500767381),(89,128657827299455),(92,815244452293714068),(94,53332421304345),(95,1053944575775580218),(99,10182836931263069331474),(100,10182981046451145187346),(104,846777897163530409),(110,810737553594581141),(111,954848893111279762),(120,10256632915856673923090),(124,1062978719374196931),(125,122607761555607),(126,100066162565266),(134,113261375971486),(138,576948068575681305150983028928),(145,65288783480752204265234568),(147,14351828114618972332050),(163,29319919527918513334501399),(178,8523096095),(179,369325957850538004),(180,1049462423135387808),(182,16980377696),(184,571987942693027871),(192,122608030015637),(195,6863004037123065208978),(198,113262516822174),(200,1297054836638056472),(206,129758144454863),(207,864779649745649816),(208,1008894837821505688),(209,1008911880453079196),(210,1008911880453079192),(211,1008911880453062808),(217,10994736877532027912235),(218,766327097911107213388693608493261345339361369574554517508),(224,252230718942634004),(227,1071986469458387117),(231,10773132750418941878306),(236,94569275629730),(237,7121298999747462635680),(238,98967590576290),(239,98967590600869),(241,113262583988382),(247,10846928735012546469922),(251,4563836963),(252,95668787273890),(253,100067236446375),(254,100067236438178),(256,8560262141533687939208),(260,11215872622586547699720),(262,117571172201285231145172996),(264,8634085149369223168093),(273,737844302162181460226912567322),(276,1071986469458272429),(281,8781713157804248031390),(286,8265096208206829166646),(289,102266259726501),(297,130857655943341),(307,499930348118155300),(308,104466222637083),(309,10404369016175146000402),(318,129758144315567),(320,1062978715951358114),(321,1053958868151533636),(322,954863187835650087),(323,167129056133164),(331,864788446912544936),(341,118779101842672837326028818),(353,102266125508775),(358,954862088324022309),(370,1148547110146531482),(384,14698496159),(390,1058450378587398298),(392,8523702310),(394,7121285486198660472982),(395,9408708772936610529430),(399,8523571262),(404,71333560148283137287602339),(418,1144019870682701883),(427,1393928620086824383383787193400215114419847172),(428,423388398255448090),(437,67103463590368790980288686),(440,112162871140533),(445,112163139592373),(446,30789882634260),(447,139101912670389),(448,21460130551753330342887428),(464,188186834760201105790816354310),(467,1144052859521712196),(470,102258339913733),(472,1459212463790161989),(473,1053953926456688786),(482,6693457639697236299200673411006531),(483,8560262142083779338376),(484,8265015132419829784671),(487,4899495972),(492,1076469725167837367),(497,112163609419970),(498,986399931912011934),(499,1144052859522318460),(501,4899495958),(503,14462675234789779685392),(509,13423403202),(510,13826064583),(511,13826056386),(514,1058468521871622306),(516,1947304462662167839341198769717254),(519,8781713147908308115632),(520,1148538315395580050),(522,128655746375748),(533,817072465783354040429769687107),(543,128656686538949),(545,23575750731575332442406918),(546,193138594917351635189179219972),(549,5704917069),(554,123159329726664),(555,9150593983987880329397),(562,101553347943871697564270624),(564,12175351037690066329669),(569,210470662604424519479910858758),(570,8560293671679284551816),(581,1513254010252525640),(582,1513262256791076940),(588,1008921229322191048),(601,46734814511125),(612,4611938249145994944537),(616,69822948245559),(621,45084205047831),(622,69824491864095),(624,117572721930475793989894150),(629,8389484604),(631,37782363209585591232831524),(633,213307940339721),(634,1144050648753807401),(638,8389304397),(645,129758144192687),(648,1117005968963780728),(652,8191340759310620917906),(665,1947341606001797778061369811271684),(666,15033401440),(670,112161730027669),(677,8523571279),(686,139653010940122),(688,30789480030244),(691,7181082669),(706,61029204246567),(716,68726725124165),(730,82321729887599959505577243405697649955934023322992656),(740,5172598827662191161713734290989203),(741,4685909893919564496902),(742,16980484252),(743,8523595855),(748,1058450378587496602),(758,779216205366214819),(765,918840439003775129),(776,999919526887252140),(782,14351940706808008589316),(791,918840439205175444),(793,864790092890742843),(794,824258248618221716),(800,563016477834649641),(807,5503574038),(808,8389238857),(809,14499438098204019703812),(810,8523726945),(811,14647012050793696116740),(812,68724644552745),(813,7416419876731041923225),(814,14794631044877875544068),(815,15089787958356128956422),(818,3252489),(819,959370086870974617),(820,172884213834883293242057598706275743481860),(821,14610163604140780027908),(822,14794640053176776130566),(823,14942204997467551956996),(824,842268249215500451),(825,14351918195407746891782),(826,65289410679062857581273236),(827,14610172612439680614406),(828,7859195713916340969522),(829,3186987),(830,7121298999747328417952),(831,70125113957525223174865049),(832,3219733),(833,3252501),(835,3187007),(836,3252503),(837,1582161660512826952449269436645382),(838,3186971),(839,127961291594075644193300841144209903845382),(841,8634031089683906158676),(843,70125667485964718849933448),(844,3318049),(845,1724210330074572507794143667339268),(846,3252517),(848,45084674809881),(849,1135020367473262716),(850,3219755),(851,3219787),(856,3219821),(857,106663500726289),(862,188185324230183448801647394820),(863,101167217483883),(864,193137688850243785514731831302),(866,981891382267494490),(867,123314012692423726500216864),(868,3252549),(870,3187019),(871,873800593164091450),(876,8191340774156578226328),(877,102266796671027),(878,873790697559441448),(880,128655746375789),(884,3187055),(885,873797294629208116),(887,900826588974825544),(888,1053948976305422442),(889,1144020968852832382),(890,1116999371088609400),(891,15287846144531794306961494471767801860),(893,1008926177526521949),(894,544968543952085028),(895,1008912980031717472),(897,8523571222),(899,8191228156125528604762),(901,5704826902),(903,1148521271623278762),(905,8597052037542956171424),(907,8523726939),(909,113261375897751),(911,851282594758877330),(913,1135013769598091388),(915,130305551278274),(917,873798394140835894),(919,5704704053),(921,106665514123410),(923,1071985916615409820),(925,837768498012176421),(926,7248125993),(927,1058466322244468931),(928,959367887847751827),(930,6308831299),(932,373837805493084198),(933,32439351566377),(935,4611951759945816686618),(937,981884784526180375),(939,128657893875774),(941,9371954901326583201960),(942,9371954918369550155922),(944,139653010940079),(946,8389484612),(948,959372836052836505),(950,986391134409572499),(952,1144042956669296749),(954,1541606744826354489052078899593220),(956,855786745148817573),(958,68726658179157),(960,999919522189000811),(962,873787398823288983),(964,75263602169766953224446100),(966,959353042628690067),(968,824258248953856148),(970,981897980142665818),(972,6715425557287482589209),(974,1053941277374930996),(976,8080592741425252483229),(978,14966841471),(980,4746640987375632935738196377510069),(983,819738703185780789),(994,819754099503210553),(1071,864791196093849657),(1072,959377234703327385),(1073,65288746528717261354745992),(1074,138552693194835),(1075,14462598659850004201478),(1076,1582191371073917402547305542893572),(1077,193138595433860469253046665220),(1078,1008922878186094661),(1079,69826370822199),(1080,869299194237984922),(1081,8265096218102433816648),(1082,140203504918735),(1083,1351788),(1084,15906726044),(1085,2832532221425039596073989989327701594249232390),(1086,122060488827037),(1087,1062978719374139562),(1088,14351864145614343290884),(1089,14499483139698522718212),(1090,1582216129875072045039775274549252),(1091,1071985916682657962),(1092,572023677089407017),(1093,279253966913945625),(1094,122060489056403),(1095,986391685037809818),(1096,81919790981202),(1097,23576488700422420093337604),(1100,8523702342),(1101,1071985917487964323),(1102,6308798531),(1103,5704851492),(1104,864793395251372126),(1105,6107602949),(1106,671823),(1107,98959805005829),(1108,918840439003709588),(1109,3252519),(1110,5),(1111,7382622281),(1112,68725987041340),(1113,8560158546095726968968),(1114,69825498669118),(1115,1148524020402397338),(1116,14966317118),(1117,118761551667395),(1118,696325),(1119,8523497551),(1120,8523620414),(1121,6308929606),(1122,8523472958),(1123,9371950397727291392174),(1124,118761551667401),(1125,14966317166),(1126,8523489359),(1127,554662426678488026637833257096),(1128,7637866384454172639403),(1129,1736709),(1130,9298167936027800084552),(1131,986392784549527699),(1132,4464494909193460293657),(1133,562984042241630234),(1134,12818833505),(1135,869297544769216676),(1136,901193),(1137,128651249950725),(1138,69825498406967),(1139,2693476858882863341588),(1140,8744815157259900772506),(1141,7248453705),(1142,14899961931),(1143,8389484636),(1144,6308905033),(1145,68726725288021),(1146,14315015698961427202052),(1147,9371900852631214473310),(1148,1958055),(1149,8707921659766498492578),(1150,1013427027838517396),(1151,122608164495519),(1152,6174711828),(1153,7600842277073078861864),(1154,99740438883837766401540138),(1155,122060489203907),(1156,696370),(1157,5503410231),(1158,5704736823),(1159,436900846270406681),(1160,7181344845),(1161,8389484580),(1162,1724210337328127398455371941068804),(1163,8670969634168966987923),(1164,14295400517),(1165,16980475965),(1166,8523702366),(1167,8523702369),(1168,12818833502),(1169,1958087),(1170,6174711876),(1171,6174711881),(1172,68725584338964),(1173,6308929558),(1174,927837191354384408),(1175,918840439406518426),(1176,12684599388),(1177,9999974485),(1178,6308929609),(1179,5503377461),(1180,7382425635),(1181,7382425641),(1182,1941572),(1183,7248191529),(1184,130857655943324),(1185,68725651234869),(1186,810731503931039785),(1187,103915929772194),(1188,30789882757165),(1189,210474894767211445208911839236),(1190,10134208582),(1191,68725584339004),(1192,1613932),(1193,574459190847246546381307134088),(1194,58639912743720936706351157),(1195,6510305302),(1196,69825297080375),(1197,6510305353),(1198,45084070862875),(1199,1071985916682657955),(1200,8191340768108928786603),(1201,745522),(1202,6107357237),(1203,120410080764051),(1204,12818833518),(1205,50583239729172),(1206,71029077938338228481728562),(1207,68725987065885),(1208,269893900405549592242462785540),(1209,1368134),(1210,270248416993779748),(1211,1071985916481134748),(1212,5503410229),(1213,46734747664413),(1214,7084401006900703273116),(1215,8523276319),(1216,51681744576537),(1217,6308831254),(1218,2576059161281104684444008994357252),(1219,131407411396755),(1220,954869236425367636),(1221,123156108107928),(1222,119860995194963),(1223,1058459725174702275),(1224,15906349181),(1225,1058450378654703779),(1226,614082641869839596455638401188),(1227,68726725288027),(1228,16644579510),(1229,60755311598650549368701076),(1230,562984042241630250),(1231,12396644404883387613192),(1232,1703910595355922394420617379184644),(1233,68726725288013),(1234,108307264643142),(1235,139101912670395),(1236,8523571270),(1237,4685725226541284319257),(1238,562980743304069149),(1239,5704704019),(1240,69825498406943),(1241,69825498374175),(1242,499930348655099951),(1243,1053965466630701151),(1244,68725651185693),(1245,68725986730013),(1246,562980743303954461),(1247,1058450378654703789),(1248,112163139592379),(1249,846777897163497635),(1250,9298082356639026282652),(1251,8634085152667758051421),(1252,14966907074),(1253,864791194214801465),(1254,14698537114),(1255,999919527021469868),(1256,8707921669113421209787),(1257,4464440855001540362265),(1258,1053942376752324662),(1259,1541591888941272553707278082113540),(1260,959372835851509917),(1261,884741),(1262,9150593986731625611357),(1263,15033155601),(1264,139653010899039),(1265,864790095776915513),(1266,16980181064),(1267,6107390005),(1268,98966449619093),(1269,119860994990133),(1270,5704736821),(1271,981883681323606068),(1272,50583239802957),(1273,53332018872397),(1274,1416267477408586064645015188729272055726391300),(1275,13624737989),(1276,6510329873),(1277,1703910586891928834940339568640004),(1278,21103076649220553042591711637287256068),(1279,69826169462825),(1280,114905475432540),(1281,1139539911093215405),(1282,14647124649581547143172),(1283,69825297080351),(1284,307042076882410848209233641476),(1285,1058466322579816604),(1286,7382310947),(1287,14647124667723489001476),(1288,436900846606327881),(1289,14351949740946371952644),(1290,1144037462735388731),(1291,1058467972921122988),(1292,118780540864369113610452996),(1293,128657827389637),(1294,16980279380),(1295,927841590474686518),(1296,960679252996409779283183140868),(1297,60480320806954),(1298,5503410211),(1299,382838407678042141),(1300,1071986469458256035),(1301,59379332751396),(1302,16711680054),(1303,69825498677327),(1304,46734747705364),(1305,50583239565331),(1306,981873240057274514),(1307,30789882683409),(1308,68725651234845),(1309,122060488810643),(1310,172881887401907211328697702308715813715972),(1311,14499523693536048365572),(1312,1053965466630742112),(1313,69825498619926),(1314,12080611380),(1315,563003285439995957),(1316,118780098097457755651620868),(1317,1040463),(1318,71938096822548198619160739),(1319,68725986779165),(1320,53332488478751),(1321,1116998264529788969),(1322,117111143178397),(1323,14757800599428658323474),(1324,4464440851153048338457),(1325,572010484292198432),(1326,71335294313373298058428578),(1327,200569863221943472370722406404),(1328,10256813081834014621720),(1329,671751),(1330,129207717552335),(1331,1144027566728003710),(1332,927840490963058740),(1333,8389042221),(1334,8389091373),(1335,314465182317976365259011702788),(1336,21104029974474776713742284939205853188),(1337,8388976681),(1338,4685972937716472815641),(1339,118479416146543790858043398),(1340,14228095060),(1341,6510313489),(1342,8523702334),(1343,16979918888),(1344,11275305000),(1345,548914),(1346,53332622811168),(1347,1342130966160039973),(1348,16913277052),(1349,810733705035440277),(1350,869298094726373530),(1351,117111142949015),(1352,382836758209249316),(1353,1062978718233223331),(1354,1843324),(1355,13422329873),(1356,869298094457921684),(1357,128657558904986),(1358,7121289988698977632404),(1359,252231819058339862),(1360,8781708645407252717738),(1361,62266837902638548465762450),(1362,1927017100693637863179502787624964),(1363,5503361059),(1364,8265069193209423577184),(1365,1342104577746755623),(1366,104466155413658),(1367,1144013272673927236),(1368,8560302678878136615048),(1369,120410080764061),(1370,959370087072440473),(1371,1071985918628962460),(1372,118761551470745),(1373,846777347407683748),(1374,68726725238869),(1375,1724175665335251888982071854546948),(1376,101553347939360401355178006),(1377,1765455589385273416),(1378,74961665934850261261656211),(1379,831925026245453431609464430617),(1380,1071985918628692124),(1382,8389361741),(1383,7822239241349198676025),(1384,20771398409923192490702219710784651268),(1385,14646948997100780822546),(1386,68726724976693),(1387,986391685037899923),(1388,5704753181),(1389,869299194237984938),(1390,129207516225731),(1391,1139516821349032106),(1392,103366442524780),(1393,7379517383580169338937),(1394,51682549882911),(1395,8523333679),(1396,69824491544601),(1397,5503377443),(1398,68725181480989),(1399,1139522868595876012),(1400,51682549948447),(1401,69825297268767),(1402,837759151493054619),(1403,1008911878036627541),(1404,8523571273),(1405,59929893904416),(1406,64080005230591513344573586),(1407,1144050659827318879),(1408,878300893853974677),(1409,9371954912317672497220),(1410,959372836119945369),(1411,1144052858850607199),(1412,175801389479963286017694367748),(1413,1121499673456353444),(1414,9372081025205491007614),(1415,1008908579635978298),(1416,117111143178387),(1417,8080597253820570157202),(1418,9298212955529252167804),(1420,869298094726373546),(1422,116560715472954),(1423,869298094457921700),(1424,918840439138066596),(1426,9408623197396797784227),(1427,128655746375772),(1428,139651399532582),(1430,76776087713450685401202812),(1431,837756402512601234),(1432,64382827035356422594650261),(1433,860290344910356643),(1434,8634076146023091626146),(1435,1613989),(1437,102265185853589),(1439,9371765743541136859193),(1441,1116998272919437369),(1443,1135035757481656431),(1444,58640023550306512717234322),(1445,122060489162949),(1446,584378731531770988046652268699),(1448,9297996782744386895935),(1449,589330793994154389098380648603),(1450,120410080755861),(1451,128655746392158),(1453,139652204838995),(1455,9298167936026860560442),(1456,918840439003750564),(1458,123709353795737),(1459,193139804765517460703086247940),(1460,864793395117137981),(1462,113811936993429),(1463,1053962722549907605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2448969,get4 s2448969 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2448969 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x79c0f4887b1131 0x2d1c3f586250b12 0x1dac3d188530faa 0x72c2da406b80d6) (w 0x11ac51b84f5127e 0x8963e4856704de 0x166c2d085b71555 0xaae1558009084e)) (q (w 0x278c27d82250fb9 0x29f42ea86251132 0x28fc49b42258622 0x314361837d0726) (w 0x2a9403a8867144e 0x244453e817304de 0x226423583110ace 0x1ac32282248833))) (q (q (w 0x109e322881c844b 0x130a035c06b044a 0x1a9415542258f52 0x13ac41042ab8d4e) (w 0xf0c2d0432f865e 0xcde1548337088a 0x1e8c2cdc30b0d7d 0x88451145a18efe)) (q (w 0x180c19782ab00b2 0x11ac1f786a5099e 0x1643c087a280b3 0x180a02cc53709f6) (w 0x1b0c1c984cf066e 0x7a40f3803b00ea 0x1684155c17308d6 0x79c31282ad00b2)))) (q (q (q (w 0x17542c481e503d2 0x16653e8899115a 0x1e1c53e85d50555 0x22b444c80590c8a) (w 0x1662ea85890c4a 0x91c22781511549 0x13ac44c809714fa 0x796489876511de)) (q (w 0x29fc3bb87050faa 0x1ac2ea80590c4a 0xf5c297828280b3 0x1e6c3118587154a) (w 0x186a141c8370e52 0xa0c155c53115b2 0x220a141c83714e6 0xcbe2a888670556))) (q (q (w 0x1e6c1418337918a 0x25c53987290ec6 0xcba141c83709fa 0x137c11243d788d6) (w 0x1f4414189b7044b 0x26da141c8530a6e 0x1ac2c982830c86 0x25c430d406b80b2)) (q (w 0x23cc293896f14e2 0x1b0c15383928507 0x135416f80750702 0x242424d816f014e) (w 0x18942ef85a19256 0x1ca42dac5cf0c52 0x1ea641b879b0ec6 0x7204dc24f0135))))) (q (q (q (q (w 0x130a42ec3cd127a 0x5942b8487b89be 0x220c36b88670916 0x14ac566489580b6) (w 0x21244b78895112f 0x1004539885d10f6 0x173c39487630f36 0x109c42986250bbe)) (q (w 0x1643e8806b0f52 0xd8c57640598b26 0x1ea621a845e80d7 0x28da4dbc64b102d) (w 0xf5a511c77b0606 0x188c2c485870076 0xf5e27e8097115a 0x13f404b88ad065d))) (q (q (w 0x231653983d7118a 0xee01e803b0b15 0x231601d88c5136d 0x16662de85990af9) (w 0x1b0c30182a90725 0x289e03a8381099e 0x1a251bc5c50f51 0xf5c19b4a7f845e)) (q (w 0x25c539803b115a 0x192c3c343378b32 0x2b36229857c9597 0x79c56cc5df0b11) (w 0x2b2c4628a8883cf 0x1e5c2938572918b 0x23e049808f0f1e 0x186c576c1490ae5)))) (q (q (q (w 0x220c369852d0916 0x150c2a288670ce6 0x100419b8835162f 0x16640f3803b115a) (w 0x23e583808f14e6 0x52419bc48b0ae5 0x19cc4fa861b0da6 0x2c6e2a185450a4e)) (q (w 0x23e462808f0b25 0x2b1a462c64b0f91 0x19cc58d88830da6 0x23cc04b85bf10ce) (w 0x150c2a285270b32 0x1f2c3ea88c50f9e 0x23c38287430eee 0x28da047c5930802))) (q (q (w 0x2452462c5c5003a 0x15ec25f84b7029a 0x9bc10141c38386 0x80e133862704ca) (w 0x996321853f02d9 0x1f3a133c23f0b81 0x994047457b8a7e 0xd2c0998a7e811f)) (q (w 0xdc448ac34d04cb 0x16862d0862894ff 0x79c01d88ad0b9e 0x126c2c28624958f) (w 0x234048878f040e 0xdec13288708123 0x24456389b6840f 0x1a240784091811e)))))) (q (q (q (q (q (w 0x5bc3018677014e 0x173c314892b0936 0x2b2c01d81e7136e 0x23c04882fd060e) (w 0x3c62988a388123 0x1616405826593fa 0x16824dbc065156d 0x17742ef88ad0076)) (q (w 0x122a2d0c08f0c4a 0x293c4fe4a398da6 0x173c4fe8628956f 0x79c2e78894958f) (w 0x20d42cc896f14e6 0x16843ac883b0e3a 0x24404785930802 0x246047809113be))) (q (q (w 0x1ddc3a187050b69 0x24604780910f96 0x2bba2d0c37f0c3d 0x117a2dac9151406) (w 0x122a577c4350926 0x59433986d30896 0x1f72225c56d0ad6 0x12d432289e3058e)) (q (w 0x1cf40e4824b0b02 0x149429485a1112a 0x22b42e1816d0896 0x170c57741c98b9e) (w 0x177c01d81c8896b 0x12d420089df0c4a 0x190c2e1801d143a 0x1a41bb861e8393)))) (q (q (q (w 0x225450a823f0f8e 0x112c29285290b42 0x1c1431285cf0bbe 0x1cf63e787770e86) (w 0x1f2a481c0151205 0x100432181c90e7a 0x2442e1801d096a 0x23e04780590b26)) (q (w 0x8cc26280cd0089 0x5d400e8115033e 0x17cc2f7864b02a6 0x143c0b48a6515ba) (w 0x28a41e4409189be 0x14dc56e888d142e 0x54e11785a8822b 0x2cba0cfc3871229))) (q (q (w 0x2b7458884cb16a6 0xf2629b81c98a1e 0x1e1c5398599162d 0x24420088211036) (w 0x164c02c808f0a6e 0x12d60f3803b115a 0x4542e9819f0c4d 0x174c1e4473d9382)) (q (w 0x26ec51e43c98c4e 0x288c3ed880b14e6 0x189c1e48a15165a 0x289a1e4c03b115a) (w 0x1e5a513c46b02e6 0x161c49d8a270a7e 0x1cf41e48623141a 0x22b401d81e7096a))))) (q (q (q (q (w 0x16404785370122 0x180a1e4c01d0b26 0xf242bd42dd85ba 0x16404785370122) (w 0x217426543c98b26 0xf242e3850f0a7a 0xf2602c808f0a6e 0x10d424983e108bd)) (q (w 0x23c1e484b58b8a 0x164a1e4c59300b2 0x200a2bdc01d10f6 0x29cc40d8787156e) (w 0xe1c4108a7f0b32 0x22b401d85cf0c52 0x196453588948e7b 0x206c3ee88211376))) (q (q (w 0x177c4568a230076 0x100439e86250bba 0x1cf64dd88848cb3 0x1bfa32cc6590f91) (w 0x1d0412781d510fe 0x504185800f00d2 0x202c4ac89fd0ff2 0x21fe1c382070f2e)) (q (w 0x16642e7896f1129 0x21fc4ef8a0d94e6 0x18a42e7859914e6 0x15fc542826690ff) (w 0x27640df818b00d2 0xc2c00786b10e26 0x21344088b5114ee 0xe1c103887f0f46)))) (q (q (q (w 0xec0f385cf0c52 0x10041bd8595115a 0x270448a400f8cb2 0x81a133c80b040f) (w 0x22b4506487f896a 0x21fc59681e70076 0x288c314838704ce 0x285425a86590802)) (q (w 0x12d41e4857b001e 0x3e2c98059011e 0x225411f8a5500d1 0x25bc2cc80970b9e) (w 0x1ddc3a187050802 0x18a41c3887e84cf 0x99c50a87c70e0b 0x196400787d50f9e))) (q (q (w 0x12d41e4801d0af6 0x3e2c98059011e 0x3a133c159098d 0xdd43ad400f8be6) (w 0x132c321815d00d2 0x170c00e861f0b42 0x23c25a800f0c8a 0xca2007c59300b2)) (q (w 0x4ec37a4059845a 0xe64288408f9526 0x621e4c19d072e 0x23c09c8235033a) (w 0x29fc438834b086a 0x220a047c3670792 0x79c1e4c867149e 0x1d9c39685430a8a))))))) (q (q (q (q (q (q (w 0x23c40784fd0f3e 0x207c325884b14e6 0x3c3e988571072 0x1cb455b86288af7) (w 0x212c27e879f0ece 0x203c2bd85cf14e6 0x20e440f864b011e 0x23e00788570fa6)) (q (w 0x24ec28883a50ff9 0x4542e985e50bce 0x18a425a8a7f10f6 0x45625a8a7f070e) (w 0xbc22bdc87b15fd 0x5dc598808303f2 0x276438982d10342 0x25641c387fd0616))) (q (q (w 0x196640f837b0c52 0x1b5c433848b121d 0x196237ac05b1106 0x21ec08a880f0af6) (w 0x164c04784b510c2 0x23e007801d0fa6 0x45657f864b103d 0x18a22bdc00f103d)) (q (w 0x125c46289c1033e 0x67c27a880e833f 0x15ec3f487d3033f 0x23c2c9800f022a) (w 0x122c0b2856e8cb3 0x220c2ef86d710ce 0x26ec2e7862500b6 0x212c29384fd14e6)))) (q (q (q (w 0x100441c81150cb2 0x1e7c3b3872d0b26 0x23c3f488570fa6 0x24457f4115801e) (w 0x45438280918a6e 0x122e2bd8593001e 0x122c407819f1429 0x1fa408a80910af6)) (q (w 0x3c3e98593011e 0x27fc2cd87fc811f 0x24fc3f4409190a2 0x16cc3e9881f0122) (w 0x3c047885710a2 0x3c322857a801f 0x23e1b888e8801f 0x97a007c5f3001d))) (q (q (w 0xdbc148822f03ae 0x45624a8a368123 0x67e024844d0819 0x6f2245c50b002d) (w 0x6f60e88a2911f2 0x2b222b7c7a100d1 0x142c1b5457b80ca 0xd4a1b5c43d033a)) (q (w 0x149c37f459b870e 0x192c39946598042 0x299444681390916 0x122e29b836b0a1e) (w 0x1664382c9bb1309 0x1acc39185430a8a 0x1bfc37580350112 0x24411f836b111a))))) (q (q (q (q (w 0x8bc0de8537142e 0x3c2458537142e 0x122e21a8a9286d7 0x1c4e41788eb1075) (w 0x14dc1b585c7142d 0x1d0e18d81e286d7 0x1d6e41789271075 0x67a3d0c49b0fc1)) (q (w 0x198425f85c10186 0x195c509857d0dc6 0x12dc0e284a1093e 0x20ec3f583d5113e) (w 0x67e398876b105e 0x4dc00a89870451 0x6f224fc50f14ca 0x2b7424f8733045a))) (q (q (w 0x97a0dec64b0a6e 0x14620e8c1d1045a 0x6f4007449f80fa 0x8f40f985ec837b) (w 0xd5430d8b5f10de 0x8b451481d10ba6 0x8a448b41d18522 0x127c2878137130e)) (q (w 0x3c56e806303a2 0xdac29b81bd160e 0xf2c4918940826f 0x1e0c38241bd887a) (w 0x1f920e8c7db0e9a 0x742114c80b1286 0x1d1c4c241d18e22 0x250c1af877b0e12)))) (q (q (q (w 0x8a42a1854503a2 0x8a630d86170b7a 0x18c0338b4d0279 0x132a116c50f15ba) (w 0x8b6287822d0162 0x14dc1b58137003a 0x8f62f38232826f 0x16042be8249065d)) (q (w 0xf542cc80970a9e 0xd437786b30112 0x35405c432f8042 0x8cc0c9816909ee) (w 0x17bc0ce81d30b22 0x4540348591065e 0x28ec29b8add003a 0x7429b811500d2))) (q (q (w 0x12fc0a689708173 0x1c443c1816987aa 0x64e2de8805100e 0xd435980891309) (w 0x127e0e98afc8467 0x186a27bc01f14b9 0x201c5af88eb0326 0x25ec3374193900a)) (q (w 0x73c34d869f0a33 0x6a4475889f0b7e 0x1d7c37f859907aa 0x20a439288350f2e) (w 0x67411e80168bdb 0x127c34fc87d047b 0xd5412585bd0466 0x17b4527861b0c2e)))))) (q (q (q (q (q (w 0x7fc2c884f7055a 0x10d41bd867c8467 0x143440b817f02ea 0x149c32c823d0a1e) (w 0x17b42a185450466 0x64c27b853703fe 0x282a0c9c591055a 0x8ce287850d0262)) (q (w 0x14dc00780b90326 0xcba05cc13706d6 0x1a451d85370d3e 0x13dc00e8537022a) (w 0x185c12582288327 0xf5c4b642298c36 0x1e5c2f6829b14d6 0x29ac47a432f906a))) (q (q (w 0x1c743f080970ce6 0x149c29587590f1e 0x5841978543149e 0x2d7c1198659047a) (w 0x7fc05c81930452 0x13dc29b800f0b22 0x132a05cc36b026e 0x143c28684350a7a)) (q (w 0x114c0a08a088327 0x165408a875b00d2 0x227c12487a30e62 0x295a08ac83b105e) (w 0xd0c19d866d0286 0x6b42c486230bbe 0x1804250869b0356 0x27cc4bd8a088453)))) (q (q (q (w 0x21342a185450452 0x1cc42ca84fb022a 0xf5440887a30ed6 0x20bc44f87130492) (w 0x1b7c2e041159076 0x67c3018a1308a6 0xab4114c29b038a 0x227c3898249022a)) (q (w 0x1dac417883b1022 0x7fc0c980b90e62 0x165429b800f0b22 0x2e609b801d06d6) (w 0x14ac3ac878f1309 0x4562a185450a4e 0x5a205cc5f30171 0x1ca441588370b7a))) (q (q (w 0x23bc30b861b0f36 0x223457e4137855a 0x18c29b836f03ae 0xf5415e84be82d3) (w 0x20ac41b87e7113e 0x29f2119c8ef0c36 0x1f843bd832f87ae 0x1244cf43438fce)) (q (w 0x236444186630daa 0x20ac41b83d50a62 0x16f430a879b0e52 0x1e3c299436b8b66) (w 0xacc2278603095e 0x15fc4ed857d02a2 0x8cc1a1836b0c32 0x8fc0ff84fb02d2))))) (q (q (q (q (w 0x75c57e416987ce 0x18e446806306de 0x149c296871d0229 0x28fc4bd41158466) (w 0x6ac55283ef07cf 0x227c1ea849f84de 0xc4444c8a7d1222 0x1e8c429882f1076)) (q (w 0x18c08a87310ed6 0x18e11f853702d2 0x20dc18d83d500f5 0x23bc4988b271056) (w 0x73c153833a80f7 0x227c33d869d150e 0x23d433583d7012e 0x1e6c394882b101a))) (q (q (w 0x14c427e85b30c2a 0x1e2c0f2882a82d3 0x5a60b489db11d6 0x20dc3c7871d03c9) (w 0x7fc03d816907af 0x8fc0eb807b855a 0x1d343c1841889ef 0x186415c880d100e)) (q (w 0xdac2bf89db15aa 0x159427b83430466 0xcba1a1c23f03fe 0x45442488350f2e) (w 0x45611f834309ee 0x11ac55283e714ed 0x29f4197c26f0356 0xf5448883111132)))) (q (q (q (w 0x20bc41d8811113e 0x1cc43b587a310a6 0x18e11f8063022a 0x73c0d486110de1) (w 0x23ac124866b0d3a 0x1e6c394882b113e 0x45627e8537111a 0x276c475878b03c9)) (q (w 0x14c408a83438b66 0x456156832d026e 0x2124392879703c9 0x45608a83d6826f) (w 0x1f9c4758a6b06d5 0x8cc1a185271056 0x4561eb81150467 0xf5448885b7093d))) (q (q (w 0xc4444c8a7d113e 0x214c417883b0e26 0x454398876b0f46 0x2e4007859103fe) (w 0x6fc124807a822b 0xf5c415889f11d6 0x23bc123816880f7 0x7fc03d891309d6)) (q (w 0xf5c11982ad07ae 0x16dc197407b83fe 0x29f444f83d51222 0x204438983111132) (w 0x1e8c429882f1076 0x45403d87310ed6 0x2e4007859100c6 0x16cc476859e80c7)))))))) (q (q (q (q (q (q (q (w 0x97c5b0821f103a 0x19c29b836f03ae 0x456325881c80f7 0x4dc2a185450e79) (w 0x166404b8115822a 0x1e6c3b187290fce 0x1e02119c23f02d3 0x8ca197c5370baa)) (q (w 0x1ee197829100f6 0xd0e109831b1039 0x74c26580d9009a 0x1f9c535811486d7) (w 0x5c14681f106d6 0x4e43788069085a 0x223428686110266 0x166404b807b0a1e))) (q (q (w 0xcbc3cd87630e52 0x7841a1407b8a6e 0x2d9402683f30b16 0x15141e441159056) (w 0x25c08a81370a86 0x1d8c394880d0b32 0x75c19781158f36 0x188c53e4137847e)) (q (w 0xd5412f821f0b3a 0x16cc48984eb037e 0x8fc148813702d2 0x7c62c8885d00f6) (w 0x4540e989070de1 0x45658885370b22 0x29b408a82951039 0x2954034832f101a)))) (q (q (q (w 0x20345368168822b 0x1674198878282d3 0x13ac2ea81e514fa 0x4540b485b313b6) (w 0x21742c8807b03e2 0xc6c197881c80f7 0x456033813700ba 0x6fc08a832f0465)) (q (w 0x143208ac5b10afe 0x17d408a85d108b2 0x1ee29b859100f6 0x3a08ac36f01a1) (w 0x18e03180b900f6 0x2aac2db82410afd 0x24140d881ef0712 0x19dc35286a71156))) (q (q (w 0x11ac1f783ed02e6 0xc4444c8a7d04de 0x214c4178b4700f7 0x13ec031876b0f46) (w 0x2e4007859103fe 0x2462e3809080c7 0x214209bc3d50ded 0x18c42b80b9065e)) (q (w 0x2354225882880c7 0xe1c2bd8a7e8173 0x24431286290ba6 0xa0a0b4c063001e) (w 0x1d5438c882909fa 0x23120f2c8250f16 0x192c40a41f1892a 0x3c2c881e50467))))) (q (q (q (q (w 0x9920f2c2ad00c6 0x1d443c387150b32 0x18a43258803102e 0x200a120c23f0b9e) (w 0x2a5c01d85bf13fa 0x227c014859911d6 0x18a4325881707aa 0x90403481410b9e)) (q (w 0x18c007859103e2 0x1612120c1e502d2 0x166447585bf0506 0x29b455b432f8c52) (w 0xcbc41a88070687 0x22b401d862913be 0x7942e782410b32 0x7960b482ad00c6))) (q (q (w 0x1ac44268a110b81 0x18a44108a770c96 0x20442e7889f0492 0x1e8c417883b0e26) (w 0x16440b481e50ed6 0x5a62ca8063001e 0x7961c382071029 0x180c120c2b70975)) (q (w 0x1ac0e288f51426 0xcbc32587dc865f 0x227c4758a970492 0xdae456859907aa) (w 0xdac1b7c989102d 0x7c431481e50076 0x2e441241e58b22 0xcbc14187e48173)))) (q (q (q (w 0xf5444f88eb0492 0x277c05c836f0b32 0x22b404b803b0b9e 0x146205cc59103ca) (w 0x170436f86e51426 0x7340e2819f08a6 0x1c4c3f583d5113e 0x1dac3d1882f1076)) (q (w 0x16440ff80b90e62 0x1ac56340b98b2a 0x20943ef859914da 0x1c643aa878b100a) (w 0xcbc13287da833f 0x2a5c01d86290b7e 0x227c014859911d6 0x88a0e6c5cf07aa))) (q (q (w 0x53c0a282c5038a 0x18a453b89fd0d4a 0xd6c2cc894314da 0x201c3f081e58536) (w 0x7343ac878f0e3a 0x67e2ca819f0b9e 0x1fac44f82490451 0x20bc41d87131022)) (q (w 0x16540cf87310ed6 0x16440ff81690172 0x7205cc063001e 0x1a41a48a55011e) (w 0x115a047ca7f0ade 0x23c2e281f1003a 0x81a0b4c5910122 0x1644119419f872a)))))) (q (q (q (q (q (w 0x18942ef8894839b 0x1e2c41487550b9e 0x166453589bb0e32 0x5a43ef81cd1052) (w 0x164441780b900c6 0x14ac5384169801e 0x192c4148a4f156e 0x29b42e78629102a)) (q (w 0x20143c587550e32 0x164441781690b22 0x23a0b4c063001e 0x2acc43c408f8122) (w 0x1f720e6c01d13ee 0x3840f087d90066 0xfcc4c1858b1302 0x2602103c3870f5a))) (q (q (w 0x54c034422987e6 0x186c2d885330282 0x13ec48a83550c32 0xe1c0f88565095a) (w 0x2341f9840a82a7 0x29ac0a9408d8126 0x1664456808d040e 0x138c31286290ba6)) (q (w 0x2a242c881cd0986 0x18c00781f1011e 0x115a047c1690172 0x2e40078591039a) (w 0x10f455981bc8127 0x117a103c6eb02a7 0x8ce2e284350bf2 0x10d4070878d00d1)))) (q (q (q (w 0x4ec4b38983155a 0x260a103c387040e 0x2884339826582de 0x45c26542839036) (w 0x13e419289c10772 0x164414a82330986 0x81c53582828467 0x9cc456803b0b9e)) (q (w 0x18a41c389df12be 0x73411986250ba6 0x3c2c88629070e 0x24c0b480b900c6) (w 0x1e341c241cd811e 0x1d843b68233030a 0x4ec4468aad069a 0x174c1c3895f0e46))) (q (q (w 0x21740a986250c52 0x2e4031800f039a 0x722047c08f0126 0x132c06d88790aea) (w 0x79440140938986 0x24c32585cf0fba 0x22b401d808d10ba 0x7c431285d30b2a)) (q (w 0x18c0b480b91512 0x7943f24093811e 0x78401941cd9016 0xfcc4c1858b01c2) (w 0x5bc0e841e596a2 0xd0c3ed8a6b1306 0x22b43148599039a 0x20820e6c5cf0076))))) (q (q (q (q (w 0x217422b81cd03ca 0x24c4ef8629070e 0x1654031800f0b22 0x23e04781690172) (w 0x1862049cb470c49 0x16fc2bf80b9848e 0x73648e882a82d3 0xe1c3fd80331039)) (q (w 0x18a43a2889303c2 0x22b404688990b16 0x173c1f9898301c2 0x129c30141cd839a) (w 0x18c04781cc83a3 0x31a031c00f0b22 0x2bec0e2840d020e 0x128451f80570912))) (q (q (w 0x23ac25b84bf0b82 0xec45683d5113e 0x23ac1248a19011f 0x23a083c8ad113e) (w 0x219c50c86850dce 0x2a5c124866d0cbe 0x28741ea889f11d6 0x11bc2ef816d0a8a)) (q (w 0xec45685950c26 0x23844f2408f93ca 0x14fc414408f811e 0x202c14d87e482db) (w 0x190c2c8808e839b 0x2d4c1ba8b3a811f 0x132c21a85ef0a7a 0x143c286861f15ba)))) (q (q (q (w 0x14dc04785c3003a 0x1602047c063001e 0x200a0f2c6031492 0xf540f241f18c8a) (w 0x73641487e5039a 0x1ac40e6810713c9 0x184c0f88a770d02 0x173c4ef803b115a)) (q (w 0x280c2bd41078c52 0x18a42e983870b6a 0x165408341cd8c4a 0x26dc50e85c30b42) (w 0x73432186250ba6 0x71c03441078b22 0x17e42f7815d0f52 0x74083861f0996))) (q (q (w 0x23c031800f0b86 0x2474321816c811f 0x3c2c880631056 0x109c0314107811e) (w 0x1e1c03d408f811e 0x1754322803b123a 0x7fc27d8107011e 0x37a007c00f00c6)) (q (w 0x6455440638036 0x23e13d834c80f7 0x5fc09988790479 0x1bcc11b899306a2) (w 0x20c206fc88d15ba 0x208a083c59111d6 0xca4379416d801e 0x16942658b110a7a))))))) (q (q (q (q (q (q (w 0x2b7400e81c90be2 0x71e28684350a1e 0x1af2045c08b1061 0x23bc27582470a62) (w 0x1dc442a84fd0afe 0x1cd43d3883d01be 0xab4196800f10b6 0x2b820e4c16d06ce)) (q (w 0x1af20e6c5930636 0xe9c477844f0a5a 0x213c30c857f048e 0x1dc442a81cd044a) (w 0xab41b381c901be 0x216c0b687350f4e 0x6d20e4c32d001e 0x2abc0e583d10ac2))) (q (q (w 0x4dc41885910fae 0x1dbc39a87a714d6 0x4de47784fd0fda 0x216c3b881071619) (w 0x6d62e2848a820f 0x37c56e89c10de6 0x14cc47740df911a 0x159430c83630ca2)) (q (w 0x159c39a87a709f6 0x175c3ba41cd9062 0x7143c089bb0b3e 0x213c1d383d30afe) (w 0x1dc419687350f4e 0x20c442d88550ace 0x16442868423039a 0x1dc442a8b0d020e)))) (q (q (q (w 0x5b40e487ed01be 0x242206fc00f10b6 0x16041e8820d054e 0x185c3b787d70386) (w 0x1cd43d3835d11ea 0x213c41e8a4f09fa 0x164418d808a820f 0x5b2045c355020e)) (q (w 0x22c3f641c38c96 0x213c29389430c36 0x216c0b6883d0386 0x22e00780df1026) (w 0x1d04185874b1001 0x139c55c41c98fae 0x71e43c81c6839b 0x167c1e083330c05))) (q (q (w 0x19ac36483b10096 0xe9c30c86170a56 0x1cd43d3877110aa 0x796427885b149e) (w 0x79425a837b038d 0x217453984cb01b6 0x164c3eb8a150802 0x37c409885b02da)) (q (w 0x3c0e1808b095a 0x71c1bc819283e3 0x132c06d86bf10aa 0x37c42d816d0636) (w 0x3c0f8885d0116 0x1dc41168192838f 0x71c3f68ad50b62 0x37c409808b10ba))))) (q (q (q (q (w 0x5b4322800f10b6 0xba40b181468117 0x20041c382fd03d2 0xab429b8a8d069a) (w 0x8f437940df86ce 0x4cc09d8879037a 0x37e1b388ff01be 0x37c3f68303026d)) (q (w 0x2174477856d10aa 0x3c42c883d0a4e 0x37e196808b0a6e 0x4de0a9889b0de5) (w 0x186430b852b0d79 0x120409b877112de 0x29cc588856308f2 0xab41b388ff10ba))) (q (q (w 0xcb429b87350f4e 0x26f44d04137909e 0x16f42df8581113a 0x1fb40e58303127e) (w 0x213c06f84ad026e 0x1cd43d3816d0386 0x216c045853710b2 0x164c200800f0fae)) (q (w 0x149c083861a81bf 0x41e4278813107a 0x1a43ae829300b1 0x12d443c81bd06f6) (w 0x72426581e501b6 0x1f04183885d14e6 0x285408384ad039a 0x37c409816d0c96)))) (q (q (q (w 0x21642c987d70802 0x166007885b0116 0x20f442e85750985 0x20c40458537126a) (w 0x37e00780590b22 0x1fb2083c1bd0de5 0xd5405b82bd153a 0x227c30d84bf037e)) (q (w 0x215209bc52707aa 0x2c444ec81d3020e 0x41e18d88df0d7e 0x2004189839505e1) (w 0x29ac510888103d6 0x1d1425381e101c2 0x1fb459488f11306 0x1dbc39a87a7020e))) (q (q (w 0x213c09b883d0a6e 0x1d3a083c85b1062 0x129c05288810362 0x1a3459489830e8a) (w 0xa6c53586031442 0x204c4b784570fda 0x5b409b883d020e 0x20c406f884f10ba)) (q (w 0x13ec42d80590b22 0x3c3b787350f4e 0x5b2007c08b0a6e 0x23c2007c00f0c8a) (w 0x56c16840598c02 0xb6c2c4408b82b2 0x34403440a58c4e 0x37e15b858081a3)))))) (q (q (q (q (q (w 0x19d2083c69d039d 0x13b419080d50336 0x10b421883fe826f 0x54e30084b8828f) (w 0x1ec20adc4e70985 0x15f20b6c7db060a 0x132a0c9c57f08e6 0x21dc16a41bd96aa)) (q (w 0x172411e87328387 0x10d421e850f16a6 0x71e2f1819d0b4e 0x71a07cc43d01f1) (w 0x3c31d800f0c56 0x143c59d84ca838f 0x200c31986188393 0x71e2f981c6839f))) (q (q (w 0x73a0f2c6090ffd 0x18dc0e388210dc2 0x1afc40e41f1801e 0x1644304832b1042) (w 0x132c26180d909f2 0x17cc00e8639038e 0x7c60f8800f0c6e 0x84440b877d1035)) (q (w 0xa840f24207964e 0x204441d849b0c06 0x18e40f88207044b 0x7c60e3800f0c6e) (w 0x5400c88e10ddd 0x81e2e985eb002e 0x214a116c7870ee9 0xb8430142338422)))) (q (q (q (w 0x9b4116427b8b16 0x1434211859f035a 0x5442d9832d0f02 0x23bc2758913048e) (w 0x1d94477802b089e 0x207400786371042 0x162a0e3c1f1038e 0x11a42cf41f190d6)) (q (w 0x23d410f86cd0b3a 0xd540a882470696 0x16cc489802b089e 0x87e477876509d6) (w 0x71e007862b038d 0x71a116c08d0f15 0x81a0e3c00f0c76 0x21e40ce42078bd2))) (q (q (w 0x129c2a0886a84db 0x126c485880e8507 0x4cc17242db9072 0x18ba170c50b10f2) (w 0x60c09042e58636 0x66c2bc431382f2 0xcbe0eb8aba8653 0x1ff21a4c44f1599)) (q (w 0x1fa216dc60905b6 0x175441e436b85ea 0x1e743f64375906e 0x20f41ba8654874f) (w 0xf544184375906a 0x9fc0fe43b1907a 0x21244ff87f884ff 0x1fc21e0c84f0f9e))))) (q (q (q (q (w 0x181c401882311ca 0x180444882d08793 0xf2632483c887a7 0xf241ebc6491035) (w 0x6921e4c6470c0a 0x16b20afc15f02f2 0xb5a0d2c27d0486 0x13c43c44243837e)) (q (w 0xf9e253861c84fb 0x7b62eb81ed0b11 0x28d21f6c3250cfd 0x21c46843ef82ea) (w 0x102e1568b4287ff 0x1d3a0e0c3030381 0x204551440d8536 0x109e31084f48833))) (q (q (w 0x1bd21abc9f906ad 0x27e4538444b93f2 0x117e2ed866888b3 0x64a062c0c50971) (w 0x5c01044699466 0x6400b86ee88e7 0x642394489802a 0x2bdc30b4473802a)) (q (w 0x125648587f08917 0x24c41e9449f8936 0xf2416d43d38c06 0x86413b81fc85b7) (w 0xf2440f4277843a 0x18a44f983428943 0x212c3b3879f0e5a 0x215a278c49b1496)))) (q (q (q (w 0x2bfc41c84f10c8a 0xb6c42c880f0942 0x1cbc51642db8792 0xe1c2e9895e8793) (w 0x205a250c6290c4a 0x23021e4c7dd0792 0xeac0f144f194a2 0xfd42c343ab8752)) (q (w 0x13de556823a89eb 0x26c0ec825915ad 0x2d407d85148a17 0x4ec1b882c9086a) (w 0x9b40328a7e8593 0xb6c1808019075e 0x9b621e83c90c1a 0x14662f382351541))) (q (q (w 0x1464303826d0e65 0x9b630682db0792 0x3ce06580f30169 0x4ec05a80fb1119) (w 0xb2c47f8a1681f7 0x3ee09d80f301f6 0x1742e2843513a1 0x9b43b680fb1616)) (q (w 0x146430383230122 0x3ee30682db0792 0x17602e843512cd 0x3cc02e82c9111d) (w 0x9b409d876d0a16 0xb6c303851901f6 0xdc202ec3c90c1a 0x5c09c8351036a))))))))) (q (q (q (q (q (q (q (q (w 0x8dc28c8aa10bca 0x3cc302805c81e7 0x17630682db0792 0x24a079c2a50cad) (w 0x3ee42d8093960e 0x126c07d852707a5 0x21242d9884c81f7 0x23cc41040fb81f6)) (q (w 0x174191881b01f6 0x18141ba83c90c7e 0x2c5442d40fb80ba 0x9b637088f2836b) (w 0x17430381b50782 0x3ee30280fb0c7e 0x20dc302891f1079 0x192402e80fb106a))) (q (q (w 0x3ee12e838480bb 0x20720dac25903bd 0x16cc11941df8622 0x1f9a12ec61b0c32) (w 0x23c1a842c98b66 0xb6e0fa821a811f 0x1e6c4424323851a 0x1fa1bac7290ec6)) (q (w 0x223411882270c22 0x93412b834a844f 0x191c02e4231852e 0x95e30b885a80bb) (w 0x21c04283e50a19 0xf06515882a852f 0xf021e4c0651389 0x171c2d443c19226)))) (q (q (q (w 0x13dc1a9450b845e 0x14664fb85ae89ef 0x620d1c2670345 0x48a133c5590ab6) (w 0x16cc42b41238346 0x12642ff41a390a2 0x150e56284c28933 0xa4410e825b0bfd)) (q (w 0x15be10f86f08ac3 0x15d642f82c10591 0x12622bcc0d905ad 0x3ec1c283c90512) (w 0xea409982270696 0x115c0e485eb010e 0x21c21f80830a1e 0x71c31b862b0a1a))) (q (q (w 0x15ba07dc63b0c0a 0x122400b86a3011a 0xd2c0da8b24811b 0x1044034822b0ac2) (w 0x464046842d08e2 0x132c26189e90236 0x4cc44681c709f6 0x1434287813907ca)) (q (w 0x18b430286370c56 0x3ec2878139040e 0x27dc30284570c56 0x15d2046c62b0a1a) (w 0x1b6c59381cf0c2a 0x132c05b88210c12 0x181431b8457011a 0x18ec315850d13ee))))) (q (q (q (q (w 0xa440eb821c811b 0x234302881e81f7 0x7c2046c6390c76 0x161c05480ef08ce) (w 0x260c3a288f1080e 0xb840f140a987e6 0x7c62a184ca836b 0x1fa103c2750bfd)) (q (w 0x16c411e81e303e2 0xff439f8821039e 0x18dc2ad8457036a 0x2342ac85550c0a) (w 0x73e30487f0836b 0x205411687150152 0x2a60da83cd0a6e 0xf8c2d5845b040d))) (q (q (w 0x9ac1a041b593ee 0x2a631d80a883e3 0x285a103cb4b0391 0x21e45a9422d8a16) (w 0x14342878435025a 0xe6c1d5426b95ba 0x9ac116820684eb 0x23604680a90bc6)) (q (w 0x15aa054c4e70989 0x222a103c44f0892 0x89c38743318662 0x56e0ad86d88757) (w 0x1e643d643c9811a 0x13c1e343e58f5e 0xc64027832287fb 0x101e31d81e28647)))) (q (q (q (w 0xf3431b84151041 0x20844ef821e8823 0xcc220ac3a9103a 0x167c3f887b30666) (w 0x208440185b309d6 0x182440f89cb103a 0xf22199c4230663 0x4e40f143c98c56)) (q (w 0x18ec20883c88893 0x293458983708793 0x89e11383ab051a 0x14424981470835) (w 0x78c1d5822706e2 0x23458881cd0a1a 0x78a0a3c50f0272 0x143c09c81470752))) (q (q (w 0x244c08386a8828f 0x1e042cf85d70442 0x7fc2d88821103a 0x14411f829104be) (w 0xdc40d481d50456 0x11dc040841b00d2 0x51c2488297085a 0xab430281c70c6e)) (q (w 0x2c440e6850d0846 0xf24196808d14aa 0x181431b83310c56 0x18ac2868423039a) (w 0xcca028c3c9011a 0x1442f585e90892 0x143c28686050c6e 0xf2404681cd0c56)))))) (q (q (q (q (q (w 0x107c107867080a3 0xb5416789950982 0x273c304837103aa 0x12441f081c7166a) (w 0x1434028843f08ee 0x18141e4808d0c56 0xa4400d8952820f 0x51e034813d03ae)) (q (w 0x4c41d981d3030d 0x10fc0438085028e 0xb443a0871e828f 0x181430481470656) (w 0x10fc042808d07c2 0x2dbc263841316de 0x143c0e68051020e 0x181404681c70a1a))) (q (q (w 0x14631d83c90c56 0x21e40348289081d 0x20c31581c8820f 0x8f20a3c05105c2) (w 0x41c098807f127a 0x20c59d84b5098e 0x2b742f182e1079a 0x51c315850f00a2)) (q (w 0x9ac0f1408d811a 0x21d4046862b0bc6 0x1052028c63b00a2 0x23631b853709f6) (w 0x41e0b181010885 0x149c2b6896f1202 0xf4130881b044a 0x205c461892b07ee)))) (q (q (q (w 0x14404685370c6e 0x14440b408d8c76 0xe0415189088263 0x135426b80ed01de) (w 0x127c58e87110fde 0x23417089df04c2 0x4c430480510a6e 0x126c24a8802811b)) (q (w 0x18ec0464147902e 0x1fe4486880a811b 0x15b42318106830f 0x230c4958a630ad6) (w 0x149c24d896f1202 0x83e01c868a820f 0x12241e68a010835 0x71c24d8935096e))) (q (q (w 0x5c00a8045007e 0x1a8c32c805108e6 0x1ec02885370c6e 0x23400b8267002a) (w 0x236302855b0ab2 0x1c2a110c54115c9 0x193a01cc03d0072 0xf6339888101da)) (q (w 0x2082112c24f0475 0x18dc098881b04da 0xf40768a9e8263 0xf633588f50cae) (w 0x7f2076c63b0261 0x89e1f68131836e 0x178c443822f142d 0x9d411dc08d01da))))) (q (q (q (q (w 0x10ec4b085ae847b 0x23411d8631047a 0x18ec0a3408d81da 0x1463048051011a) (w 0x23609481ad0681 0x1eca028c63900a1 0x1bc2076c7c9060e 0x8ee00c8015002e)) (q (w 0x208a11ec1290445 0x283c299423f80a2 0xacc1b186030cd6 0x159c47784eb0692) (w 0x266212fc913038a 0x13c13e811d05de 0xedc1684261864a 0xc944598261064a))) (q (q (w 0x7cc10c4261809e 0xee2133c0fd03a6 0x20c145821b031a 0xbb40fe418d810e) (w 0x6360c6821b0772 0x44c0fec59104c1 0x1a4147818c8227 0x63605783db06f6)) (q (w 0x1c6c07e828b05b5 0x2bc0c6841d07f2 0x32c06a811104ce 0x9840898325009e) (w 0x9dc165867c815f 0x19d407b804f0306 0x44c19280af032a 0x3f400f869681fb)))) (q (q (q (w 0x2bc042819500ee 0x1de2c88113009e 0x158a057c1990ce9 0x10a07ec55f00a2) (w 0x124c32d841b07b6 0x1a4192804f052a 0x10e192804f01f6 0xc9402782270435)) (q (w 0x3540cc899a8223 0x10a03bc077064a 0xa5410d83ed036e 0x1dc192804f0b22) (w 0x196a021c1fd0196 0x10c1f4829512e6 0xe7c1784043864a 0x35621985a680ef))) (q (q (w 0x772089c65514cd 0x63610d8219051e 0x13320c2c18501f9 0x145c41d41dd87c2) (w 0x7f637d8845109a 0x186c223814312e1 0x147440b42278c2e 0x126c4c642619042)) (q (w 0x9ae1ea882e84cf 0x9b642285b31081 0x1ffa13ac77110b5 0xd14401427793aa) (w 0x2d6c028826684fb 0xa2624d883484cf 0x180a145c0a10c05 0x1a1414580c7056a))))))) (q (q (q (q (q (q (w 0x92c0a684510cba 0x12744a78617096e 0x1e4c02887a68517 0x14430487f6851b) (w 0x45618d8114851f 0xa5e41e852710b5 0x17f432d81310439 0x48c0428083078e)) (q (w 0x48e274804f064e 0x23cc30d8a2f15a1 0x18a44d9838f12de 0x22401a80210cb2) (w 0x5400b80190d66 0x1d0c16b41318aca 0x12cc0df82bd14d2 0x12dc25f8355016e))) (q (q (w 0x8432c83d50c36 0x159400a80170032 0x1b3c08a8a16856b 0x26ec52786c514d2) (w 0x78c44185370a76 0x16f404b886706ae 0x186c517823b0496 0x22401a88ef0c2e)) (q (w 0x6400a86dd0d66 0x220a08ac9b3002e 0x14ac296886702d2 0x22401a89b3022a) (w 0x5404b85dd0d66 0x106208ac0170032 0x6400b801511ba 0xb5e32481e2857b)))) (q (q (q (w 0xb6e24b8591083d 0x1e54325895b00f5 0xa5408842e180a2 0x44638d810d062e) (w 0x1443ca80bd00f5 0x164408842ed943e 0xbb449682e10912 0x1c6c08683170c96)) (q (w 0x28bc221856c8223 0x14ec28d89bb05c3 0x4fc0aa811c85db 0x1c8c1b6834d07de) (w 0x2f4496832505da 0xa640b889590d9e 0xe1c1398b49143e 0x13ec29d88b50c4a))) (q (q (w 0x5401f80350e36 0x4445338019002e 0x63205ec64b00f6 0xb5c01f810d038e) (w 0xc9453480bd0d8a 0x5c00c8015125a 0x5446e8b48823b 0x4445338019002e)) (q (w 0x23d209fc64b00f6 0x6fc15f83610b32 0x177410b89bb0ce6 0xa54322800f0d46) (w 0xfc0448035021a 0x2f436289ab0d66 0x26d400c8015002e 0x299c09f8a1f0532))))) (q (q (q (q (w 0x192c03d82d70222 0x1ec0888112817b 0x29a408e80bd0c96 0xbe409f872a817b) (w 0x5c00a8a69017a 0x2f616b85110032 0x192c03d87690569 0x10c24486450d46)) (q (w 0x4544374113817a 0x10c24481130d9e 0x1a8c09f8a1f03fe 0x6400b80bd0c8a) (w 0x1ec0888a67002a 0x239450f41138c96 0x1ec0888a67027e 0x68433e41158c96))) (q (q (w 0x18a4098838713b2 0x1a8c09f8a1f0636 0x1ec0888a670c8a 0x1b3c1b381130c96) (w 0x5c00a80bd022a 0x444533853f0032 0x1e5205ec64b00f6 0x2f40f14111863e)) (q (w 0x44e0e28a04817b 0x299c48e84cf1131 0x5bc2224115880e 0x4761f989830b16) (w 0x2d9a098c4df1561 0x2242a88a4b099e 0x6400b80150d66 0x2f4481840714ce)))) (q (q (q (w 0x1b3c25a819e827f 0x47421386c50912 0x22420c8a690946 0x6400b80150d66) (w 0x45411d840714ce 0xe1c16b80bd1206 0x4fc2e786290c16 0x129416b840714ce)) (q (w 0xf340114115894e 0x8b409881c90912 0x14fc362807b001e 0x8ec34585370a8e) (w 0x137426a85d30bbe 0xfd427a889909b2 0x1acc01f8035114a 0x2f448182d7008a))) (q (q (w 0x5400b840714ce 0x2608a80090032 0x101c533842714d1 0x1b3c16b80bd1206) (w 0x3e00c8015002e 0x18a418f85370e0d 0x10644ec8387027a 0x6400b80150616)) (q (w 0x1cac2038a67001e 0x3e00c8015002e 0x195c2228ad90ced 0x2ba4301829d053e) (w 0xc5420c892d14d2 0x24525800f072a 0xd438d810d0e56 0x5c00a86b30112)))))) (q (q (q (q (q (w 0x240c2038a670032 0x1632004c115017a 0x3e2e785dd08d6 0x162a011c1150c05) (w 0x2f448181e907ea 0x39c174403f8012 0xfc32b86770722 0x1b3c2ef8769125a)) (q (w 0xa94151893b14d2 0x3c01182990542 0xd400482fd03d2 0x5c00a86b30112) (w 0x240c2038a670032 0x2616b8511017a 0x5c00a84270d9d 0x29a405e89030032))) (q (q (w 0x79c533400f85ae 0x8e05e8903080e 0xe4c361854f00e9 0x5c00a86b3006a) (w 0x24ec0b9832d0032 0x101c53386230046 0x2422011c0bd1206 0x24010892b05be)) (q (w 0x8c00b8019002a 0x59c58488c2806b 0x30c0e0892b0936 0xc54534892d128a) (w 0x177c01a872b0832 0x4341c380230c4a 0x299c35980890e36 0x144405e8903080e)))) (q (q (q (w 0x54004802105ae 0x442004c0170032 0x18a429b850b142e 0x189c53e85d30476) (w 0x262038a670012 0x1cac15e864b00f5 0x24367800f1112 0x144400c8017002a)) (q (w 0x299c05e890305ae 0x81c25b4009880e 0x2600481e2801f 0x131a00ac5b90c2d) (w 0x21c1d7401781b6 0x861ee84c28033 0x8e31282730c51 0x194c51f83bd0975))) (q (q (w 0x208c0288818806b 0xafc0a689fa807f 0x1160e2800706fa 0x1d6276804f05b5) (w 0x144a03dc0db00d1 0xec45814089825a 0x20403f8008817b 0x27641bd80d080ff)) (q (w 0x3ac38140818636 0x1f603e807e8187 0x210a03fc4a31215 0x22068c8590e06) (w 0xe641a540e78732 0x177c1c586268223 0x47611b8350822b 0xd32096c08b0341))))) (q (q (q (q (w 0x5fc1d741319382 0x176209ec3510696 0x11ec2d6413f8746 0x21400c41678b52) (w 0x17942f380088033 0x33e067807c82e3 0x27bc29f80510fd9 0x63632589e282ff)) (q (w 0x67e4c980f912a9 0x16ac0d0c5b30fa1 0xc042b18481068e 0x16c4028850d0a26) (w 0x70421a81a08383 0x27041b687d50c32 0x278c50a87c706aa 0x1f420e0c18d00a2))) (q (q (w 0x173443c87d5043e 0x1f5a0e4c3950eee 0x67c3e88051123a 0x70454681330392) (w 0x1f1c1ca853f09f6 0x1f144f187c3142a 0x6343e780510fae 0xbc413c81f8833f)) (q (w 0x67c00d80f511ae 0x14450a87c7072a 0x1eac4f187c505e6 0x6e0c687c3060a) (w 0x182407087030fad 0x1f340fc80f585e2 0x70613c80f4833f 0xe5400d82f3033d)))) (q (q (q (w 0x3d20cfc9e30f8a 0x1f340e0819f0376 0x1f144f183950036 0x4941a740f585e6) (w 0x146c30d850306aa 0x128c07a8adf0faa 0x278c3e283950a72 0x6c3e6818d0f9e)) (q (w 0x1f1c3048a148037 0x6e0c687c50036 0x1f207ac1a505a5 0x230441f40b5816a) (w 0x67e520884e831b 0x131c54d83e10a79 0x36431a41a58986 0x5240a8856c8377))) (q (q (w 0x41e01181068383 0x72630b84af0af9 0x78e28483590851 0x213a0f3c49b117d) (w 0x3bc4954207852e 0x13c43140ef8a92 0x27604e807c842f 0x1f2058c0b100f9)) (q (w 0x32c03e413b8276 0x336066807c8197 0x1f209ac13500f9 0x34c03e412f825e) (w 0x34e2f381b480fb 0x2a42091c6490245 0xa2c49441b58c02 0x8b60b28190843f)))))))) (q (q (q (q (q (q (w 0x27c211dc5991309 0x6d455342798692 0x192440141b5838a 0xad60b786288517) (w 0x22ba15ec2b30c31 0x181c13b42d78bba 0xc1c17d82db8346 0x1eea16fc7d50f7e)) (q (w 0x181c0d142ed8b66 0xbb417d830713aa 0x208216fc2df0342 0x24642c042ef8dc2) (w 0xc560dd80d9037e 0x2218bc91f1099 0x9d2193c39d073e 0xbbc31d864b062e))) (q (q (w 0x19240d1431790a6 0xbd418182da8657 0xbd62d9882a85b7 0xb22198c5b3106d) (w 0xb6e18b81a105b6 0x2bca177c64905dd 0x1e6c11d43338aa2 0xccc1a2c5b30b7e)) (q (w 0x126c1e9853103ce 0xc54198803911a6 0x212201cc60904ea 0xbcc01c43158b66) (w 0x68c17e827705be 0xb6c18b81a105de 0x16cc2df83748073 0x87e28e821e84ef)))) (q (q (q (w 0xb6e23e84770a19 0x26e2134c35504d1 0xcd409342df8a46 0x140c0b180a711ea) (w 0x7042b68a7b0c06 0x186c12584a309ae 0x9b4053c5390a36 0x16f4309812780a2)) (q (w 0x58e325831511c6 0x7064b78a5f0ae1 0x19cc29686d3066d 0x1c40e085450476) (w 0x52430d41c1812e 0x7040b2823b0a5a 0x16f42d985bf0f36 0x9d4038840111c6))) (q (q (w 0x192c18a861302c6 0x33408f41c18076 0x11bc4e3856a823f 0x121c13a858700a2) (w 0xc5430982d707e2 0x1b0417f810e85df 0xec2c386270806 0x68401c88e6862f)) (q (w 0xc5c2e985ff052a 0x186c2b9814d090a 0x71c296818f149e 0x14ec2a2826d068a) (w 0xec30688e30b62 0x25c2d982ef0f36 0xc5417a816304ea 0x63e0e086130c96))))) (q (q (q (q (w 0x25bc31482650689 0xbbc0b18275031e 0xbd401d88e30b66 0x704309864b062a) (w 0x6861328628831f 0x238c1a281c105ea 0xc544b782750076 0x9d416b86130c96)) (q (w 0x58c0e0861305ea 0x70447082f482c7 0x1da44b5833084db 0x186c16480bf029a) (w 0x9dc29689bb149e 0x16f413a80970a8a 0x184c325831505ea 0x11bc0c782ed0382))) (q (q (w 0xc54093816304da 0x238c2de86130c96 0x2fe37086130656 0x161a093c30f1569) (w 0x186a0b1c58b04e2 0x16f4053418f8a5a 0x152407484d68383 0x19243f8426d8946)) (q (w 0x26cc22f42718c0e 0xb261f9881484ef 0xfe29c853f007d 0x2216bc139111d) (w 0x23c287851308f2 0x33c05a42d785ae 0x206428d882085db 0x3a4072886885df)))) (q (q (q (w 0xe941d1800881d3 0x192441142f58696 0x5240a6810e862b 0x22421e80b4862f) (w 0xf3449e408982ba 0xcc613386028657 0xcd618080fd0a19 0x27e2071c0e305cd)) (q (w 0x137c54b43378a7e 0x132c1e683370f2e 0x1e3c27d828d098e 0x279c3c9433793da) (w 0x7cc10a4337866e 0x71e07c81c7019a 0x13fc50786a90445 0x180c14a81c70f26))) (q (q (w 0x186c27585b1017e 0x1e3c39c86f915aa 0x19043bb860d13da 0xb140e281bf05e6) (w 0x1e1c17c877f00aa 0x2dc16083050ee6 0x1561ad829b066e 0x1e1c02a86490f3d)) (q (w 0x71e02e89ea80ab 0x143c29b895904e1 0x19bc3558223024a 0x15414d8029038a) (w 0x29ac2ca84531376 0xcde56a835b0c36 0x120457a82390a31 0x19c19a85130602)))))) (q (q (q (q (w 0x27dc0698b4b00ca 0x131c00e84e507c6 0xcdc16280b70996 0x71c14d832d01f2) (w 0x2b5405f835b0b62 0x743248818803b 0x191c1eb835b1162 0x1bf200ec605062a)) (q (w 0x1d7c30487f90226 0x148c392866b0e4a 0x29ac458845313ba 0xd6c14d8ad50c36) (w 0x34e028801d00aa 0x20fc30d863b05dd 0x1441ad861301a6 0x283c0d6840c81a7))) (q (q (w 0x18e406940f989fe 0xa6c07c860281a7 0x44e543899c81f3 0x3e61ad80f90c35) (w 0x1543428a6b0cb9 0xd6c30d8ad508a6 0x143c4e680fc838f 0x4a4421856502c2)) (q (w 0x1a4409284ff0a66 0x1c429942398cba 0xc0427d80d08603 0x29ac11c833d13fa) (w 0xc14081876710b2 0x12c405181c70192 0x34c00e805512f2 0x2b54229802712ea)))) (q (q (w 0xd6c162861b029e 0xec4fe401d8536 0x148c07c866a804f 0x186c229802900aa) (w 0x7456a824906b6 0x129c252800c8147 0x13ac11186030d56 0x8f2006c2490052)) (q (w 0x143af88b109d6 0x44a001c00300da 0x2b4094806f02d6 0x1a4414d84eb0446) (w 0xa433786ab0cba 0xd6c30d845300aa 0x1600e8ad50492 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,49519463037131264782314715150727479303),(2,37782252650721637650677788),(4,13825851550),(6,2535571089521087251113794383069190),(7,3579091739247865643085),(8,69825095778335),(9,68725584134173),(10,68726658138189),(11,118761551470749),(12,1144028117692047542),(13,810740300024061992),(14,68723436593188),(16,118761551634627),(17,8523595823),(18,145140366901257),(19,2576059161281805791331996049473540),(22,50033483571225),(23,6510305350),(24,10403119255),(25,7121298996997744017558),(26,973046563171566498791085359108),(27,145140367032329),(28,1135035760232996921),(29,7),(30,7491043409482272198227847394615474950787613900804),(31,12885696607),(32,873798943896707223),(33,905329640121639065),(34,13958435557536798704387263746931818500),(36,145138219417609),(37,11953868503918762827842),(38,13423018121),(40,2089179),(41,12080996517),(42,68723436593169),(44,6308831283),(45,15089778950057228369924),(46,16711901396),(47,252231819259592726),(48,53331615997977),(49,954852741670437013),(52,13691617436),(53,68725181423645),(56,8523620431),(57,139104060186811),(58,1013420430365892761),(59,7121271975399778410646),(60,1071986469458370723),(61,959378882964062357),(62,959373385405841557),(63,6107390007),(64,959378883769442473),(68,581898014126351560573459841174),(69,101167217778845),(70,46857112416853251385123362696354562066),(71,103366643802266),(72,1058448728917385385),(73,9372081025208443461756),(74,14497259628),(75,1040431),(76,139104060137653),(77,11476992165),(78,13020446739),(81,562999985160232966),(82,69826370805815),(83,4612176964119192764420),(84,959377234703098004),(87,534850852614991881575043637396),(88,106663500800149),(89,128657827299455),(90,873787398487720084),(92,68726724861989),(94,9371954912322638561405),(95,15704498285),(97,69825095720985),(98,414377900465627165),(99,10182836931263069331474),(101,873797844385079445),(102,959373384130699413),(103,873797844385112213),(105,140196121632821),(106,1071986469458518211),(110,810737553594581141),(111,37386952531989),(113,2066283061725316194323),(115,927847638929727662),(116,1582191371073917380032056185110532),(118,864783497633407033),(119,50033483767839),(120,68725181472797),(121,119988322814695694584037380),(122,71335294236807156456661140),(125,8560118012050081652872),(126,123160269275294),(131,572025878663118933),(134,113261375971486),(136,869298094726267039),(138,8523309103),(142,1058449279075770522),(143,534854479429344209761427701896),(145,616564265526757747647539650713),(147,959370087005331609),(150,8264970106869923430552),(151,873801142919995547),(152,918840439607877786),(154,873801142920011931),(155,8301940156211544694937),(157,986394983572717723),(158,76773873942032803559751850),(159,1058448729051619482),(163,116561118970038),(169,50583239548948),(173,8191340774156913901748),(175,554655173086694864564186710164),(177,573487),(178,8523096095),(179,129758144356522),(180,1024045),(182,6862999526923884249145),(184,16040943774),(191,98962556837940),(192,122608030015637),(194,123160269275287),(195,1008908583326974037),(198,1008926171821981758),(199,68725986787357),(200,1297054836638056472),(201,32644133314793692962357254),(206,129758144454863),(207,1144042963245850720),(208,69825297195039),(209,1135043461243666541),(210,8634062633576015929516),(211,1008911880453062808),(217,10994736877532027912235),(218,46733002711075),(221,959367338091905177),(222,986405429940093114),(224,563009883315331076),(225,103366240927852),(228,68726725189715),(230,117111478722713),(231,17114333238),(232,409619),(236,94569275629730),(237,7121298999747462635680),(238,972894631259349140),(239,128655746392102),(241,817072465930968527615249891354),(242,140204644991030),(243,8523522127),(246,7181099055),(247,10846928735012546469922),(248,5719862356479637961961729977188370),(251,4563836963),(252,95668787273890),(253,100067236446375),(254,1135030266031145053),(256,8560262141533687939208),(257,571987942156083236),(259,9372081019710080008285),(260,11215872622586547699720),(262,117571172201285231145172996),(263,193134968324319696343904960528),(264,8634085149369223168093),(267,65289410674559257953902742),(271,4612095892724333543428),(272,53331817324575),(273,737844302162181460226912567322),(274,1053937981793280162),(275,309512817882469053619733921796),(276,51681945903129),(278,1297106513885888536),(280,7084405511049885106344),(281,9298212978621948969053),(285,2576175528249260419997164099387396),(287,14698414206),(288,3136315825087020687397),(289,846777897163325477),(297,130857655943341),(299,1144052852273807452),(302,9298212978621949124668),(303,309517352129172953714269405188),(304,1135023667215573083),(306,51681945968671),(307,14228111443),(308,104466154496027),(309,1135017065582338117),(310,6107160601),(312,2039862),(314,1144052859521712237),(315,21104030009141027007096120263680507908),(316,5704925261),(317,45084674809879),(318,1144019870952112191),(319,105015575634082),(320,1062978715951358114),(321,1967628965249764999721982867144708),(322,954863187835650087),(323,167129056133164),(324,123159530176595),(325,16711630906),(326,8456454161),(327,17113497654),(331,9372081013107238641757),(341,8389304349),(346,69825296850967),(350,563009330606399525),(353,102266125508775),(356,13423345735),(358,954862088324022309),(363,120409141239962),(365,14698537159),(366,45084205047847),(367,68725584076829),(368,2576106208444534676650056919220230),(370,918840439003750548),(374,7158151941202839290006),(375,1135026965750489181),(378,927844889882189994),(390,1058450378587398298),(392,8523702310),(393,7969853728537095381128),(394,17047691390),(395,274750365541539848),(399,8523571262),(401,8560194574343392796825),(403,113262651236535),(404,8302034751047790207129),(405,1941701),(407,846777347407716521),(408,14228111410),(409,8523497503),(410,123160000839882),(417,21104029974469940420186047504741089284),(420,761933),(437,9150395774467387613225),(439,116560783286356),(440,112162871140533),(445,112163139592373),(447,139101912670389),(448,21460130551753330342887428),(464,188186834760201105790816354310),(467,1144042960293060660),(470,102258339913733),(480,8633977015148269445156),(482,6693457639697236299200673411006531),(483,8560262142083779338376),(487,4899495972),(492,1076469725167837367),(498,819754098429468729),(499,1751945887061426180),(501,4899495958),(509,13423403202),(510,70125667467950320340246681),(511,932356736383549611),(514,1058468521871622306),(516,1947304462662167839341198769717254),(517,1116998272918429749),(518,562982392571445274),(533,817072465783354040429769687107),(543,128656686538949),(546,193138594917351635189179219972),(549,132045178376490734318459689978039495606276),(554,123159329726664),(555,9150593983987880329397),(556,2576175533993503016814243766910980),(562,101553347943871697564270624),(564,32644391713339657538371590),(570,8560293671679284551816),(581,1008911878036750421),(582,1513262256791076940),(592,1058448727709048926),(601,46734814511125),(612,4611938249145994944537),(616,69822948245559),(621,45084205047831),(622,69824491864095),(624,117572721930475793989894150),(629,8389484604),(631,37782363209585591232831524),(632,69825498677279),(633,213307940339721),(634,901187),(635,8633932013241286017178),(638,8389304397),(645,130857655820461),(652,1071985917353828522),(665,1947341606001797778061369811271684),(666,15033401440),(677,8523571279),(686,139653010940122),(691,7181082669),(700,7859159753297432445081),(716,1024077),(717,102815746965567),(741,4685909893919564496902),(742,16980484252),(743,8523595855),(765,918840439003775129),(808,8389238857),(809,14499438098204019703812),(810,8523726945),(811,14647012050793696116740),(813,7416419876731041923225),(814,14794631044877875544068),(815,15089787958356128956422),(818,3252489),(819,959370086870974617),(821,14610163604140780027908),(823,14942204997467551956996),(824,842268249215500451),(825,14351918195407746891782),(827,14610172612439680614406),(828,7859195713916340969522),(830,7121298999747328417952),(833,3252501),(835,3187007),(836,3252503),(839,127961291594075644193300841144209903845382),(841,8634031089683906158676),(844,3318049),(848,45084674809881),(850,3219755),(851,3219787),(862,188185324230183448801647394820),(863,101167217483883),(864,193137688850243785514731831302),(867,123314012692423726500216864),(868,3252549),(870,3187019),(876,8191340774156578226328),(877,102266796671027),(884,3187055),(907,8523726939),(909,113261375897751),(915,130305551278274),(923,1071985916615409820),(925,837768498012176421),(930,6308831299),(932,373837805493084198),(937,981884784526180375),(939,128657893875774),(946,8389484612),(948,959372836052836505),(956,855786745148817573),(962,873787398823288983),(968,824258248953856148),(970,981897980142665818),(976,116560312819764),(978,14966841471),(994,819754099503210553),(1074,138552693194835),(1075,14462598659850004201478),(1077,193138595433860469253046665220),(1078,1008922878186094661),(1079,69826370822199),(1080,869299194237984922),(1081,8265096218102433816648),(1083,1351788),(1084,15906726044),(1088,14351864145614343290884),(1089,14499483139698522718212),(1099,8389402701),(1100,8523702342),(1103,5704851492),(1104,864793395251372126),(1105,6107602949),(1106,671823),(1107,98959805005829),(1108,918840439003709588),(1109,3252519),(1110,5),(1112,68725987041340),(1114,69825498669118),(1115,1148524020402397338),(1116,14966317118),(1117,118761551667395),(1118,696325),(1119,8523497551),(1120,8523620414),(1121,6308929606),(1123,9371950397727291392174),(1124,118761551667401),(1125,14966317166),(1126,8523489359),(1127,554662426678488026637833257096),(1129,1736709),(1133,562984042241630234),(1134,12818833505),(1135,869297544769216676),(1136,901193),(1138,69825498406967),(1143,8389484636),(1144,6308905033),(1145,68726725288021),(1146,14315015698961427202052),(1147,9371900852631214473310),(1149,8707921659766498492578),(1150,1013427027838517396),(1152,6174711828),(1156,696370),(1157,5503410231),(1161,8389484580),(1165,16980475965),(1166,8523702366),(1167,8523702369),(1168,12818833502),(1170,6174711876),(1172,68725584338964),(1173,6308929558),(1175,918840439406518426),(1177,9999974485),(1179,5503377461),(1180,7382425635),(1183,7248191529),(1184,130857655943324),(1187,103915929772194),(1188,30789882757165),(1189,210474894767211445208911839236),(1190,10134208582),(1191,68725584339004),(1192,1613932),(1195,6510305302),(1196,69825297080375),(1197,6510305353),(1198,45084070862875),(1199,1071985916682657955),(1201,745522),(1202,6107357237),(1204,12818833518),(1207,68725987065885),(1208,269893900405549592242462785540),(1210,270248416993779748),(1211,1071985916481134748),(1212,5503410229),(1213,46734747664413),(1214,7084401006900703273116),(1215,8523276319),(1217,6308831254),(1220,954869236425367636),(1221,123156108107928),(1223,1058459725174702275),(1224,15906349181),(1225,1058450378654703779),(1226,614082641869839596455638401188),(1227,68726725288027),(1229,60755311598650549368701076),(1230,562984042241630250),(1233,68726725288013),(1234,108307264643142),(1235,139101912670395),(1236,8523571270),(1238,562980743304069149),(1239,5704704019),(1240,69825498406943),(1241,69825498374175),(1242,499930348655099951),(1245,68725986730013),(1247,1058450378654703789),(1249,846777897163497635),(1252,14966907074),(1253,864791194214801465),(1257,4464440855001540362265),(1259,1541591888941272553707278082113540),(1260,959372835851509917),(1261,884741),(1264,139653010899039),(1265,864790095776915513),(1268,98966449619093),(1272,50583239802957),(1273,53332018872397),(1274,1416267477408586064645015188729272055726391300),(1275,13624737989),(1276,6510329873),(1283,69825297080351),(1287,14647124667723489001476),(1289,14351949740946371952644),(1290,1144037462735388731),(1293,128657827389637),(1298,5503410211),(1300,1071986469458256035),(1303,69825498677327),(1304,46734747705364),(1305,50583239565331),(1308,1747441190875791432),(1311,14499523693536048365572),(1313,69825498619926),(1314,12080611380),(1315,563003285439995957),(1317,1040463),(1319,68725986779165),(1321,1116998264529788969),(1322,117111143178397),(1324,4464440851153048338457),(1325,572010484292198432),(1328,10256813081834014621720),(1333,8389042221),(1334,8389091373),(1335,314465182317976365259011702788),(1337,8388976681),(1338,4685972937716472815641),(1339,118479416146543790858043398),(1340,14228095060),(1342,8523702334),(1344,11275305000),(1345,548914),(1346,53332622811168),(1349,810733705035440277),(1350,869298094726373530),(1351,117111142949015),(1354,1843324),(1356,869298094457921684),(1357,128657558904986),(1363,5503361059),(1366,104466155413658),(1370,959370087072440473),(1372,118761551470745),(1374,68726725238869),(1375,1724175665335251888982071854546948),(1376,101553347939360401355178006),(1377,1765455589385273416),(1380,1071985918628692124),(1381,1843217),(1383,7822239241349198676025),(1385,14646948997100780822546),(1386,68726724976693),(1389,869299194237984938),(1393,7379517383580169338937),(1395,8523333679),(1397,5503377443),(1398,436899746759024669),(1400,51682549948447),(1404,8523571273),(1405,59929893904416),(1407,1144050659827318879),(1408,878300893853974677),(1409,9371954912317672497220),(1410,959372836119945369),(1411,1144052858850607199),(1415,1008908579635978298),(1420,869298094726373546),(1423,869298094457921700),(1424,918840439138066596),(1432,64382827035356422594650261),(1433,860290344910356643),(1435,1613989),(1439,9371765743541136859193),(1441,1116998272919437369),(1443,1135035757481656431),(1448,9297996782744386895935),(1451,128655746392158),(1458,123709353795737),(1460,864793395117137981),(1462,113811936993429),(1463,1053962722549907605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2448969 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcec1a0838d0251 0x28c0028007035a 0x1aac32586030006 0xa6c32e866f0d22) (w 0x74124802900aa 0x2b541ad861b08a6 0x192c3af800c8007 0x14b40a2840d035a)) (q (w 0xa6c56a861b0006 0x12001c01d06b6 0x267446d81ad09fe 0x1b61ad861b003a) (w 0x28c00280070119 0x180c036838d0ea2 0x15414d865d0d22 0x114c00e82490052))) (q (q (w 0xc56a835b0c36 0x6b43a8800c80df 0xa6c0378145081a 0xc30d8ad5003a) (w 0x192c411400386b6 0xc527884f001b 0x6b40f8406f81a6 0x180c0368005000e)) (q (w 0x924229865d0d22 0x213c4588ad50c36 0xa402a835b0536 0x1bc0698003003a) (w 0xe0698003001a 0xfac11480610505 0x3ac17b805f0d42 0x27a416b400587e6)))) (q (q (q (w 0x364648068800f 0x15b200ec31b11bd 0x2fc30b405588ca 0x18605f861880bf) (w 0x27e429c853f0519 0x1be097806880db 0x1b6565806d0f2d 0x182a046c3250cb5)) (q (w 0xa5404640a38c1a 0x2b629789f0811b 0x20c04282f50279 0x4ac21980688193) (w 0x34611b822f026a 0x18a2069c17f0fc9 0x10a207cc92b09b6 0x40e1df86a70b66))) (q (q (w 0x186a079c2a301e5 0x7741bd41138576 0x4a627380d9160a 0xec011896f05c1) (w 0x5fe4728806825f 0x23f2051c63b0145 0x2ccc1a5407b80f6 0x4f63028607027a)) (q (w 0x27da00fc01f0e4d 0x6b626584c709ca 0x2d5a0e3c5d30ca9 0x181418a853f0c92) (w 0x20a40cf88e083bb 0x77630281dd033f 0x144c16b815d0359 0x1742858ac90266))))) (q (q (q (q (w 0x93430785fe83e3 0x171c12985a908aa 0x35c45c86d88453 0xe244fb81ad14aa) (w 0x181418a81f10516 0x8a4564805d04e2 0x7c20241ad83ba 0xcd428685a7037a)) (q (w 0x77402e81f1035a 0xc54437828a803f 0x7c2e982710c0a 0x4e44b48352835b) (w 0x181418a85a5035a 0x77400f81710ba6 0x77400f85e5066a 0x6b621f8334803f))) (q (q (w 0x18fc30280930629 0x2da400384c68127 0x206a003c61906aa 0x1394003403f807e) (w 0x17400f8093017e 0x96c33840078c92 0xfe423f813b0bfe 0x1de433840938922)) (q (w 0x105c1ee813b0456 0x7ec1188aad0126 0x181c04384910032 0x163c02e84e50c0a) (w 0x640d684c28033 0x48c3248a151006 0x6943028607000e 0x17400f858f09ca)))) (q (q (q (w 0x8ac0ea813c800f 0xf745b780b106e2 0x19c26184c71536 0x1c02e84e5034a) (w 0x7c2003c649003e 0xfc4ac828b038e 0x192400383151036 0x1e32382710c0a)) (q (w 0x111200cc06d10d5 0x1b447a401f80da 0x24e036888280bb 0x16a058c06d0cd5) (w 0x1b4337405b80da 0x4f6036865c8247 0x69601d806d0cbd 0x6b6036803b0ce5))) (q (q (w 0x6f601d806d0ced 0x71e01d806d10cd 0x195a0eec03b1101 0xec32941f18076) (w 0x8a601d845883f7 0x8ae01d806d13e9 0x9a118c06d0a65 0x1b453b402780da)) (q (w 0xec50942398076 0x92601d8a3e847b 0xe82126c06d0701 0x29ba129c03b00da) (w 0x283a141c06d0076 0x1b4347428d8076 0xec2e542c58076 0x1b44a542d780da)))))) (q (q (q (q (q (w 0xbd6036897085c3 0xc0601d806d09c1 0xcd6036803b0811 0x1af219bc03b0895) (w 0xec0c9433b80da 0xec1a1419380da 0xec106433d80da 0xd0e01d83e6841b)) (q (w 0xf2107c06d041d 0x275a01ec03b00da 0xec12f434580da 0x1b4113425f80da) (w 0xec0368abe844f 0x1160368044869f 0xd4e01d806d08d1 0x8ea01ac03b0069))) (q (q (w 0x1b0211dc06d0076 0x9da1abc03b00da 0x3a213bc03b00da 0x87a074c03b00da) (w 0x1b4002421f80da 0xee01d80f2800b 0x1b607582fb05d1 0x89a079c1ad00b9)) (q (w 0x89e281850112b2 0x16a2174c1f10379 0x88409742fb8136 0x206a1acc51b0946) (w 0x9c4075881912ae 0x3ae3238649000e 0x3ae07586490f65 0x278413883590629)))) (q (q (q (w 0x3ac07f86470c0a 0x206c00386491032 0x192441086470c92 0x9ec26c40078c7e) (w 0x1fac45b881081d7 0x1ff2138c2990542 0x9ee3e287d306d6 0x2bfc29c80511085)) (q (w 0x32c16843599096 0xc3e12c81d5061e 0x10d4186808900d1 0xc3609c834d155a) (w 0xd3427b80890709 0x22609c8083155a 0x21443f382f90ff5 0xdae0a8823086b7))) (q (q (w 0x721b6c371011d 0x1a9c0e3437583a6 0xe0603e84c686fb 0x10a21c2c1d30f21) (w 0x1804075437d86fa 0x6f445581ee81d7 0x21c04180fc83df 0x3f40bd8120810f)) (q (w 0x108207ec475030a 0x86a0bdc3e1091e 0x47a0c2c21904aa 0xf740c281f30082) (w 0xc640bd80690402 0x3dc10b4041809e 0x7d40c2800c823f 0x13c18c80410012))))) (q (q (q (q (w 0x5d40be812082f7 0x5f634481bc8243 0x61614381230d5d 0x2be06b8325015d) (w 0x15e2100c16f06ad 0x7b4126421b863a 0x7e60db81f883db 0x28e2138c2710c05)) (q (w 0x69a143c8cd035a 0x5ac1ab415982b2 0x18a401180710a06 0x8d42cd41a78a76) (w 0x5629580148633 0x18a2192c5f70771 0x29b431285dd004e 0x8a422682f48713))) (q (q (w 0x25bc2b586170c36 0x7060e089968453 0x7be2c5816303dd 0x1094053c0a7132d) (w 0x4ba1c6c51b0a02 0x28bc1ab412f89e2 0x56c4f0439989e2 0x13f4079415b8a6e)) (q (w 0x25ec06340f3917e 0xb6414740c78976 0xe760a6833a851f 0x7f430d82bb1201) (w 0x206215dc8330c26 0xaee15d839f8c96 0xae62bf82b90c31 0x1c44c180230401)))) (q (q (q (w 0x182442389e11182 0x20fc41387f70006 0x47e0ca811e8403 0x47c273859102f5) (w 0x804057c4e7015e 0xe7c3fb88190fc6 0xc143e687b70576 0x210c3f1830305f2)) (q (w 0x292c11d411f800e 0x29b40cac9b102f7 0x20fc3908201949e 0xd344c581da8577) (w 0xaec4048367072a 0x20643fb8609108e 0x210c0e687b705fe 0x4b21d0c11f000e))) (q (q (w 0xe540ed887102ea 0x211c15d880906ce 0x5d6179811f0c12 0x293c30c85bf0279) (w 0xc2440483550d6e 0x1c8407f8769156a 0x194416c81ff055a 0xe84413883f05e6)) (q (w 0x4f640c8175023e 0x20fc472863b108d 0x1edc3b481759012 0x4f43fb82ff1032) (w 0x4f6003811f1086 0x12fc05b82430965 0x2bb411d41db896e 0x25c52584f1050e))))))) (q (q (q (q (q (q (w 0xbfc3fb8609108e 0xf5441380430f6e 0x1c8430d835503b6 0x184c0fe811f05e6) (w 0x1c09e88331086 0x185c2de85bf107e 0x4f430981fd1032 0x26c4011822a827b)) (q (w 0x211c4f0896f14da 0x20241bd84410c12 0x20fc3908769160a 0x41a0edc8190f6e) (w 0x20cc31d884713c2 0xbf440c87f703b6 0x20fc09e87cd060e 0xe7c08f80071086))) (q (q (w 0x4f61ae8618823f 0x16b2121c8bb0701 0x38417883270872 0x244c0f088410216) (w 0xc2c08f804714b2 0xbc2085c0071086 0x4b40bb808303f2 0x5de18583270772)) (q (w 0x21040bb83f9131d 0x3fc0ec891304aa 0x1f41ee81bf0c96 0x27841c441f98596) (w 0x264c4048a4f0577 0x2374423883f0e42 0x182442389131082 0xb2c0fc8b310882)))) (q (q (q (w 0x7e60df864b107e 0x2a641bd83e10995 0xaec42341f983f2 0x2c8422087210c12) (w 0xc2c46f8809149e 0x7e632581f9107e 0x18a43128a750679 0x43c2b48609108e)) (q (w 0x202405b84410c36 0x237c1698b2106aa 0x47c1858721059e 0xc5c0c742bb808e) (w 0x15fc1228184831f 0x110413181bf0e42 0x6fc102818f13a6 0x7e441380470576))) (q (q (w 0x47c325883f0f9a 0x1f20c2c0071086 0x96c0ea80b70216 0xdec0348a990136) (w 0x209c15d81bf030a 0xc2c4ec87cd03f2 0x192c0ed864b107e 0x20fc0fe82288217)) (q (w 0x24a0c2c6130e42 0xe5c073418f8b7a 0x10bc1ff806e81cf 0x8d411780d10012) (w 0xe02068c5a700df 0x13cc19a40218042 0x37c25d41db835a 0x7e6322881881bf))))) (q (q (q (q (w 0x1282102c63b1031 0x8be423839f13c2 0x29b44d88a4f0475 0x211c038822f1012) (w 0x1c840fc8845040a 0x6320fcc39f107e 0x16ec09e418d873e 0x2e62dd80b8827b)) (q (w 0x884527813d0079 0x20cc0fe8932807b 0xe7c18e876905a2 0xf2102c3670c26) (w 0x4f402e82a10686 0x2a0c17381ab149e 0x2c7c3a987f70542 0xd540df821b0676))) (q (q (w 0x2e400a81fd0a5a 0x47c02f84eb1226 0x20fc3908645108a 0x561cf8595055a) (w 0x19f201ec09f03f5 0xd9c1028161025a 0x14ac19e880906ae 0x8a401183870216)) (q (w 0x27840c68a4b030a 0x20fc390828f108e 0x191442282ad073e 0x15204fc30b05b2) (w 0x250202ac4bf07aa 0x8d403787950256 0x39c4c98adb10e2 0x2e61b380151082)))) (q (q (q (w 0xb54168831b03b1 0xe7c0ba410b86ce 0x152095c09f0fee 0xd9402b814d0292) (w 0x15612586bb0da6 0x186a02bc38f15cd 0x20cc0fe88f300aa 0x156422839f107e)) (q (w 0x1f443883b505a1 0x169c2d4843900de 0x36c085406f86ce 0x2e4285806f10f2) (w 0x5442081f90256 0xec0f480e280df 0x19f41dd87cd03f6 0x39c438898b026a))) (q (q (w 0x174c2f281711272 0x7e43b487b700de 0x6b40e381bd00aa 0x211c4d9807100ae) (w 0xab41cf883f0e42 0x27c3fb80151082 0xcb43228845023e 0x5631d812b06ce)) (q (w 0x2b0202ac26f06ad 0x59436a862902de 0x1be11d80930a8a 0x26ec038889714d6) (w 0x20fc390863b108e 0x561cf80150fc6 0x5600a86451089 0x19e204fc29f03e1)))))) (q (q (q (q (q (w 0x83205cc61f06aa 0x1a0c06340e3944a 0x268a063c0b1069e 0x5440c411f95f6) (w 0x93414f81d0802b 0x4d60498ac28257 0x18942ee82391005 0x7ec411853b116a)) (q (w 0x71430184a90956 0xc5442c413d8052 0x5d6145880e8293 0x220c2c9971035) (w 0xec058418d8906 0x45e08b812c8077 0x1952096c1b90449 0x14400a41ab84ee))) (q (q (w 0x12e4060834e8373 0x2c1c26a40c1896e 0x34606885a883a3 0x1fa20c2c0bf0309) (w 0x207a0f8c00712ca 0x200a0fcc0071396 0x7f6028801500fe 0x164402784ed078d)) (q (w 0x8362c883fc840b 0x73a10dc1630bc1 0x257445841cf83fa 0x9c43ff41fd8a06) (w 0x54281812503fa 0x14400a851b00a2 0x242c3ff41258c12 0x7f429c812483fb)))) (q (q (q (w 0x128c3048051002a 0xbd2092c051002a 0xa6445881fd8b7a 0x14e4301899712de) (w 0x1c4440887ef0946 0x18240288015024a 0x1fc4054125839e 0x5430481250ff2)) (q (w 0x21e2092c63900a2 0x22dc08580d102aa 0x178c285839b12be 0x34449b87e481a3) (w 0x206c30487f90946 0x49431c8051002a 0x25bc0fe861a81a3 0xbbc38a803f132e))) (q (q (w 0x14400a832d1042 0x34431d8639024a 0x11b44da85e0824b 0xa340f589390b16) (w 0x17405886030dd2 0x185c1b183610b7a 0x1fc420582990c36 0x1c5402880150c42)) (q (w 0xbbc0928609000e 0x1654068863b1042 0x266a068c63700a2 0x86c27a40cb8196) (w 0x249438e412587ea 0x1c30541558056 0x7ae00387bc839f 0x20e20fec0070fd1))))) (q (q (q (q (w 0x1c27c421b800e 0x8be003882c844b 0x1932122c00710ad 0x1c3fe425b800e) (w 0x9c6003885084c7 0x212a13bc007103d 0x1c3e9428b800e 0xa3e0038a52851b)) (q (w 0x115a150c0071329 0x1c0d142bb800e 0xb4e00383588347 0x2d0a13dc00704f5) (w 0x1c1ad42d5800e 0x22a417281d8800f 0x144a067c069019e 0x241d28139061a))) (q (q (w 0x233a0cec5c3033a 0x107c04283e9129a 0x8360278591041a 0x3dc18981210311) (w 0x12442b880090316 0x3f401f820d090a 0xc8c02786431036 0x177c0be40fd8b22)) (q (w 0xfcc2c38a610bba 0x247c0ce881c8243 0xb5c00a89791006 0x3f427388170936) (w 0xbcc4118121102a 0x58404189e305b2 0x1ecc07b803f1036 0xb5430482d5060a)))) (q (q (q (w 0x58628a801481fb 0x24ac10684e7102d 0x3dc38d8491007e 0x62e191817d81c2) (w 0x541e682db0835 0x182441182d70b02 0x124410c81bf1036 0x21446784e7102e)) (q (w 0xb544f1818b009e 0x1f7418287b305e6 0x20840018802833b 0x67400480fd074a) (w 0xbcc191818b05e2 0x278c16a83050f66 0x9a4281418b8fba 0x5417784a30c36))) (q (q (w 0x208400188030112 0x2241d288028113 0x206c07e88210006 0x62c0f987dd007e) (w 0x7d408689e305aa 0x2260c589e305aa 0xf3425d82b10c05 0x126c46183e90836)) (q (w 0x21446784e7102e 0x1ecc027803f05e6 0x1f744f18491060a 0x62c0fa817d0112) (w 0x1f7418287b305e6 0x278c2c889e305aa 0x2262868014810b 0x58c41182b5041d)))))))) (q (q (q (q (q (q (q (w 0x23c400a84a700a2 0xb641f9898312b6 0x21440a830505aa 0x14601f87dd1036) (w 0x14400a85dd047d 0x21440a895b11c2 0x6c14640519036 0x21659f81488037)) (q (w 0x8ba07ecacf0435 0x5b40ba410d95c6 0x5f62c8832282db 0xd3a014c0290689) (w 0x22b4074418b8056 0x32608880c881d3 0x32081c4510205 0x139c020400d89be))) (q (q (w 0x446309825c8083 0x52000c0010089 0x10f400a4045886a 0x7d62168014833b) (w 0x52106c43b0029 0x155c00a42198aa6 0x9762188014847f 0x5209cc1390029)) (q (w 0x10dc00a41338266 0x4ee09d801484d3 0x5215ac50f0029 0x13ec2ae40158a26) (w 0x41e29f810685b7 0xb22000c29d0001 0x682164c3e900ea 0x58c0ed81a18aa2)))) (q (q (q (w 0x159430488231496 0xc143d982c9051e 0x14416a89e30fba 0x85c0cd894082c7) (w 0x226426c881d01c2 0x66e3d984ed0592 0x10627683290081 0x10440b849b0335)) (q (w 0x11dc23f84970b22 0x18e441187b300ea 0x125c1e383f91392 0x1644027807509da) (w 0xc143d98163102a 0x14416a89e30fba 0x5b400187be8083 0xe3203ac2ad060a))) (q (q (w 0x1e1400441638946 0x1c24069816282db 0x19143f541638fca 0x6e406887e702c6) (w 0xe120b1c7dd0c7a 0x2ec0c5419b80c6 0x85e31b81a283b7 0xa3e27b80870569)) (q (w 0xa2c164c91f04e1 0x139c46442e58292 0x10fc5b682b485cf 0x60400a42ef9436) (w 0x85c17241818112 0xbd61808626842f 0x20e041812d0191 0x68a064c53b0451))))) (q (q (q (q (w 0x7aa096c2170c86 0x8fc15a41a385ee 0x4ec15a42178272 0xbf6073834c85ef) (w 0x6e15683030035 0x1ffc1a580030fdd 0x164410e81b704fe 0x1914046804f052a)) (q (w 0x6dc3ec894700a6 0x2340278295043a 0x98c1f282f30b22 0x8ea029c2d504f6) (w 0xe4a046c70d0a8a 0x234314802304ca 0x8b452d805d0d0e 0x1c3453580930d2a))) (q (q (w 0xc18289bb112e 0x1fe43ec86450ffe 0x14c08682d50c96 0x146c097405384c6) (w 0x18ec400408d8a76 0x222029c2d500a6 0x14a086c20d0432 0x68c0fe412f83e2)) (q (w 0x9120d1c05307ca 0x6de16a86451322 0xb4c0db89210649 0x6de16a82f3010a) (w 0x66443c81ab000d 0x191412288ad036e 0x68c02981fd0516 0x6e20ccc08505aa)))) (q (q (q (w 0xa2c0cc81ab932e 0xb5432282450b62 0x5d20ccc2d50c96 0xe4411541b78006) (w 0x35c26541f1871e 0x91c472833a845b 0x8b443c80071226 0x14b407e857d079a)) (q (w 0x185c30c889711e6 0x19143f587090b62 0x58c3f682d50346 0x1e0cc805305f2) (w 0x1c07ec64b0fc9 0x14c16a819905f2 0x66632582d4800f 0x14b41c785bf0455))) (q (q (w 0x186c31389b308a6 0x1c240d180ff0c32 0xbe40b187ed0fca 0x1cc3f5422d80a6) (w 0xb5443787db045a 0xbe40b187ed000e 0x8ea039c19900a6 0x186c4d985bf0a5a)) (q (w 0x19143f580fd0c32 0x58c3f682d50bba 0x1cc02982f90e12 0x142c022806880e7) (w 0xd7c3ed80fd8b4e 0x1c242df805d0282 0x14b4123822a8283 0x292116c6170afe)))))) (q (q (q (q (q (w 0x6b411681410ba6 0x166404b80711366 0x3fc32287eb011a 0x192c3f28709000e) (w 0x1fb403981a305aa 0x1e02982f902c6 0x1fb400383a70149 0x1e02982f902c6)) (q (w 0x1ce12281b703f9 0x12e2046c20d01cd 0x29624d85270226 0x4ba073c19d0b4d) (w 0x7c44604113800e 0x14c44b896f14d6 0x7f445681a301fe 0x914169828b010a))) (q (q (w 0x6e400382d50c8a 0x4ea003c1990226 0x14e09980e712ee 0x1f2042c0450b59) (w 0x1644026412f9386 0x222026c213042a 0xccc1ab4141841a 0x68e0b98af08333)) (q (w 0x6de13e803f0c51 0x208a054c3e10151 0x520f8c03f0c52 0x1140c04213808a) (w 0x8b61218068842b 0x20a2054c0d90151 0xbbc261426595f2 0x173430f427b8302)))) (q (q (q (w 0xb5601f8b5684ff 0xad2177c0db04fd 0x70a17cc0151436 0x70e177861f0b62) (w 0x7c213dc27b098d 0xdcc13e81f18c86 0x131a177c6370386 0x208a10ac27b042a)) (q (w 0x1d14074430185aa 0xe2c2518957117e 0x206c401803f063e 0x85440a88230f66) (w 0xdcc11282430352 0x85632181c306fe 0x132c0c080450601 0xdfc10a83e106e6))) (q (q (w 0x142210ac6430386 0x3a41e186030672 0x289445f802f12ae 0xfc18f838b0946) (w 0x208c3d9881b1006 0x70c1b98643042a 0x2d94074c2ef0c12 0x26c44728120842b)) (q (w 0x205410a881b007e 0x3fc1b988231006 0x70c1bf80e90152 0x27dc2d640e98c6e) (w 0x8561d281888387 0x55c26589f70029 0x2be43ef415782ba 0xbbe2a38b5682bb))))) (q (q (q (q (w 0x132c26180d70449 0x130a180c13305f2 0xc3611289e905f2 0x1fc2189c20f09ad) (w 0xc563ee82c10532 0xc8e05b831780a2 0xe1c17881e103bd 0x2a3c08d83230eae)) (q (w 0xc4a0efc30d0986 0xb04300829f0666 0x1443128023074e 0x118418b82d90627) (w 0x4e429b80870012 0x77c4fb82f90112 0x3a405b830d01fe 0x190c180827f06aa))) (q (q (w 0x27dc0598088810f 0x21e04380b38996 0xb042cb86010589 0x574038857d103a) (w 0xf7c06e809d033e 0xd341aa89a706ee 0x8944f484c3079a 0x1c5c3118273065a)) (q (w 0x144043831f070e 0x27605b864301d2 0xb640cf80710625 0x35c13f8355062a) (w 0x188c05b809d01fe 0x144043831f0e2e 0x258a04ec64301d2 0xd5418a81df856e)))) (q (q (q (w 0x16042be85b10c3e 0x190c07480510fba 0xc4c0ef8580856f 0xd540cf815d00e2) (w 0xadc16c832b0c3e 0x132c11283cd01fe 0xc7c311809d098e 0x3a432180870e2e)) (q (w 0x21e32182e51046 0x14e029813902e1 0x63204ec045002a 0x116c28c823507f6) (w 0x2a2c261818913ee 0x8940ac89e91602 0x5b2066c95f019a 0xd1c1fd80b50906))) (q (q (w 0x27dc22d8519046a 0x33426384cb044a 0xe1c2e9895f01aa 0x2d604e831f0e2e) (w 0x2d4427895b1061 0x269c1bb809d05b6 0x3a404385c30c3e 0xa6c05c40878c86)) (q (w 0x17345ab80d3161e 0x14413d84c101ae 0x89405980e90c86 0x9dc321808704f6) (w 0x1f6c02882c68167 0x87450a873b02ea 0x46408d87370bde 0x132c26180b7044a))))))) (q (q (q (q (q (q (w 0x25f412882590386 0x187c1aa81570706 0x21c32180e90b86 0x2d40598822816b) (w 0xafa05ac2ef0167 0x206c02c813d1236 0x1c5c18f88150c46 0x190c07480510fba)) (q (w 0x2d42e180b3010e 0x60202cc82304ee 0xf840ad408793ee 0xad4099827f134e) (w 0x269a059c0e90a6e 0x2d62e1861f013a 0x2de13f81330699 0x132c4f480dd051d))) (q (q (w 0x269c1bb83e105ce 0x248405a80e9016e 0x16632180590166 0x26a40d18aa70255) (w 0x9cc3ee88ad0946 0x164074831f0e2e 0x190c16a40599046 0x129c0e281fa8167)) (q (w 0x8e44bc89751506 0xd542e788030536 0x2cc31485c30c3e 0x16401f87dd075a) (w 0x9dc074864300a2 0x182408940599046 0x18dc02c40b58372 0x27e14e809e80b3)))) (q (q (q (w 0x2205bc23f0011 0x126c07c40b9827e 0x28c4512803c819b 0xf624d87451256) (w 0x35e3018241113d 0x78a06ec3d105d1 0x9340e380ab0d4e 0x3a629b81408157)) (q (w 0x31202ac17300a9 0x37a062c49d0a3e 0x180a06fc29f0316 0xb7207cc1c70492) (w 0x4042b8411385c2 0xf41078035050e 0x71c1ab82a9054e 0x290c461860313e6))) (q (q (w 0xd6011849b0666 0x3ac4d78aeb03d9 0x37c301403d8c06 0x2cc4114101847a) (w 0x3e292800e8167 0x1fd204cc5c30131 0x61a08cc83502fe 0x2cc04c81190a7e)) (q (w 0x264450864300b2 0x1e417b40998166 0x18a42e9853701ce 0x3e203cc5c30c4e) (w 0xe44073c071036a 0x1f7414c8079071e 0x2cc40b881b0fe2 0x190c04c8051115a))))) (q (q (q (q (w 0x1c4170407980b2 0x200c17189791362 0x46440d87f10fba 0x22b403c827d0db6) (w 0x190c02c809900a2 0xfc01a40799046 0x205c38a82d903e2 0x190c40d80591496)) (q (w 0xfe13b80791046 0x208c40b82d71035 0xfe01f864300b2 0x8c2a583bf06f9) (w 0x13c400784b70a02 0x3e28b853b093a 0xf201fc637007d 0x21c263405981de))) (q (q (w 0x21e436857c80f3 0x5da04cc26d06ad 0x2ce127825502ce 0x62a01fc645007d) (w 0xdbc40340ef9466 0x2fc49f87cb15aa 0x3ca07cc03f1076 0x5a411d40f38666)) (q (w 0x1e8452582ab0666 0x1fb401f87eb0e12 0x13f4080805c8233 0x6d4080ca6b00d6) (w 0x6d445681008237 0x4e632580408257 0x46409c812b1529 0x20bc13580d68233)))) (q (q (q (w 0x2a9a06bc03f10ca 0x35c45681010936 0x4cc43c805281af 0x180c14c81e480a7) (w 0x6e424e81630203 0x87a095c03f0232 0xd4a099c51d02aa 0x58c0dc851d018a)) (q (w 0x464068812b017e 0x72c18184c88233 0x8ec26c81ef041e 0xccc14c829f049a) (w 0x292c5358603154e 0x12c0fb412b812e 0x16c02e86cb03ba 0x20ec38e812a827b))) (q (q (w 0x129c09e4141807e 0x18044d6813d894a 0x1c742cc8a6b0282 0x50601f883b0802) (w 0xb140ee83c309b9 0xb7c18f805d0476 0x29ac2cc80030a8e 0x3e20aacaa7012e)) (q (w 0x5040abc83d01a2 0x4e608c87e10272 0x26b433083050091 0x8ec0d68335003e) (w 0x129c2c586010342 0x29ac1f9812b094a 0x209400fc0971496 0x159438e87e11076)))))) (q (q (q (q (q (w 0x262400d4049807e 0x4e402481568283 0x37a024c1190fc2 0x6d43018a6b00d6) (w 0x29f4137824c81bf 0x91208cc8990622 0x7f401f849b01be 0x55e02481398436)) (q (w 0x1ae01f806b0489 0x1ac0c585bf0325 0xa7410d82450b02 0x242401f82af053e) (w 0x12410d81fd02ae 0x58c08387ec8093 0x1ae3f2803f0fd6 0x213431481e70069))) (q (q (w 0x180406f885b160e 0x55e01f88bd0532 0x8f4542852900b9 0x25242a2816509e2) (w 0x25c0ab80e70c06 0x1cc442d884d036a 0x180406f40e7807e 0x37c453811a81bf)) (q (w 0x3bc25b40df81ce 0x145c5538567018a 0xfc24e884d10a6 0x31405f8abc818b) (w 0x1ac06f81b901a2 0xfc41040c58092 0x8ec2a2833681bf 0x80c104802500e2)))) (q (q (q (w 0x201c4c487cb059a 0x1ab405886650006 0x225c38e8a6b0126 0xfc41d87e11376) (w 0x3e4068883d102e 0x12441a87e10802 0x25c0cc4025818a 0x21940f3862912f2)) (q (w 0xfc16c885b160e 0x1c94144812a818b 0x149c158815281cf 0x1ac05280e681df) (w 0xcc2052c0250092 0x314052884f01de 0x124012800700d6 0x1ae01280070c12))) (q (q (w 0x6c4c48003100d 0x14403587e11076 0x9601f8049004a 0x12fc517814d0475) (w 0xf5427885bf0c36 0x1fb43ef852711e6 0x58c3f587090fca 0x2c1c066406b807e)) (q (w 0x1aa052c03f10b6 0x1ae024802501ae 0x8ac04f84ef09e1 0x82410183cf008e) (w 0x201c4c487cb059a 0x24c35680b10006 0x29ac4dd871d112e 0x205c01f883b0fc2))))) (q (q (q (q (w 0x209407c80d1107a 0x1f840248835004a 0x504028402580d6 0x20ec0018807004a) (w 0xfc024806b0fc2 0x662023c139004b 0x292c52386290046 0x91414582d30936)) (q (w 0xb6410d81fd007e 0x1240a48047000e 0x11c0038609004a 0xd241238230804b) (w 0xe62023c1510afe 0x180a024c8b50046 0x402035c2b30686 0x7ea062c4a3007e))) (q (q (w 0x71c4d486d1078a 0xaa4199824d034a 0x26418f40cd8c02 0x180c14f81548133) (w 0x4f409540d78946 0x25242e0401f803e 0x6940de86e7013e 0x42073c03f0e62)) (q (w 0x292c2cc823b004e 0xd7c009401194da 0x1f72077c0110027 0x2206bca4b01ae) (w 0x14dc10c86290632 0x207410b8053056a 0x1f74001825f1006 0x208c2b284ad01ae)))) (q (q (q (w 0x2a54012864b115a 0x1664535801e81af 0x26b4300812a803f 0x3140dc401f803e) (w 0x258a07cc0d702c6 0x58c0dc857f057a 0x35c06880f9017e 0x744199824c81af)) (q (w 0xa7c01f885b0e62 0x39a07cc603154e 0x7142bf858108a2 0x1cc44d8823903f6) (w 0x39e01f80971496 0x162a080c213125d 0x1ffc4bf80190e92 0x39c40880530202))) (q (q (w 0x3e425184a5094e 0x1cc448f88c110a6 0x216c04b8a4b109a 0xfc06b87eb007e) (w 0x39e10681608033 0x16c0b281a10d8d 0x34c4b7817b01f3 0x292c2cc87e502d2)) (q (w 0x35c45687ed01a7 0x12b400f41018032 0x15c44c181348237 0x2762e2809c8257) (w 0x1412098c0530262 0x4d6254851b0852 0x4ae314816f0255 0x292c08d89bb00dd))))))))) (q (q (q (q (q (q (q (q (w 0x5a445680250b32 0x2294092809e80df 0x14400409f8c06 0x14c04e8001125e) (w 0x27c251813d0686 0x17405884ad0b2a 0x1aa000c1230dda 0x9d42bf8619038a)) (q (w 0x26ec44b805d0002 0xc037884f1026 0x6445681690202 0x601f80d7004a) (w 0x4aa002c9bb1035 0x5ec0b2801f0a8a 0x12b40b48599000a 0x1f7401f88211496))) (q (q (w 0x35c01288ad1046 0x97c42440018002 0x22b406280bf132e 0x40dc816301a2) (w 0x601284ad01ae 0x1604e8053125d 0x14c098808d0029 0x7e2df818e8033)) (q (w 0x69a035c03f00e5 0x71c4d9816b026a 0x146c02d801f0da2 0x14ec31485bd0b7e) (w 0x16e01f8810803f 0x216a037c03f105d 0xfc3df4073807e 0x27e01f8244811b)))) (q (q (q (w 0x96a062c03f0ffd 0xfc42940d7807e 0x46e01f87308203 0x2d1a091c03f16a1) (w 0xfc5834125807e 0x4d601f82328257 0xa5a09cc03f04e9 0xfc432413d807e)) (q (w 0x54e01f82608283 0x81a0aac03f04ad 0xfc01c4157807e 0xfe01f80748073) (w 0x14ec0388023003d 0x7e2d9832d0262 0x6b2011c9bb072a 0x98c02b807112fe))) (q (q (w 0x22b44dd805d0046 0x27c2de85bf025a 0xb244cb80188047 0x7f404f806b0046) (w 0x6600081490516 0x6600c800104ed 0x34409681ab013d 0x192c000828b0032)) (q (w 0x14c08680b88033 0x6413b4023842e 0x15418840018002 0x40200cca7d123a) (w 0x12202ac12b123a 0x16a024c53b0a36 0xbf2035c807020e 0x1d60298161041a))))) (q (q (q (q (w 0x85205cc4970409 0x2411f819701ee 0x146c41a412d827e 0x56652781948263) (w 0x2014090c1a10241 0x124132415b961e 0xc16c815b000a 0x4ac090806e82b7)) (q (w 0x56c05f82b880df 0x48618282d900de 0xae440980050271 0x213c418800312b6) (w 0x2fa090c12100e6 0xe1c01f896f003e 0x1c0429f86290572 0x2bc3dc87c1011a))) (q (q (w 0x14400380250242 0x6e000801b060a 0x1fb4522870901a5 0x124002401b8036) (w 0xc0ba82c905b2 0x40038277013e 0x6c0a4828b03fa 0x402080038c96)) (q (w 0x140018276800b 0xc05a80008007 0xe2a88a068003 0x1610b810d0011) (w 0x20d2003c1070fe9 0x6e4cb86170a3a 0x26fa00fc2ab01e5 0xab4000402586d2)))) (q (q (q (w 0x208c100881a807f 0x213a020c7151006 0x80442440118022 0x12600086bf10aa) (w 0x8b2028c51b0191 0x2be00081d703a6 0xf4402e81c901c5 0x18642be835f06d6)) (q (w 0x30205ac1690c2e 0x14744948a250176 0xe7449440bb893a 0xd5a060c03f129e) (w 0x2c3c460896f01f2 0x3d2064c7111016 0x322069c0450302 0x5a404b8a4b0c96))) (q (q (w 0x32616c88130b32 0xa042c581a90499 0x3a431440f383c2 0x3ca074c387064e) (w 0x39401b82f103fe 0x1ee4084810f01c2 0xde0008401039a 0x20a415d83f31349)) (q (w 0x53c0a580e9006e 0x199436b861b091a 0x8ec0de81a506be 0x25c2cc830b0006) (w 0x192c00080ef1496 0x56405a80bf0b62 0x22b4077859902d2 0x20d4144801e806f)))))) (q (q (q (q (q (w 0x3c4001817a803f 0x564325801e81c3 0x32401b8169012e 0x34c000401f915a) (w 0x1a409380b2806f 0xdc1bd80811642 0x213c43c8897014e 0xc2c35f885513b2)) (q (w 0x7c456864b0002 0x1d9405d842a814f 0x229406386cd01c6 0x3c4154805d0316) (w 0x20f4512860309fa 0x5a400f80a704ce 0x73c01f80c9115a 0x20417d8b20803f))) (q (q (w 0x29e000830b006e 0x180c51283f50155 0x174c05384a31352 0x15448f862510f2) (w 0x276408d85350256 0x1cc00181150616 0x192c02ac00100b6 0x29e00f80731496)) (q (w 0x45408c80dd0199 0x292c154833304f2 0x29e40a08603144a 0x1cc02d811b014e) (w 0x134406240a7803e 0x7c02d8073014e 0x1352053c803003f 0x93419f85870c46)))) (q (q (q (w 0x2ae3018a250366 0x88c1a081b10b15 0x394055860109a6 0x206c5b287b30212) (w 0x186c0a781450296 0x71c0bd86a506be 0x56405a85b30006 0x22b42cc80a701de)) (q (w 0x7c525809702d2 0x3c440b40a78002 0x29c401800302f6 0x208c00f88ad02d2) (w 0x28a403e40a7803e 0x11403d88fd0b8e 0x1ee0008089033a 0x7e00f80a701bd))) (q (q (w 0xcea028c03f00a1 0x2ae01f80a782d2 0x206a059c63b003d 0x6140dc40b58a36) (w 0x2d9400040bb803e 0x435f880c818f 0x2cc31c80ba8193 0x87a059c01f01a2)) (q (w 0x1fc06240bb9146 0x7c02d81b90c12 0x734000401f8166 0x200400387f880b7) (w 0x2894154818a800f 0x2ce28e813080ff 0x2066cb050001 0x18a447b40d38102))))) (q (q (q (q (w 0x9c17a40dd870e 0x4ac314402780ba 0x294062405d80e6 0x26c438e802681c7) (w 0x149c108852b06ba 0x293c02f8619027a 0xc1c3dc4027817e 0x21e401b40e58f9e)) (q (w 0x2fc4fb88fa806f 0x74c30c82bb0b62 0x49c0dd835506f2 0x24a074c0010086) (w 0x293c0c8811f14da 0x22b4074806b1362 0xc2435a86b90d32 0x7fc16c801f01fe))) (q (q (w 0x9740c040f3807e 0xf84265812f01eb 0x1f207cc0010102 0xb2c02681f301ea) (w 0xa541f084cb01f2 0xaea040c0010102 0x4040822500f2 0xdec0c082d080f3)) (q (w 0x1c401340f58002 0x22c03180ce804f 0xc9c16883b9065e 0xdec07a819d041a) (w 0x66c47d40638002 0x19403385c5008a 0x1e4035802700c6 0xa5400f82f301e6)))) (q (q (q (w 0x194404940638002 0x10c18488310d6a 0xfc39a81ff01fe 0x76c480408b8002) (w 0x55c41e8b03144a 0x22c03c87c104ce 0x18c4098a4f02d2 0x18e16c801f05e6)) (q (w 0x3c441a80e900f1 0x1c94536800302f6 0xbcc031884f1016 0x21401c4063803e) (w 0xdec04d86190b62 0x7c09381bb06aa 0xc3c2fd40398002 0xdec07a819d059e))) (q (q (w 0x3dc03b408b8002 0x250404281710586 0x19403385c5008a 0xbcc03580270116) (w 0x9e0318039003e 0xccc0788a6d02f5 0x9c14488351016 0x9e03188ad0072)) (q (w 0x5dc03e82690301 0x1a4168829303aa 0x44ec837b1642 0xdc02480c880cb) (w 0x22b417989d900ca 0x400f8063004e 0x124100806a8093 0x7c456802701ca))))))) (q (q (q (q (q (q (w 0x1fc301402780c6 0x29cc133883d1606 0x7c18387c10072 0x213c40987d7149e) (w 0x42013c063004e 0x22b40e0880b0026 0x11a008c0a3004e 0x192c0084013915a)) (q (w 0x9e10c80b68023 0x230201cc1290001 0x1c401ac12b006a 0x46c29a803914f2) (w 0x192c05182d900e6 0x3fc03780728073 0x4401c804985b2 0x192c02e40398c96))) (q (q (w 0x4403980390246 0x31403880548073 0x7c01c808d05fe 0x156008853500e6) (w 0x1c402a803514f1 0xbfc039811b0a6a 0x4400f8039011a 0x37c02080118c96)) (q (w 0xa4402640358022 0x5c0f981d3001a 0x45b284df0042 0x1ec29b8982801b) (w 0xcd440e85d3020a 0x1afc52583f311c2 0x200c3d981150006 0x42b2801f05e6)))) (q (q (q (w 0xbcc5b2800d102a 0x200a001c001003e 0x208c00188ad01de 0x382001c011006a) (w 0x234c401881714da 0x440018823001b 0x37a001c01101be 0x3b441180c7001a)) (q (w 0x4400f80350006 0x360db88228007 0x51c0008b6503f1 0x7c0088003001a) (w 0x3617680008007 0x4610c81f502c1 0x87a00bc63b0005 0x37a00fc4b70056))) (q (q (w 0x5c00181b9030a 0xe00180d10c72 0x14c05f88f3033d 0x18240248133151a) (w 0xd9c325898901fe 0x400187690086 0x18a429b8074802f 0x14c43880bd070e)) (q (w 0x86000800306ce 0xd605f88f3010d 0x262401a80bb0041 0x5c31d80e30006) (w 0x3fc021864b1312 0x5e00080030ed2 0x18641a48151014d 0xc19680bf00be))))) (q (q (q (q (w 0xb3a010c03f115a 0x84012899303b2 0xc741b380a3072a 0x5e0008003002e) (w 0x5440b486510675 0x17c08889db10e6 0xd5a012c03f017e 0x1894314816f0bbe)) (q (w 0x192c0958a4b1256 0x1cc19680a305b2 0xc3b48a790c76 0x2a3406240358002) (w 0xc1b38053014a 0x5c01a40398002 0xdc404e8110802f 0xd6000800306aa))) (q (q (w 0x18a4004853701cd 0x14c1a68387074a 0xd416a80098006 0x2c40508ad28083) (w 0x16fc3018901015a 0x55c13381550556 0x5c07f88ad0082 0x7340be8817007e)) (q (w 0x205a020c001002e 0x1260008017039a 0x5840c1819d0195 0xd3446383af02f2) (w 0x1041908035011e 0xc0298017039a 0x171404240418002 0x13611b811d06e2)))) (q (q (q (w 0x400180530082 0x15605f848a8083 0x10600b80490082 0x6742d1800d01f9) (w 0xbe41ef813a801b 0xe141b8809d0996 0x12600080d9024e 0x14c09f80350011)) (q (w 0x1afc09a405d8006 0x2f402e800100be 0x10419080030092 0x27403040498002) (w 0xc55a835506e2 0x32030c0010642 0x189c0b081830ba6 0xd341c388c7075e))) (q (q (w 0x14c01a8351011e 0x14c026400d8006 0xc00680358002 0xc1968024809b) (w 0x1240308823009a 0x4b2012c0170082 0x180a020c053021a 0x5a40e48029035e)) (q (w 0x54400984fd0afe 0xfc05f861900be 0x942b281ff0082 0x4405c40418006) (w 0x3ec09b806900a6 0x42c88321009e 0x125c4a884208023 0x2fc2c8804f09da)))))) (q (q (q (q (q (w 0x4600180250022 0x54002804506d9 0x180a002c00100a6 0xf4412387f30076) (w 0x15f40e483c107aa 0x4c297861902a2 0x159430c89db00be 0x560018005017e)) (q (w 0x4601280410022 0x37a012c01701bd 0x205a008c0170022 0x7a01dc0ff0266) (w 0x87c41e401f893a 0x7c40b40418e6a 0xd5405a861a803f 0x41908017156a))) (q (q (w 0x5c07f801e808b 0x7e00880450166 0x2d9401dc0170075 0x9400f80110002) (w 0x205c02680548023 0x49c0548370803f 0x12600b80d6808b 0x22b4001832d014d)) (q (w 0x14bc01f80bf0c32 0x2fc30c81510026 0x4e2b280030046 0xd54029813f0011) (w 0xc009861b00be 0x2602480171046 0x18640b485310675 0x1405f86930692)))) (q (q (q (w 0xfc4568003065a 0x4c002805e8027 0x24411805b0006 0x4e0248011002e) (w 0xc01d80450001 0x13b455c40238026 0x71a022c0010092 0x153425e85070206)) (q (w 0x152c113814d0286 0x1fc419d849d00ae 0x92c001832d102e 0x5c30d85bd007e) (w 0x5c0a98617115a 0x4c01180450082 0x2fc2c1401381fe 0xf344fb845d0b5a))) (q (q (w 0x6fc04d8371098a 0x36427181bb024e 0x2401d80010006 0x2600980490022) (w 0x460008b650091 0x24024803b0029 0x2601280110026 0x6fc4cb89131091)) (q (w 0x6e430c83550cce 0x400480d1017e 0x3440dc80bf0036 0x8840f640118012) (w 0x180c57582a5005e 0x40406285350946 0x18240dc80110236 0x20da008c00901a2))))) (q (q (q (q (w 0xc8400081330d7e 0x4406381b901fe 0x4e000800901a2 0xa942c583bd04a5) (w 0x20dc14289130eca 0x148c30187cb0fea 0x2fc30b851d0a42 0x34430481b90026)) (q (w 0x188400880c704ce 0x16406240138012 0x4c53c811b0202 0x188400880c704ce) (w 0x2406886090372 0x4618d80008013 0x2009c3670001 0xb3c000401585a2))) (q (q (w 0x6e4388000802f 0x2011c0db0001 0x19f400040258616 0xee4ec8000805f) (w 0x2020c3710001 0x2c84000404586f6 0x13615080008093 0x2027c2bb0001)) (q (w 0x1afc00040558122 0xa601f802880af 0x2021c0430001 0x1f400040598376) (w 0x18e58f800080c3 0x200ec01d0001 0xdd4000406595b6 0x1ae0bb800080cf)))) (q (q (q (w 0x201fc03f0451 0x90c000406f8216 0x1de08b800080e3 0xa2000c12f0001) (w 0x8c0af407b835e 0x1040698069069a 0x1402a809d00a6 0x2fc011c0030012)) (q (w 0x192c4c5802e80fb 0xf2c0e783d9151a 0x41ef843301aa 0x4403380d300de) (w 0x1542d880090026 0x26202ac0bf0006 0x208c3d9854b012e 0x30c0048003065a))) (q (q (w 0x1be00488230f66 0x2fc068807d00aa 0xc43b801c80ab 0x15dc057407d80aa) (w 0xcc10583b91316 0x241ca8a8d0062 0x4401d801d0026 0x100402540318006)) (q (w 0xa411286c90016 0x15f42bf80950162 0x544256800902d2 0x206c29586170c32) (w 0x11a005c8ad0c2e 0x180c00585650946 0x5a42bf8029035e 0x22b430c81510692)))))))) (q (q (q (q (q (w 0x1540ff84ad0c2e 0x1144060400b80fa 0x186c25b824b0056 0x127428e8003065a) (w 0xe5c11a80648053 0x22b405586188057 0xcb430b85310a5e 0x372019c0bf0006)) (q (w 0x1d4546801b0a6e 0xc004801300a6 0x14740148616808f 0x2c4c480470053) (w 0xc4c480330006 0x17441140338016 0x2c0198003000a 0x11c0068822808f))) (q (q (w 0xc0378005006a 0x180a006c0330016 0x2b40b4857f00f6 0x186440b81510392) (w 0xcc00581ff0c2e 0x6e2006c00d017e 0x205c00189890052 0x6e4014800b001a)) (q (w 0x26c031400b801a 0x73c006c0131632 0xd600580030067 0x26c02682eb002d) (w 0x14c0208351069a 0xd40378017813a 0x7a01ac0030016 0x1b200fc03500ba)))) (q (q (q (w 0x1c3eb87c103d2 0x14dc01383870c52 0xac03a8a8d0036 0x2401a800b0026) (w 0x208a003c00300a6 0xc0028007003e 0x25c0618098800b 0xa43da883d1496)) (q (w 0x140048003065a 0x2aa002c021006a 0x2fc30c8003065a 0x185c291852101a2) (w 0x34405f88ad0372 0x8c00b4005800a 0x8c01940078006 0x1e0688003000e))) (q (q (w 0x2e0688031039d 0x34403980c30119 0x340628009000e 0x37c002800b0006) (w 0x232c0444007800a 0x34c00a806104ba 0x1cc092801100ce 0x4c00280070372)) (q (w 0x7a4062400b8006 0x2c540800d0b12 0x6e403981250006 0x1406f8005000e) (w 0x1cc09287168017 0x9b40f6400d800a 0x180c15180eb054a 0x24046811b0946))))) (q (q (q (q (w 0x3430480c5000a 0x1400381010016 0x14d40078038800f 0x14039800714f2) (w 0x44a005c64b0b2a 0x247453e80190a8a 0xcb429a8a4b0b12 0x1c53c811b0006)) (q (w 0x494325800500e6 0x14039800b0202 0xf2001c00501be 0x6e424e811b005a) (w 0x34430480c50202 0x2340038a790006 0x222001c009000a 0xc04f400584ba))) (q (q (w 0x940218080800f 0x16459b804e8013 0x26012800900f2 0x1aa005c057000d) (w 0x1a404d829302ce 0x21e401b80450092 0xec02d800b04e2 0xb22005c003004a)) (q (w 0xec0668045006e 0xa0a006c003004a 0x340f582d307e6 0x24146800b045e) (w 0xc456828b0292 0x524169803e8013 0x1c145821b0a4e 0x260048003115a)))) (q (q (q (w 0x5d414588e50291 0x26001800904c6 0x1dc00287a5005d 0x27403880010106) (w 0x19c00e80d3002a 0x2400981490022 0x600480330006 0x6a002c05f000d)) (q (w 0x149c002805311ba 0xa2c00480010436 0x192c00180070292 0x524028828a8003) (w 0x160018007115a 0x2004c8ef04e1 0xc13b864b000a 0x146c06880088003))) (w 0xc00081b90516 0x8639000e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h43 h44 h50 h51 h52 h58 h59 h61 h64 h110 h114 h120 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2448969 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4076,(R u1 Z6 1),(R u1 Z6 1)⟩,Z954,Z1799,(R u57 Z2928 57)⟩,⟨(R u71 Z310 71),(R u71 Z1155 71),(R u71 Z2004 71),Z3413⟩,⟨Z528,Z1389,(R (R Z2297 u61 61) u173 173),Z3903⟩,⟨(R u71 Z727 71),Z1526,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3986⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4100 u32 32),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1025 u5 5),Z1851,Z3211⟩,⟨(R u1 Z376 1),(R u57 Z1229 57),(R u57 Z2074 57),Z3501⟩,⟨Z578,Z1415,Z2337,Z3921⟩,⟨Z787,Z1567,(R (R (R Z2726 u49 49) u61 61) u181 181),Z4010⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4135,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1063 6),Z1905,(R u128 Z3303 128)⟩,⟨Z434,(R (R Z1292 u58 58) u154 154),Z2158,Z3610⟩,⟨Z633,(R (R Z1453 u61 61) u157 157),(R u43 Z2389 43),Z3944⟩,⟨Z847,(R u1 Z1649 1),(R Z2777 u56 56),Z4031⟩⟩,⟨⟨(R u70 Z273 70),Z1110,Z1958,Z3351⟩,⟨Z474,Z1336,Z2261,Z3811⟩,⟨Z686,Z1499,(R Z2431 u107 107),Z3964⟩,⟨Z898,Z1730,(R Z2830 u56 56),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4081,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z977 u52 52) u148 148),(R (R (R Z1823 u44 44) u52 52) u164 164),(R u123 (R u121 Z3038 121) 123)⟩,⟨(R u71 (R Z314 u69 69) 71),(R u120 Z1193 120),Z2022,Z3425⟩,⟨(R (R Z550 u44 44) u140 140),(R Z1396 u32 32),(R (R Z2302 u61 61) u173 173),Z3907⟩,⟨Z735,Z1547,(R (R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59) u179 179),(R Z3990 u32 32)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4105,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1034,(R Z1875 u5 5),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u1 Z383 1),(R u57 Z1235 57),(R u57 Z2081 57),Z3521⟩,⟨(R Z602 u5 5),Z1423,Z2342,Z3929⟩,⟨Z792,Z1575,(R (R Z2748 u113 113) u125 125),Z4014⟩⟩,⟨⟨⟨Z162,Z4142,Z162,Z162⟩,(R u6 Z1076 6),(R u6 Z1918 6),(R u128 (R u120 Z3308 120) 128)⟩,⟨Z443,Z1307,(R (R Z2167 u105 105) u122 122),Z3635⟩,⟨(R u6 Z647 6),Z1468,(R u43 Z2395 43),Z3948⟩,⟨(R u50 Z858 50),(R u65 Z1673 65),Z2787,(R Z4035 u32 32)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u7 Z1122 7),(R u7 Z1974 7),Z3373⟩,⟨(R u43 Z481 43),(R (R Z1347 u59 59) u155 155),Z2265,Z3818⟩,⟨(R u7 Z697 7),Z1509,Z2439,Z3974⟩,⟨(R u51 Z907 51),Z1746,(R u120 Z2840 120),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4088,(R u65 Z22 65),(R u65 Z22 65)⟩,Z986,Z1839,(R u123 Z3086 123)⟩,⟨(R u7 (R u6 Z318 6) 7),(R u120 Z1202 120),(R u120 Z2043 120),Z3446⟩,⟨Z554,Z1405,(R (R Z2326 u110 110) u125 125),Z3911⟩,⟨(R Z760 u32 32),Z1553,(R u120 Z2692 120),Z3994⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4112,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1041,Z1883,(R u123 Z3255 123)⟩,⟨(R u65 Z399 65),Z1272,Z2124,Z3553⟩,⟨Z613,Z1430,Z2348,Z3935⟩,⟨(R u1 Z804 1),Z1586,Z2753,Z4018⟩⟩,⟨⟨⟨Z188,Z4159,Z188,Z188⟩,(R u70 Z1091 70),(R u6 Z1924 6),Z3318⟩,⟨Z454,(R (R Z1318 u89 89) u122 122),(R u43 Z2183 43),Z3670⟩,⟨(R u6 Z653 6),(R (R Z1479 u89 89) u125 125),(R u43 Z2401 43),(R Z3953 u32 32)⟩,⟨Z872,(R u50 Z1701 50),(R Z2804 u114 114),Z4043⟩⟩,⟨⟨(R u7 Z296 7),(R u7 Z1129 7),(R u71 Z1988 71),Z3380⟩,⟨Z495,(R Z1369 u89 89),Z2269,Z3866⟩,⟨(R u7 Z704 7),Z1513,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3978⟩,⟨Z925,(R u51 Z1752 51),(R u120 Z2892 120),(R Z4064 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4093 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1001,Z1847,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 (R u70 Z344 70) 71),(R u57 Z1220 57),Z2059,Z3473⟩,⟨Z568,Z1409,Z2331,Z3915⟩,⟨Z777,Z1563,Z2704,Z4000⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4120,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1051 u69 69),Z1890,(R u128 (R u120 Z3298 120) 128)⟩,⟨Z424,Z1280,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3586⟩,⟨Z622,Z1440,(R u43 Z2383 43),Z3939⟩,⟨(R u65 Z824 65),Z1634,Z2761,Z4024⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4166,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1100 70),(R u70 Z1941 70),Z3322⟩,⟨Z463,Z1322,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3746⟩,⟨(R u70 Z670 70),Z1487,Z2422,Z3957⟩,⟨(R Z894 u114 114),Z1715,Z2820,Z4048⟩⟩,⟨⟨(R u71 Z302 71),(R u71 Z1148 71),(R u71 Z1999 71),Z3386⟩,⟨(R Z522 u107 107),Z1379,(R Z2274 u107 107),Z3899⟩,⟨(R u71 Z720 71),Z1518,(R Z2483 u110 110),Z3982⟩,⟨(R Z947 u115 115),Z1773,(R u128 (R u120 Z2902 120) 128),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4077 u32 32),(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z973 u52 52) u148 148),Z1806,(R (R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u71 Z311 71),(R u71 Z1156 71),Z2005,Z3415⟩,⟨Z530,Z1390,(R (R Z2299 u61 61) u173 173),Z3904⟩,⟨(R u71 Z729 71),Z1528,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3987⟩⟩,⟨⟨⟨Z35,(R Z4101 u32 32),Z35,Z35⟩,(R Z1027 u5 5),Z1852,Z3231⟩,⟨(R u1 Z377 1),(R u57 Z1231 57),(R u57 (R u43 Z2076 43) 57),Z3505⟩,⟨Z579,Z1416,Z2339,Z3922⟩,⟨Z789,Z1571,Z2736,Z4011⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4137,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1067 6),(R u6 Z1912 6),(R u128 (R u120 Z3304 120) 128)⟩,⟨Z437,(R (R Z1293 u58 58) u154 154),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3611⟩,⟨(R u6 Z641 6),(R (R Z1454 u61 61) u157 157),Z2390,Z3945⟩,⟨(R u50 Z849 50),(R u1 Z1653 1),(R u120 Z2781 120),Z4032⟩⟩,⟨⟨(R u70 Z277 70),(R u7 Z1116 7),(R u7 Z1965 7),Z3352⟩,⟨Z477,(R (R Z1344 u59 59) u155 155),Z2262,Z3813⟩,⟨(R u7 Z691 7),Z1500,(R Z2433 u107 107),Z3969⟩,⟨Z900,(R Z1742 u114 114),(R u120 Z2834 120),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4082,(R u1 Z17 1),(R u1 Z17 1)⟩,Z978,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u123 (R (R Z3050 u107 107) u115 115) 123)⟩,⟨Z315,Z1194,(R Z2034 u56 56),Z3427⟩,⟨(R (R Z551 u44 44) u140 140),Z1402,Z2317,Z3908⟩,⟨Z739,Z1549,(R (R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59) u179 179),Z3991⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4108,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1035,(R Z1876 u5 5),(R u128 (R u123 Z3243 123) 128)⟩,⟨(R u1 Z385 1),Z1237,(R u57 Z2083 57),Z3524⟩,⟨Z609,Z1426,Z2343,Z3930⟩,⟨(R u1 Z795 1),Z1576,(R Z2750 u125 125),Z4015⟩⟩,⟨⟨⟨Z163,Z4144,Z163,Z163⟩,(R u6 Z1077 6),(R u6 Z1920 6),(R u128 (R u120 Z3310 120) 128)⟩,⟨Z450,Z1312,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3641⟩,⟨(R u6 Z648 6),(R (R Z1476 u89 89) u125 125),Z2396,Z3950⟩,⟨(R u50 Z860 50),(R (R Z1687 u105 105) u113 113),Z2788,Z4037⟩⟩,⟨⟨(R u7 Z287 7),(R u7 Z1124 7),(R u7 Z1976 7),Z3375⟩,⟨(R u43 Z484 43),(R u123 Z1355 123),Z2266,Z3823⟩,⟨(R u7 Z700 7),Z1510,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3975⟩,⟨(R u51 Z913 51),(R u43 Z1748 43),(R u120 Z2841 120),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4089,(R u65 Z23 65),(R u65 Z23 65)⟩,Z998,Z1840,Z3158⟩,⟨(R u7 (R u6 Z319 6) 7),(R u120 Z1204 120),(R u120 Z2049 120),Z3469⟩,⟨Z557,Z1406,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3912⟩,⟨Z769,(R Z1555 u32 32),(R (R Z2697 u114 114) u115 115),Z3997⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4114,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1043,Z1884,(R u123 Z3256 123)⟩,⟨(R u65 Z405 65),Z1274,Z2126,Z3555⟩,⟨Z616,Z1433,Z2351,Z3936⟩,⟨(R u1 Z809 1),(R u128 Z1617 128),(R u50 Z2758 50),(R Z4019 u32 32)⟩⟩,⟨⟨⟨Z189,Z4160,Z189,Z189⟩,(R u70 Z1093 70),(R u6 Z1925 6),Z3319⟩,⟨Z457,(R (R Z1319 u89 89) u122 122),(R u43 Z2185 43),Z3689⟩,⟨(R u70 Z661 70),(R (R Z1480 u89 89) u125 125),Z2410,(R Z3954 u32 32)⟩,⟨Z873,(R u50 Z1705 50),Z2806,Z4045⟩⟩,⟨⟨(R u7 Z297 7),(R u7 Z1130 7),(R u71 Z1991 71),Z3382⟩,⟨Z501,Z1375,(R Z2270 u107 107),Z3868⟩,⟨(R u7 Z706 7),Z1514,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3979⟩,⟨Z926,(R u51 (R u43 Z1754 43) 51),(R u128 (R u120 Z2896 120) 128),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4094 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1002,Z1848,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 (R u70 Z345 70) 71),(R u57 Z1223 57),(R u57 (R u43 Z2067 43) 57),Z3488⟩,⟨Z569,Z1412,Z2332,Z3916⟩,⟨Z778,Z1564,(R (R (R Z2721 u49 49) u61 61) u181 181),Z4005⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4121,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1053 u69 69),Z1892,(R u128 (R u120 Z3299 120) 128)⟩,⟨Z425,Z1281,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3598⟩,⟨Z625,(R (R Z1450 u61 61) u157 157),Z2385,Z3940⟩,⟨(R u65 Z830 65),Z1640,Z2762,Z4027⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4167,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1102 70),(R u70 Z1944 70),Z3323⟩,⟨Z466,Z1327,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3749⟩,⟨(R u70 Z673 70),Z1488,Z2424,Z3958⟩,⟨(R Z895 u114 114),Z1720,Z2821,Z4049⟩⟩,⟨⟨(R u71 Z303 71),(R u71 Z1150 71),(R u71 Z2000 71),Z3388⟩,⟨(R Z525 u107 107),Z1383,Z2276,Z3900⟩,⟨(R u71 Z721 71),Z1519,(R u50 Z2560 50),Z3983⟩,⟨(R Z949 u115 115),(R (R Z1796 u107 107) u115 115),(R u128 (R u120 Z2903 120) 128),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4078,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z975 u52 52) u148 148),Z1812,(R u123 (R u121 Z3026 121) 123)⟩,⟨(R u71 Z312 71),Z1158,Z2011,Z3417⟩,⟨Z535,Z1391,(R (R Z2300 u61 61) u173 173),Z3905⟩,⟨(R u71 Z730 71),Z1533,(R u51 Z2613 51),Z3988⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4102,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1028 u5 5),Z1860,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u1 Z379 1),(R u57 Z1232 57),(R u57 (R u43 Z2078 43) 57),Z3517⟩,⟨Z580,Z1418,Z2340,Z3923⟩,⟨Z790,Z1572,Z2742,Z4012⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4138,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1073 6),(R u6 Z1914 6),(R u128 (R u120 Z3305 120) 128)⟩,⟨Z440,(R (R Z1294 u58 58) u154 154),(R (R Z2165 u105 105) u110 110),Z3613⟩,⟨(R u6 Z642 6),Z1457,Z2392,Z3946⟩,⟨(R u50 Z854 50),(R (R Z1661 u49 49) u161 161),(R u120 Z2782 120),Z4033⟩⟩,⟨⟨(R u70 Z278 70),(R u7 Z1118 7),(R u7 Z1967 7),Z3353⟩,⟨(R u43 Z478 43),(R (R Z1345 u59 59) u155 155),Z2263,Z3816⟩,⟨(R u7 Z694 7),(R Z1502 u32 32),Z2435,Z3970⟩,⟨(R u51 Z902 51),(R Z1743 u114 114),(R u120 Z2835 120),Z4055⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4085,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z981,(R (R (R Z1825 u44 44) u52 52) u164 164),Z3052⟩,⟨(R u7 (R u6 Z316 6) 7),(R u120 Z1196 120),(R Z2035 u56 56),Z3441⟩,⟨(R (R Z552 u44 44) u140 140),Z1403,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3909⟩,⟨Z746,Z1550,(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179),Z3992⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4110,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1037,Z1880,(R u128 (R u123 Z3244 123) 128)⟩,⟨(R u1 Z386 1),Z1269,Z2117,Z3546⟩,⟨Z610,Z1428,Z2345,Z3933⟩,⟨(R u1 Z798 1),Z1584,(R (R Z2751 u113 113) u125 125),Z4016⟩⟩,⟨⟨⟨Z164,Z4145,Z164,Z164⟩,(R u70 Z1086 70),(R u6 Z1921 6),(R u128 Z3313 128)⟩,⟨Z451,(R Z1316 u89 89),(R (R Z2169 u110 110) u122 122),Z3661⟩,⟨(R u6 Z650 6),(R (R Z1477 u89 89) u125 125),Z2398,Z3951⟩,⟨(R u50 Z863 50),Z1693,(R u120 Z2793 120),Z4039⟩⟩,⟨⟨(R u7 Z292 7),(R u7 Z1126 7),(R u7 Z1977 7),Z3376⟩,⟨(R u43 Z490 43),Z1365,Z2267,Z3824⟩,⟨(R u7 Z701 7),Z1511,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3976⟩,⟨(R u51 Z916 51),(R u51 Z1749 51),Z2847,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4090 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,Z999,Z1841,Z3178⟩,⟨(R u71 (R u70 Z342 70) 71),(R u120 Z1207 120),(R u120 Z2051 120),Z3470⟩,⟨Z564,Z1407,(R (R Z2328 u105 105) u125 125),(R Z3913 u32 32)⟩,⟨Z771,Z1561,Z2700,Z3998⟩⟩,⟨⟨⟨Z88,Z4115,Z88,Z88⟩,Z1045,Z1886,Z3257⟩,⟨(R (R Z417 u89 89) u105 105),Z1275,Z2135,Z3582⟩,⟨Z618,Z1434,Z2354,Z3937⟩,⟨(R (R Z814 u49 49) u145 145),(R u128 Z1620 128),(R u50 Z2759 50),Z4021⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4161,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1095 70),(R u70 Z1935 70),Z3320⟩,⟨Z459,(R (R Z1320 u89 89) u122 122),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3690⟩,⟨(R u70 Z664 70),Z1481,Z2411,Z3955⟩,⟨Z876,(R u50 Z1707 50),(R u51 Z2817 51),Z4046⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u71 Z1139 71),(R u71 Z1993 71),Z3384⟩,⟨Z503,Z1377,(R Z2272 u107 107),Z3896⟩,⟨(R u71 Z714 71),Z1516,(R u128 Z2467 128),Z3980⟩,⟨Z929,(R u51 (R u43 Z1760 43) 51),(R u120 Z2898 120),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4097 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1003,Z1849,(R (R (R Z3182 u61 61) u64 64) u190 190)⟩,⟨Z368,(R u57 Z1225 57),(R u57 Z2070 57),Z3491⟩,⟨Z574,Z1413,Z2335,Z3917⟩,⟨Z784,Z1565,(R (R (R Z2722 u49 49) u61 61) u181 181),Z4006⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4122,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1055 u69 69),Z1895,(R u128 Z3300 128)⟩,⟨Z431,Z1286,(R (R Z2142 u58 58) u170 170),Z3602⟩,⟨(R Z627 u69 69),(R (R Z1451 u61 61) u157 157),(R u43 Z2387 43),Z3941⟩,⟨(R (R Z840 u89 89) u113 113),(R u1 Z1644 1),(R u50 Z2770 50),Z4029⟩⟩,⟨⟨(R u70 Z271 70),(R u70 Z1103 70),(R u70 Z1950 70),Z3325⟩,⟨Z468,Z1333,(R (R (R u43 Z2196 43) u59 59) u171 171),Z3756⟩,⟨(R u70 Z676 70),Z1490,(R Z2429 u107 107),Z3962⟩,⟨(R Z896 u114 114),Z1721,(R u51 Z2823 51),(R Z4050 u32 32)⟩⟩,⟨⟨(R u71 Z308 71),(R u71 Z1152 71),(R u71 Z2002 71),Z3390⟩,⟨(R Z526 u107 107),Z1384,Z2280,Z3901⟩,⟨(R u71 Z723 71),Z1520,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3984⟩,⟨(R Z950 u115 115),(R (R Z1797 u107 107) u115 115),(R u128 (R u120 Z2905 120) 128),Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4079,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z976 u52 52) u148 148),(R (R (R Z1820 u44 44) u52 52) u164 164),(R u123 (R u121 Z3029 121) 123)⟩,⟨(R u71 Z313 71),(R (R Z1187 u32 32) u56 56),Z2016,Z3422⟩,⟨Z538,Z1395,(R (R Z2301 u61 61) u173 173),Z3906⟩,⟨(R u71 Z732 71),Z1534,(R (R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59) u179 179),(R Z3989 u32 32)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4104,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1032,(R Z1874 u5 5),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u1 Z382 1),(R u57 Z1234 57),(R u57 (R u43 Z2080 43) 57),Z3519⟩,⟨(R Z601 u5 5),Z1421,Z2341,Z3924⟩,⟨Z791,Z1573,(R (R Z2747 u113 113) u125 125),Z4013⟩⟩,⟨⟨⟨Z161,Z4139,Z161,Z161⟩,(R u6 Z1074 6),(R u6 Z1915 6),(R u128 (R u120 Z3307 120) 128)⟩,⟨Z442,(R (R Z1295 u58 58) u154 154),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3632⟩,⟨(R u6 Z644 6),Z1462,(R u43 Z2394 43),Z3947⟩,⟨Z856,(R u65 Z1670 65),(R u120 Z2783 120),Z4034⟩⟩,⟨⟨(R u70 Z279 70),(R u7 Z1120 7),(R u7 Z1968 7),Z3372⟩,⟨Z480,(R (R Z1346 u59 59) u155 155),Z2264,Z3817⟩,⟨(R u7 Z695 7),Z1508,Z2437,Z3973⟩,⟨(R u51 Z905 51),(R Z1744 u114 114),(R u120 Z2836 120),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4087,(R u65 Z21 65),(R u65 Z21 65)⟩,Z985,Z1836,(R u128 (R u123 Z3083 123) 128)⟩,⟨(R u7 (R u6 Z317 6) 7),Z1200,Z2038,Z3443⟩,⟨(R (R Z553 u44 44) u140 140),Z1404,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3910⟩,⟨Z752,Z1552,(R u120 Z2690 120),Z3993⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4111,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1039,Z1881,(R u128 Z3247 128)⟩,⟨(R u65 Z396 65),Z1271,Z2122,Z3550⟩,⟨Z612,Z1429,Z2346,Z3934⟩,⟨(R u1 Z800 1),Z1585,(R (R Z2752 u113 113) u125 125),Z4017⟩⟩,⟨⟨⟨Z187,Z4146,Z187,Z187⟩,(R u70 Z1089 70),(R u6 Z1923 6),Z3317⟩,⟨Z453,(R (R Z1317 u89 89) u122 122),(R u43 Z2181 43),Z3663⟩,⟨(R u6 Z651 6),(R Z1478 u125 125),(R u43 Z2399 43),Z3952⟩,⟨Z866,(R u50 Z1696 50),(R u120 Z2794 120),Z4040⟩⟩,⟨⟨(R u7 Z295 7),(R u7 Z1127 7),(R u7 Z1978 7),Z3378⟩,⟨(R u43 Z493 43),(R u123 Z1368 123),Z2268,Z3854⟩,⟨(R u7 Z703 7),Z1512,(R (R Z2459 u64 64) u176 176),Z3977⟩,⟨Z919,(R u43 Z1751 43),(R u128 (R u120 Z2890 120) 128),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4091 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1000,Z1846,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 (R u70 Z343 70) 71),Z1210,(R u120 Z2054 120),Z3472⟩,⟨Z566,Z1408,Z2330,(R Z3914 u32 32)⟩,⟨Z772,Z1562,Z2703,Z3999⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4118,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1048,Z1889,(R u128 (R u120 Z3292 120) 128)⟩,⟨Z421,Z1277,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3585⟩,⟨Z619,Z1439,Z2382,Z3938⟩,⟨(R u65 Z821 65),(R u128 Z1629 128),(R u50 Z2760 50),Z4023⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4165,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1097 70),(R u70 Z1938 70),Z3321⟩,⟨Z460,(R Z1321 u122 122),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3696⟩,⟨(R u70 Z667 70),Z1486,Z2412,Z3956⟩,⟨Z882,(R u50 Z1710 50),(R u51 Z2819 51),Z4047⟩⟩,⟨⟨(R u71 Z301 71),(R u71 Z1142 71),(R u71 Z1997 71),Z3385⟩,⟨Z506,Z1378,(R Z2273 u107 107),Z3897⟩,⟨(R u71 Z717 71),Z1517,(R u128 Z2480 128),Z3981⟩,⟨Z935,(R u51 (R u43 Z1763 43) 51),(R u128 (R u120 Z2900 120) 128),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4099 u32 32),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1004,Z1850,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R u1 Z370 1),(R u57 Z1226 57),(R u57 Z2072 57),Z3495⟩,⟨Z577,Z1414,Z2336,Z3918⟩,⟨Z786,Z1566,(R (R (R Z2725 u49 49) u61 61) u181 181),Z4009⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4132,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1057,(R Z1901 u69 69),(R u128 (R u120 Z3301 120) 128)⟩,⟨Z433,(R (R Z1291 u58 58) u154 154),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3606⟩,⟨(R Z628 u69 69),(R (R Z1452 u61 61) u157 157),(R u43 Z2388 43),Z3942⟩,⟨Z845,(R u1 Z1647 1),(R u50 Z2771 50),Z4030⟩⟩,⟨⟨(R u70 Z272 70),Z1105,(R Z1952 u110 110),Z3328⟩,⟨Z469,Z1334,Z2260,Z3810⟩,⟨(R Z682 u110 110),Z1491,(R Z2430 u107 107),Z3963⟩,⟨(R Z897 u114 114),Z1724,(R u51 Z2824 51),Z4051⟩⟩,⟨⟨(R u71 Z309 71),(R u71 Z1153 71),(R u71 Z2003 71),Z3412⟩,⟨Z527,Z1385,Z2283,Z3902⟩,⟨(R u71 Z726 71),Z1525,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3985⟩,⟨Z951,(R (R Z1798 u107 107) u115 115),(R u120 Z2908 120),Z4075⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
