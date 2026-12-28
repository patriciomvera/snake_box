import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s2460678 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 15704662122) (lf 286739) (lf 286739)) (lf 128105521225897) (lf 864796144299262110) (lf 68727060930637)) (node (node (lf 1695919) (lf 12885688384) (lf 1695919) (lf 1695919)) (lf 16040583343) (lf 43985364615176) (lf 16711884985)) (node (lf 252219172996677640) (lf 12819308727) (lf 1712209) (lf 3178785)) (node (lf 8191210140627843104918) (lf 104466222637210) (lf 138553096568988) (lf 14227767301))) (node (node (node (lf 172037) (lf 131951596797976) (lf 172037) (lf 172037)) (lf 129204227498147) (lf 141300197728433) (lf 7584211051)) (node (node (lf 3422740499) (lf 136353669906516) (lf 3422740499) (lf 3422740499)) (lf 106114751766697) (lf 12175256455500821782594) (lf 901214)) (node (lf 10404368998033204142098) (lf 66524279136297) (lf 745555) (lf 3309881)) (node (lf 3422855203) (lf 68723839311917) (lf 14966964382) (lf 1187975))) (node (node (node (lf 40134926082057) (lf 102266661453876) (lf 40134926082057) (lf 40134926082057)) (lf 7315365933) (lf 13624713411) (lf 131957436039342)) (node (node (lf 83417800140907063963435012) (lf 138555109113976) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1482805) (lf 5436448837) (lf 3195139)) (node (lf 4093911069) (lf 136901614297269) (lf 5570617367) (lf 3211601)) (node (lf 88253503491431971867082756) (lf 106115557138605) (lf 136905372803273) (lf 14630838362))) (node (node (node (lf 1286289) (lf 128655075131446) (lf 1286289) (lf 1286289)) (lf 3154468903) (lf 954875284611965060) (lf 132506789224625)) (node (lf 3691192343) (lf 103366442524836) (lf 7449747535) (lf 3211535)) (node (lf 2080595991) (lf 9150449853405433594008) (lf 51683154018330) (lf 1089553)) (node (lf 96218610196643) (lf 4228341815) (lf 130857723322538) (lf 12080783412)))) (node (node (node (node (lf 1204357) (lf 16912449553) (lf 1204357) (lf 1204357)) (lf 8560118005452542083208) (lf 35738356260897) (lf 110016824881924623630434348)) (node (node (lf 270353) (lf 138551351017536) (lf 270353) (lf 270353)) (lf 35737416605737) (lf 128107132035269) (lf 136904835801273)) (node (lf 101715631349909) (lf 12819292311) (lf 62128917192781) (lf 3178789)) (node (lf 35736342732825) (lf 1548349) (lf 6510338139) (lf 786437))) (node (node (node (lf 1220741) (lf 100066832859176) (lf 1220741) (lf 1220741)) (lf 837765199746654370) (lf 9445602264933595545760) (lf 7584211023)) (node (node (lf 10403094675) (lf 131956025983066) (lf 10403094675) (lf 10403094675)) (lf 7084346957107568115856) (lf 129206509478091) (lf 7382745150)) (node (lf 120409073885339) (lf 66524816023605) (lf 6107586579) (lf 3277119)) (node (lf 11208532131) (lf 95507501207548606221221916) (lf 53332622835744) (lf 12080021511))) (node (node (node (lf 110512261243017) (lf 119858847760436) (lf 110512261243017) (lf 110512261243017)) (lf 15906218155) (lf 5704818755) (lf 62129789829200)) (node (lf 99516339626131) (lf 29140480991253) (lf 13758980293) (lf 3350935)) (node (lf 12684861595) (lf 106115288703145) (lf 5503500310) (lf 3195245)) (node (lf 99517413531813) (lf 139101174472861) (lf 136355549880520) (lf 15704580202))) (node (node (node (lf 1679517) (lf 105565599039546) (lf 1679517) (lf 1679517)) (lf 7449468967) (lf 5302198343) (lf 8892402629997261095088)) (node (lf 87421443301523) (lf 846777897163456660) (lf 7449731143) (lf 3326223)) (node (lf 6375596055) (lf 34638710399003) (lf 14967070875) (lf 11274616837)) (node (lf 819750800968704134) (lf 4228309023) (lf 1941613) (lf 12483436602)))) (node (node (node (node (lf 1335431) (lf 100065759117336) (lf 1335431) (lf 1335431)) (lf 25841543503907) (lf 292768064666533920) (lf 139104127639757)) (node (node (lf 1319057) (lf 128656283091016) (lf 1319057) (lf 1319057)) (lf 91882494582086001678942224) (lf 8560262142083443769540) (lf 8389492796)) (node (lf 7969714099905612644488) (lf 35737953558581) (lf 132505178595529) (lf 3195179)) (node (lf 87045020344130017658339344) (lf 33539064504365) (lf 6510338127) (lf 16107044869))) (node (node (node (lf 73735) (lf 116559507521576) (lf 73735) (lf 73735)) (lf 1417261) (lf 1597507) (lf 7449960527)) (node (node (lf 29138736029715) (lf 16107044960) (lf 29138736029715) (lf 29138736029715)) (lf 3557187619) (lf 129206509461699) (lf 141304224686273)) (node (lf 120409073868947) (lf 35737953443865) (lf 5704925204) (lf 3195205)) (node (lf 1351717) (lf 106115557187757) (lf 884772) (lf 12483354682))) (node (node (node (lf 237585) (lf 136351522422836) (lf 237585) (lf 237585)) (lf 12684992677) (lf 97926090784102505085681668) (lf 62129655382064)) (node (lf 117110136316053) (lf 270246767524986916) (lf 1712333) (lf 3326217)) (node (lf 1319069) (lf 136901614280873) (lf 136903762026649) (lf 3285391)) (node (lf 1368103) (lf 9298023808194401632412) (lf 1925227) (lf 16644104312))) (node (node (node (lf 9961593105864873607174) (lf 12483035194) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702695) (lf 113812943986883) (lf 679987)) (node (lf 711652314142883974) (lf 34638307680279) (lf 14966989007) (lf 3277077)) (node (lf 12819112095) (lf 279256166205636650) (lf 16980336853) (lf 12214255621)) (node (lf 2066251531580122365960) (lf 106115691405471) (lf 8389501035) (lf 13422960712)))) (node (node (node (node (lf 1597603) (lf 116558433779736) (lf 1597603) (lf 1597603)) (lf 10994736881380318609451) (lf 106115691389105) (lf 1080994218401956012)) (node (node (lf 1812111379) (lf 119860995244116) (lf 1812111379) (lf 1812111379)) (lf 106114751783085) (lf 8560262142083443769480) (lf 17249050813)) (node (lf 1269787) (lf 35737953558569) (lf 696403) (lf 3309873)) (node (lf 864779649745649808) (lf 68723570860061) (lf 6376087631) (lf 16912449541))) (node (node (node (lf 1122439) (lf 131952670539816) (lf 1122439) (lf 1122439)) (lf 4094042157) (lf 5033746499) (lf 132507192090831)) (node (node (lf 29139004497941) (lf 136355146301546) (lf 29139004497941) (lf 29139004497941)) (lf 3691405331) (lf 1053955576194228418) (lf 141304157569216)) (node (lf 2214830107) (lf 94298575369917379513745432) (lf 14295802005) (lf 3244363)) (node (lf 29140078370853) (lf 103916399665309) (lf 901190) (lf 13422878792))) (node (node (node (lf 368669) (lf 109963377180726) (lf 368669) (lf 368669)) (lf 3288719403) (lf 117111747322053) (lf 141303419347177)) (node (lf 1237015) (lf 270246767524872212) (lf 1941709) (lf 3260685)) (node (lf 1302559) (lf 136902151184537) (lf 136354006204568) (lf 1105925)) (node (lf 3691323431) (lf 4362592315) (lf 60480320782378) (lf 10201735192))) (node (node (node (lf 1433735) (lf 138550948364346) (lf 1433735) (lf 1433735)) (lf 12819226795) (lf 44535120453641) (lf 2039929)) (node (lf 18143619768341) (lf 252231819058266134) (lf 14966972615) (lf 3162395)) (node (lf 14966579355) (lf 105016045559979) (lf 16980287693) (lf 12885426181)) (node (lf 97318121824421) (lf 105015911309471) (lf 68726792478765) (lf 14630920282))))) (node (node (node (node (node (lf 548883) (lf 16107044881) (lf 548883) (lf 548883)) (lf 6789194545579406164104) (lf 864796144030826654) (lf 68727060930605)) (node (node (lf 927837191354318982) (lf 128655746220096) (lf 927837191354318982) (lf 927837191354318982)) (lf 8781505959783715651750) (lf 128106595147973) (lf 141303956185305)) (node (lf 88520954929301) (lf 12416639143) (lf 53331750412361) (lf 3211553)) (node (lf 1318945) (lf 855787295844155546) (lf 138552693850268) (lf 14228168788))) (node (node (node (lf 303109) (lf 136349643374616) (lf 303109) (lf 303109)) (lf 129205167038635) (lf 141300197728417) (lf 62129856929871)) (node (node (lf 5570224147) (lf 138552693194836) (lf 5570224147) (lf 5570224147)) (lf 132503030833321) (lf 12175328513094859710530) (lf 901182)) (node (lf 102815008792731) (lf 66524279136281) (lf 680003) (lf 3178813)) (node (lf 2886000675) (lf 68723839311901) (lf 6510329936) (lf 10201653272))) (node (node (node (lf 79790579942186610048679940) (lf 105565196386356) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879686315) (lf 111063963566275) (lf 131407344681134)) (node (lf 83418980732527781374738436) (lf 31339638579237) (lf 7315529805) (lf 3219847)) (node (lf 4093878293) (lf 106115288719529) (lf 6375923735) (lf 3342673)) (node (lf 95119098552483) (lf 106115557138589) (lf 136905372803241) (lf 786439))) (node (node (node (lf 1679505) (lf 131953610063926) (lf 1679505) (lf 1679505)) (lf 4228243499) (lf 1630279) (lf 141303419117745)) (node (lf 3691175955) (lf 103366442524820) (lf 5302214727) (lf 3244303)) (node (lf 4228112411) (lf 9150449853405433495704) (lf 50033282596890) (lf 1187973)) (node (lf 100616656707747) (lf 4228341807) (lf 1071986469458493610) (lf 12214255633)))) (node (node (node (node (lf 1335429) (lf 16912621692) (lf 1335429) (lf 1335429)) (lf 8560118009301034123400) (lf 35738356228129) (lf 139104396091627)) (node (node (lf 401425) (lf 116561655005256) (lf 401425) (lf 401425)) (lf 62126769446957) (lf 114912455598217) (lf 1153058409375531192)) (node (lf 119307817394325) (lf 12282290327) (lf 62128917192777) (lf 3227941)) (node (lf 53328528777241) (lf 35738222026805) (lf 6510338127) (lf 1089632))) (node (node (node (lf 1351813) (lf 102265856147496) (lf 1351813) (lf 1351813)) (lf 1053937981860438178) (lf 9445602264933595480224) (lf 7584210991)) (node (node (lf 10403111059) (lf 136354072559706) (lf 10403111059) (lf 10403111059)) (lf 8855301943827497320592) (lf 129206375243971) (lf 7382745150)) (node (lf 102815008776339) (lf 31339638497305) (lf 1744981) (lf 3309887)) (node (lf 11476967587) (lf 95509714830349899919622172) (lf 6510215200) (lf 12080701492))) (node (node (node (lf 6198790635083801870468) (lf 12080382004) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879686309) (lf 5167980613) (lf 62129789829168)) (node (lf 117110136283283) (lf 33538930286629) (lf 1679563) (lf 3178761)) (node (lf 1286299) (lf 106115288703129) (lf 6308806678) (lf 3244397)) (node (lf 774711505958748292) (lf 139100905971885) (lf 136355549880488) (lf 16107044871))) (node (node (node (lf 1679533) (lf 109963645616186) (lf 1679533) (lf 1679533)) (lf 7449600047) (lf 598087) (lf 9445818464107209818288)) (node (lf 100615582834835) (lf 1499191) (lf 7449862223) (lf 3178773)) (node (lf 6375858207) (lf 33539064487963) (lf 14698504347) (lf 11275378728)) (node (lf 819750800901554310) (lf 96111964126363120197550110) (lf 7584194667) (lf 12885426193)))) (node (node (node (node (lf 1597575) (lf 102264782405656) (lf 1597575) (lf 1597575)) (lf 58827831861283) (lf 292768064398032928) (lf 139104127639725)) (node (node (lf 1450129) (lf 131954818023496) (lf 1450129) (lf 1450129)) (lf 91882494649641645491191824) (lf 7969930299079227113608) (lf 1024060)) (node (lf 7969822186296669536392) (lf 31339772813353) (lf 132505178579145) (lf 3309867)) (node (lf 106113677910169) (lf 33539064504349) (lf 6510338079) (lf 16107217008))) (node (node (node (lf 188423) (lf 119858042454056) (lf 188423) (lf 188423)) (lf 3288703019) (lf 4765294659) (lf 7449960495)) (node (node (lf 46730922074131) (lf 16643981408) (lf 46730922074131) (lf 46730922074131)) (lf 3557187603) (lf 129207314800843) (lf 141303956250817)) (node (lf 837756402579759250) (lf 66524816023593) (lf 46734747664404) (lf 3227973)) (node (lf 29139809902627) (lf 106115557187741) (lf 557092) (lf 12885426183))) (node (node (node (lf 368657) (lf 138550545711156) (lf 368657) (lf 368657)) (lf 15906218149) (lf 112713432342723) (lf 141303419363561)) (node (lf 117110136348821) (lf 270246767524986900) (lf 15906513101) (lf 3178765)) (node (lf 12684861589) (lf 136901614280857) (lf 136903761928345) (lf 3252619)) (node (lf 30239321546787) (lf 9298023808193998979228) (lf 61030211084363) (lf 16912449543))) (node (node (node (lf 1433745) (lf 128655343566906) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 113263121064070) (lf 671794)) (node (lf 819742003801809030) (lf 34638307581975) (lf 16040730831) (lf 3162391)) (node (lf 14966595743) (lf 279256166205636634) (lf 14698586269) (lf 12214902838)) (node (lf 252227970163589156) (lf 106115691372719) (lf 7315742797) (lf 14227767313)))) (node (node (node (node (lf 873787397950718084) (lf 119856968712216) (lf 873787397950718084) (lf 873787397950718084)) (lf 102816082665643) (lf 141300197744825) (lf 1135039063399170220)) (node (node (lf 3422724115) (lf 14227865684) (lf 3422724115) (lf 3422724115)) (lf 106114751783081) (lf 8560262142083443753096) (lf 16980484285)) (node (lf 50031738724379) (lf 35737953558553) (lf 6107603027) (lf 3195187)) (node (lf 1335331) (lf 35738221977645) (lf 6376087583) (lf 16912523388))) (node (node (node (lf 1237127) (lf 136350717116456) (lf 1237127) (lf 1237127)) (lf 7315267629) (lf 5570617411) (lf 132507192090799)) (node (node (lf 46731190542357) (lf 138554169589866) (lf 46731190542357) (lf 46731190542357)) (lf 3959840803) (lf 1679437) (lf 141303889133760)) (node (lf 1946378261) (lf 106115288719541) (lf 118761551593620) (lf 3293515)) (node (lf 3020234789) (lf 139100906021045) (lf 901158) (lf 14227767303))) (node (node (node (lf 630813) (lf 116560447045686) (lf 630813) (lf 630813)) (lf 3288719399) (lf 918844288368394372) (lf 132507057856689)) (node (lf 1677910035) (lf 101716973625493) (lf 1695823) (lf 3293453)) (node (lf 2214846487) (lf 136901614182553) (lf 1794139) (lf 1089543)) (node (lf 3691307043) (lf 4362592311) (lf 130307900137643) (lf 11274616849))) (node (node (node (lf 1695879) (lf 109964048269376) (lf 1695879) (lf 1695879)) (lf 16040452267) (lf 44535120437257) (lf 17249018089)) (node (lf 18143619751945) (lf 279253966913847318) (lf 16040714439) (lf 3195163)) (node (lf 12819095703) (lf 105016045559963) (lf 16980287645) (lf 12885991488)) (node (lf 128104447402149) (lf 7084410014100092207262) (lf 8389533805) (lf 786449))))) (node (node (node (node (node (lf 548899) (lf 16107315312) (lf 548899) (lf 548899)) (lf 8560118009301034123428) (lf 860289795624386718) (lf 8389501005)) (node (node (lf 1187857) (lf 131954281152576) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 128107668906183) (lf 141303956185273)) (node (lf 119307280507029) (lf 105015642742935) (lf 62128917192783) (lf 3277089)) (node (lf 53328528793625) (lf 103366643761306) (lf 1826911) (lf 14630469637))) (node (node (node (lf 565253) (lf 138548666662936) (lf 565253) (lf 565253)) (lf 129205167055019) (lf 7121298999747529801888) (lf 925807)) (node (node (lf 3422773267) (lf 14630518874) (lf 3422773267) (lf 3422773267)) (lf 132504104607917) (lf 12175328519692063703115) (lf 770110)) (node (lf 102814874558611) (lf 35737953542185) (lf 679955) (lf 3277117)) (node (lf 3422871587) (lf 68723570810925) (lf 6510329888) (lf 11274616839))) (node (node (node (lf 79791760533807327459983364) (lf 109963242962996) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11611234469) (lf 1613893) (lf 1974385)) (node (lf 99516071190675) (lf 31339638579221) (lf 7315497029) (lf 3227907)) (node (lf 10805813403) (lf 106115288719513) (lf 6308905030) (lf 3318163)) (node (lf 99517145063587) (lf 139101174472885) (lf 132506789159081) (lf 1106016))) (node (node (node (lf 1286277) (lf 136351656640566) (lf 1286277) (lf 1286277)) (lf 7449468971) (lf 4899528771) (lf 9445818464107210014928)) (node (lf 3691241495) (lf 101167217803412) (lf 6375989323) (lf 3260687)) (node (lf 6375596059) (lf 1531963) (lf 423388398255423514) (lf 10200743941)) (node (lf 100617059377319) (lf 4228341791) (lf 129758144315562) (lf 12215001142)))) (node (node (node (node (lf 1597573) (lf 92369177608216) (lf 1597573) (lf 1597573)) (lf 8560118009301034107016) (lf 35738356162593) (lf 132507057873101)) (node (node (lf 663569) (lf 119860189937736) (lf 663569) (lf 663569)) (lf 62126769446953) (lf 128107668906181) (lf 2072701)) (node (lf 119309428007061) (lf 855785096552431766) (lf 101553901283135817486237712) (lf 3227943)) (node (lf 53330676293661) (lf 35738222026781) (lf 794719) (lf 15704342533))) (node (node (node (lf 1613957) (lf 105564391079976) (lf 1613957) (lf 1613957)) (lf 1053944579064430763) (lf 9445602264933327044768) (lf 909419)) (node (node (lf 84672462880915) (lf 138553095848026) (lf 84672462880915) (lf 84672462880915)) (lf 3691421747) (lf 129207314784459) (lf 141304224751857)) (node (lf 120407194820755) (lf 66524279119913) (lf 46734814781461) (lf 3350935)) (node (lf 11476983971) (lf 95509714816837451367415836) (lf 7315431461) (lf 12214919222))) (node (node (node (lf 7379382255801213173892) (lf 128654940913716) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12685025453) (lf 5704851525) (lf 508967238280806448)) (node (lf 99516339658901) (lf 33538930286613) (lf 15906480331) (lf 3211529)) (node (lf 10805813397) (lf 136902151184565) (lf 136903762026697) (lf 3309933)) (node (lf 810740302977712260) (lf 139100905971869) (lf 131957033337000) (lf 16107233392))) (node (node (node (lf 918828892453732484) (lf 116560715481146) (lf 918828892453732484) (lf 918828892453732484)) (lf 4058562945784431853606) (lf 581699) (lf 9445818464106941382832)) (node (lf 100615985504407) (lf 34638441930791) (lf 14027448523) (lf 3195157)) (node (lf 10805829787) (lf 34638576115755) (lf 122060489179290) (lf 12080021509)) (node (lf 1384489) (lf 106115691405495) (lf 68727060930667) (lf 12886089792)))) (node (node (node (node (lf 1335443) (lf 105563317338136) (lf 1335443) (lf 1335443)) (lf 10994520702001000833058) (lf 292766964886405152) (lf 139104396091597)) (node (node (lf 1712273) (lf 136352864600136) (lf 1712273) (lf 1712273)) (lf 91882494649641645356941328) (lf 8560226109437932765320) (lf 8389492796)) (node (lf 7969822190145161576584) (lf 31339772813337) (lf 941365585509941392) (lf 3178801)) (node (lf 106113677893785) (lf 68723570860085) (lf 778331) (lf 16643981317))) (node (node (node (lf 319495) (lf 11275075624) (lf 319495) (lf 319495)) (lf 3020251173) (lf 5033730115) (lf 909391)) (node (node (lf 46731190509587) (lf 16912449632) (lf 46731190509587) (lf 46731190509587)) (lf 3959873587) (lf 129207314768067) (lf 141304157634800)) (node (lf 981871590655615122) (lf 66524816023577) (lf 5704810516) (lf 3342661)) (node (lf 2751766563) (lf 139101174472891) (lf 7248314404) (lf 12886007872))) (node (node (node (lf 630801) (lf 102266795671606) (lf 630801) (lf 630801)) (lf 15906349229) (lf 117111478853827) (lf 132507192074417)) (node (lf 7822122132367603810436) (lf 252230719546621972) (lf 1679557) (lf 3195149)) (node (lf 1286293) (lf 106115288604825) (lf 136354006204616) (lf 3187075)) (node (lf 2751782947) (lf 1564735) (lf 60480388161610) (lf 16912539772))) (node (node (node (lf 1695889) (lf 131953878499386) (lf 1695889) (lf 1695889)) (lf 16040468655) (lf 113263053914246) (lf 2039991)) (node (lf 819742003734659206) (lf 279253966913945638) (lf 14966972619) (lf 3227927)) (node (lf 10671579287) (lf 270248416591036442) (lf 16980336845) (lf 12482723845)) (node (lf 252224121671548936) (lf 106115691372703) (lf 7315742765) (lf 14228267092)))) (node (node (node (node (lf 1089541) (lf 10201333784) (lf 1089541) (lf 1089541)) (lf 129204361732267) (lf 141300197744801) (lf 1957999)) (node (node (lf 5570207763) (lf 128657088397396) (lf 5570207763) (lf 5570207763)) (lf 132503030849705) (lf 1663051) (lf 140754468831420)) (node (lf 50031738707987) (lf 66524816023607) (lf 5704933443) (lf 3227955)) (node (lf 2617548835) (lf 35738221977629) (lf 778319) (lf 1187847))) (node (node (node (lf 1368199) (lf 138549740404776) (lf 1368199) (lf 1368199)) (lf 4094009381) (lf 369335856072785987) (lf 131957436268750)) (node (node (lf 46732801155093) (lf 136355548954736) (lf 46732801155093) (lf 46732801155093)) (lf 3959840787) (lf 5167996997) (lf 3162371)) (node (lf 4093878299) (lf 101717107974313) (lf 6376022087) (lf 3342667)) (node (lf 3557105701) (lf 139100906021037) (lf 573478) (lf 14228185172))) (node (node (node (lf 630829) (lf 119858981978166) (lf 630829) (lf 630829)) (lf 4228259887) (lf 954873085387358340) (lf 132507057660081)) (node (lf 30238650343447) (lf 103915996881045) (lf 5436465223) (lf 3326221)) (node (lf 4228128799) (lf 7084382990303170461848) (lf 51683154083914) (lf 1106053)) (node (lf 3691372583) (lf 4362592303) (lf 131407411765419) (lf 11275477032))) (node (node (node (lf 1433759) (lf 116561118134336) (lf 1433759) (lf 1433759)) (lf 12819226791) (lf 40136872591368) (lf 17249018041)) (node (lf 252219172996694036) (lf 279253416822489110) (lf 16040845519) (lf 3244315)) (node (lf 14966579351) (lf 105015911211163) (lf 138553096569036) (lf 13422362629)) (node (lf 128104984289445) (lf 864796144299327662) (lf 7584194637) (lf 1187936))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16643981329) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560081976655523119240) (lf 1581121) (lf 8389500973)) (node (node (lf 139273) (lf 136352327729216) (lf 139273) (lf 139273)) (lf 35737416622121) (lf 119311039013061) (lf 141303956054201)) (node (lf 119307817394327) (lf 12819292327) (lf 53331750395977) (lf 3293473)) (node (lf 53330676293663) (lf 104466155389082) (lf 6510338139) (lf 14630821978))) (node (node (node (lf 1122437) (lf 98967321215016) (lf 1122437) (lf 1122437)) (lf 129205167022243) (lf 9445602264933595545776) (lf 7584210991)) (node (node (lf 10134659219) (lf 128657491050586) (lf 10134659219) (lf 10134659219)) (lf 132504104607913) (lf 113813212455107) (lf 7382745150)) (node (lf 120407060603027) (lf 35737953542169) (lf 6107586627) (lf 3309885)) (node (lf 225203073663139875) (lf 68723570810909) (lf 53332622835744) (lf 11275395112))) (node (node (node (lf 79791760605864921497911300) (lf 116560312827956) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12684992683) (lf 46734412128323) (lf 62129856716849)) (node (lf 117108257235091) (lf 33538661834773) (lf 14027432139) (lf 3260675)) (node (lf 10537361557) (lf 101717107875993) (lf 6308904982) (lf 3178861)) (node (lf 99517413499043) (lf 139101174472877) (lf 136904835670185) (lf 15704342535))) (node (node (node (lf 1417373) (lf 138550679928886) (lf 1417373) (lf 1417373)) (lf 4228243495) (lf 4899528771) (lf 9445818464107210014896)) (node (lf 84022336846697872777953286) (lf 103366241058964) (lf 6375989319) (lf 3293455)) (node (lf 4228112407) (lf 34638710399027) (lf 14967070923) (lf 10201636888)) (node (lf 783718705347707014) (lf 4228309039) (lf 130857655943338) (lf 12482723857)))) (node (node (node (node (lf 1204359) (lf 98966247473176) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 292768064666533936) (lf 132507057873069)) (node (node (lf 1187977) (lf 13422559304) (lf 1187977) (lf 1187977)) (lf 91880723694654925561987088) (lf 128106595131529) (lf 1024108)) (node (lf 6789122479188201341064) (lf 1515577) (lf 114912858317001) (lf 3309863)) (node (lf 53330676293657) (lf 68723839311931) (lf 6510338079) (lf 15704563818))) (node (node (node (lf 1105927) (lf 109962437656616) (lf 1105927) (lf 1105927)) (lf 1053944579064422562) (lf 9445602263833815416992) (lf 7449960495)) (node (node (lf 1220629) (lf 15704342624) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 120410416439491) (lf 141304224751809)) (node (lf 120409073901723) (lf 66524279119897) (lf 5704925252) (lf 3178821)) (node (lf 93469629776035) (lf 106115557187765) (lf 884804) (lf 12482723847))) (node (node (node (lf 7379454313395251101828) (lf 131953475846196) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906250925) (lf 5704884293) (lf 62129789599792)) (node (lf 117108525703317) (lf 33538661720085) (lf 14027432133) (lf 3227913)) (node (lf 12684894365) (lf 101716973658265) (lf 119311307448473) (lf 3342701)) (node (lf 810742502000967812) (lf 7084401006900703232156) (lf 136355079848104) (lf 16643981319))) (node (node (node (lf 647199) (lf 119859250413626) (lf 647199) (lf 647199)) (lf 11879702699) (lf 647239) (lf 9445818463007429755056)) (node (lf 100615985488019) (lf 34638307680295) (lf 14027448519) (lf 3227925)) (node (lf 10805829783) (lf 34638576115739) (lf 14698586317) (lf 12080685108)) (node (lf 26940786663461) (lf 106115691405487) (lf 62129722712109) (lf 13422362641)))) (node (node (node (node (lf 1597587) (lf 109961363914776) (lf 1597587) (lf 1597587)) (lf 10994736874783114616866) (lf 141300197744829) (lf 139104396091565)) (node (node (lf 1543675923) (lf 138551887888456) (lf 1543675923) (lf 1543675923)) (lf 97318524526761) (lf 8560262138234951729288) (lf 17249050861)) (node (lf 7969822190145161560200) (lf 66524279136309) (lf 1080978823360118928) (lf 3211569)) (node (lf 725166411895472272) (lf 68723570860077) (lf 6376087583) (lf 16644087928))) (node (node (node (lf 581639) (lf 128654135607336) (lf 581639) (lf 581639)) (lf 3288703013) (lf 5570601027) (lf 909359)) (node (node (lf 46732801122323) (lf 131957099724906) (lf 46732801122323) (lf 46732801122323)) (lf 3691405347) (lf 981897982156300482) (lf 141304157634752)) (node (lf 1286173) (lf 66524279021593) (lf 14564368581) (lf 3195211)) (node (lf 3557072931) (lf 103916399665325) (lf 7449665575) (lf 13422362631))) (node (node (node (lf 368645) (lf 105565330604086) (lf 368645) (lf 368645)) (lf 8707709976289488486564) (lf 117111747289283) (lf 141303419363537)) (node (lf 7822230220957683957892) (lf 270245118056103956) (lf 15906480325) (lf 3244301)) (node (lf 1548445) (lf 136902151184553) (lf 119311240331416) (lf 3219847)) (node (lf 3154452519) (lf 35738356244535) (lf 60480388161578) (lf 10200743953))) (node (node (node (lf 1302663) (lf 136351925076026) (lf 1302663) (lf 1302663)) (lf 11745452199) (lf 1646665) (lf 2031798)) (node (lf 1253401) (lf 279253966913945622) (lf 16040714443) (lf 3277079)) (node (lf 12819095707) (lf 279255615845777434) (lf 16980336797) (lf 12483338298)) (node (lf 252227970163572744) (lf 105015911309487) (lf 68726792478797) (lf 14630469649)))) (node (node (node (node (lf 73733) (lf 128653061865496) (lf 73733) (lf 73733)) (lf 102815948431523) (lf 106115557105825) (lf 7584211051)) (node (node (lf 1812127763) (lf 131955623329876) (lf 1812127763) (lf 1812127763)) (lf 132504104607919) (lf 58829979607107) (lf 7449862207)) (node (lf 10404224882845128286226) (lf 31339772715033) (lf 5704933395) (lf 3211577)) (node (lf 2885984291) (lf 68723839311925) (lf 778271) (lf 1105937))) (node (node (node (lf 1630343) (lf 100067638165556) (lf 1630343) (lf 1630343)) (lf 7315234853) (lf 13356277955) (lf 131957436268718)) (node (node (lf 46732801187861) (lf 138554572243056) (lf 46732801187861) (lf 46732801187861)) (lf 92484965266054652776169490) (lf 7315497035) (lf 3187075)) (node (lf 2214830101) (lf 101717107974297) (lf 6376022039) (lf 3178833)) (node (lf 3557138469) (lf 139100906021021) (lf 7382548518) (lf 14630469639))) (node (node (node (lf 9887797121271134814212) (lf 12214599734) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449485359) (lf 954875284410613892) (lf 141303419314353)) (node (lf 2080579607) (lf 846777897163456660) (lf 6376005711) (lf 3162383)) (node (lf 6375612447) (lf 9150449853405433594024) (lf 51683154083866) (lf 1187845)) (node (lf 88858040197222780681601030) (lf 4362592287) (lf 130857723322570) (lf 12080021521))) (node (node (node (lf 1695903) (lf 119859653066816) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 43985364631560) (lf 16712016057)) (node (lf 252215324504653832) (lf 105015777091735) (lf 8781650092566125297862) (lf 3277083)) (node (lf 14966841503) (lf 104466222637226) (lf 119860996178076) (lf 13422862408)) (node (lf 128105521160357) (lf 864796144299327646) (lf 7584194605) (lf 15704342545))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x230e18b831d1085 0x230c42b8329107d 0x231e1948856918b 0xb92464c0d10a75) (w 0x32c29d48cb838a 0x233e1a38114919b 0x1c2468c4410bbd 0x235636188d38dc2)) (q (w 0x1c436087570dc1 0x76c0ee88d7800e 0x17ec1cf869091b3 0x23761f086a291b7) (w 0x1b246fc3af0701 0x1cfa470c6130c22 0x1b4a471c6df0eaa 0x239602f86bd0eaa))) (q (q (w 0x23a605f88e7800e 0x1a475c4b50bc9 0x1b0c36a48ed8d7a 0x23be37086c380be) (w 0x179c12a84cd00d9 0x15d403644cd8bc2 0x1c0df88e491e3 0x23ce0ec82f491cb)) (q (w 0x14c247ac0e105ed 0x38c46c48f7815e 0xa0404148f981ca 0x23f62f585d691f7) (w 0x85247dc4fb11f5 0x146c339425984b2 0x24061e0806c91ff 0x1806300860300bd)))) (q (q (q (w 0x1b2301c44d0b65 0xc4c16a490389aa 0xe541684905855a 0xf1434e4907855e) (w 0x242e28d85329213 0x11bc2a284eb0b71 0x8c01082d4921b 0x1c32488c2af121f)) (q (w 0x8c2d9470d8ea6 0x11a42dc4913804a 0x245e31286a2922b 0x82a48cc3c700d9) (w 0x10ba48dc357054e 0x1624352491d854e 0x24862c286a4923f 0x242e01280211215))) (q (q (w 0x14ca491c38f0d25 0x249601280210a32 0x10a2493c3bb0701 0x1a82494c3c50676) (w 0xed41c0492b8c52 0x129e2538442925b 0x16c2497c58d0d49 0x1d5c37d49318bf6)) (q (w 0x1c409086e10df7 0x1a9427586a29267 0x24de0bf8402926b 0x1b237cc7550df1) (w 0x138435049398c2e 0x24f62c885a91277 0x20a49fc4630b71 0x18942dd494184fa))))) (q (q (q (q (w 0x251649287809287 0x16e24a3c46b0b79 0x185449c49498c4a 0x252e30a866e9273) (w 0x1a824a6c5910d51 0x17ec347494f8c6a 0x254e098856c92a3 0x255629085870abd)) (q (w 0x1ba24abc3d5125d 0x1092364c0710d92 0xb82374c349054e 0xd2448e4959875e) (w 0x24ee26f893a923b 0x16e24adc5fb0d21 0x1d44394495d88d6 0x1ca603883eb0dca))) (q (q (w 0x1a924afc25105c9 0x258e2c6896187b6 0x1e324b2c3db0d45 0xf8449749678be2) (w 0x25ae30e86a092d3 0x109a4b6c27f0415 0x54449c496f854e 0x25ce1e282e292e3)) (q (w 0x402478c57711e1 0xf1c47849758082 0x185c47849778d3a 0x135422f497992ee) (w 0x24661e4891892f7 0x25f634e857b1271 0x1ac44be85791231 0x1104264845e92ff)))) (q (q (q (w 0x1a9e1ec86a69303 0x1a3a4c1c44d0b5d 0x2f416945ed8bda 0x261e1cf8692930b) (w 0x15124c4c5f10d1d 0x1afc476498b88d6 0x23b61ea837e8d7f 0x1b524c6c2b30d7d)) (q (w 0x2f429848d591aa 0x17a4c8c519131f 0x23e43f246d38da6 0x26562f485b09327) (w 0xca4157838b05a1 0x26660e885ba932f 0x266e10181d1128d 0x25924cec0b905a5))) (q (q (w 0x12fc250499f8c5a 0xbe24d0c5d90bae 0x23bc03849a381c2 0x1b024d2c18d11df) (w 0x17ac2d746c18eae 0x26a61ed82f4934f 0x1a424d5c2b50ce5 0x113c2d749ad8be2)) (q (w 0x239a4d8c5f3135f 0x16f24d9c51d0a3e 0x112c2d749b583b2 0x26de19d842e8897) (w 0x1fa24dcc62d0b75 0xf541f0842b076a 0x26f628c85309377 0x18844dfc58d0d41)))))) (q (q (q (q (q (w 0x270e31685b89383 0x1a824e2c3d9123d 0x146433949c78c42 0x16a24e5c2b51393) (w 0x18b435049cd830a 0x1a924e8c58d139f 0x18742dc49d387aa 0x275e2f585b093ab)) (q (w 0x14ba4ecc5870b45 0x113429749db8a32 0x277e146864a93bb 0x151a4f0c0e10a8d) (w 0x63c2d249e38a32 0xb524f3c7ed13cb 0x6f42d949e9837a 0x27b61c4869293d7))) (q (q (w 0x262a4f7c0af1379 0xab433949f18a32 0x27d6231854493e7 0x1fa20edc1db0b75) (w 0x182c32147e98702 0x27e60de82d093ef 0x16ea4fdc50b0b45 0x2f416a49fd83b2)) (q (w 0x280631286a093ff 0x177a501c5e90b5d 0x1a5c3344a058bd2 0x281e04a80930cda) (w 0x14ea504c1bd0b61 0x3441b14a0b888a 0x10242d2435f86be 0x283e06582e6941b)))) (q (q (q (w 0x2752505c0af1415 0x4642af49d588c6 0x284e1ca86929423 0x19bc50ac5e90d1d) (w 0x2444e9842c942f 0x24c50b4a198126 0x17a43354a17812a 0x278250dc68f0c3a)) (q (w 0x3642a54a1d8a42 0x28862fd85ae943f 0x1fc2511c4450b5d 0x6c42d94a258926) (w 0x14842c38546944f 0x28ae1f086a49453 0x19ca516c5210a8d 0x18744ae4a2f86de))) (q (q (w 0x1b8e37180709463 0x2772519c3d90d45 0xdbc3f44a358a36 0x157c352811907aa) (w 0x1fa62ca85210ce6 0x1fa251bc61d0d45 0x1fe440586930712 0x28ee29086729473)) (q (w 0x2444dd4a3d855a 0x27dc33749bb8126 0x24c0398075140e 0x182c4004073812a) (w 0x24c30e862d0cd6 0x27de3508801812a 0x28e43fc86990fd1 0x1fa42c389f68fd3))))) (q (q (q (q (w 0x1fa651c87fd0ff2 0x126424d845508e9 0x25404787a100ea 0x27de2c48a0080eb) (w 0x1fe43fe87e9100a 0x281e1ea86a28fd3 0x14d251cc3550849 0x20043514a3f889a)) (q (w 0x1692400c6b11376 0x6f448249bb8282 0x29062358948920b 0x18603080630b05) (w 0x1842a68a410fe1 0x118c2358a2480c7 0x288c512c095011e 0x202c03185fb0b72))) (q (q (w 0x290e0e885bc80c7 0x19aa031c62500c5 0x2540498a150cf6 0x28543344a458c3a) (w 0x187404a8093148a 0x1d62e08074948b 0x1fc42358a450b71 0x2014030880b00ea)) (q (w 0x1acc4f3407580c6 0x285e405858d142e 0x1a0c2c68a1913cd 0x15443ec8a170d12) (w 0x201403087fd00ea 0x27c43f8406180c6 0x1ff4039858d0b82 0x1842b887f50d5a)))) (q (q (q (w 0x280440240618fd2 0x18603087fd0b1a 0x151451284450a5d 0x18e3fa85190b1a) (w 0x172a039c2af05a1 0xd141aa87e51002 0x125429880af021e 0x14bc2a3844501b2)) (q (w 0x254048808f0b1a 0x15542ac87f50a32 0x15c403087fd00c6 0x8440d340758fd2) (w 0x3040ea81b70562 0x1bb4003807100be 0x1d5c35e86df0daa 0x1f7439f87410eaa))) (q (q (w 0x1d7c32285c50a1a 0x84623b879d010a 0x18941a389930b75 0x43c10888050b96) (w 0x36404b8187031a 0x16342a385a30b4a 0x24404780850ebe 0x11b423780f70f3a)) (q (w 0x113c24a8531015e 0x1d43f6852f088a 0x1fd428c8095011e 0x1ff403185550ab2) (w 0x118c3f4857100c2 0x1b943a886f680eb 0x163c108c07101ce 0x151413488f9012e))))))) (q (q (q (q (q (q (w 0x16e448685bd0a92 0x1d429784490a62 0x1d7c031855901ee 0x1843fe879d010a) (w 0x1fa42b887f50a32 0x18e22084b880c3 0x19ca03ac7550dbd 0xab442a44b9855e)) (q (w 0xb429d4555855e 0xf44a046838052 0x1af626985148d13 0x1b7e439838f1105) (w 0xb94170815301a9 0x15ec2bc806c8def 0x1fa61fc88fa8fbb 0x21c414683d9081d))) (q (q (w 0x1a923f6c8351162 0x20061f487f18b3e 0x152a402c9bb0d25 0x11ac2a548fb81c2) (w 0xffc03e83fc9283 0xffe1ec885687fb 0x1c524c9c8dd0d46 0x279e147807100ea)) (q (w 0xe1c1bf81490999 0x285e34988a28293 0x10b421286b10712 0x17a428986689433) (w 0xec4451869100da 0x109435883890766 0x28963fa8783085a 0x80a522c5211131)))) (q (q (q (w 0x291e32581b1050a 0x1114524c5010925 0x29362c6889a9497 0x29463128a4f8d42) (w 0x108c0cb81450701 0x82c512804902de 0x250430e888b0b8a 0xa9c44d858d0d42)) (q (w 0xd0c3fa8a51113e 0x23f2512c30b01b2 0x25744454a53841e 0x73c00a80f094ab) (w 0x171410582050092 0x222c526894094af 0x5bc1d783b114ae 0x227c153842d084e))) (q (q (w 0xd0c3de878314a2 0x2896512830b01b2 0x18341c0814500d9 0x140433686690846) (w 0x88c50c81830b52 0x227444d81490b1a 0x187431682a70b8a 0x1e0c4a185bb113e)) (q (w 0x289418681d10fea 0x251c4454a198686 0x289418681d11432 0x5140cb49478686) (w 0x118c5244a1982da 0x29260d681ea944b 0x1a8252bc22706fd 0x88c1c14a598b12))))) (q (q (q (q (w 0x1434471807094b7 0x29764a888a291c7 0x206252fc24506fd 0x294444f4a6181c2) (w 0x19dc531c6b314a3 0x1240874a65928e 0x29a60d581ce94cf 0x35e054814701ad)) (q (w 0x29ae2e385530d15 0x19da536c3b50d39 0x29945358a6f928e 0x29a4524820494e3) (w 0x28640cb838700fa 0x10b41d783b30762 0x18944df4a49884e 0x2924153889f14e7))) (q (q (w 0x1fd43c185c71136 0x29c453289470f7a 0x1cc63ab87309493 0x29264a38a490ced) (w 0xdfa538c38906fd 0x96c17a4a75844a 0x1d4c3994a7784ba 0x297652e889e8e67)) (q (w 0x2926524835714dd 0xbe2360c6c1000d 0x29be15680e1062a 0x222c2e18a41113d) (w 0x5cc2164a799492 0x2924520888a94f7 0x199c269866c94fb 0x134c30e8a4e89a7)))) (q (q (q (w 0xecc1d8806d054e 0x29f444f82a7084e 0x1e0c1ab8a6314f2 0x14842a24a638fea) (w 0x1d1436d4a798b2a 0xbb44a146db80be 0xe9c3494a7f8d46 0x2a0e1f388ee9503)) (q (w 0x1802542c58d13f5 0x164c352460191aa 0xbd2543c3e911ab 0x17a544c26b04d2) (w 0x1a3c545c6050c0e 0x1c437087570daa 0x1fcc3c087bb127a 0xab418b8a89150e))) (q (q (w 0x60c2d54a8d9502 0x1d5c36a8a8a951f 0x1eec545c0710dc2 0x2a2454087f30f02) (w 0x13842d14a91855a 0x13865438a910b22 0x1a841f385911515 0x1e043dd84e10d46)) (q (w 0x13865408a870fe6 0x177a545c2490455 0x2274041806d0952 0x18842f4816d028a) (w 0x193c32888df0c3a 0x10a4142829b0542 0x1fd43c183af084e 0x10b2548ca650f7a)))))) (q (q (q (q (q (w 0x2a043004a8f951e 0x23c42bf4601950e 0xed421481510996 0x17a42ef86011146) (w 0x2a3c14282a10ca2 0x18ac3148621113a 0x1eec3fa87830c3a 0x211c53287f30f02)) (q (w 0x2924445850b1522 0x1802547c94710b6 0x60c45185a90b22 0x29dc213842d076a) (w 0x2a3c324864f050a 0x2a4442382ad062e 0x1fcc3c087bb0a16 0x2284524888b14ca))) (q (q (w 0xa164a3885b14c6 0x2a0a03ac07500e1 0x2a1c54086a3127a 0xb4434884bb047e) (w 0x1b41568317151a 0xec40c188471146 0xe241d783b50766 0x227c1538427085a)) (q (w 0x1eec3fa8783050a 0x251c42d87f30f02 0xa1653188a114ca 0x226a216c61d1331) (w 0x88c1bf4285850a 0x2666470869c8c03 0x2a0e306860f00d9 0x10ac0c18a8d1135)))) (q (q (q (w 0x298c450894710b6 0xa141a4884714ca 0x298e53e889f054e 0xe2434884e11135) (w 0x251c42d830f14c6 0x13861428349108e 0x10ac4b8c9710d39 0x1384531c8a3076a)) (q (w 0xa9c53287f50f06 0x3f2270ca7d113e 0xbcc23488d90162 0x19cc2dd85b90876) (w 0xab43f987810f76 0xfa4532842b0306 0x227c15384e10d46 0x20641a4884714fa))) (q (q (w 0x222c142830f06aa 0x27b44a3885b1492 0x29f444f82a714c6 0xa1653287f50f06) (w 0x17a0bcc1790701 0x1b5434785f90bee 0x18c403886e10eae 0x12408b42f39502)) (q (w 0x138618a88f48877 0x279a2fbc2230bc9 0x12cc27f45f98b26 0x199c279866e8dab) (w 0x13f4278866c8dc3 0x279e0ca842e928f 0x1a72524c4b30bbd 0x16343544a638c16))))) (q (q (q (q (w 0xed44b8842e94cb 0x2a3625985e494fb 0xa1644d89570509 0x452547c6210d45) (w 0x24bc44d4a918092 0x29f63588a7c9527 0x2a560c783270821 0x18a4c0c02d1301)) (q (w 0xa406b40638992 0x28660488a1881af 0x72a0e6c02b0399 0xac0e741cb8056) (w 0x11860168460839f 0x117a22dc02d08b5 0xf40f3445f805a 0x7ae01e81ea83cf))) (q (q (w 0xaaa0ccc0910331 0xec07a42ab8126 0x7a601e81e881eb 0x3c2079c03b01e5) (w 0x2440cb40f18076 0x8ce1198258832f 0x12a026c0390099 0x24c154404b8072)) (q (w 0x35601480d48127 0x145212cc0950a2d 0xe402742a9812a 0x1176016845c809f) (w 0x11d2239c03f08e5 0xb44bd4475807e 0x25604a86bc8a2b 0x29b228bc34d12b1)))) (q (q (q (w 0x91453446bd8d5e 0x30601080c092f7 0x1432023c01f008d 0x7c021450d811a) (w 0x7e00f80448087 0x77a022c02508a1 0xcc07341df806a 0x70601181c081cf)) (q (w 0x30a147c08b051d 0x2240c840c38042 0xa5604582948323 0xa4a148c08b0521) (w 0xfc3f442938116 0x1fa61ad8a6a88a3 0x25e2534c61f12b9 0x2444b849798d62))) (q (q (w 0x236601a88d88123 0x1a47cc03311f1 0x1b1c00346c58d8a 0x1b1e36c805e800f) (w 0x17a36bc6d700bd 0x1b94038405f8dba 0x1c637380708db3 0xafa36ec71d057d)) (q (w 0x1d5437942bf8e36 0x1b9e3ab86ec8dcb 0x1cda376c7570e21 0x1d5c3a446f38eae) (w 0xafe3ab82be8e23 0x1bba367c7530d9d 0x1d4c37a46ef8ea6 0x1c2e3a9870a8deb)))))))) (q (q (q (q (q (q (q (w 0x1b72362c7530d89 0x1d4400346dd8ea6 0x1b1e3a886c6800f 0x1c1a36cc7510db1) (w 0x1d1439d47078e8a 0x1c63a280708e37 0x17a368c72d0da1 0xec00d405f8e5a)) (q (w 0x1ee03d801a8077 0x6a38ec7590035 0xe400d402f805e 0xf601e801a8073) (w 0x6a01fc03f0035 0x1e400d407780ee 0x1cb63cf801a80f3 0x6a39bc7a10035))) (q (q (w 0x1ec400d473b8f82 0x1d263d3801a8e8b 0x6a3a8c7a30035 0x1ee400d47538f56) (w 0x1d5e3e4801a8eab 0x6a3acc7d10035 0x1f5400d479f8f8a 0x1e8e3d6801a8f43)) (q (w 0x6a3d3c7b50035 0x1f3400d47ab8f7a 0x3e00780828037 0x20a008c0110105) (w 0x1d7404140138026 0x11e01880468107 0x7a021c0310085 0x21c023401f8062)))) (q (q (q (w 0x10e0438042808f 0x13200fc087003d 0x9c025404d804e 0x13e013804e8097) (w 0x1c723aec02b12f5 0x1d6c017471d803a 0xe60138038805f 0x1cda396c7610e59)) (q (w 0x1d8c04147378ec6 0x1d8e1f6892c8107 0x1d1239dc7870e75 0x1dac3a447458eee) (w 0x1d463b387508e93 0x1d523a9c76f0ea5 0x1e3c3ab47558efe 0x1d663cb87588eaf))) (q (q (w 0x1e823cfc78b0f3d 0x1dcc3d1479b8f36 0x1e8e3bd87a68f43 0x6a3d3c7830f55) (w 0x6ec2d8401b8f26 0x63c19884148f57 0x177c12485e68f5b 0x1ed625a84428f63)) (q (w 0x1ee6157832513f1 0xb9417182510395 0x241a3e0c0cb0f7b 0x1ec430d47c5837a) (w 0x150417c47c98bbe 0x1f0600a87c08a83 0x1f2622084570f91 0x20423e6c2430bc1))))) (q (q (q (q (w 0x2032198c3310632 0xcc619888290636 0x22ba027c08f009d 0x5f4078408f8c3e) (w 0x194c32c85de8c3f 0x1ec03b85a08fa3 0xac01482e48fab 0x24b603e85a0920f)) (q (w 0x22da4b8c4fd0c82 0x21524bdc5fb0be2 0x16ba4fcc86912c2 0x271c4304a6b8be2) (w 0xffa536ca2b10c6 0x215a1ffc6a51456 0x27e254bc3d907c2 0x5f407943ff87fe))) (q (q (w 0x179c3d8822881e7 0x177a27ac08109ea 0x2a0c2f049f99506 0x28ac43b4a99844e) (w 0x1040fb4a9b90ca 0x17c44304a9d866e 0xc8c190880c953f 0x20a419b88109543)) (q (w 0xf0c1714aa19542 0x14144774aa381a6 0x62c0c28aa58a12 0x22f441185a50b46) (w 0x1e5445987cf100e 0x2aa61138148954f 0x2aae27884f90931 0x2ab62c685951149)))) (q (q (q (w 0x20a23dcc38b0f71 0x20fa557c827062e 0x2abe5578321065a 0x2ac6416832d1085) (w 0x2ac41998329104d 0x2ace1578a3a9563 0x1c140c881390abd 0x168c2d2893b0db2)) (q (w 0x1c040c84ab58a36 0x2ae651d8898956f 0x226c55dc5871131 0x2afe15789c8957b) (w 0x2afc42585871091 0x2b0e227852e9583 0x1c12562c67510b9 0x19d442f4ac78d8e))) (q (q (w 0x2b2e33a885a9593 0x2ae61578abf1571 0x1eaa566c675107d 0x1b5c2518acf8bea) (w 0x19cc15d86c50e72 0x46c08e854509c6 0x157c2ae844f0892 0x1f7c424851b0a5e)) (q (w 0x211c413876d0f52 0x4e408f411d9572 0x1bf204fc15b013e 0x19cc08f82b10d8a) (w 0x2fc05b854702c2 0x14bc4de855f0892 0x138e25c884a82c3 0x4c00780110e75)))))) (q (q (q (q (q (w 0x2b0455e47398ff2 0x161c0b0411d823a 0x1ebc420886f0a36 0x474438886d0eea) (w 0x238448c869c823b 0x2ae62bd857902c3 0x2af604680890b51 0xda40c8832b00e5)) (q (w 0x1c142af85a50236 0xf8c35084e90db2 0x46e0b38abd006e 0x24ba1b4c6ef0dad) (w 0xf845664ac187b2 0xff2568cab3125e 0x2b442714ad38cea 0x28ac56244e38a42))) (q (q (w 0x1a92271caad09c6 0x46e2a285470236 0x2b161f283e311dd 0x18c42f985f50726) (w 0xb44568c6a50d42 0x21fc55c88a70b62 0x22ac0de87b9065a 0x1fdc3c388330ff2)) (q (w 0xabc55987850f7e 0x10e43624787955a 0xf8c1b786e30aca 0x151c35284e902ce) (w 0x19cc15d82bd0a8a 0x1f7c424852114b2 0x1e1c425876d0f52 0x1ee408d436f955a)))) (q (q (q (w 0x214c41e8521037a 0x138c1b788ad116a 0x46e1b2811d155a 0x227a08ec3590d15) (w 0x26e21b7c89d138e 0x6e416844e383b2 0x10aa2b2c3910373 0x141c2d147878306)) (q (w 0x2b5628085a28ff3 0x2b5e0eb81d511ad 0xb5256cc5270ce5 0x282e0de85b31416) (w 0xcb42d88ad100e5 0xf943524ad1837a 0x2b761ec86a495b7 0x17c3a74adf905a))) (q (q (w 0x131455e8ae18c12 0x6f450486250b66 0x234c26286c295c7 0x28244a78ae58b66) (w 0x14a43624ae7837a 0x210a294cad90ce6 0x147c35f4ad995ba 0x146c4c74ae98a3a)) (q (w 0x14b629685b295d7 0xcb42b2c2af0ac9 0x2bbe31288b095db 0x582578c62111b9) (w 0x22740b0c5750aee 0x21f44bc889f138e 0x2bce3c187f50f72 0x1bbc3714af58b1a))))) (q (q (q (q (w 0x26409c82870186 0xdcc2078a950822 0x994499428785a6 0x15c457a883084cb) (w 0x25a433a88669267 0x24ce08d893315eb 0xa1a57bc1bd00e5 0xa1e15783d90716)) (q (w 0xf1c34e85e91411 0x1644478828710fa 0x1e0c3fa8af30b26 0x20c419687bb0fe6) (w 0x282431b8ae495e7 0x17cc2eb4ae5837a 0x17f4284864895f3 0x15c457988a095f7))) (q (q (w 0x2b441c98ae295e7 0x1e6440487d315ee 0x230419686a115da 0xf2568c58d107a) (w 0x2b42571c013001e 0x24ce08d893315e6 0xe4c568c0bf05a5 0x8842f04af3855e)) (q (w 0x220c310888495ef 0x2bfe33a83fe95fb 0x168a580c67510ad 0x1c0403a8b039276) (w 0xdcc1328370960b 0x1474223852e960f 0x147c05b8530888f 0x1b4c22386c51613)))) (q (q (q (w 0x14d2585c0750dc6 0x2c3603a86d3089e 0x14d4574844f0da5 0xb3c5834b0f8a62) (w 0x2bcc1578b09161e 0x9a40f94b07836e 0x22c0fb4b1184be 0xa4c0f84b13810e)) (q (w 0x141c28481a3003e 0x64409085ab06ee 0x1c0438a86d30df6 0x2c2c03a88d30d96) (w 0x1a942c985911622 0x1594579890f0d46 0xabc16a80bd016e 0x2c560c885a483e3))) (q (q (w 0x11342994b05960a 0x2a561c58a94962f 0x1b3c0ea801f03e9 0x2dc36986d70d7e) (w 0x2afc4994b19817e 0x2c6e0de89969267 0x8a258ec7b91111 0xabc16a4b1f835a)) (q (w 0x2c860de832b017a 0x2c8e28e851f0d81 0x22c254ac3d91529 0x26544bb4b25811e) (w 0x26563fe878b037a 0x2202593c62d115d 0x22d441a89950f72 0x278a3dcc11b1266))))))) (q (q (q (q (q (q (w 0x1bcc46949338b1a 0x271c22484e50942 0x18844d389b10baa 0x5842f4884f109a) (w 0x1ea42ad897712f2 0x26563f0876f0fbe 0x2cc36984470d81 0x2c8c29844478176)) (q (w 0x111e03a88d3088e 0xf8c1ec89951085 0x14ba4cac85307ca 0x113423e4b299646) (w 0x1b4c05a86c088fb 0x14c4297844f0892 0x2d603a88d31646 0x26564258995125d))) (q (q (w 0x168a595c625109d 0x15c44234b2d954a 0x46c3dc8853132a 0x1ee62c88b028237) (w 0x253a4cac1b71645 0x284c08d4b038b3a 0x2cc61898ac8965f 0x482599c15d0b49)) (q (w 0xcc2a54b358dfe 0x140c2d44b37806e 0x1b0c3dc88d29673 0x151405180e69677) (w 0xda406140a38a96 0xda6008875881cf 0x227a59ec0110e91 0x54408b4b3f8c4a)))) (q (q (q (w 0x1d409f8ab69683 0x2ade55e87b90b4a 0x3c00980110ea5 0x63c20847e18fc2) (w 0x2d1626382a89687 0xe5c5a3c6070d21 0xe5c26188ee9693 0x1a4c34785a30f72)) (q (w 0xe5e35283e307ca 0x212c2c68b4b900a 0x2d363ef87a90eda 0x1eaa08dcb2f0236) (w 0xf8c4694b2f8c0e 0xcb45794b4f87ca 0xcb40de81f096a3 0x23404485aa83e3))) (q (q (w 0x1f2c28486c296a7 0x1ecc0c886b10e06 0x2c142d285a30fa6 0xcb45768b511222) (w 0x1a941ec83e307ca 0xdd410785e08e07 0x4dc1c9813911c2 0x4e615785a50322)) (q (w 0x221c35886251179 0xf6438183759182 0x2d5655e86a10d4a 0x18a403a87010271) (w 0x21f4358889f06de 0x1fd43c187f30f76 0xf6430e8b551146 0x1a9435083e507c6))))) (q (q (q (q (w 0x20e209cc11b0b1a 0xdbe41686b10c4a 0x163435286a107b2 0x4e608d8139107a) (w 0x111c019803101fd 0x2bb448882d50366 0x3fe05e832b055e 0x1fcc3c08afb0da5)) (q (w 0xabc1c9899c888f 0x1a7c03a84468feb 0x1fcc2c8859307c6 0x68c0fa44478f76) (w 0xdcc1bb82cf042e 0xabc05880fb0242 0x1bb42d589e90656 0x18ac4698aa50df6))) (q (q (w 0x1fd422386a30c42 0xa1c43e86b1113e 0x1fcc3dd88a115da 0xcac59088a30f02) (w 0x16442c9855b055e 0x1314147864c8163 0x1d455286c30e2a 0x164c1f1869f169e)) (q (w 0x2c1c35141218b22 0x20b435888390242 0xb4c16a838b0722 0xcbc05e853515e6) (w 0x1da43d2883b1062 0x1644058883d0fb6 0x2c62ad82af0b26 0x3fe5a987b901fd)))) (q (q (q (w 0x2a9a090c1b305a9 0x221c358856501ee 0xf8c1f280ff1182 0x3fe19586a507b2) (w 0x1ac444f87f51659 0x1eec450887d15da 0x3fc45187810fe6 0xf8c1f280ff8656)) (q (w 0x2a920d9c6a507b2 0x2bcc16985a30722 0xcbc05e86b11072 0x1e9441d8831105a) (w 0x6cc41e87db0ed2 0x1a941f283e307b2 0xabc08d81390162 0x4e658d81f08163))) (q (q (w 0x6ce0c88aa50b51 0x16aa0f8ca011071 0x1ac40c888a9154a 0xf6436c887f0e0a) (w 0x2bb45a8813907c6 0x22b444c88ab1642 0x1e143df87f71066 0x4e62c485930b22)) (q (w 0x2ad2143cabd0e05 0xa1c45587cf100e 0x1a941ec83e307ca 0x2adc1c982d2850f) (w 0xf6415781b30657 0x1a8431486d90e0a 0x6ce35283e307ca 0x2bb43dd87f30f02)))))) (q (q (q (q (q (w 0x21f419686b1113e 0xf6414388a31142 0xf8c1f280ff0d4a 0x2ad207fc6a507b2) (w 0x20cc418851b131e 0xf6407f87db0f4a 0x4e435283e507c6 0x226a058c11b0162)) (q (w 0x59413240ff957e 0xb4c1b98371016e 0x1ac45774139855e 0x1a9435083d91102) (w 0x2c605880fe84cb 0x3fe43d86b11125 0xa1e42b86b110c5 0xdce3e586b10f65))) (q (q (w 0xf8c1f282af0655 0x27a2195c6a507b2 0x13a449e854b01f2 0xf9435082af15ca) (w 0xcb43fa891115da 0xe461b986a5157a 0x2af41f183e51659 0x2bb455e81b2888f)) (q (w 0x6ce1968b371222 0xc401a81bd03e9 0x244457686a5088e 0xf641c8832d0fea) (w 0x1b9405140318d4a 0x13a449e81910e02 0x1c1458a43918d42 0xcac55e83910db2)))) (q (q (q (w 0xcb41f183e51456 0xdce35283d906e6 0xe460c886d90e09 0xf8c1f2832b1609) (w 0xdca195c6a507b2 0x6cc08d858d0062 0xdbc2c6811b0062 0x1a8435283d90236)) (q (w 0xf9457340318b1a 0x20243e986a507c6 0x1fd4576858d0f32 0x6ce018883d065a) (w 0xcb440487d30655 0x1634018883d0366 0x1a9435083d906ea 0x46a018c11b0b1a))) (q (q (w 0x15c445a41b384ca 0xbdc29f867284cb 0x994556432b87c2 0x2c401888b50366) (w 0x6442848ac68063 0x2c62d285a302b6 0xc20d9c0bf1379 0x120c22d40319426)) (q (w 0x19d454b4265887e 0xdce2ff864a86df 0x1a921bac6251109 0x17ac4414447955a) (w 0x29cc56088848907 0x22fa274c6af0d5a 0x163435985659402 0x1b9628c85448c9b))))) (q (q (q (q (w 0x46c274864d1639 0x1abc56f44e98062 0x13a408d8031107a 0x5340cc44e98b1a) (w 0x218a326c113022a 0x1c0e51587018cea 0x1acc381839512b5 0x1c160468aa48e07)) (q (w 0xc408d870309d1 0x148c2a244e98b1a 0x16341b786a48e07 0x1fb21b7c03109d2) (w 0x1ab4440838b064a 0x13a641a83650d5e 0x22d441a8b310f89 0xdbc08d803109d2))) (q (q (w 0xdbe0c685a48063 0x1922274c4650e05 0x116a3dfc509098a 0x16ea264c4410992) (w 0x29cc42747ed83aa 0x24bc1ec88430d62 0xc442588530236 0x46c0188b4c8237)) (q (w 0x46e39986d68063 0x1a8a3fbc3990d25 0x2b74442493d8c56 0x15c4454499d9402) (w 0x19cc28c8521113e 0x2a9602f874293d3 0x7dc0fa825b0525 0xdc0198548954f)))) (q (q (q (w 0x2ade0de8602956b 0x24f2563c1bd1625 0x22c3274adf87c6 0x17ac3244ae7811a) (w 0x2c160de89d695db 0x11f2583c62d0d45 0x8d410b40418082 0x19aa10bc371033e)) (q (w 0x146c2af447d854a 0x14b62968672962b 0x12043f74b1b85aa 0x253a58ec08d010e) (w 0x4c01d45998b32 0x2a8c4804b218022 0x148c23285489203 0x139c0b588d288cb))) (q (q (w 0x2cc61a58958965b 0x2cde01b86c31659 0x2d1a5a6c2b10ce5 0x6dc4724b47874a) (w 0x44007879e91cb 0x9e45454b518ffa 0x8525aac381070a 0xe1a5abc2610346)) (q (w 0xe125acc381048e 0x10fc23a4b5b8296 0x2d7e05e853296bb 0x1a741e583cd1205) (w 0xf2c1e6806c9207 0x11b423788d696c3 0x2d8e2e0849a91af 0x16c25b2c0d105c5))))))))) (q (q (q (q (q (q (q (q (w 0xe8434a4b67837e 0x16341ff4b698c0e 0x2db628c89e096d7 0x2dbe227844911cd) (w 0x2c240df81b7017e 0x16f406f8ad696e3 0x2dd630585de96e7 0x45c089816f0331)) (q (w 0x2de62ca896096ef 0x1c2657487090381 0x43a5bdc2a70419 0x2dea5bec0d90306) (w 0x23ba5bdc0270056 0x62c2d54b7f82ba 0x2e0e29484a09703 0x17825c2c5710f4d))) (q (q (w 0x2dfc2d24b87844a 0x7434f826b100a 0x1a945bfc7610eb6 0x1a8a5c4c7b90d42) (w 0x1b0c46983e71512 0x6fc1cd82d09717 0x7941f9830c971b 0x24ae2ce892a971f)) (q (w 0x2e4631485910d41 0x26f25c9c1431379 0x2e565c98411027e 0x103a5cbc4c113b5) (w 0x25325ccc4130282 0x146c298494d8c52 0xf961f288d49737 0xb9a46ac5210e75)))) (q (q (q (w 0x2e76014802b078a 0xea25cfc3b506fd 0x151a5d0c6c70e4a 0x163c5994ba381ca) (w 0x2e9621a84a09667 0x3d25d3c6050d1d 0xd6408b81130326 0x2ea601480270012)) (q (w 0x1dda5d5c58d13e1 0x2eb63b9878b12d2 0xf541c0817501e9 0xab400480d905ee) (w 0x2eb41da8773062e 0x25be358896e975f 0x25bc10183ef03d5 0x9c005802b054e))) (q (q (w 0x7aa5d8cbad076a 0xbd41ea837f04ee 0x9c015820303a2 0x2c5d683b50ee6) (w 0x2ed600581ea9767 0x163423688f913c5 0x250c2dc854f0f06 0x2ed410485c90c4a)) (q (w 0x2ecc14d808309b6 0x2ebc08781130326 0xa4013801d0056 0xc5c15686790ec2) (w 0x2ec400d878b0ee6 0x34005800906aa 0xeac36387248107 0x29dc544826c8e4b))))) (q (q (q (q (w 0x1d40ce819f07ce 0x1d843ad801d15d2 0x404285804684db 0x62c1d54baf8b56) (w 0x9b43658723175e 0x263c543823d0f72 0xab405e898505aa 0x15c446a4baf862e)) (q (w 0x2356006800b0012 0xf545d8c1190701 0x16243528bb38abe 0x23542b8873b176b) (w 0x101c3c58baf0f4e 0x343cd83b506ca 0x1e1a46ac0090016 0x162435285a507aa))) (q (q (w 0x242b8873b0f16 0x14323c3c00d0016 0x5042d5810108f6 0x1c8c39f83ab00b6) (w 0x2a1c3dc823d04da 0x2614298853505aa 0x1e1c3c180bd0f16 0x23543c986b1054e)) (q (w 0x1e6c1da80830ea2 0x101c006800b0012 0xc5c1568bad06ca 0x6a041c1ed0ee6) (w 0x18145c5426d92a2 0x2a0454387b9074a 0x1d6c00e86930d1e 0x1e2c18b82ad0ec2)))) (q (q (q (w 0xbda041c0830ee6 0x19ca23dc3e901ba 0xb5429680c3013a 0x1a3c30286d70dde) (w 0xab416883a70ec2 0x14b618b8b47003a 0x14b23c3c099023d 0x5a4352452d837a)) (q (w 0xa4a46ac3e905ee 0x10dc0228a9d14ee 0x27cc50485b30bf6 0x1c5c399852d017a) (w 0xe9c5d386c30dae 0x745a382d505a2 0xc5c15684070ec2 0x1ac434e452d837a))) (q (q (w 0x1c9c36d85fd0f26 0x742f482410756 0x343cd84070ec2 0x28240a180090016) (w 0xc5c15682d505a2 0x2f402243ab837a 0x1cbe39786cb003e 0x14b43cd83b50755)) (q (w 0xd94006800b0012 0x14b631880748757 0x2404183ab0e91 0x2eb43b9800d0016) (w 0x1dbc1d782e68107 0x2eb4014802b0106 0xeae05e89048107 0xd5c399c5c316f5)))))) (q (q (q (q (q (w 0x25443c983ab0ed6 0x20c3cb85170ea6 0x24006802b175a 0x1a2a1d5c7730016) (w 0x9b4482c6b30b82 0x3400580090aa6 0x288400d498586b2 0x113455b876b0e66)) (q (w 0x1d9c1ac89850efe 0x1e5c28b87530756 0x340158bad0106 0x2db21d5c00b0012) (w 0xe945bf47338b1a 0x1ee4349892f137e 0x16342a6877f0ff2 0x145c3a986830f16))) (q (q (w 0x2c004800d0056 0x20c3cb83ab0f4e 0x2c004800d175a 0x15c4516873a8757) (w 0x2407087330f4e 0x26162c6800d0016 0x154c3c18bab0efd 0x1e2c4c287670aa2)) (q (w 0x1e2c3998782930b 0x26145d487510a76 0x1e5c3b9802d0052 0x341d5879b0106) (w 0x2782041c0090016 0x1e6a1d5c5210b0e 0x1b045964985930e 0x23d61ed88f49443)))) (q (q (q (w 0x2b42516c16f01e9 0xc444794a77873a 0xa042014a9d855a 0x2dfe13b85e095a3) (w 0x10425c5c225070d 0xbe25d4c39d031a 0x103a17cc2ad03b2 0xe6c0dc4bad846e)) (q (w 0x2ebe0c185a48373 0x1dca5dbc50b0c9d 0x1e2c041877b12c6 0x1dce224852e8107) (w 0x1e6a5dcc3bb05cd 0x137c2864bbb8d26 0x6741684bbd8b56 0x5ac3944bbf834a))) (q (q (w 0xed403987769783 0xacc33940738712 0x2f1613982aa9787 0x2f1e0ae815f0d49) (w 0x1dba5e4c4fd0bbd 0x1dbe3bd832905ca 0x2eea5e5c5190a91 0x340058009173a)) (q (w 0x2afc3bb4b9d8712 0x1d4c4f6879b076a 0x340058009173a 0x19c41628530973b) (w 0xa416f87531392 0x2c004800d0056 0x7444a142df861e 0x2f36041830d1777))))) (q (q (q (q (w 0xac3b78b9d05bd 0x177a16fc30f0052 0x1e5a3b7c4b30c72 0xb7e04182df0cea) (w 0x8223cbc6750105 0x1dfc2e4846b1486 0x2e76013802b0a9e 0x45c0c1858d0b49)) (q (w 0x1d9c3c58029004e 0xc3c4838753065e 0x3400587970eb2 0xa9c4cd4bcf8012) (w 0x153c5ce899b8efe 0x1dac013802b179e 0x1d4c1978767065a 0x1e5c3ac830f120e))) (q (q (w 0x2c00482df0f4e 0xca43bd42df801a 0x1d64483875305be 0x2c004830f0f2e) (w 0x5c418642df801a 0x20c03281070332 0x1e6c1cf8bbe973b 0x1cec37185710d8a)) (q (w 0x161c2c7858b0a4a 0x36423289410a92 0x7441348b9d021e 0x1dfc23585bd0b72) (w 0x9c00e854f0f16 0xb7c3b0875b0052 0x3448387530ef6 0x9c5bb800b0012)))) (q (q (q (w 0x2792032c0650052 0x15c439d84658b0e 0x1dec3c589870f36 0x1943a889070ea6) (w 0x19600680090016 0x23ba3bfc5950d49 0x2df43b34b9d87be 0x16344c889330b4a)) (q (w 0x1e2a014c029004e 0x2f458c47679266 0x1d6c00e82d50372 0x7da5bec1bd0ec2) (w 0x2f43978b190476 0x6f43b0875b003a 0x1b5a397c449089e 0x1cbc16c839b073a))) (q (q (w 0xacc15886bf0d8a 0x16cc227844916fa 0x740de8ab71412 0x151a397c7610eb6) (w 0x26fc3c54b198b2a 0x1e0c014878a96fb 0x34483875300ca 0x1afa014c00b0012)) (q (w 0x1d6c00e82b30562 0x2c662908b1880cb 0x1cec2b88a130f35 0x3400580091632) (w 0x109432f86b4977f 0x9fc5bf4bcf8852 0x97c12e86a296ff 0x7cc36d87190526))))))) (q (q (q (q (q (q (w 0x6f45d38b471502 0x79a149c761003a 0x17145bd4b7f96fe 0x2dfc4dc878e96f7) (w 0x1e0a3c7c00b03a2 0x2b5a3b3c5710ece 0x152c291859f0a4a 0x1d843ad801d0a92)) (q (w 0x1a8c5e086a096ff 0x1d6c0eb8b7f0b6e 0xa420382eb0ec2 0x1d4c04182df0f8a) (w 0x2c004800d120e 0x1f144a882928f8b 0x1d4c014840705be 0x240058b03120e))) (q (q (w 0x2dec4cd4293801a 0xc32015c0270056 0xa4c2f480d90f1e 0x1e4c01587491412) (w 0x241c3a9802912a2 0x34004800b0106 0x17a4039869c8527 0x1e2a039c1bd1412)) (q (w 0x18945be478f8b1a 0x1cc3b5802b0036 0xa416f82930f36 0x2400589070ea6) (w 0x2ab4350402b801a 0x1e6c06c876700e7 0x2c4a88625179a 0x2e22149c00d0012)))) (q (q (q (w 0x1e2c2c68b47174e 0xa4c3c986b10f36 0x241c3a980290056 0xae00680090016) (w 0x146429f8bbf0f4d 0x1ddc15786a50ce6 0x1d4c01583d507da 0x2c0048029120e)) (q (w 0xb62014c083001a 0x1824015c3a70172 0x16cc262801d15ca 0x234c388862d037a) (w 0xa4e3b0875b0c6e 0xb643cd80bd1709 0x2c0048241168e 0x189414943a7801a))) (q (q (w 0x1a8c0eb87288527 0xc41d382930b76 0x20c17587610eb6 0x1d4c3a48a09037a) (w 0xa4e006800b0012 0x16742ca859f0e76 0xd0c1a28751080e 0xa4041833b05be)) (q (w 0x14fe006800b0012 0x11b402280b90235 0x25042a589e301fa 0xa4c1d380df178e) (w 0x16cc2628761003a 0xb7c5048b030a7e 0x1d441a18749037a 0x101c19d8753068a))))) (q (q (q (q (w 0x2c00480290106 0x36c46b40b9801a 0x2c645a6854501be 0x9ac05c873b0a42) (w 0x7429f86a50d42 0xd143a887610eb6 0xa4041833b0ea6 0x2e6006800b0012)) (q (w 0x1a4a08dc59b0d49 0x11ac02042938746 0xcfc39787528083 0x1dec01482df0106) (w 0x2c00487490172 0x27943a843a7801a 0x262c3aa86830a9e 0x1e2c3bd85210b0e))) (q (q (w 0x14fe006800b0012 0x1d44341c58d13c9 0x3400580090ef6 0x2a0415980e68e5f) (w 0x181430382d905a2 0x1d4c0de8a09073e 0x1e6c39780f7067e 0x7429f873b0ae2)) (q (w 0xa416f80830ec2 0x1e2c3a480b90ef6 0x24006800b0f4e 0x14842c3854481cf) (w 0x151451285a88a7f 0x63c02087550f1e 0x1e5c1d387510ab2 0x1e2c073852b0a32)))) (q (q (q (w 0x2e43bd802d004e 0x3400580090e92 0x1dec2b88984804f 0x9c19e87530172) (w 0x2c00480830052 0x11943c5402d801a 0xd1c3a880b90ef6 0x1cec0148083004e)) (q (w 0x24006800b005a 0xe6c0df82d8805b 0x11c0c481008083 0x112403286cb0da6) (w 0x19c4299844f089a 0x11e05e8761003a 0x1d6c00e81b7161d 0x1040238a770ec2))) (q (q (w 0x1e0c16f81ed017a 0x1dec1a38751005a 0x9c19e87530172 0x3400580830052) (w 0x10402382d50012 0x1d4c0168783017a 0x7b41a3833d0ea2 0x2405c877b004e)) (q (w 0xb7c041800d0016 0x5d407840098052 0x362e1868a8017 0xb5200ec3430619) (w 0x239a013c1b70562 0xb60dd8029836a 0x151c023c15f01f9 0x2c442dd406581be)))))) (q (q (q (q (q (w 0x8ec361408383ae 0x2e656b88d303e6 0xa62d887ab0051 0xb401480830171) (w 0xb6252843c8053 0x2e6227844911c9 0x1aa2073c58d0b45 0x1a8a078c59f07be)) (q (w 0x1e454581f391da 0x55417342d98012 0x255c18642df8396 0xe9e0aa82e28737) (w 0xb8c17383510395 0x1d52232c155087b 0x7fc2978495089a 0xb8c173851b0396))) (q (q (w 0x1e9c22f82590e76 0x1ec2bd88f102aa 0x184c305803f0072 0x1cdc47083cd0c22) (w 0x28bc35244a58012 0x146c2c48745162a 0x1e9c3cf873b16aa 0x12942bd85770296)) (q (w 0x1cf45c145598d36 0x1d1436486e306da 0x67c131843502d6 0x1a8c16c893b0982) (w 0x16c447e85d5138e 0x6c31086490b5e 0x1cb438e85591272 0x1d5c2f48737005e)))) (q (q (q (w 0xb66004869b094a 0x128411982bd0a51 0x1b8c39e87130d82 0x98c364807111a6) (w 0x192c0cf84c1086a 0x16c42d785d511fa 0x1a8c0b586491276 0xbc396871d138e)) (q (w 0x6c3ab86210bd2 0x241d389388467 0x1cdc35883c50d3a 0x15662c48a2a8a53) (w 0x65a308c14b0269 0xb7c49c472f82a2 0x1cdc35883c50d3a 0xb7e00485290692))) (q (q (w 0xb7c294c6170d39 0x1a8216fc3c50d62 0xb6434e475b8b2a 0x94c17042d9878a) (w 0x186634e84d90c32 0x16244938a2b0e89 0x3542b8873b026a 0x1d86004807702aa)) (q (w 0xdfc478824505cd 0x1cdc3b0814b026a 0x1d14004892700ee 0xcec20d87a112d2) (w 0xb643cf83c50696 0x4d412288f085b3 0x255c004892706fe 0x2403b873702aa))))) (q (q (q (q (w 0x8ce25282328e6f 0xf144ac873705c5 0x8ca252c2d90f3e 0xb64170423385be) (w 0x9141144737878a 0x178430e88dc8ec3 0x1d9c57887568ecf 0x1d1411987370ec2)) (q (w 0x6c03c87a1094a 0xb641cd800905be 0x2401e803b0f3e 0xb662a781108467) (w 0x26f216fc4d708b5 0xab44e4439b96e2 0x1cde00488e0894b 0x1b2266c0090999))) (q (q (w 0x24478406d8012 0x1dae00489788ecf 0x25fa3bbc0091231 0x2449c477b8012) (w 0x1e2e004897c8f07 0x2a0a37bc0090ded 0x240a4478f8012 0x1e4e00487dc8293)) (q (w 0x2423cbc00914f9 0x2401f40918012 0xf6004803c807f 0xea03dc00900f5) (w 0x2403b403b8012 0x1f1600489f880ef 0x1e23eac0090fa9 0x2455440798012)))) (q (q (q (w 0x23860048a988fbb 0x25da472c00915c5 0x240b048ed8012 0x23c60048ab882c3) (w 0x2c82483c0091331 0x245b049198012 0x240600489009273 0x1c0a004c0091205)) (q (w 0x123422e47038866 0x142628480e69207 0x44009800f0ea1 0x1f5c36d47d98fb2) (w 0x8c2da47d78eca 0x97c46945b5804a 0x25de3518935178e 0x25e635882a70cdd))) (q (q (w 0x4400780130f41 0x50447747e58fca 0x1fe42d185a50a06 0x112e302844a92fb) (w 0x238a4bfc3bd0d39 0x1ee42d1816304d6 0x113c2268b150d4a 0x26162c48a590a5e)) (q (w 0x4d24ccc2bb0ce5 0x55c036499b828a 0x12c24a49f989b2 0xd4c0254a258aae) (w 0x14945b94a2f86a2 0x15142a586350a46 0x91c0364a7d8b72 0x2a0e1c0838702ae)))))))) (q (q (q (q (q (q (q (w 0x1b212ec25d1279 0xee4036493d84aa 0x2a661708a8b876e 0xb9417081531279) (w 0x24f611385e482a7 0x55422e801701a9 0x2154271887288bb 0x150633885409553)) (q (w 0xdfa55cc5eb0ba9 0xa9c3334ae38776 0x2bc619d82e295cb 0x2c3e038870f03bd) (w 0x2c4624c8b5d0935 0x181431b8b3311dd 0x26fc581892f0c0e 0x2143af88050d1e))) (q (q (w 0x16a2042c58d0f3a 0x1e764a0875f8a1a 0x1843fe80851015 0x45405380f480c3) (w 0xbc43394085822e 0x48615881208ffb 0x4fc405caa50a19 0x15742e986a0954b)) (q (w 0x2c8609883848ba7 0x16925aec23b081d 0x17a44c14185830a 0x137c275864896c3) (w 0x2dc631b86a289bf 0x167c2a34b7387ba 0x25dc2084b7b81be 0x18ac1f386a292ef)))) (q (q (q (w 0xc6c15688f496fb 0x23d61ea8a368637 0x27725bfc2b70ce5 0x12745024b838a32) (w 0x1a4411d8414940b 0x167c4694b858742 0x2efe0b385469713 0x16544c54bc18d4a)) (q (w 0x25d41484bcd8a42 0x2f4e2c4896097a3 0x1b4a5eac62113bd 0x6c41704bd78bfe) (w 0x17c44d685b10712 0x2f6e1ef86a497b3 0x164459c4bdd8b26 0x2f7e11c82909673))) (q (q (w 0x2b0a5f0c4c30b55 0xab42704be38a32 0x2f962c689e089c3 0x10925f3c34b16c9) (w 0x18a43244be992ae 0x99c2dd46298a0a 0x16c25f5c6370d46 0x34421d4bed833a)) (q (w 0xba25f7c34f0a9e 0x124a5f8c535015e 0x6ac0e5493f927e 0x476359811c97e7) (w 0x2fd6068834f05c9 0x26925fbcbc712f9 0x24cc4514187830e 0x239600888e4934b))))) (q (q (q (q (w 0x2a344c0610d11 0x4c3d1400b8156 0x2fe60308011001e 0x13be24b84ef0935) (w 0x2c7a3b0c1ab0ec1 0xd0c5c74b1f84ee 0x2cb601b8b2c971f 0x6e227ac4fd09e9)) (q (w 0x2241c841b9864a 0x2b5e01a8ad68723 0x235a5fdc2c10061 0x8c05c48d7806e) (w 0x2ff60f680308173 0x1602058cabd0161 0x18fa2bec57d00d2 0x1b22c0c63d0102))) (q (q (w 0x2d9a31ec061028e 0xb045fe463f8bea 0x239603088e497fb 0x1241054bff84fe) (w 0x300e024820c9803 0x125c24c84cf08bd 0x3c3cd4c0588ea 0x301e03080110026)) (q (w 0x15b40a584d50b05 0x131c12c4c099302 0x13442c14c0b89da 0x14740db88e8981b) (w 0x184007891891d3 0x2ae05581329233 0x20aa607c0670b05 0xad441f4c11837a)))) (q (q (q (w 0x11ac4e14c139082 0x83e10785d6982b 0x213a60bc0a5023d 0xc44204c1992a2) (w 0xf8415a82fc9837 0x13b62768b4485fb 0x19b25a2c35b0875 0x5ec0564ad595aa)) (q (w 0x15740b28786983b 0xc8c41f47878ac6 0x30864a88852983f 0x2132600c5c51801) (w 0x4a41c24c238c5a 0x309e1ea8920984b 0x2612055c1750155 0x261652c851b0c4a))) (q (q (w 0x8aa614c0d91265 0x32258c0190962 0x213a006c3570d66 0x3082615c00d1482) (w 0x21142e3868b0d5e 0xd5c006884f1856 0x18435781609843 0x15dc49c89069857)) (q (w 0x8a2616c0610aea 0x4c3a24c2f84f2 0x30c60308011001e 0x8a21b9c28b06e5) (w 0x30ce2f285df04f6 0x5e261ac3db0d51 0x52c055417982fe 0x1840098b3c986f)))))) (q (q (q (q (q (w 0x1d9e0308766967b 0x30e603087370bc1 0x1a945e3826b0721 0x2a042d2898f0f72) (w 0x30ee2c68519137e 0x30f6066834b05c5 0x30fe12a825305d1 0x3106128815707a1)) (q (w 0x1845b282e51202 0x2a2e0308a8a9887 0x2212622c1d910bd 0x4c1b44c4787b6) (w 0x94c173436980c2 0x312603089390d3a 0x310a625c251039d 0x1b2621c33f01a2))) (q (q (w 0x313603085730ade 0x6fc2d8824105a1 0x147428f88d8989f 0xdfc0bb861098a3) (w 0x9045d04611870a 0x1cde030873698a7 0x1b2266c0610999 0x184026406d80c2)) (q (w 0x12e030804a809b 0x1dda3b5c0610ed5 0x1843bd477780c2 0x1e0e03087828ef7) (w 0x1e3a3c5c0610f15 0x1840a4478f80c2 0x114603084508293 0x1e5a3c9c0610f25)))) (q (q (q (w 0x184009479780c2 0x3e030800e8027 0x1f12008c0610021 0x1843ee47c580c2) (w 0x238603088e08fbb 0x582476c06111d9 0x184478416180c2 0x241e030890691e3)) (q (w 0x240249cc0611271 0x184004490180c2 0x28960308a248013 0x54a54cc0611531) (w 0x184541415380c2 0x28be0308a2e9507 0x3a030c06113f1 0x26a24fcc6390c76))) (q (q (w 0x74e18c82b703a6 0x2d7218cc23d1759 0xd7c1734b5d8482 0xef43c9435f85c2) (w 0xefc1de806c975b 0xecc1d8806c98ab 0xe140bb81348767 0x316630a893898af)) (q (w 0x23c262dc1c505c1 0xf1430c4c5d8d5e 0x317e2bc89388c33 0x1e2c62c8c618d3a) (w 0x318e1de860098b3 0x31961e183c100d9 0x196632f865904ad 0x16343498a0d125d))))) (q (q (q (q (w 0x283606682e28cbf 0x1b2296c6330a59 0x109c21482a102a2 0x52c1c04c6786ae) (w 0x31a626c824f00da 0x1b4635c24906fd 0x1abc634842b02a2 0x19c0e54c6989b2)) (q (w 0xaaa37bc6f701aa 0xaae10582090496 0x1b5a636c4b51865 0x9cc335470b8e16) (w 0x31c61f6838098df 0xc32639c29b0405 0xd141864c7583ca 0x1be637c811e98ef))) (q (q (w 0xba263cc9810929 0x31945064c7b8392 0x131c2214c7d80da 0x14a2263c453092a) (w 0xd140cb43cb8796 0xfb409784270856 0x1d9c1e385770ec6 0x14d4474852e878f)) (q (w 0x16ea294c6031612 0x3092317c1d70c5e 0x18343c788e99516 0x12b43e24c258bc2) (w 0x13642ef4c7f80da 0x181412088ee9903 0xc5c17187529907 0x236417a4c85861e)))) (q (q (q (w 0x4a44ab8a82990f 0x177c25b879f00d2 0x1a3c35185e90c3a 0x2a0c1ea800f0026) (w 0x52c1c2822b00d2 0x2cf2644c06702ae 0x1d4c17188f30692 0x1d141fd82b51426)) (q (w 0x3c3f28c8507aa 0x5540ab8c890026 0x1d141f687a287f7 0xb8c3f08a13130e) (w 0x3c00983fb0602 0x268a1fdc15702aa 0xd243ec874903b2 0x1e8c3a982e30696))) (q (q (w 0x1d1415a89231426 0x4c3f28c89190a 0x32160aa8157001e 0xc343d1833b0ea5) (w 0x24641fd89231426 0x3214007801311ca 0x32145418744990b 0x4c007814b07f6)) (q (w 0xefc03643fb80d2 0x22fc4d388ba877f 0x22744d3889e990b 0xb9c1a780d49913) (w 0x275c45d4c8b85c2 0x20e4504884e991b 0x32462c688b2991f 0x22da649c46b1125))))))) (q (q (q (q (q (q (w 0x16344584c959372 0x32662c688b4992f 0x214a64dc62d0d51 0x270a64ec83d13d6) (w 0xb8264fc8b71926 0x280464f4ca186a2 0x328e1a88c5a993f 0x19da61dc65f1875)) (q (w 0x19aa183c1af060e 0x19da652c0930d6e 0x18b445c4ca787da 0x32ae58388b89953) (w 0x32b644189871099 0x2c1c45d4caf94d6 0x17c45044caf995e 0x106c20c866a9963))) (q (q (w 0x21340de88369967 0x21b265ac5b314d6 0xcec1704cb78a32 0x20d265dcc651973) (w 0x146444f4c45988a 0x21345348844997b 0x32144bd85ae997f 0x33060188878990b)) (q (w 0x4ca65fccbf109d 0x71c0364cc3828e 0x21d2662ccbb01a6 0x33260188cc792a2) (w 0x32c44394ccb9982 0x33365fd88791056 0x333e14082790bc1 0x1a943518625192d)))) (q (q (q (w 0x20c431089fc99a3 0x334e44e885b113e 0x25ec45d85eb117d 0x1224267846099ab) (w 0x330e0548cc299af 0x19aa66cc1b10405 0xc44364cdb8d62 0x337e19d87bc99bb)) (q (w 0x221a461c8c3118d 0xc4646188650622 0xaa2461c00f0035 0x22ea463c489099e) (w 0x32c44204ce18c5a 0xc443988791056 0x214c27088249963 0x30444204ce390ce))) (q (q (w 0x1adc33585c89823 0x19ec23e8c9e99cb 0x13c422a845700da 0x16142d087d509fa) (w 0x339e5838882993f 0x45a488c9110ee9 0x204a17fc11105fe 0x33ae65b8ce993c2)) (q (w 0x20aa676cc6505cd 0x272c4234aa99552 0x19ca677c841107e 0x15545fd8cf1996e) (w 0x138c41e4cef99de 0xb82679c8bb10ce 0x283a480c33b1202 0xa042ef4cf598ca))))) (q (q (q (q (w 0x33e654582e699ef 0x15b40a581770265 0x260428a8cfb802e 0x33fe66a868e99fb) (w 0x34061ea892119f9 0x1fc0bb80630ad9 0x341604084049a07 0xfcc35b866b19a1)) (q (w 0x341e139828107aa 0x105c684ca270cb1 0x341c1fe8c8508fa 0x338a1fec2790502) (w 0x2ac3e081131992 0x19d433f856d0266 0x123c1fe85c10b8e 0x14e41ea844508b6))) (q (q (w 0x15cc29b8c4d0ae2 0x231c031807d09aa 0x11f21fecd010102 0x33ec1fe4cc98d66) (w 0x32c2031c08100c6 0x92c12682a305ce 0x116a1feca370cd6 0x338e26a84c919f6)) (q (w 0x33ee1ea86b707f9 0x2bc626a8c6515e1 0x32c45788d030809 0x313429c85c519f6) (w 0x338c244857100c6 0x18e1ea8cd11a02 0xc44398a6b10f1 0x33ee63282e295e3)))) (q (q (q (w 0x171c5788ad3069a 0x1354222806319c6 0x18e68085710a72 0x1adc569c28118dd) (w 0x309c0314af18802 0x31be667840480c7 0x34060bb80ad00ed 0xe3e1ca838f1085)) (q (w 0x2bdc603800f04d9 0x5ec6804d078daa 0x105c17180309a03 0xfcc23e8cb31862) (w 0x1b5457b8d0115e2 0x21a43418812882f 0xc1c0e3803110e2 0x5c468082ff0442))) (q (q (w 0x337c018430795e2 0xc1c1fa8c310022 0xc1e20b863b0c72 0x19da20bc92f10e1) (w 0x15c42e085c5060e 0x333c6834307989a 0x884546801088fb 0x2a36136879a8dab)) (q (w 0x286421782470bc9 0xa841a180ab0226 0x3c25985cb0ada 0xa0420086d5151a) (w 0x2bda055c6b508fa 0x1fc03e8d010c82 0x100433a80aa8803 0x31342008c6e8157)))))) (q (q (q (q (q (w 0x313422a83070156 0x33f42b985390ae2 0x338c246848f0912 0x2ae03184d504ca) (w 0x145400c84f50025 0x1b5427a85a0860f 0x5fc1838c4d02fe 0x18c055856719ee)) (q (w 0x2ae27e801280c7 0x14ba183c33f05c9 0x1006018886d196e 0x341223ec33d05c9) (w 0x55c17344f580fe 0xcfc06a46d582aa 0x228a578c2e705c2 0x284c4284c318a32))) (q (q (w 0x14dc4814c6f90ee 0x177c27e86408a6f 0x76453749038ace 0x215441588411026) (w 0x337e0bd89189967 0x1902671c37d0ad9 0x17842f28cf78966 0x33e267ecccf0446)) (q (w 0x1a0c3ec4d01944e 0x17942598bf916a2 0x66417f8caf0446 0x340433b83d507f2) (w 0x18c22286b715a6 0x15c429c85730a6e 0x12242478515189a 0x18c65384d508b6)))) (q (q (q (w 0x2044638ad285ff 0xbfe17f85ca8a6f 0x22ba341c17f1a05 0x171422d4ca78b1a) (w 0x313467e8c84995f 0x32bc03184450ae2 0xbfe28a84d505fe 0x1954680c4ff0025)) (q (w 0x196632c825715a6 0x95a681cc271811 0x9e41398a27944e 0x194c49084fe9a0b) (w 0xfe400983d50d3a 0x1dac1de8d050806 0x10fc22084450d06 0x18c3b38cd705fe))) (q (q (w 0x340c3b385f71a06 0x340e17f844100c6 0x15b41be837b144d 0x11140318441184e) (w 0xbfc22a85cf0546 0x3222513cd03189a 0x289c2228c2793b6 0x15b40bf80aa9913)) (q (w 0x179466788d106fa 0x15c464240ab8882 0x11145138c891a07 0xbfe03182ff0156) (w 0xdec12b86610cb1 0x116a1bdc56d06fa 0x340c22f437d8b82 0x135417f837d088a))))) (q (q (q (q (w 0x117c67e8c4c8cb3 0x135417f837d00c6 0x24842b646598cb2 0x19861ea806d0252) (w 0x289e1de867b0d39 0x11842e08661190a 0x110417f84d5088a 0x198603186590156)) (q (w 0xdea29bc67b0a6d 0x15cc00c8017193e 0x110421f85370806 0x196433a80ab0d06) (w 0x1984626806305fe 0x7341a682e286f7 0x14dc20183b106f6 0x2ac34180190b86))) (q (q (w 0x198433a8c4d0a72 0x321403182ff0cb2 0x2ac22286610ae2 0x22da031c0630cb2) (w 0x1b7a055c6250c5a 0x116a0e6c6931312 0x3c09942ff89aa 0x10fe2b8851486f7)) (q (w 0x32aa29bc1bd10a5 0x196643b886507c2 0x198643983d91105 0x1a0e43c83d91111) (w 0x14e462683fd039a 0xbfc60484890d6e 0x1b7e54f85ae87fb 0x28aa644ca6b10e5)))) (q (q (q (w 0x1b7c195c2b50656 0x2a865508aa919e6 0x319419d853905c5 0xbfc60484591962) (w 0x196655086589553 0x45c3e08a2d0225 0x32c432c834b022f 0x11146048aa90a72)) (q (w 0x171417f848f091a 0x32221fec3fd05fe 0x219a247c6df07c2 0x123c32cc87907c2) (w 0x2014562448f8d4a 0x1f1c43988af1606 0x8c11f8ce114d6 0x1a9435085b30b5e))) (q (q (w 0x18b433046df963a 0x2a8635286a1145b 0x111422d84bb0dbd 0xcec51646df8b0a) (w 0x28b635286a11846 0xc340d4853905c9 0x32c43e087d50c3e 0x1f566668a2c8c3f)) (q (w 0x1f5430f8c431961 0x123c2c2851508b2 0x18c22286df0b8a 0x216a1fec3fd0b0a) (w 0x10fc1fe448f87c2 0x22bc330892e87fb 0x15562aa8c128c3f 0x30ca330cc110b65)))))))))) (q (q (q (w 0xc433046df802a 0x1f564df88808cc3 0x1d123e6c7cd0cd5 0x443cd87a31246) (w 0x1f3431d89f90c72 0x1adc3e64a2d8d6e 0x2aa611085e48f9b 0x4b42b6817d0159)) (q (w 0x7a2096caa900ee 0x71c0d782e50606 0x3bc07483628607 0xc0c03b80ad0f7a) (w 0x4b42b585dd0cc2 0x1224516807d0f9a 0x14e4626845b195e 0xff422284d50a2a))) (q (w 0x4b61f088f281df 0x14e42f0824519d9 0xc0e26a8515189a 0x10ac213834b0e5d) (w 0xff403183030ca6 0x319428a8c4d054a 0x30389aa 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372529668),(4,1153060608667066549),(5,10403119255),(6,1121528812863496361),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,7121298996997744017558),(15,145140366901257),(19,30789882634260),(20,106180727484070452819372256062149490688004),(21,4611938249145994944537),(22,6693457639697236299200673411006531),(23,106663500726279),(24,12080971835),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(32,292764765661798420),(33,145138219417609),(34,11953868503918762827842),(35,3505133592628055687188),(37,11275534473),(38,13423018121),(39,13423149193),(47,15089778950057228369924),(48,15906349228),(49,1062977619862528191),(50,369325957850538004),(54,13691617436),(56,14942214005766452543494),(57,1785966),(58,14351918195407746891782),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,30789480030244),(66,65288783480752204265234568),(71,128650444660832),(72,1153060609002537121),(73,864788446912544936),(74,130306155331784),(79,1270046982970499095),(81,10256813081834014621720),(85,16108044399),(88,2292152473992378264038368631513092),(90,1724197948860790897544003651158020),(92,210470662604424519479910858758),(96,10182836931263069331474),(97,10182981046451145187346),(106,954848893111279762),(107,116560313409685),(115,794704),(119,41875712501564989766814751921796546746),(120,7382507551),(121,122607761555607),(122,100066162565266),(127,9482765974551113826368),(139,4381527892462799515929387417632904),(141,6107414559),(142,9187564043775398912153),(144,252230718942634004),(150,265743168031834153),(156,10140227016895845920811819837317568344313110331398),(164,1071985916682657962),(169,1067465274222354596),(176,1153060608600137921),(188,122608164495519),(194,53332622434329),(195,16118471665027722502496899308154044420),(200,10625612834976808796184),(203,88521290514584),(204,105563922088092),(217,5704687645),(220,292763116193030185),(224,10773132750418941878306),(229,94569275629730),(230,128655746875517),(231,98967590576290),(233,35737819226147),(237,7382425635),(239,10846928735012546469922),(243,95668787273890),(244,100067236446375),(245,100067236438178),(248,131952670392360),(249,103366643761262),(263,94015627034731),(264,1582161660512826952449269436645382),(267,737844302235972945069583220773),(281,9334926305739763105938),(300,131955422773452),(302,7583703087),(306,128106796474565),(310,1080970574069645437),(322,954869236425367636),(323,9482765964655509110838),(327,11215908654132681343016),(328,11216124826914795126824),(329,8389140509),(330,11216124835161333661736),(340,114912791199944),(341,594281343638898662748470952072),(351,118779101842672837326028818),(364,64382716206256697879199880),(367,130305551278274),(377,2535576055485901394159654259441668),(380,252231819259617302),(382,32439284318230),(383,13423386818),(385,337600155766169589062397559890091250720926),(387,824258248618221716),(392,9150449851756030926901),(396,292768064398008357),(397,35737819324441),(405,3959881783),(408,819747501359243321),(431,614082641869839596455638401188),(436,9150512897751291936888),(439,53332622712861),(441,62129789476909),(442,131954281144384),(445,7600896323567142273179),(446,9187564044324349452482),(455,864790092890742843),(456,193137990638882247014594314246),(459,309514329740724337111914823684),(461,25692219556204164170170372),(467,103366442524829),(469,53332421304345),(473,112163139592379),(479,1139522868595876012),(483,77380587494231998031388848),(485,1153060609002479789),(498,6510043167),(509,62266099906761065011060857),(510,5030634340139807301380159997231290),(511,105565600006238),(512,954865387664900164),(523,12482756666),(534,1958055),(541,65289410679062857581273236),(542,9187325324954648723604),(543,139102919368898),(547,1785918),(549,8389238857),(552,1076469725167837367),(557,112163609419970),(558,954873085387014293),(559,116561924366530),(560,116561924391109),(562,9187325324954648723613),(569,13826064583),(570,13826056386),(573,252231819058208793),(574,824258248953856148),(577,1053947873505157184),(583,954863182198333499),(594,5704704053),(595,932357836096700611),(600,7637866384454172639403),(604,5503410229),(611,8560212598639050645640),(612,13624737989),(614,1071985916615409820),(617,9445818464106941358256),(623,62129655504975),(624,34088551882777),(625,7181099049),(628,6308831299),(630,14027415752),(631,8560262141533687939208),(634,113812272791734),(644,7584096333),(646,12396716465226540220488),(650,14228693186),(651,1121502422638174372),(660,1724193005261768567713278543839236),(662,14352066847730554765318),(667,1135006070465699877),(671,6510305350),(672,373837805493084198),(682,102266796671027),(684,53332421337143),(690,138554572243038),(702,16913219796),(704,16108085482),(716,745551),(730,884741),(745,490951189564448850),(758,8389533803),(763,1062978718233223341),(764,16118816470942442617270201544165425158),(768,1058450378654703789),(769,5704851492),(776,981888085410529426),(780,77380587588830130597200053),(783,128655746875498),(788,62129655521359),(791,7181033513),(798,112161730027669),(799,7181082669),(806,65289078637663483025604744),(812,1135009372893577279),(815,8389402689),(816,102266662355012),(833,1135012671696896063),(836,113262516822174),(851,60479448293435),(862,1139547610761666747),(863,14351864145614343290884),(864,14499438098204019703812),(865,14499483139698522718212),(866,14647012050793696116740),(867,14794631044877875544068),(868,15089787958356128956422),(871,3252489),(872,3350793),(873,14315015698961427202052),(874,12148048029),(875,14610163604140780027908),(876,14794640053176776130566),(877,14942204997467551956996),(878,119988027662287466500734994),(879,8707921659766498492563),(880,9445818463007429746864),(881,14610172612439680614406),(882,6308929606),(883,3219733),(884,72844901930781155104465056),(886,3219755),(887,3252501),(889,3219787),(890,3252503),(891,524942193923181557990164701330),(892,14351828114618972332050),(893,3219739),(896,136905304703030),(897,6308798531),(898,2292152470062705267505270049783812),(899,3318049),(900,1724210330074572507794143667339268),(901,10810134324956612395012),(902,3252519),(904,3219821),(909,3318091),(910,106663500726277),(914,2515206977083842388215272709423108),(916,1582186424452580546205703156662278),(918,106663500726289),(919,10805821592),(920,3219781),(921,53332018651161),(923,139104127639708),(924,981897980142665818),(925,981891382267494490),(930,873800593164091450),(932,873790697559441448),(936,873787398353469464),(937,873797294629208116),(938,900826588974825544),(939,1053948976305422442),(940,1116999371088609400),(941,901211),(942,12080996517),(943,831929559901816485899783438368),(944,102266259726501),(945,1139516821147672730),(947,16980336812),(949,139104395944129),(951,1085497268340744399),(953,5704925251),(955,139101912703165),(957,139104395894977),(959,745534),(961,139104396091548),(963,85232627959588627222331413),(965,1153060609002741948),(967,132507057873052),(969,16980287660),(971,9335137974922652352688),(973,1135013769598091388),(974,831929559901816485899783110678),(975,106663500726368),(976,873798394140835894),(977,873803891698974784),(979,954869784503271508),(981,7248125993),(982,3578961117264002490393),(984,130857655943341),(986,1058466322244468931),(988,794703),(990,828761848514101396),(991,508967237542584389),(992,959367887847751827),(994,1085498367852232860),(996,76171182144862936817508547),(1000,1157557611157856458),(1002,12885803072),(1003,14942547288632491999256),(1004,927837191354384408),(1006,1071985916682657955),(1008,927840490963058740),(1010,927841590474686518),(1012,1153058407294771353),(1014,7382310947),(1016,507935),(1018,265743167897444377),(1019,8389091357),(1020,53332622811209),(1022,45084205047831),(1024,450591),(1026,68725987065885),(1029,2271830445472209030954462866440196),(1121,72543150109230114912059504),(1122,864791196093849657),(1123,128107132076229),(1124,972894630655205529),(1125,828761848581218452),(1126,972894630655205523),(1127,65288746528717261354745992),(1128,1071986469458452675),(1129,14462598659850004201478),(1130,30790016974879),(1131,21460130551753330342887428),(1132,193138595433860469253046665220),(1133,68727060570165),(1134,7382458423),(1135,869299194237984922),(1136,8892402629444485013660),(1137,2271830445472209030955562512285702),(1138,113261375971486),(1139,1541626551262151142884897198227460),(1140,8080592741425252483229),(1141,1062978719374139562),(1142,1153060608667246785),(1143,1582216129875072045039775274549252),(1144,1153060608600088769),(1146,1958079),(1147,9999917138),(1148,23576488700422420093337604),(1149,51681744576537),(1150,62129789820970),(1151,6107602994),(1152,7859231815839407055012),(1153,8855500134100227547310),(1154,9187564034978299257016),(1155,1153060608599883932),(1156,1153060608667033781),(1157,6107602949),(1158,671823),(1159,30789882757125),(1160,102258339913733),(1161,5),(1162,7382622281),(1163,925758),(1164,113261375897751),(1165,75264524646595421894131848),(1166,77380144655277889508679840),(1167,6510305342),(1168,1826878),(1169,8389140539),(1170,696325),(1171,1139515171880214682),(1172,77380587377136758183862432),(1173,925775),(1174,14966964399),(1175,794686),(1176,8389533732),(1177,6510256150),(1178,647230),(1179,1004408282839171246),(1180,139101912670389),(1181,663631),(1182,1062978718233223331),(1183,7969930299079092404334),(1184,6308831254),(1185,925734),(1186,1736709),(1187,9445818460807802511536),(1188,925766),(1189,77380587593332631719747760),(1190,62128917176382),(1191,770127),(1192,1024113),(1193,999919527357014163),(1194,6510305306),(1195,1564769),(1196,869297544769216676),(1197,8389533756),(1198,901193),(1199,851281496790900884),(1200,6308765751),(1201,6510092343),(1202,7382507575),(1203,128651249950725),(1204,6510043191),(1205,1957982),(1206,72241877839983394625495176),(1207,76473450290568017609162921),(1208,16108085471),(1209,1139516820946329748),(1210,2693476858882863341588),(1211,970564638131973385152243040262),(1212,76473450484245892672528553),(1213,131957099831405),(1214,16118796176152531767691784536337727492),(1215,1153060608666984621),(1216,14228742341),(1217,7248453705),(1218,436899197338386438),(1219,8389140533),(1220,1024107),(1221,6308905033),(1222,117570471166459236979884036),(1223,46734747541529),(1224,5704687641),(1225,105565330980923),(1226,118780098097457755651620868),(1227,544971292999589924),(1228,5503410211),(1229,981873240057274514),(1230,131954281005115),(1231,7181180983),(1232,99740438883837766401540138),(1233,252231819058266137),(1234,1135023662652203030),(1235,7584178244),(1236,292764765796057126),(1237,5503410231),(1238,8389484604),(1239,7248453709),(1240,7181344845),(1241,1724210337328127398455371941068804),(1242,4698071081),(1243,77378373745326066475860128),(1244,876582),(1245,53332622680093),(1246,696340),(1247,901217),(1248,7584178273),(1249,876614),(1250,53332421386299),(1251,7584178270),(1252,696370),(1253,5704736823),(1254,436900846270406681),(1255,876638),(1256,876641),(1257,1564766),(1258,1958087),(1259,7584178212),(1260,6510305360),(1261,696388),(1262,5704925257),(1263,508967238280683561),(1264,51682549882905),(1265,6308929558),(1266,53332622712857),(1267,77378373745326615895974041),(1268,139104327958578),(1269,4563836969),(1270,1548413),(1271,1220693),(1272,6308929609),(1273,5503377461),(1274,13355434066),(1275,7584096347),(1276,1085498917607686291),(1277,62128917299273),(1278,7382425641),(1279,3136198723250170396697),(1280,925790),(1281,1941572),(1282,130857655181387),(1283,1564782),(1284,7248191529),(1285,7969952737353038970921),(1286,846777897163399321),(1287,959370086870974611),(1288,85218460131410),(1289,8389091381),(1290,1941629),(1291,138552692867132),(1292,10805797016),(1293,9445818447610508189807),(1294,51683153862681),(1295,10134208582),(1296,15786022664454862723915522857144205316),(1297,1613932),(1298,574469770276486886026070261912),(1299,9335174027362258346157),(1300,6510305302),(1301,6308716599),(1303,136901614280841),(1304,1957961),(1305,7382507579),(1306,6107603017),(1307,1957950),(1308,58337681405927365620793497),(1309,745522),(1310,6107357237),(1311,5704851476),(1312,925769),(1313,1368134),(1314,119860995194963),(1315,455613017697830243396192403493),(1316,1071986469458632911),(1317,7969898772228406386757),(1318,14227857492),(1319,14227980372),(1320,16107864148),(1321,94015828377707),(1322,116561655218260),(1323,1058450378654703779),(1324,7382769755),(1325,8670825501939333439642),(1326,138554572963924),(1327,855787295844180133),(1328,954846689523851287),(1329,1153060609002922172),(1330,7382769726),(1331,60755311598650549368701076),(1332,7584178249),(1333,8389484612),(1334,1080992565643952187),(1335,30240126844953),(1336,104466155388989),(1337,925793),(1338,1058450378654703791),(1339,3136239257296285614109),(1340,745542),(1341,77379480572492335677833375),(1342,28412339489775434634149892),(1343,62129789411383),(1344,8389042205),(1345,112162938249370),(1346,7584096329),(1347,6510010399),(1348,499930348655099951),(1349,112162871140533),(1350,1135039060513144978),(1351,7584178238),(1352,65289410679062857581273238),(1353,14227767358),(1354,436884901942698009),(1355,105565330595899),(1356,918837140670292132),(1357,1116994974384062558),(1358,292768064330965033),(1359,1053942376752324662),(1360,128655746875486),(1361,959372835851509917),(1362,18610835009308336381578962550992797700),(1363,752701396169895883961522225160),(1364,1062978718233108643),(1365,8560293671679284551816),(1366,1785951),(1367,819754099503210553),(1368,864790095776915513),(1369,6107390005),(1370,671751),(1371,46734143561769),(1372,62129789821002),(1373,981901273509650516),(1374,6510329873),(1375,5704736821),(1376,6510092347),(1377,5704925261),(1378,1582216135013560243774555336785924),(1379,30789882683409),(1380,16710893622),(1381,136903425425462),(1382,136901277696052),(1383,7181017129),(1384,1076465876877099166),(1385,9445818463005819003055),(1386,77380144857964061660029022),(1387,193138594917351635189179219972),(1388,864790090810351668),(1389,6308716575),(1390,6308765755),(1391,7583785007),(1392,2515296122368746694291070814126084),(1393,1139515171880214698),(1394,77380144857966264442167465),(1395,7584202769),(1396,14351949740946371952644),(1397,50033483751449),(1398,62129789821008),(1399,16107036768),(1400,64080005239605309669081234),(1401,382838407678042141),(1402,1135044003617316923),(1403,1071986469458256035),(1404,60480320806954),(1405,62129789739085),(1406,1080992566315180096),(1407,136902084083806),(1408,136902083084342),(1409,79),(1410,62129588052009),(1411,876606),(1412,5704687635),(1413,115708965801159593283899495581450191814660),(1414,14124629597067598885097520321049706500),(1415,1582161660513195954890786157494278),(1416,8560262142083779338376),(1417,30789077336081),(1418,51683154108442),(1419,46734747705364),(1420,745494),(1421,382836758209249316),(1422,13422329873),(1423,102266125508775),(1424,986391685037899923),(1425,14499523693536048365572),(1426,131957099716704),(1427,15704383584),(1428,14499523685289711157252),(1429,131953475838004),(1430,14462675234789779685392),(1431,8388976681),(1432,869297544567750809),(1433,6510075935),(1434,14757800599428658323474),(1435,1927017100693637863179502787624964),(1436,53331616145440),(1437,1967581912344453783094773048983556),(1438,7600842277073078861864),(1439,131955623321684),(1440,7969822188495894118536),(1441,3578961118364319547417),(1442,75263602169766953224446100),(1443,8389042221),(1444,8389091373),(1445,37782510954678263002218500),(1446,5503361059),(1447,14462598669197799194630),(1448,927848187544453216),(1449,794641),(1450,8744810636617775857818),(1451,1342104577746755623),(1452,104466155413658),(1453,103366643761309),(1454,490928097672495149),(1455,382851052867067929),(1456,15905497161),(1457,75264524574546076341141640),(1458,959370087072440473),(1459,7248191533),(1460,8389140525),(1461,105565600006241),(1462,51682751209497),(1463,1724175665335251888982071854546948),(1464,507951),(1465,532527),(1466,1139543212849717450),(1467,65289078637662383513960584),(1468,6107439159),(1469,5503180825),(1470,7583752239),(1471,5503377443),(1472,53331682893849),(1473,696393),(1474,562985691307679776),(1475,1071986469458370735),(1476,14462675238636929286150),(1477,1058450378587496602),(1478,292764765661839405),(1479,869295345141883030),(1480,7584096335),(1481,5704753181),(1482,382841706615603229),(1483,5704917069),(1484,292768064398032925),(1485,6107602964),(1486,12961514582984054673821333534338498564),(1487,1139516821349032106),(1488,1541621604640814286542195166150660),(1489,51682549882911),(1490,12175256455500821782597),(1491,1024077),(1492,3578961118364051087389),(1493,6510256201),(1494,139102516650171),(1495,10805321822),(1496,104466222637083),(1497,6936817996528263774271),(1498,846779540793155666),(1499,508967237542551600),(1500,1139513522209980564),(1501,1368177),(1502,101553901355202757373001760),(1503,51682549948447),(1504,6308904991),(1505,5503361043),(1506,1080969476504428716),(1507,270367),(1508,1062978719642673354),(1509,5704826902),(1510,745545),(1511,623996741797699803100946563232),(1512,50512935650458584662560384324313751572),(1513,53332421386295),(1514,508966138701946921),(1515,117269973957713831009583108),(1516,101167217483883),(1517,6308765727),(1518,6510092319),(1519,11216124833512066236456),(1520,59929893904416),(1521,696397),(1522,53331817324569),(1523,959372836119945369),(1524,7121289990348714803297),(1525,47),(1526,7248076835),(1527,7859218298442515480729),(1528,6936804533563036442692),(1529,94569476980901),(1530,959366237774971033),(1531,16118796176152531767691786185605169156),(1532,927847088032825408),(1533,11274772533),(1534,3959857193),(1535,131405465313438),(1536,72845197051658138817970329),(1537,70125113957525223174865049),(1538,70125667485964718849933448),(1539,1135020367473262716),(1540,1135029166586626245),(1541,16107839691),(1542,138552693891228),(1543,138552693850285),(1546,876617),(1547,10404224894390134603803),(1548,131953475952692),(1549,102266662354996),(1550,860274950338150547),(1551,6715425557287482589209),(1552,9187451432341821792308),(1553,128654940954676),(1554,72846562340426815028764842),(1555,131957100544068),(1556,10134233173),(1557,1139547610694770881),(1558,1153060608600137909),(1559,860289794953273506),(1560,138552693194835),(1561,8707921659766498492578),(1562,60479448293431),(1563,12483518615),(1564,1139541563380416668),(1565,563003285439946758),(1566,869298094323507353),(1567,1067454278904684692),(1568,1135012671898730661),(1570,100066833203239),(1571,1080969471201894455),(1572,9445872488607349317780),(1573,103915929772194),(1574,14698586284),(1575,30789882757165),(1576,210474894767211445208911839236),(1577,2210970833029067331860461986643972),(1578,139101912670395),(1579,65893504672012992762839186),(1580,1153060609002741941),(1581,846777897163497635),(1582,1139547610694721729),(1583,139102516650165),(1584,1153060608667197621),(1585,1139539911093215405),(1586,112163139592373),(1587,77380439852725414145786025),(1588,76473745636633229967982779),(1589,1067457577909444781),(1590,71335294313373298058428578),(1591,1116994974249885816),(1592,869298094726373530),(1593,58337459986447837458366600),(1594,7010591510958125162646),(1595,7121298996997542584470),(1596,70125519893996081396629640),(1597,6936804533563641110676),(1598,7527140877968797434009),(1599,8892402629446632571036),(1600,130857655967946),(1601,20771398409923192490702219710784651268),(1602,138554573144132),(1603,12961311751458262633288902835557236740),(1605,64080005230591513344573586),(1606,1135035757280239652),(1607,1080962877890625644),(1608,16643981407),(1609,131954818023495),(1610,131957099724838),(1611,16107044959),(1612,16912449631),(1613,7181418558),(1614,1135006073419169860),(1616,1121499673456353444),(1617,1121499673456353443),(1618,41875712501565594340355481332618723496),(1619,15704342623),(1620,136355146301551),(1621,136355146301502),(1622,1053947878001582186),(1623,8892380094404589273257),(1625,6863008549519456665658),(1626,1053941280126509124),(1627,116560715472954),(1628,869298094457921700),(1629,918840439138066596),(1630,131955623329875),(1631,1080992566852616244),(1632,1135009372759720060),(1633,102265185853589),(1634,64382827035356422594650261),(1635,131953878605882),(1636,75264524673640661775818925),(1637,1135039059976421544),(1639,129758144225455),(1640,1966142),(1641,8855491114253837205588),(1642,138554573144173),(1643,128107333427397),(1644,6789194545579405934629),(1645,76473450493255290950525104),(1646,954865387664900180),(1647,113262516879511),(1648,138554169589871),(1649,8191340768108928786603),(1650,5111781310319500675177359903031472),(1651,128655745876030),(1652,6862873394245863424055),(1653,7822257240352733216823),(1654,918840439003709588),(1655,954865387799216296),(1656,116560715268146),(1657,1135035761173004412),(1658,7859231815839272698003),(1659,8855513644898841092270),(1660,918837140468826260),(1661,918840439205175444),(1662,72544257098546863165366445),(1663,138554573144189),(1664,589326561757584993423820439710),(1668,77682376290325531360313412)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2460678,get4 s2460678 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2460678 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc67a82450bc1 0x19da1b1c66115ee 0xd8c32984270676 0xa943308c650606) (w 0x135428a8c4d195e 0xff4031844501de 0x21a41ed885481df 0x3be21f80ee8607)) (q (w 0x335451143638b96 0x122605586a087fb 0x2224330c9511109 0x23ce4a888628f9b) (w 0xff2511c1c905c1 0x284c42743fd81de 0x2d0a516c95110ea 0x22d4433882507ae))) (q (q (w 0xd3c34988791112 0xb946768389061e 0x19021ebc1c905ce 0xd540cc4b4380fa) (w 0xf5a16cc2d90226 0x22d21ebc1c908fa 0x304e45f8c1194e6 0x14e462683d7145a)) (q (w 0xd8c2e48c0908b2 0x7840d7436381de 0x9b21ebc21d00f2 0x9b60078c070022) (w 0x218c516ca2b10e9 0x29242d04c438c4a 0x3bc1fe836312e2 0x25c403e890292e3)))) (q (q (q (w 0x3be1fe80ef06c6 0xd8e18b832f1021 0xff62ef827b0bc9 0x21524b8c0a70075) (w 0x10fc0774a4999d6 0x70638581c081df 0x109c21583551431 0x21c449188808e17)) (q (w 0x327e55e87fa9913 0x19c09380790451 0x8a64c5888a824f 0x26d2658c98b10b1) (w 0x243c3b64ccd88d6 0x33ae1cf8868921f 0x33d6327823b0c91 0x80a681c9e1103d))) (q (q (w 0x218a1b0c04d06c2 0xcf41704d059456 0x342e2c688709a0f 0x725e4c4b31791) (w 0x4b2686c03b007a 0x95a096c2b50642 0x21c210ec21d0532 0xa663ea8a33137e)) (q (w 0x1a82687c9c710e9 0x2fec4264c439886 0x2fec4274d1190e6 0x343c4394d1390ea) (w 0xd241704a6d94da 0x24641864d0f98ca 0x276c44e4d1591ca 0x21ea68bc6a10c5a))))) (q (q (q (q (w 0x16f268cc86b07b2 0xdd43504d1b95ae 0xe3c67588409a3b 0x1894519438f8d26) (w 0x347e599897c99d7 0xb9c170835301a9 0x348e33f82e49a43 0x19fc691825105c5)) (q (w 0x349631289fc9a47 0x349e45f883d10ce 0x145429c8d231899 0x3bc2e38ccb01de) (w 0x18b430f4d2385fe 0x204496461f8532 0x32ce0188cb2925b 0x3bc69184d506f9))) (q (q (w 0x20ac582884081df 0x348e0188d111a26 0x1902077c43f01dd 0x23ba21fc5df07fa) (w 0x305444b4d2997d6 0x4341704c159176 0x17c4441410d85ce 0x34b61d78be69a57)) (q (w 0x297e5458a5f19f1 0x145426a8539189a 0xe1a697c0ef00c6 0x311c4314d31844e) (w 0x14de29b883c988f 0x1d220fdc1fb0505 0x220a141c75313d6 0x32723a4c86107b6)))) (q (q (q (w 0x347c4574d33996a 0x181c01187c71122 0x16bc2d98a6b04d6 0x22e2535cb1d0d42) (w 0x25844304d1f939e 0x1a843168d359106 0x34e60db85b29a6f 0x7ee10d81fb04ad)) (q (w 0x34ee43283db110d 0x34f642381bd1061 0x268e42d89a31031 0x1a4a69fc9e11039) (w 0x2484535cc1514d6 0x21ca490c4450b0a 0x2adc44e4d418be2 0x350e4488837109a))) (q (q (w 0x228a4efc9df1079 0x351643c88671396 0x18c2b48a8301dd 0x1614350456989aa) (w 0x351e2b488d10c3a 0x24826a4c7d10d39 0x2794412492188aa 0x15a26a5c8b51112)) (q (w 0x15a66a385711242 0x351c2c284451a2d 0x5744be45698ad2 0x25f664488b49243) (w 0x322621586850849 0x22476c6af11d9 0xe0a68bcd230cf6 0x17042304d478766)))))) (q (q (q (q (q (w 0x17942b58b589a9b 0x87c1414d4f989a 0xecc1c0837f0262 0x11140778d2f195e) (w 0x87e62684d500c6 0x23ac3e882470e15 0x29ac4974283854a 0x1a3c2f888af0b1a)) (q (w 0x15b42e78283182a 0x111410f844108aa 0x15c4626856900c6 0x31341118d4e843f) (w 0x34bc6578d330507 0x1354031844501de 0x187414c470b8ae2 0x1f4622088d10bee))) (q (q (w 0x26fc4c38cf91845 0x16cc45788830362 0x30540e6868f0be2 0x87c38584550fa2) (w 0x313429c84d5088a 0x86c680421f8ae2 0xa0e1418c848437 0x87c2e4845501de)) (q (w 0x87e2b88063088a 0x3224173838f1981 0x91c122801302da 0xff42fb86390caa) (w 0x14e403188d111d6 0x170c1be8571189a 0x13242b4856d09aa 0x28621c7c21f0b82)))) (q (q (q (w 0xecc215842706b2 0x22ba385c6b3054a 0x34dc2c687d19312 0x19d43858a5f193a) (w 0x190c664861e8e17 0x4cc03f807d118e 0x11142b6838f0e16 0x313429c857300c6)) (q (w 0x17042e184c90ae2 0x15a426a837d002e 0x1114141421f843e 0xa0e10f857100c6) (w 0x4cc03f843f1909 0x3bc00b84410ada 0x15c42b984450506 0xb92077c569043e))) (q (q (w 0x76442d421f8392 0x2a2c69042839062 0xe3e49c810c86fb 0x21cc434899f10a9) (w 0x221c1cf88508883 0x3bc2b48c088c3f 0x194c10d837e8e17 0x335c13280630d3a)) (q (w 0x15b40978767077a 0x135422f85690e16 0x7ea10dc0ef1302 0x160427f8013052e) (w 0x17dc097821b0b96 0x335c1328063077a 0x15a4385856d0ece 0x3bc4c084d508be))))) (q (q (q (q (w 0x2449c8d0880c7 0x64222822f0802 0x2623085c508be 0x2447582471a91) (w 0x18c099807d0ece 0x1c2c2b680170aee 0x260426a845f0ad2 0x10fc613400981de)) (q (w 0x18c099807f0012 0x15b42bb8017088a 0x135422f85690e16 0x1d9a004c0ef1302) (w 0x18e004870b144e 0x4cc03f843f1a2d 0x15b42bb801700c6 0x117c2e38d4d1302))) (q (q (w 0x15a407784d508c2 0x15b2004c70b0012 0x1ef2031c013025e 0x261c45d40ef869a) (w 0x339c3518c23160e 0xe1413c822a83f7 0x1ac607421b8702 0x9965ac8c4c845f)) (q (w 0x2fda14bc63700e9 0x313434985a50462 0x100635286a104d6 0x1a4c2d282311241) (w 0xfb463b44ff989a 0x16066678a748ad3 0xda2385c63b170d 0xd2c63e4369801e)))) (q (q (q (w 0x55c2658582918f 0x2d641c0856d189a 0x9fc32048d18262 0x89c0d784b30bc2) (w 0x13ec21f4921927a 0x289e25a84430bbe 0x1a8a535c3b118d5 0x18946234a758156)) (q (w 0x31c25c3c6a50d42 0x12ec0364bf78766 0xcb419b880e981f 0x1e419d8d1498d7) (w 0x216a63bc0770f46 0x2162644c847062e 0xea64ec845062e 0x153c4644caf81d6))) (q (q (w 0x36e06d88d69993 0x218a220c9930881 0x203266bc87511ba 0x32b2673c333066a) (w 0x12842ec4d019312 0x1bb4379843316ae 0x342659685b30be6 0xf7431f8a0909ce)) (q (w 0x26e44e1853706ca 0x20f44e78ce110a6 0x202445d86831112 0x7ee2ad81fb1a02) (w 0x239a680c3ed06fd 0x272415882b31502 0x181c3028cb50892 0x213441b889d1412))))))) (q (q (q (q (q (q (w 0x26243ff87c70f1a 0x5ac5fe87289a2b 0x1d7a68bcb0709ce 0x1cc4022475f8e86) (w 0x1a8c59684331a5f 0x112699c6a10b72 0x2a0402f87030e6a 0x181c3028cb5194e)) (q (w 0x1e3442688371412 0x345429589890ffe 0x270a381c5cf08ee 0x16ec0eb81d91a2e) (w 0x20f467088530d42 0x1c0c3e988091176 0x34220fdc1fb080e 0x2b1c5fe8a09037a))) (q (q (w 0x1c0e31f826709ce 0x1c3c05f802703bd 0x1c41ed89b10da6 0x1f6c416883100ea) (w 0x139c01a863f0e06 0x2d5a381c26702d6 0x12842ea85d90bea 0x19cc15fc2bf0006)) (q (w 0x26c437686f31646 0x2cb427187ed07b2 0x1f7c4138843108e 0x2ac42ad89130e06) (w 0x1a844e184e7006a 0x26e458382670c5a 0x27ca2eac1fb0ae2 0x1cac01383eb1646)))) (q (q (q (w 0x1c44698af3017e 0x2c1c0b58267166e 0x139c4dc863f1362 0x1dac2ea47039386) (w 0x2c8c5e145d583f6 0x139c0b58b2d15ae 0x16e42dd86a10d46 0x16cc22480830fda)) (q (w 0x104259bc1bd065a 0x1d436d8bc7073a 0x2d7430487470e9a 0x313c15980289787) (w 0x1d43a3860900b2 0xf7c5e14cb5865a 0x20c59b8635196a 0x16cc2248a09098a))) (q (q (w 0xb5259bc1bd065a 0x1b6c05f8121131a 0xcb430487470e9a 0x1d1c11887668e8f) (w 0x15c4262889d0892 0x20dc50481bd0b66 0x1ffc3e3878d109a 0x19140fd868d0baa)) (q (w 0x1bcc37682be83f7 0xd9c4d68682857f 0x10e42ec436786ca 0x175615e836d15ae) (w 0x20243a3c33b17b1 0x85457c474d8fc6 0xd9c15fc2bf00ba 0x2cb4376853d0ce6))))) (q (q (q (q (w 0x2624404436789ce 0x19ca1b3c55b06ce 0x1cac1f5853d0baa 0x7640eb803500e2) (w 0x1d342eac16b09ce 0x1a841608367080e 0x16ec0ea81d903ae 0x2c1c4e189130c5a)) (q (w 0x14f415f867286cf 0x2cb42ea86ed1466 0x7540ec81d70c5a 0x1f5a0eacb0709ce) (w 0x1c9c057833f0202 0xeb43f38bb905c2 0x105451981b10712 0x22c3f187eb1626))) (q (q (w 0x1440448055010e 0x1a343b581d500a6 0x76448989c306ce 0xb042ad85bb0d42) (w 0x7544e140518c5a 0xb042ad89131372 0x14c5ec880880a7 0x14a02ac30f139e)) (q (w 0x1543b586a10fd6 0x14631680510666 0x19ca029c9891079 0x1c3c0ef853d034a) (w 0x139c1ee816b00e2 0x16ec4e18b07133e 0x1dac41680558c5a 0x1a843ed87a500a6)))) (q (q (q (w 0x1460fd862d00a2 0x1a4a029c4e51749 0x164c05a41d59726 0x234c0ea86c2857f) (w 0x105649a83678b3e 0x7a1b3c4e706cd 0x90436781f70f5a 0x1b8c3d581bb0476)) (q (w 0x1a7c1ee87ed057e 0x175619985930b22 0x329a393cb5d0f55 0xa4c5ce474d80a2) (w 0xe5c62986928faf 0xfaa4c6c68f100a 0x1c446b872b0576 0x59c050854505e2))) (q (q (w 0x267e4f189c90a32 0x18dc5978ba70fae 0x1e344a786a50d42 0x227445d87ff0f8e) (w 0x2c4e1228bf2935b 0x249c094813115e2 0xeec1ea874915c6 0x220c56e88730d4a)) (q (w 0x26b641b89ad0ed6 0x1b0c286818d0b4d 0x111450180088b4f 0x14345e385a89407) (w 0x1b0c5c9c74311a6 0x20145d38bc380be 0x1ffc23b8b2f115e 0x18dc4a7878d0f8e)))))) (q (q (q (q (q (w 0x26b42b888bb0d42 0x7ec02888370e9a 0x2b1a028c5cf0c8a 0xd9a0fdc7df065a) (w 0x1a7c2dd85b9006a 0xd9e5d38beb1226 0xde01b80350b79 0x10523a6c22300d9)) (q (w 0x2cbc01b891306ce 0x23ba20acba717d6 0xb9a4d6c59f172a 0xe0411181cb0c7a) (w 0x1a0c545837f14ae 0x18dc2dd463d87aa 0x1b0a0ebc1d7158f 0x164c4698ca78526))) (q (q (w 0x16ac3fd4cb58b22 0x16aa684c08d0112 0x1cfc28686930282 0x164c46980750d86) (w 0x105444d8d158b22 0x75c01b891308ee 0x32646848b2f174e 0x163444044158c8a)) (q (w 0x352628685aa9a2f 0x173a6a6c73f0282 0x57c2094415882a 0x24d438c88d30522) (w 0x2da41b386db0d86 0x57e5f58ba70526 0x1a3c5f586071a29 0x1f6c41e8835174e)))) (q (q (q (w 0x191420a87690f4a 0x26b21b3c5cf08ee 0x10560eb80371226 0x21c44d6cc630ecd) (w 0x10526a7c3d507b2 0x2f8c2c68d4f126a 0x35463b58880882b 0x353a20ac58d082a)) (q (w 0xdc4898b5d0baa 0x2cc29845d58f56 0x1d428f86cb003e 0x35442c885930052) (w 0x16cc0fb84490baa 0x1743d581bb0476 0x244c23b841500b2 0xa668481d7006e))) (q (q (w 0x16f434f81ef0825 0x63402284330b72 0x182436185af0b62 0x234c38887311226) (w 0x164c0eb80370b22 0x16ac26085ae8377 0x21f211dc18f17c2 0xa452644158ed6)) (q (w 0xccc3b58d168053 0xa445cc40298052 0x234c03a86c30e2a 0x2c32148c6a30c6e) (w 0x16c000823b0182 0x234c3738291057e 0x20d22eac5930b22 0xd9c01487318b1a))))) (q (q (q (q (w 0x1f5a014c0510b9e 0x2cdc4294367974e 0x1a941b387ab8c7a 0xdc48985d1129e) (w 0x1d323ebc40703ae 0xe04526c37f0252 0x1a925ccca8b166f 0x2cbc3d5499f933e)) (q (w 0x244c2e886a50fae 0x237a3d5c407006e 0x178a3ebcc65149a 0x2936652866b04de) (w 0x1ac30684ad0a26 0x191435087ab0c3a 0x169a3d5c4070d6e 0xf7c46980750e7e))) (q (q (w 0x2da45d3894f0d4a 0x327c3d588a31136 0x1914489803703ae 0xa402885cf08ee) (w 0x1eae3fb8ac48b4f 0xdc4cf4ca590e2 0x1a8431a86371226 0x14322d3c5a70052)) (q (w 0x2b143524d538e7e 0x253c5e14d55929e 0x2e9c4028b2f03ae 0x1eec45187811136) (w 0x173c23b86450b4e 0x169e0148c9f0052 0x18dc5b483670d49 0x1e943b486a10c6a)))) (q (q (q (w 0x18dc4cf4d578fb6 0x1e943b486a10c6a 0x20f44188d570fb6 0x7da2d3c0290b4e) (w 0x103400f80b5036a 0x1d9c2d289e50462 0x6d603a86cb0666 0xefe59b8c63077d)) (q (w 0x11dc1ef81b51a9d 0x21c20dac6a5129e 0x2e5c286440d8062 0x168c5e380750e7e) (w 0x19146a8899f8b4a 0x327c0da4b97929e 0x1a8431b8913006e 0x18dc01b8b96836b))) (q (q (w 0x11dc0da8c9f0d42 0x1a941ea83be836b 0xe125cbcadd10da 0x2e5c20a4d4f8ad6) (w 0x2a920dac575036a 0x14c42d285a30462 0x131457044158ece 0xb440dc85b3073a)) (q (w 0x267a0dcca090666 0x1e94350894f0c6e 0x2cf21cec8350fb6 0xe744184aa5801e) (w 0x6d623b8645036a 0x168c260893b0829 0x6d42d3439d8a5e 0xa601480510b9e)))))))) (q (q (q (q (q (q (q (w 0x31341118d4f0bc5 0x313411185e0836b 0x14401486a30c3a 0x16cc0de884a882b) (w 0x2cbc5d38d33196a 0x1a7c59b8a8b1932 0x14ac23b841507aa 0x244c2e780510052)) (q (w 0x2cda20ac1d7006e 0x104c54585a787aa 0x1054044808b03f6 0x21c220ac33300a2) (w 0x2cf65d38923196a 0x22d4412823b0375 0x75c01b8913167a 0x22c20941bb8666))) (q (q (w 0x33240dd40898112 0x22e29585d108ee 0xc466089871081 0xccc39380890116) (w 0x22e34f82988113 0xa432284150112 0x22600485cf00a2 0x1fac5978ba71a29)) (q (w 0x191404488891102 0xdc48985cf08ee 0xecc0da408983ae 0x18742d386a2836b) (w 0x2e220dac3b3036a 0x6ee43883990d86 0x234c03a8d4d0d85 0x2e9c34981bb0b26)))) (q (q (q (w 0x3264684893508ee 0xdc4898c4d0462 0xaf446b41bb83ae 0x1cac1f5853d0ce6) (w 0xa66273816b00e2 0x27f414c858d0ff5 0x6ec34f87ed0b72 0x75c0448407036a)) (q (w 0xa43228913006e 0x32d2044c5cf00a2 0x6d65d38b6917d6 0x1cc20ddc2ef0ce5) (w 0x183c62640898112 0x14401480890533 0x29c2044c0290ade 0x105662686930446))) (q (q (w 0x2b7443889e51025 0x1fac3d588688e4f 0x2e645d38b2f0e4e 0x253c35283d50c7a) (w 0x18f66648913006e 0x1c9e5d38b2f194d 0xa2402087ad0185 0x2cdc304838900b2)) (q (w 0x16cc0dc84c50566 0x21e442985371412 0x1b9c3888727116a 0xf542e883df11a6) (w 0x2d1c5e140418d4a 0x210c4448a81174e 0x7ec01b80411102 0x1a8431a86371226))))) (q (q (q (q (w 0x11dc31e80311562 0x2a0447740418a56 0x33244c388268373 0x20d441689e5101a) (w 0x1e7a020c041107a 0x1f0412281c711d6 0x4dc19d890100da 0x21c45158ac510be)) (q (w 0x14de1ea87d70ff6 0x2e9c4a788051785 0x14dc64f863d965e 0x1a944a78ba7165e) (w 0xcec5d78bce8a6f 0x1f5c29b88b50cb2 0xdc0eb86a507aa 0x10423b8c651226))) (q (q (w 0xecc59b45378012 0x1c9a398c8710e4f 0x7c0fb47ad8ade 0xdc489863c83ef) (w 0x1cc43d68cc103ae 0x11dc0fd86a507aa 0xc4322856f0082 0x15bc04480090a6e)) (q (w 0x19142e780510052 0x2f0c1188c4c8083 0x20145d38beb129e 0x1f6c3d2876908ee) (w 0x224020883d106a 0xa6432285cf0052 0xa42b880510052 0x24f409887588053)))) (q (q (q (w 0x14659087588083 0x144c4b586b71499 0x274c5cc806b095a 0x7ee56e88768113) (w 0x2264438c910112 0x1dbc1f783f106d1 0x8943b780128a6f 0xdfc2568041025e)) (q (w 0xebc29b8b9911be 0x234c3fb86c28083 0x16442c981d70a6f 0x2e9c40387cf0f2a) (w 0x22cc597804110ee 0x20ec46085cf0112 0x14342d1463d8052 0x1e543d586a48e63))) (q (q (w 0x2cbc5d388070f9e 0x10443b863d129e 0x230441d85cf0112 0x14344e640418052) (w 0x17c361874311a6 0x18f64c388868113 0x169e1d985a70d49 0x17c36186371725)) (q (w 0x2a043b4c94f0d42 0x32444598ba7165e 0x1e542e784770c8a 0x230441d88070f9e) (w 0x106014804110a2 0x12cc31c8ce30bc5 0x173e1fc83f706d2 0x8522ebc5f10bad)))))) (q (q (q (q (q (w 0x234c37685d70fda 0x16742cf8cab07ba 0x230459788070f9e 0x18b451988b90c5a) (w 0x1d1c43245d79172 0x21423a3c8b909c6 0x175c44387471412 0x230445c85f11076)) (q (w 0x10601480411a3e 0x88c57b88eb00a1 0x24e434e87670ca6 0x219469d8a9c80a3) (w 0xefa2ebc83b110e 0x14442885d70b9e 0x173e01480410aea 0x5fc1fb876f06d1))) (q (q (w 0x21442e785d7077e 0xa4020857500a2 0xa4648888703f6 0x3242020c0410ed6) (w 0xa941e340518052 0x14435041fb8ece 0xa402088b90c5a 0x14664886a08083)) (q (w 0xa40208a151181 0x10430b87668053 0x72412b40298052 0x1061db82a30446) (w 0x6c40e186030ea9 0x12021dfc2571642 0x6ba2e7c0430986 0x10b60e18af7085a)))) (q (q (q (w 0x1e8a2ebc8e900d9 0x2d44603872d036a 0x1792329c131025e 0x1e8e2eb8747895a) (w 0x12cc2ee82a919c9 0x1eb4094856c8f5b 0x18e432947ad80da 0x12b4268856d0cd6)) (q (w 0x244c2c2822f0f5a 0x1adc01485c5006e 0x8bc3d18225044e 0xf5451b85e28ca7) (w 0x175e2eb837f095a 0xebc3d6c3a700d9 0xf466c86028f83 0x12b44a987550072))) (q (q (w 0xebc2eb82270f82 0x8bc3298349050a 0x175e01485c50b0a 0x1b4545815505d1) (w 0x1f060348c7e8ca7 0x19540fe82010ca6 0x806014822f0bae 0x12d43b7870b00c5)) (q (w 0x8062c282010baf 0x194e09481570709 0x194e32987470b05 0x19564688c1d001d) (w 0x19543cd807707f5 0x554094856d0966 0x2d1c0db80b487f7 0x16442c9860317d6))))) (q (q (q (q (w 0x1e7c3aa872d0f36 0x15b409887530f4e 0x8941fd8583095a 0x16142eb8653044e) (w 0x171410080371226 0x2a0469440b58052 0x16442c98ba707f7 0xbc38e872d0f36)) (q (w 0xd82329c79f0ea6 0x19541fc80c703d6 0xaa43358ad313f2 0xec412884b30d6e) (w 0x4c44688b210ada 0x1ac11885d70ca6 0x313402082a30446 0x3134111842d0b0a))) (q (q (w 0x2d601485c5016a 0x228a1b0c4ad1279 0x2854216c8971306 0x2d42f4860f189a) (w 0x2fe205ac0290b8a 0xf449182030692 0x1d1403b807b0072 0x225c5c188a28ca7)) (q (w 0x1c2e25a87b08d6f 0x173a3a3c0430901 0x1b2c29a8609017a 0x1b1457485af0e96) (w 0x14bc0db851f0a3a 0x228c429844d0c06 0x14763cc87d3112e 0x70e0e1822104ad)))) (q (q (q (w 0x27b40e180790ca5 0x27543e242218392 0x8842e7c4b50886 0x283c15180670012) (w 0xfea110c1c913da 0xfee42087af0fce 0x194e4388a131095 0x34a21fdc77507f5)) (q (w 0xe643ef876d0f52 0x16442c983fb1426 0x1a4c34786050ca6 0x8c4014822107f7) (w 0x88664c80b5045e 0x6d429a814318a5 0x1dd43d787e7089a 0x1814435886d10e2))) (q (q (w 0x66c574852e836b 0x1f0c3cf844d0da6 0x223c3c4889b0ff6 0x1cb438e8d288ca7) (w 0x71464547c3805e 0x164c3e181c50daa 0x9041c486530b22 0x1a3c0da83990c0a)) (q (w 0x1a4c01485c50582 0x6463641b5816a 0x1b540ff82e28ca7 0x1b7c256806d02aa) (w 0x194c0da86930712 0x6d601480b50442 0x1a4c347824107f5 0x2cd205ac0b5036a))))))) (q (q (q (q (q (q (w 0xddc1b886d9027a 0x67c2dd869f0c6e 0x19c428f8709033a 0x313405a86b6833f) (w 0x2d611080290b8a 0x1714626868f0d6d 0x2d430785e90052 0x314c187815e816b)) (q (w 0x14d4057814305d2 0x224444e8605089a 0x1a4c3ff87c70f1a 0x57e16089890d1e) (w 0x180c22682cf0a69 0x1a4c448889d109a 0x72464541b59312 0x6745948b2c83ff))) (q (q (w 0x11345f8422184ce 0x734448889d0692 0x22720e6c98913da 0x2ca45a742cf9312) (w 0x270c583819d09ce 0x21e4301844d1372 0x202445d88971146 0x57a1b8c7990fa6)) (q (w 0x22441c486030362 0xb3c1b289890d26 0x1134110415f836a 0x26e44e18b070c06) (w 0x202445d88971146 0x19140af87990fa6 0x2d401485c503da 0x180c0d881cc82bf)))) (q (q (q (w 0x6d44c482cf1122 0xa42e2815f06e2 0x5a4023415f816a 0x207c5d389350522) (w 0x1f1c3c687491106 0x34418789890ffe 0x33e454c8d0f015e 0x7b41db81c91a0e)) (q (w 0x6e2023c06b0462 0x2fac3e885910b26 0x1f1c3c6884d174e 0x191402382310ffe) (w 0x14da023cc4d1312 0x2fac3e885910b26 0x1f1c3c68873174e 0x11c11889890ffe))) (q (q (w 0xedc5114047989a 0x2d4023802882d3 0x8d42d8404782be 0x77c1f08b570bea) (w 0x1bcc38689a10346 0x119c0b586e30dda 0x2c1c13384e7165a 0x33840afc9b91386)) (q (w 0x1f4c40488bb112e 0x17140f6855b008e 0x1d62023c0b50052 0x2d61118b210386) (w 0x1eac36982970d45 0x6d62c885930fee 0x802020c60f0081 0xa42e2889516c2))))) (q (q (q (q (w 0x26ca0dcc0471142 0x73629a852f017e 0x2d605a83b10c79 0x2d1c100c44d0a51) (w 0x1e540dc8851174e 0x171444a88070f9e 0x11c45088c10052 0x260c30381b48373)) (q (w 0x1f3c3ca88b3174e 0xa42e28895100e 0x6e443b88a11182 0x10462641b9808e) (w 0x1f3c3ca81b48443 0x8c44598ba7100e 0x6e411088771182 0x6e462680470052))) (q (q (w 0xa8c2eb80b4836b 0x23042c28c4d0c1e 0x6e40da8c6f10a2 0x2d602388c10052) (w 0x230405a89891171 0x267c4474047808e 0xf543e08b98816b 0x10435086a50c3a)) (q (w 0x26320dac0470052 0x1df44478923174e 0x171443587ef0f6e 0x6d416080470052) (w 0xd9c4c68ca48373 0x1a945d389830c0e 0xa5e5a487aa8523 0x1a9464f829110da)))) (q (q (q (w 0x2e9c4898beb006e 0xb0402381b9129e 0x1fe430441b9836a 0x1a945a78711116a) (w 0x21e44a78603047e 0x202444b88a3085a 0x19140da81b90fa6 0x174402380290b8a)) (q (w 0x6e61648532836b 0x6dc3698ae90ce6 0x261c43e42919502 0x2d605a888a859f) (w 0xd9c148898d1095 0x11343018983047e 0x8fe352894f174e 0x21f44028b471739))) (q (q (w 0x8fc142889b108e 0x253c3528c9f016a 0x2e9c4898beb006e 0x147205ac5c50c8a) (w 0x228c4298603037e 0x191405a823f912e 0x2d62e885c503da 0x2e9c5a48a811aa9)) (q (w 0x1edc3f7886b108a 0x1eac42043678efa 0xdc35286070522 0x8c5d38983163a) (w 0xa464a7844d0c06 0xa444368a13108d 0x2d42e8823f06ce 0x17140f68645036a)))))) (q (q (q (q (q (w 0x1c9a05ac0470052 0x1edc3b441b587da 0x2a043be87ef111e 0x8844228ba7168e) (w 0x225c05a80470c8a 0x223a110c0290b8a 0x1fbc3db877d1696 0x225c11085c510d6)) (q (w 0x88602380290b8a 0x234043846b08fd 0x8fe0b38940810f 0x11c35283d50829) (w 0x15cc2e74291816a 0x1e6c098826486cf 0x1a9430e83d50fba 0xa4450183670d42))) (q (q (w 0x2102132c0b5008e 0x10044be429195b2 0xd9e3528683193e 0x327c5d384ff1949) (w 0x721b8cc4d0462 0x25042de80d903a2 0xd9c1b8865908d6 0xf544898037129e)) (q (w 0xa435086a504d6 0x99411080b5008e 0x88667086a0816b 0x181c2d8823d0d21) (w 0xd9e4e7889084cb 0xc3400e833d1959 0x23e40e883d510c2 0x270c2de86a509d2)))) (q (q (q (w 0x250406c8913010e 0x21e1b3894f08d6 0x30521b8c5250ce5 0x171402380b5010e) (w 0x2c843d340478052 0xa8c11181c3077e 0x182c2eb8767077a 0x216418e85d4810f)) (q (w 0xf2c0e48d0701fe 0x7b432282c11272 0x18dc34f82310fde 0x16cc2628608816b) (w 0x2c8c2de819d17da 0x211415786730a7a 0x1b24469874f016a 0x244c34686450c6e))) (q (q (w 0x164c2c887ef006e 0xd0c4b740b58462 0xf5468c88590eee 0x1d9c05a86a311ba) (w 0x223c445886b0aea 0x2d62c280870ba2 0x6dc24080fb0181 0x2c8c02d850717c2)) (q (w 0x14bc29a86090a3e 0x244c22686031306 0x2e0c44d40fb806e 0x2d62e280b50b1a) (w 0x212a07fc58d111d 0x2d21bbc871055e 0xca420740b58ae2 0x2d401443bf8716))))) (q (q (q (q (w 0x26542d940b5808e 0x2d464843fb8ce6 0x1fe41b78b9c816b 0x100664f887110d2) (w 0x3ee373871101f5 0x2b745a7888110fa 0x18dc3b58d190802 0x191435086a5129e)) (q (w 0x1d9c11885d10d1a 0x244c01b8087193e 0x11c01485c50ae2 0x18743d84087816a) (w 0x21c3b385670d42 0x1d1a043c0b5008e 0x2f41fd85070d9a 0x14d4457884d0402))) (q (q (w 0x18b40af40b5889a 0x19c45dc80b502bf 0x14d429781b1015e 0x244c2268603163a) (w 0x1fcc0af43fb806e 0x3fc1fd8401913a 0x2bc67c43fb806e 0x80429a81b1109a)) (q (w 0x22743fc844d0c06 0x327c4e78891115e 0x806489803707f6 0x16442c982c1033d) (w 0x244c4578873016a 0x14bc0af8671006e 0xdc2268603163a 0x2d601b80ff0802)))) (q (q (q (w 0x227443980fb169d 0x1a944a78891115e 0xdc05a8c9f139e 0x1a340f686450ab6) (w 0x1d9c2b882310402 0x21c0f6855b0aea 0xa602380290b8a 0x11e1a481c90405)) (q (w 0x2d42043c01501a9 0x146442d40b58026 0x57e13c838081f7 0x1e8a0cfc3bd0ecd) (w 0xd82100c1cb0356 0x147c06043618c1a 0xb4c04e80c287f7 0x20546758820813b))) (q (q (w 0x53c17144019026 0xbb42dd414f829a 0x1d7410142ed8d46 0x99c0d28b0e881f) (w 0x31ca20ac6a30ce6 0x254445841e183c2 0x119e511806c885b 0x1da2164c2c90b65)) (q (w 0x325c5d3880504ca 0x1e443e588bf1162 0x2544608447f9006 0xa42e4847708fe) (w 0x13fe02a89ce88ff 0x221445b80550d41 0x15605588030f96 0x29d422083d515c5))))))))) (q (q (q (q (q (q (q (q (w 0x72434e8d070492 0x2ac2ba87671272 0xa42e586bb185a 0x288c3b3444188fe) (w 0x1104283c349078a 0x110623f80290b96 0xafa28eca3310ed 0x94448342bf929a)) (q (w 0x11fc35d87670aee 0x13dc32045298052 0x30d40ee82be8a6f 0x21542dd83db03b6) (w 0x1ebc438886910da 0x241a0edcae71326 0xa423f86bb0aee 0x2c8c4bb83be83bb))) (q (q (w 0xabc58d8673036e 0x227c43a832907b2 0x1e443e58885109e 0xefe31282bf9006) (w 0x1241018bbb057d 0x243c1df81da8b9f 0x173c18783470aaa 0xe241de824d057e)) (q (w 0x1d9c118852903ba 0xa42e485cb0ae2 0x21520edc44108fe 0xefe4c9886912ca) (w 0x14a63128a03127d 0x173e31286490a02 0x213c15f838b10e9 0x163461a42bf910a)))) (q (q (q (w 0x67c312851c8bab 0x76c45e888703ba 0x1c120cfc47f0052 0x3c41b786a907ba) (w 0x13fc457858d01ce 0x76e1cd85ae81cf 0x21320eec6710a61 0x39a1cdc84b1382)) (q (w 0x16c401a808d0046 0x275a011c5bb0c92 0x1de443e888303b6 0xe6c01187b30fd6) (w 0x8e2b887670462 0x1aec34e85e90156 0x11040cf805508fe 0xd601485cb03da))) (q (q (w 0x8c62a85eb10e5 0x2ac02a8a330aea 0x2ac23f87d503da 0xd42e58441033e) (w 0x164c47140238052 0x14d42d285ab089e 0x44c08a80af0306 0x11dc2b8889f1852)) (q (w 0xd5402487cb1006 0xd631b86351162 0x227c64b8cbd0739 0x200c23b80350a9e) (w 0x1a8201ac8b10f22 0x1dda01ac035192e 0xd4011408d8aea 0xa42e585c908fe))))) (q (q (q (q (w 0x13cc3ae85e2806b 0x74460582590406 0x184c15089430a52 0x12422085750ece) (w 0x172423f802306aa 0x39e01a80290b96 0x2c8428c84b910e1 0x2c20cfc79f1096)) (q (w 0x24cc4de85a5027e 0x23ac527819f0b1a 0xa840e182030eba 0x3dc3b382310c26) (w 0x16c2058c355080e 0x2c209fc625148e 0x18944a181d11226 0x1104073854f011a))) (q (q (w 0x172423f80230092 0x23601a80290b96 0x2c645785eb0b9d 0x168c26d825b0bf1) (w 0x14a428082590c9e 0x8c457380371286 0x101c0f685750ece 0x8c02480b10c4a)) (q (w 0xa42e585c908fe 0x2182058c08d006a 0x36447c83d5003a 0x24cc581846d0d52) (w 0x4fc2f588af0b1a 0x250c4a48a4f03a2 0x2c42a7891315ce 0x172401183550092)))) (q (q (q (w 0xd431280290b96 0x294c12b4023811a 0x23650088bc806b 0x2c613b81ad03d5) (w 0x1d9c34b82a1084d 0x15d462a869c81cf 0x1fd41118874827f 0x14d40d880b904ae)) (q (w 0x2f44c786711636 0x213c410889f065e 0x2c820cfc8030f96 0xcbc40941db8446) (w 0x2c240cf42039082 0x27fa0cfc84f113e 0x6c4197898f0ce2 0x76c12b87510ea6))) (q (q (w 0xa840e18223050a 0x237429e84148387 0x139c42588410b26 0x96427985de83b7) (w 0x2a5443642579816 0xe6e4c8889b10fa 0x2b9c1cd81db0521 0x100431289431292)) (q (w 0x15c435d813f057e 0x23ac0e1413f806e 0x163440e41c38446 0x70c35081db1322) (w 0x250c4a48ae7149e 0x1ddc150819f0c4a 0x15d43b38037027e 0xa42e581ed0ae2)))))) (q (q (q (q (q (w 0x4fe011844108fe 0x147c1c980b90a69 0xabc3398b1b05a6 0x227c43a832f017a) (w 0x200c3e5884f1042 0x70e0ed86a0833f 0x6c435d82a10069 0x213c42689d70d3a)) (q (w 0x205427f881e806b 0x263c29e8a0083b7 0x21f427f889c857f 0xdc4a481db057e) (w 0x76e055805515ce 0x22dc19787030d41 0x200c3c887cb1042 0x11241308a2085a7))) (q (q (w 0x273c5838b0917da 0x207c2f589a711fa 0xdc4a48943057e 0xb4c130c91315ce) (w 0xd40ed8407050a 0xd605581ed18aa 0x1ea44a481c31285 0x130469741c38fbe)) (q (w 0x19243148437169e 0xabc4d38673122e 0x1fcc44e886d0bd6 0x70c130889b0f76) (w 0x2ac0f68035033e 0x172c2b885750ece 0x110423f85c908ee 0xd6014813f0046)))) (q (q (q (w 0x15444f840705a5 0x1bcc59640558156 0x2c1c5c88ba504ba 0x2ae432589490912) (w 0x213442385af1362 0x2ac42787df1096 0x1efc3fa86c2827f 0x269c3148917169e)) (q (w 0x2274142832f10da 0x20643dd87f30f02 0x1540ed82611136 0x184c05581ed027e) (w 0x156c2b887670462 0x273c44e40558bd2 0x8c02a8034827f 0xa42e5847f0882))) (q (q (w 0xd655f88768047 0xa445e862500a1 0x19c453b40238046 0x14605b80b88053) (w 0x189c2dd825b0c95 0x2de0338c4c80ab 0x2e64358cb71315 0x1dba0cfc3cb0ecd)) (q (w 0x185c4bf41c38f1e 0xa0c4d141db8ece 0x5b40a2837a84c3 0xb4e64688be857f) (w 0x32021bdc2a10849 0x26ac4314393895a 0xd2467d439b997a 0x10062aa8672873b))))) (q (q (q (q (w 0x10560b8817b0229 0xf46266824707a1 0x341a21bc4b30f61 0x263c40844418392) (w 0x15b223fc85b107e 0x1fc00b84af0266 0x13ce4eb8884895f 0x13fe65e84b9109d)) (q (w 0x1420a2c1450331 0x30dc2b64051817e 0x147e18988508a3b 0x2242294c62d1139) (w 0x26d443045cb8c5a 0x172c316846b106e 0x224427188588b9f 0x173e2e7895d105e))) (q (q (w 0x26fa247c48f10d9 0xd9a2ebc89b0a52 0x18d4477436781fe 0xdc4da85b90fc6) (w 0x20a22fac1d708d6 0x2d241f285f512d2 0x112e489844b0fee 0x17d641a8ccd10bd)) (q (w 0x2eac438444b8896 0xf22fcc86d10d6 0x19d422546138352 0x2152225c0230b86) (w 0x11ac4158675136a 0x112e01185c30896 0x21ac33a896910b1 0x8c2e0844b111e)))) (q (q (q (w 0xd4c2a881168897 0x163457f411781a2 0x21e457a88b48c4f 0x3412225c0230896) (w 0x19d4314c951192e 0x25441cd463d998e 0x8c2258cc70cea 0x1a0e33a80228c93)) (q (w 0x349a35bc95d10d5 0x171c22580230cea 0x8c312895d112e 0x1926324844b117e) (w 0x230a366c14f0851 0x289c54646d98022 0x11d236fc253038e 0x289c2f284930966))) (q (q (w 0xb840a9824704ae 0x3134065867f0dbe 0x332429d804b0ade 0x112c01185cd0a9a) (w 0x94c33f815284af 0x95c00484590c36 0x95e22585cd0046 0x2ac693895119ad)) (q (w 0x1924225868304ae 0x1ed4257847284af 0x32c10f8c4c895f 0x2aa467b83d0843f) (w 0x3134632815307ae 0x2a340e28ca30ade 0x112c05b84af043e 0x2de01185c706a2))))))) (q (q (q (q (q (q (w 0x115c30d8539187d 0x112c05b82ff0012 0x2de01183510b8e 0x2dc055895d06cd) (w 0x95c2e386490896 0x136430d40b78046 0x22fc520889682a7 0x95e03f8b42843f)) (q (w 0x7aa17fc625117d 0x18a4663436784fa 0x112c10f86830896 0x87c2e38cca843f) (w 0x2de011844b016e 0xe6a0cfc6ad033d 0x299210fc8750cea 0x1a9a1ebc375152e))) (q (q (w 0xf5e1eb86250b1a 0xf5c41a8d2510bd 0x20ac692885487af 0x87c33a83d787ae) (w 0x8c05b819f1856 0x112e2f58bd4843f 0x12be43889c110e5 0x173644e8933115d)) (q (w 0x186230dc0ab19ad 0x19260cf86af069a 0x87c341861b07ae 0x87e01180b7033e) (w 0x264a30dc19f0735 0x19fe31286b70c4a 0x2dc0cf861b10e9 0x19fa30dc6830046)))) (q (q (q (w 0x186c10f85c70a0e 0x87e05b80230d06 0x141e10f80310bf1 0x141c2e084ff10e9) (w 0x20aa27fc21f0046 0x306c0188d11160a 0x257455f886a8c37 0x58465f80ab14aa)) (q (w 0xf5a0b0c6450d5e 0x170427f861b1856 0x87c05b80230a0e 0x272444f43d78d06) (w 0x13fc0b0867e89ff 0x171c2e181618aaa 0x87c05b802307ae 0x5c4344421f8d06))) (q (q (w 0x1a721ebc42f09ea 0x15d43b3893904a6 0x2dc2b8821e89ff 0x87e2fa888e816f) (w 0xe2405789bd142d 0xafc5f98d21021e 0x17942b6851d002a 0x132c0e18c3307fa)) (q (w 0x155c63e80690c1a 0x141e1a6822f009e 0x12521d3c3c3074d 0x70c329851308ea) (w 0x12c1d3878f0b06 0x1a2c60485070aa6 0x141e05b822f069a 0x43c27a829f19bd))))) (q (q (q (q (w 0x55c0aa8429085e 0x35c087429f832a 0x18ec2b6851d057e 0x160c0e18c7f0996) (w 0x8bc3458557053e 0xd6465940d78cea 0x2dc33a804f01ae 0x263c40940d78a0e)) (q (w 0x33740188cb71082 0xa7e3458553045f 0xa7c117c359045d 0x35e05b850701ae) (w 0x160c15fc4d10cdd 0x54421745078f1e 0xd5c283851d82ae 0x35e05b80d7054e))) (q (q (w 0x330c099801501dd 0x19bc13a864300fe 0x132c268856d0cca 0x35c1d3858309b2) (w 0xa7c2e740ef816e 0x2dc06b867501de 0x3be26c82be81af 0xa9c077851d0b05)) (q (w 0x217a06bc0b701ae 0x4ce41a88af09c6 0x35c1a68357045d 0x8be5d5885881af) (w 0x25f214fc96310d1 0x35e06b867516d6 0xafe06b86b30c4d 0x141e33888f705c5)))) (q (q (q (w 0x35c35982bf12f9 0x2a40a380d481af 0x304c06b863c857f 0x10b445a40d781ae) (w 0x147633a8854885b 0x21f44238a951031 0x1d842f245f59136 0x314171461b87fa)) (q (w 0x226c4b4885a8c4f 0x194e2a98b448c7b 0x216c14180e105f9 0x215217ec86d1032) (w 0x21c465b881317ca 0xa8c51b86668cff 0xc42bb87670f06 0x19fc54b819f0d5a))) (q (q (w 0x1a0e06b876b016e 0x1a9e33786e10551 0x1a9a35bc7e90061 0x1d9c3c1869d049a) (w 0x33c2353c5750aee 0x1a0c35385550d6e 0x35c0cf86ad016e 0x27242fa46838cea)) (q (w 0x8122fac5550cfe 0x1ddc1ab80e707ae 0x23b412782530aea 0x2dc2fa8cef0ece) (w 0x2ac4c943d781ae 0x17d425788748beb 0x1a0c1eb8649095f 0x1fa40b043d781ae)))))) (q (q (q (q (q (w 0xe3c34541619a46 0xf5c0b0835309fe 0x35c2ba8683016e 0x19d425741618cea) (w 0x58406b86830d5e 0xe3e54b8cd082c3 0x21d44428c9715b9 0x215431285d487af)) (q (w 0x19d41c7887110d2 0x584615868307ae 0x324456e40d781ae 0x18dc3544161910e) (w 0xd54601438f87ba 0x18612a806087af 0x117212ac16d1335 0x204258445d8a72))) (q (q (w 0x12c619d8972895f 0x14a188c2c10621 0xcb40904053897a 0x49e09481268243) (w 0x297a023c2a1008d 0x1ec63b44bd80d6 0x17560358c4889ff 0x9b22fac69b18d1)) (q (w 0x184073426d8026 0xb662a782d881cf 0x22232ac1310ca9 0x13ac09c4089957a) (w 0xe5e55e83968273 0xbdc07280e3190d 0x39628d856281c7 0x1af233fc3c31879)))) (q (q (q (w 0x12416c45f58bea 0xbce31982f285b3 0x14c2319c5ff16cd 0x18cc36180bf817e) (w 0x144c4a546839586 0xd601a88a08d37 0x161457f46a781ae 0x19d42aa46b78d4e)) (q (w 0x1e9a36fc2c119e2 0x443aa46e18022 0x1b82381c00f0026 0x18f2370c00f0026) (w 0x241231ecabf0cea 0x1472382c3590aa6 0x1c142fc470996da 0x18f443687091026))) (q (q (w 0x280444f463d8b0a 0x18f655f863d0b0a 0x1b7a384ccc710f1 0x18f635386b70c7a) (w 0x25633680950ccd 0x251c2d0817f14f5 0x1a9e3598357054e 0x31d201ac63d0069)) (q (w 0x27b4283463d868e 0x258442f46b78ce6 0x16141ff46df9102 0x1a9a388c67501ae) (w 0x213a3a3c0310b86 0x161442087471402 0x30ac324474781ae 0x161424786a48c93))))) (q (q (q (q (w 0x35123a4c67501ae 0x19d421483890d26 0xd3406b817f02e6 0x1b20bfc6b30c92) (w 0x1a4c26b83890d9a 0x70c2e74429944a 0xa9421487050cfe 0x1a9c34589470cca)) (q (w 0x13c427c86b3069a 0x24b420285a109fa 0x8ba0bfc17f01ae 0x170c2e0821f1356) (w 0x35143a4851902fe 0x33a20bfc6750c92 0x32dc2c285f90e0a 0x5fe06b817f0a3a))) (q (q (w 0x35c2c285650c52 0x1c2433a864902fe 0x1c443a3864902fe 0x9c40f54035806a) (w 0x21da06bc20d0412 0xa5a0b0c03502c2 0x201c3ca86a51586 0x5fe28c8b030f9e)) (q (w 0x5fc460876b0119 0x21dc0b08c911142 0x25444334035806a 0x5864b1885a811b) (w 0x1f920bfc89b10fa 0x2fe410fc0b512c6 0x228c252886684e3 0x10a633a817e852f)))) (q (q (q (w 0x13c64c384a51601 0x1a841ea861d0fb9 0x13c421444f98d4a 0x10a433a82968853) (w 0x210c4b18acc852f 0x24ba14bc2971096 0x1ab40ed44299666 0x76e33c8035052e)) (q (w 0x3c403a83730da5 0x15142378509071e 0x12d403142978a32 0x13c660c885286e7) (w 0x163443e8c351595 0x76c44d889f0c4a 0x334433a8c4689fb 0xa5a2e7c1db0a13))) (q (q (w 0x18941b78c9f1226 0x14642e78ab50b1a 0xf6c56444fd89fa 0x13f60ed84fd19a2) (w 0x26fa2e7c18b0b49 0x76c2fcc88106ea 0x11b42dc41db89fa 0x18a60e4876689fb)) (q (w 0x72c1298cfd18c5 0x19f417046a78c52 0xeec61686a70d9b 0xff44818c088d4f) (w 0xff60a984b5144e 0x15b41bc84ad0f59 0x2a2a1bcc13111a2 0x168421f8179095a)))))))) (q (q (q (q (q (q (w 0x54c3d183791792 0xd440e483fd151a 0xdfa1bcc679006a 0x2c4c129825119fa) (w 0x19e401a83790396 0x15b45e4843e86f3 0xff4546813102a6 0x10fe54583b7095a)) (q (w 0x3241c9c39300d9 0xff403f80770c82 0xe0411182250806 0xb9c1a982bf070a) (w 0x1a9c1bc843f05c2 0x19e401a81db0cea 0x348467e820086f3 0x328c1c281290e6e))) (q (q (w 0x89c00a83bb15c6 0x71c0a9820087fb 0x76c1bc83fd038a 0x32820a9c679006a) (w 0x9fc0a4420180c2 0x80433a81e904fa 0x89c0a98921035e 0x19e401a81db06f2)) (q (w 0x1ec03b827082a7 0x1a45cc41af80f2 0x7a600984030386 0x2a2c26a89f50f69) (w 0x1fc031858502f2 0x54c33c803503d2 0x3092031c4b503b6 0x5fa0bcc63b044a)))) (q (q (q (w 0x19d40d780630a32 0xd40ed815302f2 0x3a405640638cf2 0x3cc32a40e9818a) (w 0x1dba079c131015a 0x100c007838100c2 0x26f40bf41af8262 0x1fc07480f3015e)) (q (w 0x67c0318131035e 0x76c0a981790cea 0x2a2a031c679006a 0x44097838506c2) (w 0x89c0bc8c250c72 0xd40ed815300c6 0x18a465040638cf2 0x3a633c80350776))) (q (q (w 0x1ac0338b1306f9 0x1aa2079c21b070a 0x27bc3de41538156 0x72c129869d0cfa) (w 0x334c07981291a42 0xeec03180e90cea 0x3a633c803503b6 0x2d5412286cd0d39)) (q (w 0x3a40988b210436 0xd40ed83bb00c6 0x112c41a40e98cf2 0x54a079c8b1115e) (w 0x16345c341538b1a 0x3a40bcc42d0cea 0x54e1ea815281d3 0x15dc3b381c71a41))))) (q (q (q (q (w 0xd40ed83bb002a 0x22fa074c0e90cf2 0x5e20bfc88913be 0xae436240e981d2) (w 0x6be64c822082f3 0x34d20f4c5190d6e 0x7a2100c5f10b1a 0x3a40cf806306a2)) (q (w 0x7a603185d703b6 0x33cc09982010d1d 0x3a40cf80630cea 0x2182031c1e903b6) (w 0x1222074c81f16da 0x1294427419f8b1a 0x304c33a88f312a2 0x76e0318c2b14ba))) (q (q (w 0xd40ed81530be9 0x26e20a9c0630cf2 0x7a6142889d0506 0x10bc1f887e9032d) (w 0x25741ab80e7111e 0x54c458808f0266 0x15dc3b3824f078e 0xd435788ed076a)) (q (w 0x23e0ed80630cf2 0x23c66a868f1825 0x27bc171408f83b6 0xd3433c8035075e) (w 0x23c3248a5d01cf 0x1294422408f80c6 0x255c3934133845e 0x2b541528c7f00d2)))) (q (q (q (w 0x4cc2e089bf0c3a 0xd42c689f10d66 0x23c33a80630cf2 0x212c4f9885e82a7) (w 0x19d428c815303b7 0x216c666888a82a7 0x80438282608403 0x20c442d8313055a)) (q (w 0xd40a98285108e 0x23c33a80630cf2 0x26fc31680e882a7 0x16344f881330e0a) (w 0x19d40f4851903b6 0x18c0478679006a 0x39c031408f82a6 0x255c1bf40e7811e))) (q (q (w 0x39c142889b1626 0x19e401a83af0a2e 0x118201ac08f00c6 0x133c12c406389ae) (w 0x2132047c499092e 0x9d404940e78be2 0xe12074c66f0cca 0x794105413382be)) (q (w 0xdfa0afc29d02a7 0x82c3ae81a91896 0x23ba0edc04907ae 0x7a63c687c70ffe) (w 0x80603e807f06e5 0x4bc4688d3100ed 0x254441042018402 0x5360a6842e8443)))))) (q (q (q (q (q (w 0x93e38189f10dc1 0x2092130c2bf05c5 0x183c2f042718442 0xf6c43342838446) (w 0x2c4c1c2429d9112 0x966268825886c3 0x5a21b9c6f70f79 0x31c29d437986a2)) (q (w 0x2140a8819886fb 0xedc12283848333 0x17c446043b799f2 0x64c51c43c79172) (w 0x10fe027810e87fb 0xa8e15181c90419 0x96c369846900e9 0x2edc2dd8afb0b72))) (q (q (w 0x313212dc50b19ea 0x13042d1444b8506 0x213c1ca887488c3 0xd545484395917e) (w 0xd8c60f880e8983 0xc44462885086c7 0x175e23a84908623 0x57a2fac0491621)) (q (w 0x109a0afc3470092 0x226a084c42b0212 0x27c44474629937a 0x56c07c83908c93) (w 0xe6e1cd88748cab 0x1a9e42f89cb10e1 0x168c2d284dd0ca9 0x26f437289e3156a)))) (q (q (q (w 0x84232ac519100a 0x302c63c40338066 0x217c252884a8d53 0x22742f6889e894b) (w 0x163e2c78ba28dc3 0x1b92311c62315d9 0x17bc325458b8b16 0x11bc2c5428b8516)) (q (w 0x162e122822a88df 0x213a2f7c6e11145 0x7a2370c863062e 0x154498844f047a) (w 0x11bc43081430b1e 0x309c4de85ed0d2a 0x1a9c322851919aa 0x8f62f7839b1a8a))) (q (q (w 0xf5c1cdc1a903d5 0x17be36a8d208bdb 0x1a5641683371029 0x4c00780110ead) (w 0x1c4626289da8def 0x22ba36cc0130db1 0x15c401a474794e6 0xf14357869c8e93)) (q (w 0x9bc139837e8ea3 0xd34551426f8126 0x26c0a188e684e7 0x43c18586768ea7) (w 0x194e1aa80490ca6 0x23c23a801701e9 0x7ac040827f09a6 0x41e02481070616))))) (q (q (q (q (w 0x135c619866f1909 0xb4a185c4451302 0x13ec26684d319fe 0x2394287830b092a) (w 0x79433b42d3963e 0x1fa408382d905a6 0x25cc02481930846 0xf0c1e083af073a)) (q (w 0x7e40e281b105c6 0x41e329835505ca 0x131a169c0ed0ced 0x19dc075803b08e2) (w 0x1fa408782d31232 0x82c14d8421083e 0xb941ce81c5020e 0xee1aa804905c6))) (q (q (w 0x3d40e281e30411 0x319463d806c820f 0x82c344842485a7 0xb66040807d0536) (w 0x82c212830503d5 0x24c464b430585b2 0x10b428c8547134a 0x171401d430b94ba)) (q (w 0x3641aa89730616 0xc2e0d8854f020a 0xf5a1e1c35512e5 0x107e15385c50616) (w 0xf1421686931349 0x107c18582e90712 0xd54082854f01b2 0xba62878494820b)))) (q (q (w 0xc2e632837b00d9 0x319403682a10609 0x54a182c97108a6 0x11c448c80f50536) (w 0x41c4b88305092e 0x12406280cd0206 0x41e01d810506aa 0x35c0e484d100d9)) (q (w 0x3b4024807f1622 0x41c0c9843b019a 0x30120a9c10506aa 0x64c5f781530032) (w 0x414024810700fe 0x7141e28c8a820f 0x2a7 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372529668),(4,129758010237125),(5,10403119255),(6,1121528812863496361),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,7121298996997744017558),(15,145140366901257),(17,16644907227),(19,30789882634260),(20,3136320327037581959197),(21,4611938249145994944537),(22,6693457639697236299200673411006531),(23,106663500726279),(24,12080971835),(25,193134968324319696343904960528),(26,16711901396),(27,7),(28,106663500726409),(29,70125113998060368600178836),(30,106663836401810),(31,109414427410578),(32,8892389092256921264297),(33,145138219417609),(34,11953868503918762827842),(35,7121258459103539544200),(37,11275534473),(38,13423018121),(39,13423149193),(40,25692219556204164505796614),(41,1486240109874995269),(42,7584186415),(47,15089778950057228369924),(48,1941693),(49,130306356609221),(50,369325957850538004),(54,13691617436),(56,14942214005766452543494),(57,1785966),(58,14351918195407746891782),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,30789480030244),(66,65288783480752204265234568),(67,954852741670437013),(68,1248973776296091386660318682958286283830509572),(69,105565599293503),(70,138550679838774),(71,72544109439018734414512264),(72,1153060609002537121),(73,864788446912544936),(74,77380144857964063674138800),(78,5598153049621885599418744475713560),(79,1270046982970499095),(81,10256813081834014621720),(85,16108044399),(88,12215214247),(90,113261375897696),(91,128108004597946),(92,954873084648341562),(95,46734747541533),(96,10182836931263069331474),(97,10182981046451145187346),(106,954848893111279762),(107,70124486759215669169111176),(109,175801389479963286017694367748),(113,193138595692191461224688517124),(114,50033483923482),(115,1053941277240696884),(116,633898146602654634422681567400),(119,1153054011328929968),(120,7382507551),(121,1080992564704444481),(122,100066162565266),(125,116560447037494),(127,13422551112),(130,65591642174505509195030679),(131,70125113998060368600178839),(132,77378373754336014173937813),(134,977384485380456601),(139,75263491403740715653734536),(141,6107414559),(142,9187564043775398912153),(144,544964694721716244),(147,8080547696631610581147),(150,66524413354025),(153,103366643802266),(156,1237820680773418651890663344286078020924604422),(159,128657088299092),(162,105563922088091),(164,1071985916682657962),(166,77378373745326615895974037),(167,101167217778845),(169,626461740068100451349329838226),(175,72846340826355751168843929),(176,954863183070920769),(180,842274297536159913),(188,119988322814695694584037380),(191,76171181937660514345533548),(194,53332622434329),(195,16118471665027722502496899308154044420),(200,10625612834976808796184),(203,88521290514584),(204,65289078637676677500706952),(207,16108044385),(215,16913350780),(217,5704687645),(218,8670956115125022974135),(220,3136315825087020687397),(221,45084205047847),(224,1541591888941272553707278082113540),(225,1085496717511090332),(229,94569275629730),(230,1724193003750057850334886584434692),(231,98967590576290),(233,35737819226147),(234,8389304349),(235,385065),(237,38551689119995180340465144009166495897),(238,5704671252),(239,10846928735012546469922),(240,58337459986447837324140680),(243,95668787273890),(244,579387977797812130688010534940),(245,100067236438178),(248,131952670392360),(249,103366643761262),(251,79791760677940109869613080),(253,77380587593325483887386807),(255,64080005230593712703373458),(256,76170997605355808047456415),(257,6862999526923884249145),(263,94015627034731),(264,1582161660512826952449269436645382),(267,737844302235972945069583220773),(269,8633923006041897058458),(270,71335294196275858717909156),(271,927841590474686529),(272,131951596904472),(276,954873078474244178),(279,900819987542482998),(281,9334926305739763105938),(285,53331481862169),(286,9298240005717271986358),(287,51681945968671),(295,7822347338738929221726),(298,119857573224594),(299,16108085407),(300,16107839694),(301,2292184661340426026979419341504516),(302,7583703087),(304,7822266265150013268120),(306,1024045),(310,1135039061318549662),(311,7084396503850630348968),(312,138554572472344),(313,1121513418157105309),(321,1085498367852109997),(322,954869236425367636),(323,9482765964655509110838),(325,508967238213574701),(327,11215908654132681343016),(328,864793395116884020),(329,8389140509),(330,11216124835161333661736),(331,18777576745707118902876867940776460292),(332,1085497818096558293),(334,1135012671428460607),(335,864793389546553399),(337,72846340749793457857699976),(340,114912791199944),(341,594281343638898662748470952072),(351,116558635663509),(356,37386952531989),(359,954868682508107829),(361,61662338072320388378099860),(364,574462515836017383675710931080),(367,130305551278274),(372,70125335413043445706031240),(374,7382442039),(377,309518561460681313732222042116),(380,252231819259617302),(382,7822257256850374459476),(383,138554572243055),(385,864793395250847802),(387,824258248618221716),(389,505137873709823067874733064348),(392,1116998272919437369),(396,292768064398008357),(397,35737819324441),(405,3959881783),(408,819747501359243321),(431,614082641869839596455638401188),(432,846779545558491290),(433,819754098429468729),(435,105015575634082),(436,1117005968963780728),(439,53332622712861),(440,409619),(441,64079857656638373778096274),(442,131954281144384),(443,102266661765171),(444,1121499123700572329),(446,972894630654976147),(455,6308765743),(456,193137990638882247014594314246),(457,1071985918628692124),(458,9298239979326844829757),(459,37782510954678263807524868),(461,100067236438181),(462,918840439003750548),(467,106115221594269),(469,53332421304345),(473,112163139592379),(475,7527113854721228750996),(479,105565600006254),(481,9334921795542260588692),(483,1135043461243666541),(485,1153060609002479789),(488,76171108344352201986490524),(491,70125113998057619821199513),(498,6510043167),(509,83419017873729301931819029),(510,58337681405927365620785305),(511,105565600006238),(512,102266796671058),(518,102266662355040),(519,55617229322867031479206024),(522,7969853728537095381128),(523,12482756666),(532,794655),(534,16913399904),(539,1071985918628978861),(541,65289410679062857581273236),(542,9187325324954648723604),(543,60453080139243292447654036),(544,846777347407716521),(547,1785918),(549,8892402629446632906939),(552,1076469725167837367),(557,112163609419970),(558,109964384469141),(559,116561924366530),(560,53332622811205),(562,9187325324954648723613),(563,7527118359970660556956),(567,6510256207),(569,13826064583),(570,13826056386),(573,252231819058208793),(574,824258248953856148),(575,7822239241351279034422),(577,1053947873505157184),(580,16108044382),(583,954865387798429759),(594,100067638509653),(595,932357836096700611),(599,932356736383549611),(600,1139516820879220884),(604,5503410229),(606,855786745685713044),(608,65289410719595254227607702),(611,8560212598639050645640),(612,13624737989),(614,1071985916615409820),(617,9445818464106941358256),(623,62129655504975),(624,34088551882777),(625,7181099049),(628,6308831299),(630,14027415752),(631,8560262141533687939208),(632,138554572701748),(633,1080969470866358308),(634,113812272791734),(636,129205166956638),(638,901187),(639,58639912838315773086810176),(643,846777897162809395),(644,136905305358448),(646,12396716465226540220488),(650,14228693186),(651,1121502422638174372),(654,136901680382006),(655,9150395774467387613225),(660,128657088438356),(662,14352066847730554765318),(667,131957436014766),(671,6510305350),(672,373837805493084198),(682,102266796671027),(684,53332421337143),(690,138554572243038),(692,7121285486198660472982),(702,16913219796),(704,1062978717293699247),(709,1053937981793280162),(711,53331817324575),(716,745551),(723,8670956115125022974046),(730,884741),(741,128656283131976),(742,128657088397334),(743,53332622417945),(745,490951189564448850),(746,1153060604975882388),(747,70125667467950320340467906),(758,4706016738280366465204162974245017),(759,9187433415194600308882),(762,70125667467950320340246681),(763,1062978718233223341),(764,16107700288),(768,1058450378654703789),(769,5704851492),(776,981888085410529426),(777,106663836426386),(780,77380587588830130597200053),(781,1062978718233215141),(783,9150449850652828827709),(785,62129588273231),(787,846777897163366547),(788,14227865620),(791,7181033513),(793,7583735853),(798,7010587002960048496790),(799,7181082669),(804,109957605998677),(806,65289078637663483025604744),(810,4612122919273994125358),(812,1135009372893577279),(815,8389402689),(816,131954281259072),(831,106115020071065),(833,118781131124149026633678852),(836,113262516822174),(842,7084306412612870471737),(845,77380587593332631518388400),(851,102266795982933),(852,72544109421002686637588616),(859,828761845627789394),(862,1139547610761666747),(863,14351864145614343290884),(864,14499438098204019703812),(865,14499483139698522718212),(866,14647012050793696116740),(867,14794631044877875544068),(868,15089787958356128956422),(870,1157562006049824932),(871,3252489),(872,3350793),(873,14315015698961427202052),(874,12148048029),(875,14610163604140780027908),(876,1080977171944816752),(877,14942204997467551956996),(878,119988027662287466500734994),(879,105565330866270),(880,8855256909476933795897),(881,14610172612439680614406),(882,6308929606),(883,3219733),(884,72844901930781155104465056),(886,3219755),(887,3252501),(889,3219787),(890,3252503),(891,1053955574180593770),(892,14351828114618972332050),(893,3219739),(896,136905304703030),(897,927851486079336520),(898,1121528811856863385),(899,3318049),(900,138554572750906),(901,1071985918628880557),(902,3252519),(904,7315562573),(909,3318091),(910,106663500726277),(914,2515206977083842388215272709423108),(915,8670956115125022998715),(916,1582186424452580546205703156662278),(918,106663500726289),(919,10805821592),(920,101553901355202207751438408),(921,53332018651161),(923,139104127639708),(924,981897980142665818),(925,981891382267494490),(930,873800593164091450),(931,15704399978),(932,16980582619),(934,1058458075168858268),(936,1139547610761666741),(937,12629004750034642023317240070635831300),(941,901211),(942,12080996517),(943,1010192925558911245485257326624),(945,1139516821147672730),(947,16980336812),(949,139104395944129),(951,1085497268340744399),(953,5704925251),(955,139101912703165),(957,139104395894977),(959,745534),(961,139104396091548),(963,85232627959588627222331413),(965,1153060609002741948),(967,132507057873052),(969,16980287660),(971,9335137974922652352688),(973,1135013769598091388),(974,831929559901816485899783110678),(976,873798394140835894),(979,954869784503271508),(984,130857655943341),(986,1058466322244468931),(988,794703),(990,828761848514101396),(994,1085498367852232860),(996,76171182144862936817508547),(998,138554572800064),(1004,927837191354384408),(1008,927840490963058740),(1010,927841590474686518),(1012,1153058407294771353),(1016,507935),(1018,265743167897444377),(1019,8389091357),(1020,53332622811209),(1022,45084205047831),(1024,450591),(1026,68725987065885),(1029,2271830445472209030954462866440196),(1123,918840439003775129),(1124,972894630655205529),(1125,828761848581218452),(1126,972894630655205523),(1127,65288746528717261354745992),(1128,9298158932676165722259),(1129,14462598659850004201478),(1130,30790016974879),(1131,21460130551753330342887428),(1132,193138595433860469253046665220),(1133,68727060570165),(1134,7382458423),(1135,869299194237984922),(1136,8892402629444485013660),(1138,113261375971486),(1141,1062978719374139562),(1144,1153060608600088769),(1146,1958079),(1148,23576488700422420093337604),(1149,51681744576537),(1150,62129789820970),(1151,6107602994),(1154,9187564034978299257016),(1155,1153060608599883932),(1156,1153060608667033781),(1157,6107602949),(1158,671823),(1159,98959805005829),(1160,102258339913733),(1161,5),(1162,7382622281),(1163,925758),(1164,113261375897751),(1165,75264524646595421894131848),(1166,77380144655277889508679840),(1167,6510305342),(1169,8389140539),(1170,696325),(1171,1139515171880214682),(1172,77380587377136758183862432),(1173,925775),(1175,794686),(1177,6510256150),(1178,647230),(1179,1004408282839171246),(1180,139101912670389),(1181,663631),(1184,6308831254),(1185,925734),(1186,1736709),(1188,925766),(1191,770127),(1192,1024113),(1194,6510305306),(1195,1564769),(1196,869297544769216676),(1197,8389533756),(1198,901193),(1199,851281496790900884),(1200,6308765751),(1201,6510092343),(1202,7382507575),(1203,128651249950725),(1204,6510043191),(1205,1957982),(1206,72241877839983394625495176),(1207,76473450290568017609162921),(1209,1139516820946329748),(1210,2693476858882863341588),(1212,76473450484245892672528553),(1213,131957099831405),(1217,7248453705),(1218,436899197338386438),(1219,8389140533),(1220,1024107),(1221,6308905033),(1223,46734747541529),(1227,544971292999589924),(1228,5503410211),(1230,131954281005115),(1232,99740438883837766401540138),(1234,1135023662652203030),(1236,292764765796057126),(1237,5503410231),(1238,1139539913039397051),(1239,7248453709),(1242,4698071081),(1243,77378373745326066475860128),(1244,876582),(1245,53332622680093),(1246,696340),(1247,901217),(1248,7584178273),(1249,876614),(1250,53332421386299),(1251,7584178270),(1252,696370),(1255,876638),(1256,876641),(1257,1564766),(1259,7584178212),(1260,6510305360),(1261,696388),(1262,5704925257),(1264,51682549882905),(1265,6308929558),(1266,53332622712857),(1267,77378373745326615895974041),(1268,139104327958578),(1269,4563836969),(1270,1548413),(1272,6308929609),(1273,5503377461),(1275,7584096347),(1277,62128917299273),(1278,7382425641),(1280,925790),(1282,130857655181387),(1283,1564782),(1284,7248191529),(1285,7969952737353038970921),(1286,846777897163399321),(1287,959370086870974611),(1288,85218460131410),(1289,8389091381),(1290,1941629),(1292,10805797016),(1293,9445818447610508189807),(1294,51683153862681),(1295,10134208582),(1297,846777897163530409),(1300,6510305302),(1301,6308716599),(1302,1080966172667265079),(1303,136901614280841),(1304,1957961),(1305,7382507579),(1306,6107603017),(1307,1957950),(1309,745522),(1310,6107357237),(1311,5704851476),(1312,925769),(1313,1368134),(1314,119860995194963),(1316,7822257256849300242490),(1317,7969898772228406386757),(1320,16107864148),(1323,1058450378654703779),(1324,7382769755),(1325,8670825501939333439642),(1326,138554572963924),(1328,954846689523851287),(1329,1153060609002922172),(1331,60755311598650549368701076),(1332,7584178249),(1333,1067459227311104173),(1334,1080992565913108574),(1335,30240126844953),(1337,925793),(1340,745542),(1342,28412339489775434634149892),(1343,62129789411383),(1344,8389042205),(1345,112162938249370),(1346,7584096329),(1347,6510010399),(1348,499930348655099951),(1349,112162871140533),(1350,1135039060513144978),(1351,7584178238),(1353,14227767358),(1355,105565330595899),(1357,1116994974384062558),(1359,1053942376752324662),(1360,128655746875486),(1361,959372835851509917),(1362,927837192025522216),(1363,752701396169895883961522225160),(1364,1062978718233108643),(1365,8560293671679284551816),(1366,1785951),(1367,819754099503210553),(1368,864790095776915513),(1369,6107390005),(1371,46734143561769),(1372,62129789821002),(1373,981901273509650516),(1376,6510092347),(1377,5704925261),(1378,1582216135013560243774555336785924),(1379,385062),(1383,7181017129),(1384,1076465876877099166),(1385,9445818463005819003055),(1387,193138594917351635189179219972),(1389,6308716575),(1390,6308765755),(1391,7583785007),(1392,2515296122368746694291070814126084),(1393,1139515171880214698),(1394,77380144857966264442167465),(1396,14351949740946371952644),(1397,50033483751449),(1399,16107036768),(1400,64080005239605309669081234),(1401,382838407678042141),(1403,1071986469458256035),(1404,60480320806954),(1406,1080992566315180096),(1408,136902083084342),(1409,79),(1410,62129588052009),(1411,876606),(1412,5704687635),(1413,115708965801159593283899495581450191814660),(1414,14124629597067598885097520321049706500),(1416,8560262142083779338376),(1417,11476992165),(1418,51683154108442),(1419,46734747705364),(1420,745494),(1421,382836758209249316),(1423,102266125508775),(1425,14499523693536048365572),(1426,131957099716704),(1427,15704383584),(1429,131953475838004),(1430,14462675234789779685392),(1431,8388976681),(1432,869297544567750809),(1435,8670956115124821655739),(1436,53331616145440),(1437,1967581912344453783094773048983556),(1439,131955623321684),(1440,7969822188495894118536),(1443,8389042221),(1444,8389091373),(1446,5503361059),(1447,14462598669197799194630),(1449,794641),(1450,8744810636617775857818),(1451,1342104577746755623),(1452,104466155413658),(1453,103366643761309),(1454,490928097672495149),(1455,382851052867067929),(1456,15905497161),(1457,75264524574546076341141640),(1458,959370087072440473),(1460,8389140525),(1462,51682751209497),(1463,1724175665335251888982071854546948),(1464,507951),(1465,532527),(1466,1139543212849717450),(1467,65289078637662383513960584),(1468,6107439159),(1469,5503180825),(1470,7583752239),(1471,5503377443),(1472,53331682893849),(1474,562985691307679776),(1475,131954281726046),(1477,1058450378587496602),(1478,292764765661839405),(1479,869295345141883030),(1480,7584096335),(1482,382841706615603229),(1484,8670956115124821647541),(1485,6107602964),(1487,1139516821349032106),(1488,1541621604640814286542195166150660),(1491,1024077),(1492,3578961118364051087389),(1494,139102516650171),(1496,104466222637083),(1497,6936817996528263774271),(1498,846779540793155666),(1500,1139513522209980564),(1502,101553901355202757373001760),(1503,51682549948447),(1504,6308904991),(1506,1080969476504428716),(1507,270367),(1509,5704826902),(1510,745545),(1512,50512935650458584662560384324313751572),(1513,53332421386295),(1515,117269973957713831009583108),(1516,101167217483883),(1517,6308765727),(1518,6510092319),(1519,11216124833512066236456),(1520,59929893904416),(1521,696397),(1523,959372836119945369),(1524,7121289990348714803297),(1525,47),(1526,7248076835),(1530,959366237774971033),(1531,918840439406518426),(1532,927847088032825408),(1533,11274772533),(1534,3959857193),(1535,131405465313438),(1536,72845197051658138817970329),(1539,1135020367473262716),(1542,138552693891228),(1543,11544002637),(1545,16913399932),(1546,138554170212476),(1547,10404224894390134603803),(1552,9187451432341821792308),(1553,128654940954676),(1559,860289794953273506),(1560,138552693194835),(1561,8707921659766498492578),(1564,1139541563380416668),(1565,563003285439946758),(1568,1135012671898730661),(1569,131953879072862),(1570,100066833203239),(1573,103915929772194),(1574,14698586284),(1575,30789882757165),(1576,210474894767211445208911839236),(1577,2210970833029067331860461986643972),(1578,139101912670395),(1579,65893504672012992762839186),(1580,1153060609002741941),(1581,846777897163497635),(1582,1139547610694721729),(1583,139102516650165),(1584,1153060608667197621),(1585,1139539911093215405),(1586,112163139592373),(1587,77380439852725414145786025),(1589,810731503931039785),(1592,869298094726373530),(1599,8892402629446632571036),(1601,20771398409923192490702219710784651268),(1604,7822239241349198676025),(1607,1080962877890625644),(1608,16643981407),(1609,131954818023495),(1610,131957099724838),(1611,16107044959),(1612,16912449631),(1613,7181418558),(1614,7379517383580169338937),(1620,136355146301551),(1623,873798943896707223),(1624,900819987341131830),(1626,20771155063102444179231957740838502404),(1628,869298094457921700),(1629,918840439138066596),(1634,64382827035356422594650261),(1635,131953878605882),(1638,4899397673),(1639,129758144225455),(1640,1966142),(1642,138554573144173),(1645,76473450493255290950525104),(1648,138554169589871),(1651,756688308402659385),(1654,918840439003709588),(1658,62129789599789),(1660,918837140468826260),(1664,869298094726373546),(1665,8633760831919855648823),(1667,846777347407683748),(1668,17),(1669,12483027002),(1670,58640023550306512717234322),(1673,1080966177231274096),(1675,12885680192),(1677,193139804765517460703086247940),(1678,131954281005120),(1682,7583752233),(1683,1135039059707887740),(1684,193141617342540602708081033220),(1685,1053947874310463552),(1686,959372836052836505),(1691,128655746842718),(1692,4563836963),(1694,954862088324022309),(1695,684599926227353655),(1696,1053944575775580218),(1697,8634031099580316450922),(1699,7527140881267734954138),(1700,101553901355193411524165664),(1701,1135012669415194718),(1705,14315177848892333588552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2460678 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x124a182ca291131 0xc121bdc45309a2 0x26f4142889b016e 0x64c0be843b015e) (w 0x41c08280d906aa 0x297455689e2816f 0x276c52585aa883f 0xc142168bcb08c6)) (q (w 0x40c4b98305885a 0x12405b80850306 0x171408280d906aa 0x2de08385c70046) (w 0x34429d84d50739 0x2de08280b70843 0xc12210c1050841 0x12421d84b10306))) (q (q (w 0x171408280d906aa 0x108408385c70046 0x36420f4105816e 0x41c2e380230b8a) (w 0xc24212441f8842 0x107c1e28af103fa 0x108408280cd0206 0x41c1aa80b701d6)) (q (w 0x3ae0ca843a816f 0x15fa081c355019a 0x7fc036410589b2 0x54c11983c506f6) (w 0x44c06280d10206 0x41e0248355016e 0xf1408486af0ced 0x11c40098b8f0536)))) (q (q (q (w 0x40c0a982330326 0xd5408980c501a2 0x42605b84c10092 0xfbc556890714d9) (w 0x2e3c1e28109083a 0x13040c984710026 0x34408181530466 0x1241aa8113018a)) (q (w 0x72406b4109816e 0x7fe01a87670046 0x424600827d12dd 0x4c14d8b8f03fe) (w 0x13040c9810708e2 0x40c0a98233078a 0x2dc08980c501a2 0x42083c04906aa))) (q (q (w 0x22a2084c1c503c2 0x150c29f41e192a2 0x10b42d289bd1132 0x9f62e281ff860a) (w 0x12640d484710079 0xa9c288820b07ae 0x9f40ff83550092 0x44c06280d1015e)) (q (w 0x13040c1804906aa 0x1b2182c107016e 0xf40e48471098e 0x40c10583d70352) (w 0x34401a8023018a 0x2dc02483550226 0x143c26a849a8613 0x8c18482a100da))))) (q (q (q (q (w 0x3440818305006a 0x1241aa80b70226 0x8c6068b10860b 0x144c0ff4309806a) (w 0x2c4406b81c900da 0x4c5c78183015e 0x64c084803f0612 0x40c0688107060a)) (q (w 0x1241aa8113018a 0xc2413e80b70982 0x60c06880af0206 0x44c2608305020e) (w 0x7fe05b804906aa 0x23c26782a300d9 0x9f4184cb11092e 0xd4011830884fb))) (q (q (w 0x41c18281ff04fa 0x130405780d10306 0xd5402481130206 0x114c01e4103816e) (w 0xa9c2898c01092a 0x2a3201ec3550092 0x124011803d098e 0x26f455d41078aa6)) (q (w 0xf20ffc42d0b4a 0xb4c08381ff0b8a 0x424081854f0216 0x1b2083c04906aa) (w 0xd5402482a3007a 0x40c2a781ff007b 0x9f602483550212 0x153c13e85c503fd)))) (q (q (q (w 0xb741eb427d8206 0xd54087829b05b2 0xf413680b70092 0x154c083827d0046) (w 0x1241aa81090206 0x8f426c85e2820f 0x4260ff86a911a2 0x144c33484d70929)) (q (w 0x1a245ff82770212 0x42600785a10416 0x7fe2e2802303fd 0xb4c14d8b8f0212) (w 0x12408380c5001e 0x153c2a980b706aa 0x17b410541078206 0x2972084c3550092))) (q (q (w 0x9b6153823d937a 0xb7413ec3f507f9 0x7fc13683d70212 0x1f4081854f0aa6) (w 0x1241aa8193021e 0x65453342a3816e 0xc1605b8355019a 0x153c2a981ff0075)) (q (w 0x1ad44db43098206 0xf5c0d482dd007a 0x7fc136820b0212 0x153c2a983550092) (w 0xc1415181070102 0x40c184810b018a 0x7e413e81ea820f 0xa9c5218c0083d7)))))) (q (q (q (q (q (w 0x41c23181ff847a 0x41e081854f06aa 0x40c2a7835503fd 0x9b64de88a283ff) (w 0xf41eb80190c25 0xd5415385c51802 0x7fc231823d060a 0x43c06281030a9e)) (q (w 0x1241aa81070306 0x11c4174403d816e 0x1692083c4530026 0x1714011842d155a) (w 0x2bc53381830076 0x154c05b8355007a 0x13442bf403b8206 0x17143b5878312f2))) (q (q (w 0xf618281030a9e 0x184c16c81eb020d 0xf1408180c50216 0xd54024820b0076) (w 0xf5c0e4806d038a 0xec1aa8973060a 0x7fe1fa830c83d7 0x41c08681f90cee)) (q (w 0xf0c06281530466 0x7ac150829b00da 0x154c05b83550092 0xf1418281030a9e) (w 0x129c00941078076 0x2bc40fe842507ea 0x10144de828483d7 0x4340fe8425015e)))) (q (q (q (w 0x43608583c506aa 0x1cdc11ec4ab0bbd 0x7f421283f114da 0x8c556807f0c82) (w 0xd540f5810d05c2 0x54c119810b078a 0x30e4536410d818a 0xa0413c83ef155a)) (q (w 0x43414d8b8f084a 0x8c1e283550216 0xd9a086c35512e6 0x11c0a9830b1a0e) (w 0x1b4062810b0392 0x1234242810d05a6 0xec1e2803d020e 0x154c05b83550092))) (q (q (w 0xee18281030a9e 0x82c10482a1039d 0x11e0be85a0807b 0x23fa05bc06118c1) (w 0x7bc0e04107855a 0x16c43258bed046e 0x4362fe8bd68217 0x27ea0a9c55106f9)) (q (w 0x162442e417d8b12 0x4f462941c190be 0x4f63478693097e 0x21fa0e7c5191489) (w 0x225a0f5c85d07b6 0x17c445341ef889a 0x2a7c43341fd915a 0x9f654b8302846f))))) (q (q (q (q (w 0x2b4214dc3d506fe 0xa8e1c2837f02ee 0xd82169c5191135 0x1a743c186d50296) (w 0x258216cc6ad0776 0x29c1b942dd9932 0xb7443340a78f7a 0xe5c09e42dd9112)) (q (w 0x128a09ec55d0abe 0x39458a82e989ca 0x19ca001c0030132 0xb1c33940e58136) (w 0x1b1c37880e50182 0x14bc1208143098a 0x39628d86930d1e 0x832163c0bb0a61))) (q (q (w 0x198c60083038736 0x66403f807d1622 0x154402487e906b6 0x1a4c3dc8c828333) (w 0x2a1c1f388050d1e 0x1cb438e802f0d4a 0xc1600780110026 0x44007895709fd)) (q (w 0x4a454143098026 0x88c1c983d500d2 0x298a185c3d50292 0x88c61c43618d62) (w 0x28142ae437b80ce 0x27c2af437d8d1e 0x234c37d8b190a42 0xbc3dc85a502ba)))) (q (q (q (w 0x3c00880130e5a 0x296448f826b0b12 0x27e1b280b50e72 0x57633a8ccd0fc9) (w 0x153424b844513d5 0xe40ae87030b82 0x44009800f007e 0x2bac3ec403f954a)) (q (w 0x4c00787a70e0a 0xfc01a87390022 0xe4c2ca824e8727 0xfe01f80350e72) (w 0x2a92127c5c31235 0x3c01c824f02ba 0x57647280130022 0x1a2c382854d06e5))) (q (q (w 0xfc3f0834d0d66 0x440078039049e 0x1c0a01fc8e50026 0x1c0a01fc03f02ba) (w 0x1f9401f85c1199a 0xe41278aa50cea 0x23940098011001e 0x2fe433a821e807f)) (q (w 0x1654500403f807e 0x6c01a873902bb 0x440078013007e 0x1cec2b88a8c843f) (w 0xfc00d821f02ba 0xfe008800f0026 0x87e3dc83910b49 0x43a1b9c5891502))))))) (q (q (q (q (q (q (w 0xe0412a8135028e 0xd541b9879b076a 0x28ac3a283ab0fb2 0x34343f282ad11aa) (w 0x247c35083d504d6 0xbc48c855b0b12 0x4c008800f0072 0xf2087c0b5080e)) (q (w 0xfc01c88e50046 0xd543f0810f0e76 0x44009800f0fb2 0x3c4ab8d0c84ab) (w 0xdce05a80130022 0xb441d28ba70da5 0x81c54080750362 0x1dac0118c070c6a))) (q (q (w 0x239431286d9054e 0x1cb401c871d005e 0x44087873b08f6 0xab45448013001e) (w 0xe601f83730fca 0x95401c89bf0169 0xdcc3d040398fc2 0x3c3f08039062e)) (q (w 0xfc1b480130022 0xdcc18287e48073 0xe405a8233180e 0x16340098011001e) (w 0x27943ec4039816a 0x1e841ea830d068e 0x246447289610d4a 0x16340098011001e)))) (q (q (q (w 0xe605a803917f2 0x43e4e7853d1385 0x167c581853d1a35 0x44007872d0e3a) (w 0x81e01c8aa50026 0x1cec3a2856f0369 0x13fc3f0852117fa 0x101c0098011001e)) (q (w 0xe4552810f0dee 0x81c352867707aa 0x43e2928523007e 0x15140dac58d0169) (w 0x1f82103c10f08da 0x3c00887451426 0xc2405a42558026 0x1e8412a8407060b))) (q (q (w 0xc26009800f0022 0x1b1456b8ac70dc5 0x2dec33982b10566 0x15a427f87d90fc2) (w 0x81c581830907da 0xbc48c88e50f42 0x44007872d0e3a 0xe455284070026)) (q (w 0x139c2df4207821e 0x19ca184c94f0c6a 0x11b42de410f821e 0x81c01c8aa503b2) (w 0xfa406e82fa86e7 0x1f641b986c50dc6 0x1f843a286371a5a 0xad415c82b713fa))))) (q (q (q (q (w 0x764184810f055a 0x1c7401782070642 0x4c008800f0e5a 0xfc1b48039154a) (w 0xe40eb8aa481bb 0x1cac2ce8070821f 0x3c396802f07d6 0xd9420380130022)) (q (w 0x43c4fe802f82d6 0x43e01c8aa50d3e 0x1e9c4f182f11391 0x44009800f01ba) (w 0x36c3724207821e 0x4844f1851900ca 0x1f843ec8c6b017a 0x81c3d084ff0ad2))) (q (q (w 0xf5408786a10c6e 0x1cb438e891911ca 0xda401c8aa5080e 0x3c06e87a7007e) (w 0x2d2032c0110026 0x19603280db925e 0x95409683050f41 0x4400780650e8a)) (q (w 0x2a9401f83690026 0x1f82032c4070072 0x1943cd823317f6 0xe400780130022) (w 0x1a840178b0681bb 0x1bdc271862d0c5e 0x3743a28039154a 0xbe009800f0022)))) (q (q (q (w 0x18941858a590e71 0x2d41b0801b0c82 0x1e6c06e8745076a 0x44009800f00ca) (w 0xd8436c4039805e 0x1d141da8039122e 0x3c032879b01ba 0xbe01780110026)) (q (w 0x2a0a01cc4610a5d 0x52463f8069024e 0x187431286d90506 0xf643a2862d0dee) (w 0x36c1ea802f17f2 0x27c009800f0022 0xbc5fc83d90e8a 0x4c007801101b6))) (q (q (w 0x1c92007c1b50d42 0xb5416881430482 0x205c4f088588023 0x1a14343849a8027) (w 0x111405782e3145e 0x168c280852f0a62 0x162428d89fb10f6 0xbe01a887d10fe)) (q (w 0x162435786ad1a39 0xba032c6af1102 0x220435688850ae2 0x2b8a017c3bb0d5e) (w 0x19443f409f98ae 0x2262017c6af005e 0xeec04f4065937a 0x1e403b803e813f)))))) (q (q (q (q (q (w 0x100c1c0403f80f6 0x177a05ac1350266 0x8ac39b84ab12d6 0x19d455680b500fa) (w 0xfc122806d0d5e 0xd4066809f0356 0xb8c06282e116ca 0x1a7201fc3bb06a6)) (q (w 0x914036803f09b2 0xd406680c5013e 0xd4c5b282e105c6 0x6ac21e403f8776) (w 0x1e4c03685ef02aa 0x1a7426c86110492 0x19c23240b58776 0x2d5405485d481b7))) (q (q (w 0x5406d890700da 0x3761dd869d09b2 0x2d606e87490169 0x91406d80d50879) (w 0x1b3206ac5ef0356 0x184406a8793048a 0x2d401f83bb0e92 0x1ccc3bf881a81ab)) (q (w 0x3743bf885c81bb 0x216c5308b1881bb 0x218206ec0dd1132 0x43e40f88a7143a) (w 0x22a44108a1d10c5 0x178c079810f1382 0x4ac2018081096e 0x94c12283b70546)))) (q (q (q (w 0x10f41a8834100d6 0x540658a0f05c6 0x278442f40f3802e 0x19d40e780dd103a) (w 0x10f206ecaad01e6 0xeec49380a9097a 0x372079c0d5002a 0xeec01780f307aa)) (q (w 0x35435686af007e 0x15fa017c0b50e92 0xeec10d806700d6 0x19e0408402807f) (w 0x224c41087e91071 0x1a8413586a4816b 0x2c8c219853281ab 0x2ab41ff40dd8d82))) (q (q (w 0x134181820a81e7 0x43e2e185510cea 0x1e603d8079001d 0xd245518c6508cd) (w 0x4860708b1880f7 0x22a203bc07700f1 0x3a03cc8a713ae 0x30bc13c812787e2)) (q (w 0x6d61f8837e825b 0x72a103c589111d 0x233403b421b84a6 0xf8c351423388b6) (w 0x89c1c242498c6e 0x9e60a7819684ab 0x1b2151c3b30701 0xae61c08a6b0296))))) (q (q (q (q (w 0x111a16ac5730069 0x13641da8c6707aa 0xd42be86af0d7a 0xc0e01a8aac85e3) (w 0xc16424898f1035 0x217441f8aeb1021 0xc2e4f088188613 0x216c18587e90451)) (q (w 0xd418181cf0cea 0xc2e4f8888c8453 0x21ea117c22f17a6 0x1fa4117c22f13e2) (w 0xd417883030cea 0x73c4f943218452 0x1ccc4074341806a 0xd42be802f0682))) (q (q (w 0xbc33a83210612 0xc2611480350afa 0x217c69f87e90c91 0x19d40e782290612) (w 0x1b7a114c0350606 0x2de442d4303955a 0x2c42184c87d1132 0x5141c0425984b2)) (q (w 0x1fc0408403010a 0x171c024855304b2 0x5dc201408586b6 0x8ba0a2c38506fe) (w 0xc241818085155a 0x8a434c86ad05e2 0x21633a80350afa 0x203c42589e51085)))) (q (q (q (w 0x263c312882082ef 0x2062117c3050eb6 0x8bc43e889b13ca 0x2ab40e7808502ee) (w 0x8a435682f1005e 0x42a042c0350afa 0x2e2a085c6330bfe 0x13dc2f2417787ee)) (q (w 0x1fc03342298bc2 0x18e431d800e80cf 0xbc61a683a6845f 0x1da181c3531419) (w 0x16244e340c98192 0x33419f82e2860b 0x196c0a682e28613 0x2d020a6c3c50f06))) (q (q (w 0xbc448340cd819a 0x1a72178c6af078a 0x6942de4105820a 0x16340f843218ce6) (w 0x1ac40fd41f1906a 0x136403082b883f7 0x1c9c4c488368573 0xfb40f881fb107a)) (q (w 0x2ac455780311056 0x15bc61d88308683 0x20f441a87a50682 0x20ac55781f103f6) (w 0x7c655888270062 0x2c620fdc5f1106d 0x79c1a0c30d01b2 0x9dc1a0435b9066)))))))) (q (q (q (q (q (q (q (w 0x7c4187835a84ef 0xd6e5588aaf07da 0x9dc1ad81ad0681 0x2ac41f681f11066) (w 0xe0a0d6c30f155e 0x1a4c2af83890232 0x14840d68b9f107a 0x2ac455783ed0b0e)) (q (w 0x6b60f88833106a 0x6b60d680311055 0x1c6c038859b00a5 0x14e27282150e26) (w 0xe140548147013d 0x216a054c3bb1772 0x1aaa0f8c86d1356 0x9f43a48277955a))) (q (q (w 0x1ab4333861d0cea 0xd6e0e786728683 0x1ddc62a824d0681 0x1ab434e815700da) (w 0x3a404283ce849b 0x10fc2ab40e982ae 0xda633a84008683 0x1ab40e780e90d7a)) (q (w 0x18742ba827681d3 0x19d43a8802f04fa 0x15e4268866501d2 0x1a74126806b0aea) (w 0x2a0c20040e98d5a 0xd7408880f502f6 0xe1429781f08223 0x3ca0f8c42b025a)))) (q (q (q (w 0x36c0f88111010a 0x122c00b80190d16 0x18c28a84870a22 0x5440a58061088a) (w 0x18e0e7867502aa 0x340a079c35105c5 0x11fc52483e11936 0x2143f480f30223)) (q (w 0x44438283fe83e3 0x22bc5e988a68223 0x1aac31688611106 0xfc4126caad0cea) (w 0xe0409983d5001e 0x73c55686750222 0x1a0423a849684ef 0xc0c17180190096))) (q (q (w 0x14440f8827701b6 0x5540a580610d5a 0x182c55686750f06 0x185c3c98767039e) (w 0x260c009437381d2 0xbc18180f305fa 0x10ac1ea8c9a8027 0xbe33a835d1a86)) (q (w 0x2a0c17ec27d0499 0xbc1ac835d80ce 0xd72017caad0cea 0xbe33a802f085e) (w 0x936215829b0499 0xbc04284f5045a 0xdcc15480810026 0x18542f486ad00c6))))) (q (q (q (q (w 0x5540a8814b00c2 0x182c55686750f06 0x185c3c98767039e 0xf8405c406381d2) (w 0x2140f886ab1962 0x2e60e78aad0d5a 0x190c140827b0499 0x1242017c675005e)) (q (w 0x10bc00c868108be 0xe041c280670456 0x9dc088808109f6 0x18430a80b9005e) (w 0x1e0c0aa81510296 0x73c3058aad0cea 0x3a430b87930ece 0x1ab4031866d0c3a))) (q (q (w 0x1a0422f8b62805f 0x3cc00980190096 0xbc06d830305c6 0x19d455681cf00c6) (w 0x1d9c03086150bd2 0x1e0c0aa86170f26 0x2db444e401981d2 0x154c64d8861103e)) (q (w 0x1a2c00a80f50682 0xf5420c83f10456 0x9bc0998381070a 0x2ab40e786730aaa) (w 0x2045888012805f 0x28bc1a686810126 0x1ab433a802f05c6 0x5440a580610bd2)))) (q (q (q (w 0x6432e878302aa 0x1d9c5568793039e 0x4e074860b0c2e 0xa9c33a808505f9) (w 0x1e4c3b3860b0026 0x4e00c80e90c2e 0x1e2a00cc0ad00ed 0x2162017c6ad175a)) (q (w 0x20fc414885b156e 0x186290885c8097 0x22344198ccd10b9 0x170c3a480638a42) (w 0x19e33a80130b82 0xd341e2814d0d39 0x1d2455689f0810b 0x2b649788a48127))) (q (q (w 0x2e643d8add10d5 0x1b0c368828903ed 0x36e19287410e86 0x113c06d850d13b1) (w 0x6f42978b0306de 0x81c05c82d9108a 0x1df40338645111e 0x21ec3f785c3105e)) (q (w 0x17043a48093111a 0x279205cc0f70026 0x2e440b888f040e 0x1704049887b111a) (w 0x10ba049c7490026 0x1ab404240918122 0x19ca042c0130126 0x2d8442240b980ce)))))) (q (q (q (q (q (w 0x2e42aa82ad0d7a 0x4c2e085c30096 0x21433a80930a56 0x2162aa80b88097) (w 0xbc42d89f3108d 0xbe0258067010a 0x222c4188ccd10b5 0x12c00985c10b86)) (q (w 0x19d401786ad18b2 0x22bc2f588b08027 0x12e0918386805f 0x1cba033c3511195) (w 0x216217842702e2 0x210a049c58d10bd 0x20404a40b987b6 0x1acc153854d021e))) (q (q (w 0x2562e18357001a 0x227a06dc0d116ed 0x3944de40e995d6 0x3ce1e682e281cb) (w 0x2eb407ac57b120d 0x5365988a2c8223 0xebc1c281b50269 0x156c0a68b130c4e)) (q (w 0x28ac66383af0cfe 0x76464a82f1117e 0x218c42781031072 0xd642a985950cea) (w 0xbc430c41038a12 0x218c51e8102829b 0xf0417141038cea 0x6d61ac8c4d01a2)))) (q (q (q (w 0x7c615683131415 0x1b141508c0f0dad 0x81e0d881b707ae 0xd9c1ca81f903b5) (w 0x66c16b803d01ae 0x1e4437786c50186 0x12442780f70f96 0xf45d386d6807b)) (q (w 0x148c2928b47040e 0x171c35788bf1502 0x19cc0f88839016a 0x1f2c3c882eb055a) (w 0x154c23b80f71006 0xd640da884f0a56 0x40c45480350ae6 0x177a01ec7010a12))) (q (q (w 0x2d626487c905be 0x1c2c00d8a1515ed 0x30e29088a9189a 0x30c06889f3109d) (w 0x187405a81530a76 0x19d44ae8863033e 0xf444985511162 0x34418340b5917e)) (q (w 0x35e02781168187 0x5c0a984d50465 0x1b2081c551002a 0x72403b845702ae) (w 0xd4c5fa8b6500ce 0x19d406b810301a2 0x1544068853b007a 0x15c451e88a880cf))))) (q (q (q (q (w 0x218c033884f016a 0x15c445f40678cea 0x28d444940b5930e 0xd4454889f007a) (w 0x59c108403d80ce 0x16f466880d511f2 0x13a42a58525129e 0x1f2c3c88c971316)) (q (w 0x224c64980f71006 0x40e06a865480cf 0x22a444f85891629 0x16920a9c7670f26) (w 0x90c2128183192e 0x2e7c08c88b102a6 0x218c1da83ed0ec6 0x54e15782ad10ea))) (q (q (w 0x15c40658245013d 0x227a04fc1550f26 0x66e057809f03ba 0x213c4b980af03b9) (w 0x18220dac89f02a6 0x1d2c2c484c50ba6 0x10c436285b10b66 0x331411888a90036)) (q (w 0x15e43c985710196 0xaec43188b1036a 0x66c43a82b5057a 0x1a3433887cb0f22) (w 0xf1417081b112e6 0x243200dc153109e 0xbfc35141538a32 0x20b418f88568337)))) (q (q (q (w 0x20fa0dac331102a 0xf441040b98172 0x22a4520888c807b 0x77602488ce83b7) (w 0x4d200ac0150269 0x4c403b4017802e 0x31606280768263 0x1da063c0c700ed)) (q (w 0x49403b412b8256 0x1de0658076824b 0x532065c0210ea5 0x1c140cc41358026) (w 0x17602e810a829b 0x2c6a085caf30271 0x164c0c241398ce2 0x18ac1ee86a2830b))) (q (q (w 0x81e1ef87f08333 0x128a108cba71a51 0x1574001811f00de 0x1d2001c51b0abe) (w 0x2d32037c4eb04be 0xda209cc1b70272 0x331c43c86af026a 0x21aa09ac3590e0a)) (q (w 0x21bc28d8135146a 0x4d44b08868826b 0x21b401a886f0b2a 0x263c09e41358a3a) (w 0x310c0098879100a 0x146c3ba87e70f5e 0x21c42c483ff080e 0x4d4436881305d6))))))) (q (q (q (q (q (q (w 0x4d628e803510de 0x4f643889f710e9 0x4f443785710269 0x20aa09eccc710f2) (w 0x4d41ff8095136a 0x1634235867510aa 0x8ae09e895d0c3a 0x153442a800d053d)) (q (w 0xd340f88840845b 0x163442a83ff120a 0x21ac116882b0a9a 0x4d409e86750456) (w 0x2dc07a413590e2 0x3d62a8811c816f 0x2f6a08ec1670d49 0x18d448a413d8b36))) (q (q (w 0x120405e80428457 0x1b2c36984c30a6a 0x6f40df81b715d2 0x2f622685b31306) (w 0x168c2d284c3030d 0x8b633a8236830f 0xcdc18f8233878e 0x207a126c83d104a)) (q (w 0x19d41e3426f8be2 0xc7c19b8a9f04ef 0x93612681fb04de 0x9ee1f983f5001d) (w 0x8ce189832d0465 0x2272140c5f11121 0x8cc07342898be2 0x2f02119c1af03f6)))) (q (q (q (w 0x1ffc108429b8b3e 0x1ada14fc5f10c0e 0x2d9216bc2890a32 0xb5e16b82d993da) (w 0xb5a16fc5f1115d 0x8cc0d7824d061e 0x17c430381e88467 0x93626882a883d3)) (q (w 0xd216bcccd0501 0x14044ec42f1812a 0xfc4097838085fb 0xc1e1c48bb08607) (w 0x284369836b0df1 0x2d4c339855f02b6 0x14842a389bb0b4a 0x56e2c386930482))) (q (q (w 0xc4e402880b0b51 0x164c03a873f1a91 0xc4e5f587b90626 0x2f1c10881410d25) (w 0x17c430387ff0626 0x259c302897b0c8a 0xdc16f87b908ee 0x31e06381128627)) (q (w 0x140c2dc84eb0b45 0x402089c2df08d2 0x1a8c23c87290646 0x25d2080c0370b72) (w 0x19a415381fb0466 0x50c28081010c3a 0x62c3fb86930b56 0x164c0fe829f0046))))) (q (q (q (q (w 0x259c4bd85e90b12 0x1ffc01b8679080e 0xa045f585f10226 0x8e189868d05be) (w 0x2014352823f053d 0xdc4b381130046 0x8e18982df0502 0xa04080c23f0d49)) (q (w 0xdc4b3829f0626 0xa0411582df100a 0x257414041138626 0x28fc144418b8626) (w 0x39c6a081431a5a 0x7a454087f70d26 0xa043028beb0b26 0x8c137831305be))) (q (q (w 0x8e089818b09d6 0x1992089c58d05bd 0x17a4350861d05fa 0x7f4089897b0d66) (w 0x1a3401183c7006a 0x17044ee82808317 0x146c4bd82df0316 0x8c1e3803503fa)) (q (w 0x9da0c5c2890d1a 0x8da11fc68d0046 0x11ac089823f11f6 0x24464423f8d1a) (w 0x9bc0fe80f50aa2 0x17a44c5823f0a42 0x8c1e3818b0226 0x35a004c97b0d1a)))) (q (q (q (w 0x35e33a80f50b86 0xa04089c54d1209 0xf1c4bd834d0012 0x260c5868d0046) (w 0x7ec11980e105f1 0x19d4137800d046e 0x62c4bd87050a9a 0x39c3468023078e)) (q (w 0x7ec16b81fd8012 0x25ec33a8237001a 0x8de3468023078e 0x29bc0fd81d1049d) (w 0x24073897b199a 0x8dc2a8804d04de 0x1a3401183c70316 0xf1c11681fd0502))) (q (q (w 0x2d92004c68d0046 0x9a42dc4023867e 0xa4c0f440e78b7a 0x2dcc30287b917ba) (w 0x62e16f80091a56 0x56a06dc34f01b5 0x37c2a341e98c0a 0x217a06fc5210b2e)) (q (w 0x62c34741fb937e 0x8b654382f283fb 0x1a941ea856f1731 0xbac01a8d3707fe) (w 0x2d401a42379602 0x32400c40b5910a 0x8fe22485b28033 0x22a445883ab10c5)))))) (q (q (q (q (q (w 0x2ab44c5424f807a 0xfe41fb800e84d3 0x257c5b2426f86fe 0xd4c01a8c4d01a2) (w 0x22a42c488b084ef 0xa260f088ac8503 0x1bfc36284350f0d 0x188a14fc6c70dae)) (q (w 0x20412c42d78a0a 0x9662e380490212 0x256216fc0371589 0x2ef42d242f38692) (w 0xbf667085b885f3 0x32e2147c25d051d 0x4940364313878a 0xed415c869c824b))) (q (q (w 0xc7e1aa8c008573 0xc7a192c6790ced 0xed41b0431f854e 0x22a400988aa8663) (w 0xd4e2e28ae48683 0x182c48484b910a1 0x1ac447888a10a36 0x21dc322876b0682)) (q (w 0x1ac434e8013076a 0x9bc0a243418c16 0x1b21acc07d00fe 0x88c09581230956) (w 0x1634425412b844e 0x278c3fe86a486bb 0x5e615b817886d3 0xade266822707a1)))) (q (q (q (w 0x2f9c63284590a75 0x219a1b5c54f01a2 0xa6c394437393da 0x354402821e8707) (w 0x270444f421f806e 0xe4e4b4886c8723 0x21ba15ac2b511fd 0x1a8452c81c111ba)) (q (w 0x70446e8870872b 0x4120e0c6a1072a 0x1ada1cac3bb16b6 0xd442d81cf069a) (w 0x128c2ae439b8cea 0x1b942ca846d174e 0x35409e86c90e7a 0xdc5818595139e))) (q (q (w 0x21740e783a59a12 0xe6c42b803510b6 0xe941c1439b8cea 0x2c0c50986a501aa) (w 0x216c0e7839b107e 0x19d401a885d0b2a 0x2321c1cd09006e 0x1572046c68d0cea)) (q (w 0x184049839b893a 0x177a1d3c67510ba 0x7f431c83a7142a 0xe9e33a808d10c6) (w 0x7f41d385730385 0x19d41c1808d10c6 0x218c14c81fc874f 0xa6633a8383011a))))) (q (q (q (q (w 0x20fa1e0c5730705 0xf0e09a80771426 0xb9c018809507fd 0x91c11181350786) (w 0xf040368af7048a 0x17842ef84ad096a 0x23443181fd0126 0xa6614c86750706)) (q (w 0xa641e0c61d137d 0x1f1214cc67510be 0x9ce018827312d6 0xa9c31d854d021d) (w 0xf0e04a800d06ae 0x24c491885704e6 0xe0c046886303fa 0x12c11742738cea))) (q (q (w 0x17942f3878f11ea 0x20fc069843c8097 0xe040968857073e 0x88c09186930712) (w 0x12c112800f044e 0x218c0fe8273026a 0xe9c33a8383011a 0x34c1e087c481a7)) (q (w 0x217c046886303fa 0x2174030839b0cea 0x18633a80930532 0x218c3a4815d10b9) (w 0x19d403088670026 0x4d42d38b8680c3 0x18433a856f12d2 0x1d24216858d006a)))) (q (q (q (w 0x2363a4842d033e 0x20da069c96900c1 0x16c42da81bd045a 0x308c68480370316) (w 0xe241bf8b130a2e 0x1a9435083d50d22 0x34dc0c5858d00c2 0x34c09a858d0cea)) (q (w 0x43c026896c81a7 0xbc41ab82a701ea 0x34c69b85c3001a 0x163404680350cea) (w 0x2572069c749182a 0x34e069888f164e 0x19a207ac44b0069 0x13b4121866b0cf6))) (q (q (w 0x313430787b10bc2 0x43e069808d006a 0x4d2091cc4d0069 0x43c30e806111ba) (w 0x4bc5038386825b 0x8bc30e85dd025a 0x4b604680d3021e 0x170c337867d0409)) (q (w 0x11743da8076833f 0x13c018811705ce 0x2c41238243033e 0x179455481350c36) (w 0x183c154812d0bee 0x18e4239812300d6 0x19d404680d3021e 0x1d240d7404f806a))))))))) (q (q (q (q (q (q (q (q (w 0x2c4c0a4408d83fa 0x26fc1ea85170c3a 0x163433a8cd11886 0xd34482842d011a) (w 0x1d2401a804f0a9a 0x34e01a856f00f6 0xecc59b83d509c1 0x9641388a2b026a)) (q (w 0x10b42c68c4d0542 0x18433a83c31842 0x13c2a6856f011a 0x43e0698749006a) (w 0xf546268a37086d 0xc0c59b83ef001e 0x43c01881350766 0x23401a856f01a6))) (q (q (w 0x10b44b187cc81a7 0x159c5038200821f 0xa0c025861d045e 0x15c401881350446) (w 0x12e01a8c4d011a 0x1f3427888db0169 0x19d42b8804b1a4e 0x210a025c0d3006a)) (q (w 0x18205ac84b12c6 0xc6c40e411792c6 0x3d2091c061022e 0x345c51581350782) (w 0x2340a681231102 0x34c02580b50b8e 0x18433a8035009e 0x1d240698061021e)))) (q (q (q (w 0x23ac29c85d68097 0xf4412382e50cae 0x1e3c1bc8a230392 0x1ae416a8c4d0386) (w 0x34c2e383510d16 0x1534046804b0ae2 0xbea027c035009e 0x6d41ed8963188a)) (q (w 0x12c13b8675009e 0x2d603080e101a6 0x4d2091cd17046d 0x27f4491861d01ea) (w 0x19d416e80b5101a 0x2342b8810f009e 0x48c030803504ee 0x236201ac0d30096))) (q (q (w 0x342456b404b9a12 0x23668486d2809f 0x1b5a05acd090d85 0x342402f40d39a12) (w 0x3d668486da80bf 0x1c2087cd090d8d 0x1b22038c0371a12 0x1d2091c0371a12)) (q (w 0x1b8a03acd09006e 0x234a096c0371a12 0x1afa0a4c0371a12 0xdc362414d806e) (w 0x6be01b86c0833f 0xe5a003c037000d 0x342459d41b5806e 0x342416f41c3806e))))) (q (q (q (q (w 0xdc6848b4e8403 0x342401b8b0c840b 0xdc6848b0a845b 0x342401b810a846f) (w 0x90e01b8ae88217 0x235a123c0371645 0x342459642599a12 0x342401b8a7c84e7)) (q (w 0x342401b898484ef 0xaa601b8c3a8533 0x314a16acd0918a1 0x342429642dd9a12) (w 0xdc0e642df806e 0xdc65a41cd9a12 0xdc04442e59a12 0xbc66848ba08113))) (q (q (w 0x146684803700a1 0xa5e01b8d09052d 0x1a0a17dcd0915c1 0x342401943039a12) (w 0x38e68480e28067 0x96e684803704b5 0x2dba008cd090021 0x32a18dc0371a12)) (q (w 0x432065c0371a12 0xdc06e410d9a12 0x176684805c81bb 0x14e01b8d0900a5) (w 0x842072cd0901c9 0x1ca2108cd09006e 0x1ba1a8c0371a12 0x61a037cd09006e)))) (q (q (q (w 0x2f20c3c0371a12 0xa7a05ec0371a12 0x5e214fc0371a12 0x27cc0304037806e) (w 0x1d404641798a42 0xf8415c813486af 0xde6357806107aa 0x19d43518625049d)) (q (w 0x93e1bc8013006a 0x22321bcc0070dfd 0x93c5c343839316 0x4c01a8aad0cea) (w 0x148401a82688027 0xd4556837c849f 0x93c44b85cb04d3 0x1a8429080130c3a))) (q (q (w 0x4b2127c035155a 0x24347437d833e 0x9a629082688013 0x221c3cb130bc1) (w 0x2092004c61d04d2 0x1c1403088b50756 0x1a82127c013049e 0xd4556824f0012)) (q (w 0x93e01a80728013 0x2412786250079 0xd4556806113c2 0xd414440098a42) (w 0x2db440d403d8026 0xf455680610e0a 0xe0c01a80091132 0xd40048aad039e)))))) (q (q (q (q (q (w 0x11ac47d881a849f 0x93c089888d01ae 0x24424834d007a 0x2601a8aad00c2) (w 0x22a400681f11065 0x22b4030854d12a2 0x360048013006a 0x257430e809500c5)) (q (w 0x24030867513e6 0xd4006888d03b6 0xc2c38281e0801b 0x3444c8b6d1036) (w 0xd40098aad115a 0x163c10f400d80c2 0x5e4006403d8a42 0x258c43f40098012))) (q (q (w 0x2de4440400d914a 0x184070800d1452 0x2072006c009006a 0x24030881512c6) (w 0xf4030400d801a 0x21fc00680f7155a 0x3601a8009022e 0x18400689611101)) (q (w 0x3601a8aad0012 0x3445a89631111 0x2603080130012 0x2abc41d851f10c9) (w 0xcfc06282e2801b 0xf4a009c251038e 0x4bc5ac838102ae 0xf62f98010806b)))) (q (q (q (w 0x22e4426831710c1 0x18e0e282f280c3 0x21ba04ac62d0f19 0x52206bc84915c6) (w 0xa9404240e18de6 0x71423e41138f26 0x38607084a2822f 0x55e096870d03bd)) (q (w 0x312079c15501e5 0xafc0a38015002e 0xb84589838506b2 0x5cc08a401585c6) (w 0x5e55580470b42 0x11e22c850f0935 0x51e104824b0415 0x51c0f18caf018d))) (q (q (w 0x11c03684ef08aa 0x772023c049068e 0x134424d40c781da 0x7940a3806d08b2) (w 0x1241a38047001e 0x5b40ba8114808f 0x5b637a812c822b 0x36a07ac0f50e31)) (q (w 0x336024834f019a 0x33e067835501d5 0x36e4588a591151 0x2802075c6250381) (w 0x1dec0338a4101fe 0x3fe4fb888e80cf 0x223440d850b1701 0xa3a0b9c571114a))))) (q (q (q (q (w 0x1d467a864f0e2a 0x245c2c9859107c6 0x142c3128bfd0d42 0x2294446884910de) (w 0x22f44fb88aa82eb 0x27dc43841799166 0x5f457785ba83b7 0xa841a1820b03a2)) (q (w 0x1342e4879301d6 0x5d407f81db0062 0x1dec0338571080e 0x313c100404d98ba) (w 0xcbc2e787f9055e 0x21d4454891f0f72 0x224c45888210502 0x15c40bc804d0f22))) (q (q (w 0x1363bd8c5d00ce 0x212c5958a591091 0x1363bd8571009a 0x16642e7863706ad) (w 0x22a406d87f9030a 0x224c45888210502 0x5f407f40db8f22 0x18940c2825a81d7)) (q (w 0x223440d878502e6 0x1e4c11880db01d6 0x19e3bd80670ae2 0x88c0338aef03e5) (w 0x1341da877b0f26 0x106c04f8972809b 0x1e4c1118c630152 0x14da033c8f10ae2)))) (q (q (q (w 0x1dec2f085e5199e 0x9d416d8424813f 0x13dc0cb800f043a 0x2a62f085e504ae) (w 0x19c2f0861d0381 0x27c05484b10ae2 0xf142bd879317ce 0xa0204fc04d0ef6)) (q (w 0xc4c62181c10c4a 0x15c43c9809f048a 0x1a5c02680670ef6 0x1bb40a4404d91e2) (w 0x27e0d481e680cf 0x2a649d80751aa5 0x36e09e80d50291 0x3ae04c813b023d))) (q (q (w 0x1ee42af816306a1 0x3fe2c486a501aa 0x1e06080070de1 0x38209dc09705ed) (w 0x2c0c5bd855d08da 0x5ce2ca827703ae 0x47a0bac0d506a1 0xc642d8411f8566)) (q (w 0x1ac4484417996ba 0x6161aa89e682fb 0x1a520cbc0710e31 0x6ac01f41c199ce) (w 0x4141ca86d50296 0x1bec075403f8776 0x6d426182dc820b 0x20142d1868f0d26))))))) (q (q (q (q (q (q (w 0x76e0f4868e836b 0x7762de80e702ad 0xd420f0c429043d 0x2ffa0f1c4290f72) (w 0x17942f0825709ee 0x7a60b589e283cf 0x26f20f8c14305e1 0x1a420f9c693059a)) (q (w 0x31a104c5b10596 0x153c06780470326 0x31e2a780cc808f 0x2c0c10840cd8076) (w 0x2d2410ec3e50327 0x27c186421f8fee 0x109413c816f00fa 0x229204fc33b04f6))) (q (q (w 0x2d20b7c785036a 0xd2421342458c0a 0xfbc093424b854e 0x12a42578124824f) (w 0x894111812b001e 0xc3419e8832824b 0x3642de81d1009e 0x2504235894f0a4a)) (q (w 0x223427487850706 0x7460fe88ac8257 0x7a2112c2c90a65 0x2b0445241e982ce) (w 0x22a43128072849f 0x842128c77b00e7 0xf141b042578fee 0x1ac43bd803e84b7)))) (q (q (q (w 0xfc4b4886e807f 0x22a201fc5d1114a 0x229442e803f1382 0xf540c18928807f) (w 0x1ac4556892f0b4a 0xfc18981b100f2 0x17440e885d1114a 0x1e604b81ae807f)) (q (w 0xfc453825b00e5 0x101c556816e807f 0xfe01f88ad0582 0x1ce29a844d05f1) (w 0xb9c17183490395 0x5040394097875e 0x1cfc1d4805b0286 0x2dc2039c2410e46))) (q (q (w 0x99c1a8414187ce 0x1a940b3879c82df 0x2d42c98bc70e82 0x1ee45d38b470422) (w 0x22943c289511502 0x9a601f884903a3 0x94613482511159 0x212443782af06b6)) (q (w 0x130c0e64275807e 0x6fc4c1844d0902 0x2f20e6c603036e 0x10c1978b5f0fea) (w 0x180c0de844d039a 0xc0c13381488087 0x1e140f486250b76 0x11bc0e7803f1092))))) (q (q (q (q (w 0x111c1288899114a 0x4945ba40bd9152 0x1b9423680e2824b 0x217426d82ad062e) (w 0x1e141ea83ed024e 0x94444c803f1092 0x244558275155a 0x22b405e86b10572)) (q (w 0x9ca01fc27504d2 0x99c21c84a10de6 0x2be42ec89c30b76 0x1644453862d0d46) (w 0xacc0cf40bd914a 0xdfc111879281c7 0x19cc0658530839b 0x32e34786050486))) (q (q (w 0x32c00080c11379 0x34c377808d0892 0xe843c283a30c0a 0x3dc01f887f0d1e) (w 0x14bc1fd85348003 0x181406986ef0002 0x1e141d083a30d1e 0x3dc44c803f10fe)) (q (w 0xfc127887e8003 0x24e418484668183 0x600086928197 0xb8c01180af00c9) (w 0xcfc060886f0776 0x600088ac80cb 0x163435283d50255 0x1945ee8001019a)))) (q (q (q (w 0xb04452803f10fe 0x1ef427c88a680cb 0x4068858d17b2 0x30443782c1115a) (w 0x603288a5067e 0x41dd80230029 0xcfc060886f007e 0x7ac056400180ca)) (q (w 0x4ea000c03f0002 0x2f4428640158136 0x16c0a185ab0c8e 0x1c54391873f075a) (w 0x104412f806f0472 0xcd4160868d0826 0x22940c780091156 0x1a3a02dc03f10fe))) (q (q (w 0x1be172806597c2 0x1a4c1d0841304be 0x2445583350f0a 0xfc43f88a5031e) (w 0x2b402d88ac815b 0x30435286a3126a 0x21fc5ee80011036 0x49202dc8a5007e)) (q (w 0x189445388a909f2 0x2ab4350861d139e 0x30443780d7124e 0x2b602d83d50582) (w 0x2e14037c06f0b49 0x16c1ee80ad115a 0x2445583350f0a 0x2294000881b031e)))))) (q (q (q (q (q (w 0x2682000c03f10fe 0x16e0ef81a3000a 0x18fc4dc8b570179 0x1bb406088a7139e) (w 0x2f745b987b90292 0xfc43f80011092 0x131417d40ad914a 0x313c1b785b3017b)) (q (w 0xca415881b717da 0x55c13b80a2819b 0x1a8450085b7019a 0x1a343c28aad12c2) (w 0x2dcc3dc812d0dea 0x21fc000884917ba 0x2445588a5007e 0xdc2066c0ad0ba2))) (q (q (w 0x16f406bc2590566 0x1e144528bdd16e6 0x21fc0008849019a 0x313c10c4125807e) (w 0x49415881b7034e 0x1bb405685d1019a 0x2f743dc8b730292 0x212419480c1114a)) (q (w 0x22ac01f887f0002 0x744456403f8012 0x60008849007e 0x168c2a284dd030d) (w 0x2b61948b8c807f 0x17840a284f704dd 0x21da060c5810bca 0x166406d40cd826a)))) (q (q (q (w 0x1a6452d8792824b 0x19c10a41118222 0x4ae0d5858a80cf 0x14bc29880bb0635) (w 0x4ee64c8544826b 0x212a0a2c5c50be9 0x59460b41a793e6 0xe920b2c55d0ac6)) (q (w 0x274c5cc41ab8a32 0x73e00484070c3e 0x2c0c5ee80d500e9 0xe840e784bb011a) (w 0x3340d580010d26 0x1e54648836f1246 0x2445988c11142 0x73e00485c88357))) (q (q (w 0x208a0e8c0090ced 0x2442841e98012 0x86600488a083d7 0x230211cc0091129) (w 0x2445e424f8012 0x97e004886484a3 0x1aea134c0091171 0x24443426f8012)) (q (w 0x9de00488b284eb 0xd7a13cc0091075 0x2454d42818012 0xafe0048c908513) (w 0xc42006c0090019 0x2403042c98012 0x260048ca880c3 0x324676839d0395))))) (q (q (q (q (w 0xca444440c980da 0x1692165c853049e 0x212c2c6892f0816 0xfe44d642cd9086) (w 0xb6e305876f001e 0x1fc2318a1f0c99 0x1242e281450932 0x105408a8180828b)) (q (w 0x16a4007818301da 0x345c0a285010a22 0x57c0248881002e 0x18dc0b640178b8a) (w 0x11ac2dc80a30c6a 0x274416d88828147 0xa6400084b910d2 0x5c2a7887d0a32))) (q (q (w 0xbac18780a310f6 0x22040ac807d1562 0xca419788151a2e 0x15b400040178592) (w 0x118c2a7808e80fb 0x3644f1854b10fa 0xaac5e280810c7a 0x1240a3820b1a2e)) (q (w 0x5142a7887c8103 0x23e2888d1713c6 0x57c06c80ed1232 0x1d9c00041158102) (w 0xaa414c8889028b 0x153c43e81471102 0x454024807f0c9a 0x205418782c91562)))) (q (q (q (w 0x51e1668329065e 0xfe41658a1310d1 0xc340a3800f002e 0xc3c040815f022a) (w 0x2ac4164832f102a 0x157a040c2cd0652 0x42908693060e 0xb2c5098869006a)) (q (w 0xd41fc8868806b 0x345c00b82cb1426 0x347416482cd0652 0x239416683291a2e) (w 0x20455882c903ca 0x14cc1628672802f 0x1b942318495088a 0x19342a7887d0a32))) (q (q (w 0x12468b830f00fe 0x1444194832f102a 0x347400b82cd1562 0x5e16683291a2e) (w 0x246468b808f1a39 0x79400b80d901da 0xcbc40a830f0102 0x2ac416482cd0652)) (q (w 0x5c2e28d1c802f 0xb341948ab11a2e 0xb341948d16802f 0x39c08e8032806b) (w 0x11ac4a0898b0a4a 0x21ec19782c905d6 0xd41668329002e 0x5c43d895d0c6a)))))))) (q (q (q (q (q (q (w 0x9e200bc2cd0652 0x322410c4035835a 0x20664e823880ff 0x33a047c2030199) (w 0xcfc06540cf8a9e 0x39e03583b68197 0x17208ac0250635 0x189414b405780ae)) (q (w 0x86010829e80bb 0x208ec4ad0001 0x12cc0004147896a 0x57e2ba800082b3) (w 0x20b6c5710001 0x4a4000412f825e 0x6062b580008253 0x20d6c5770001))) (q (q (w 0x15bc00041e58ae6 0x609880008407 0x40a098c55b0afd 0x19c40b241038b1a) (w 0x15e02c805682cb 0x17202cc28f0529 0x167c080405d8b1a 0x23c50988248203)) (q (w 0x28ea047c2c1065e 0x120c442420b8aaa 0xa5634c8506851f 0x7aa08bc087022d) (w 0x2744134429793e6 0x9da154c277053f 0x1dda155c3d9125e 0x270a162c69d02be)))) (q (q (q (w 0x1bcc2ec89a10872 0x24d40a442cb8292 0x4cc09542cd97ba 0x57c036412b870a) (w 0x19e131806685b7 0xe02131c31503d1 0xcb401a42e7824e 0x189437040358582)) (q (w 0x6a41b3896e85e3 0x12415385c5041a 0x284c42a42f7863e 0x6a41b3886706fe) (w 0x12415385c5041a 0x42217bc2f7063e 0xc7c2e282a704fe 0x312c3ae82f68213))) (q (q (w 0xa9c10681a9107e 0xc3c2e2831f0092 0xb24006825f06c6 0x1b8431281fa8353) (w 0x6a612f81a903f7 0x134a106c95b10cd 0xdcc14387771462 0x101c0068645054e)) (q (w 0x9fe0d480810592 0x3ec0268a6900c1 0x19cc0d480810592 0x83416483b50aaa) (w 0xe2412f827f0dc2 0x6a432281ce809b 0x1dec42d404d809a 0x92403a86cb0086))))) (q (q (q (q (w 0x20fc16487b907ca 0x97c0d480810ee2 0xb241b983b510aa 0x10e026886310be) (w 0x341538be910bd 0x13618780430592 0x3ee4338a1b0d45 0x3ec3c18a3719b5)) (q (w 0x3415383d5083a 0xb2412f8363032a 0x73e540821081f7 0x3ec4b78867168e) (w 0x16942d585930a02 0x1dc402681831672 0xb24006885f107e 0x6a4040830f0086))) (q (q (w 0x1362c481e08087 0x33d412e819700b1 0x164c2c8869f0c9e 0x3ee285840713f6) (w 0x10e12f804303f5 0x214a0c1c3c90309 0x3ec4974185942a 0xc5c42586e10102)) (q (w 0xb2400681ed0086 0x212c14c81ac8103 0xb2439b80cf00fe 0x2040068043062e) (w 0xc5c1ae89c68103 0x1b8404080610086 0x206021831709e2 0x93c0f585e90411)))) (q (q (q (w 0x1fc08381ac81f7 0x3ec0f58737019e 0xb2400680430102 0x14640b68218819f) (w 0x33c03089f3060a 0x7ac021827701f6 0x9da067c08104a2 0x33c11c82510a16)) (q (w 0x6fc02c40cf8102 0x1c5406785b10ca2 0x7ac12885e900ea 0x204203800d03da) (w 0x2df449588010592 0x166040804304a2 0x10c1b1826303d5 0x1e0c35881828103))) (q (q (w 0x285412740cf854e 0x20402c82c9019e 0x284c06640fb801a 0xf9c1f481c28307) (w 0x1640678184832f 0x10c18b82c90102 0x214a02cc0fb001a 0x156442040cf8d26)) (q (w 0x212c3588797058a 0xc3c06780fb854e 0x10c18b80590592 0x20040a440cf801a) (w 0xbc4350418582a6 0x33c021831706ba 0x1864e38060819f 0x1b2084c10906a5)))))) (q (q (q (q (q (w 0x177c14181a9823a 0x4dc1cc884103f7 0x4de3b68607011a 0x1a3c09b861d05d9) (w 0x2fac3dc8a8700ea 0x1dec429804d174e 0x212c02c80f7080e 0xc5c06780810592)) (q (w 0xe6403941378086 0x2a1c3038075011a 0x2e9c3478beb0f72 0x4dc03f80fb10a6) (w 0x19143b68059080e 0x33c18782c91096 0x1ce0068043062e 0xc5c0398c2305d9))) (q (q (w 0x2cac53f40738086 0x10c18b80730dc2 0x33e0d485de80e7 0x7aa07dca810169) (w 0x7aa09bc24f0306 0x93c12885fb0412 0x6046a3418380e6 0x49e11185f7024e)) (q (w 0x1cc1288a850471 0x10a0c0c07304ee 0x57c28d8073052e 0x103a03fc57900fe) (w 0x36451440b18162 0x4c40ca815514ce 0x8a409340d984ee 0xafc03082890162)))) (q (q (q (w 0x1240398251061e 0xa8404080590302 0x3403f81ad00da 0x60418780d90592) (w 0x1fc039800d0102 0x2844088400d8592 0x18451583d5019a 0x94402185210efe)) (q (w 0x9dc006816d0b12 0x26fc13b400d80e6 0x3600681828093 0x13d4202824d15a5) (w 0x51c2ef40598d62 0x2d1c0cb892e80c3 0x244c0218ba7100a 0x93c15f827703d6))) (q (q (w 0x1cc164800d0682 0x3400486a0801b 0x2004c073057e 0x36094806111c2) (w 0x1da021c11d0bc9 0xa6c1a8407398b6 0x1a94318826b00ef 0x20614785ae80ff)) (q (w 0x24a058c16b177d 0x1a9415f8d17063a 0x345c352409384fa 0x4465e6888e81b3) (w 0x22e550808b0efd 0x14843bf85951765 0x5b4045816d024f 0x55608c89548117))))) (q (q (q (q (w 0x157430e849d16e9 0x9bc29085950eb6 0x22e04580b702da 0x22a05bc3d910e1) (w 0x19c47e408b98be 0x6062ca829080cf 0x60e13a8add0199 0x36006812f045d)) (q (w 0xef43bf83d50399 0x2202097c16d0f26 0x2d3406b40b7816e 0x4f42908a7901af) (w 0x9ac3c488811096 0x274442641958eb6 0x2c404a80d6832f 0x65c135852114f2))) (q (q (w 0x1dfc3ad8195025e 0x35a04ac16d0116 0x9ac09e853f0a42 0x2c455988688163) (w 0x1dfc3ad8911016e 0x5c04a816d0302 0xaac066408b8116 0x22e0458275012a)) (q (w 0x38a04ac9f304bd 0x5ac03340b18562 0x271c547862109be 0x33e39b80ce80cf) (w 0x1e206bc51906d1 0x13a44f18b171332 0x6e430140798a32 0x68403340e38ce6)))) (w 0xdf2033c9d70ce6 0x12f8892 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,873801142919979098),(1,449219581772658368276835742474102397698069),(3,163423802475829897463320428548),(4,12215287865),(5,10403119255),(6,8892393622245230207066),(7,13825851550),(8,20605244905499224986651398806052306948),(9,7158160958848528326809),(10,279253966913708051),(11,105565196853305),(12,7158151941202839290006),(13,9335133471322823065651),(14,7121298996997744017558),(15,145140366901257),(16,15121631797828659573042212750714118162),(17,959370087005331609),(19,30789882634260),(20,3136320327037581959197),(21,4611938249145994944537),(22,6693457639697236299200673411006531),(23,131957099700320),(24,12080971835),(25,23576045938027306682605586),(26,92367097372725),(27,1787965339641208836),(28,436900846606368845),(29,905329640121639065),(30,20605244982251507422344975849798008836),(31,269900248483695771449551060996),(32,8892389092256921264297),(33,1062978718434410586),(34,11953868503918762827842),(35,70125556755953532657803417),(36,983150),(37,23576488700422420563116036),(38,563003285842690072),(39,23576488637372025779929092),(40,382843905034723349),(41,235231277369251942769885536290),(42,7584186415),(43,62129789313063),(44,5132046388156811094743505008246942),(45,54836618126930404077610277265228496935),(46,4169401056555820089348),(47,1842014031989407748),(48,1071986469458436186),(49,869297544567791779),(50,68725986926624),(51,4169450608247490166828),(54,13691617436),(55,37782510824066728862154756),(56,222656339492894),(57,64382458077957500022628501),(58,213860246470686),(59,24785857282440411432271918),(60,14499564227034824007684),(61,959378883769442473),(62,122059347935322),(63,33551639520921182687150134),(64,1080992566314827840),(65,30789480030244),(66,9445602263833815416984),(67,954852741670437013),(68,152462619176768968098183432978306431131652),(69,16980287680),(70,1747438439814627332),(71,9297996766251309277237),(72,77380587593311189900656816),(73,105565600006201),(74,100063611863093),(75,7121285485099551572116),(78,5598153049621885599418744475713560),(79,4178654280033674109586094586896536),(81,423378500771364888),(83,64079857656638373778096279),(84,4132435505867030642718),(85,16108044399),(86,544971292596912173),(88,1787965339506991108),(90,1769956437951479812),(91,105565599301695),(92,864791196093374516),(94,307042983687591145357162283012),(95,46734747541533),(96,8707921654269074694314),(97,959367338091905177),(98,873797844385079445),(99,7859218304490634813593),(100,7527145386516227129506),(101,9334971336238478729369),(102,12483231802),(103,9335124487212507562074),(105,1783467236833591300),(106,770095),(107,6308929591),(108,12885426238),(109,1765462737083285569),(110,118780098043404113621958660),(111,6107160601),(112,32039412254177979615526942),(113,382851053202735157),(114,562999986904825860),(115,842272647731691668),(116,8855391980080345817113),(117,1270046982769172501),(119,1153054011328929968),(120,7382507551),(121,139100570427549),(122,1373639670742876164),(125,14499703833674127867908),(127,3579078222950015909942),(128,598047),(129,68725986992192),(130,1769946541407297557),(131,50033483767861),(132,633898146602515014587224760473),(133,2251582701816766806388228986699829),(134,1747458785141817348),(135,1805985234970443780),(136,13422559323),(137,633901773564495342407775617176),(138,3136257265096450080786),(139,64079820763150776181948568),(141,6107414559),(142,129206375243866),(143,85231410343862726935412763),(144,6107357209),(145,224855362748446),(146,215510588022849),(147,12617998427),(148,102814874558554),(149,1053945679448416410),(150,217708537167902),(151,210473383277854998450246139908),(152,116561924030555),(153,103366643802266),(154,25692699131016035308814340),(155,138550948823160),(156,46733002711075),(157,138546787270726),(158,6107439135),(159,128657088299092),(160,450607),(162,16979951706),(163,129206240960602),(164,215509513912350),(166,1751936541212688388),(167,101167217778845),(169,696399),(170,10402668635),(171,23576045938032805247467550),(172,129206509461594),(173,4612176964119192764420),(174,925787),(175,16980222042),(176,954863183070920769),(178,10404373525824100786204),(180,842274297536159913),(182,16980287578),(183,23576414949485369715122206),(185,32039891896546041906012164),(186,28412634741284298956390430),(187,1058448729051619482),(188,35738289111085),(190,1139543212715155637),(191,76171181937660514345533548),(193,105565599498334),(194,215509983748142),(195,269900248483677757051041579012),(197,15704498285),(200,10625612834976808796184),(201,562974144690618372),(204,7583834159),(205,138554572243006),(207,1787965338231652356),(211,98962489622583),(213,1135036312941690945),(214,16979828826),(215,1769950939722170372),(217,5704687645),(218,4612122919272584740868),(221,45084205047847),(224,864783497633407033),(225,29319255237943735466819588),(229,94569275629730),(231,4612037328338333974532),(232,182),(233,35737819226147),(234,8389304349),(235,385065),(237,68725987041284),(238,2878007357162104569886),(239,10846928735012546469922),(240,563003286044016664),(241,3578956615314313756718),(242,14295474266),(243,1080993668712972455),(244,10201530392),(245,12080578612),(247,1135017065582338117),(248,188186231035255650212670251012),(249,68725181456437),(251,79791760677940109869613080),(253,72846562344939210748952666),(254,1917053),(255,7121271975399778410646),(256,23576857671343687828996100),(257,14295867482),(258,215509514051643),(259,532511),(260,68726724960309),(261,102266796671067),(263,94015627034731),(264,4612037323389592109060),(267,737844302235972945069583220773),(268,14228062292),(269,130303403532450),(270,4612122900029788880900),(271,68725986779140),(272,131951596904472),(274,382851052867067955),(276,129758144356522),(277,647241),(278,210473382429295761661194567684),(279,132507192090782),(281,1135035760232996921),(283,1724197950976484913884095781765124),(284,13422755912),(285,53331481862169),(286,1071986469458518211),(287,5704802340),(289,1751946989861617668),(290,14499703851815465615364),(291,1769961388371099652),(292,483375),(293,77380144655278989490167977),(295,16912449656),(296,16107110512),(298,1058449279075770522),(299,4612037331636868857860),(300,2619644842743326457860),(301,1139543212648046773),(303,12214796342),(304,7822266265150013268120),(306,1024045),(308,15704457322),(310,138552693194772),(311,17248944320),(312,138554572472344),(313,1765463285496799278),(314,12885884992),(315,983136),(316,11275272232),(317,113262651236535),(318,105565600006207),(320,64382384290980105672786084),(322,954869236425367636),(324,102266796179550),(325,508967238213574701),(327,1080992566315163712),(329,8389140509),(330,9482765965759651422259),(332,6510305365),(333,671775),(334,1135012671428460607),(335,15704457313),(337,918840439607877786),(340,1917048),(346,50033483800631),(347,76171108344352201986302108),(348,1153060605781328059),(351,983135),(354,1153060608667033690),(355,46734747344921),(357,33249408048000926652645406),(358,1765464384605765678),(359,954868682508107829),(361,14227865683),(362,25692736177638115870228484),(363,62129588412495),(364,959367887847628925),(365,139099764916314),(366,269893900516243570783747801092),(367,213862461562910),(370,309514329777694406795977916420),(371,927847638728401050),(372,12175328522440708546626),(377,869297544567791780),(382,138554169589830),(383,138554572243055),(388,846777347407585433),(393,1139516820879220900),(400,5503500323),(402,1491065),(405,3959881783),(408,1139543212648046779),(416,1139543212648046712),(424,23576414949485369715179550),(425,77380144857966262361792681),(430,12080373812),(432,1139543212648046780),(437,959377234502000793),(439,53332622712861),(442,131954281144384),(443,102266661765171),(444,1274554980711415812),(445,1139541563380555949),(446,23576488659887275137712132),(451,1071986469458215077),(455,6308765743),(456,1080980465982906452),(457,954865382094176311),(479,105565600006254),(485,1153060609002479789),(498,6510043167),(509,83419017873729301931819029),(511,105565600006238),(518,102266662355040),(523,12482756666),(532,794655),(534,16913399904),(544,846777347407716521),(552,1076469725167837367),(567,6510256207),(580,16108044382),(583,954865387798429759),(594,100067638509653),(600,1139516820879220884),(604,5503410229),(630,14027415752),(632,138554572701748),(633,1080969470866358308),(636,129205166956638),(638,901187),(660,128657088438356),(671,6510305350),(672,373837805493084198),(682,102266796671027),(690,138554572243038),(716,745551),(742,128657088397334),(764,16107700288),(768,1058450378654703789),(788,14227865620),(793,7583735853),(799,7181082669),(812,1135009372893577279),(815,8389402689),(816,131954281259072),(845,77380587593332631518388400),(851,102266795982933),(871,3252489),(874,12148048029),(878,119988027662287466500734994),(879,105565330866270),(882,6308929606),(883,3219733),(884,72844901930781155104465056),(886,3219755),(889,3219787),(893,3219739),(899,3318049),(900,138554572750906),(902,3252519),(904,7315562573),(920,101553901355202207751438408),(923,139104127639708),(931,15704399978),(934,1058458075168858268),(941,901211),(943,1010192925558911245485257326624),(945,1139516821147672730),(953,5704925251),(955,139101912703165),(957,139104395894977),(959,745534),(961,139104396091548),(963,85232627959588627222331413),(967,132507057873052),(969,16980287660),(971,9335137974922652352688),(988,794703),(990,828761848514101396),(994,1085498367852232860),(1019,8389091357),(1024,450591),(1026,68725987065885),(1123,918840439003775129),(1135,869299194237984922),(1150,62129789820970),(1151,6107602994),(1155,1153060608599883932),(1157,6107602949),(1158,671823),(1159,98959805005829),(1161,5),(1163,925758),(1166,77380144655277889508679840),(1167,6510305342),(1169,8389140539),(1170,696325),(1171,1139515171880214682),(1173,925775),(1175,794686),(1177,6510256150),(1178,647230),(1179,1004408282839171246),(1180,139101912670389),(1185,925734),(1186,1736709),(1188,925766),(1192,1024113),(1194,6510305306),(1201,6510092343),(1202,7382507575),(1207,76473450290568017609162921),(1209,1139516820946329748),(1219,8389140533),(1227,544971292999589924),(1228,5503410211),(1230,131954281005115),(1234,1135023662652203030),(1236,292764765796057126),(1239,7248453709),(1244,876582),(1247,901217),(1249,876614),(1250,53332421386299),(1252,696370),(1255,876638),(1256,876641),(1259,7584178212),(1261,696388),(1262,5704925257),(1265,6308929558),(1266,53332622712857),(1268,139104327958578),(1270,1548413),(1272,6308929609),(1275,7584096347),(1280,925790),(1284,7248191529),(1289,8389091381),(1292,10805797016),(1301,6308716599),(1305,7382507579),(1306,6107603017),(1309,745522),(1310,6107357237),(1320,16107864148),(1323,1058450378654703779),(1324,7382769755),(1326,138554572963924),(1337,925793),(1340,745542),(1344,8389042205),(1345,112162938249370),(1347,6510010399),(1349,112162871140533),(1353,14227767358),(1355,105565330595899),(1361,959372835851509917),(1363,752701396169895883961522225160),(1372,62129789821002),(1376,6510092347),(1377,5704925261),(1383,7181017129),(1389,6308716575),(1390,6308765755),(1391,7583785007),(1399,16107036768),(1401,382838407678042141),(1406,1080992566315180096),(1409,79),(1410,62129588052009),(1411,876606),(1412,5704687635),(1417,11476992165),(1418,51683154108442),(1421,382836758209249316),(1423,102266125508775),(1426,131957099716704),(1427,15704383584),(1429,131953475838004),(1431,8388976681),(1432,869297544567750809),(1439,131955623321684),(1443,8389042221),(1444,8389091373),(1446,5503361059),(1451,1342104577746755623),(1460,8389140525),(1465,532527),(1466,1139543212849717450),(1471,5503377443),(1474,562985691307679776),(1480,7584096335),(1482,382841706615603229),(1485,6107602964),(1487,1139516821349032106),(1491,1024077),(1492,3578961118364051087389),(1498,846779540793155666),(1500,1139513522209980564),(1507,270367),(1510,745545),(1513,53332421386295),(1518,6510092319),(1519,11216124833512066236456),(1521,696397),(1523,959372836119945369),(1525,47),(1531,918840439406518426),(1545,16913399932),(1560,138552693194835),(1561,8707921659766498492578),(1568,1135012671898730661),(1575,30789882757165),(1578,139101912670395),(1585,1139539911093215405),(1586,112163139592373),(1592,869298094726373530),(1607,1080962877890625644),(1612,16912449631),(1628,869298094457921700),(1629,918840439138066596),(1640,1966142),(1642,138554573144173),(1648,138554169589871),(1660,918837140468826260),(1664,869298094726373546),(1669,12483027002),(1673,1080966177231274096),(1675,12885680192),(1682,7583752233),(1686,959372836052836505),(1691,128655746842718),(1692,4563836963),(1694,954862088324022309),(1701,1135012669415194718)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2460678 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x19ca0c0c1a503bd 0x54c0cc812d0162 0x3c627e80f10a32 0x29612c80a50abd) (w 0x1d405a810d135d 0x2f7c208410d8292 0x5ac0b741958826 0x42e1c5810a82df)) (q (w 0x65e5f1863f0119 0x6a615981150449 0xabc1c58217132d 0x22741c8889a8373) (w 0xeec34e41cd8116 0x8dc12380be841b 0x2f745c881390292 0x19ca10bc6330332))) (q (q (w 0x84c112c149048e 0xf9456f86a306da 0x221443482d711fa 0x1de44408afd1106) (w 0x22c44e888b68427 0xbc1458066849b 0x19e51988af05a6 0x19c2c6836f00b9)) (q (w 0x93448980ab039a 0x8d4029405d8116 0x1542dd83650346 0x122447e8ab909e6) (w 0x221414780810426 0x22c02e887d1106 0x24e448340538156 0x36a02ac1ad02be)))) (q (q (q (w 0x16245cd8b15020a 0x17602a8bdd138a 0x19e1bd81ad019d 0x14c02a8aef0eb5) (w 0x1ee402e408184de 0x17459f8a5880bb 0x9bc04580550102 0x3c4425405d80a6)) (q (w 0x244c44d88b115de 0x2ea40bc82368103 0x18d42c9869f0272 0x19c43a40cf8c6e) (w 0x244c14c80cf133a 0x187402980170102 0x174595808b167e 0x244c59f8b2b042e))) (q (q (w 0x22c02e80170102 0x22c02e8081137e 0xa601480be80bb 0xbbc13382af06a1) (w 0x164c2c886a31392 0x15442186a11286 0x220444283750532 0x9bc045805d10fa)) (q (w 0x1894128405d80a6 0xf74086406780ba 0x9bc483408187be 0x57c0d68c5500a6) (w 0x9d42c48a33019a 0x1a8402e806704ee 0xf2c0a2405380ce 0x1bb4567821480bb))))) (q (q (q (q (w 0x69413982cb02ae 0x16ec5838a3316e6 0x2c9c2dc867312ca 0x2204169859d0b3e) (w 0x16a033c8af0116 0x1bcc3878b57159e 0x9cc03882cb0dda 0x19e2c6806680b7)) (q (w 0x19a038c2d50375 0x2a42d440678b2a 0x2a407c85a8817f 0xaec03c803301ba) (w 0x2b0c0a48351057a 0xa6c49986e50ce6 0x22ba03cc0d50a32 0x63c01940cf939e))) (q (q (w 0x19cc05480a10b52 0x2864f88ac317ba 0xbac2e6851908de 0x34dc06789cf071e) (w 0x22c0298645027e 0x273c44140a980ce 0x1cc2033c0670152 0x3ac58a40a9946a)) (q (w 0x6a433940cf8a62 0x18fc09c80dd8486 0x2f4c42d40eb832e 0x33a078c89b10fa) (w 0x4f437d80cf8a36 0x1d3207cc589024a 0xeec1c281ad02be 0x216a082c60b001a)))) (q (q (q (w 0xda092c89b0726 0x26a201bc6710ee6 0x4b401b867305aa 0x50435285910b26) (w 0xde42a8775063a 0x414092858d0d4d 0xffc045805300ce 0x4160298067020a)) (q (w 0x7ea09fc4a51135 0x182c351861d035a 0x6fc11f80b082af 0x4e412382370ce6) (w 0x1ee409681490052 0x55c1ee80b90053 0x244c09f8bdd02c2 0x14c0458105002e))) (q (q (w 0x4e411240b980ce 0xf9c1f4813f8f72 0x215c42182ad02ae 0x14c05c887d1102) (w 0x41400b891300ce 0xb5417a40b98116 0x1bb40dc8673107e 0x24d431b8149006e)) (q (w 0x155448983bf17ba 0xb5201bc0170d4e 0xbd425c83e50f72 0x220442b884310d2) (w 0x9f42aa8125006e 0x41400b89130172 0xde03385d10116 0x2e60c6838d0821)))))) (q (q (q (q (q (w 0xe1411181ad00d9 0x182c006815f18aa 0x4960458a92820b 0xa5409a833f1039) (w 0xaf415d86710f12 0x4d41698672826b 0x72441a413582f2 0x4d4187833305c2)) (q (w 0x6b40af869900da 0x42c425413580aa 0x1a945198135002e 0x14c033810510e2) (w 0x42e09280370116 0x234561823b07f5 0x1d43758913045a 0x57c0368231026b))) (q (q (w 0x92449a8157835a 0x41420b83e50172 0x57c06541618582 0x65e082882b1026) (w 0xb840e480130381 0x6b40af869900da 0x182c519861d00c2 0xc3c033805500a6)) (q (w 0x5841998335032e 0x42c0298067006e 0x2dcc11b4061824a 0x2ea409c893517ba) (w 0x586420877502f2 0x1bb40dc81790269 0x92405c8935059a 0x18400b816107ca)))) (q (q (q (w 0x4142e881250216 0x55a030c05300ce 0x342c1b782c11606 0xf6408283df07ba) (w 0x2e608283d910da 0x2e400b80291081 0xf741ef877510da 0x22c03083d9016e)) (q (w 0x1860298067020a 0x191406c8d1700f1 0x2c0c43e877905d6 0x18402988810116) (w 0x4140c14037806e 0xafc01b805300ce 0xeec0938037806e 0x9f448f887080c3))) (q (q (w 0x212a030c03700c2 0x162444d885f020e 0x3c414c86de8173 0x2a5c3bf40b98172) (w 0xdc04580b900c2 0x2e64e280f880c3 0xf544368155124d 0x36644d891f138a)) (q (w 0x2ee419e8b130181 0xeec29880af05c6 0x18402980670c16 0x1dfa029c0370a36) (w 0xdc06c8053016e 0x22c06c80b90116 0x10d40704053806e 0x14bc2ae80d50b32))))) (q (q (q (q (w 0x162428d84290072 0x14c43e88810073 0xdc03385d10116 0x1864e280cc80a7) (w 0x67c37e8595019d 0x14bc0288449132e 0x146c5a68b090a62 0x220444d884b027a)) (q (w 0x47c33940518f12 0x19c404e40b78abe 0x102437d86e7016e 0x27942d280db031a) (w 0x271407c88470f72 0x2762c4891f027a 0x14404e803910f9 0xdc03380170ba2))) (q (q (w 0x33a028c08b00a6 0x14bc2248b4d06f2 0x162409e8b090a36 0x9dc489806106ca) (w 0x14413a821903d6 0xde045803700a6 0x1e0c36a814b0255 0xae2028c3bb041a)) (q (w 0x37c1a8405387da 0xe1420d826080c3 0x57c036822318c6 0xdc1da8055035a) (w 0x22e28d8bb480cf 0xdc1f68c630f25 0x318c09482da813b 0x2de01b83ed0ec6)))) (q (q (q (w 0x14f425c40b982ba 0x2e443889491402 0x2e653981d11096 0xdc1f6820f173d) (w 0x24ac10286a28183 0x6dc2918525035e 0xddc3c489d70ce6 0xbc42580c110e2)) (q (w 0x2e40e888af164a 0xbe05c80ab137e 0x110450085950289 0x7440178037078a) (w 0x18a43ad816c8157 0xdc25880af15de 0x29c0f3830c815f 0x21a053cb130436))) (q (q (w 0x27dc0b680a7035a 0x2ac0578cd107aa 0xbc19d83130962 0x1d6a053c1d1006e) (w 0x31411e80ab8c3a 0x12c406581c502be 0x74418487370626 0x51a057c037078a)) (q (w 0x72c03585e50262 0x231a05ccb13018a 0x2e40e385e50996 0x8c39b80af1626) (w 0xc4c25883c50612 0xbc05381d1006e 0x6c44eb8746814f 0xdc0178313014e))))))) (q (q (q (q (q (q (w 0x6c4f4402f83a2 0xbc0e883430037 0x27407440a7806e 0xb1c075409d816e) (w 0x25540b640af865e 0x4433880af113e 0x27445b8c8f0be6 0xc40de87630232)) (q (w 0xcbc05388391a26 0xdc203868d109e 0x2084458879103a2 0xcec00d4011805e) (w 0xbc0e88011006e 0x441a2801a8023 0x46017803703a2 0x51200dca3d02d9))) (q (q (w 0x23fa017c2c50c2e 0xda04eca5906ee 0x223a057c0a70ef6 0x226a05bc5c514b2) (w 0x96c0578a59013a 0x25ba04ec0a7006e 0xdc1a183b507da 0xd4c2768b748183)) (q (w 0xdc15386b10cd6 0x27416240c58c16 0x1ac430580c50c3a 0x27605380c1006e) (w 0xbe01b86b1005d 0x24601b86b10121 0x1ac404880ef0eed 0xdc1a182a7006e)))) (q (q (q (w 0x2f3405b4091814e 0x246053802f0122 0x24459382990a51 0x29c057809d005e) (w 0x4243bb80848123 0xa9c35885c50d36 0xbc0534085806e 0x1e0c0428058813b)) (q (w 0x92c0a8879702e2 0x1ac41e28349123a 0x69c02cc037054e 0x216048885f014e) (w 0x2be4308a2b10e5 0x24402c820b0139 0x1bec0c24059814e 0x10a406a80cf03c6))) (q (q (w 0x212048c5950efe 0xa14048809d0a42 0x27402c83650ef6 0x1660538037080e) (w 0x12612886250091 0x27601780858022 0x101c018809110d9 0x1034048c059006e)) (q (w 0x1dec04e833100b2 0x1d6a053c037010a 0xc4439852100fe 0x16401b84070b0e) (w 0x1fc1bb8a3a80ff 0x14c04e80a705d6 0x14e01b80850d62 0xf143588be70225))))) (q (q (q (q (w 0x1364098407f806e 0x1ac402e817d01e6 0x14c19d807f006e 0xdf2029c037010a) (w 0x10a45bf8099093e 0x2e6c0f18b150aba 0x18c406a891f0a36 0x282202ec5890d42)) (q (w 0x216c1568d3d007a 0x1a3402e88471062 0x244c02c8037080e 0xe444e403d8012) (w 0xab458d403d807a 0x217c425889b037a 0x14c0048059106a 0xed41b0803c80ff))) (q (q (w 0x14c01b809106ca 0x44017807f0022 0xf601b80110ef6 0x8640f5851b0129) (w 0x1fe01e8053005e 0x9a413c8b0504a1 0xf40f5805900fe 0xd04692825080ff)) (q (w 0x14c12f803700fe 0x1fe01e805904f2 0x7ac029801b04bd 0x2a200dc03d00fe) (w 0x10a431882df0e7e 0x162428d8a591586 0xf642f886110b6 0xdc12d86b100a1)))) (q (q (q (w 0x226c15a887080a3 0x123c3ba805c80ff 0x162448f8a2b015e 0x1914203803d00fe) (w 0x44028825b005e 0x4601b80530036 0x22c13b402f8552 0x4401b83c50432)) (q (w 0x2e44b9403d8036 0x6b41a58b31038e 0x1540338697028a 0x6c02c8037007a) (w 0x14c0088289005e 0x212008c011057e 0x4601b80110ef6 0x2a045d380dd0119))) (q (q (w 0x84200dc139168e 0x2d1c28c8b030536 0x38a017ca811226 0x44618889703de) (w 0x1e3c006402f805e 0x2514072400d8252 0x6f4196802a806f 0x8442a481dd0066)) (q (w 0xa6c15682b304b2 0x2c0c5a38673169a 0x11469c402b97d6 0x17c0468735029a) (w 0x73a019c5230a4a 0xf65818b470202 0x6a2022c2850069 0x4e43398b471502)))))) (q (q (q (q (q (w 0x2c1c133825880a3 0x93a029c9c31372 0x7ac008851900a2 0xb0c2d940558432) (w 0x44081885280b3 0x214c425865f00bb 0x54c03c40678022 0x14464c88b50d4a)) (q (w 0x4449282ad0ce2 0x10a409f407f880e 0x1e6445a8beb00fe 0x19c4028407f8022) (w 0x144487801a80a3 0x19c322807f0037 0x2dcc5ee802880a3 0x443cc88b51112))) (q (q (w 0xa602880670036 0x1ee410885930111 0x34f40418aa7003e 0x21b420382851062) (w 0x1c5c06986cf1426 0x2e9c3c08b47016a 0x4445188471502 0x211c23b8645059e)) (q (w 0x4401488a31136 0x101c02e884a8053 0x2fac03b4051802e 0x30c40a986a50972) (w 0x4417584071932 0xa40f9805080bb 0x5c004805100ba 0x284c43640518052)))) (q (q (q (w 0x211c4518035050a 0x44014801700a2 0x1ee40a182108053 0x10a430386930a6a) (w 0x212c422868f089a 0x14600888530eda 0x1760088c9901ad 0xa6014802f00a1)) (q (w 0x34f404184290385 0x284c43682851062 0x2d1c5408781174e 0xb3c00888a3108e) (w 0xa442388a31136 0x11400b402f8022 0x228c509886d005e 0xa60088029108e))) (q (q (w 0x261c0f5402f80aa 0xa413a824f008b 0x35403b40518022 0x14645818a130d4a) (w 0x7ac008824f057e 0xbc00482eb0432 0xa60288029080e 0x4340388af306a1)) (q (w 0x18cc5f5816b09ce 0x16ec35185b90d42 0x4448982ff117e 0x14600884f0805f) (w 0x85c017401b8036 0x4445a88bf0f32 0xacc08a8058805f 0x30c40d98b4d0ce6))))) (q (q (q (q (w 0x14445f8633005e 0x10b2017c0110052 0x6c00883290206 0x29740148051005e) (w 0xa402480110052 0x247c06a81e28037 0x1cf401681ae8053 0x964091814914f2)) (q (w 0xb633882bd0536 0xaa017c0610efd 0x2a04015c03d0066 0xce5d38b470a56) (w 0x182201ec9130036 0x4b43a780b1189e 0x15600887990246 0x16c42d981430179))) (q (q (w 0x6dc01380ad05a2 0x9e00887990562 0x2e9c10882010235 0x1663fb8b491606) (w 0x652030c2930325 0x2f1c1ef829301ea 0x2fac5d3826500c2 0x2e9c5a3802a80cf)) (q (w 0x962015c9131502 0x443cc813b0536 0x1de3398b4d0566 0x16c42d984c500a9) (w 0xf9410281af036e 0x445f58b030f32 0x101c17581e280ab 0x12c2a085bc80ff)))) (q (q (q (w 0x15403f88671002 0x24bc03b85230a4a 0x22d43cc864513a2 0x214c0088beb1606) (w 0x56403e404b8022 0x2f1c080875e80ab 0x20140c9807f80be 0x2e9c425826506ba)) (q (w 0x161403e40839606 0x244c3228082810b 0x80c15140898096 0x128c2b0408b801a) (w 0xf404440918a4e 0x9c0d7403d8096 0x1dc4e885230a4a 0x22d44448bdd0292))) (q (q (w 0x2fac58186450066 0x2f7403040278022 0x214c425884304ca 0x6c4898011004e) (w 0xbfc4df4027807a 0x6c29584f10056 0x9e0088027085a 0xae101800d17ed)) (q (w 0x4da019c6070489 0x24407f403d8022 0x1cf40a48a8702c6 0x1814303805f0066) (w 0x21e2025c5890d4a 0x4441e40778022 0x24600885828113 0x22d204ac011112d)))))))) (q (q (q (q (q (q (q (w 0x4445f40998022 0x29e00888a2813b 0x214a054c0111049 0x4444440ad8022) (w 0x2c6008824e815f 0x22ea05bc01110cd 0x443cc40b98022 0x30600889a4817b)) (q (w 0x3352062c0110cb1 0x4467040cb8022 0x34e0088c98819f 0xbfa06bc0110859) (w 0x440bf40d98022 0x3760088c3081b7 0x66a070c0110539 0x4413840e38022))) (q (q (w 0x3ae0088c4081d3 0x9b2077c0110465 0x4417e40f18022 0x3d600882b681e7) (w 0x352a07cc0111825 0x440d540ff8022 0x41e0088708820b 0x23a084c0110ac9)) (q (w 0x35402540118022 0x101c04585890f72 0xfb4025c5f106ca 0x200403a408b9502) (w 0x22c12f81410f72 0xaa44898a81011a 0x1a3c05886050c0e 0x6c0f580b1007a)))) (q (q (q (w 0x9c024802704ee 0x2d1c5d380fa807b 0x2f743dc838f0292 0x2c402282748117) (w 0x2a0a01ec03d004e 0x26e2022c203001a 0x23658389cf02de 0x23e06989cf0171)) (q (w 0x1b2014c5890051 0x40c03b40d583ca 0x56417340fb90da 0x282085c00d00fa) (w 0x34c06e80c112c6 0x1fdc10e40a18f72 0x11e2e280468183 0x21ac051c1010145))) (q (q (w 0xa408841019a16 0x101c17581010056 0x28c04a41019426 0x62c10440a381a6) (w 0xcbc17580a30202 0x2014025818a8203 0x1a9410483d50022 0x207405487650b1a)) (q (w 0x2400d8101008e 0xf401a832f002e 0x2b43b680828023 0xaa008c6450022) (w 0xa620382eb0052 0x33401480ef0411 0xf400480470062 0x6c13b81eb0162))))) (q (q (q (q (w 0xac04582748057 0x9dc0f589130162 0xf54022402b857e 0x14fc50980cd0d4a) (w 0xac11c846b053e 0x9dc0f580b10036 0xa7a015c011057e 0x2c450980cd0052)) (q (w 0x2400d832704ea 0xac0f481eb007a 0x3e4004c01104ee 0x442c681e08023) (w 0x2407b840701ae 0x9c19782208023 0x2402880090022 0x2a419780268037))) (q (q (w 0x46008801b015a 0xa00dc59f15b5 0x24340ba402985d2 0x14842ca80df0242) (w 0x122015c8210efe 0x1802008c0090022 0x5c01340318762 0x2600480490022)) (q (w 0x87c44040118582 0x61a00bc77910d2 0x1a3c438886905ca 0x1a4c0f88b9a804f) (w 0x1fc1a840358022 0x21c4685892f100a 0x9945f58b030eea 0x101c0838645174e)))) (q (q (q (w 0x6c12b403d85d6 0x11e13280459606 0xf60e8803d1226 0x80c03d83871975) (w 0x266405240498012 0x1242908a790ce6 0x424350878f0c3a 0x2a8c05e80d3011e)) (q (w 0x1dc00d82490676 0x12601e801b8012 0x924029812f0059 0x2c0c15e829b1586) (w 0x374016c6731332 0x1dc05e8049014e 0xcac05b4049807a 0xf601e80770092))) (q (q (w 0x244c434820700c1 0x244c022803d04ca 0x34c56e404584ca 0x114024c077015e) (w 0x242c072403d807a 0x12e0728818808b 0x1a92028c07b0011 0x17405b405381a6)) (q (w 0x20d419b881c80c3 0x24101807a80ef 0x1945a480b480f7 0x3ec1f287f70322) (w 0x1c84383891300f6 0xf407b83390e3e 0x440f682eb080e 0x52c04281b480cb)))))) (q (q (q (q (q (w 0x1fe20380110122 0x21c0644083928a 0xb8c2128441029e 0x20c0a3815904f6) (w 0x30ca041c00918ca 0x1ac306811d022e 0x1ec0fe808300d2 0xa9c01e830f00ca)) (q (w 0x1e2402340658012 0x3ba023c06510e2 0x2c4c34885e90086 0x8c061838918ca) (w 0x231a032c009007a 0x1fc0a382e10026 0x7fa009c00918ca 0x10c1178b1f01da))) (q (q (w 0x1ac306811d0f8a 0xc3c0fe801300d2 0x11c0328913007a 0x1fdc5a481928027) (w 0x4c16988710536 0x4e023891300ca 0x94c04f822903f9 0x32ec0368b13054a)) (q (w 0x80c0048aa318ca 0xf40238013061e 0x19410f80fa80cb 0xf4489801300ee) (w 0x21c2009c047080e 0x4c48981db00b2 0xdac0044013864a 0x34c03c892e808f)))) (q (q (q (w 0x11c05387b900b3 0xbac05e84070132 0x28a023c645064a 0x11c032c2eb01ee) (w 0x31402940478026 0x2da023c013008e 0x11c05483230036 0x29a00dc013007a)) (q (w 0x2643dc801b00b2 0xc8c05e84070c8a 0x4c01e80470152 0x8c07580c28027) (w 0x2b0440e401b8012 0x6c00b83351026 0xb200bc013007a 0x9c060889b05a6))) (q (q (w 0x181c3028beb1606 0x5c009868f128a 0x9e4f68022802f 0x5e00980170091) (w 0x11e05783330111 0x5c024c0930079 0x6400440138026 0x16340da8108802f)) (q (w 0x4c20380d71226 0x146401640198022 0x422016ca511226 0x35c528858d0206) (w 0x4c016810680a7 0xb400c801a805b 0x3a200dc0190092 0x4c016c5f9066a))))) (q (q (q (q (w 0x4e01e80190036 0xdc638800d03f9 0xebc14280f700ca 0x240098d2d0076) (w 0x1a942c2810a8033 0xebc00688df07aa 0x11400dc0090026 0x184009828503fa)) (q (w 0x34b407b82850032 0xb8200cc0090026 0x7f40188a570396 0xd2c1d7832507da) (w 0x6600480130032 0x1a940b3863706a1 0x34c58189e30d42 0x101c1b2832505d6))) (q (q (w 0x240098d2d014e 0x17463880b68063 0x2400983af001a 0x14c00c80308077) (w 0x2400984071a5a 0xf7c1ee80be8033 0x19c3528ba70816 0x21f43c0889b0b1a)) (q (w 0x3c2c280548063 0xe041ea83f90d4a 0x10a007c013001a 0x89c12a8a8b0c1a) (w 0x176c00b81fa807b 0xb941b74017828e 0x2f745f582110087 0x226c5b48ba70456)))) (q (q (q (w 0x126489887d1116 0x340bb89ed001d 0x1560fe800f8026 0x1f40bd861d002d) (w 0xf5449b84030d46 0x27b41c281330702 0xf200bc013001a 0x5c01ec009001a)) (q (w 0x15402cc1fd0026 0xf7405040558032 0x191402ec0d30d4a 0x6406380a7015e) (w 0x18603280090132 0x184034c0e1125d 0x2772030c0190132 0x154030406b81ba))) (q (q (w 0x3dc01b803080ef 0x31c23b81ed0c8a 0xc600480770032 0x122013c0270011) (w 0xd3c16c4037808a 0x3dc01b40498012 0xc403b80490032 0x4073403180c2)) (q (w 0x11540368cf9038e 0x153c29d81e50406 0x64a000c00901a2 0x75c5978ba70086) (w 0x21f4418889b17ba 0x6407b80451226 0x2da401f4027804e 0x1b7c347804d0a42))))))) (q (q (q (q (q (q (w 0x1dfc3ad826b0d3e 0x9c00c80f71226 0x1ef2013c03100aa 0x38419f808f09f2) (w 0xc404c8589123e 0x40688019004e 0x1a201bc0090026 0xdc00c809900ca)) (q (w 0x6840fa4037804e 0x26c224804f0dba 0x29c05e80f113b6 0x19cc365801f0022) (w 0x243414d8075025a 0xd9417580dd16e6 0x6405780f70026 0x1124003401f88ee))) (q (q (w 0x2e5407889db002a 0x74c05380bd01ee 0x224057801f016e 0x3840088019008e) (w 0xc40238089003e 0x1e01380370032 0x1c04a806b014d 0x22003c027006e)) (q (w 0xcf40044015867e 0x9e1a48008803f 0x22018c3af0011 0xb8400440378772) (w 0x10e0688008807f 0x22022c6e90011 0x2a2c00440498f7a 0x13e00882dc809b)))) (q (q (q (w 0x2202ac2810011 0x104004406182d2 0x8e01180088083 0x22032ccb90011) (w 0x31c004406985e6 0x18e031800880d7 0x22008c0110369 0x1cc004406d812e)) (q (w 0x35c32f86608013 0x842039c0070032 0x405140758c0e 0x4c175807301ee) (w 0x3dc03580a28003 0x1ae03982eb0032 0x1ac02480ab01e9 0x10c01180370002))) (q (q (w 0x5600980150032 0x19cc06c81810b75 0x81c0cc812d0e1a 0x2bc0f680dd02a6) (w 0x29c175809d0032 0x1cc00380cb002a 0x11342d681f68047 0x81c09686cf0a5e)) (q (w 0xa340cc80dd02a6 0x3dc01180470112 0x29c04e8019015e 0x1cc00380cb002a) (w 0x8e2ca8108802b 0x16ec2d8819d03bd 0xbac039800701b2 0x36a01bc1ed002a))))) (q (q (q (q (w 0x4b4386803701b2 0x3744868199040e 0x27400c80af0002 0x8c0398015000e) (w 0x245a000c073000e 0x1cc000809d01c2 0x352000c019000e 0x4c02080078406)) (q (w 0x1e440338884802b 0x400a807b005a 0x11200cc18b03da 0x7442288c711432) (w 0x115c255823d0886 0x18c028806d0012 0x17a40008031004e 0x260c580130082))) (q (q (w 0x20542cc8beb005d 0x484000801306ca 0x19c011c001102a 0x640f689130012) (w 0x1d940ad881c805b 0x243028023066a 0x2600c8001005a 0xac016c33500cd)) (q (w 0x6400488210f22 0x7b4000801306ca 0x286421240098bf6 0x31c4005801d03f2) (w 0x1a4018800107da 0x1a3a005c013004e 0x131401a40098012 0x1a4c2978241004a)))) (q (q (q (w 0x1a3c28d801306ca 0x6400d80528033 0x4c0048285080e 0x128c0b2401d83fa) (w 0x2064016887c804f 0x139c013402b8002 0x19cc39e86ff0006 0x17c08780050642)) (q (w 0x1a3c05984c50042 0x12c14983a10a5e 0x8c2908b9b0d26 0x4489801306ca) (w 0xf400780168007 0x4c322802b0006 0x2448985d103da 0x243403a4003803a))) (q (q (w 0x1a4c388804f040e 0x244c00983650d1e 0xc52881d50a32 0xa2001c1fd0012) (w 0x1cf437f8787086a 0x1a3c262805f021e 0xe8c1d080251736 0xd9400c86930a5e)) (q (w 0x192002c51b0026 0x260188d011626 0xc009801783a2 0x154180803e8033) (w 0x1341c283811626 0x49a006c203001a 0x3400986930712 0x6600980190006)))))) (q (q (q (q (q (w 0x3e00d800f00b1 0x20644188ba702e5 0x3c29080050f02 0x174400180010032) (w 0x2e145b9806e800b 0x407480d7031e 0x5c48981c10bf2 0x1400180010026)) (q (w 0x54006400383fa 0x5400b40058026 0x742002c013000a 0x484054400b8016) (w 0x2405b8001000a 0x2e001800b0026 0x404c858901fd 0x16001800b000a))) (q (q (w 0x242dd81d9016d 0x33c009807b0112 0x16a004c003000a 0x3cc5818b0702d6) (w 0x259435085bb17d6 0xd940678009015e 0xc00280b90026 0xc067875a8013)) (q (w 0xc07c80050012 0x26401c803a800b 0x17440018005014e 0x2fac03883508013) (w 0x16e40b584e71286 0x27408480d901c6 0x29c05e801306ca 0x1c2005c003000a)))) (q (q (q (w 0x273c583808d0b26 0xd9404c8b030b76 0x1405380bd0026 0x2405c80cf0006) (w 0x2620380030016 0x24057805d0131 0x19140018005014e 0x2ec2a180fc8017)) (q (w 0x38c02b80810312 0x3644a489431606 0x27405780bd0212 0x2405783350016) (w 0x40548005014e 0xe05880018006 0x9dc20382bf0021 0x1600089130006))) (q (q (w 0x332004c1fd0005 0xc00282751246 0x184003400b8002 0x9dc4b1825f003e) (w 0x4002800b04ea 0x1c0068008800f 0x412003c00b000a 0x1c13a80090002)) (q (w 0x522003c001000a 0xc4898033040e 0x18dc34786930746 0x9d43ad80030c6a) (w 0x1600380050002 0x6002800104a1 0x89510005 0x0))))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h43 h44 h50 h51 h52 h58 h59 h61 h63 h64 h110 h112 h114 h123 h125 h188
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u107 := (R u43 Z2170 43)
  have u46 := (R u110 Z2329 110)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u63 Z3211 63)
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2460678 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4006,(R u1 Z15 1),(R u1 Z15 1)⟩,Z995,(R Z1584 u127 127),Z2767⟩,⟨⟨(R u71 Z313 71),(R Z4094 u112 112),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1156 71),(R (R (R Z1825 u44 44) u52 52) u164 164),(R u123 Z3088 123)⟩,⟨(R (R Z553 u44 44) u140 140),(R u123 Z1355 123),Z2011,Z3469⟩,⟨Z735,(R (R Z1477 u89 89) u125 125),(R (R u110 Z2378 110) u112 112),Z3917⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4028,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1037,Z1628,(R u63 Z2808 63)⟩,⟨⟨(R u1 Z382 1),Z4120,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1200,(R Z1874 u5 5),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R Z602 u5 5),Z1384,(R u57 (R u43 Z2076 43) 57),Z3586⟩,⟨(R u1 Z800 1),Z1496,(R (R (R Z2433 u107 107) u112 112) u127 127),Z3942⟩⟩,⟨⟨⟨Z161,Z4049,Z161,Z161⟩,(R u6 Z1077 6),(R u65 Z1673 65),(R (R Z2857 u115 115) u127 127)⟩,⟨⟨Z442,Z4165,Z442,Z442⟩,Z1269,(R u6 Z1918 6),Z3319⟩,⟨(R u6 Z647 6),Z1405,(R u43 Z2185 43),Z3690⟩,⟨Z866,Z1518,Z2690,Z3962⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4072,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1122 7),(R Z1745 u114 114),Z2904⟩,⟨(R u43 Z484 43),(R (R Z1317 u89 89) u122 122),(R u7 Z1968 7),Z3384⟩,⟨(R u7 Z697 7),Z1424,(R (R (R Z2300 u46 46) u61 61) u173 173),Z3901⟩,⟨Z925,(R u63 Z1547 63),(R (R Z2748 u113 113) u125 125),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4011,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1001,Z1590,Z2777⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4100,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1174,Z1837,Z3098⟩,⟨Z565,(R u123 Z1367 123),Z2025,Z3488⟩,⟨Z751,Z1481,(R u63 Z2385 63),(R Z3923 u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4033,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1051 u69 69),Z1636,(R u63 Z2814 63)⟩,⟨⟨(R u65 Z399 65),Z4136,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1210,Z1881,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z616,Z1388,(R u57 Z2083 57),Z3610⟩,⟨(R u65 Z821 65),Z1502,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3947⟩⟩,⟨⟨⟨Z187,Z4054,Z187,Z187⟩,(R u70 Z1093 70),(R u50 Z1701 50),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z453,Z1277,(R u70 Z1938 70),Z3328⟩,⟨(R u70 Z667 70),Z1412,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3811⟩,⟨Z882,Z1523,(R (R Z2694 u114 114) u115 115),Z3970⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4077,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1129 7),(R u51 Z1752 51),Z2908⟩,⟨Z501,(R Z1321 u122 122),(R u7 Z1977 7),Z3390⟩,⟨(R u7 Z704 7),Z1431,(R u110 Z2306 110),Z3905⟩,⟨(R Z949 u115 115),(R u63 Z1553 63),Z2753,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4017,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1005,(R (R Z1610 u64 64) u160 160),Z2787⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4108,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1186,Z1846,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z575,Z1376,Z2043,Z3519⟩,⟨Z760,Z1486,(R u63 Z2390 63),Z3931⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4037,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1057,Z1640,(R u63 Z2820 63)⟩,⟨⟨Z424,(R Z4143 u112 112),Z424,Z424⟩,(R u57 Z1225 57),Z1890,Z3305⟩,⟨Z625,Z1392,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3633⟩,⟨Z845,Z1509,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3952⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4060,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1100 70),Z1715,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z463,(R (R Z1291 u58 58) u154 154),(R u110 (R u70 Z1946 70) 110),Z3359⟩,⟨(R u110 (R u70 Z674 70) 110),Z1416,Z2265,Z3823⟩,⟨Z898,Z1531,Z2700,Z3974⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4082 u112 112),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1142 71),Z1773,(R u57 Z2928 57)⟩,⟨(R Z522 u107 107),Z1334,(R u71 Z1993 71),Z3417⟩,⟨(R u71 Z720 71),(R (R Z1450 u61 61) u157 157),(R u110 Z2361 110),Z3909⟩,⟨(R Z972 u148 148),Z1563,(R u50 Z2758 50),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4021,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1028 u5 5),Z1618,(R Z2802 u114 114)⟩,⟨⟨(R u1 Z373 1),Z4114,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1191,Z1850,(R u110 Z3200 110)⟩,⟨Z580,Z1380,(R u57 (R u43 Z2067 43) 57),Z3550⟩,⟨(R Z789 u112 112),Z1491,(R u63 Z2396 63),Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4044,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1071 6),(R u1 Z1653 1),Z2835⟩,⟨⟨Z433,Z4159,Z433,Z433⟩,(R u57 Z1232 57),(R Z1901 u69 69),(R (R Z3314 u112 112) u127 127)⟩,⟨(R u6 Z635 6),Z1396,(R u110 Z2161 110),Z3665⟩,⟨Z856,Z1513,(R (R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59) u179 179),Z3956⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4065,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1113 7),Z1730,Z2896⟩,⟨Z474,(R (R Z1295 u58 58) u154 154),(R u110 (R u70 Z1951 70) 110),Z3376⟩,⟨Z686,Z1420,(R (R Z2272 u107 107) u112 112),Z3896⟩,⟨(R u51 Z907 51),(R u63 Z1538 63),(R (R (R Z2726 u49 49) u61 61) u181 181),Z3980⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4088,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1150 71),Z1806,Z3052⟩,⟨Z528,(R (R Z1346 u59 59) u155 155),(R u71 Z2002 71),Z3441⟩,⟨(R u71 Z727 71),Z1456,(R u110 Z2372 110),Z3913⟩,⟨Z978,Z1572,Z2762,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4007,(R u1 Z16 1),(R u1 Z16 1)⟩,Z998,(R Z1585 u127 127),Z2768⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4097,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1158,Z1828,Z3095⟩,⟨Z554,(R u123 Z1357 123),Z2016,Z3470⟩,⟨Z739,(R Z1478 u125 125),(R (R u110 Z2381 110) u112 112),Z3918⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4029,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1039,Z1629,Z2809⟩,⟨⟨(R u1 Z383 1),Z4121,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1202,(R Z1875 u5 5),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z609,Z1385,(R u57 (R u43 Z2078 43) 57),Z3598⟩,⟨(R u1 Z804 1),Z1497,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3944⟩⟩,⟨⟨⟨Z162,Z4050,Z162,Z162⟩,(R u70 Z1086 70),(R (R Z1687 u105 105) u113 113),(R (R Z2858 u115 115) u127 127)⟩,⟨Z443,Z1271,(R u6 Z1921 6),Z3320⟩,⟨(R u6 Z650 6),Z1406,(R u43 Z2188 43),Z3696⟩,⟨Z872,Z1519,Z2691,(R Z3963 u112 112)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4073,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1124 7),Z1746,Z2905⟩,⟨(R u43 Z490 43),(R (R Z1318 u89 89) u122 122),(R u7 Z1971 7),Z3385⟩,⟨(R u7 Z700 7),Z1426,(R (R (R Z2301 u46 46) u61 61) u173 173),Z3902⟩,⟨Z926,(R u63 Z1549 63),(R Z2750 u125 125),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4012,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1002,Z1593,Z2781⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4102,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1178,Z1838,(R Z3104 u122 122)⟩,⟨Z566,(R u123 Z1368 123),Z2028,Z3491⟩,⟨Z752,Z1482,(R u43 Z2387 43),(R Z3924 u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4034,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1053 u69 69),Z1637,(R u63 Z2815 63)⟩,⟨⟨(R u65 Z405 65),Z4137,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1213,Z1884,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨Z618,Z1389,Z2117,Z3611⟩,⟨(R u65 Z824 65),Z1505,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3948⟩⟩,⟨⟨⟨Z188,(R Z4055 u112 112),Z188,Z188⟩,(R u70 Z1095 70),(R u50 Z1705 50),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z457,Z1280,(R u110 (R u70 Z1940 70) 110),Z3351⟩,⟨(R u110 (R u70 Z668 70) 110),Z1413,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3813⟩,⟨(R Z894 u114 114),Z1525,(R (R Z2695 u114 114) u115 115),Z3971⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4078,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1130 7),(R u51 (R u43 Z1754 43) 51),Z2909⟩,⟨Z503,Z1322,(R u7 Z1978 7),Z3412⟩,⟨(R u7 Z706 7),Z1434,(R u110 Z2311 110),Z3906⟩,⟨(R Z950 u115 115),Z1555,(R u50 Z2754 50),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4018,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1022,(R (R Z1612 u64 64) u160 160),Z2788⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4109,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1187,Z1847,(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨Z577,Z1377,Z2049,Z3524⟩,⟨Z771,Z1487,(R u63 Z2392 63),Z3932⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4039,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1060 6),(R u1 Z1644 1),(R u63 Z2821 63)⟩,⟨⟨Z425,(R Z4144 u112 112),Z425,Z425⟩,(R u57 Z1226 57),Z1892,Z3308⟩,⟨(R Z627 u69 69),Z1393,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3635⟩,⟨Z847,Z1510,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3953⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4061,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1102 70),Z1720,Z2890⟩,⟨Z466,(R (R Z1292 u58 58) u154 154),(R u70 Z1947 70),Z3372⟩,⟨(R u70 Z676 70),Z1417,Z2269,Z3854⟩,⟨Z900,Z1533,Z2703,Z3975⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4085,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1144 71),(R (R Z1797 u107 107) u115 115),(R (R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R Z525 u107 107),Z1339,(R u71 Z1994 71),Z3422⟩,⟨(R u71 Z721 71),(R (R Z1451 u61 61) u157 157),(R u110 Z2362 110),Z3910⟩,⟨(R (R Z973 u52 52) u148 148),Z1565,(R u50 Z2759 50),Z3993⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4023,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1032,Z1620,(R Z2805 u114 114)⟩,⟨⟨(R u1 Z376 1),(R Z4115 u112 112),(R u1 Z376 1),(R u1 Z376 1)⟩,Z1194,Z1851,(R u110 Z3204 110)⟩,⟨Z590,Z1381,(R u57 Z2070 57),Z3555⟩,⟨Z792,Z1492,(R u63 Z2398 63),Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4045,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1073 6),(R u1 Z1655 1),Z2836⟩,⟨⟨Z434,Z4160,Z434,Z434⟩,(R u57 Z1234 57),Z1905,(R (R Z3315 u112 112) u127 127)⟩,⟨(R u6 Z638 6),Z1402,(R (R Z2167 u105 105) u122 122),Z3668⟩,⟨(R u50 Z858 50),Z1514,(R (R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59) u179 179),Z3957⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4066,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1116 7),(R Z1742 u114 114),Z2898⟩,⟨(R u43 Z478 43),Z1309,Z1958,Z3378⟩,⟨(R u7 Z691 7),Z1421,Z2276,Z3897⟩,⟨(R u51 Z913 51),(R u63 Z1541 63),Z2736,Z3981⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4090,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1152 71),Z1812,(R u123 Z3083 123)⟩,⟨Z538,(R (R Z1347 u59 59) u155 155),(R u71 Z2003 71),Z3443⟩,⟨(R u71 Z729 71),Z1457,(R u110 Z2374 110),Z3914⟩,⟨Z981,Z1581,(R u50 Z2764 50),(R Z3999 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4008,(R u1 Z17 1),(R u1 Z17 1)⟩,Z999,(R Z1586 u127 127),(R u50 Z2770 50)⟩,⟨⟨Z315,Z4098,Z315,Z315⟩,Z1163,Z1833,Z3096⟩,⟨Z557,Z1365,Z2019,Z3472⟩,⟨Z746,(R (R Z1479 u89 89) u125 125),Z2382,Z3921⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4030,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1045,Z1634,(R u63 (R u51 Z2811 51) 63)⟩,⟨⟨(R u1 Z385 1),(R Z4132 u112 112),(R u1 Z385 1),(R u1 Z385 1)⟩,Z1204,(R Z1876 u5 5),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z612,Z1386,(R u57 (R u43 Z2080 43) 57),Z3602⟩,⟨(R u1 Z806 1),Z1499,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3945⟩⟩,⟨⟨⟨Z163,Z4051,Z163,Z163⟩,(R u70 Z1089 70),Z1693,Z2859⟩,⟨Z450,Z1272,(R u6 Z1924 6),Z3321⟩,⟨(R u70 Z661 70),Z1407,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3756⟩,⟨Z873,Z1520,Z2692,(R Z3964 u112 112)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4074,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1126 7),(R u43 Z1748 43),Z2906⟩,⟨(R u43 Z493 43),(R (R Z1319 u89 89) u122 122),(R u7 Z1973 7),Z3386⟩,⟨(R u7 Z701 7),Z1428,(R (R Z2302 u61 61) u173 173),Z3903⟩,⟨Z929,(R u63 Z1550 63),(R (R Z2751 u113 113) u125 125),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4015,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1003,Z1595,Z2782⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4104,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1181,Z1839,Z3158⟩,⟨Z569,(R Z1369 u89 89),Z2034,Z3501⟩,⟨Z755,Z1484,(R u63 (R u43 Z2388 43) 63),Z3929⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4035,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1054 u69 69),Z1638,(R u63 (R u51 Z2817 51) 63)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4138,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1220 57),Z1886,Z3301⟩,⟨Z619,Z1390,Z2126,Z3613⟩,⟨(R u65 Z830 65),Z1506,(R u50 Z2560 50),Z3950⟩⟩,⟨⟨⟨Z189,Z4058,Z189,Z189⟩,(R u70 Z1097 70),(R u50 Z1707 50),(R (R Z2883 u64 64) u184 184)⟩,⟨Z459,Z1281,(R u70 Z1941 70),Z3352⟩,⟨(R u70 Z670 70),Z1414,Z2263,Z3816⟩,⟨(R Z895 u114 114),Z1526,(R (R Z2696 u114 114) u115 115),Z3972⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4079,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1132 u151 151),(R u51 (R u43 Z1760 43) 51),Z2910⟩,⟨Z506,Z1327,(R u71 Z1988 71),Z3413⟩,⟨(R u71 Z714 71),Z1439,(R (R Z2328 u105 105) u125 125),Z3907⟩,⟨Z951,Z1561,Z2755,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4019,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1025 u5 5),(R (R Z1613 u64 64) u160 160),Z2793⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4110,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1189,Z1848,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z578,Z1378,(R Z2059 u112 112),Z3545⟩,⟨Z777,Z1488,(R u63 (R u43 Z2394 43) 63),Z3933⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4040 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1063 6),(R u1 Z1647 1),(R u63 (R u51 Z2823 51) 63)⟩,⟨⟨Z428,(R Z4145 u112 112),Z428,Z428⟩,(R u57 Z1229 57),Z1895,(R (R Z3311 u112 112) u127 127)⟩,⟨(R Z628 u69 69),Z1394,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3641⟩,⟨(R u50 Z849 50),Z1511,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3954⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4063,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1103 70),Z1721,Z2892⟩,⟨Z469,(R (R Z1293 u58 58) u154 154),(R u110 (R u70 Z1949 70) 110),Z3373⟩,⟨(R u110 (R u70 Z677 70) 110),Z1418,(R (R Z2270 u107 107) u112 112),Z3866⟩,⟨(R u51 Z902 51),Z1534,(R (R (R Z2721 u49 49) u61 61) u181 181),Z3976⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4086,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1146 71),(R (R Z1798 u107 107) u115 115),(R u123 (R u121 Z3029 121) 123)⟩,⟨(R Z526 u107 107),(R (R Z1344 u59 59) u155 155),(R u71 Z1999 71),Z3425⟩,⟨(R u71 Z723 71),(R (R Z1453 u61 61) u157 157),(R u110 Z2363 110),Z3911⟩,⟨(R (R Z975 u52 52) u148 148),Z1566,(R u50 Z2760 50),Z3994⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4024 u112 112),Z35,Z35⟩,Z1034,Z1623,Z2806⟩,⟨⟨(R u1 Z377 1),Z4118,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1196,Z1852,(R (R Z3206 u122 122) u125 125)⟩,⟨Z599,Z1382,(R u57 Z2072 57),Z3557⟩,⟨(R u1 Z795 1),Z1493,(R u63 (R u43 Z2399 43) 63),Z3940⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4046,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1074 6),(R (R Z1661 u49 49) u161 161),(R (R Z2853 u115 115) u127 127)⟩,⟨⟨Z437,Z4162,Z437,Z437⟩,(R u57 Z1235 57),(R u6 Z1912 6),Z3317⟩,⟨(R u6 Z641 6),Z1403,(R u43 Z2181 43),Z3670⟩,⟨(R u50 Z860 50),Z1516,(R (R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59) u179 179),Z3958⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4068,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1118 7),(R Z1743 u114 114),Z2901⟩,⟨Z480,Z1312,(R u7 Z1965 7),Z3380⟩,⟨(R u7 Z694 7),Z1422,(R (R (R Z2297 u46 46) u61 61) u173 173),Z3898⟩,⟨(R u51 Z916 51),(R u63 Z1543 63),Z2742,Z3982⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4091,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1153 71),(R (R (R Z1823 u44 44) u52 52) u164 164),(R u123 Z3085 123)⟩,⟨(R (R Z550 u44 44) u140 140),(R (R Z1348 u59 59) u155 155),(R u71 Z2004 71),Z3445⟩,⟨(R u71 Z730 71),Z1468,(R (R u110 Z2376 110) u112 112),Z3915⟩,⟨Z990,(R Z1582 u127 127),(R u50 Z2765 50),(R Z4000 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4009,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1000,Z1587,(R u50 Z2771 50)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4099,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1168,Z1836,Z3097⟩,⟨Z560,(R u123 Z1366 123),Z2022,Z3473⟩,⟨Z749,(R (R Z1480 u89 89) u125 125),(R u43 Z2383 43),Z3922⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4032,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1048,Z1635,(R u51 Z2813 51)⟩,⟨⟨(R u65 Z396 65),Z4135,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1207,Z1879,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨Z613,Z1387,(R u57 Z2081 57),Z3603⟩,⟨(R (R Z814 u49 49) u145 145),Z1500,(R (R (R Z2459 u46 46) u64 64) u176 176),Z3946⟩⟩,⟨⟨⟨Z164,Z4052,Z164,Z164⟩,(R u70 Z1091 70),Z1698,Z2869⟩,⟨Z451,Z1275,(R u70 Z1935 70),Z3323⟩,⟨(R u70 Z664 70),Z1409,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3810⟩,⟨Z876,Z1522,Z2693,Z3969⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4075,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1127 7),(R u51 Z1749 51),Z2907⟩,⟨Z495,(R (R Z1320 u89 89) u122 122),(R u7 Z1976 7),Z3388⟩,⟨(R u7 Z703 7),Z1429,(R u110 Z2304 110),Z3904⟩,⟨(R Z947 u115 115),(R u63 Z1552 63),(R (R Z2752 u113 113) u125 125),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4016,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1004,(R (R Z1609 u64 64) u160 160),Z2783⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4105 u112 112),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1184,Z1841,(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨Z574,Z1375,Z2038,Z3505⟩,⟨Z758,Z1485,(R u43 Z2389 43),Z3930⟩⟩,⟨⟨⟨Z88,Z4036,Z88,Z88⟩,(R Z1056 u69 69),Z1639,(R u51 Z2819 51)⟩,⟨⟨Z421,(R Z4142 u112 112),Z421,Z421⟩,(R u57 Z1223 57),Z1889,Z3303⟩,⟨Z622,Z1391,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3632⟩,⟨(R (R Z840 u89 89) u113 113),Z1508,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3951⟩⟩,⟨⟨⟨Z190,Z4059,Z190,Z190⟩,(R u70 Z1099 70),(R u50 Z1710 50),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z460,Z1286,(R u70 Z1944 70),Z3353⟩,⟨(R u70 Z673 70),Z1415,Z2264,Z3817⟩,⟨(R Z896 u114 114),Z1528,(R (R Z2697 u114 114) u115 115),Z3973⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4081,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1139 71),(R u51 (R u43 Z1763 43) 51),Z2911⟩,⟨Z512,Z1333,(R u71 Z1991 71),Z3415⟩,⟨(R u71 Z717 71),Z1440,(R u110 Z2360 110),Z3908⟩,⟨Z952,Z1562,Z2757,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4020,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1027 u5 5),Z1617,Z2794⟩,⟨⟨(R u1 Z370 1),Z4111,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1190,Z1849,(R u110 Z3198 110)⟩,⟨Z579,Z1379,(R Z2061 u112 112),Z3546⟩,⟨(R Z787 u112 112),Z1490,(R u43 Z2395 43),Z3934⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4043,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1069 6),(R u1 Z1649 1),(R u63 (R u51 Z2824 51) 63)⟩,⟨⟨Z431,Z4158,Z431,Z431⟩,(R u57 Z1231 57),(R Z1900 u69 69),(R (R Z3313 u112 112) u127 127)⟩,⟨Z633,Z1395,(R u110 Z2154 110),Z3663⟩,⟨(R u50 Z854 50),Z1512,(R u51 Z2613 51),Z3955⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4064,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1105,Z1724,Z2893⟩,⟨Z472,(R (R Z1294 u58 58) u154 154),(R u70 Z1950 70),Z3375⟩,⟨(R u110 (R u70 Z679 70) 110),Z1419,(R (R Z2271 u107 107) u112 112),Z3868⟩,⟨(R u51 Z905 51),Z1535,(R (R (R Z2722 u49 49) u61 61) u181 181),Z3979⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4087,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1148 71),Z1799,(R (R u123 (R (R Z3050 u107 107) u115 115) 123) u127 127)⟩,⟨Z527,(R (R Z1345 u59 59) u155 155),(R u71 Z2000 71),Z3427⟩,⟨(R u71 Z726 71),(R (R Z1454 u61 61) u157 157),(R u110 Z2365 110),Z3912⟩,⟨(R (R Z977 u52 52) u148 148),Z1571,Z2761,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4027,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1035,Z1627,(R u51 Z2807 51)⟩,⟨⟨(R u1 Z379 1),Z4119,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1198,Z1869,(R u63 Z3231 63)⟩,⟨(R Z601 u5 5),Z1383,(R u57 Z2074 57),Z3582⟩,⟨(R u1 Z798 1),Z1494,(R u63 (R u43 Z2401 43) 63),Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4048,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1076 6),(R u65 Z1670 65),(R (R Z2854 u115 115) u127 127)⟩,⟨⟨Z440,Z4163,Z440,Z440⟩,Z1237,(R u6 Z1915 6),Z3318⟩,⟨(R u6 Z644 6),Z1404,(R u43 Z2183 43),Z3689⟩,⟨(R u50 Z863 50),Z1517,(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179),Z3961⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4069 u112 112),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1120 7),(R Z1744 u114 114),Z2903⟩,⟨(R u43 Z481 43),(R Z1316 u89 89),(R u7 Z1967 7),Z3382⟩,⟨(R u7 Z695 7),Z1423,(R (R (R Z2299 u46 46) u61 61) u173 173),Z3900⟩,⟨Z919,(R u63 Z1544 63),(R (R Z2747 u113 113) u125 125),Z3983⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4093,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1155 71),(R (R (R Z1824 u44 44) u52 52) u164 164),(R u123 Z3087 123)⟩,⟨(R (R Z551 u44 44) u140 140),Z1354,Z2005,Z3446⟩,⟨(R u71 Z732 71),(R (R Z1476 u89 89) u125 125),(R (R u110 Z2377 110) u112 112),Z3916⟩,⟨Z992,(R Z1583 u127 127),(R u50 Z2766 50),Z4005⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
