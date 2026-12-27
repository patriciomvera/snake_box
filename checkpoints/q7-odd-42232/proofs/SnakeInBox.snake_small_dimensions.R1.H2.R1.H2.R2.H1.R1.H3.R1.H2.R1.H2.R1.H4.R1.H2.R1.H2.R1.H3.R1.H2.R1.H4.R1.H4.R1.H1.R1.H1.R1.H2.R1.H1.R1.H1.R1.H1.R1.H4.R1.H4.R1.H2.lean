import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2456873 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (lf 56628540153895) (lf 17248542881) (lf 811043)) (node (node (lf 253959) (lf 16912449541) (lf 253959) (lf 253959)) (lf 1053944578930204834) (lf 110514274869385) (lf 7584194637)) (node (node (lf 12282175639) (lf 16912621692) (lf 12282175639) (lf 12282175639)) (lf 3691405347) (lf 1958095) (lf 141303419363561)) (node (node (lf 14832607389) (lf 123158724870216) (lf 14832607389) (lf 14832607389)) (lf 270248416591036442) (lf 120960977551514) (lf 17249050865))) (node (node (node (lf 873787397950718084) (lf 3195229) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875364007) (lf 6644342851) (lf 60480052543526)) (node (node (lf 1187857) (lf 12482723847) (lf 1187857) (lf 1187857)) (lf 15906250925) (lf 50033081278531) (lf 1080994218401956012)) (node (node (lf 88520954929301) (lf 98967321215016) (lf 88520954929301) (lf 88520954929301)) (lf 846777897163456660) (lf 123709085556937) (lf 811059)) (node (node (lf 1302679) (lf 128657491050586) (lf 1302679) (lf 1302679)) (lf 68723570810909) (lf 139103053766869) (lf 3211529))) (node (node (node (lf 1237127) (lf 1089543) (lf 1237127) (lf 1237127)) (lf 101716705222823) (lf 117111747322053) (lf 128108608430249)) (node (node (lf 5570256915) (lf 16644104312) (lf 5570256915) (lf 5570256915)) (lf 11879702695) (lf 5167996997) (lf 69826438324271)) (node (node (lf 10404224882845128286226) (lf 14228553780) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772813353) (lf 1777815) (lf 141303956185273)) (node (node (lf 8264866511433774596240) (lf 131957099724906) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9298010295745849426076) (lf 1843407) (lf 3277077))) (node (node (node (lf 368645) (lf 13422362629) (lf 368645) (lf 368645)) (lf 1400875) (lf 13893165251) (lf 131407546245291)) (node (node (lf 117108525703317) (lf 13422960712) (lf 117108525703317) (lf 117108525703317)) (lf 11216124826914660876304) (lf 15906611405) (lf 131407411994831)) (node (node (lf 4093878299) (lf 131953610063926) (lf 4093878299) (lf 4093878299)) (lf 101717107875993) (lf 136904298930377) (lf 8523726910)) (node (lf 3557105701) (lf 12819292319) (lf 6510313504) (lf 3195179)))) (node (node (node (node (lf 286739) (lf 3342661) (lf 286739) (lf 286739)) (lf 88858040197222780681601030) (lf 17248493745) (lf 7181459523)) (node (node (lf 647215) (lf 139271) (lf 647215) (lf 647215)) (lf 3288703013) (lf 128107132035269) (lf 8389501005)) (node (node (lf 12282224791) (lf 98966247473176) (lf 12282224791) (lf 12282224791)) (lf 33538661834789) (lf 62128917192783) (lf 141303419347121)) (node (node (lf 4228128799) (lf 138551887888456) (lf 4228128799) (lf 4228128799)) (lf 104466222637226) (lf 53332555816989) (lf 17249018081))) (node (node (node (lf 303109) (lf 3318163) (lf 303109) (lf 303109)) (lf 8486322024707362447494) (lf 13356277955) (lf 131407143297191)) (node (node (lf 663569) (lf 1736711) (lf 663569) (lf 663569)) (lf 8707709976289488486564) (lf 129206509478091) (lf 69826572574827)) (node (node (lf 101715631349911) (lf 14228455464) (lf 101715631349911) (lf 101715631349911)) (lf 34638307581975) (lf 8265082710607389065360) (lf 2040021)) (node (node (lf 53328528777241) (lf 139652607492186) (lf 53328528777241) (lf 53328528777241)) (lf 12685107373) (lf 123709890928845) (lf 3244301))) (node (node (node (lf 40134926082057) (lf 1089553) (lf 40134926082057) (lf 40134926082057)) (lf 128104447402121) (lf 954875284611965060) (lf 136904835670185)) (node (node (lf 10403111059) (lf 17046757502) (lf 10403111059) (lf 10403111059)) (lf 12819226795) (lf 7315529805) (lf 110621361578709332567638062)) (node (node (lf 120407194837147) (lf 128654940913716) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136281) (lf 15101272277) (lf 68726792364093)) (node (node (lf 2886000675) (lf 136355548954736) (lf 2886000675) (lf 2886000675)) (lf 69823216705591) (lf 17114603679) (lf 3195163))) (node (node (node (lf 9887797121271134814212) (lf 14630469637) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 10994736881380318609451) (lf 8486430125394151096454) (lf 1071986469458493610)) (node (node (lf 7822230220957885309060) (lf 14630920282) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 132503030849705) (lf 7449747535) (lf 140203773452495)) (node (node (lf 6241394717) (lf 109963645616186) (lf 6241394717) (lf 6241394717)) (lf 12416622745) (lf 1794139) (lf 17249067199)) (node (lf 99517413499043) (lf 105015911309487) (lf 17248821469) (lf 3211569)))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 1335429) (lf 1335429)) (lf 100616656707747) (lf 1153025970829459616) (lf 6644342821)) (node (node (lf 1695889) (lf 10200743943) (lf 1695889) (lf 1695889)) (lf 7315234853) (lf 8560262142083443769540) (lf 132507057873101)) (node (node (lf 13745439023113) (lf 119856968712216) (lf 13745439023113) (lf 13745439023113)) (lf 270246767524986916) (lf 62128917192777) (lf 132506789224625)) (node (node (lf 10805829787) (lf 15436775526) (lf 10805829787) (lf 10805829787)) (lf 104466155389082) (lf 68725987057693) (lf 3187075))) (node (node (node (lf 1351813) (lf 3285391) (lf 1351813) (lf 1351813)) (lf 2066251531580122365960) (lf 1613893) (lf 127558852591782)) (node (node (lf 1712273) (lf 15033491552) (lf 1712273) (lf 1712273)) (lf 4228259887) (lf 120410416439491) (lf 62129856897103)) (node (node (lf 7969822190145161576596) (lf 128654135607336) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107859607) (lf 6107586627) (lf 1745077)) (node (node (lf 123705863954589) (lf 136354475212896) (lf 123705863954589) (lf 123705863954589)) (lf 103916399665309) (lf 139103322218653) (lf 3162383))) (node (node (node (lf 110512261243017) (lf 11274616837) (lf 110512261243017) (lf 110512261243017)) (lf 128105521225897) (lf 56630151012419) (lf 1117024664621220008)) (node (node (lf 29139004497941) (lf 11275477032) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 14027432139) (lf 132507192090831)) (node (node (lf 120407194820755) (lf 139650057355316) (lf 120407194820755) (lf 120407194820755)) (lf 66524279021593) (lf 15101272265) (lf 68726725247036)) (node (node (lf 11476967587) (lf 139654620758136) (lf 11476967587) (lf 11476967587)) (lf 69823216672799) (lf 17114554575) (lf 3277089))) (node (node (node (lf 1286277) (lf 15435874309) (lf 1286277) (lf 1286277)) (lf 129204227498147) (lf 44535120453641) (lf 7584194667)) (node (node (lf 30238650327059) (lf 15436226662) (lf 30238650327059) (lf 30238650327059)) (lf 16174686381) (lf 14027448519) (lf 8855513644349823500462)) (node (node (lf 10805813403) (lf 126456320278586) (lf 10805813403) (lf 10805813403)) (lf 16711622809) (lf 50583642456090) (lf 17249067261)) (node (lf 810740302977712260) (lf 140200551833775) (lf 123709890961617) (lf 3178813)))) (node (node (node (node (lf 1597575) (lf 3162451) (lf 1597575) (lf 1597575)) (lf 127005875314855) (lf 1597507) (lf 6577225764)) (node (node (lf 1433759) (lf 12080021511) (lf 1433759) (lf 1433759)) (lf 12684992683) (lf 8560262142083443769480) (lf 139104396091597)) (node (node (lf 252219172996694036) (lf 131951596797976) (lf 252219172996694036) (lf 252219172996694036)) (lf 270246767524872212) (lf 114912858317001) (lf 9445818464107209818288)) (node (node (lf 10671579287) (lf 16913170556) (lf 10671579287) (lf 10671579287)) (lf 68723570860085) (lf 123709890978005) (lf 3252619))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (lf 252227970163572744) (lf 11953832472922519257092) (lf 132506789404873)) (node (node (lf 3422724115) (lf 15704580202) (lf 3422724115) (lf 3422724115)) (lf 4228243495) (lf 981897982156300482) (lf 69826438324327)) (node (node (lf 1269787) (lf 139649252048936) (lf 1269787) (lf 1269787)) (lf 101167352037526) (lf 14832804037) (lf 17249018073)) (node (node (lf 10805813401) (lf 131956831289446) (lf 10805813401) (lf 10805813401)) (lf 12685058205) (lf 1843419) (lf 3293455))) (node (node (node (lf 237585) (lf 12214255621) (lf 237585) (lf 237585)) (lf 8560081976655523119240) (lf 127007083520195) (lf 495455339820105770)) (node (node (lf 86321931657363) (lf 12215001142) (lf 86321931657363) (lf 86321931657363)) (lf 62125695672361) (lf 14832771277) (lf 132507192058031)) (node (node (lf 981871590655615122) (lf 119858981978166) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107974297) (lf 14564270233) (lf 16980484285)) (node (lf 29139809902627) (lf 12819325103) (lf 1144037465285836958) (lf 3211559))) (node (node (node (lf 918828892453732484) (lf 16107044869) (lf 918828892453732484) (lf 918828892453732484)) (lf 129205167055019) (lf 40136872591368) (lf 7315742765)) (node (node (lf 100615582834835) (lf 16107315312) (lf 100615582834835) (lf 100615582834835)) (lf 3959857203) (lf 1695947) (lf 62129789829200)) (node (node (lf 12684894365) (lf 138550948364346) (lf 12684894365) (lf 12684894365)) (lf 34638710399019) (lf 14832853195) (lf 17249067249)) (node (lf 30239321546787) (lf 12819341489) (lf 9445746396616225063072) (lf 3162431))))) (node (node (node (node (node (lf 548869) (lf 3178821) (lf 548869) (lf 548869)) (lf 56628003266595) (lf 17248526521) (lf 7181492323)) (node (node (lf 647175) (lf 16912523388) (lf 647175) (lf 647175)) (lf 1417261) (lf 114912455614601) (lf 7584194605)) (node (node (lf 100615985488019) (lf 17046683665) (lf 100615985488019) (lf 100615985488019)) (lf 3691405331) (lf 1712209) (lf 132507191877809)) (node (node (lf 8117414157133615939732) (lf 126457259802696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 279255615845777434) (lf 1810525) (lf 17249050849))) (node (node (node (lf 1089541) (lf 3244381) (lf 1089541) (lf 1089541)) (lf 6715398561535624495238) (lf 5570617411) (lf 56631426072614)) (node (node (lf 139273) (lf 12483354682) (lf 139273) (lf 139273)) (lf 12684992677) (lf 58829979607107) (lf 1135039063399170220)) (node (node (lf 84122774184073) (lf 100066832859176) (lf 84122774184073) (lf 84122774184073)) (lf 1499191) (lf 132505178579145) (lf 679987)) (node (node (lf 1564831) (lf 131956025983066) (lf 1564831) (lf 1564831)) (lf 11658617006051033448476) (lf 121510733455517) (lf 3227913))) (node (node (node (lf 1368199) (lf 1106053) (lf 1368199) (lf 1368199)) (lf 97318121824393) (lf 918844288368394372) (lf 136905372803273)) (node (node (lf 3025491222364862709779) (lf 16912449543) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12819243183) (lf 6241755211) (lf 69826438291535)) (node (node (lf 10404368998033204142098) (lf 119858847760436) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772813337) (lf 14564253847) (lf 136904835801273)) (node (node (lf 1335331) (lf 136355146301546) (lf 1335331) (lf 1335331)) (lf 1564735) (lf 2089185) (lf 3211543))) (node (node (node (lf 368669) (lf 13422862408) (lf 368669) (lf 368669)) (lf 58827831894059) (lf 127007486173379) (lf 130307900137643)) (node (node (lf 117110136316053) (lf 1736721) (lf 117110136316053) (lf 117110136316053)) (lf 11879702701) (lf 8707854109071898132676) (lf 131407411994799)) (node (node (lf 6241361947) (lf 136351656640566) (lf 6241361947) (lf 6241361947)) (lf 136901614297257) (lf 123709622395033) (lf 1040446)) (node (lf 3557138469) (lf 17114325175) (lf 53332488618016) (lf 3244331)))) (node (node (node (node (lf 548899) (lf 3211591) (lf 548899) (lf 548899)) (lf 88859811084653856798556166) (lf 17248428193) (lf 7181459491)) (node (node (lf 9961593105864873607174) (lf 1187847) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4094042157) (lf 128107668906181) (lf 8389500973)) (node (node (lf 6715326495144419672198) (lf 100065759117336) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 33538930286629) (lf 53331750395977) (lf 132507057660081)) (node (node (lf 2080595991) (lf 139651399532616) (lf 2080595991) (lf 2080595991)) (lf 104466222637210) (lf 68725718605901) (lf 17248952545))) (node (node (node (lf 565253) (lf 3342701) (lf 565253) (lf 565253)) (lf 8486322024707295297670) (lf 13624713411) (lf 130857454854342)) (node (node (lf 1187977) (lf 1736839) (lf 1187977) (lf 1187977)) (lf 1433647) (lf 120410282221763) (lf 62129856929871)) (node (node (lf 88520954912905) (lf 119858042454056) (lf 88520954912905) (lf 88520954912905)) (lf 279253966913945638) (lf 8855378520966094717072) (lf 2039989)) (node (node (lf 10625473221738958618640) (lf 126458870415456) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12685107357) (lf 139103322218709) (lf 3260685))) (node (node (node (lf 79790579942186610048679940) (lf 1187973) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 97318121808009) (lf 1630279) (lf 1117024664621465800)) (node (node (lf 84672462880915) (lf 10200743953) (lf 84672462880915) (lf 84672462880915)) (lf 16040452267) (lf 6241755205) (lf 110621361574202983892762670)) (node (node (lf 102814874558611) (lf 131953475846196) (lf 102814874558611) (lf 102814874558611)) (lf 31339638497305) (lf 14564368585) (lf 8389492828)) (node (node (lf 3422871587) (lf 138554572243056) (lf 3422871587) (lf 3422871587)) (lf 69823216705583) (lf 1794255) (lf 3277083))) (node (node (node (lf 1286289) (lf 14630821978) (lf 1286289) (lf 1286289)) (lf 102816082665643) (lf 1646665) (lf 129758144315562)) (node (node (lf 1237015) (lf 15033171985) (lf 1237015) (lf 1237015)) (lf 16174686383) (lf 7449731147) (lf 140203773452463)) (node (node (lf 4093878293) (lf 14228602938) (lf 4093878293) (lf 4093878293)) (lf 16711622837) (lf 51133398278219) (lf 17114718399)) (node (lf 99517413531813) (lf 105015911309471) (lf 15101304993) (lf 3244337)))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (lf 127004935774371) (lf 1153025970829394080) (lf 7315431461)) (node (node (lf 1302663) (lf 10201653272) (lf 1302663) (lf 1302663)) (lf 7315365933) (lf 7969930299079227113608) (lf 132507057873069)) (node (node (lf 18143619768329) (lf 123155503644696) (lf 18143619768329) (lf 18143619768329)) (lf 270246767524986900) (lf 101553310987325458780586000) (lf 9445818464107210014928)) (node (node (lf 10805829783) (lf 15705210986) (lf 10805829783) (lf 10805829783)) (lf 1548349) (lf 12839366271999406604316) (lf 3195139))) (node (node (node (lf 1613957) (lf 3309935) (lf 1613957) (lf 1613957)) (lf 252227970163589156) (lf 4899512387) (lf 1071984270166769830)) (node (node (lf 1204243) (lf 15435874311) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 129206509461699) (lf 62129856897071)) (node (node (lf 7969822186296669536392) (lf 131952670539816) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015642742935) (lf 6107586579) (lf 138555109834932)) (node (node (lf 10805829785) (lf 138553498501216) (lf 10805829785) (lf 10805829785)) (lf 139100906021037) (lf 9298167940976811278492) (lf 3211535))) (node (node (node (lf 6198790635083801870468) (lf 11275378728) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128104984289417) (lf 12027628456416746422278) (lf 1925227)) (node (node (lf 10182728842672787832836) (lf 12080021521) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 8781505959783715651750) (lf 13758980293) (lf 132507192090799)) (node (node (lf 120409073901723) (lf 102266795671606) (lf 120409073901723) (lf 120409073901723)) (lf 11511308765289750265880) (lf 16711950553) (lf 68726725247036)) (node (node (lf 11476983971) (lf 139654889193596) (lf 11476983971) (lf 11476983971)) (lf 11732412989545260630046) (lf 17114554527) (lf 3195173))) (node (node (node (lf 1417373) (lf 15436128358) (lf 1417373) (lf 1417373)) (lf 129205167038635) (lf 44535120437257) (lf 68727060930667)) (node (node (lf 10256524826167014998022) (lf 15704342545) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 16174686377) (lf 1712335) (lf 9372026984762365821102)) (node (node (lf 10537361557) (lf 128655343566906) (lf 10537361557) (lf 10537361557)) (lf 136901614182553) (lf 50583642390554) (lf 141304358969585)) (node (lf 810742502000967812) (lf 140200551833759) (lf 123709890961569) (lf 3195197)))) (node (node (node (node (lf 1335443) (lf 3227987) (lf 1335443) (lf 1335443)) (lf 100617059360931) (lf 4765294659) (lf 7248314404)) (node (node (lf 1695903) (lf 12080701492) (lf 1695903) (lf 1695903)) (lf 15906218155) (lf 8560262142083443753096) (lf 139104396091565)) (node (node (lf 252215324504653832) (lf 136349643374616) (lf 252215324504653832) (lf 252215324504653832)) (lf 12416622757) (lf 123709085573325) (lf 9445818464106941382832)) (node (node (lf 12819095707) (lf 17047388286) (lf 12819095707) (lf 12819095707)) (lf 68723570860077) (lf 123709890977997) (lf 3326211))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (lf 97318121824421) (lf 112713432342723) (lf 132506789404841)) (node (node (lf 5570207763) (lf 16107044871) (lf 5570207763) (lf 5570207763)) (lf 7449468967) (lf 1053955576194228418) (lf 61030076833871)) (node (node (lf 50031738724379) (lf 100067638165556) (lf 50031738724379) (lf 50031738724379)) (lf 855785096552431766) (lf 14295802005) (lf 16712016089)) (node (node (lf 123705863938201) (lf 136354877866086) (lf 123705863938201) (lf 123705863938201)) (lf 16980091061) (lf 15101288655) (lf 3326223))) (node (node (node (lf 368657) (lf 12214902838) (lf 368657) (lf 368657)) (lf 8560118005452542083208) (lf 13893181639) (lf 486447590205374506)) (node (node (lf 99516071190675) (lf 12482723857) (lf 99516071190675) (lf 99516071190675)) (lf 11215841098488869093392) (lf 15906513101) (lf 140203907735759)) (node (node (lf 981886983952629915) (lf 123157516910646) (lf 981886983952629915) (lf 981886983952629915)) (lf 12416639145) (lf 16711884953) (lf 1153060608667254972)) (node (lf 3557072931) (lf 12819325087) (lf 1843297) (lf 3227943))) (node (node (node (lf 253969) (lf 16107217008) (lf 253969) (lf 253969)) (lf 129205167022243) (lf 43985364631560) (lf 68726792478797)) (node (node (lf 10268893331) (lf 16643981329) (lf 10268893331) (lf 10268893331)) (lf 3557187619) (lf 16040714443) (lf 62129789829168)) (node (node (lf 14832378013) (lf 139650460008506) (lf 14832378013) (lf 14832378013)) (lf 34638710399003) (lf 14832853147) (lf 17249067233)) (node (lf 56627600613411) (lf 12819308721) (lf 843875) (lf 3211583))))) (node (node (node (node (node (lf 155655) (lf 3195205) (lf 155655) (lf 155655)) (lf 56628540137507) (lf 17248526513) (lf 6913024067)) (node (node (lf 385055) (lf 17046683653) (lf 385055) (lf 385055)) (lf 3288703019) (lf 128107668906183) (lf 68727060930637)) (node (node (lf 10671546515) (lf 17046839422) (lf 10671546515) (lf 10671546515)) (lf 1482805) (lf 53331750412361) (lf 141303419347177)) (node (node (lf 1302559) (lf 128656283091016) (lf 1302559) (lf 1302559)) (lf 103916399583387) (lf 53332555817037) (lf 141303956250849))) (node (node (node (lf 73733) (lf 3277149) (lf 73733) (lf 73733)) (lf 8486285992611741450374) (lf 5570650179) (lf 131407277777095)) (node (node (lf 270353) (lf 13422362631) (lf 270353) (lf 270353)) (lf 15906218149) (lf 12175256455500821782594) (lf 1957999)) (node (node (lf 101715094462613) (lf 102265856147496) (lf 101715094462613) (lf 101715094462613)) (lf 34638441930791) (lf 132506252353741) (lf 6577340466)) (node (node (lf 1318945) (lf 136354072559706) (lf 1318945) (lf 1318945)) (lf 11658900734477227884572) (lf 139103053766861) (lf 3178765))) (node (node (node (lf 1630343) (lf 139269) (lf 1630343) (lf 1630343)) (lf 128104984289447) (lf 954873085387358340) (lf 136905372803241)) (node (node (lf 10134659219) (lf 16912539772) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 7315497035) (lf 69826438291503)) (node (node (lf 10404369013426501156891) (lf 123157382692916) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 66524279136309) (lf 1630359) (lf 1153058409375531192)) (node (node (lf 2617548835) (lf 138554169589866) (lf 2617548835) (lf 2617548835)) (lf 34638576148527) (lf 1843359) (lf 3277079))) (node (node (node (lf 630813) (lf 1736709) (lf 630813) (lf 630813)) (lf 10994520702001000833058) (lf 15503777987) (lf 130857723322570)) (node (node (lf 6641530511650192507012) (lf 1736849) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030849709) (lf 1695823) (lf 140203773485263)) (node (node (lf 2214830101) (lf 138550679928886) (lf 2214830101) (lf 2214830101)) (lf 136901614297241) (lf 136904298930329) (lf 8523726910)) (node (lf 88253503491431971867082756) (lf 17114325167) (lf 6510215200) (lf 3309867)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227975) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811120685952352403462) (lf 855787295642878112) (lf 7315677253)) (node (node (lf 1302673) (lf 1105937) (lf 1302673) (lf 1302673)) (lf 7315267629) (lf 128106595131529) (lf 110016824881924623630434348)) (node (node (lf 1253401) (lf 102264782405656) (lf 1253401) (lf 1253401)) (lf 33538930286613) (lf 62127843418185) (lf 141303419314385)) (node (node (lf 4228112411) (lf 14631469146) (lf 4228112411) (lf 4228112411)) (lf 855787295844155546) (lf 68725718605853) (lf 9482770506747171700960))) (node (node (node (lf 1122437) (lf 3162479) (lf 1122437) (lf 1122437)) (lf 1384489) (lf 13624729795) (lf 130857454854310)) (node (node (lf 1319057) (lf 14630838362) (lf 1319057) (lf 1319057)) (lf 3288719403) (lf 129206375243971) (lf 62129856929839)) (node (node (lf 6789122479188201341064) (lf 123156577386536) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 279253966913945622) (lf 8855446076609906966672) (lf 2072789)) (node (node (lf 10625756950164884652048) (lf 128657893703776) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 16980091067) (lf 123709890928797) (lf 3293453))) (node (node (node (lf 79791760533807327459983364) (lf 10200743941) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128104984289445) (lf 56629748359235) (lf 1117024664621465768)) (node (node (lf 1220629) (lf 10201735192) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 7315497029) (lf 132507192090855)) (node (node (lf 120409073885339) (lf 136351522422836) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119913) (lf 16711885013) (lf 8389492796)) (node (node (lf 3615787041520735256611) (lf 139654083887216) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 69823216705567) (lf 2089179) (lf 3178785))) (node (node (node (lf 1417361) (lf 15033171973) (lf 1417361) (lf 1417361)) (lf 129204361732267) (lf 44535120453701) (lf 130857655943338)) (node (node (lf 30238247673875) (lf 15033573472) (lf 30238247673875) (lf 30238247673875)) (lf 11879686313) (lf 7449731143) (lf 9372026984762366017742)) (node (node (lf 6241361941) (lf 119859250413626) (lf 6241361941) (lf 6241361941)) (lf 12416524441) (lf 51133398278171) (lf 140754603065534)) (node (lf 6641602578041397330052) (lf 140200551866551) (lf 15101206689) (lf 3309873)))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 1153025970560958624) (lf 7248560196)) (node (node (lf 1433735) (lf 11274616839) (lf 1433735) (lf 1433735)) (lf 11879686315) (lf 8560226109437932765320) (lf 139104127639757)) (node (node (lf 18143619751945) (lf 126454038577176) (lf 18143619751945) (lf 18143619751945)) (lf 252230719546621972) (lf 101553901283135817486237712) (lf 9445818464107210014896)) (node (node (lf 12819112095) (lf 16107864176) (lf 12819112095) (lf 12819112095)) (lf 33539064504365) (lf 12839492372788972978204) (lf 3219847))) (node (node (node (lf 1105927) (lf 3342703) (lf 1105927) (lf 1105927)) (lf 252224121671548936) (lf 5167947843) (lf 130857387475110)) (node (node (lf 1543675923) (lf 15436144742) (lf 1543675923) (lf 1543675923)) (lf 4228243499) (lf 129207314800843) (lf 69826572574799)) (node (node (lf 7969822190145161576584) (lf 136350717116456) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104465954168998) (lf 1522266157645053970) (lf 2039929)) (node (node (lf 123705863954585) (lf 139653010145376) (lf 123705863954585) (lf 123705863954585)) (lf 139100906021021) (lf 9298154428528259072156) (lf 3244303))) (node (node (node (lf 7379382255801213173892) (lf 12080021509) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 6789194545579406164104) (lf 12027736546106338197510) (lf 61030211084363)) (node (node (lf 10182836931262867980292) (lf 12080783412) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1450033) (lf 15906480331) (lf 140203907735783)) (node (node (lf 120409073868947) (lf 109963377180726) (lf 120409073868947) (lf 120409073868947)) (lf 12416639157) (lf 15101272217) (lf 17249050861)) (node (lf 93469629776035) (lf 11732696719070832476190) (lf 2089167) (lf 3227941))) (node (node (node (lf 1679517) (lf 15704342533) (lf 1679517) (lf 1679517)) (lf 102816082649251) (lf 43985364631620) (lf 8389501035)) (node (node (lf 10256632915856606773254) (lf 15704662122) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 8855234388183685070992) (lf 16040730831) (lf 9372026984762097385646)) (node (node (lf 12684861595) (lf 131953878499386) (lf 12684861595) (lf 12684861595)) (lf 9150418326558640242840) (lf 414381199000682522) (lf 17249067257)) (node (lf 810742502202318980) (lf 9371806279240076607646) (lf 123709890896033) (lf 3277117)))) (node (node (node (node (lf 1597587) (lf 3277139) (lf 1597587) (lf 1597587)) (lf 127005338427555) (lf 5033730115) (lf 1892455)) (node (node (lf 1695919) (lf 12214255623) (lf 1695919) (lf 1695919)) (lf 11879686309) (lf 1663051) (lf 1135039063399416012)) (node (node (lf 252219172996694024) (lf 138548666662936) (lf 252219172996694024) (lf 252219172996694024)) (lf 103915996881045) (lf 132505178595529) (lf 9445818463007429755056)) (node (node (lf 1302683) (lf 123159932829786) (lf 1302683) (lf 1302683)) (lf 68723570860061) (lf 139103322218715) (lf 3350935))) (node (node (node (lf 581639) (lf 57349) (lf 581639) (lf 581639)) (lf 101716168335525) (lf 117111478853827) (lf 136904835915977)) (node (node (lf 1812127763) (lf 16107233392) (lf 1812127763) (lf 1812127763)) (lf 7449600047) (lf 1053962173398221003) (lf 61030076833839)) (node (node (lf 50031738740763) (lf 102266661453876) (lf 50031738740763) (lf 50031738740763)) (lf 104465886920854) (lf 990910679573102740) (lf 16712016057)) (node (node (lf 15100813469) (lf 138553901154406) (lf 15100813469) (lf 15100813469)) (lf 16980091053) (lf 17114603739) (lf 3195157))) (node (node (node (lf 630801) (lf 12482723845) (lf 630801) (lf 630801)) (lf 8560118009301034123400) (lf 127007486189767) (lf 495454789460115498)) (node (node (lf 117108257235091) (lf 12483436602) (lf 117108257235091) (lf 117108257235091)) (lf 91882494582086001678942224) (lf 14832738501) (lf 140203907735727)) (node (node (lf 1286173) (lf 126456051843126) (lf 1286173) (lf 1286173)) (lf 12416639129) (lf 123709622493385) (lf 2089087)) (node (lf 29140078370853) (lf 17114325179) (lf 53332555735073) (lf 3309863))) (node (node (node (lf 385041) (lf 16643981317) (lf 385041) (lf 385041)) (lf 837765199746654370) (lf 43985364615176) (lf 68726792478765)) (node (node (lf 100615985504407) (lf 16644186232) (lf 100615985504407) (lf 100615985504407)) (lf 3557187603) (lf 1695943) (lf 62129789599792)) (node (node (lf 12684861589) (lf 14228717640) (lf 12684861589) (lf 12684861589)) (lf 279256166205636650) (lf 121510733373595) (lf 17249050873)) (node (lf 30239724216359) (lf 17248542905) (lf 876643) (lf 3277119))))) (node (node (node (node (node (lf 286727) (lf 3227973) (lf 286727) (lf 286727)) (lf 56628540203047) (lf 17248526497) (lf 6913024035)) (node (node (lf 647199) (lf 17046741118) (lf 647199) (lf 647199)) (lf 3020251173) (lf 128106595147913) (lf 68727060930605)) (node (node (lf 12282159251) (lf 92369177608216) (lf 12282159251) (lf 12282159251)) (lf 33538930286643) (lf 62127843434569) (lf 132507057856689)) (node (node (lf 2214846487) (lf 136352864600136) (lf 2214846487) (lf 2214846487)) (lf 105015911211163) (lf 68725987057755) (lf 17249018097))) (node (node (node (lf 172037) (lf 3342685) (lf 172037) (lf 172037)) (lf 8486322021408760414342) (lf 3615931174303144902723) (lf 128108608413863)) (node (node (lf 401425) (lf 13422878792) (lf 401425) (lf 401425)) (lf 15906349229) (lf 12175328513094859710530) (lf 62129856929895)) (node (node (lf 88520954929289) (lf 109962437656616) (lf 88520954929289) (lf 88520954929289)) (lf 34638307680295) (lf 132506252353737) (lf 2072825)) (node (node (lf 53328528793625) (lf 138553095848026) (lf 53328528793625) (lf 53328528793625)) (lf 12685107381) (lf 139103053766813) (lf 3195149))) (node (node (node (lf 1122313) (lf 1187845) (lf 1122313) (lf 1122313)) (lf 128105521160359) (lf 954875284410613892) (lf 132506789159081)) (node (node (lf 10403094675) (lf 17046683655) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 6241787981) (lf 110620845065368920025317422)) (node (node (lf 102815008792731) (lf 126455917625396) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136297) (lf 14497136790) (lf 2072701)) (node (node (lf 2885984291) (lf 139653681234026) (lf 2885984291) (lf 2885984291)) (lf 34638576148511) (lf 17114603727) (lf 3162395))) (node (node (node (lf 630829) (lf 1736837) (lf 630829) (lf 630829)) (lf 10994736874783114616866) (lf 15503843527) (lf 130857723322538)) (node (node (lf 7822230220957683957892) (lf 14630469649) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879702697) (lf 5436465223) (lf 140203773485231)) (node (node (lf 4093911069) (lf 139650191573046) (lf 4093911069) (lf 4093911069)) (lf 12416622761) (lf 136903761928345) (lf 17249067247)) (node (lf 99517145063587) (lf 17114325151) (lf 53332488618016) (lf 3178801)))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (lf 96218610196643) (lf 1153025970829459632) (lf 7315677221)) (node (node (lf 1433745) (lf 1187975) (lf 1433745) (lf 1433745)) (lf 4094009381) (lf 128107132035209) (lf 139104396091627)) (node (node (lf 18143619768341) (lf 14228324376) (lf 18143619768341) (lf 18143619768341)) (lf 33538661720085) (lf 62128917192781) (lf 141303419314353)) (node (node (lf 4228112407) (lf 15034122336) (lf 4228112407) (lf 4228112407)) (lf 103366643761306) (lf 68725987057741) (lf 3162371))) (node (node (node (lf 1220741) (lf 3211631) (lf 1220741) (lf 1220741)) (lf 26940786663461) (lf 111063963566275) (lf 1071984270166769830)) (node (node (lf 1450129) (lf 15033171975) (lf 1450129) (lf 1450129)) (lf 3288719399) (lf 129207314784459) (lf 69826572574823)) (node (node (lf 7969714099905612644488) (lf 126455112319016) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 252231819058266134) (lf 8855446076609906933904) (lf 2072757)) (node (node (lf 10805829789) (lf 131956428636256) (lf 10805829789) (lf 10805829789)) (lf 103916399665325) (lf 139103322218701) (lf 3326221))) (node (node (node (lf 79791760605864921497911300) (lf 10201636888) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128105521160357) (lf 56630151028807) (lf 1117020816129196200)) (node (node (lf 29138736029715) (lf 11274616849) (lf 29138736029715) (lf 29138736029715)) (lf 16040452263) (lf 7315628109) (lf 140203907735787)) (node (node (lf 102815008776339) (lf 138550545711156) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119897) (lf 14564368537) (lf 8389361724)) (node (node (lf 11208532131) (lf 138555109113976) (lf 11208532131) (lf 11208532131)) (lf 69823216672815) (lf 1794207) (lf 3211553))) (node (node (node (lf 1679505) (lf 15033475168) (lf 1679505) (lf 1679505)) (lf 102815948431523) (lf 40136939708425) (lf 1941613)) (node (node (lf 30238650343447) (lf 15435874321) (lf 30238650343447) (lf 30238650343447)) (lf 132503030833321) (lf 14027448523) (lf 9372026984762366017710)) (node (node (lf 6241624093) (lf 123157785346106) (lf 6241624093) (lf 6241624093)) (lf 16711622825) (lf 50583642456138) (lf 141304359002353)) (node (lf 774711505958748292) (lf 140200551866543) (lf 17248821409) (lf 3277113)))) (node (node (node (node (lf 1335431) (lf 3342673) (lf 1335431) (lf 1335431)) (lf 127005338443943) (lf 1153024871049330848) (lf 7248560164)) (node (node (lf 1695879) (lf 11275395112) (lf 1695879) (lf 1695879)) (lf 11611234469) (lf 8560262138234951729288) (lf 139104127639725)) (node (node (lf 31338296188937) (lf 128653061865496) (lf 31338296188937) (lf 31338296188937)) (lf 270245118056103956) (lf 101553901350691461298487312) (lf 8892402629997261095088)) (node (node (lf 1319071) (lf 16644735096) (lf 1319071) (lf 1319071)) (lf 33539064504349) (lf 12839492374438441746460) (lf 3227907))) (node (node (node (lf 73735) (lf 3252619) (lf 73735) (lf 73735)) (lf 252227970163589128) (lf 5167980613) (lf 136905372803303)) (node (node (lf 1812111379) (lf 15704342535) (lf 1812111379) (lf 1812111379)) (lf 7449468971) (lf 129207314768067) (lf 69826572574767)) (node (node (lf 7969822190145161560200) (lf 138549740404776) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104465954168982) (lf 14564368581) (lf 17249018089)) (node (node (lf 15100813471) (lf 128658296356966) (lf 15100813471) (lf 15100813471)) (lf 12685058221) (lf 9298167940976408625308) (lf 3260687))) (node (node (node (lf 7379454313395251101828) (lf 12080685108) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118009301034123428) (lf 13490512067) (lf 495455339820105802)) (node (node (lf 10182836931263069331460) (lf 12214255633) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 62125695688745) (lf 14027432133) (lf 132507192058063)) (node (node (lf 837756402579759250) (lf 14228570166) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107974313) (lf 16711885001) (lf 16980484317)) (node (lf 1351717) (lf 12819325111) (lf 2089119) (lf 3162407))) (node (node (node (lf 1679533) (lf 15704563818) (lf 1679533) (lf 1679533)) (lf 129204361715875) (lf 360328107062231048) (lf 7315742797)) (node (node (lf 87421443301523) (lf 16107044881) (lf 87421443301523) (lf 87421443301523)) (lf 3691421747) (lf 13893198023) (lf 1974385)) (node (node (lf 14832345243) (lf 136351925076026) (lf 14832345243) (lf 14832345243)) (lf 1531963) (lf 50033282596890) (lf 141304358904033)) (node (lf 1368103) (lf 12819341497) (lf 123709622460577) (lf 3309885)))) (node (node (node (node (lf 1597603) (lf 3342675) (lf 1597603) (lf 1597603)) (lf 127005875298467) (lf 5570601027) (lf 60480052543558)) (node (node (lf 927837191354318982) (lf 12214919222) (lf 927837191354318982) (lf 927837191354318982)) (lf 12685025453) (lf 58829979623499) (lf 1135039063399415980)) (node (node (lf 252219172996677640) (lf 139648178307096) (lf 252219172996677640) (lf 252219172996677640)) (lf 12148056213) (lf 132506252353743) (lf 811091)) (node (node (lf 12819095703) (lf 126458467762266) (lf 12819095703) (lf 12819095703)) (lf 68723570810925) (lf 121510733455565) (lf 3178761))) (node (node (node (lf 1122439) (lf 1105925) (lf 1122439) (lf 1122439)) (lf 128104447402149) (lf 117111747289283) (lf 136904835915945)) (node (node (lf 5570224147) (lf 16643981319) (lf 5570224147) (lf 5570224147)) (lf 11879702699) (lf 1679437) (lf 69826438324303)) (node (node (lf 50031738707987) (lf 109963242962996) (lf 50031738707987) (lf 50031738707987)) (lf 1515577) (lf 1777863) (lf 141303956185305)) (node (node (lf 15100813465) (lf 139653412798566) (lf 15100813465) (lf 15100813465)) (lf 16980091037) (lf 15101288607) (lf 3227925))) (node (node (node (lf 237573) (lf 12483338298) (lf 237573) (lf 237573)) (lf 8560118009301034107016) (lf 15503794375) (lf 131407546245323)) (node (node (lf 99516339658901) (lf 13422362641) (lf 99516339658901) (lf 99516339658901)) (lf 11216124826914795126800) (lf 15906480325) (lf 140203773485287)) (node (node (lf 2214830107) (lf 128655075131446) (lf 2214830107) (lf 2214830107)) (lf 16711622839) (lf 123709622493337) (lf 1040494)) (node (lf 3020234789) (lf 12819292335) (lf 6510313552) (lf 3162411))) (node (node (node (lf 647185) (lf 16644087928) (lf 647185) (lf 647185)) (lf 1053937981860438178) (lf 128106595147973) (lf 8389533805)) (node (node (lf 10671562903) (lf 16912449553) (lf 10671562903) (lf 10671562903)) (lf 3959873587) (lf 16040714439) (lf 62129655382064)) (node (node (lf 14832345237) (lf 119860189937736) (lf 14832345237) (lf 14832345237)) (lf 279256166205636634) (lf 14698504347) (lf 141304224686305)) (node (lf 56628003282983) (lf 12819243169) (lf 811075) (lf 3309887))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19924eac1010a8d 0x1ecc04549d78856 0x1e4c41d87b293b3 0x81c4edc00d0116) (w 0x12c421749dd840a 0x27861e4876093bf 0x1e24f1c3a70715 0x1e9234ac6970d2a)) (q (w 0x34034878f1072 0x1e3e3c7800c93cb 0x1e9a4f3c21705a5 0x27ae03489e98f2a) (w 0x1b9404f49ed8f66 0x15642a346e58dce 0xa9c26a807893df 0x1e24f8c6670cda))) (q (q (w 0x80419549f38b4a 0x27de218842e93eb 0xe324fcc4310c31 0x13542c049fb84d6) (w 0x27fe35389aa93fb 0x195a500c2d1013d 0x19b2501c5fd0cea 0x1b5c04f4a058d9a)) (q (w 0x84c31f8630940f 0x17f433886589413 0x283613d866c9417 0x992500c4ff1401) (w 0x17fc00642ad855a 0x1a23cac7950f26 0x185a507c6850d0e 0xe641884a118bf6)))) (q (q (q (w 0x139c23e4a1385f2 0x1cbc44044e788f2 0xeee1dd8416942b 0x139e015802509cd) (w 0x1c9250bc54b0a8d 0x20dc4064a198c06 0x287622f86309437 0x11e250fc71f0c31)) (q (w 0x1ed43cc880d08aa 0x94001883d0116 0x285a001c8450056 0x9c18a479988be) (w 0x288617c880d8052 0x288e31c86d50c65 0x1862512c8370fb5 0xac0148a278bf6))) (q (q (w 0x28ae227861e9453 0x18c2516c5870e9d 0x1abc3b04a2f8896 0x28ce1de80789463) (w 0x28d61b782f304b9 0x18b251bc47910c1 0x175c04f4a398d4a 0x20fc51ec5d51477)) (q (w 0xbcc20b4a3f908e 0x290e50b88609483 0x291601480250469 0x278a523c355066d) (w 0x86419c4a4987ba 0x1dc451688809497 0x293e36a876c949b 0x2142528c72910c9))))) (q (q (q (q (w 0x8c44284a53846a 0x295617984148463 0xf4a52bc3ad0715 0x284252cc75f057a) (w 0x20ec3e44a5b8cfe 0x29762ea809e8f93 0x1e23e3c8390f8d 0x13a43af4a5f8d36)) (q (w 0x1d92531c5e514c3 0x1adc04547658d7e 0xb3404f4a658d6a 0x29a622f862a94cf) (w 0x18b2535c3ed0715 0xf5c19b4a6d8432 0x29c6357862094df 0x17ec3114a738bf6))) (q (q (w 0x29de2fd861e94eb 0xf8c5234a798d5e 0x297e34c8a5e94f7 0x21c253ec6990e39) (w 0x7dc11a4a7f9452 0x2a0e361875e9503 0x11f2542c1550721 0xbdc18a4a878a22)) (q (w 0x2a2e33f874a9513 0x1792546c2f71019 0xe641bf4a8f8a22 0x22c3ce87ba9523) (w 0xd9c179840c8f3b 0x21741d38a530f77 0x1d8c1e183290792 0x1d1c01485db0f1a)))) (q (q (q (w 0x21f41a4811f034a 0x1d74012802714a2 0x211441e8a6494a7 0x21e43c887b10ebe) (w 0x21b40d6878b0f9a 0x3bc02f884514a6 0x294443e8349023e 0x17e42a8025004e)) (q (w 0x28da41ec2011489 0xac012844b08be 0xac0128a86908b 0xd9c173840c946f) (w 0x20f452688510726 0x175c4388869013e 0x116c22f87690b9a 0x219451b8861142e))) (q (q (w 0x1dec3bc886d10f2 0x47c0d2805f110a 0x211c41f8027004a 0x21f41a4885501d6) (w 0x17e42a8a1514a2 0x104416a83670461 0xf2442e83a70826 0xa401283c30652)) (q (w 0xd2408f81a50ec6 0x940138a5110fa 0x20f61b38a408463 0x8c642a805f0461) (w 0x211651b88451485 0x139c52281fd0005 0x10541f28a3e8007 0xc428836705e6)))))) (q (q (q (q (q (w 0x211443c879910c2 0x219451481a510e2 0x940138349023e 0xc2e1886c8007) (w 0x3bc02f8231110a 0x3ac528887d10aa 0x17e1e187628007 0x215452383e3110a)) (q (w 0xe001885901d6 0x294443e834f1519 0x21440fb8a448463 0x29bc1eb835b067a) (w 0x21641a78a2110ba 0x294443e80030462 0x19fc3a6400381d6 0x1fce41d87f28463))) (q (q (w 0xf4c3db88310ff9 0x19d443a47fd8116 0x285610f8338908b 0x18aa51bc1f70c69) (w 0x6fc09a4a3f8dae 0xac01284789483 0x290e2a388610896 0x96a522c2110671)) (q (w 0x15645204a4d841e 0x151c22f8a7e9483 0xc42680eb0ab2 0x1c74162871294a3) (w 0x2996167825c94a7 0x103a543c3451519 0x3ac5214a8d85e6 0x153c4324a4394a2)))) (q (q (q (w 0x290e001884d1486 0x18b2528c6a50ebd 0x117c2a34a938c72 0x281e36c8a06952b) (w 0x1c6a54bc54f0a8d 0x27ca54cc6db0a3a 0x67c20949f38b4e 0x12408f4a9b8326)) (q (w 0x111a54fc34b153b 0x119c51f4aa189ba 0x2a8e1ad8334947f 0x2a9636c821d0c59) (w 0x972519c3bf1465 0x2aa61ad8aa78432 0x2aae21584d3088d 0x20ca556c839101d))) (q (q (w 0x22c36387b91052 0x2ac6339874a955f 0x2ace46c83e30829 0x104a55ac6750e95) (w 0x1e3a55bc3c30726 0x1524472478f8f22 0x2aee1ee84129573 0xf0c1ee87631209)) (q (w 0x129420e8614957b 0x98432d865909d6 0x1e444078abd0712 0xe6403488dd0f4a) (w 0x163c2c88393073e 0x19d43a5874d0b0e 0x239439888d50bfa 0x2844808ab911da))))) (q (q (q (q (w 0x1a23c8c8f5108e 0x1cb4472480f8f4a 0x18aa3c8c791157b 0x7dc3104abf8c82) (w 0x2b0e1b388d49583 0xc4a562c3e30ed9 0xd145594ac781a2 0x1292564c0af015a)) (q (w 0x197632e8659098a 0x2b0a565c2f70659 0x1032561c32f05ee 0x27b40454acd8726) (w 0x2b0e19f8ac293db 0x952567c83b0f25 0x19c430a4ad186b6 0x1d3256ac5fd15a7))) (q (q (w 0x8043114ad78cea 0x2b6e33a875095b3 0x105a56ec4370c29 0x1ae43104adf86aa) (w 0x2ac10c825495c3 0x144437f4ae3815e 0x2b9e28886f895cb 0x18c2574c5fd0c2d)) (q (w 0x87c31a4aeb843e 0x2bbe0d385e495db 0x1d7a578c7810e31 0x1a9430f4af38d52) (w 0x2bde1c9831095eb 0x289a57cc1e10629 0xe4c3a74afb83c2 0xcfc1a48ab295fb)))) (q (q (q (w 0x32a559c0af015a 0x8143104aff81d2 0x40409a4b018bf6 0xeea582c8cd1607) (w 0xeee05780ad067e 0x2c1e354866511e9 0x2ac19f834f1609 0xd7409a4b05815a)) (q (w 0x14442ef4b098202 0x2c3610086209617 0x1d7a587c66f0c29 0x18dc38d4b118d5e) (w 0x2c5652887189627 0x16ca58bc4310925 0x173403585c3157a 0x78450845b380de))) (q (q (w 0xbf429987249633 0x2c760808a969637 0xf0c58fc6a50ed9 0x2bd2590c32b0c42) (w 0x117c3264af58896 0x16842d585d89647 0x2c964728091011a 0x2372593c66f1631)) (q (w 0xe643a74b2987ae 0x24042c18a8a9657 0x2372596c5b3164a 0x23541cc8b2f8716) (w 0x1764206857b06aa 0xe4c33787190bd2 0x1d3c3a586a50786 0x244046875f0ec6))))))) (q (q (q (q (q (q (w 0x160c05880af015a 0x16cc5928901120a 0x4da596cb2d11f2 0x2354466854f01c6) (w 0x2ac19f83450692 0xf0c5664b31815a 0x2b43b1874f159b 0x24044828583015e)) (q (w 0x2cba599c5b3164a 0xff420187630792 0x2cb446c89051666 0x2342f485d90af6) (w 0x23e2596c5b30122 0x17ec56c4b2f8cfe 0x2cd633787189667 0x2bc3af874b0d4a))) (q (q (w 0x2a2c47c4b378162 0x24044828583166e 0x16ce59685b3164a 0x1c62592c1d304fd) (w 0x1052596c8f50d9e 0x2bc05683e306be 0x19fc30a4b378eea 0x2cee1e487629673)) (q (w 0x1c6259ec6b90ebd 0x1f440d54b3f8d4a 0x2d0604587b71062 0xcfc56483bb11a9) (w 0x2d0e3da808a8777 0x1d825a2c67115d1 0x2c1446c4b478d4a 0x12411a4b059662)))) (q (q (q (w 0x2d263c588f89663 0x23d25a5c2130c59 0x19bc33a87170d9a 0x2c1a5a6c0b1015e) (w 0x17ec3924b078d4a 0x2d46064838a969f 0xdb42064b538216 0x2d5e0fb8aa296ab)) (q (w 0x1be255bcab70ec1 0x1e0447c4b598cfe 0x28de3528a3696b7 0xbdc5aec73111a9) (w 0x2d860b385e096bf 0xeea5b1c5fb1671 0xbe418843bb8ee2 0x20b641c882c96cb))) (q (q (w 0x12ea5b3c6391699 0x20e43d844bb8856 0x17ec2fe89b696d3 0x2db6460809e96d7) (w 0x2dbe17c82f712a5 0x1b745b8c3e50ed9 0x1b741f7876c96e7 0x299e0218a6696eb)) (q (w 0xcda5bbc4db0a51 0x1be25bcc3e101fa 0x2dee28886a70ce6 0x2df62d785b100f1) (w 0x2d862c88b610e9d 0xdfa5bfc21f0679 0x2a8a5c0c2ff0792 0x86419a4b838432))))) (q (q (q (q (w 0x186c2ff8438970b 0x1dc34f4b878c2e 0x19bc333469d8d3a 0x10341d589f08d3f) (w 0x27c25c4c2c1058e 0x2e2e1c8838902ea 0x841d5814b0715 0x2e3625484b300f2)) (q (w 0x19925c7c5fb0c41 0x27c5c680790d22 0xe240cc817104e6 0x2e461d389e3081a) (w 0x1e433785230e2d 0xeac1d489990e9a 0x105420687810726 0x1c6a5c9c8e510ce))) (q (q (w 0x26525cac78b0a4e 0x68404f4b978cfe 0x10ba5ccc76d0a02 0x1a3c3994b9b8966) (w 0xbcc2598b910cca 0x1abc35c89951326 0x42404f82191322 0x41c01088e5042a)) (q (w 0xd6c19a821114de 0x1cd45c788ab10ce 0x85404f85d51336 0x29bc08488ab11ca) (w 0xcd40fb82191322 0x1a945c74b9186b6 0x8644c881f71722 0x2e625c8c35b066a)))) (q (q (q (w 0x19243a24b998eea 0x1e1c5388994973b 0x155c538c5fb0e8a 0x29cc4ca4b9f8c92) (w 0x702538ca710c8a 0x91420a840f02f2 0x1a4c0f9473f8e7e 0x264c179871504be)) (q (w 0x1a9435786b9132a 0x1cac2fd862110ce 0x29c42a9873f0e72 0x8440848b9f00aa) (w 0x265c10a8b991336 0x7dc10c89911722 0xd6c5378101066a 0x1ce645588e510ce))) (q (q (w 0x290239fc3930e99 0x5c40e04a4180a2 0x2c444cd41918322 0x1dd45c8c99514e3) (w 0x19242ab87450f0e 0x2e7e2c38a8a9733 0x263c5d0c5cd131a 0x1de44ca877b1747)) (q (w 0x9525d2c7711332 0x18840eb82d503ee 0x2e9e2fd86170df6 0x26541d68b9f1331) (w 0x263416286dd081e 0x17542e6898f1476 0x23945d2876d0b86 0x19fc5d34ba99156)))))) (q (q (q (q (q (w 0x2eae4cd86af00a2 0x14045c6cb8d0cc9 0x9ec13c8273013e 0xe245d386711326) (w 0x2eac4cc83ad0eaa 0x3fc45588e510ce 0x2ea44cd86af00a2 0x2eb63578ba69757)) (q (w 0x8422b89f9092d 0x97c12e81d7039e 0x2eac4ca82f30c8e 0x219c2ac805101f6) (w 0x2d4a5d5c5fb1156 0x95a5a9c193080e 0x7dc193831103ae 0xe9c31087611282))) (q (q (w 0x2e4c20686a50726 0x191c179873912ae 0x29c44ca8b53064f 0x22ac5d5890f0692) (w 0x265c5d4899b0bf6 0x2eae39c89571732 0x1d6a5d6c67f1759 0x124c21d8aa109be)) (q (w 0x27c03c845b0a32 0x104417382ed0372 0x239443383ad081e 0x2ebe02885591156) (w 0xe9c1d481cf03e5 0x191c207825f04ba 0x2eb45d8c99505e6 0x3fc0288baf1332)))) (q (q (q (w 0x2eac5d4899b10ce 0xb541c9840e9767 0x2ed633f86fb0e9a 0x10445a881930215) (w 0x1abc5da4bb7875a 0x19bc293871c9773 0xe4c1d5874d0382 0x191c193840f0326)) (q (w 0x26645dc899505e6 0x2ecc4878349176e 0x265c5d4899b1756 0x22ac47285fb1732) (w 0xc42193c73912ae 0x2e844cc4b9983ae 0x1fac16d4ba98ee2 0x201c28188370dfa))) (q (q (w 0x10c420d84390926 0x112c12a81d70c32 0x29cc53c81f7040e 0x8b45d386810d06) (w 0x266c35785fb08d6 0x238c43289951752 0x29044c7873912ae 0x156402881350816)) (q (w 0x8ac163838894f3 0x191c12e825f039e 0x22ac205840714f2 0x14409a87390c3a) (w 0x2e844cd4a798ab2 0x2ebc4cc8bb1175a 0x4d44c781b314f2 0x219c2ac80511482))))) (q (q (q (q (w 0x115c2a34327864e 0xe2c0c8840c9483 0x1dec472873f14f3 0x26625d0c7711332) (w 0x26543b8877b1746 0x9ec1c44ba38c8e 0x26545d18a70974f 0xb9c51e4ba38c8e)) (q (w 0x26544cc867f1742 0x22ac47287790ee2 0xeb43c18a789753 0x101c5288b929757) (w 0x26543c588e514f2 0x266c588899505e6 0x2e8e1938ba31752 0x103c20a83ab0381))) (q (q (w 0x175c2e18a3b05ce 0xe2a5d4c76d0a02 0x1d6c5be8bad8322 0xb5417686fb0cde) (w 0x26641d6840f0822 0x239443386af176a 0x1d34337871c975f 0xea44cc80790a46)) (q (w 0x103c1c983ad0756 0x2ebc4ca82f30c8e 0xc9c5d18ba91336 0xc9e45588e510ce) (w 0x29925d1c75f1335 0x17540288a3b05ce 0x28f2532c76d1752 0x1904028825d042e)))) (q (q (q (w 0x2ec639f840c975f 0x2ebc5d04bb396a6 0x1dc44ca89990cfe 0x264445588e50ef2) (w 0x13cc04f4ba1864e 0x126410b854701fe 0x117c2ac805104ba 0x2d4c2064baf8c82)) (q (w 0x266433f8bb2976f 0xeb45db4bb39156 0x2ee656b8992976f 0x10343668bbb8726) (w 0x2ecc4ca8b531726 0x1ce43208bb71332 0x22ac1938991175e 0x155c2a34b5391ca))) (q (q (w 0x2ede2f7840c9767 0x19fc5dec74d0726 0x1bdc4cc8bbf8f1a 0x2eae4728baa9783) (w 0x2b5c5c986cd1325 0x1e2c53c8393080e 0x2eac4cc8bc1132a 0x2e845d78b531766)) (q (w 0x190422f88ab11ca 0xcba5a9c3271322 0x1a943154b9383ee 0x28f45d0c99b0ebe) (w 0x19044728b5305ce 0x22ac193899108be 0x2d4c5328ba096a7 0x264422f864111ca)))))))) (q (q (q (q (q (q (q (w 0x1d2a193c8ab064e 0x74c1c44a658b0e 0x2e8627486fe96a7 0x7ca5d5c67f0e7d) (w 0x19c44c94baf83a2 0xeb45be875a9767 0x2f0e5d684109783 0x2e62402c83b1009)) (q (w 0x2e66207825f0726 0x29c25e2c2790711 0x26543208991174a 0xabc1954a718c8e) (w 0x29a44c84bc78562 0x2f2e35286af1793 0x2e8a5e6c2170c61 0x29c45d2899b1796))) (q (q (w 0x201e41b8806974b 0x2f2e03484390f52 0xe7c5e7c58f083e 0x1d343a586150742) (w 0x6140ae89ec97a3 0x9e4139809f00f2 0x1c5c291851d0712 0x2f4433786890d16)) (q (w 0x1b1435c87251326 0x239443385fb0d86 0x22ac47188651152 0x1a945e486a508d6) (w 0x266c4cc898f0ebe 0x26543bc87810f16 0x100c20482f7174a 0x1ce44ab83671282)))) (q (q (q (w 0x1fa2538ca71064e 0xb6c4f4c06913d2 0x2f262c38ab0974b 0x1be437e828d05b5) (w 0x1fac40584530a12 0x1e5c3c988371076 0x2c6c30f8531001a 0x180c59082051432)) (q (w 0x1b7437589951322 0x28ec4c689930556 0x17542e6898f0dca 0x23943b685c30bae) (w 0x22ac47188651152 0x104a372c2f7163e 0x2b3c0064793975a 0x17ec5e887249017))) (q (q (w 0x263c337868f1332 0xbcc3238b950e2a 0x1ae43578993132a 0x1a9423588e310ca) (w 0x2b3e22f8abe9477 0xbdc3528a3b1322 0x250453886e51336 0x11ac193833f06ce)) (q (w 0x28ee116873912ae 0x250453886e51745 0x11ac193833f06ce 0x28ec116873912ae) (w 0x1b960de8412864f 0x1e4a51dc3ad14be 0x108c30f4a7191ca 0x53c5d5838a9637))))) (q (q (q (q (w 0x85c109809f0042 0x18ac316846708ca 0x266435789910c7e 0x1e1c3be899b132a) (w 0x22ac47288670eea 0xeac57f4b218d4a 0x84c5e183850042 0x156c2a18b8b08ca)) (q (w 0x1cac315862d0aa6 0x26444c9863f0e8a 0x239443386af0d52 0x1db44cd836f1156) (w 0x136c03c4aff8d4a 0x103c38d83ab0752 0x265432282f30e2a 0x219c3528b2115fe))) (q (q (w 0x2d6257fc36f11ca 0x26644c78b218a22 0x1e1c3be8789132a 0x2eae57f832712fa) (w 0x27a5d6c2d50df5 0xb9c5e1c1b70b82 0x1cfc5e8c40f0822 0x266433f8b21131e)) (q (w 0x2bfc5d5836f0e4e 0x22ac472832712fa 0xe445d7825e95ff 0x1cac1d4819100aa) (w 0x103c20a85530ab6 0x265432282f30e8a 0x23944338bab15fe 0x2bfe1b783271156)))) (q (q (q (w 0x1bec3a6839f05b5 0x1c5426d871a9643 0x17de2fb871c9757 0x2c2c5e9c5871319) (w 0xc9c4be898f0b9a 0x2f563b8877b1332 0x825ebc3a70e65 0xe2c13d8bd9829e)) (q (w 0x119c232809f1716 0x2f6e17382450c6a 0x26444c98bd7176e 0x219c35286af0d52) (w 0x2efa5eec8ab11ca 0x2bfc5ea87470dee 0xb5433f86fa977f 0x1bdc3c68bdd177e))) (q (q (w 0x2bfc5ea899b0e8e 0x1a441487ac977f 0xe7c28689e88f5b 0x1d3437c8b210742) (w 0x2c865ec838a93d3 0x17940d28bdb0819 0x144445588e510ce 0x264c352832712fa)) (q (w 0xeb435789910d52 0x26643c1898f0ebe 0x2efe5ea899b177e 0x119c10b85c5013d) (w 0x1abc4c8862b0c5a 0x2f6645588e50d4a 0x1e345ec8bad1779 0x266c37b8aff0e8e)))))) (q (q (q (q (q (w 0x2eb633f8bbf17aa 0x2ef63b0832514e5 0x2d4c5c48b21013d 0x18b42338465034a) (w 0x26444c9862b0bca 0x219c35286af0d52 0x14443af88ab11ca 0x26641d68783131e)) (q (w 0x2efc193897d175a 0xc4a590cbd51336 0xe843a78b8982da 0x2efe5ea899a975b) (w 0xcbc18a81db0415 0x112c23d8113022a 0x8b445482470c6a 0x2f564c882f7067e))) (q (q (w 0x112c197811308f5 0x2f54316862b03ee 0x22c3da88370fb6 0x1ad44c885e5034e) (w 0x22a435286b70d5e 0x144417b833f11c6 0x1f6e1e789ec8f6b 0x1ed64c787b50ebd)) (q (w 0xc4a5eac3670e65 0x1bf25ecc0d10742 0x1fa404582db0a0e 0x1e9c41c883b0f62) (w 0x1a1c5ec8a0f0f4a 0x1d841e783d113d2 0x1ed43c18bd493d3 0x1ce44ab83671282)))) (q (q (q (w 0x25f4590836d121e 0x1ed65df8aff064e 0x20ec32d88110949 0x843d985fd0832) (w 0x9e413a808b1326 0x1d8c04f83cf07a2 0x6cc0aa82610b96 0x263453c89e30712)) (q (w 0x219c3a5858f0b0e 0x22ac47188a911ca 0x27a590c3a7131e 0x9ec13c81b3171a) (w 0x264c1c48a7904e6 0x298c590866f0cea 0x219c1d387bb034a 0x1ce44ab88ab11ca))) (q (q (w 0x1d8a3ddc98f05e6 0xaec1954a7987a2 0x163c0344b21857a 0x1d343a583a1073e) (w 0x2efe1d0874e971b 0x1a2c0344bdb8b22 0x1e9c5c68bdd8d12 0x298c04587b31076)) (q (w 0x29e447188651152 0x2f6c17b83451642 0x13b408a847a97bf 0x1ec43e8808b0356) (w 0x1e943d588391062 0x163c2ee829100d2 0x1d343a783130622 0x2f7c0d2840d0726))))) (q (q (q (q (w 0xbdc1a28b2117b6 0x22a435287bb1282 0x29e417988e310ca 0x1e044cc832712fa) (w 0x1de44cd878b131e 0x2bfc4cb87b5132a 0x266c3af873912ae 0x1eee3da89950ef2)) (q (w 0x18ec0898b930c59 0x1b0c276899108f6 0x2f7c59085dd0116 0xbdc53c88a90d4a) (w 0x1e9441c87b10e96 0x1d7c43288e3171a 0x20ec3d38bdc8f4b 0x2194454808b0f66))) (q (q (w 0xbdc5908bdb11c6 0x1d2408a83128f63 0x13a427685df08f6 0xbdc53c8bdf0f62) (w 0x25043d284e98ebe 0xcfc1b68367121e 0x266c4cc898f0f76 0x26543bc87810f16)) (q (w 0x265c193897d0f6a 0x1e9639c895715fe 0xb5420a81a50bc9 0x103a3d8c51115ca) (w 0x1ec44ca82f30e7e 0x1ec6193897d0f4a 0xbcc0d28a8f1329 0x1ec23dac40f0822)))) (q (q (q (w 0x1ed41d689990cfe 0x1ec6193897d0f4a 0x2ea40d98b7514b9 0x1ec44ca82f3082a) (w 0x1ed63d288ab11ca 0x263a3ddcbc11331 0x1ed63da8a5d8b86 0x1e4a5c9cbd9141d)) (q (w 0x1e9c5c98999075a 0x2f1c16d87e91076 0x1be437e82d5051a 0x238c43288e50a22) (w 0x2e4e2ed82f7121e 0x2e4c4ca8b751479 0x2c7c45588e5045a 0x1ce44ab833f0f4a))) (q (q (w 0x1ed41b683671282 0x2974193897d1336 0x2da404547b59336 0x1d8453187da947b) (w 0x12fc1488a7917b6 0xd145ef83110e9a 0x25044cc807905ee 0xeb41d583a9034a)) (q (w 0x103c20a8393074e 0x219c3d8899505e6 0x238c43288a911ca 0x1ed43d2873912ae) (w 0x2f423d8caff132e 0x1e9445588e5074e 0x2f5a3edc7b1131e 0x2bfc3d2840f075a))))))) (q (q (q (q (q (q (w 0xe4c5e1841094bb 0x19fc45588e50e9a 0x263c52e82e70f4a 0x6f434a4b698f62) (w 0xeb45be84110eb6 0x29741768b691332 0x239443386a91326 0x1ec44c787b50f4a)) (q (w 0xeb45da899894bb 0x2da652e87a5081e 0x283a5d4c16d0e9d 0x1ecc41d87a7175a) (w 0x1d841e783d10116 0x19bc3dd834505ee 0xbb437e86fb0a0e 0x250452e8b6905aa))) (q (q (w 0x22a447288670fb6 0xc9c4be88e310ca 0x1ed43d2873912ae 0x1ec44c78aff132e) (w 0x7dc30786208f77 0x1c6412a89910d4a 0x2e6433781d70c76 0xd14292874d0622)) (q (w 0x266403c805505ee 0xeac1d481bf1282 0x10541c983a7075a 0x1eec4ca82f3081e) (w 0x239443387b1131e 0x2bfc4cb83271156 0x1ec63d2873912ae 0x2bfc3d8874717a9)))) (q (q (q (w 0x1d6c1398b7c8f77 0x29c40de86950cce 0xeb447288670826 0x944120862c8fb7) (w 0x264c3dd89990fb6 0x1a9435786a91322 0x1ec41b687b50f4a 0x1f6e17b89e88483)) (q (w 0x2df44f4c2730711 0xc42507c6950eb6 0x1bea52ec28b0512 0x104c3ad82d50cde) (w 0x264c50781bd0b62 0xeb45c9898f15e6 0x219c12087db1332 0x238c43288a911ca))) (q (q (w 0xcfc3da87a5045a 0xd9c4a0873912ae 0x25f43d8836d121e 0x1a4c03c4241864e) (w 0x9cc03c45b18d22 0x16c438c83890a4a 0x27c14d89e68fb7 0x2eac38a851f00f2)) (q (w 0x264a4f3c63b0e36 0x279c4c886b90fb6 0x2f7c4c781bd036e 0x23944338413034a) (w 0x265c39c89571156 0x25043da87a515fe 0x265417987b106ce 0x263a3edc6a50482))))) (q (q (q (q (w 0x19bc27487190a4a 0xeac1d4874d00f2 0x239443387db0726 0x255c19f87b50f4a) (w 0x243c1b389410e72 0xc9c4be87b106da 0x26541798aff132e 0x1d6a274c6a50482)) (q (w 0x1e4c51d87190bea 0x13a44cc83ad0826 0x1e9447288670d4a 0x265417987b106da) (w 0x9ac15444e98482 0x147c1278079013e 0x1f6e38c87150a4a 0x279e36986d1013d))) (q (q (w 0x113c4ee80cf0231 0x188430f84230652 0x281c4c886031432 0x22a447289e71326) (w 0xbdc45588e310ca 0x6dc3ed876107a2 0x6943c98a3b037a 0x1eec4cc83ad0826)) (q (w 0x9044ca82f309d2 0xdb41b3890f1282 0x239443387b1067e 0x255c193897d1156) (w 0x9063da87a50e72 0x1a2193c19d0715 0x1e9c5c6867d0cf6 0x1afc04587b31076)))) (q (q (q (w 0x5c4208432997b6 0x19f60fb8a2e89d3 0x124239cc051026d 0x266a3c9c45f0aa2) (w 0x9041ee87a580be 0x12d437086648483 0x1ec60fb832a8f4f 0x1ece38a84f50e39)) (q (w 0x1ed628084f30e35 0x105a3ddc1b9082d 0x119c31a47db837a 0x281e28c849293cf) (w 0x2aaa507c0510269 0x134c25d4a198066 0x64605681908977 0x7c20f6c03103d9))) (q (q (w 0xc40f741f18062 0x7ce01881f283df 0x110a224c0330891 0xcc22344438066) (w 0x8960218224888f 0x89a115c0430455 0xc40fa42278086 0x3a601780e883eb)) (q (w 0x8a2111c0430445 0x10408542298086 0x28060228a008217 0xab20e0c0ad0381) (w 0xfc02a42ad850a 0x14e01f805280ab 0x39a17ac0af05e9 0xbc07240e7805e)))))) (q (q (q (q (q (w 0x14ae058852a81cb 0x14a2296c0b10a59 0xfc02b45298162 0x1116019844480af) (w 0x14ba234c04508d1 0xcc550452f8162 0x28ee0588b76945f 0x13a538c297175d)) (q (w 0x2a428a404f804a 0x145e05485168a2b 0x12a06bc02701ad 0x94026404b804a) (w 0x144e0548512809b 0x115221cc02b0871 0xf42294455807a 0x83601d820c88a7))) (q (q (w 0x82a104c03b0411 0xe407a420b8076 0x79601481e481eb 0x35216dc0a705b5) (w 0x9c06940d5804e 0x6b605281ac81a7 0xb820d5c0a50355 0x29c16e42e1814e)) (q (w 0xb7e05382de85bb 0x2b22079c03901e5 0xd745bc4aa1867e 0x277601d89dc9557) (w 0x323cbc7970019 0x1eac034400d8f36 0x1ea63d480688f37 0x22a034c7af00d1)))) (q (q (q (w 0x1ee404547ab8f6e 0x1ebe40d85348117 0x14d23dbc81f0a69 0x207429a47b99032) (w 0x1f5e41c87d68a6b 0x1fe23efc8390fbd 0x20e43dc47f99072 0x1ef641d87bc8f73)) (q (w 0x1f823e9c83b0fa5 0x20ec40847e19076 0x206641d88209023 0x1efa3d1c8370f45) (w 0x20dc3ea47bf906e 0x1e5e41b87968fab 0x1e6a3d7c8370f5d 0x20c43d5479b9062))) (q (q (w 0x22e414808a8f57 0x1a2006c8010019 0x10401040699002 0x25e04b80208083) (w 0x82400c83f0041 0xfc0104035806a 0x10e0218020807f 0x82022c0450041)) (q (w 0x25401040938126 0x206e4468020812b 0x8240ec88f0041 0x228c010481f915a) (w 0x20a644b80209043 0x82418c8b50041 0x226c01048379126 0x20ee45380209073))))) (q (q (q (q (w 0x8241fc8b90041 0x2304010488d9192 0x224e4588020911f 0x8244bc8c50041) (w 0x22ac010489b913e 0x8645e8020913f 0x27a00ac015013d 0x6404f4017802e)) (q (w 0x27e421809e8033 0x12a027c037009d 0xdc026404b806e 0x13e051804e809b) (w 0x132025c0a30095 0xb402a404d8146 0x14e016805280ab 0x29c202bc02d00ad))) (q (q (w 0x8c40048438062 0xd642080349003 0x206a01fc02d007d 0x212c40e481b9092) (w 0x27e425809e903b 0x207a425c3d714ad 0x217c410481f90d6 0x20a642988289043)) (q (w 0x20da418c8731061 0x215c41c4837909e 0x20ee431883a9073 0x223241fc877107d) (w 0x21fc447486b910e 0x223e4378892911b 0x226a449c883112d 0x219c44f489790b6)))) (q (q (q (w 0x8643d80209137 0x7b244fc1df1421 0xa6c33641ed852e 0x78450948a38cca) (w 0x7b60e881ec914f 0x1a8a455c1d30669 0x18d2456c6651146 0x55a458c0450086)) (q (w 0xcc29e48b580ea 0x121432848b9805e 0x223a242c62d0c6a 0x199a45ec81f0b0e) (w 0xbd415088c1852a 0x23260838336918b 0x26b2538c0ab00ad 0x10f424949ff93fe))) (q (q (w 0x2bfe22084929593 0x24e44df8b3312cd 0x2da6024847a9667 0x19d44e04b778a22) (w 0x17f430a4b798cfe 0x18525c9c83f171b 0x2ebe5b58b998cea 0x55a5dacb8d138d)) (q (w 0x1a9c32b4bc1833a 0x2584579895e9787 0x19d44e34bd19676 0x26825dacbb517ab) (w 0x2b825eec9ad0b0e 0x1042a34ae18c06 0x13e42174bdf808a 0x18e43154be189fa))))))))) (q (q (q (q (q (q (q (q (w 0x19b4451827c97c7 0x19925f2c09d09f2 0x16c43334be78b62 0x2cec4e84be984f6) (w 0x18d25f5c96312ee 0xb3c0ea4bed843a 0x65c0e04bef8596 0xd44024823897e3)) (q (w 0x2fd633a895e97e7 0x241a5fbc42b0b01 0x242a5fcc349068e 0x2fe65fc892306a2) (w 0x2fee287850913d9 0x12625fec27b1715 0x625ffc4f309fa 0x2692600c5d50bae))) (q (q (w 0xcaa601c9b10b0e 0xd144914c0585fe 0xd3449d4c079242 0x2762603cc07068e) (w 0x1e6c3e84c098f92 0x30240a04c0b8356 0x303617c87249813 0x6400a8017103d)) (q (w 0x2942f248e991d2 0x2f42bb4c0f8152 0x304e288847a9823 0x2d9405a834b01a5) (w 0x16144078395062e 0x1ea260ac2f90b12 0x4fc4f24c178f7e 0xf341e589ec9833)))) (q (q (q (w 0x19dc33c83971837 0x30763b1875f0d7e 0x14a216bc2d70df9 0xf241964c1f89e2) (w 0x264c57989949843 0x30961008ae09847 0x8e411b81c50419 0x4740ee8c14984f)) (q (w 0x1ef42c485dd13d6 0xe540ee8310982b 0x30ae08083369853 0x29a428081a10bb1) (w 0x6942094c2d8f32 0x30c628585de985f 0x140c38c4c338b0a 0x7fc0fd89da986b))) (q (q (w 0x30e60d585e6986f 0x182461dc5310e49 0x30f639689d28c13 0x203a61fc5830ae5) (w 0x2aac2ec4c418f72 0xbc438c4c4389fa 0x23bc45989ec988b 0x185c60e8b64988f)) (q (w 0x30760f085fd069a 0x3074624c729139d 0x1cb444088ff1186 0x1cb449b4c4b987a) (w 0x3122625cc4b189b 0x106c22a4c498e5a 0x1a34034882a989f 0x28f42858c1498a3))))) (q (q (q (q (w 0x298c2f285e113b2 0x2fcc16a8413034a 0x152c48e89890092 0xc441c98a210a9e) (w 0x23fc461834d05f2 0x276426689ea982b 0x2c645418c538c32 0x30fa62ac1e10bf6)) (q (w 0x199429e8c3f893a 0x185c30c866f0862 0x161427589ec98af 0x315c38f85710aee) (w 0x230c47f89c5182a 0xdec352872d134e 0x1d7c1e183cd0796 0xc540668a210ec6))) (q (q (w 0xbe41888395072e 0x313462481e1069a 0x1e5a510cc3d1896 0x1cb44a74c158a66) (w 0x1cb44d94a219442 0x4c2510ca211893 0xd7419b4c4b8202 0x1c9c4cb4c4d8202)) (q (w 0x316635789e098af 0x1d6a62bcc571331 0x27aa61fc665187e 0x15c44ec8c5b8b0a) (w 0x185c4ca871f0d6a 0x264c61f866f0d1e 0xe4c1cb839506f6 0x1a940f08b65183a)))) (q (q (q (w 0x1d8c3af83cd0796 0x238c454898d1332 0x3176494834d10ca 0xd34614c2f91851) (w 0x288462e8c5698bf 0x18aa62bca211336 0x315c4c74c5d8d9a 0x288651089411442)) (q (w 0x264a62bc4f90975 0x209c2ca4c6195d2 0x17842f284c700d2 0x26622cac88111fe) (w 0x318e39388278e52 0x2d92632c1e10c35 0x2a6c0654c6783c2 0x9b413888b1002a))) (q (q (w 0x15f425a84b7052a 0x1d5c4f986650cce 0x132c0678c389537 0x27ac40587cd0a1e) (w 0x180435a89d9147a 0x186c30b89950bfe 0x2a6c3ad866f0d1e 0xf2c3528c551322)) (q (w 0x1d8c3af8993079a 0x219443388e5183a 0xe5c1c988a911c6 0xc540668c67072a) (w 0x2a6e1a681e105f2 0x17ec58c86c518a5 0x143c37c4c5383c2 0x2a6c4cb4c698d02)))))) (q (q (q (q (q (w 0x319a54dc72d1252 0x1cb44cd4c6b8726 0x18d254dca9b18db 0x12423e4c6f88ca) (w 0x31ce0fb823298e3 0xb54617cc2f0bc5 0x143c30d86ff0996 0x27ac41986c70d02)) (q (w 0x18d263ac9d90116 0x31e619e8c778a8a 0x31ee00c80150085 0x31ec63ec1970825) (w 0x87c110823305aa 0x31d42728c7903ee 0x1a944b28c55137a 0x2cec1e183cd0796))) (q (q (w 0x230c60e87630ebe 0x2404440888311fe 0xe541cb839313a6 0x273c1a681e118ce) (w 0x28846318a9b126e 0x28862ab849a9107 0x177a236c46d0bc9 0x10843924a9b94c2)) (q (w 0xacc15d82328843 0x31d62fe89c2983b 0x31fe05180a70471 0x31ea640c3c31855) (w 0x2a52641c21f08ce 0x32160808a958ab2 0x189c1ef80170449 0x151c19b83390b96)))) (q (q (q (w 0x156c3a28aab0202 0x74c13e4c8786e2 0x322e16a84149913 0x220c4d9872d131d) (w 0x1e5630087949107 0x29a2646c45f0c69 0x20444ec4c8f8c72 0x2524354894a9923)) (q (w 0x252c35789469927 0x325e2fe8948992b 0x250264ccbfb0bbd 0x32764a78c9b8e5a) (w 0x190c3a248839106 0x32861a68c66993f 0x14d2651c68b101d 0x3202652c0090016))) (q (q (w 0x4040994ca786ba 0x255c643890e9953 0x46a655c3c911ca 0xe01380250006) (w 0x29842c78c0b0bc9 0x1ca44714cad9536 0x246c19f8c2a995f 0x258c1e1834d0696)) (q (w 0x32c6453834d0792 0xbc438e4cb39106 0x27ac65689d8996b 0x229c1a58caa995b) (w 0x32ae4418cb30e52 0x2d942c782911959 0xe645958bdb0e9a 0x32ce44a8851119e))))) (q (q (q (q (w 0x50c1c081db04cd 0x1d7c3e587df0652 0xa44067879b101e 0x1d345b283130b1e) (w 0xe646598b2b17b6 0x233c1e583cd05f2 0x241a659c89510a2 0xf0c4918cb79856)) (q (w 0xcfc1a783c91973 0x30c265dc5691966 0x1ca449a4c318b1e 0x220c65589291976) (w 0x305e60b80d29957 0x2232543ca8710b1 0xf7c5b64cbb802e 0x23f461585cf0b96))) (q (q (w 0x32f600b882896db 0x2092655ccab0ec5 0x26c265fc5930f36 0x263c453834d0e52) (w 0x32ae4418cab125a 0x33060c781890239 0x2742661c7291335 0x229c49c4cc58e52)) (q (w 0x50a663ccab1106 0x331205ec18b017a 0x24e44cd8cc7069a 0x2224006418b9956) (w 0x2226253881300d2 0x32ae4c886af1329 0x2634662c5871655 0x33264538882998f)))) (q (q (q (w 0x24aa665c729131d 0x333e4968ccd998a 0x33260c588831992 0x220c0c58c031655) (w 0x331c3948cc9069a 0x26c2663c18b1106 0xd346638ccb9996 0x62c4418ccf1992)) (q (w 0x1f342648c388317 0x30e654d8a3d195a 0x5400c80171071 0x13442944cc791aa) (w 0x333e345874c9993 0x27644f58cd18736 0x226442a83cb19a7 0x13244f64cd591a6))) (q (q (w 0x1d2c2ef8a9b0736 0x1d8c1e583cd0e9e 0x331c1108c7899af 0x139454189470b9e) (w 0x1d7c35287630786 0x335c2c78cd312a2 0x2d8449d83cd0796 0x21544a28b3b0ec6)) (q (w 0x220c4a888d31132 0xbfc6104cd38316 0x227e345889e9843 0x336653084ed08f5) (w 0x336e1e683cb13b1 0x335a16bc6b705ad 0x226442a874f073a 0x25144a1858711a6))))))) (q (q (q (q (q (q (w 0x220c0c5895119a6 0x220e13086668317 0xe5c0af86950702 0xbe42f081ab02ba) (w 0x308c35a8a3d0f9a 0x238c4548781132a 0x1a944cc88e510ce 0x1d8c3af83cd0796)) (q (w 0x12c23d415f8316 0x329e65387628f9b 0x2b1a669c2f915f1 0xc52563c2f9072e) (w 0x2b1c64c4cdd83b2 0x265c62f8781132a 0x266443288e31152 0x1d8c1e583cd0696))) (q (q (w 0x57e0c5815f1252 0x237a64ccb3b12ad 0x2fec2f24cdf88f6 0xe5c5c44ce18356) (w 0x1f4462f8ce119c7 0x1e044ca86b50f56 0x238c4548997069a 0x1d7c17c899910ca)) (q (w 0x33863b183cb079a 0x27ac26784cb18c9 0x265435a8ac713b2 0x22a44cb8c5f0f02) (w 0xd2c4cc886511c6 0xf2c1e6875f19c2 0x62c0af89290ec6 0x33862c285de82bf)))) (q (q (q (w 0x338a0afc15f131d 0x1e044b04ce385f2 0xdc60988a499cb 0x313c23e4c13807a) (w 0x57a627c04908f6 0x1cb44e74ce78e5a 0x5cc06380e499d3 0x33ae10d833481cb)) (q (w 0xec676c1e10469 0x88431a4cef806e 0x33ce0248cd899e3 0x33d62f284c70bc1) (w 0x31e267bc19d0b01 0xc544de81151502 0x23fc46181e118aa 0x1654540c34d1102))) (q (q (w 0xf341e182f90ad2 0x1d7c35287630796 0x2b1c62f8b3b12ca 0x16566738937069a) (w 0x298c2f08c5b19b5 0xbe42ca89a71502 0x1d8c1e583cd0786 0x23fc461875f0d4a)) (q (w 0x317c59d89651102 0x339c49b834d158e 0x2a0664087628b2b 0xd7448e8b3b12ca) (w 0x339c4b28595123a 0x16560af8ce91676 0x130e2b884c30aed 0x3d262dc13b0ae1))))) (q (q (q (q (w 0x12454f811d019e 0x57c2ca8c4881eb 0x16562c48c5a82bf 0x1d8a54fc8a702bd) (w 0x2a7c66685691966 0x32e43b14a9f82be 0xd341a78345067e 0x32844964a9f953e)) (q (w 0x2a7e0af8399153e 0x2db2624c8a71269 0x258c1a5891b067e 0x57c49a8c490682) (w 0x33144d24b6d953e 0x2a7c0af89b116da 0x10a423f844282bf 0x2db6394815e953f))) (q (q (w 0x27aa624cbc10b01 0x316e1a58ac71852 0x62c5b6877d1331 0x163c651477d82be) (w 0xe645958bdb0e9a 0x32061cc823098f3 0x229a5fdc0a917f5 0x2e5c3a64ca38696)) (q (w 0x62c5b687870732 0x1bfa0afc77d02be 0x201c21c477d85b6 0x32ce2fd89be96db) (w 0x1be261ec15f1879 0x266a65cc50f099a 0x1ea261ec15f187a 0xe646504cc58f46)))) (q (q (q (w 0x1e1c11889cc999b 0x30f41cc8ccd13a2 0x30f60c5815f1272 0x20144f581df170d) (w 0x10ac269844299cf 0x33e661e8c9c99d3 0x29a267dc2011809 0x33f64a386390d4a)) (q (w 0x33f43618cd11835 0x21545b08cd70b1e 0x24fc4a288d31132 0x33fe6688cac99fb) (w 0x335267eccfd0ebd 0x30c43af83cd19e6 0x2d846188cff16c2 0x21544a2892119fa))) (q (q (w 0xf2c1e688d31132 0x25440c5878d0ec6 0x335667c8747187a 0xe6c67ec6870e99) (w 0x2d84618880e99ff 0x163c2c88c1a9a03 0x1ad442a8cff1516 0x1bfa681c89911a6)) (q (w 0x340c4a54d0585b2 0x30f44a8894519f2 0x340e40387a899f3 0x30f44a88cf90ebd) (w 0x33e661e89510ec6 0x341e2c8839d0e9d 0x33e2684c6b70ec1 0x62e0c58cd50f0e)))))) (q (q (q (q (q (w 0xc5430b80cf0f29 0x316c66ac1e10d02 0x220447f88c305f2 0x31ac2064c5b869a) (w 0x6fc1ae8c2705aa 0x289462d891d009a 0x1ad466d8b430f46 0x272c4b2834d0d5e)) (q (w 0x1e0c46188ff139e 0xf241e683c308d6 0x33e63b1875f0796 0x335666d8cd51835) (w 0x3d267cccf90315 0x3d61a68ac7035a 0x6fc1ae85551605 0x3d4685c91d1607))) (q (q (w 0x1ad43d587c50fa2 0x1d7c1e683cb12ca 0x29c42ed87631676 0x272c4e788ff1186) (w 0x33e43c180f59312 0x6dc20947c58316 0x3436396899499f3 0x22a466a4d0f9396)) (q (w 0x203461481e118fe 0x30a61a58ac705f2 0x1d8c3af86b50e5a 0x319c1c9841099ab) (w 0x243c4ab81bf06ba 0x2cec1e1872d069a 0x1a440b4d118ec6 0x27c415f88c49a27)))) (q (q (q (w 0xd742088415077e 0x2fac1e186a51386 0x21fc3b1875f15e6 0x344448d81bf11fa) (w 0x2fae0c5837719aa 0x6fc1ae8c8b184d 0x289462d891d009a 0x1ad45a189d90f46)) (q (w 0xf341e589650d5e 0x1d8c59d875f0786 0x230c47f89cf069a 0x1f140c58d0f17d6) (w 0xabc16f47c588d6 0x309e11c8beb846a 0x17e262dc6a90ec1 0x322e05680b10b66))) (q (q (w 0x255c6148b03121d 0x1d7c35a8a710e5a 0x265a614c7631676 0x30a40c54cd58e5a) (w 0x6fc1ae84109853 0x31fe0f08c7e9a23 0x1bf268ac3cb1a11 0x243a68bc0a9014e)) (q (w 0x30a407a4d199662 0x3d63e2818b1a1e 0x1f162e285c118f5 0x30a649b872d1251) (w 0x1abc4db40f581ea 0x346e3af8d0f95e6 0x14aa68ec1e11689 0x3d2295c5f909e6))))) (q (q (q (q (w 0xd7462540f598c6 0x162c2c68c1a9897 0x312e0df8c4a9a3f 0x32c607a8cb10ec5) (w 0xbd2690c549132d 0x105420882c1053e 0x229c1a58919037e 0x25841af8789066a)) (q (w 0x348e3b183c30792 0x348a692c67f0dfd 0x1ca44ca4d239902 0x2a40538d249a4f) (w 0x62c6918cb09a53 0x32044994cb181ea 0x71c14382669a47 0x3d46588d229a57))) (q (q (w 0x16ac2cc89a681eb 0x27e64fc853c8b57 0xb7c1194d238e3e 0x18043ec87e9041a) (w 0x16ac69187250f2a 0x16e44c645ab8dee 0x334e1a68cd29a47 0x33c1878c550b55)) (q (w 0xbe46918cd3019a 0xd341e583c9079a 0x30fa2d5c395072e 0x26644c9877f0d1e) (w 0x334c066830f13f2 0x15dc2b9871f0b06 0xdec1c986bf09d6 0x15ca61fc75f0d4a)))) (q (q (q (w 0x1b1c24f865b099e 0x202c0ec81cd186e 0x130c38f85330a62 0x336c60d879d106a) (w 0x1bdc17c85ab187e 0xe541cb83cb079a 0x127e3af837906f6 0x1cb44b28c4b1239)) (q (w 0x348c0f08315019a 0x16ae1a683c905f2 0x243c4ab877f1a21 0x127c2d54c379332) (w 0xc5406689f88b57 0x15cc38f858303c2 0x27e61a684eb0aee 0x14c40698cdd1015))) (q (q (w 0x306c3de84c30a66 0xbe42d589f919b6 0xdec1ca8397069a 0xe4c24f8c370ebe) (w 0x22a21bdc3c30792 0x130e461849f8e5a 0x130c1bd834d1019 0x3d40c58c6705f2)) (q (w 0x1cb4471437b869a 0xdec2d5c8ff0987 0xdec66a89ce86f7 0x6fc1ae813686f7) (w 0x27e629285f88f7b 0x15a61bc34d18d5 0x5f42fc81370a4e 0x105414f83c10302)))))))) (q (q (q (q (q (q (q (w 0x2df202bc1bf06ba 0x318261fc41305e2 0x30fa625c66f0d1e 0x784625875b0be6) (w 0xf0c39688e510ce 0x15244cc45f38efe 0x30dc69045f38be6 0x3d40c5837b0be6)) (q (w 0x6fc48d437b98c6 0x319c19f834d0822 0x3d40c5878b1946 0x17ce1bd83990786) (w 0x246a61bc6cd0c59 0x6fc09b4c3f9942 0x15e02b8c3e9897 0x258c02b8ca306f5))) (q (q (w 0xf241e18c8b1942 0x1d1c2f9878b0732 0x3d40c5837706f6 0x5c00c804080af) (w 0x328c2aa8c3e8be7 0xdec1cc818b00ae 0x33c17e831280af 0xcb415c832e86f7)) (q (w 0x31560cc810a987f 0x1c92630c7e905b5 0x333a633c60105f6 0x544474c6b873e) (w 0x10e2447c8ed002e 0xfb41c44ca38982 0x334e3908310999f 0x339c40a4cdd8c2e)))) (q (q (q (w 0xa641c84ce78a26 0x5342c04d118716 0x348e1e1838a9a43 0x1602696c1e315d1) (w 0x19fc0104d2f89f2 0x34ce36f876c9a63 0x312a69ac68f0cc9 0xb46544c4b8aca)) (q (w 0xf9404f4ca9805e 0x1db469bc5d70baa 0x17fc300878e9a73 0x34f60f086169a77) (w 0x2ba269fc1bf0829 0xf8c5274d4183c2 0x35160d485e69a87 0x199a6a3c6cd191d))) (q (q (w 0x12d404f4d4984f2 0xf3c59087609a97 0x27ac6a7c9d91a9b 0x354e331838c9aa3) (w 0x355610a83df0675 0xb4a6abc3990e99 0x356e10b8d5985ce 0x1d7a6aec3d113b1)) (q (w 0xf343b14d5f8d6a 0x358e16282f49ac3 0x27a6b2c3a70711 0xeb41c44d678a02) (w 0x70439f84129ad3 0x160c45c855d00e2 0xdb41b38a8b0e66 0x214c12c82550c96))))) (q (q (q (q (w 0xb40188893161a 0x1ca439680211062 0x4435287671136 0x843388013001e) (w 0x3c00888310c06 0xb3c00986e710ee 0x1b741f286eb058a 0x1d6a429c85b1ace)) (q (w 0x185c188866f0726 0x359e45e8a8a90ef 0xe8a429c5d710a5 0x219a6b5c79b0fea) (w 0x34e26b6c8570e62 0x17f43924d398ee2 0x34e64298d389adf 0x440098d671125))) (q (q (w 0x10742524d71801e 0x842e68d709ae7 0x214c3b6877b0ef2 0x3c00880131a72) (w 0x1ca444d48539a6e 0x34e629e889a9a6f 0x216c4298b3b110d 0x1cb4433485f90be)) (q (w 0x4400788931ae3 0x1cb444d4d758026 0x2a363c08a8c9aef 0x35e61d2879b0fe9) (w 0x224a6bdc1390715 0xad41344d779aee 0x35f610281cd0656 0xc3c30c84330f1e)))) (q (q (q (w 0xbdc42080230176 0x35726bfc5fb0fbe 0x1e3c05f832d187e 0x2104011844f089a) (w 0x76c30984751092 0x17ec3928d7f062a 0x1c54281863b1062 0x203c4f58a510e32)) (q (w 0xe8433786890cea 0x3c3a7874b18d6 0x212400980110046 0x826aec34505ee) (w 0x4c008800f1516 0xe7c3448d509aff 0x1d2c5ed8a791536 0x212442080230e9e))) (q (q (w 0x8aa6a8c34505ee 0x2e5424a82cf0c52 0x20ec323852704b2 0x3544437878b1aba) (w 0x3c0188d7f05e6 0xcc01680130022 0xddc429888710b6 0x14f2018cd7510be)) (q (w 0x44007889b0a96 0x160c019802f0026 0xf44077832c8c53 0x33f61cf8cfc9aa3) (w 0x4c008800f1a71 0x34e62c18033005e 0x219a6aecc3f13b1 0x34e60188d390a92)))))) (q (q (q (q (q (w 0x1e3c07680cf0185 0x8c3928c670bfe 0x82a6bfc2f71082 0xcbc61f89d91506) (w 0x185421987b901da 0x212442083130e92 0x1c7c3ec858705ee 0x14140888d5c9b03)) (q (w 0x107c211847508f2 0x8c6c080bb0f2e 0x44617b88491082 0x444004800b0f6d) (w 0x27ac2c388631afe 0x31ac03487a9101e 0x21bc2c880230b1e 0x153c42741119092))) (q (q (w 0x203c3e381450222 0x226c29e8c6b14f2 0x21bc2c785910b0e 0xc42c186291a72) (w 0x8c007822d1aea 0xcc01780130022 0xddc42988871092 0xc642d834510be)) (q (w 0x157c04f8199025d 0x21bc2728279037e 0x32b44ec83890716 0x2d41968c3f0786) (w 0x132c41f878f13d6 0x17f430085ff1136 0x3c3a48d3d18ca 0xb400980110046)))) (q (q (q (w 0x31ac4248841005e 0xc441d08393062a 0x213c1a281e105ee 0x207c2cc853c805b) (w 0x34c2af80bb0ae2 0x4c008800f1136 0x4464278033005e 0x34c05a8c3f1871)) (q (w 0xc54420811110de 0x1d2c34487a90f7e 0xbdc18883a11092 0x4461a28c6b0046) (w 0xb408880b70281 0xe8418a83770f8e 0xd140f082f70622 0x446265874a805b))) (q (q (w 0xb7a0a2c68918ca 0x107c21c8bf3178e 0x1c7c69e86190cfe 0xb406781411afe) (w 0x1fa43e3880714f2 0x5144f5880f0f52 0x31ac18a83110742 0xbdc1bb88490046)) (q (w 0x15da016c1e1068a 0xb46ba462989d6 0x1ede35f8a3c805b 0x3c018802d1051) (w 0x214c44380130022 0x18d2016c85f10b6 0x1aa450540318446 0xb60168d6c90a7))))) (q (q (q (q (w 0x21fa42dc787193d 0x3c009802d1a6e 0x152429e402d8022 0x1e5a017c033005e) (w 0xfbc1c840338bfe 0x9e4336485f84f2 0x21be163866690c7 0x18ca43fc2790721)) (q (w 0x15fc3344a0b842e 0x34e626785de993f 0x35760e581c50621 0xcf26b6c7791589) (w 0x7dc19e4d7f844a 0x360e16682249b03 0x29ba6a1c7791a85 0x361e1ae8d858202))) (q (q (w 0x19926c4c1890ec5 0x1b443324d8b8a02 0x32a40164d8d896a 0x1cc441c834f109e) (w 0x226c394888d067e 0x153c00780130022 0x1cc441c834f109e 0x3c44d8729111a)) (q (w 0x1db2654c0130022 0x298428b4d8f87da 0x364e28f87129b23 0x1e3a6cac72d1125) (w 0x8c17e8d9785f6 0x17fc30c4d999082 0x19fc6ca4d9b8866 0x140c16a87169b3b)))) (q (q (q (w 0x368635c87609b3f 0xe4c1c5857b02b1 0x22e42c180710e9e 0x44009872d1126) (w 0xf5c5378109001e 0x1cb44498b2b1042 0x20e401688b90b06 0x4400780130e62)) (q (w 0x1034387878c9173 0x150419b4da38822 0x221a2a0c8b9005a 0x15041e183e30ec6) (w 0xb3c4374541805a 0x15062a0886690df 0x10e2433c86f0449 0x2c44010486f9012))) (q (q (w 0xe8406883189173 0x1de4367876c9b4b 0x19d443d883f1b4f 0x3c6b888930cfe) (w 0xb41f180130022 0x19bc6c6809e9ae3 0x35c44438b1110f6 0x17ec69e8675107e)) (q (w 0xd5441c835b1052 0x3c00980110a82 0x42419e4da9805a 0x18741128da91b57) (w 0x32a4453882107ae 0xd5441c835b1052 0x3c00980110a82 0x327c1c84da9805a))))))) (q (q (q (q (q (w 0xf5c6d482790da6 0x19d443d8821107e 0x221c3378b11114e 0x20a42fd8d3d1ae2) (w 0xb41aa883906b6 0x4c0088ca90a82 0x1d8a64fcd75001e 0x3c414883900ae)) (q (w 0x221e44380130022 0x4404c81091afd 0xbc44d4d75805a 0xe4c3a78583117a) (w 0x564425838b1126 0x221c41083d71aea 0x20a469e8d71193e 0xd7c1aa835b1072))) (q (q (w 0x1c40098011001e 0x17ec30e8541005a 0x1c62c6874e805f 0x44009800f1b29) (w 0x11740a9809e910f 0x20ec2ba8be3103e 0x9e46cc8d9b083a 0xe2440786cd0272)) (q (w 0xe8443d883f0716 0x221c3a4867f0cea 0x186441084cd07ae 0x1c8439182f90c2e) (w 0xbc43988490046 0xd6c41481e11136 0x440078541005a 0x352a04fc3930026)))) (q (q (q (w 0x12742ba881f02a6 0x1b3409c82790cca 0x21ec41f838b0712 0x19bc3a4867f0cea) (w 0x4445388210726 0x279264fc00f0026 0x185c30085ff028a 0x229c41083d7193e)) (q (w 0x21cc42488410046 0xd6c41481e1005e 0x440078541005a 0x3c6ca8ca90026) (w 0xb7a420c0130022 0x2fcc11a82af1b3a 0x1fa440384390092 0x133420f89eb0f52))) (q (q (w 0x210438f86170c32 0x27c18a80d1019e 0x78444d88490046 0xd7c446835b1052) (w 0x440078541005a 0x21ea04fcca90026 0x2b5c33f883f1a8e 0x36646cd883b110e)) (q (w 0x185c30c84cd101e 0xc6418880d10e42 0xd6c41481e1013e 0x150465488490046) (w 0x226c016802f10e6 0x8e00780130022 0x1992017c63b14d9 0x31ac449409f8d9a))))) (q (q (q (q (w 0x4c008800f0e5a 0x44007889b0046 0x1dbc3b6400f8026 0x3c1aa88568023) (w 0x3522007c02d0a82 0xd7442740138dc6 0x3e0168541001e 0xcea011c6450e89)) (q (w 0x15061f1802d86b6 0x21060ed82fb0629 0x21261ad83d71709 0x213e0ff8c1d0c41) (w 0x82a317c6cd0c5d 0x22c441848578392 0x18d2439c6a50d5e 0xbdc188487b8dbe))) (q (q (w 0x5ec0e04887868a 0x21ce0078872993f 0x55a654c6a50c69 0x2f6c5e74d4982ea) (w 0xe325e7c7250e96 0x293a6a5c18102ee 0x3c34a4d718ef2 0x27c600789f08d2b)) (q (w 0x27ca03cc00f00f1 0x3c51949f3801e 0x297e0078a5e9467 0x2e2a2d8c00f0b61) (w 0x3c5be4b8b801e 0x22c600788b096fb 0x2f7a022c00f0089 0x3c0214bdf801e)))) (q (q (q (w 0x25e00780968087 0x24a020c00f0081 0x3c5f34093801e 0x256007809497cf) (w 0x2fa25fec00f17f9 0x3c63d4be9801e 0x320e0078c8298f7 0x1f122f9c00f0be5)) (q (w 0x954468400f801e 0xcac0eb81e103ee 0x237446c8b6f16ca 0x2ac1d683f707c6) (w 0x1f161c983c3015e 0x5c00c8015106d 0x28dc1954837919a 0x334a51bc3c913c2))) (q (q (w 0xa430d4d758c1e 0x1e2c2fc4d7f8056 0xbcc38e4d998a4e 0x6840854d9d8f02) (w 0x6444b4da98f32 0x36b646c8017002a 0x1dc46d7c6eb16e1 0x14140b389ec9b63)) (w 0x36ce61885df0bc2 0xe7c1e987f9101d 0xdb58732 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3758301189),(6,15089733908562725355524),(7,1013405584878485648),(8,1148557009375576254),(9,1062978720179380399),(10,927837191354343568),(11,927837191689978000),(12,927848737300267152),(16,1080970574069645424),(17,9445854494552153850025),(22,855784545857093782),(23,1085498367583641769),(24,71939609554645283163668642),(25,14647160669581399343108),(26,106663500726279),(31,106663500726409),(32,106663500767378),(33,106663836401810),(34,109414427410578),(37,145138219417609),(38,145140366901257),(39,145140367032329),(41,92369178460297),(42,109961364504713),(43,5152346111994870396957822315569193),(47,1564799),(52,15089778950057228369924),(56,68725584134173),(60,112161730035856),(69,14942214005766452543494),(73,106663500832914),(74,106664373272722),(75,113812473921682),(79,1085497268340842698),(94,1270064574820999191),(105,1243008891927830546),(106,1243022086335799314),(107,1243022086335823893),(114,98966449619093),(115,954862087519248530),(116,954862087519273109),(121,1252017190694215698),(122,76775644793424633605349429),(133,819742003801809042),(136,68726725124165),(162,68724644552745),(175,76775054497614274899697717),(197,1144037462735388731),(200,123156108107928),(213,1297054836638056472),(214,1297089471455674396),(224,1008894837821505688),(242,10773132750418941878306),(246,98967523492005),(247,94569275629730),(248,98967322140834),(249,98967590576290),(250,98967590600869),(260,10846928735012546469922),(261,10847144907794660253730),(262,10847144912193109418018),(273,819750800968704162),(274,1035923583082487970),(275,1035927981128999074),(276,1035927981531660455),(277,1035927981531652258),(280,8389533756),(288,14228611241),(342,1342104578082299938),(363,572019280452116521),(365,1369121227842879528),(366,11216124826914795126824),(367,1369155862660497452),(368,1369155862660481064),(378,1080961229026328744),(403,104466222637215),(404,172884213834883293242057598706275743481860),(445,270246767524782099),(477,1148557002932166713),(528,45084607799346),(540,1459208065542299714),(545,112163609419970),(546,116561655931074),(547,116561924366530),(548,116561924391109),(553,1468216364308684866),(554,1468229558850871362),(564,1035941177416278210),(566,436889300794646560),(578,74962256325246108887744678),(591,2072583),(605,128656686538949),(609,2072593),(627,5302198277),(628,9445588753034933149851),(649,12396644407632502292552),(650,12396716465226540220488),(651,12396716473473078771788),(660,1008921229322191048),(661,633897843965317322347101356192),(662,1080987069898670284),(663,1080987069898670280),(666,1801489334542024722),(672,1148518521636176022),(714,436899197137412125),(725,1015825),(728,1085497818096042128),(729,1810577),(761,7600842271575050961040),(763,633898146602654643770208157857),(772,58829979541554),(788,499949591920762906),(791,8892389116999288537254),(814,817073675336435017756311044138),(830,127558851551271),(842,1139541013624488080),(846,138554573168874),(847,130857655681133),(882,9445746380121671336093),(924,65289410679062857581273236),(927,12684599404),(946,69826169659454),(958,91882531741305218944827432),(967,14351864145614343290884),(968,15705251985),(969,8560329705424172949700),(970,1769969080590188548),(971,14647012050793696116740),(972,127007888842902),(973,14794631044877875544068),(974,15089787958356128956422),(977,3252489),(978,17047388351),(979,1062978720179642575),(980,14610163604140780027908),(981,14794640053176776130566),(982,14942204997467551956996),(983,1787978535659913234),(984,752135226389880882),(985,9445818463007429746864),(986,1153054011328946352),(987,963155738054457713162245505030),(988,1751949738640949266),(989,9445579743636118282393),(990,8302007711304393064584),(991,3252501),(994,77078355913225349328470069),(995,3186971),(996,3219739),(998,9740241199025705254936),(1001,3219749),(1002,3252517),(1003,3186983),(1005,9445746379021891272861),(1007,3186987),(1008,3219755),(1017,3219773),(1020,3187007),(1022,193137688850243785514731831302),(1024,106663500726277),(1026,3219781),(1027,3252549),(1029,14499438098204019703812),(1030,30789882757125),(1031,14315015698961427202052),(1032,3219787),(1036,3219805),(1037,106663500726289),(1038,106663500726417),(1039,981891382267494490),(1040,873800593164091450),(1043,16913473660),(1044,873790697559441448),(1046,3187055),(1048,1035934577795940454),(1051,927837191354384408),(1052,873797294629208116),(1053,900826588974825544),(1054,9445818436615727816864),(1055,1053948976305422442),(1056,30789882634260),(1057,12080996517),(1058,128651249950725),(1060,127006143865001),(1061,139100771770522),(1063,3800470662737129971748),(1065,69826572541994),(1067,10847144907794861588519),(1069,1121528812863561912),(1071,1148547110146531482),(1073,1071985917487964335),(1075,8707921675158453280930),(1077,1144020968852832382),(1079,1837510434241421378),(1081,7158066364011812626543),(1083,633901772789214102029219545124),(1085,1148547113099509926),(1087,1058450378587496602),(1089,130857723322411),(1091,544968543952085028),(1092,17613853160288775911932482322849480708),(1094,1116999371088609400),(1095,8265069193209423577184),(1097,1135013769598091388),(1099,873798394140835894),(1101,116561252991122),(1103,68726389317673),(1105,130857655943341),(1107,562982392772861993),(1109,855785096552472739),(1110,9298240007917838893258),(1112,1071983717927633042),(1114,923340188796805266),(1116,8855310942778535436391),(1118,67707889552622769098694749),(1120,1071986469458288813),(1122,8855509141296394911912),(1124,104465954168979),(1140,981897980142665818),(1258,118760544854169),(1259,1071986469458452675),(1260,14462598659850004201478),(1261,1582191371073917402547305542893572),(1262,2089281327771555914135819929124868),(1263,986402131136774339),(1264,69826370822199),(1265,104466155479194),(1266,1541626551262151142884897198227460),(1267,130857387548838),(1268,1058450378654703789),(1269,14499483139698522718212),(1270,1582216129875072045039775274549252),(1271,110514207400086),(1272,8781708628913437245584),(1273,1139532216457855120),(1274,3800308533151081578537),(1275,111063963557957),(1276,77380144799410672119685280),(1277,7010609527555657932954),(1278,1067474072664383642),(1279,8634112177563251892320),(1280,1076469725167599760),(1281,68726859587658),(1282,1085496718316355754),(1283,65289632134584929007206536),(1284,1121523314097201315),(1285,8781695141206178521257),(1286,1071985917487964323),(1287,65289410679062857581273238),(1288,7248601124),(1289,562982392772861988),(1290,1040432681274597526),(1291,117111478861974),(1292,14228742341),(1293,3252551),(1294,127558852616358),(1295,5570592804),(1296,9187523498183606435976),(1297,9408924972109151125670),(1298,3252519),(1299,6912770084),(1300,843781),(1301,495452590436900937),(1302,68725987041340),(1303,121510263562434),(1304,69826572509246),(1305,139101912670352),(1306,9187564043772244574344),(1307,69822771565387615849340978),(1308,127558852329583),(1309,1067476271016558792),(1310,14351918195407746891782),(1311,132506722296015),(1312,118760746279062),(1313,188421),(1314,828762948092846230),(1315,104465887043734),(1316,140200283381914),(1317,1040432681274646678),(1318,70124486727690471777525896),(1319,1153061708514517182),(1320,1958015),(1321,9445818463007429755055),(1322,9445818437715440771232),(1323,139100973129882),(1324,11732701222670459912222),(1325,68727060881444),(1326,252230719546728493),(1327,1139543212781961360),(1328,8523489359),(1329,69825498570784),(1330,68726725288027),(1331,927846537807249552),(1332,130857454854345),(1333,1148521271623344282),(1334,1071984270166646953),(1335,102816686727318),(1336,13423149193),(1337,69826572509222),(1338,6912786470),(1339,7382818886),(1340,8523276319),(1341,140200014946454),(1342,77380587593332631719747760),(1343,1884165),(1344,101167351931007),(1345,8523669583),(1346,986392784549527699),(1347,100063678734341),(1348,252231819259576340),(1349,8389533788),(1350,9335137973273452019881),(1351,62128917127200),(1352,4611965274043435073562),(1353,1085498367583789222),(1354,127007083143318),(1355,117111277166742),(1356,77380661380308926490812592),(1357,69825498677327),(1358,2693476858882863341588),(1359,128106796474565),(1360,9445881463366983557173),(1361,104465886945446),(1362,1085495069048692899),(1363,70126220762173494508462216),(1364,8560329682332281020552),(1365,12282224793),(1366,3187019),(1367,2271904730338006148787891343589382),(1368,68727060914268),(1369,9445881463366983557145),(1370,8389484636),(1371,9445525687243161583677),(1372,15101272209),(1373,9445881487010913714336),(1374,2072721),(1375,1071983718397690025),(1376,91816603738210),(1377,6826056495327844024342),(1378,140754603065527),(1379,265743167897444377),(1380,65289853509024612403929224),(1381,279253966913970198),(1382,828759099197349949),(1383,130857387499689),(1384,6752301057431987060872),(1385,62129588420676),(1386,7584178244),(1387,8389484604),(1388,463924642386993193),(1389,68726658138172),(1390,59380205199433),(1391,9445579743086698168480),(1392,69826169856038),(1393,8523224525001905701009),(1394,508966138030923824),(1395,508967238280945737),(1396,7248633892),(1397,1044962120432017571),(1398,1071983718196240547),(1399,53331682910233),(1400,9335137999664952508592),(1401,8523751531),(1402,131404995027042),(1403,851211119455780900),(1404,252230719546662932),(1405,56629412667433),(1406,12684599388),(1407,65289853509026811628535944),(1408,60480052191267),(1409,123707340300424),(1410,7969952786285869867061),(1411,8707773009638753968239),(1412,972878135564640392),(1413,62128917282889),(1414,495452590436704297),(1415,15905603652),(1416,8523751527),(1417,77380440019383342121746608),(1418,9445818463005818880127),(1419,7969930299079226622021),(1420,59380540547113),(1421,495452590436933699),(1422,117111277412505),(1423,140754602672239),(1424,499930348655099951),(1425,9150666052577101668520),(1426,1053937981860438183),(1427,130299040538665),(1428,105015642562618),(1429,68725651234869),(1430,633902378027508740759324074090),(1431,131951127142509),(1432,2693476858883266084889),(1433,9371981917425580884038),(1434,9445818464105330507885),(1435,140204444147857),(1436,68727060840516),(1437,8523309111),(1438,8523702375),(1439,9445818463005818880111),(1440,193132549993065123368197554182),(1441,14610172612439680614406),(1442,7584178212),(1443,16040058942),(1444,141302344851568),(1445,1071984270166532259),(1446,8892375605644878651501),(1447,6912884786),(1448,855787295843999891),(1449,855787295844130979),(1450,7010609521507941220505),(1451,104465886945319),(1452,68727060938832),(1453,141304223899760),(1454,14295375924),(1455,117107719594035),(1456,8389402653),(1457,68727060881476),(1458,270248416993779748),(1459,8892371085552576864365),(1460,360328107062009881),(1461,15705358435),(1462,1787970838340345922),(1463,102266795630643),(1464,140754603065519),(1465,140754603090095),(1466,1153061708514156719),(1467,4169401049959085973529),(1468,131957099831405),(1469,4612194984016065863753),(1470,1139534415615328400),(1471,1040435979809480854),(1472,571990141984759834),(1473,127006345191593),(1474,1040435979876753577),(1475,11953976590309819449348),(1476,3431364644477501587485),(1477,8781708629464334024848),(1478,7248633924),(1479,7382818854),(1480,139654084591719),(1481,8633950013894020661316),(1482,8892402627797768020144),(1483,131955623436397),(1484,68726658187332),(1485,1058459725174702275),(1486,9445854480807251869865),(1487,68727060832347),(1488,508967788036612144),(1489,17047388270),(1490,188181697009966716149051817988),(1491,1058450378654703779),(1492,68723503505429),(1493,9445818464106941358256),(1494,562980743304069149),(1495,1053968765031374916),(1496,7010591507108827471980),(1497,128657088454765),(1498,1144042956669296708),(1499,9482639868269090504880),(1500,128657088553020),(1501,128657089077373),(1502,4685981961960171184183),(1503,68725651185693),(1504,102265051635858),(1505,4169450608248899780682),(1506,1058450378654703791),(1507,252231819058356271),(1508,563012083009724507),(1509,188188649182078809048271159300),(1510,1044962120431952041),(1511,170159130026328651384667212895127003594756),(1512,1080992565644222523),(1513,981901275388715101),(1514,1144042956669296749),(1515,1135043459767836859),(1516,4611938249146934468633),(1517,68725986730013),(1518,8634085152667758051421),(1519,118760276246674),(1520,13893140675),(1521,1085498367583789254),(1522,1071985917823500450),(1523,8892402629445491589264),(1524,72846562340409221231902864),(1525,752701395874716453584777805832),(1526,1071983718196175011),(1527,131403384914083),(1528,123156108116120),(1529,4464440855001540362265),(1530,1053942376752324662),(1531,990912327766794394),(1532,819747501359702073),(1533,2292152470062705267505270049783812),(1534,8781708629464333967504),(1535,1044953874698936456),(1536,140200820195472),(1537,9150593986731625611357),(1538,279255616248537126),(1539,819754099503210553),(1540,1582171564033141253508066162376710),(1541,188180185373013794954013704196),(1542,53881573171253),(1543,794641),(1544,409872651033698323),(1545,109958746873863),(1546,119989245278008415965200388),(1547,188180185188519328770460614660),(1548,123875410563966681466545386598760192196612),(1549,21103076649220553042591711637287256068),(1550,499930348118155300),(1551,1008921229187940551),(1552,571989592027619350),(1553,131957100544127),(1554,572015983460802601),(1555,91882494613610099357548552),(1556,11275305000),(1557,104465954168985),(1558,76775349875233827682164937),(1559,77378263064857770290020432),(1560,68725986926665),(1561,53332421484617),(1562,9445818464107209556049),(1563,1085496718383702182),(1564,11602063191268180810261743835926704999736040013828),(1565,53882177216562),(1566,9371954894728304484405),(1567,252231819058339862),(1568,1825622385347197452350347825774596),(1569,9371954915621106802841),(1570,9445818464107209818285),(1571,4665206772184756009858194104090628),(1572,8117553791813754781842),(1573,9187491959788853690504),(1574,12752183449),(1575,98531217794714170529488921),(1576,2515296122368746694291070814126084),(1577,1416248422593000071080116403602661934895251460),(1578,819740354534367378),(1579,15705137349),(1580,572019281995718711),(1581,69826572542014),(1582,1085496718383702214),(1583,544967994061987881),(1584,1765437995051483176),(1585,2039932),(1586,59378191736873),(1587,5503361059),(1588,62129789739085),(1589,8389042221),(1590,17047724158),(1591,130857387450534),(1592,360328106927792153),(1593,752131927318011940),(1594,136355146301539),(1595,130857387212951),(1596,117270416625519060339261444),(1597,7600842276523591581840),(1598,1153025970829394079),(1599,30789882683409),(1600,68727060521013),(1601,69822808711140571769716880),(1602,127007083389081),(1603,77380439920273909521522832),(1604,837765199746654375),(1605,140752589619345),(1606,130857387499686),(1607,132507124949193),(1608,12212095882857438904326),(1609,8855491096657959706676),(1610,8855473082259450224692),(1611,128654940856372),(1612,116560447397947),(1613,16980017204),(1614,12080611380),(1615,1008927823371681944),(1616,544968544220520489),(1617,1459207515786485826),(1618,219908366032931),(1619,12282175615),(1620,127006881923183),(1621,1080990368634232943),(1622,1416267477408586064645015188729272055726391300),(1623,2039825),(1624,628946082147734598495022522409),(1625,139653412798563),(1626,9445818463007429755053),(1627,7010591510957654343704),(1628,508967237542584389),(1629,614080526323379183558149144696),(1630,510089935508051612032952303656),(1631,237712598388855283939478208516),(1632,283757564930498568),(1633,17047691390),(1634,9777116656828877504516),(1635,927840490963058740),(1636,1008921229322182856),(1637,15033368672),(1638,563016477834649641),(1639,1148521271623344298),(1640,8389091373),(1641,445889352217042980),(1642,16980574328),(1643,2576175533993429081202117989941252),(1644,572018180873592840),(1645,118479416146543790858043398),(1646,486421748863377444),(1647,900763910636969992),(1648,53332421509197),(1649,418867204697006109),(1650,1157564204669861942),(1651,17946525254988178066505564971363074052),(1652,13624737989),(1653,855785096552505507),(1654,252230718942658568),(1655,30789882683399),(1656,1071983718196240559),(1657,4685972937716472815641),(1658,6510190624),(1659,120960977551519),(1660,9445746380121671336095),(1661,3800308534800416170025),(1662,68727060471853),(1663,68727060521005),(1664,117270416625526756316676100),(1665,11990725945674023698436),(1666,508966136889843753),(1667,68725986779165),(1668,69826572173359),(1669,9298172423680214138904),(1670,16980508784),(1671,1053968765165641839),(1672,104466155413658),(1673,12433447803443052937220),(1674,69826572148783),(1675,7584202769),(1676,64078676578567315838517284),(1677,128658296529009),(1678,62129588052009),(1679,172884213469760300553041749172905796747268),(1680,990912328102273181),(1681,103366643630143),(1682,68727060693040),(1683,16712073328),(1684,8389533713),(1685,1342130966160039973),(1686,59380808982573),(1687,120960977592474),(1688,8855310942778535420013),(1689,1153061708111863998),(1690,1139543212849717450),(1691,136902218104978),(1692,59929893929037),(1693,1751954682080706564),(1694,59380205002793),(1695,9445746380121402900633),(1696,59380808982569),(1697,140203907670199),(1698,436899746758762521),(1699,132506923622601),(1700,851282594758877330),(1701,995399983804268701),(1702,571987942693027887),(1703,7951019024977553058324140567691270),(1704,4685725226541284319257),(1705,71637525696216612669448346),(1706,828762948495548566),(1707,68726724976693),(1708,8781505959233624285350),(1709,8781690615065019236521),(1710,270246767524896803),(1711,8523751503),(1712,8523309087),(1713,1080995314088116392),(1714,104466155479210),(1715,67707889552622769098694769),(1716,139100973129898),(1717,188185324230183448801647394820),(1718,140203907727543),(1719,7181320242),(1720,140203907670206),(1721,12175256455500821782597),(1722,490946789235949621),(1723,106663500726396),(1724,307032101584110996091390001156),(1725,104466222637083),(1726,405634195730033641538971163176512285605923),(1727,884741),(1728,104465886789671),(1729,1035932928931324066),(1730,102816686727321),(1731,12550856857),(1732,8523096095),(1733,129758144356554),(1734,1085497268340744399),(1735,1153061708312830135),(1736,12396784036264589008972),(1737,77380144857966264442429647),(1738,959373384130642044),(1739,117570471166459235906142212),(1740,8892344074404938457248),(1741,4899495972),(1742,9335137998565172445353),(1743,8892402629997260054577),(1744,69826169856062),(1745,5152356036069322127097291221696672),(1746,4611938249145994944537),(1747,140203907702974),(1748,8523355139287576412306),(1749,104465886920863),(1750,927841590474686518),(1751,140754603008175),(1752,140204712976559),(1753,170157302216080565056151654652525940883460),(1754,170153812404372038469782069836555776819204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456873,get4 s2456873 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456873 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18b256ec68915b9 0x36e631d8db7842e 0x15bc0c681631811 0x1b640074c098aee) (w 0x36ee00f862b0c62 0x17046d686d9191d 0x1c5a6dec7990342 0x36fe36c86330582)) (q (w 0x36fc2e085c51b59 0x36ec6de844709be 0x18e446c845f0f26 0x14c460a47938a4e) (w 0x13840c08078982b 0xfd404d86f29b77 0x183c3924dbd85a2 0x1a141ce880e9b7f))) (q (q (w 0x34226e0c74b0e9e 0x1e7441a4dc38562 0xebc1d880789b8b 0x372613d866a9b8f) (w 0x360e19c8d83066d 0x254c4bd8c2512e5 0x373633886569b97 0x10326e7c2f30e29)) (q (w 0x74c0b881ef0476 0xc8419a83890716 0x374603983d706aa 0xf5c6e8817313c5) (w 0x186439083149ba3 0x375628a85e49ba7 0x88a684c3cf1a11 0x2ca446c4dd796a6)))) (q (q (q (w 0xf02594c2f705f2 0x2aea6ecc41507ba 0x2cb255dc0af015a 0x2c4057866f0cea) (w 0x376e0aa8580965b 0x14526eec8150a29 0x1de438c4d139a26 0x378613481cc9bbf)) (q (w 0x203c3cb87df05f6 0x222c05088470f52 0xe845d483189bc7 0x378c0fd87969753) (w 0x211c05087a91116 0x3796344874a9bc7 0xe3a6f3c6750c2d 0x69c2f04de982aa))) (q (q (w 0x3bc0d3811c9bd7 0x2ae655c8c8a9bdb 0x2ae2645c04f023d 0x1b143b04def8f06) (w 0x2bc36a8b129be3 0x3ac0974b138162 0x33f44f64df3819a 0x347c6e04df59a12)) (q (w 0x2843fe4df799fe 0x211c51e8df71116 0x1e2c47c888b0142 0x240455c877b120a) (w 0x1246604df79bde 0x37dc5c188d106a2 0x2ac46c8b03119a 0x23c04885b911d2))))) (q (q (q (q (w 0xf0c35b86b5011a 0x1d7c35788f10ec6 0x1e2c47c878911fa 0x37de55c877b120a) (w 0x2a2c2c6858b13d5 0x27643988cc719fa 0x1ad435b8df707a2 0x16e4474875f0ec6)) (q (w 0x23c04688470122 0x23e4472888b0142 0x2ae43bd89050f16 0x23526fbcdef1202) (w 0x37e6066831301c6 0x2b243af84b9160d 0x2c4435188f108be 0x2ac036806f0dee))) (q (q (w 0x24448285b91bde 0x23842ae80b10b86 0x2ae45a488e51bee 0x2c1e21684689573) (w 0x1b440e815504f9 0x9ec0ab481d811e 0x234035881d0036 0x9740e781f2903b)) (q (w 0x73c12e4b4984be 0x37be05780ab04be 0x2ad26fbc683101d 0x1ca44724dfb8b0e) (w 0x37fe2fd86149bfb 0xcb2700c73111c9 0x4dc0758df9159a 0x2bc05680ab026a)))) (q (q (q (w 0x1d241e88c38959b 0x186c61f832d18d6 0x1cb421880eb1202 0x3340b5853d025e) (w 0x23440f08887062a 0x236417b8acd06da 0x211c2d98b09160a 0x222c05680ab0142)) (q (w 0x37f447e8ab911da 0x23c0468e01198e 0x23942a7810d0122 0xd6c1eb840c959b) (w 0x2762582c0af015a 0x23645948d511a12 0xe4c4f58b050826 0x2a2c3c6874d0b1e))) (q (q (w 0x28442386f70cfe 0x1d7444580af015a 0xd3c4808c6b17b6 0x38046638ab911da) (w 0x23f4048808f011a 0x35446a74b099bfa 0x27ac46c8b2985ee 0x1d2c1c9858f160a)) (q (w 0x222c05088470e9a 0x2ae44768bdb069e 0x222c0508b289873 0xae45c74b29869e) (w 0x8226a7c6c50ec2 0x11c430c862303b6 0x14546fcccc108e6 0x27640d385e50ec6)))))) (q (q (q (q (q (w 0xe4c4788d751a9e 0xd6c1eb8b05170a 0x205c3ee8b2911b2 0x1a2403487ad13d6) (w 0x2844238b091872 0x31ac5ed822d1116 0x23341a78abd1202 0x331c55c88ed159a)) (q (w 0x244047808d1c02 0x2b0a582cdfd11fa 0x23840fb8cd90226 0xe4c534840d0c5a) (w 0x18ec1e98b4d0e9a 0x1ad43d688f90ffe 0xf0c2c788f10d4a 0x298c54d8a830ebe))) (q (q (w 0x2c1404380890ec6 0x2af44808bdb18d6 0x2b4050884711ba 0x233455c88ed015e) (w 0x2347008cc7159a 0x23e2044c091011e 0x236435a8aa90c76 0x2a0c59d875f11e2)) (q (w 0x276a561c0af0156 0x366c0e18d15019e 0x7cc47088f9062a 0x2b8c320863b03ae) (w 0x1b4423835b1552 0x222c05780ab0142 0xbe456688cd069e 0x23c0468e01198e)))) (q (q (q (w 0x2245618d610122 0x23620e1cdfd11fa 0x22447881c31676 0x2aa659d80888387) (w 0xf0c3578b5b0829 0x2bc05687630ebe 0x353c51e4ae386b6 0x2364571890118f2)) (q (w 0x358456181c31552 0x222c05088470112 0x38046638ab911da 0x226048808f011a) (w 0x378c39686751201 0xa4c06880cf11ca 0x1c8c20f8311062a 0x213c55c875d187a))) (q (q (w 0x2b34466834f0bf6 0x37f447e8a27099a 0x2244688b1903c2 0x23c0468e01198e) (w 0x145457741c38122 0x187c3618c531553 0x1e3c40b841b1b36 0x1c94407806905fa)) (q (w 0x2f6c6358b1118ce 0x23b444580a1108e 0x17ec56688cd1572 0x2c640f08a27099a) (w 0x3804663808911a2 0x70c048808f011a 0x2b0e55e89008387 0x33c01941c38386))))) (q (q (q (q (w 0x78444583150e4a 0x23440a287a918ce 0x24046358bdb0112 0x2b34466834f157a) (w 0x38046638ab911da 0x23f4048808f011a 0xce42380a11bfa 0x366c47c8b6711c1)) (q (w 0xbf469e87970cfe 0x319c3d480330e42 0x24045ed8c6b028a 0x222c0508847157a) (w 0x23440f08ab911da 0x2347008cc70112 0x70c4788091011e 0x1245f58bf28067))) (q (q (w 0x1fb448084390cfe 0x1a43d6872d1012 0x133420f80d111ca 0x186418883150526) (w 0xcc38f87231a7a 0xd3c04488d103c2 0x2844238acd119a 0x38046638dfd11fa)) (q (w 0xce048808f011a 0x2a4a044c0eb0f31 0x1b7c64641c38daa 0x70c47c8b4511ea) (w 0x1bea549c033120a 0x234447a822f0ce2 0x18d432086a50dbe 0x23e4549845f0c62)))) (q (q (q (w 0xcc48281f70386 0x235439588fc9527 0x2b52566c3430692 0x1b7c47a8791162e) (w 0x23e405880ab0c6a 0x117c01989050386 0x23441f18b848387 0x2a8a3c8c33f06a2)) (q (w 0xcc4828ae387c6 0x2b0a577c8d103ee 0x17340ac4ac3914e 0x234035838b16a2) (w 0xcc48283e3067a 0x24045978616960b 0x100c1d68cd3149e 0x2b0c46e8b050726))) (q (q (w 0xd5466381e10f22 0xcc48283e3066a 0x244047808d03ee 0x2cdc47e479195de) (w 0x1e4601989050f22 0x1444527c6710df1 0x1b7c47c88f515df 0x2ae447686a50daa)) (q (w 0xcc4828a9311c2 0x18fc5b488d0960b 0x2c1431a844b0c5a 0x2a4c470851103ee) (w 0x2c2647c8ab911da 0x179258bcdc50d95 0x44e55c88ed0226 0x2a4c4708a8f11f1))))))) (q (q (q (q (q (q (w 0x2c5a594cab911da 0x185a58bc88b0142 0x2d72597c601038a 0x27ac405828b06f6) (w 0x6a4597820b0fb2 0x1be437f82bb1652 0x187444580a1108e 0x10cc3168651045a)) (q (w 0x2c2423a88e5086e 0x112c3c888d9159a 0x14440fb8b050c6a 0x238455c88ed11f2) (w 0x173425c4b299526 0x19bc5a6c665085a 0x18d4048806f1652 0x7dc0198905160a))) (q (q (w 0x1f5c3f382da9653 0xa2415d8b518416 0x2d1437c86ff165e 0x8b459488f50ce2) (w 0x23e42888b090ca2 0x23b454988e10c3a 0x7dc582862d1572 0x2dc1c083d49613)) (q (w 0x46c196828b050a 0x77c076830317e6 0x22c4f5880b0ffe 0x211c0d381a913b2) (w 0x124019888b0142 0x276a142cab911da 0x28442380ef01da 0xa1408e43039116)))) (q (q (q (w 0x141428584330606 0x7f4024847b08f2 0x18dc46888fd03f2 0x18b42258b090c76) (w 0x23840fb8b050c6a 0x2b3455c88ed1526 0x2c4a142c79111b2 0x7845ae43038ee6)) (q (w 0xd44024823511ca 0x2bc38d863b11a2 0x23f436a82850162 0x1de401989050606) (w 0x2e92181c033120a 0x2d1455a82890b22 0x2ae447680a1108e 0x11e45a688f488f3))) (q (q (w 0x11ec23a8049086e 0x1a94159862b0896 0x241404886f90dfe 0x2ae447685110066) (w 0x19fc036806f0d46 0x1e4618188f91202 0x14440898b5f065d 0x44e5668ab911da)) (q (w 0x11ec2768ded162d 0x2392549cab911da 0xcc5668a930226 0x23b428882850c3a) (w 0x194c18188f91572 0x86463b85408227 0xacc0894a938dbe 0x2a4c46c86f90dfe))))) (q (q (q (q (w 0x23b42888033120a 0x23e4480867f1572 0x11ac18187910ca2 0x11e437f41138e6a) (w 0x2b5437c84370d5a 0x19fc55c88ed0a22 0x194411688f91202 0x1cd423583030f22)) (q (w 0x34ca089c11311ea 0x19c43ad88f50f8a 0x1cbc66383bb0cde 0xcc48285b30ee2) (w 0x11e6048808f011a 0xf7446c8c0511b9 0x1a943b683c307c6 0xeec3b884790df2))) (q (q (w 0xa1401989050226 0x23b418188f90a22 0x1cac46a41139572 0x1cac0f943bb9586) (w 0x18fc1b78def04be 0x11e605780ab00da 0x2b341ee83bb11b9 0xcc4828b3711b2)) (q (w 0x44c47e847911a2 0xdac68e8cc68777 0x244699841511ea 0x2bc056808f011a) (w 0x234401989050eea 0xc0c47c83bb08f2 0x2b22089c11311fa 0x2c405584590a96)))) (q (q (q (w 0x1d341c98a6a8157 0x207464481d30446 0x1a8c33f84b90cce 0x18d432088f9115a) (w 0x244037862b17c6 0x241436f808f00da 0x2ac39689010066 0x2ae17b832e80df)) (q (w 0x117c03740898112 0x2d72037c11311c2 0xa1446c8acd0112 0x1c5a044c11311c2) (w 0x23e433786d50c72 0x2c40578d1d0c2e 0x7842fe8033120a 0x8644688731198e))) (q (q (w 0x1bc47a80890386 0x2384047808d0122 0x111c24d406f8226 0x1be03788e48113) (w 0xb6a058c01f088d 0x27ac37c87e90d66 0x211c56e851115ca 0x2ae447685fb0142)) (q (w 0x82431141138cfe 0x10e408e841b01de 0x1acc3588a3d034e 0x76c2fd86151116) (w 0x202440787d714b6 0x27ac3d0804f00d2 0x2f6c42380a118d6 0x2c6455c88ed069e)))))) (q (q (q (q (q (w 0x240433f806f11e2 0x106c21c41c3957a 0x1a440481c30c3e 0x19fc30a80a1108e) (w 0x23c45ed8c6b0bf6 0x23b455e890100de 0xe4c55d40a19572 0x132c54541c391ba)) (q (w 0x17ec30a81130142 0x2f6c33f8b1918d6 0x2af4480806f11e2 0x244047808d198e) (w 0x1cc447e8ab911da 0x2aea050c8e50e52 0x1d3446e83930ef2 0xf743b641139aae))) (q (q (w 0xc0e3678779050b 0x23621ddc3a71575 0xd541e188d119f6 0xe4c20b8413107a) (w 0x2cb405780ad0e9a 0xeec46e806f11e2 0x241405088f90ef2 0x2acc55e89010066)) (q (w 0x1de4472872911fa 0x28447c8033120a 0x1bc0898cc680df 0x2340488779165a) (w 0x23e40198905011e 0x1be55e89010142 0x23e2050c67f1631 0xcc482867f165a)))) (q (q (q (w 0xeee10883348227 0x241445381c30e99 0x105a0e1c1130066 0x2b4036806b1bb2) (w 0x70c468406b815e 0x1bc466806b06da 0x2346638aa11202 0xcc4828091011e)) (q (w 0x1b639f841680d7 0x2404089806b06d2 0x233405780ad157a 0x199a035c8fd00de) (w 0x1de447c411384f6 0x70e0358033120a 0x240433f8d5711b9 0x2347008cc70386))) (q (q (w 0x2ec223cc091011e 0x2bc056847907ba 0x240433f8033120a 0x14f447240ad8386) (w 0xc542428431019a 0x16cc47a86df18ca 0x2c646eb85fd11e2 0x229c17b88dd1a7a)) (q (w 0x100c46888d903c2 0xcfc1fe836d06ba 0x19fc7008cc7015a 0x24448081c30dee) (w 0xcc482808f011a 0x1dc4035806f119a 0xce019890500d6 0xca035c1d103dd))))) (q (q (q (q (w 0xa2c11940339bfa 0xd6419c406f851e 0x161c2ef408d8202 0x2461e48c04811f) (w 0x2b6487872d1239 0x299a057c01718f5 0x8644dd41c38066 0x5c4584479926a)) (q (w 0x121601980150032 0x5c00a80191061 0x32462a45b38066 0x1e8627b8b068f23) (w 0x328a3e2c2c71911 0xd6c6aa481d883a 0x211e36c8db8907b 0x3732445c50117c9))) (q (q (w 0x21c462348a78bfa 0x23360528b409163 0x3d20afc75d02bd 0x1d7465840f5860a) (w 0x15e116805691a3 0x339a46ac3a11b69 0x27437748d98152 0x19e469646ed8dda)) (q (w 0x23763298bae8ddf 0x3d20afc30502bd 0x8b446840f58eba 0x15e182805691a3) (w 0x1d2a470c2ff146d 0x10419e48e597a6 0x5c00a8dad0086 0x23b601985d71802)))) (q (q (q (w 0xb3c057c033015d 0x23d6028825c91e3 0x280247cc05104bd 0x135c22348fd833e) (w 0x224a480c4970932 0xcc00b8019002a 0x28de3738b70920b 0x2e2a533c1a111e1)) (q (w 0xcd2535c03304f2 0x120c2714a93842a 0x2f4c4c744818902 0xcc00a85f28907) (w 0x2a8606481568be7 0x2492559c67f12e9 0xbfc49d4ab983c2 0x17f45cc4abb927a))) (q (q (w 0xaf42758aae957b 0x2b0e3b1875f0ade 0x2502566c3e5198d 0x70a582c72b0e52) (w 0x18b43158b0789fa 0x8843164b098346 0x4140a880ca9627 0x2c5e109825a820b)) (q (w 0x2a8a594c74b129d 0x16c438c4b2d842a 0x2cde01985ed037a 0x2d060d081a3066d) (w 0x24f25a6cb111295 0x13bc6644b5b8316 0x2df4519875a96bb 0x1c5438982f10a4a)))))))) (q (q (q (q (q (q (q (w 0x2e344a44b5f8066 0x2da6178841696cf 0x1c72566c3e71599 0x112c43d4b718c8e) (w 0x143421b84749733 0x2b362ea8acc975f 0x24ea5d8c78b1b9d 0x191c47a4bd38692)) (q (w 0x2f9635c894891eb 0x2b36566805f12a1 0x1d5c4f982730ccd 0x19cc4a447578066) (w 0x2a860cc8aa097d7 0x287261cc1070679 0x12cc13f4a1d8c82 0x10b425c4c3d803e))) (q (q (w 0x1e1c0114c4789ee 0xb2413e402386de 0x5400c882098ab 0x9f263bc033002e) (w 0x31e633586650596 0x1e263dc59f0b01 0x322601985a90b5a 0xc9a651c2cf0445)) (q (w 0x23f431643278346 0x23f601983390c62 0x32c601980191979 0x32f601986950ccd) (w 0x332615382a50641 0xcf2669c0331b8d 0x32ea673c76d11e2 0x30aa65dc0330032)))) (q (q (q (w 0xa8c0f94cfb86c2 0x35562fe8de69a5b 0xcc2d1859f00f1 0x284414983109aeb) (w 0x53403c4db583c6 0xcc1c4838b04e6 0x37161498d6a9b73 0x27c234ac0330d29)) (q (w 0xcc03c49f18066 0x28060198a0080f3 0x14a02ac03300a9 0xcc4f940538066) (w 0x28ce0198a3293e7 0x16c252fc03314bd 0xcc5c545b18066 0x2df60198b7c9717))) (q (q (w 0x62600c0331801 0xcc00a40198066 0x5e0198016802b 0x2ff25f3c03317cd) (w 0xcc5f44bfd8066 0x320e0198c8297d3 0x3a643c033190d 0xcc6dd400f8066)) (q (w 0x1b4436980148067 0xe1e1c38c549b77 0x1e26e3c26f0711 0x1e21dac3b50766) (w 0x5a6e6c3ab0752 0x28f46e0427784ee 0x357c1e68cff1a3e 0x16c268fcd150ec6))))) (q (q (q (q (w 0xecc4f445ad8b5a 0x375e45187c49b83 0xede1dc83b700f1 0x376638787050551) (w 0x36726f1c3e70ed9 0xd745374d9d8c76 0x1ede36087b69bcf 0xc826f6c2c105e9)) (q (w 0x1bac2f94def83de 0xd445984dfd8dd2 0xd44024811a9c03 0x1b6e36d88f09c07) (w 0x87c00b86e913cd 0x119c00a80448dd3 0xd5c5c24e0588ca 0x1f563ea87a886af))) (q (q (w 0x381e36b86d90be5 0x382637186e10be5 0xce2705c0171c09 0x70c1aa83df0be6) (w 0xb4400b4e0d87c2 0x21aa707c5010346 0x1c62708c0150032 0x13cc5644e138586)) (q (w 0x23f45c14ac98a96 0x385e519875a9c2b 0x8641ad863b1c29 0x386e1eb838a9c33) (w 0x382a70ec35b1495 0x382e23383e107be 0x387e08483e10679 0x1021f9c3f31b55)))) (q (q (q (w 0x30e46fe8dab98de 0x1121f9c3f3067a 0x86450e4c3988ca 0x388e17382549c43) (w 0xd8460082150675 0x85419e4e258202 0x4636e80109c4f 0x20fa714c3330c69)) (q (w 0x331c65880211a3a 0x1b5436f8c010dd2 0x2b142ea85d70dd6 0x541f88ce68dd3) (w 0x17542eb86e9020e 0xfcc2a28bec8dd3 0x23b4562c221067a 0x175437487690ece))) (q (q (w 0x272c5bb89b28dd3 0x1de43b64b77923a 0x38ae2ea80ae9803 0x17ca716c0fb0195) (w 0x1e642eb8e2f8baa 0x38ae2eb8e2a9c63 0x3062719c2cd0445 0x7ac1904c198276)) (q (w 0x38de36f8a689c6b 0x10ba58bc1e7162d 0x10ec24a8e3989a2 0x1b4436985f2892b) (w 0x34bc25d85809c77 0x104c1ae81c09c7b 0x18ec12e4e3f881e 0xf7c20a4e4185e6)))))) (q (q (q (q (q (w 0x185a722c2e71c87 0x1e2c4fc4e478cfe 0x384600b8e1093f3 0xf02724c5c50b82) (w 0x2f9a725c07500ee 0x10ba726c079095e 0x131c65f4e4f89ba 0x272c56a89c49ca3)) (q (w 0x39562fe86189ca7 0x252a68dcd1b1769 0x395e4e089331a82 0x24e45ea8d3d12a1) (w 0x2ed44e94e5993a6 0x397633a8d3c9cb7 0xfee1fe83fb0e31 0x24c272fc05f1cb5))) (q (q (w 0x186446e894903c2 0x398e3b18e5a9cc3 0x2a42732c6030c41 0x62c4bc4a9185f2) (w 0x39a60b981569ccf 0x25c4735cb1112e9 0x39be0c58e6d92f6 0x25e44928e5d12e5)) (q (w 0x1e2c38c4e7182be 0x39d6468894c9ce7 0x39de16882c90ccd 0x272a73cce55138d) (w 0x39ee5bc89c50ce2 0x39e273ec27503a9 0x6f403c4e798ec6 0x271c56a89cc9cff)))) (q (q (q (w 0xf0c2188e789d03 0xb240ea81d70b9a 0x68c00b8e77059a 0x7a41544e838b96) (w 0x11fc21484449d0b 0x3a2626b87189d0f 0x3a2e24484d70891 0x1114224801d1169)) (q (w 0x3a3e58889c89d1b 0x272a748cb790e99 0x4da569c9c515a6 0x151c06487911cd2) (w 0xf7c1fd87918802 0xb447458e870e32 0x3a34246848b0586 0x346c4e643fb8132))) (q (q (w 0x346e72986350ec6 0x346a063c0c71cd1 0xb4474383c30862 0x16041fd83e5059a) (w 0x1d8c74043fb9432 0xff61fe87909a37 0x1d6c69683f704a9 0x18d432683fd0e5e)) (q (w 0xfec1ef8af10e4e 0x1604746848b091a 0x26416882cd0586 0x3a2c7438a191d06) (w 0xfee0c5896a87ef 0x6400a88b5088d 0x123650c858087fb 0x12343c8c5cb07f9))))) (q (q (q (q (w 0x2b544ba448d8346 0xf0c68d48b592e6 0xfde1fb848c9a37 0x1046c1448d87b2) (w 0x39a62c081550e7a 0xc2749c0150041 0x122c5ef40318c7e 0x172c00c4e95888a)) (q (w 0x16040aa8e951d2f 0x286424681a31d06 0x135c29443f787ee 0x2af441f448d8912) (w 0x6400a89051d2b 0x38f40cd85d107ca 0x26f274cce830862 0x350274dc9c50d72))) (q (q (w 0x249449e8e9d8cea 0x3a7e0c5897312f2 0x172c70285f30a8d 0x6400a8bde9d43) (w 0xe6456b4ea38b96 0xf0c2188e629d4b 0x1cc474f4e999d32 0x39e60eb8e789d4f)) (q (w 0x3aa64b3834512a1 0x24f25f2cbe5128d 0x1cb474c4eab9572 0xc42643f787ee) (w 0x24dc468894e9d33 0x3ab64bc89d311a3 0x25e2649cc9312a1 0x39d449a48d191a2)))) (q (q (q (w 0x121273ac97713a2 0x372c4924eaf8de6 0x2dec4da4dcb92e2 0x274c4c589cd137e) (w 0x13e46ed4b7b938e 0x1d8c4354eb1802a 0x3ad616886649d67 0x26ea1fec3fd0b01)) (q (w 0xc4a747c9d11d1e 0x39dc1fb4eb785f2 0x55c0398c789d73 0x3a8a75dcce90b02) (w 0xfdc0d18ebb0916 0x52751ceb91d06 0xfdc0d18ea31116 0x3aca445ceb91d06))) (q (q (w 0x275c04a4ea3802a 0x647594ebb85a2 0x3aec332876b0a02 0xf0c50c81a31bb6) (w 0x1dae44583f71d06 0x3a8a75dc3dd1115 0x33a433285010032 0x3aca751c1a30786)) (q (w 0x3a0c1e18ea3087a 0x222c75c8eb107ee 0xfde75d876b0346 0x68c2e883e50031) (w 0x39ec5b586148ed7 0x10c43b58e5e9117 0xaa23b5c3f7145e 0xb241e18a331cf2))))))) (q (q (q (q (q (q (w 0x2bc272fc9f30586 0x140468d8e7985e2 0x68c4f98e5f0032 0x3a2c517876b0b9a) (w 0x1dae1fb84dd0862 0x1dae3b5853907ed 0x6400b80151d29 0x2741fa4d1b920a)) (q (w 0x384e1688e129cbf 0x17cc2238a170885 0x15e42e58eb50032 0xfdc26e8a9f0346) (w 0x26c72f43f78ed6 0x266c07a89408ed7 0x172c00b4a9f92d6 0x3a0e0c5897a9cbf))) (q (q (w 0x3a564bb8b2b1299 0x3a8e3cc85cb0be5 0x274a75ac6470885 0x19aa59cc9cd1672) (w 0xb0c1544eb984e6 0x14e42234ebb8592 0x1ae44e04ebd89ba 0x3952687cd0f1372)) (q (w 0xba46ef4e5583c2 0x174c0ab80150dba 0x1d426b8c7b0ba2 0x33a422184450c9e) (w 0x55a6efc3f71ae2 0x174c68d4157802a 0xbac38c4d1b8ba2 0x1de468d86dd1d7f)))) (q (q (q (w 0x377e6ef84890862 0xff22d0c5a1145d 0x4450c85d30ba2 0xfdc6ef85a10e5a) (w 0xff60f0894e8023 0x377e4af8bf51719 0x278255ecabd12e5 0x26f44e289650d72)) (q (w 0xf2455e4ec192f2 0xf244b24abd9bbe 0x2af43b14ec392f2 0x3b1672d8ec19d82) (w 0x172c0ab8e271d81 0x2a840ce8ea70c76 0x111472d807518f6 0x389e2188ce90886))) (q (q (w 0x151a74fc3551d3d 0x160403a8ea79542 0x28bc760c4471432 0x3b262188e5a9d8f) (w 0x3b2e3af835517c9 0x23242f98ceb17bd 0x3b362e585cf0a8e 0x3b345b58e711d95)) (q (w 0x10c47624e719d92 0x11fc31c86471ce2 0x441fb8e270916 0x389e110833c8023) (w 0x2af67318abd1d85 0x39ca738cb3b12c5 0x3b2e36c8ec985d6 0x1112008c5b90021))))) (q (q (q (q (w 0x31a767c0110e5a 0x11fc75340c7833a 0x111c50c858100ea 0x1684767848b0e5a) (w 0xf244ab40118022 0x10410d85f29d9f 0x2aea10dc337066a 0xfdc6004abb96de)) (q (w 0x193a768c0110d9e 0x160204fcce9013e 0x3a9c2c04ed3818e 0x3b5613b86669d4f) (w 0x1e2c6cc8c451cfd 0x3b5e1cc83809cff 0x3b667558a2712e1 0x18e476c8e7f0315))) (q (q (w 0x3ad429b87310912 0x19942578a1919d2 0x39fe76880110862 0xcf444b83c91d65) (w 0x38ec00b8e1118ee 0x1b4c6dd86d111e2 0x3b4400883f71cfe 0x38ee0c58ed89b77)) (q (w 0x38ea73fc1b71b31 0x122c31c8e7f0e62 0x12bc50c8ce91d6a 0x442188dbb19ee) (w 0x2512008cebd1da2 0xb9c2074dbb9aae 0x3ad658889609d67 0x7d4768cbef17d9)))) (q (q (q (w 0x2a8406480730082 0x67439887991d46 0x122c3268ec11c7a 0x3a8e008865108fe) (w 0x3b0637582170c69 0x3a9a445c6411115 0x286474380750916 0x3af4743c447088a)) (q (w 0x189c3128d589d4f 0xa0400d85471d42 0x1dc5508bc10036 0x674221864b00ea) (w 0x3a9c29b8e3d1116 0x3af475184311d7a 0x31e229bc01107ee 0x1dc3358cf704ee))) (q (q (w 0x1e9c51784471432 0x18d413687c48c4b 0x173c2f98e090cce 0x11fc31287a70f32) (w 0x14dc00886510c9a 0x1b8c0ce81569117 0x110c3328c7b00ea 0x19043d3862519d2)) (q (w 0x5460a880928c4b 0x3a864ba8b2b1295 0x16cc00b8b630041 0xc4a5b1c015120a) (w 0x25844a58ea3868a 0x5c45c8e109d4f 0x32cc59c48b98b66 0x22e600a88b89673)))))) (q (q (q (q (q (w 0x1ce2659c75f1671 0x3b340858ebd8372 0x25476a8bef049e 0x14ec2e588b907ee) (w 0x122c2e685471d8e 0x222c312864b08fe 0x2572766c0110a6e 0x25d276cc9711676)) (q (w 0x1abc76dc9611676 0x32cc59c8edd9db2 0x10c476681071dbf 0x11fc24585cd0a8e) (w 0x14dc44586250c96 0x1a946594ecd8022 0x3b3403c826d0cce 0x110421885cb1172))) (q (q (w 0x122c23f85cd1d8e 0x14dc44586250c96 0x242a008c5cf0022 0x18d2136c345069e) (w 0xb2c3354537858e 0x168474346258cca 0x46008872d0022 0x792062c0c50081)) (q (w 0xdb40c845a18faa 0x23aa3eac40f0826 0x5d4274488b981e 0x2036406885489d3) (w 0xe041bf82b504cd 0x32ce0c681429217 0x12ee2c085d10975 0xb2743c29f0781)))) (q (q (q (w 0xaa2016c0410086 0x12d46c54ec785c6 0x368c12884129b17 0x3b36579897484a3) (w 0x252a76ecedd0ebd 0x3240204beb97d6 0x25cc07a89488193 0x25d407a894a9dc3)) (q (w 0x2f4476689729dc7 0x2bc2f9833a97a3 0xcd4092833c8677 0x3b8c5798ee0824b) (w 0x3f42f94e839d06 0x104c1b881c09d9b 0x392c2e98d63081e 0x19243ba872b0eda))) (q (q (w 0x111403a80770c86 0xfdc00885bd088e 0x422dec0110e52 0x1ca42224ee18e4e) (w 0x16f2773c63d1dcb 0x2c3449d45bd9dc2 0x1cac0084b0d9242 0x3b842dc8e6e9dc3)) (q (w 0x111432186490c7a 0xcd22dec5bd0022 0x1ca42de4ee18442 0x24c45c40118022) (w 0x1bd22dec095012e 0x5a37ac6650c4a 0x353c4f648b99cfa 0x25c0498b629cfb))))) (q (q (q (q (w 0x9d46b24b63812a 0x226c67b85cb002e 0x441fb8a191bb6 0xe42517c731145e) (w 0xea46e34ee984f6 0x1aa44e94dc780f2 0x24c7574eeb9396 0x2712776c095012e)) (q (w 0x350649b894f1a82 0x20fa1fec3fd126d 0x395641c88291caa 0x1db42e88bef0de1) (w 0x8456a883e8de3 0x22e410e80169ddf 0x3bbc779c5cb1de3 0x19046ed8cf703ea))) (q (q (w 0x111c2228a1900ee 0x3bd60088a2f0862 0x371a777c4311ddd 0x38f40a686510882) (w 0x13f428086349b8f 0xe241c98e909def 0x394c77b801704ea 0x3bbc6e382130e5a)) (q (w 0x3bd471e815302aa 0x371e00883f70862 0x221a71ec4311ca9 0x2524498895f03c2) (w 0x7d47794e559386 0x376c71e844300ee 0x33a467b8a2f0c76 0x110e0088dc70c72)))) (q (q (q (w 0x8443588730ebd 0x68429d80ca9b8f 0x5546ed8eb11432 0x173400880131b8e) (w 0x2944435453b8886 0x27a6e3cddb0cca 0xe4204fc6390c76 0x14ec13d801702a6)) (q (w 0x110c3d38013013e 0x3bba04fc01107ee 0x1d6a221cc571bb6 0x10c468d876f075a) (w 0x315c6ed8443012a 0x2cf443544438022 0x376c418883f0886 0x110e04f801118ae))) (q (q (w 0x14ee36e87791d7d 0x397a68dcd0f0ebd 0xe4c71ec38904ea 0xeb42188e531d22) (w 0xfdc2218c5719ee 0x172c45c4e5f8022 0xe245a988431ddf 0xfdc62b8cf71cbe)) (q (w 0x397e0088443145e 0xea403c84410e65 0x3bce62b8581029a 0xe245a981ed1ddd) (w 0x110c1fb864f1de6 0x4462b8cf7013e 0x23744e941ed945e 0x29441694eef938e))))))))) (q (q (q (q (q (q (q (q (w 0x3bbc2e58017041e 0xfdc218838505e6 0x160467b809f0886 0x7b42e6801118ae) (w 0x110c1fb8e3d1cbe 0x7b60088c5719ee 0xeb4221c7810eb5 0x7b40088e5f1de7)) (q (w 0x55442f8eb083db 0x684065485f8ba6 0x16041c2866a9cbf 0x16f472f8eb09deb) (w 0x9cc13c807902fa 0x3bd42bf8ee90722 0x371c2698db89cbf 0x7b400883f71b4e))) (q (q (w 0x7b400883f7174e 0x9cc1d580789b4f 0x134c77a857f0722 0x15fc7744dc79dea) (w 0x371c0f64dc99b92 0x369e6d383f70022 0x446e3c57f0715 0x1d6c5b14eb187ee)) (q (w 0x376c37a86650ece 0x37242188d8b1d62 0x369c1fb801103da 0x217c5b146f5813e) (w 0x134c1da8dc91cbe 0x369c37a84311dea 0x7b404f801107ee 0x28bc57d8838813f)))) (q (q (q (w 0x20a431b88310862 0x190c6748ddb0c8a 0x445d3809f0022 0x3b9c2de41ed87ee) (w 0x2e9c04f8dc71bb6 0x17340f683f70022 0x27c3948a1883db 0x7b60f680111dea)) (q (w 0x39a41dacc25112d 0x20fc43588311052 0x1bd631b86451bb6 0x3b9241ccb3d1261) (w 0x19cc5c9485f8c86 0x10c441f88930042 0x38f4339cc571bb6 0x1c9c62b8cf710be))) (q (q (w 0x7b404f801107ee 0x315c37a867295f7 0x217c04f46738b9a 0x1bd468d8eee8deb) (w 0x27c0f68ee70862 0x1dce3b98b748deb 0xa8c222864903e9 0x3b9c39b86f10e52)) (q (w 0x1bd42e880170ee6 0x27c51783f70ce6 0x2bec0f68c5719ee 0x27e04f87270022) (w 0x33dc6c586250031 0xb2c744807883db 0x140438c467384d6 0xba458a46f189e6))))) (q (q (q (q (w 0x396c2e58019091a 0x33dc0f684310c9e 0x12362dc809f0856 0xaa237ac5011889) (w 0x1bd400c826b05ca 0x1e46e6801f03e2 0x1234244843b0c8e 0x10ac2c08cf7029a)) (q (w 0x135c58a4489813e 0x19cc1c48cd31dde 0x193c2e5801905d2 0x62246c3f70862) (w 0xe2413582950de2 0x123421d807919a6 0x7b40a683f70912 0x27c215858119ee))) (q (q (w 0x123614a83888913 0xaa237ac0190de2 0x217e37a82e50ce6 0x1cca517c2231ded) (w 0x217c03c8afb887e 0xfdc6e6801f03e2 0x33dc2c0814d0c76 0x217e244809f0856)) (q (w 0x1b6442f84d71d7d 0x10ac67b85cb0032 0x9fa244c489013e 0x19ca37ac01f0dea) (w 0xe9c1c486f5057e 0x53467b83f70912 0x27c21581ed0b02 0x19ce0f089348913)))) (q (q (q (w 0x1e437ac26b1d2d 0x10fc120864e90bf 0xfdc1c4885f0876 0x2dd610a82d296c7) (w 0x2bee1d38afb1b99 0x9fa5b1c14d16c6 0xe2442f80770a6e 0x534214801f07ee)) (q (w 0x122457d8b630e02 0x10ac0f68cf70b02 0x9ac7634489813e 0x1f5242fc3a90a6f) (w 0x2edc2074afb8f1a 0x16ec00c8537049e 0x19441fb82ed15f6 0x53421f8079087a))) (q (q (w 0xe2221ec43f1b9a 0x16e457d443f84d6 0x1e421d865105ce 0x172c00c83f7087e) (w 0x122421e8bd7029a 0x27c215858119ee 0xeb4221843d8b9a 0x1bd41c44443887a)) (q (w 0x33dc1fb80790766 0x10ac2c0814d087a 0x7844944489813e 0xb2c31a46f59282) (w 0xe2413f8afb858e 0x2e4e3548ae696c7 0x110c32583ad16c5 0xfdc24480770876)))))) (q (q (q (q (q (w 0x10f40f68429003e 0xb4a21ec09f0856 0x91e173840d048e 0x10341ad8abd1cb5) (w 0x62221c64f05e6 0x1e2c2dd841305d6 0x396c74f8abc8913 0x110e6d184430c76)) (q (w 0x191c71d83551d89 0x12246d184430c72 0x33dc6a484310887 0x160400e8bc102e2) (w 0x27c21e842b03da 0x2af4740448987ee 0x64173840d06b6 0x1e341284abd8b76))) (q (q (w 0x37b431a4251957a 0x16e43c684131ac6 0x10a421882510c9a 0x2f040b880731a92) (w 0x33dc1fb8489003a 0x10ac2c0843d03da 0x255a128c5cd013e 0x91c3c84489868e)) (q (w 0x3a0a123c6ed0c9a 0x1e043c182470c82 0x1dc467b85811d1a 0x1d6c39682810e5e) (w 0x2f046a4807302e2 0x9442c08cf703da 0x7c00e83f7087a 0x25ca123c09f0856)))) (q (q (q (w 0xd6c20642518cea 0x17f44e2428185e6 0x1bb67468580887b 0x17462e887730031) (w 0x2c523b9c729048d 0x1e1c2e5801905d6 0x33dc2e8899b1d16 0x91c04f842b0ee6)) (q (w 0x1e462748bc08ba3 0x1ca422480751891 0x10ac12385d10c86 0x104a2e8c09f003a) (w 0x14dc03c4abd85d6 0xafc20745379b9a 0x31944984b158712 0x26ca5b1cb67171a))) (q (q (w 0x2d9e4e289891726 0x266c73d89951d22 0x2c541c98dcd0876 0x1dcc74b87370e7a) (w 0x17440f6824707ee 0x16e404f842b19ee 0x140437947738b9a 0x172c2e780189727)) (q (w 0x5c43a185f8976f 0x1d0e3c48bc10f22 0x1602376c0990dd9 0x10ac00e8e8b0e86) (w 0x2d9c4e547438e52 0x1cac73747919cf6 0x1bb4324863d16cf 0xfdc5db87290e86))))) (q (q (q (q (w 0x174404f842b048e 0x1ca422446ed8ee6 0x12ec5e080750e87 0x104c6b1876c97af) (w 0x5c45eb86490eea 0x174c5e08d4900e6 0xfdc3b986ed0976 0x10ac0f68247003a)) (q (w 0x91c39385d1013e 0x15ec6888d74813f 0xfdc00884dd088e 0x18945db4011813e) (w 0x91e008809f0af2 0x394a215cdcd0719 0x27a25dce7b0e96 0x29e445845398a72))) (q (q (w 0xe2c221457992ba 0xfdc21885cd0b9e 0x5ec12380110af6 0x14e42dc85b70302) (w 0x10c425d809f09ba 0x110e123809f0b06 0x151a1d9c3b313f5 0x104c2078bf10252)) (q (w 0x112424587811466 0x169c29c842909ba 0x445db82e50b3a 0xfdc04f844313e6) (w 0xb9668d8e808253 0x2f443af86a519e1 0x10a421882e51d02 0x445db83b30252)))) (q (q (q (w 0x27c2bd844313e6 0x4612385cd07ee 0x27c26e86430e85 0x1d0420641298022) (w 0x137422442478826 0x91a172c539013e 0x5ec0c08d4b057e 0xecc4f9417b8b6e)) (q (w 0x151c2f98b6702f6 0x122c23f86490c7a 0x172c2e7853905ca 0xfdc09485b90b9a) (w 0x4404f857b09ba 0x24a410089568023 0x4a62fa8412813f 0xe2c1c782c904fd))) (q (q (w 0xbec0fd81cc82f7 0x1f9c16f41d983b2 0xe7c3a741fb947a 0xb961ec8abc848f) (w 0x39dc1d9c6d314d5 0x110e00a8cba87ef 0xb4a23fc457085d 0xe22245c6dd05d6)) (q (w 0xe3a29cc3a90536 0x17466e685810cc6 0x254a2e9cdcd1c35 0x2422376c925068e) (w 0xdf23a0c34d06a2 0x247a3a1c39905f2 0xd144ab47738092 0xd144aa49fb9282))))))) (q (q (q (q (q (q (w 0x3e40204abd927e 0x25d44f0896081f3 0x25c435c897296cf 0x2f5e70683369783) (w 0x147c1db8e0d081d 0x1e2c1aa85250e22 0x312622b804497e3 0x251a62bc3d70711)) (q (w 0x314a65dc92f1cba 0x1fc6b94c538d86 0x200c4048aad00d2 0x132c147816f103a) (w 0x28a455a8ad71406 0x15a435c8e611aaa 0x2dac65d8b6b08d6 0x362440b8dd49977))) (q (q (w 0x26b45ed8c5300d2 0x1bdc3af86c30b72 0x21d445b88f308d6 0x24c469e86890d16) (w 0x193c65d89b71292 0x3a6c3af4c5396d6 0x2642629cc531977 0x314c59e8d498e5a)) (q (w 0x352c39689929a97 0xd5419a4c5398a6 0x358e39789bc9a97 0x1d8c35f8c1b0745) (w 0x1fd63cd87f50ebe 0x2b5c0ef84cb02de 0xc146aa88dd156a 0x358c43888b311de)))) (q (q (q (w 0x358e6298b3d125e 0x358c62987311325 0x1ae14b806a98a7 0x2c3e2188b0f0021) (w 0x14546b1cd890bc9 0x1a44f5881713b2 0x369e2c78de49b47 0x234c63fc34d18fd)) (q (w 0xf401d86229b8f 0x1a240888dfe9bab 0x12bc2cd84e28223 0x133c30a459b8d22) (w 0x7fc3628b8e9bb7 0x3834464821a83ff 0x37961aa845b08ae 0x38363a781670bcd))) (q (q (w 0x166e34880110b35 0x1d8415882b90465 0x334c6dc42b1983a 0xf6459b84128573) (w 0x2f1260ec6d305d6 0x341c60d4e3b9b9a 0x7fc5418da29c7b 0x263c0888b61113e)) (q (w 0x1bdc454899910ca 0x222c2dc864f08d6 0x28ca72ec9290b72 0x1dfc293875b0b36) (w 0x138a3bfc68f0b3a 0x1a3c25785230b4a 0x3ae42be838e9cbf 0x62c4f9896b04e6))))) (q (q (q (q (w 0x1e04519872f0eb6 0x1a3c0088e5f0d1e 0x54658457d8efe 0x193c2be8e5c8eff) (w 0x36e22bec99118a6 0x167c2714cb18786 0x1a4425785230882 0x9cc1c983888883)) (q (w 0x39762c18d750e9e 0x368a72fc16d0631 0x227c0888a8316c2 0x36e66e68db89cc3) (w 0x11046dc4e6992de 0x37545148e609cdf 0x39bc73381ff0bf6 0x371c3b183c31cd2))) (q (q (w 0x62c37b844108d6 0x371e6c3893c83ff 0x15f42dc873103fd 0x39ba0ffc64f18a6) (w 0x2494730c7630786 0x16e40ff87310316 0x7fe3278c530afa 0x1cc40c58e6112e1)) (q (w 0x314c2be85b903fe 0x5342e841ff8c9e 0x15f439681fe8ba3 0x314e25b847e83ff) (w 0x110a138c2711d09 0x39866c683d907b6 0x27ac40b8aa913b1 0x1cc42be4aa980d2)))) (q (q (q (w 0x373465887628afb 0x173c13c80149963 0x39a60aa85cb0722 0x39846e48c53111a) (w 0x193c2dc818b12ee 0x15f60ff857d0022 0x270a446cb191299 0x15f46e4c9bb167a)) (q (w 0x35d42e8457d83fe 0x1a4c2d88691132e 0x7fc6e481ff0afa 0xee456f8e708ba3) (w 0x26ec0de888d12ee 0x1cc44cb43b9926a 0x19bc2d883b90316 0x25dc2be87070e0a))) (q (q (w 0x7fc6e481ff0ba2 0x9cc0f582a883ff 0x39f21dcc3af05de 0x6fc20b457d97b6) (w 0x15f44b845d186da 0x217449e88a111b6 0x10bc57a8be68afb 0x1b4c76a488d896e)) (q (w 0x203a57acd8d002e 0x19d44c94d7598d6 0x25241cc89729b93 0xee634983b89cc3) (w 0xf0c15c80751c99 0xee43af87630d4a 0x14942cd42b983fe 0x1e2c1db840e8773)))))) (q (q (q (q (q (w 0xf0c2cdc2f306ce 0x39360ff83b90ec6 0x25ac737ccd11c79 0x37543b1888b131e) (w 0x2a0c72681111452 0x166a15cc2b90bf6 0xae44c8459b8772 0xee465842b99332)) (q (w 0xc5c0ed890a8773 0x306c3f0816d02c6 0x2cac668876319b6 0x32c617c83990222) (w 0x238c432896b1282 0x26643298a831152 0x7fc15c82411322 0x1d7c3628da28573))) (q (q (w 0x237c4c088a51506 0x4446358bdb10c2 0x1cc449f83b91302 0x26244c182b90dee) (w 0x335a66dc1ff0c8e 0x26046838e3d0b1e 0x2a0c3b183c30b36 0x237c452886119a2)) (q (w 0x166e32389691306 0x21843298a831961 0x25a44c188df114a 0x262466d859b127e) (w 0x16c22cdc1ff0c8e 0x21860088ce91a42 0x19a41c2870d0fa9 0x1a442578c7b09c6)))) (q (q (q (w 0x1a9472e82f31b72 0x21843b183c30ebe 0x191c3b183c31cba 0xee61dc82b903fe) (w 0x22340a685a30b01 0x39a4449470d896e 0x1d8c35283c317fa 0x17ec587870d0ebe)) (q (w 0xee615c83b9137a 0x1f564b78cb11289 0x30ac486834f1bf1 0x36244a985e506b6) (w 0x34042be87d707a2 0x1f54737893d18d6 0xaf41e1822d0222 0x28a4445875f0ec6))) (q (q (w 0x15f654185fb1baa 0x10dc2858d390c29 0xd3c5638db51836 0xbe41ad8c2b123a) (w 0x253c4bc89b31d86 0x375454187310afa 0xf0c32985fb1452 0x251a285c88b0ec6)) (q (w 0x103439883931d6e 0x33640d28117022a 0x30c44588cad14c6 0x35846838cd106b6) (w 0x26f44b88ed91356 0xbcc28588b310e2 0x166c15c81ff1116 0x1d7c3b182bd0786))))) (q (q (q (q (w 0x39ba08bc5b90772 0x22fc43e876315ba 0x26ec2fd8a8311f6 0x273c4d88647130e) (w 0xee44bb85b903fe 0x1ae44c94117822e 0xee64c882b98ebe 0x1a2c30b828f0e99)) (q (w 0x8545db80428a17 0xd6c4648aa30776 0x340451e83d112be 0x21d44c289ad0a16) (w 0x1b141e188f3116e 0x1d7c3b18a830d72 0x15f62dc8cbb16d6 0x2ab413284a50cb5))) (q (q (w 0x1b0435f81db0fbe 0x1d7c3fa84331a02 0x2b7446e850b15ae 0x26ac33a861716c2) (w 0x22cc4388983136e 0x2dac2b4857d11de 0x191c2dc8cbb06ee 0x2cd22bec11703fe)) (q (w 0xe743c5874d17e2 0x306c4af8949135a 0xf244798cb11cde 0xbcc35286b91782) (w 0x142c6ea875f0ec6 0x2dac54181111452 0x166e0ff81170afa 0x2b5c6ab839d0fe9)))) (q (q (q (w 0x25c433a8add0a16 0x22cc4388983136e 0x15f45b5859b11de 0x32ec0ff8647022e) (w 0x13343464117822e 0x3634294457d8c32 0x2324016459b9cf2 0x1f561ad83bb8776)) (q (w 0x27cc2d2868f0b35 0x385a2cdc6a50b3a 0x1d7a3ebc4af0d1e 0x1344519459b8b36) (w 0xbcc3ad8af10cca 0x166c3af86a50f02 0x45c0ff868f0c8e 0x7fc39682b883ff))) (q (q (w 0x45e08b8d49022e 0x7fe1b381eb04a9 0xae66e683d90825 0x55a2cdc019111d) (w 0x33dc77a8625077e 0x36343eb875b0b02 0x1b4c59b41578d1e 0xb241c5462585d6)) (q (w 0x1fd60d18c7c8faf 0x384443582791bd1 0x1aec252486195ea 0x223613286590cb6) (w 0x9be13781e91bb1 0x297a447c1171335 0x1e043ad84170372 0x172c2e788609303)))))))) (q (q (q (q (q (q (q (w 0x19bc6e680110e1a 0x254472c8d3d0882 0x26fc2fd888f0e62 0x110632781171272) (w 0x62c430c7311335 0x45c220897b0b72 0x223e05d80d28883 0x1b4c7348bfd10d5)) (q (w 0x2ab4446470d8e1a 0x10cc68081db0fbe 0x271c72d8c6b0c2e 0xaac1ec870d17aa) (w 0x15a42e585cf1c22 0x26d456e88851206 0xddc4c589d30bf6 0x26fc4cd873112a2))) (q (q (w 0x242c65987428e1b 0xc4c0ed8d2b0176 0x223617c83991426 0xd3c1ef8c2b123d) (w 0xaac446833f1d52 0x15a42e585cf1c22 0x34043e387df12a2 0xbe46358ad70e4a)) (q (w 0x2d8439889510732 0x2c3c4cd870d12f6 0x191c4c585b9136a 0x221448189d30882) (w 0x45c4df85fb13a2 0x110408b8c6c8883 0x11065888994822f 0x2b2a386c27b03a9)))) (q (q (q (w 0xc945c7488d868a 0x39a42de49f38ec2 0x83c71145bd97fa 0x2b2e58889ae9453) (w 0x264259ac7311329 0x26f259acb351622 0x1cc459a4bc19622 0xf0c2de8974966b)) (q (w 0x2a0c60d86a518a6 0x2f6c3af8d1b0ec6 0x23dc0888b0f18d6 0x17ec4e588bb10f2) (w 0x16f64d7894b1372 0x16cc1c983c31d65 0x172c2e7874d0ec6 0xd6c2c78578961f))) (q (q (w 0x1d2c5ed8c6b0d6e 0x251c3af8d5f161e 0x2f04588867f1356 0x192c3268b350b7a) (w 0x15e608b85b90f1a 0xa3c0b784cb197d 0x240c2b4874d0e96 0x2ce42ed867f110a)) (q (w 0x26fc08b89cd14b6 0x2f3a2dec57913a6 0x2e2a587c74d0612 0x3aa4352832b0786) (w 0x7dc108862112ce 0x2c3a59ac27b03aa 0x11ac59c8a5b03c6 0x254433f88851206))))) (q (q (q (q (w 0x16f44da864b10c2 0x27344e989bf0bf6 0x38422bcc579022e 0x39a42e583db07b2) (w 0x8aa2decc5310d6 0x243259cc2c703a6 0x11025c5c93d069e 0x35242bc81170e5a)) (q (w 0x1e0c3ad41178af2 0x2f3e3968c229783 0x15e439681171335 0x2e3c15786fa822f) (w 0x3ec02045798d66 0x122e1f2848a97e3 0x10520f6c4b703d9 0xfc43b64c5386da))) (q (q (w 0x173408b4c7b8dba 0x9be1d7826e98fb 0xebe663839918ed 0x1032658cab30e95) (w 0x79c1904cd985da 0x5c6984cdb86ce 0x5c44d4cf7802a 0x6540cf81349a43)) (q (w 0x34e625a88a29a63 0x251a5e1c6031785 0x132c6ed4d498bf6 0xf941f384429b1b) (w 0x36e61a0894c9b47 0x37664c986b91335 0x25aa6edcbe512a1 0x740854de99d9e)))) (q (q (q (w 0x385e735897a9bf3 0x3a4a711c44116f5 0x13843514e3d802e 0x272c35789d29c9b) (w 0x396e166822a9cb3 0x26d272ecee31399 0x2b2c4da4e7195ce 0xa942fb4acb9356)) (q (w 0x73c69681f3082e 0x17de179825d04be 0x1e242b283710e89 0x3a1635286fc9d07) (w 0x15941b9c3730e89 0x3a36478825c9d13 0x3a4e38e87b30a51 0x260a74bcb6b0e49))) (q (q (w 0x26ac4dc89b715de 0x3a7e05b890a95df 0x3ac635e82071cc9 0x80e35982030c41) (w 0xca359c36d11f1 0x13046b94033854e 0x30f604e8c3c91f3 0x320a6b9c5c31c91)) (q (w 0xd6c7224c838442 0x392617c8ed69c8b 0x76234dc69b1cf1 0xbb40ff41d98c0e) (w 0x55e3c0815683ff 0x2b225afc78b16bd 0x17bc3124ac988b6 0x33de00c8cf68c4b)))))) (q (q (q (q (q (w 0x23b2101c6070405 0x17bc59b46078baa 0x23b63758ac48bdf 0x7ea562c3d91629) (w 0x1d7402b41fb814e 0x2c563978c9a80af 0x17da59bcd7f170d 0x35fc46c45f78f16)) (q (w 0x2e1e6078db291b3 0x335a554cc0f1551 0xec46e84cd7981e 0xfc61f888ec8763) (w 0x2c3a194c6c10651 0x78c50848ed8052 0x148c53e4b0f8d06 0x36ce353899294fb))) (q (q (w 0x5400c80171075 0x5400c8d209077 0xdc42b3885a9a43 0x1c6c51d87148acf) (w 0x25cc51b8c7690b7 0x190c2938a529477 0x17dc0114a538f0a 0xdbc5ce45f786de)) (q (w 0x105c1618410973b 0xf0c3528bfc9ba3 0x29aa73cc7630ebe 0x1782759c3ef0dce) (w 0x77411c41a98352 0x1363cf880f009a 0x5ea0eecd1104fd 0x5ee6698079029a)))) (q (q (q (w 0x27f63518e4d13f9 0x32a5c8cb911321 0x24a2669c0db01ee 0x25044ca89990142) (w 0xce2688c9910482 0x137c2244eb78386 0x29160808a449d73 0x7d275fc2a713f9)) (q (w 0xfa45494ec58546 0x388c6878aee9527 0x135c2964aef9336 0x2902687c499092e) (w 0x17ca085cbdf0216 0x19d44a44a418212 0x2edc36988629c47 0x1f5c1c74863896e))) (q (q (w 0xba410a825c8faf 0xd9475b8c2a9d8f 0x1e1c5774eb78202 0x64421784150876) (w 0xe241c88dcd0afe 0x86c16082c714d6 0x172c2a2833b11e2 0x42446483351856)) (q (w 0xf5c393835f14de 0x32c1d580e88437 0x39a41ec80148677 0xeca577c5cf0b96) (w 0x226c00b8ecf87b2 0x172c2e7886315de 0x7d45f748639722 0x22dc47989ec95df))))) (q (q (q (q (w 0x346c5bd4ed790ea 0x20fc1da883096f7 0x7021dac86b1052 0x1cf42a3841501f6) (w 0xe44165885b0e76 0x1f5c1ec82eb0756 0x20a63c38155002a 0xe22418cdd91321)) (q (w 0x5c1ec82751776 0x20a41da486b9332 0x1a945d143b588d2 0x16042a28e4e88d3) (w 0x70425580e70266 0x10546e683ab070a 0x216c39d873d158a 0xf64175846905a6))) (q (q (w 0x89c1da801d176e 0x2dec3c3872b10d6 0x86c53885cb0b9e 0xed643187270482) (w 0x24043eb85450675 0x172c00e8155002a 0x2bbc5d5433b8b9e 0xbac1c48dcd0752)) (q (w 0x42c00b827507b2 0x159c32180530676 0x173c3958d110f0e 0x1c9c1da85570b96) (w 0x1a8a085c21b0482 0xcaa10dc07500e6 0x2d344a8433b8686 0x15474643b5928e)))) (q (q (q (w 0xbcc322855b10b6 0xfec3c3836f0046 0x42c2e785cb1722 0x8c1fd44698e56) (w 0x1cac23485571722 0x2572085c5cd0216 0x24621fdc9671d6a 0xae2234c9151622)) (q (w 0x2314207482985c6 0x21ae15281f290c7 0x19142fb8e8900a9 0x180c32c45f78f0a) (w 0x2dee15f838895df 0x18c25d1c5b90215 0x18aa27fc62d09fe 0x264a5dbc63111e2))) (q (q (w 0x18fc5e64d118d52 0x37661b7825c979b 0xdbc10b82e704ad 0x277e23189de9c9f) (w 0x18b2744c737081d 0x28065db81c31402 0x2bb2746c463085d 0x283276cc4fb09ee)) (q (w 0x2b12771c4b50dc2 0x199a772c1f50546 0x249a773c2730d26 0x34444ca492783c2) (w 0xb1c165862c9a23 0xb14160862c9ddf 0x7760ee83909deb 0x2eda77cce05176d))))))) (q (q (q (q (w 0x3afc3eb4efb9872 0x1b8c13c866d0afe 0x14043154ebf8026 0x3bbc5424efd89fa) (w 0x3bbc5428efa9dff 0x2e8c77e8a011d5e 0x16e429784e2950b 0xdbc12e8481088a)) (q (w 0x15fc6e6869d1d8a 0x8741c883890af6 0x1cac542801f1de2 0x3abc7778ef5176e) (w 0x11165d18efd1402 0x10bc2bf84ab0855 0x6461c83d915f6 0x1f5a240c01d13be))) (q (q (w 0x5542e58eaf1776 0x266c3c884811dda 0x1a74008863d0b72 0x3bc2008cba3088a) (w 0x1cf42e58eaf1dca 0x18fc39580110e6e 0x463938ba3088a 0x39a45ef8ebf002d)) (q (w 0x28045db84650a7e 0xe1474444459dfa 0x23144fe83d706be 0x1e9c69c82230cda) (w 0x18fc77b84f90a02 0x82240c7271d7e 0x20ec3528cf715ce 0x12144828019002a)))) (q (q (q (w 0x3afc31e84810b36 0x4439385b9088a 0x3b8c00b44459746 0x1c9c5d18ebf088a) (w 0xa5413f40118022 0x462e78010888b 0x280477c8eff1135 0x18dc77e8bb708ca)) (q (w 0x5a240cba30022 0x3bf424084ab954a 0x465d180110c6e 0x42240c09903b9) (w 0x15ee2e680118b9e 0x38522bfc6e30cd9 0x36da1b1c21906c6 0x33a433647918dc6))) (q (q (w 0x277e20f8614918b 0x273a4fec66f1bfd 0x2d52542c9c30cea 0x36ec4b74aa58366) (w 0x103411e82a895f7 0x119c315423d85da 0x253c69e89368553 0x1044743841496ab)) (q (w 0x97c15287169777 0x32cc1c042ef85de 0xfbe1f7843e9967 0x39221fc36d141d) (w 0x2f4c4844a0f8e62 0x23b46ff4bd384da 0x33de10a8ae299d3 0x69cca771379))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,3758301189),(6,15089733908562725355524),(7,123706736435362),(8,1144051209248342203),(9,1062978720179380399),(10,113261375897747),(11,113261375938718),(12,113262785314974),(16,1080970574069645424),(17,136905372663977),(22,7158192485145163088018),(23,1085498367583641769),(24,616566079247609626062098907298),(25,15906611389),(26,106663500726279),(31,106663500726409),(32,106663500767378),(33,106663836401810),(34,109414427410578),(37,145138219417609),(38,528130862587728608763308392004059899494404),(39,145140367032329),(41,11275534473),(42,13423018121),(43,9150157052351189786665),(47,1564799),(52,15089778950057228369924),(53,11476992165),(54,9445561724838488285292),(55,274750366615412774),(56,68725584134173),(60,13691617436),(68,574469468045031985667647225992),(69,14942214005766452543494),(70,100617462005913),(71,68725987041360),(72,571989592027619366),(73,106663500832914),(74,106664373272722),(75,113812473921682),(79,954863187835805735),(80,563012082740928553),(85,252231819259592726),(86,10201563160),(87,113261375971486),(88,116561924366499),(94,1270064574820999191),(98,106663500767381),(99,12483518613),(100,106663500800151),(105,1243008891927830546),(106,1243022086335799314),(107,1243022086335823893),(114,98966449619093),(115,954862087519248530),(116,954862087519273109),(121,1252017190694215698),(122,1080956278068961333),(124,873798943896707223),(130,120407194763411),(133,1121522766086627540),(136,8389451853),(137,1071986469458370723),(139,1144050660432199899),(146,855784545655660693),(148,77379554485579865845629104),(162,68724644552745),(168,986394981894971547),(171,1139543212648267995),(175,1008898684031033397),(189,70730241040197231972810914),(197,1144037462735388731),(200,123156108107928),(212,53332488200217),(213,1297054836638056472),(214,1297089471455674396),(224,1008894837821505688),(225,113262516822174),(236,463899901496205347),(238,8633932013241286017178),(242,10773132750418941878306),(246,1062978719441445059),(247,94569275629730),(248,98967322140834),(249,98967590576290),(250,98967590600869),(253,33852800861986789043453958),(255,815246651652620424),(257,62129319567395),(260,10846928735012546469922),(261,10847144907794660253730),(262,10847144912193109418018),(269,138554573168797),(273,819750800968704162),(274,1035923583082487970),(275,1035927981128999074),(276,1035927981531660455),(277,1035927981531652258),(280,8389533756),(286,584365129455886172558342807712),(288,14228611241),(291,68725651185709),(296,1053944575775580218),(310,819738703185780789),(311,77682376290324982141395107),(312,71335294173754012357468323),(315,1058459173606678686),(320,8892186430823579590816),(322,140754603065531),(340,130857454854351),(342,1342104578082299938),(344,571987942156083236),(348,9445651802879423799456),(363,572019280452116521),(365,1369121227842879528),(366,11216124826914795126824),(367,1369155862660497452),(368,1369155862660481064),(370,9445818436616130519200),(375,596759038582046463027678879880),(378,1080961229026328744),(385,140203907702971),(403,12617998495),(404,21104030009141027007087100420042047492),(413,2287643992259903668249),(427,1040435979809628329),(433,1121523866067722409),(441,9445854489604351402137),(445,270246767524782099),(451,860282098304696475),(471,62266542709692423493099581),(472,102816619602077),(473,1085496715564769455),(474,1144046262183952436),(475,13691756725),(476,128658297225343),(477,873802793664045225),(503,1148521271623278765),(504,140203236188335),(505,9408879913571680829602),(507,1085497268340482223),(509,1144046262183968822),(510,1135006073419169829),(528,45084607799346),(533,918838790138970266),(540,1459208065542299714),(542,138554169589859),(543,7969898756287098986646),(544,131955623452775),(545,1117005968963780728),(546,1053939631262097570),(547,116561924366530),(548,116561924391109),(553,1468216364308684866),(554,1468229558850871362),(564,1080990364607701016),(566,436889300794646560),(572,9150409311109021220904),(575,111064164892867),(576,8633932013240480686234),(577,1008926177526521949),(578,1071983718733037726),(580,954863184681312297),(581,1148550407876067494),(582,855787295844212909),(586,8560212598639050645640),(591,2072583),(597,8892375605648972603550),(605,1135039063196926020),(609,2072593),(627,5302198277),(628,1153025970560802971),(639,127558852665510),(645,8389410861),(649,12396644407632502292552),(650,12396716465226540220488),(651,12396716473473078771788),(660,1008921229322191048),(661,633897843965317322347101356192),(662,1080987069898670284),(663,1080987069898670280),(666,1801489334542024722),(667,8707782039930974535836),(668,130304880107693),(669,1148550411970019503),(672,1148518521636176022),(691,136905372541081),(700,62129655570479),(701,136903896236219),(702,901257829432726516781994573860),(703,1058472919582498986),(714,436899197137412125),(717,1008919577906888800),(720,1541591888941272553707278082113540),(725,1015825),(726,8892398125847408255189),(728,132507057873052),(729,1035941175671111782),(734,628944572429454774687344377982),(744,9445746379021354344601),(745,112162736890010),(759,8892402629447035256993),(761,113261375897751),(763,9187564039926034366633),(771,140200484651062),(772,58829979541554),(786,1085496717913481377),(788,499949591920762906),(791,8892389116999288537254),(814,817073675336435017756311044138),(825,1116985074618114085),(830,127558851551271),(842,139104127639708),(845,1139543212849496237),(846,138554573168874),(847,130857655681133),(857,8560194570494699405465),(877,1148550412171010206),(882,9445746380121671336093),(884,9408879909723188822070),(886,6863008542919232012345),(887,7181082669),(888,1153054011597381808),(890,116560313516069),(902,1058448727910678691),(924,65289410679062857581273236),(927,12684599404),(928,810731503931039785),(929,562984042241630250),(939,9335124487215796412603),(946,69826169659454),(949,1144028117624897718),(953,9371630605861944369161),(958,91882531741305218944827432),(959,927837192025522216),(967,14351864145614343290884),(968,1058473471284469929),(969,8892371098750474960950),(970,1769969080590188548),(971,14647012050793696116740),(972,127007888842902),(973,14794631044877875544068),(974,15089787958356128956422),(976,126457461932231),(977,3252489),(978,17047388351),(979,1062978720179642575),(980,14610163604140780027908),(981,14794640053176776130566),(982,14942204997467551956996),(983,1787978535659913234),(984,752135226389880882),(985,9445818463007429746864),(986,1153054011328946352),(987,117572721930475793989894150),(988,1751949738640949266),(989,9445579743636118282393),(990,8302007711304393064584),(991,3252501),(994,102266125508775),(995,3186971),(996,3219739),(998,9740241199025705254936),(1001,3219749),(1002,106665380077737),(1003,103366643802266),(1005,9445746379021891272861),(1007,3186987),(1008,3219755),(1017,3219773),(1018,140750106263711),(1020,3187007),(1022,193137688850243785514731831302),(1024,106663500726277),(1026,3219781),(1027,3252549),(1029,14499438098204019703812),(1030,98959805005829),(1031,14315015698961427202052),(1032,3219787),(1036,3219805),(1037,106663500726289),(1038,178125917454405),(1039,981891382267494490),(1040,873800593164091450),(1043,16913473660),(1044,9445651802879356674208),(1046,3187055),(1048,1144042963649331311),(1051,927837191354384408),(1052,1053934680305098792),(1053,927851486079336520),(1054,100617059377302),(1055,1053948976305422442),(1056,30789882634260),(1057,12080996517),(1058,128651249950725),(1059,132506654728361),(1060,127006143865001),(1061,139100771770522),(1063,3800470662737129971748),(1065,69826572541994),(1067,10847144907794861588519),(1069,633898146676441619514552549552),(1071,1062952328142102692),(1072,17047134334),(1073,5192891141693441703634822935986344),(1075,8707921675158453280930),(1077,130304208838818),(1079,1837510434241421378),(1081,7158066364011812626543),(1083,633901772789214102029219545124),(1085,1148547113099509926),(1087,1058450378587496602),(1089,130857723322411),(1091,544968543952085028),(1092,17613853160288775911932482322849480708),(1093,1835025),(1094,544969643463712790),(1095,1243039128766054421),(1097,1135013769598091388),(1099,873798394140835894),(1101,116561252991122),(1103,68726389317673),(1105,130857655943341),(1107,62129789821002),(1109,855785096552472739),(1110,9298240007917838893258),(1112,569483248557709473859642834972),(1114,1080992565912174650),(1116,7600900822769125843102),(1118,67707889552622769098694749),(1120,1071986469458288813),(1122,1071985917353828522),(1124,104465954168979),(1126,23575750731575332442406918),(1128,76171181910645516604006524),(1130,20770729053268071102268319071845089284),(1132,267424065694036752976560070684),(1134,126452226678852),(1136,8523287544602980450359),(1138,981901275388805217),(1140,981897980142665818),(1142,20771378177042071702229884386209472528),(1144,131405465313438),(1146,72845197051658138817970329),(1148,1486237360290619461),(1150,8560329686730864517286),(1152,70125667485961969869537416),(1154,1135020367473262716),(1157,737844302162181460226912567322),(1171,900812289283104805),(1216,76473450412164107768037529),(1258,118760544854169),(1259,1071986469458452675),(1260,14462598659850004201478),(1261,1582191371073917402547305542893572),(1262,2089281327771555914135819929124868),(1263,59380205248579),(1264,69826370822199),(1265,104466155479194),(1266,1541626551262151142884897198227460),(1267,130857387548838),(1268,1058450378654703789),(1269,14499483139698522718212),(1270,1582216129875072045039775274549252),(1271,110514207400086),(1272,1071985916615409820),(1273,572017632728260663),(1274,3800308533151081578537),(1275,111063963557957),(1276,8892344074404938490016),(1277,954863188641259577),(1278,15905644612),(1279,8634112177563251892320),(1280,1044962120968954014),(1281,68726859587658),(1282,1085496718316355754),(1283,65289632134584929007206536),(1284,1121523314097201315),(1285,8781695141206178521257),(1286,1071985917487964323),(1287,117108391477397),(1288,7248601124),(1289,562982392772861988),(1290,1040432681274597526),(1291,117111478861974),(1292,14228742341),(1293,3252551),(1294,127007083274406),(1295,5570592804),(1296,9187523498183606435976),(1297,9408924972109151125670),(1298,3252519),(1299,6912770084),(1300,6789190041979644567688),(1301,495452590436900937),(1302,68725987041340),(1303,8523328107243914985634),(1304,69826572509246),(1305,16980213949),(1306,9187564043772244574344),(1307,140754603040943),(1308,127558852329583),(1309,77380661222657647476293690),(1310,14351918195407746891782),(1311,132506722296015),(1312,113261980008599),(1313,188421),(1314,828762948092846233),(1315,104465887043734),(1316,140200283381914),(1317,1040432681274646678),(1318,70124486727690471777525896),(1319,62129789821008),(1320,1958015),(1321,9187564045975026213039),(1322,9445818437715440771232),(1323,139100973129882),(1324,11732701222670459912222),(1325,68727060881444),(1326,252230719546728493),(1327,139104396091548),(1328,8523489359),(1329,69825498570784),(1330,68726725288027),(1331,131405465313431),(1332,130857454854345),(1333,1071985916682657967),(1334,1071984270166646953),(1335,102816686727318),(1336,13423149193),(1337,69826572509222),(1338,6912786470),(1339,7382818886),(1340,8523276319),(1341,140200014946454),(1342,77380587593332631518388400),(1343,1884165),(1344,101167351931007),(1345,8523669583),(1346,1135043461243666541),(1347,100063678734341),(1348,252231819259576340),(1349,8389533788),(1350,9335137973273452019881),(1351,62128917127200),(1352,562984042241630234),(1353,842274297670394025),(1354,127007083143318),(1355,117111277166742),(1356,77380661380308926490812592),(1357,69825498677327),(1358,2693476858882863341588),(1359,9372026969915737407656),(1360,102265051635863),(1361,104465886945446),(1362,7010609521507941212313),(1363,70126220762173494508462216),(1364,152462618852245461469714505351593193422852),(1365,12282224793),(1366,3187019),(1367,2271904730338006148787891343589382),(1368,68727060914268),(1369,1080966173539803194),(1370,8389484636),(1371,9445525687243161583677),(1372,837761893560393765),(1373,102266796671027),(1374,7379517383580169338937),(1375,1071983718397690025),(1376,91816603738210),(1377,21103766325435267800946992707302195206),(1378,1153024871250722991),(1379,265743167897444377),(1380,959380533573869704),(1381,1144046262184312928),(1382,12819267636),(1383,130857387499689),(1384,6752301057431987060872),(1385,9298240005711365685316),(1386,7584178244),(1387,8389484604),(1388,463924642386993193),(1389,68726658138172),(1390,68726054035529),(1391,9445579743086698168480),(1392,69826169856038),(1393,140200014848166),(1394,508966138030923824),(1395,508967238280945737),(1396,7248633892),(1397,1044962120432017571),(1398,1071983718196240547),(1399,495455339820146730),(1400,9335137999664952508592),(1401,8523751531),(1402,8892393622247377756318),(1403,851211119455780900),(1404,252230719546662932),(1405,8264979113517006028896),(1406,12684599388),(1407,65289853509026811628535944),(1408,60480052191267),(1409,123707340300424),(1410,2039860),(1411,109414226124958),(1412,130857454854335),(1413,62128917282889),(1414,55012766376997380338499636),(1415,62129319616557),(1416,8523751527),(1417,1071984270166646959),(1418,2072628),(1419,70126220762172394527023240),(1420,59380540547113),(1421,495452590436933699),(1422,117111277412505),(1423,140754602672239),(1424,499930348655099951),(1425,9150666052577101668520),(1426,1053937981860438183),(1427,130299040538665),(1428,1135006069392375860),(1429,68725651234869),(1430,104465886994601),(1431,7248076835),(1432,2693476858883266084889),(1433,9371981917425580884038),(1434,2832514536712650474805062873828949134458765362),(1435,1459225657996804132),(1436,126456052408487),(1437,8523309111),(1438,8523702375),(1439,9445818463005818880111),(1440,12349530271),(1441,14610172612439680614406),(1442,7584178212),(1443,16040058942),(1444,70124486750212318741995656),(1445,1071984270166532259),(1446,1080962875139088436),(1447,6912884786),(1448,30829416388282042290593826),(1449,855787295844130979),(1450,9297969753449839820898),(1451,104465886945319),(1452,68727060938832),(1453,9371954898027645567028),(1454,123159329726664),(1455,9335137999664952705249),(1456,8389402653),(1457,1053941280126369860),(1458,270248416993779748),(1459,8855274924975357558894),(1460,9445818436615929176224),(1461,15705358435),(1462,1787970838340345922),(1463,102266795630643),(1464,77380144848943669944123561),(1465,140754603090095),(1466,71938096854073946102120617),(1467,623994323613834496639500861481),(1468,131957099831405),(1469,855787295844212911),(1470,139103322218668),(1471,1040435979809480854),(1472,571990141984759834),(1473,127006345191593),(1474,1040435979876753577),(1475,20771155055673897101581012530825838596),(1476,3431364644477501587485),(1477,6862999526923884249145),(1478,7248633924),(1479,7382818854),(1480,139654084739284),(1481,1144046262788374702),(1482,8892402627797768020144),(1483,131955623436397),(1484,1148547113099247687),(1485,1058459725174702275),(1486,1153058408301666473),(1487,68727060832347),(1488,508967788036612144),(1489,136904634491092),(1490,188181697009966716149051817988),(1491,1058450378654703779),(1492,562980743303954461),(1493,9445818464106941358256),(1494,562980743304069149),(1495,62127574949958),(1496,8892402629997261234345),(1497,128657088454765),(1498,1144042956669296708),(1499,1044962120969011358),(1500,128657088553020),(1501,633901469451350941093829279900),(1502,4685981961960171184183),(1503,68725651185693),(1504,1139540463198109884),(1505,508966138702258250),(1506,1058450378654703791),(1507,252231819058356271),(1508,563012083009724507),(1509,188188649182078809048271159300),(1510,1121523314097250473),(1511,139104328958079),(1512,1080992565913108607),(1513,819754098429468729),(1514,1144042956669296749),(1515,927842690590482582),(1516,4611938249146934468633),(1517,68725986730013),(1518,8634085152667758051421),(1519,118760276246674),(1520,13893140675),(1521,1085498367583789254),(1522,8634112153374935605300),(1523,1085498367852232860),(1524,8892402629444485013660),(1525,8855491096657825472564),(1526,1071983718196175011),(1527,131403384914083),(1528,106663500783767),(1529,4464440855001540362265),(1530,1053942376752324662),(1531,990912327766794394),(1532,819747501359702073),(1533,2292152470062705267505270049783812),(1534,1071985916682657955),(1535,1044953874698936456),(1536,140203907727550),(1537,9150593986731625611357),(1538,279255616248537126),(1539,819754099503210553),(1540,15121631802781931071988749865056337926),(1541,188180185373013794954013704196),(1542,53881573171253),(1543,794641),(1544,409872651033698323),(1545,109958746873863),(1546,14647124667723489001476),(1547,188180185188519328770460614660),(1548,15121510078609214046209153087049875460),(1549,21103076649220553042591711637287256068),(1550,77380144844449415293264047),(1551,1008921229187940551),(1552,571989592027619350),(1553,131957100544127),(1554,572015983460802601),(1555,91882494613610099357548552),(1556,11275305000),(1557,104465954168985),(1558,76775349875233827682164937),(1559,77378263064857770290020432),(1560,68725986926665),(1561,53332421484617),(1562,9445818464107209556049),(1563,1085496718383702182),(1564,127006948999314),(1565,53882177216562),(1566,932356736383549611),(1567,252231819058339862),(1568,1825622385347197452350347825774596),(1569,9371954915621106802841),(1570,9445818464107209818285),(1571,119860459299015),(1572,110514274582674),(1573,9187491959788853690504),(1574,12752183449),(1575,98531217794714170529488921),(1576,2515296122368746694291070814126084),(1577,9445588746436856774809),(1578,860289794953273506),(1579,103366643867818),(1580,572019281995718711),(1581,69826572542014),(1582,1085496718383702214),(1583,544967994061987881),(1584,1765437995051483176),(1585,2039932),(1586,59378191736873),(1587,5503361059),(1588,62129789739085),(1589,8389042221),(1590,17047724158),(1591,130857387450534),(1592,360328106927792153),(1593,752131927318011940),(1594,136355146301539),(1595,927843789497942074),(1596,8707921659766498492578),(1597,1153061708514123951),(1598,136355080093915),(1599,66524010586129),(1600,68727060521013),(1601,1040440927611838622),(1602,127007083389081),(1603,9445854482455311220889),(1604,123709890928812),(1605,79791760677935711219032084),(1606,130857387499686),(1607,132507124949193),(1608,12212095882857438904326),(1609,9372026982009962094644),(1610,8855473082259450224692),(1611,128654940856372),(1612,116560447397947),(1613,16980017204),(1614,12080611380),(1615,1008927823371681944),(1616,544968544220520489),(1617,1076460377775333538),(1618,219908366032931),(1619,12282175615),(1620,127006881923183),(1621,1080990368634232943),(1622,1416267477408586064645015188729272055726391300),(1623,2039825),(1624,1080966173539663930),(1625,5719862356479637961961729977188370),(1626,9445818463007429755053),(1627,7010591510957654343704),(1628,508967237542584389),(1629,1135035764393894012),(1630,1139541563380416668),(1631,237712598388855283939478208516),(1632,283757564930498568),(1633,17047691390),(1634,9777116656828877504516),(1635,927840490963058740),(1636,1067454278904684692),(1637,15033368672),(1638,563016477834649641),(1639,1148521271623344298),(1640,8389091373),(1641,815238954064486547),(1642,16980574328),(1643,314474552489432260888930336772),(1644,7010609525906256240800),(1645,846776247090700436),(1646,486421748863377444),(1647,900763910636969992),(1648,53332421509197),(1649,418867204697006109),(1650,1157564204669861942),(1651,77380661222659848177696918),(1652,20771378189421775248889305276854083600),(1653,855785096552505507),(1654,252230718942658568),(1655,30789882683399),(1656,1071983718196240559),(1657,4685972937716472815641),(1658,6510190624),(1659,140200014897321),(1660,9445746380121671336095),(1661,104465886945433),(1662,68727060471853),(1663,68727060521005),(1664,117270416625526756316676100),(1665,11990725945674023698436),(1666,508966136889843753),(1667,68725986779165),(1668,69826572116015),(1669,9298172423680214138904),(1670,16980508784),(1671,594281344819634416248291901576),(1672,1080992567657488495),(1673,2271830445472209030954462866440196),(1674,69826572148783),(1675,7584202769),(1676,64078676578567315838517284),(1677,131957100691583),(1678,62129588052009),(1679,314474553079723567647203311620),(1680,116562058395806),(1681,103366643630143),(1682,68727060693040),(1683,16712073328),(1684,8389533713),(1685,1342130966160039973),(1686,103915929772194),(1687,120960977592474),(1688,7969853728537095381128),(1689,1153061708111863998),(1690,1139543212849717450),(1691,136902218104978),(1692,1135033558256959558),(1693,1751954682080706564),(1694,59380205002793),(1695,9445746380121402900633),(1696,9298212954429740515436),(1697,140203907670199),(1698,436899746758762521),(1699,132506923622601),(1700,126455917600820),(1701,104465887043750),(1702,571987942693027887),(1703,8523669551),(1704,4685725226541284319257),(1705,71637525696216612669448346),(1706,8389484580),(1707,68726724976693),(1708,8781505959233624285350),(1709,8781690615065019236521),(1710,270246767524896803),(1711,8523751503),(1712,8523309087),(1713,69825498578975),(1714,104466155479210),(1715,67707889552622769098694769),(1716,139100973129898),(1717,188185324230183448801647394820),(1718,140203907727543),(1719,7181320242),(1720,140203907670206),(1721,15100919934),(1722,117270416530940167951876100),(1723,106663500726396),(1724,307032101584110996091390001156),(1725,104466222637083),(1726,405634195730033641538971163176512285605923),(1727,884741),(1728,104465886789671),(1729,8486331036854419472534),(1730,102816686727321),(1731,12550856857),(1732,8523096095),(1733,129758144454863),(1734,6577430605),(1735,1153061708312830135),(1736,12396784036264589008972),(1737,77380144857966264442429647),(1738,959373384130642044),(1739,117570471166459235906142212),(1740,8892344074404938457248),(1741,4899495972),(1742,9335137998565105336489),(1743,8892402629997260054577),(1744,69826169856062),(1745,1148554258247311480),(1746,4611938249145994944537),(1747,8389402701),(1748,8523355139287576412306),(1749,8781690601870007132306),(1750,927841590474686518),(1751,140754603008175),(1752,140204712976559),(1753,1053958868621451367),(1754,463901551501918253),(1756,9150395774467387613225),(1758,76775645059173299799933110),(1759,59928887050277),(1760,1139539911093215405),(1761,69826572066863),(1762,269893900405549592242462785540),(1763,824257698123431988),(1764,128657088553069),(1765,76775423657685629755785274),(1766,13691756731),(1767,9445818464107210014889),(1768,1153024871049322656),(1769,306275564543836180),(1770,6913015815),(1771,8781708636061336690855),(1772,9187523480589272662152),(1773,9371999958213174616116),(1774,14462751801482010001480),(1775,1053942376751988790),(1776,49515893021059882311932294552961187875),(1777,140754603065503),(1778,905332938790838430),(1779,102816619372694),(1780,954865387798782015),(1781,53332488216601),(1782,1080961228892078247),(1783,56826302738952798155849876),(1784,69825901084719),(1785,7969714099904672096277),(1786,1416267480067082695313781989563727583884918788),(1787,117269973957713831009583108),(1788,878301993499820183),(1789,68726658179163),(1790,1148549312122437783),(1791,7248601156),(1792,4464440851153048338457),(1793,4464440851152175808532),(1794,1040440927007817886),(1795,1085498917339250839),(1796,1076489519061254295),(1797,127006949236919),(1798,563003285909930013),(1799,16040583331),(1800,1144027566728003710),(1801,9445818463005819003055),(1802,8560329682882506596518),(1803,1144046259230531642),(1804,132506654793897),(1805,103366643867802),(1806,127005875314838),(1807,12282282143),(1808,127007083389097),(1809,1053941277240696884),(1810,9408717783985095516313),(1811,1040435979809579158),(1812,8781690619464139595927),(1813,17114185895),(1814,84672664207507),(1815,140199410778263),(1816,1148544912868319406),(1817,860287595661549730),(1818,6936804533563641110676),(1819,1148547113166889161),(1820,941365035351441603),(1821,1058458075370315951),(1822,8855365003568129228912),(1823,633893006970622645338836811932),(1824,8892371076208338976904),(1825,9445561728687853133984),(1826,1153022121666224288),(1827,68727060840484),(1828,562982392571445274),(1829,1135019818724311220),(1830,1135039063399309484),(1831,9187523510826245103780),(1832,237712598388877801937615060996),(1833,1135039063197188164),(1834,74962034712087604405026876),(1835,8855491096660711178348),(1836,9372081028500267327591),(1837,1035932929870848162),(1838,9372026955621683495024),(1839,3431364644477501472797),(1840,8633913994991197044797),(1841,1144052859521237054),(1842,60480321019942),(1843,76776087713450685401202812),(1845,1080966173673971770),(1846,1144046262184001594),(1847,21104029974469940420186047504741089284),(1848,76775054254389657311477833),(1849,8892402629996791333040),(1850,76775940211555689762717816),(1851,129758144225455),(1852,129205166956671),(1853,138554573144173),(1854,21103583714416332946942206356913963012),(1855,8892344074404938457247),(1856,1144046262451945540),(1857,136904768757913),(1858,131399223476272),(1861,128107333427397),(1862,1040445326933655747),(1863,1144050660901961848),(1864,131957099831356),(1865,633898146602654643219580125360),(1866,9150422829055064604764),(1867,128658296160306),(1868,10201006085),(1869,9298212981914779746415),(1870,68726657818665),(1871,6044420523312590522178867751460883),(1872,8855274923875711713372),(1873,4464382312055480664084),(1874,68726657867829),(1875,594266231623147861246057267220),(1876,9371765743541136859193),(1877,837768498012176421),(1878,76776087785508279439130748),(1880,58830784749615),(1881,140203504656559),(1882,1080963974650716214),(1883,1121509569195131033),(1884,130306356609221),(1885,8707723493685574607012),(1886,65289410679062857379946644),(1888,1148544911861473449),(1889,9297996782744386895935),(1890,103915929796773),(1891,72846340749794557503545480),(1892,8892402629996791333039),(1893,8892393620048757522607),(1894,927842140230459543),(1895,132506923262127),(1896,1040440377319129251),(1897,990912328102264981),(1898,8781713157804248031390),(1899,579387977797812130688010534940),(1900,1040445327000658083),(1901,1080966177365155952),(1902,1080990366889853055),(1903,76776087785532469097709636),(1904,1040435979876753583),(1907,1085498367852109997),(1908,1058450378587398298),(1909,9372081028500267327595),(1913,1139543212715376827),(1914,127558852419759),(1915,15503843494),(1918,15571149007)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456873 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31f2174c2e916e9 0x2b0412c4b758c72 0x36de17887149583 0x26b44a28d1d1259) (w 0x282e3208a0a9b77 0xedc15381790781 0x5e620784151b9a 0x792734c63f0f21)) (q (w 0x84c27f41e58fa6 0x3a1e132865a8fa7 0x252a527c6ab149d 0x8aa744c961068a) (w 0x88a757c6b3039e 0x2a2c4ca4ebf83a6 0x6cc6294ee39332 0x5400b883e98a7))) (q (q (w 0x50c485483f8032 0x38f600c8e3c9dcb 0x230634988c10e29 0xcb2743c8f91d0d) (w 0x229a0c3c189030e 0x355c49d48a78d52 0xa245a84eed92a6 0x36aa0e2c1c5055e)) (q (w 0x305465f4b5181f6 0xc241d087250f52 0x17f455a8ad71b1a 0x36ae6aa81db0dde) (w 0xd3c17e80cf0629 0xedc71a80789ddf 0x125c0dc84d71c6b 0xdb402887390932)))) (q (q (q (w 0x9740e1840c9de3 0x3be604e809905ce 0x97420683330455 0x120c3a74ef99df2) (w 0x85c173825c9df7 0xedc66c80789dff 0x126424b84d719b3 0x24c39c845901be)) (q (w 0x156407b819f0366 0x19041b68051162e 0x126427a8a6881ef 0x3bfc07b85f308ba) (w 0x15641b680510c82 0x1e41768ef881ef 0x67e062843b076e 0x293400b845b1201))) (q (q (w 0x125a22cc01f03ce 0x1164062819f08ae 0x14407180df0242 0x67e07b855906da) (w 0x67c2ac85451de1 0x17545c8419f81fe 0x79c51485f308b3 0x37c66c843b018a)) (q (w 0x15641b680510e72 0x67c07b80ff0c8e 0x175476f40c58e62 0x135e0208cdb074e) (w 0x10ec11581ff00f1 0x10c404e84d7003e 0x1040f38a2889af 0x135c2f98e350876))))) (q (q (q (q (w 0x14406281210372 0x3dc0cf864706da 0x31607f810101f6 0x17cc22d84f30925) (w 0x135e02081e71452 0xdb406f812119b1 0x1ce40dc8e3489eb 0x38e42ac836d09ea)) (q (w 0x31426b84570926 0x3ec2ac836d00a2 0x13bc25e40c581fe 0x12f6745842f09a2) (w 0x13be1b680df1d79 0x7ac0ff8ebb0455 0x124c21d83b700f2 0x14400f8457097a))) (q (q (w 0x3dc0cf864918fa 0x156427781010e62 0x12ec2418ad283d7 0x28a42f98b6b0b82) (w 0x10426b81e70862 0xdb4028869d03d6 0x3fc07d8c7d0c8e 0x67c32480f70e62)) (q (w 0x38ba0f5c0c50ab2 0x10ec50344bb87ca 0x9cc13d80790082 0xfd422d83a7071e) (w 0x12b423f44bd8be6 0x79c03c80410876 0xb9c166825503fe 0xdb402884bb097a)))) (q (q (q (w 0x156427781590202 0x3dc0cf864918fa 0x3140f580ff01f6 0x28a400b40c58e5e) (w 0x3142a340f783ce 0x4cc06d80f71892 0x10fc0d9805106da 0x190422c40f7818a)) (q (w 0x38c07b8bff0c8e 0x314028836d0266 0x144757825c818b 0x359c01040e386da) (w 0x156406240f79126 0x1acc10981f2818b 0x314179836d1c82 0x1564698413380a2))) (q (q (w 0xa9414b82a3047a 0x1acc05781b30266 0xdb477f82f31c82 0xbb40f9413380a2) (w 0xd8a0cfc25d04b6 0x182c39241eb8c7e 0x17142e081c283ff 0x26620e1c339066e)) (q (w 0x8bc2d0423d8906 0x284437d8b2f0512 0x6a62c481a884b7 0x976226844f13b5) (w 0x2682151c6811bed 0x274a19cc9a70cea 0x2fd44b2436397aa 0x239c2e68902887f)))))) (q (q (q (q (q (w 0x11663678d6c889f 0x11fe3c485611739 0x2a5464780ff1c0d 0x12f665186308977) (w 0x135e5db81a10a8d 0x117c31e84ef9dfa 0x2eda305c55709eb 0x102324c5450342)) (q (w 0x3ee07f80fb0956 0x34046568cf31479 0x1d7a39ccc3116c2 0x9cc65e48939952) (w 0x149c24949db80e6 0x3840dd812e940f 0x28a63228a348377 0x6400a801717bd))) (q (q (w 0x6400a8d36946b 0xf5c19e4a4d802e 0x18be31d862e95a7 0x2c5e17986471729) (w 0x2e7629386470931 0x5451a85491135 0x30d251ac019002e 0x161c53285df0cde)) (q (w 0x166c367872d120a 0x2f563bc85cd11d2 0x178414981a7170d 0x24142c38a650e9e) (w 0x2f5441f8eb10e5a 0x54400803505e6 0x15046d68019002e 0x28d42cd85f3015e)))) (q (q (q (w 0x36525eac5cd11d2 0x845858bf5917a 0x6400b801517aa 0x226c2e68a350b36) (w 0x2f5600c8017002a 0x20dc618ca971135 0x5402285f317aa 0x226a5eac0170032)) (q (w 0x5402285f3142e 0x2f5441d80170032 0x1142f98c3097ab 0x30c600b8019002a) (w 0x1de431d86d510b5 0x177a42dc2f31446 0x542cd889b17ea 0x14442e680170032))) (q (q (w 0x30c444d8da91076 0x2f542d9885b0042 0x5c00c8015008a 0x2bc2a08a350b36) (w 0x161c12345418be6 0x2a6c46685e0848f 0x288e2b485d890b7 0x20da5eaca350a82)) (q (w 0x17c0164bf59862 0x384400c8017002a 0x1d5c0ab402d8a82 0x6400a887282af) (w 0x1d5e2a08e11002e 0xc441cf8111101d 0x9645ed8a3d03ae 0x16cc08b89050d86))))) (q (q (q (q (w 0x38f4179862f02ae 0x200401a80af0eae 0x3544022881b007e 0x2f5459d8821103e) (w 0x1a9400c8015002e 0xb46d682f71642 0x166c52685411c22 0x18ec319403f946a)) (q (w 0x1ae435485b31c7a 0x2bc352803f107e 0x5c00c8015008a 0x384201fc5411c22) (w 0x2fd401f85410ebe 0xb444b403f998e 0x54663803f068a 0x29342218019002e))) (q (q (w 0xb43988d20805b 0x28b41cd8b86805b 0x285c2cd88bd1076 0x30141e383c50b86) (w 0xd42f983470402 0xb43bf80451002 0x293422185cd11d2 0x6400a80171042)) (q (w 0x28b453d83ae807f 0x173447485f30b36 0x5401f88970b86 0x226a01fc019002e) (w 0x20fa08bccc70e62 0x3dc6fd803f0606 0x170c2cd872d120a 0x542e688e91136)))) (q (q (q (w 0x1ce201fc019002e 0x1d8c3628cc1113e 0x166c02483510ebe 0x2a5c2a4883b106e) (w 0xd42f98bdf142e 0x54022881b1002 0xb43bf80170032 0x2934221803f1c22)) (q (w 0xfe523818a806b 0x3de1a382010121 0x5c00a80351135 0x6400b8d770032) (w 0x12142d94035802a 0x35e20abc6a5006a 0xc54188816b0526 0x55e0ab875e875f))) (q (q (w 0x1d32221c67b0e95 0x1b542424541873e 0x55c70880350b66 0x1dfc68e8116890b) (w 0x2bc43d883f005a 0x8402280350b66 0x5c00a8019090a 0x343a00ac1571c22)) (q (w 0x36cc4ca401797fe 0x861b68a548033 0x1163af82bd0ec5 0xe401d80ab1139) (w 0x175c2ea8034815f 0x166e3e2866c822f 0x2104188816b182d 0x2e722d9c1db0012))))))) (q (q (q (q (q (q (w 0x30aa2f9c56300a2 0xa5417a462f86b2 0x18ce3bd8dae852b 0x3bdc77e863b0445) (w 0x11745f14223813a 0x3bdc6eb8a048cf7 0x1ae636b830309f2 0x1d5e22f8ec11c61)) (q (w 0x1dfe36c86d70029 0x156c0808c430a8d 0x86431d8c369003 0x207e2df8c469037) (w 0x20866e683db0825 0x6c4109809904fa 0x543498bab0c5a 0x147c38a85b1108e))) (q (q (w 0x6c631d86cd0e36 0x1b34336881f18b9 0x147c42380150362 0x18ec3668bab0e36) (w 0x1a4429287128363 0x1e2c17981b0903f 0x134626886648363 0x20de36686910e2e)) (q (w 0x18ac2788c8f0a51 0x20dc0d886cd0e2e 0x52278c63b05e6 0x29944d4883b8b9e) (w 0x30dc1098223136a 0x19bc31d881b108e 0x1e044e981b109e2 0x20fe3a589d28447)))) (q (q (q (w 0x26a441f85830b01 0x2d7241fc9d314ca 0x26a40a6883f191e 0x16c433789b514ca) (w 0xbcc38d868f13a6 0x88c0d8863b0d9a 0x21844a841b189e2 0x274c0d8897b1aae)) (q (w 0x6c6278866f0d1e 0x10ba111c65f0c55 0x25400a44f19872 0x95a049c093012e) (w 0x272204ac63b05e6 0x13c404940978d52 0x8ec6de862c89e3 0x280241fc4170822))) (q (q (w 0x1bca430c1950ed6 0xb9c11d862d09fe 0x13fe41f8861081e 0x85c1228aa50029) (w 0x10340958254907f 0x21ce1ed801490c3 0x13c244bcc550592 0x66c66944f199b6)) (q (w 0x225c2bf80148337 0x18ac11f8634912f 0x19b41c38e2c9137 0x13c40cd88970dc2) (w 0x66e1b38cdb081a 0x18c40968543026d 0x66c126823b0496 0x332439880c51d72))))) (q (q (q (q (w 0x86c71a84d50642 0x32a096c3670e5e 0x17340ad8c3916a2 0x15fc13c840f0f1a) (w 0x1b8c17382171cd2 0x336c1b38015112e 0x38d426a8cc908ce 0x6fc1b3872f0436)) (q (w 0x520cdc12d0366 0x226c11dc6e10dc6 0xc8409681b30336 0xf6c1c4412d86ce) (w 0x24c10981d48337 0x198406d831f085e 0x1cc40628eb90cbe 0x15543c6424b825a))) (q (q (w 0x34c40d983e7082e 0x914124883f002a 0x18ac31a863f042e 0x91639783670496) (w 0x18d41098b9b0085 0x31475c82450dc2 0x10e09680db0e62 0x94c430424588ca)) (q (w 0x3fc0d981350346 0x155411e8ee28493 0x3b4c23382770492 0x9ec330862d1c9a) (w 0x79c0ea829b0cc6 0x10c12280930426 0x1cc41b3812d01b6 0x311c11140438e5e)))) (q (q (q (w 0x2d9c4e6412d89aa 0x1b7c2cd887a8447 0x92677e8bb6848b 0x52125c2a503dd) (w 0x170426b424d945e 0x2fbc316425388ca 0xf9401a429b843a 0x181461d403587ce)) (q (w 0x13c613d838e870f 0x522a1cdcd0715 0x1a0c12d459b8bae 0xfa443f425b961e) (w 0x197e1ad8a6e8c0b 0x19aa330c6e113cd 0x27aa27dc66709f6 0x82a21ac80b086a))) (q (q (w 0x52335c5fb0c02 0x352369c6d10da6 0x35608e811f016a 0xbd241fc5c90029) (w 0xb0e20884170586 0xdfa2e3c5c7107d 0x12f4315483f8276 0x6fc2b185f8897b)) (q (w 0x21fe1758e4290c3 0x17e244bc3bd16d1 0x2d0400a851f0aaa 0xf0244dc1bf10fe) (w 0x6fc20a829f1bce 0x39ca45ec181120e 0xf8c1fc8939168e 0x226c01988bd0786)))))) (q (q (q (q (q (w 0x21fc5a080150a3e 0x24921fcc907037e 0xfe420883d71656 0x226c2c18921126e) (w 0x2df21fcc907037e 0x4041fc4897912e 0x241c0df889b112e 0x24e407a892487f3)) (q (w 0xcd444dc3e307ae 0x1054208829f1bda 0x6fc49083f91136 0x2dec17a43f9920e) (w 0x32da17ac40d091a 0xd3c1fc878b1136 0xfe6490833f180e 0x1c4a246c6751261))) (q (q (w 0x32da202c717080a 0xf5c19f8921069e 0xf8c626489b980e 0x301c44d89250316) (w 0xfe4490834f120e 0x226e1f2841487f3 0x31ec2e348bd85d6 0x6fc3c58416920b)) (q (w 0x236c450808a93cf 0x285e3ba8284940b 0x28be22f850109ad 0x1022abc5570c7a) (w 0x5dc1c540418206 0x32e06580928207 0x28ca51acde91335 0x38ac5c945af8b5e)))) (q (q (q (w 0x29ee1098a1c94ab 0x18aa114c2cd0451 0x65464f4a9788ca 0x37620cac417081e) (w 0x18b437982c500aa 0x2e8c31f87d30426 0x24c504845f0b9a 0x295431842c59746)) (q (w 0x18fc61c8a97179a 0xb165d182c5003e 0x5227fcd2d09fd 0x2e8c31f85cf1dfa) (w 0x13fc12f46f385ce 0x1e2423f805503d6 0x103227fc36f0c7e 0x3a40828a010382))) (q (q (w 0x18fc69681f300e6 0xdbc00d872b1746 0x3a4727883a81d3 0x4437984ff0b96) (w 0x1cac5d1863f0b9a 0x20ea074c2c50036 0x2e8c423863f147e 0x155c53440e981d2)) (q (w 0x8c0f58bd0820b 0x1734008855b1336 0x4639480e91746 0x21ac0f980771d25) (w 0xab4299859481d3 0x20243ef878f00d2 0xbdc5a741f39006 0x68c50042ad9372))))) (q (q (q (q (w 0x30e42a28b7e858b 0x382c1f0824889ff 0x119c0d18eb68aaf 0x13fa2cac55b13aa) (w 0x156c4ea85951192 0xf74208436586ca 0x21404386c689ff 0x1bce09e89ec8b2b)) (q (w 0x1db4555850111e1 0xdc43ba83e3066a 0x8041a08cec8fa7 0x20ee07580aa9013) (w 0x9120e1c1010385 0x6f429542459146 0x24dc70089888a57 0x6e00d81589147))) (q (q (w 0x39a0acc01d02b1 0x2cc049401d803a 0x39e0aa80928167 0x24a06dc0db0125) (w 0x36404940dd81ba 0x41e083809281b3 0x24a0a7c14f0125 0x1b7c33240938296)) (q (w 0x5563668be68297 0x266a240c14f0901 0x1b7c12248c98b9a 0x1ba619186e8848b) (w 0x16f24eac73500ad 0x17ec56045bd8b9a 0x96e033825a9413 0x29564d985111395)))) (q (q (q (w 0x32242f485eb1051 0x68470445e98b52 0x18540ed84348bd7 0x25aa21ac7950c2e) (w 0x2b064bc88298e5a 0x1d8c6f5804511a9 0x2d1c22c897a968f 0x25cc55986890e9e)) (q (w 0x217446d8ab50e96 0x24f4560896f12a6 0xcd222cc96b0e62 0xd741f18d6d0db6) (w 0x1b6e54589751556 0x32b45a3cd890bc1 0x4445ed8c6b1a9e 0x2d466c481aa969f))) (q (q (w 0x5144f587cf0bc2 0x24943a7839f0742 0x25d45a789711c32 0x243436d897b1516) (w 0x217446d88a108b2 0x24f4560896f12a6 0x243222cc96b0e62 0x25b42e6897b194e)) (q (w 0x25bc56084590b0e 0x2cb449246db92a6 0x12144ec8cc10092 0x173c3b18a831552) (w 0x17344bd88a10b96 0x353c46d885d13d6 0x25ec4b88e171622 0x17344b78c6b069e)))))))) (q (q (q (q (q (q (q (w 0x173c63b4485927a 0x224a5b3c5cb169f 0x389c11088938a8a 0x17344bd848516ce) (w 0x17c4bd44858e62 0x25b436d84850b9a 0x11642c3858f0b22 0x2b044b7895312d6)) (q (w 0x1216394896a88b3 0x116622c86db92ee 0x241622c890512a5 0xb25b3c1111cf9) (w 0x14043fa841305a2 0x2c5c38e8a5f037a 0xb4617985270c8e 0x3e0468215001d))) (q (q (w 0x2da60df835d0829 0x1d3459b816f1a05 0x217446d8ab31962 0x18ce31985c696f7) (w 0x2494755814516f5 0x1fb25bdc93d18d6 0x1bfc35a82db140a 0x152c4b54a058df2)) (q (w 0x28be5178a688a97 0x175c51d454b8a96 0x2a2c4ba87791bf6 0x25bc41489790b0e) (w 0x170c2ea85cd12da 0x70e1ae81c294d3 0x2c5c3898b271249 0x25aa593c5270f16)))) (q (q (q (w 0x17143694b7f8e62 0x36ac5938973170f 0x217446d88a11c2e 0x29a45bf893d0bb6) (w 0x2c9e560854b12e2 0x2e4e0df878b0041 0x31ac5bfcb7f1279 0x16447064b9d92f2)) (q (w 0x205c28a8b9d13d6 0x29e454189d90f3a 0x25e458881111a9e 0x116442e88db1142) (w 0x25ec593882912de 0x152c4b8846b14d2 0x20a63bb89048a97 0x1c9452d83090e99))) (q (q (w 0x33dc2e349058bf6 0xb463ac82d0964f 0x213c11984ed03f5 0x17ec6da8b8f14ea) (w 0x8b445086f71d56 0x27d410080ab031e 0xd344a983051576 0x1874326848512ee)) (q (w 0x7ee2a58485045a 0x1214116861d0c99 0x1b4c76444ed8a96 0x2d9c22d818518ee) (w 0x24340298da5140e 0x1ccc4b9855d0386 0x22843a3889f1d3a 0x2a0c293885d11b6))))) (q (q (q (q (w 0xc8c22c882912f6 0x10c458c866f03f6 0xc141168eab0c32 0x25dc1a684ed0bf6) (w 0x39aa0fdcac1090a 0x25ea276c54b0c8e 0x7ec49284ed14d2 0x2dec4bc41fb96fe)) (q (w 0x18e44b5872d0e62 0x152c0fd89710c82 0x157c48641fb88d6 0x3343cb853d1dde) (w 0x33f418a84310f52 0x1c8430085ff18ca 0x22841a681e11a7a 0x12144bb885d11b6))) (q (q (w 0x28142838df489db 0x236c4508a791a12 0x33f40fd896910ba 0x1cc449e872d12f2) (w 0x254c02f8b828a0f 0x2494319897b0a0e 0x24f44ba8ab309da 0x16342c585830e62)) (q (w 0x1cb44bc858712de 0x141e2af853c89db 0xc5477780cd121a 0x31943908d3b0862) (w 0x25dc42e88a11a7a 0x2e46cb454b890a 0x152c3a483190622 0x22844928eab1b36)))) (q (q (q (w 0x24f4396897910ba 0x160c0fd89690e62 0x2d469d86168173 0x2d644383150e92) (w 0x1c9469d8a970165 0xcbc05a81db182a 0x254c55d81f70426 0x2e431d881b186e)) (q (w 0x25bc24289771142 0x31ac40787a90b0e 0x21742c58731127a 0x236c39689790b1a) (w 0x254a05ac4ed0d9a 0xd341a289251036 0x22846d58973016a 0x1cc449e885d11b6))) (q (q (w 0x25e42c3848512ee 0x2d64b584ed0e5a 0x2e1455583df18ed 0x2e2c1a2892512a6) (w 0x12144bb833f069a 0xf8463b44ed927a 0xe8472f454b87be 0x3aac05c8145101e)) (q (w 0x31ac42e88db124a 0x1cb44bc8731127a 0x18ce2a58b828173 0xaac4238a0512e9) (w 0x16fc63b481b845a 0x31ac26784c71036 0x18cc4a98a79127a 0x1cc42dd84ed0172)))))) (q (q (q (q (q (w 0x1cb44bc85cd12f6 0x32fc1d08b889037 0x2e43198abb1036 0x21742dd8c6b09da) (w 0x25e4398893d11b6 0x25b44b7896b0e5a 0x211c5a740b9816a 0x28f42728d5f12ea)) (q (w 0x29e46358bdb101e 0x17344bd85db08b2 0x1cb44bc8731127a 0x13b645088db10ba) (w 0x13b449287390ebd 0xd1417b8a791a9a 0x2e42ed858f08b2 0x25b42e6897b18d6))) (q (q (w 0x217446d88a1016a 0x1cc449e872d12f2 0x25dc0fd896912d6 0x183423a40b5890a) (w 0x2ec31a87250896 0xc5411980d303ee 0x25a44928eab17e6 0x25cc65886cd03f6)) (q (w 0xb7c3d487bf156a 0x29843d687ed0cfe 0x203c4508d4d147a 0x1d2c344874f0742) (w 0x236c635885d016a 0x24f417b834514f2 0x25ac39689790e62 0x2d7205cc48512ee)))) (q (q (q (w 0xbcc6e787170f16 0x23043e244ed8c76 0x18ce366860d986e 0xbc4486835d13cd) (w 0x25dc0fb87c51c02 0x9dc08347c5890a 0x10b42a5833d1c3e 0x11643e2863509ee)) (q (w 0x249475580b912a6 0x1b34333866509da 0x32c4337839312e6 0x25a43a5874f156a) (w 0x1cb44bc873103f6 0x28ea05cc0b512d6 0x2ad46f189730d72 0x2a2c4ba87790daa))) (q (q (w 0x25e405a80b912f6 0xd205ac96b0e5a 0x1b3c3b6866509f2 0x2a0c51e40b98ef2) (w 0x2e2216cd4f14f2 0x29944b989750cde 0x17344b68dfb173e 0x2f6c407842d12f6)) (q (w 0xd1417b8add1b6a 0x236c450896f08b2 0x24f4396897910ba 0x25dc0fd89690e62) (w 0x2d44b885fb090a 0x1b0c51540b992d6 0x24941798ad0885b 0x34c0868bf300aa))))) (q (q (q (q (w 0x12144bb830f0176 0x784104445992d2 0x199a27bc3151082 0x2cbc33784591086) (w 0x1243cb82dd1aba 0x34c23a847b0866 0x1efc6a784f70176 0x1eb43f687a9144a)) (q (w 0x2c4403488171b22 0x25cc0c286d30222 0x385c05c85db1b56 0x10b45b38a7912a6) (w 0x228446d885d18d6 0x29d40fb8731127a 0x25ec39281fb12d2 0x17ec396897914d2))) (q (q (w 0xb764b580b512e2 0x1e8c1a6834f0f99 0x1a440b8d910f52 0x44458880b90bb6) (w 0x25c463581fb12d2 0x25e446d885d016a 0x1cc449e8a6912f6 0x12144bb896b0e5a)) (q (w 0x7842198a2688b3 0xbec17e82090f2e 0x353c53a845905ba 0x29e408887a9144a) (w 0x25a42fd842d16ce 0x2d44b88c6b03f6 0x25e445088db10ba 0x1cc449e8a6912f6)))) (q (q (q (w 0x186216ec96b0e5a 0x33c237879703b6 0x2e2c0758119023a 0x152458e8547121a) (w 0x254c16e844b089a 0x1ea45b38d8914f2 0x2e442e88db1142 0x1cc449e8c6b0222)) (q (w 0x25ec3968979085a 0x2d44b885fb14d2 0x25dc0fd896912d6 0x16e44b640b5890a) (w 0x2d41d0874f0b1a 0x1cc44bc893d0172 0x3a8a05ac96b0e5a 0x12144bb89531576))) (q (q (w 0x36240d640b9927a 0x7ee47e8334835b 0x56216ec53b0b8d 0x6a064c0c90332) (w 0x278c064c0c90332 0xec41aa83d714de 0x1de436a828488b3 0x13de178807888df)) (q (w 0xedc208840f037a 0x19d448b454b8f16 0xd445828a848d73 0x24dc48e87c58696) (w 0x1ae43e2848c8f9b 0x36841b147c58f9a 0x26f431783c307c6 0x26623e6c7c5138a))))))) (q (q (q (q (q (q (w 0x1f343178e0b163a 0xf8400a47cd8f8a 0x1cac542481b87be 0x24dc3e6843f068e) (w 0xd346318a848f9b 0x1f3649b87cd129e 0x2c0c64387d31001 0x200633a89848fa7)) (q (w 0x10fc2b38a710fa5 0xd3454287870682 0x1f1473d848d1c46 0x2d9c4db47c58f9a) (w 0x1f4e33a868b11e6 0x26b2414c5631b31 0x1cc46e4485d8cea 0x1f163e687c511fb))) (q (q (w 0x1f3633a868b1dad 0x1c5a4bbc1011495 0x119c07d49858efe 0x136429440fb88ca) (w 0x151c07f82488a53 0xd861b0897693eb 0x7fa0f3c1e70129 0x12ac08341ff8602)) (q (w 0x25de23284670212 0x1dfc00a82eb0e29 0x1dfc54b8106940b 0x1dfc6c98a049477) (w 0x1ca46e44a058f16 0x29a633a89b69497 0x2ace2e785cb0029 0x23cc43a8e6f12e5)))) (q (q (q (w 0x2ad633a8689116e 0x28ea560c7991b91 0x117c5758ac10212 0x28ee4008b790c72) (w 0x1b5636a8a5106c5 0x3802560c74716f2 0x7dc54286b903c2 0xcf4246835f06ba)) (q (w 0x388c51d8e1d066e 0xd8a568c747148e 0xf0c1f18b4f8ec6 0x1f32568c74715a2) (w 0x69c2678b7b808a 0xe4c42e83630e9e 0x1054206878b0ef2 0x47416a81a502ca))) (q (q (w 0x12427282370236 0x7dc1988333002a 0x18d4678848d0f8a 0x42408086b9005e) (w 0x2de43a38ad101d6 0x5208dcac11476 0xcce2e083318b8a 0x1f32568ce0b0235)) (q (w 0x33042648a6102ca 0x124701847b023a 0x18ec35c8a85091a 0x25dc080833f0c6e) (w 0xcf419a82ab01d6 0x2de43a38c83002a 0x46c233844b1476 0x11ea4bbc76315a2))))) (q (q (q (q (w 0x8de02482371b3e 0x19bc11b8aab0d71 0x7dc19b833f16f2 0x2b0451d8109067a) (w 0x86424686270896 0x2b444bb8109067a 0xfc4303411b8236 0x2b4408d83630646)) (q (w 0x784158411b8e8e 0x1d7c3458738846f 0x139e03f808309ce 0x140c2e1808f10b9) (w 0x19bc2e6853b0672 0x14da303cb790e8e 0x6f456283750636 0x149415c8dcd037e))) (q (q (w 0xc6e175878b1d96 0x21745b084e70f99 0x2cec1e880b50636 0x10fc344866f0ec6) (w 0x200424687350236 0x181c1b182ab0c72 0xc6e3a38b790c76 0x15cc2b884251111)) (q (w 0x1d241ce81c901e2 0xdfc1c18c05065a 0xce409e808705fe 0x1a240c283f50b9a) (w 0x9441e18747087e 0x20fa078c68b10ea 0x542728ed7073a 0x1d1c2e683e70672)))) (q (q (q (w 0x2d3c34583c30d12 0x19d40788c0503fa 0x46c21f825105fe 0x12343a387c50636) (w 0x3c61e18b790c76 0x353417b88fd1c45 0x11bc02f8362827b 0x3c65bc874701e2)) (q (w 0x7263448a7916f5 0x2d840e485d506c5 0x1d1c272811b087e 0x32420fec5c110ba) (w 0x13ac32a84a7116e 0x5842b98571084a 0xcb602c858d0e9e 0x16cc3a48c151585))) (q (q (w 0x1cc47118e5505ee 0x21d434587a91b92 0x1fc0418cf30d7e 0x1143af832d0f9a) (w 0x10fc30e86890dee 0x18e440087350236 0x2de431d848d0f8a 0x540c287470672)) (q (w 0xd8a196c31b03fa 0x7f400a832d0bae 0xe2a0fec7470636 0x54c4f18e550726) (w 0x2cec12880f10e6a 0x46c21f8b790c76 0x7f43a385cd06c6 0x542728aae81e3)))))) (q (q (q (q (q (w 0x1bdc45b88f301e2 0xf443af813d0c3a 0x18ec3e2831b0ec6 0x7f42e6836316f2) (w 0x19d43a3811b087e 0x39c51f84aa81e3 0x160209ec77f152e 0x10142918b5d09b2)) (q (w 0x1dfc09e838b1b9a 0x19bc5bc80f1140a 0xf6451f8014827b 0x4f65bc80f1027a) (w 0x9420fec51d0029 0x46c21f831b9676 0x17341b1813d0e8e 0x140c047413d8e8e))) (q (q (w 0xce41758717065b 0x281442e8747027a 0x2de43bf866f01e2 0x2de40788a3e827b) (w 0x72209ec13d002a 0x10fc2c38b611536 0x2aca1bac7470236 0x173c19c44258132)) (q (w 0xdd609e874706ea 0x1de419c832d0e25 0x1d1c1ba83630b9a 0xcb60788b790cde) (w 0x9446e681470715 0xd8c3b183c30792 0x149417880790b92 0x21743c587130e2a)))) (q (q (q (w 0x10fc5bc866f065a 0x4f407887470236 0x1c0c292882081e3 0x3c208dc1b70f16) (w 0x3c63a38b790daa 0x1d1c0788a4b1509 0x4f63948a8481e3 0x1b74293864f0e29)) (q (w 0x17c01042518a76 0xd8c5bc878b037e 0x6840dd432d8e8e 0xbc41758079002a) (w 0x147c3278a710e2a 0x157c3c585250a4e 0xdd66228c888377 0x1d7c35281bb0bf2))) (q (q (w 0x1cd43a38363065a 0x1e2c0df8dc90abe 0x6ee3378b7901e2 0xbac1f2802104a1) (w 0x3c433781bb0b8e 0x6fc5bc878b0e6a 0x14946e6831a8377 0x9463a3836316f2)) (q (w 0x2efa18dc0f114d1 0xd6c549432d8b1a 0x14de2938b7089cf 0x1e2c3378a510e29) (w 0x181e3a3836316f2 0x189e281861318e1 0x2fcc3138a510e25 0x11ac327860705aa))))) (q (q (q (q (w 0x2de43c587350cde 0xd8c24681bb0d72 0x14da246c0f10e8e 0x10fa29bc78b05e6) (w 0x104c20a835b04a2 0x1e2c3378e730bda 0x1d7c352848d16f2 0x170c1b187630786)) (q (w 0x123417988010e8e 0x9465bc88010b86 0x5403c84fd15fd 0x15742fc8e7f037a) (w 0x31141758dc91912 0xd8c3af86a51ce6 0x1d1c29b81bb00a6 0x2de43c582510a4e))) (q (q (w 0x94429382dd0cde 0x166a0ddcb790cde 0x19bc29d82518baa 0xe4c61742dd96f2) (w 0xd412882eb0e9e 0xc6c16e850309e6 0xce42c38b790ef2 0x6ec42e87470b9a)) (q (w 0x2d8468985e4806b 0x59c3a742dd9506 0xb746c48b670b22 0x1bdc33a868b11e6) (w 0x11ac422868916f2 0xd41b1831b1506 0x37540dd885d0e8e 0xb7618d80f116d6)))) (q (q (q (w 0xd8c2e68bdd0bbd 0x2dac3a3842d0a0a 0xce642e831b01e2 0xbac20488ab04fd) (w 0x1c4c38b838905e2 0x2f742818c7d080a 0x36246f5843f0bca 0x1f4c0e483c3156a)) (q (w 0x1d7c5b087630d4a 0x19d419c803506c6 0x1cd44228b790cde 0x6ec42e88011baa) (w 0x2dac18d82dd0e8e 0x313421f41c981e2 0x1d1c3b18a790786 0x21143e981c90d72))) (q (q (w 0xd8c0788b6b1baa 0x1d1c0dd885d16c2 0x2dac1b1842d0636 0xb743a3880101e2) (w 0x1d1c09e80350636 0xaec30f40359b92 0xf5c19a413d8c46 0xe641c484848377)) (q (w 0x291400741c98726 0x62c2bd8484801f 0x34c0048e9e8577 0xa241598ba485bb) (w 0x2e32144c6f90dfe 0x170400a4339806a 0x4042e2883d080b 0x10b60d889be8813))))))))) (q (q (q (q (q (q (q (q (w 0x42c0088e691565 0x120c39582bb0906 0x23a008c5530a9a 0x39644de410b8a22) (w 0x10fe39488c88577 0x2712241c72b1925 0x12364de89cb0d4e 0x2642282c72b1295)) (q (w 0x1ca400c453b8e52 0x3474241453b8a76 0x14ec31f8939139a 0x24cc74e85048907) (w 0x14ec31f84830d52 0x1dd46d782508907 0x166e68e89448a0b 0x209c24185050a75))) (q (q (w 0x14163948d108907 0x1c9c24187291325 0x181e6d882508907 0x2b92311c1070a8d) (w 0x18aa313c2d90d0e 0x266c3ba87450a7e 0x14ec39486a50a0a 0x170c66144838906)) (q (w 0x2f242cd453b8a0a 0x1c9c4cc89291326 0x349c28288c9131a 0x14ec241836f06d6) (w 0x2c243b6436b8e52 0x39c44e644838eea 0x14ee6ff89be8a0b 0x12642148729088d)))) (q (q (q (w 0x52214c5610936 0x111e1c483eb07d2 0x17e4625848f14e1 0xa7c03c818102fa) (w 0x6fc20a84111c96 0x208214fce8306e2 0xb04206448f836e 0x14fe41e8ab28583)) (q (w 0x15867708ecd066d 0x33a2284c509149d 0x26fc52d8b0f0bf6 0x254423589030f32) (w 0x2cd40cf459b8cfe 0x296c2fd8c7d03ae 0x19220cfc9d10c3a 0x67c4df85cb0c82))) (q (q (w 0x35542fe88ec833f 0x67c343c9c71d02 0x166c07580ab03ee 0x259c75482f718d6) (w 0x240c028836d1b0a 0x11ac53289a913a2 0x19fc4a88d5712f6 0x1a1a0cfc9d3139a)) (q (w 0x274c4e6867f1206 0x1e8c2ee8c8a8b37 0x163c18787a90512 0x31ac33f8a8b0e9a) (w 0x11ac4818885069e 0x177611689d312a2 0x10c44df8a7b0b79 0x166c2ee861b1422))))) (q (q (q (q (w 0x67c48f8bdb18d6 0x11ac53289a913a2 0x19fc4a88d5712f6 0x2f2a0cfc9d3139a) (w 0x17fc2c8858f073e 0x185c30d874b0e9a 0xe842c887528b37 0x7840cf89388b7b)) (q (w 0x11ac48188850b36 0x274c4e6867f12a2 0x2a3a0cfc731136a 0x1b2c77780870356) (w 0x20b469d87d103c2 0x163c407879b174a 0x17ec2fe8a8b19fa 0x6ae33f8ae50566))) (q (q (w 0x391c69e8add0511 0x1cc44a885bd0356 0x67c4c585110a0a 0x26d44818885118e) (w 0x27344e9867f13a2 0x6ae636819f9336 0x3852144c3971215 0x31f2282c6410432)) (q (w 0xd1c49c459b8c76 0xae400a45dd92ce 0x1dc03985b48573 0x10540198e128b6b) (w 0xbac3c581bf13ce 0x108620f84208d0f 0x232c17983e316d1 0xd141a788cf11ae)))) (q (q (q (w 0x18ec6e746a9869a 0x1b5651b85c68d73 0xe042fd856d0e49 0x18ec13088e71162) (w 0x16c6e786670b36 0x1f403d805d00b2 0x1cd43c58b8700fe 0x2a8c1e488d68dbb)) (q (w 0x199c13082c706fa 0x109401686d31cee 0x161c473844f1b16 0x333446786dd11d6) (w 0xe643a780350cde 0xbe46ab867f11ee 0x109439488fa884b 0x194c01a442591c6))) (q (q (w 0x2d941a5890e8dbb 0xf0c37a8929053e 0x15b4008837f0046 0xbe41828377047a) (w 0x2cac3c383990e8e 0x1c944c68011932a 0x1d7417c8b110bf6 0x8f459540239322)) (q (w 0x311a381c747053f 0x3174319866d103e 0x1c942fe89930d9a 0x320400889950c6e) (w 0x26343c482f906ee 0x4638180230eba 0x1e1c31b860d0ccd 0x32045dc89950d9a)))))) (q (q (q (q (q (w 0xe641bb8d570cde 0x4639480111746 0x170c14f4023887e 0x444cd80230e8e) (w 0x28b44d140118e52 0xe646ab867f135e 0xf0c44187428047 0xd4367866f0eda)) (q (w 0x1de42e680231aae 0x3922011c5cd0046 0xa7e2b68c15038e 0x2a44131813b0de5) (w 0x21f445f84250e86 0xf8c010413b8022 0xd3c1fc895f122e 0xc144e1834d068a))) (q (q (w 0xd3c0df89168043 0x863bb89c30042 0x98e01187770da9 0x3a5c31d85c91409) (w 0x16340f187a9053e 0x1d4450989310b16 0x22dc43a8021199a 0x98c4e180351342)) (q (w 0x44212839905f2 0x5e2010c0230b9a 0x82131c40f1c96 0x866ab866f0dba) (w 0x3a44011877b146d 0x8c2e383990042 0x8e69587428043 0x355c17c829f1b7d)))) (q (q (q (w 0xb7214fc3990e9e 0x1e6c3d687c10fca 0xd46358653087f 0x1d3c1a784cf02da) (w 0x4421289c91aae 0xc5c0138b651902 0x10fa2e4c2f90732 0x9c21282f918d6)) (q (w 0x1d3c0b68d57099e 0x194c1cc83170732 0x10fe17c8d57006a 0x33c45f8d3b1ae9) (w 0x1094392843f069e 0x133c0138b650022 0xc5c3a7816d1aae 0x1e6a21fc2f90732))) (q (q (w 0x133c21287c118d6 0x18361cc874f1aae 0x2bd401681071079 0x26940c281ed1a5e) (w 0x160c09c856d0286 0x199a016c79b0f96 0x15a460185c50da6 0x242c130800b1882)) (q (w 0x1eb43f2802d1c92 0xd2c4b1893518d6 0x1834069834f0686 0xd4329843f0176) (w 0x9c5b28011084a 0x355c267866f0b92 0xe6418b874f02da 0x1e2c5b440d385f2))))) (q (q (q (q (w 0x2e4c136431785e6 0xd341fc834512b6 0x154763443f860a 0x98c0db853702ae) (w 0x55e179881b082a 0x19bc38986d10069 0x98e28f878b1aae 0x19bc63e87a70069)) (q (w 0x225431d88b08b93 0x306c1e5860f1baa 0x2f643b183cd00ae 0x4421282f9069e) (w 0xe643a784cf0052 0x15e0698d570522 0xf2e2c6829f0f51 0x172402b88911222))) (q (q (w 0x355c3a784cf0522 0xa400884250732 0x24d2306c4e501a6 0x1b4c0f0871905e6) (w 0x163460d813b1386 0x133c14885c9134a 0xe646ab874f0cde 0x26c0698029084a)) (q (w 0x183400888bf09ca 0x4ee3c5851f04c6 0x34a131c59b0ce5 0x163456d45c983c2) (w 0x30643f187a91216 0x17ec3928add182a 0x26ec0f181db070e 0x24d4323863b130e)))) (q (q (q (w 0x22fc13189a50b92 0x44212839905f2 0xa7a2e4c0d30052 0x15c65f87a90106) (w 0x109417c834f17b2 0xe643a784cf0052 0x15e0698d570522 0x133c01484250795)) (q (w 0x355c14883990e9e 0x166c488408381a6 0x15c44889070106 0x176c2e48ccd0022) (w 0x1c752890a80af 0x176c65f80830ada 0x1c9414887ad0fca 0x1d3c6ab84cf0c1e))) (q (q (w 0x109406980290732 0x55c1fc43cb85f2 0x1e2c182833f04da 0x172467183ca8b93) (w 0x1d1c1bb874f199a 0x172602b813b0732 0x1e5c39285310285 0x1e6c3d4860f0f96)) (q (w 0x23c40c286890052 0x373c29b805504b2 0x22fc3c581d70cde 0x2692306c93505e6) (w 0x18343a8858b0b72 0xf243a181c7050e 0x2f641bd89631702 0x4ec02b85c91236))))))) (q (q (q (q (q (q (w 0xbe4212801101a6 0x17fc39246338732 0x1ea465f87970ada 0xa1c30687510c66) (w 0x2e041e48743038e 0x34c014842512c6 0x22fc02b813b0bb6 0xe6417c837b17b2)) (q (w 0x18362e480111236 0x55e3c5835b02ad 0x55c4b183430c19 0x1d1c1828377126a) (w 0x172448d80570276 0x15e06981e10022 0x7b448580b30059 0x84454281db15ae))) (q (q (w 0x2cec4b1835b04ae 0x24d430782f30e4a 0x2f6c3d687e503c2 0xbe460189b104c6) (w 0x19bc01481d7084a 0x133c2c180d30522 0x15c6ab83990e9e 0x50a016c0110e8e)) (q (w 0x1f940ed890b1ac2 0x2f643cd87ad0f96 0xa421282f9069e 0x1d3c26780d30522) (w 0x14fa09dcd570732 0xd6c12b8211020e 0x166c17980d303ae 0x160c01a81ed02be)))) (q (q (q (w 0x355c33783990e9e 0x4ea0abc01100ae 0x1f9439282dd0176 0x1e6c3d6860f0f82) (w 0x55c136831319c6 0xa44014842505f2 0xe643a784cf01a6 0xd43298569005a)) (q (w 0x2b5c09d41579aae 0x244409dc34f06f6 0x22bc041415f8732 0xb40ab815f145a) (w 0x4ea016c39900ae 0x272445d89190106 0x32040088399005a 0x3a9c080853e805b))) (q (q (w 0x1f043f28ad705ba 0xbe45ed879b0f5a 0xb40868029084a 0x1d3c26780d30522) (w 0xc1472e8d570732 0x20c4d183770042 0x3a9a02bcc811176 0xbe465f816d0812)) (q (w 0x34c1488029084a 0x355c1cc874f099e 0xddc01083051cba 0x20c02b8c81135e) (w 0x15e0168c811176 0x22bc5168ad71dc9 0x160028081000e 0x50c042818d0045))))) (q (q (q (q (w 0xbe456b890b0182 0x1eb43f2879b0f96 0x1d3c26784250052 0x34c6ab82910732) (w 0xe041e68142800f 0x1c00481c706fa 0x183c39280050106 0x1eb43e587e50796)) (q (w 0xa421282f90f36 0x1d3c26780d30522 0x10fa002cd570732 0xdfc19f83c31856) (w 0x142c8816319c6 0xe6417c874f00ae 0xf0c5dd4005805a 0xdfc19f878b037e))) (q (q (w 0x16440b18ce31362 0xbe4182837702ba 0x32044e483990e8e 0x223c39240238022) (w 0x78430783530626 0x1f0408682f90792 0x14011879b0fde 0x133c1488425005a)) (q (w 0xa46ab83990e9e 0x1c392405781a6 0x22fc17c860f053e 0xa421287a90022) (w 0x1d3c26780d30522 0x1d0c0e38d570732 0xe643a7802300ae 0x8e002802d01a6)))) (q (q (q (w 0x1a016cc830c59 0x1d0c54881c70ada 0x15e1cc874f01a6 0x3aa41e18317123d) (w 0x338c4da837f069e 0xc143a78d0702c6 0x444e8839905f2 0x846408023139a)) (q (w 0x20e2ae8d988103 0x10c416788c51769 0x2162a4853d1ae6 0x1a94504842d0069) (w 0x160c01987511b9e 0xbcc02a8259010a 0xcc6cc40858f16 0x2162a480850a6e))) (q (q (w 0x4ee29b80330105 0x2792042c1d70109 0x26fc2fd838715ba 0x262c042863b0287) (w 0x104c2dc89a90276 0x1e2c17988c70052 0x247c4cd837b019a 0x262a042c3131726)) (q (w 0x191c31d89a90286 0x4ee46380290b36 0x151a0a1c25d14e9 0x26fc10982171c0a) (w 0x231c05580eb0286 0xf1c2a4814383ee 0x97c12c835b12ce 0xa40eb898b00aa)))))) (q (q (q (q (q (w 0x6dc1e18b9305e6 0x37fc218853c82af 0x1dfc3a889bf0b06 0x14dc58b855d0cde) (w 0x2140db813b02ae 0x2e4c48f837b1336 0x9840e382b5050e 0x10941bf8e490786)) (q (w 0x8c4e6801101a6 0x33404080211902 0x2161cc82f90626 0x39fc218877f0a75) (w 0x160c4cd855d0a7a 0x14dc58b866f0ea2 0x17140a14157819a 0xcac07783c50a92))) (q (q (w 0xd6c0fb89670156 0x1544cd825f04b2 0x262c1798029021a 0x78c09d81d702ae) (w 0xe641898085016e 0x32044e6808103b6 0x4401080d30046 0x259a077c2f9084a)) (q (w 0xf0c40d81f70656 0xdb45c987b504ae 0x76c09d80ef123e 0xbcc040842503c6) (w 0xc4c04280b70f16 0x4464089cd05f2 0x8c1cc80d303ae 0x4fc09d40858042)))) (q (q (q (w 0x166c0e382871352 0xf0c3da87431522 0x3aa448f83171036 0xc143c58085069e) (w 0x2744069842505f2 0x273417980810022 0x2160108c810046 0x1c00481c71965)) (q (w 0x183c3e5872500ae 0x1d3c14884cf0f36 0xbe44da8a2d1aae 0x34c01484250732) (w 0x21404080210046 0x1c6668938800f 0x44010802313a2 0x97c0e780e8800f))) (q (q (w 0xbcc3228a290e56 0x39ca008c36f0f0e 0x6dc2fa80218da6 0x274c74d8d388047) (w 0x2066e182da80af 0x119431a85eb0a8d 0x34e69288fe810b 0x3a66578c7f11f5)) (q (w 0x234c077c73111c5 0x322074c0e90277 0x1bf447b413f89d2 0x29c05486a50d9a) (w 0x55e01a874a8287 0x345a0afc72f11fd 0x3c46741638d5e 0x1d8c481400f81d2))))) (q (q (q (q (w 0x2e4c35483c303db 0x234c07488cf0f16 0x337a007c33f001e 0x18d4536844b0c82) (w 0x2a435788ef0432 0x1a9407488cf0146 0x1dec72285c68423 0x23dc68b82111206)) (q (w 0x3a446781bf001e 0x232c1a7813a801f 0x34a40af400f801e 0x22f42e3415f91ee) (w 0x2cfc3b042118f16 0x8440f6425d89c2 0x6fc0af8b930786 0xd141a488d31196))) (q (q (w 0x3a4467800f11ae 0x206a007c88b067e 0x404465415f89fa 0x233a108c0eb023a) (w 0x303c47580e9164e 0x19bc010803484c7 0x37340db874d0a4a 0xbcc20784150726)) (q (w 0x34a400288f711b6 0x23da002c0e9119e 0x23fc69480050f16 0xd6c07788d30986) (w 0x1bc2002c0e9119e 0x206c07488cf05e6 0x297c51987da8043 0x23dc17980210d32)))) (q (q (q (w 0x3a4467835b1462 0x1c47f87830786 0x3bc46983d711b6 0x23bc1088e1c8043) (w 0x28c05280050042 0x23ac00780e9119e 0x161318903181e 0x23d2010c09300f1)) (q (w 0xb4429b409386da 0x23fc003813a81df 0xbcc04942118986 0x170c3af89028127) (w 0x3a44678b170d4a 0x98c2f288ea84c7 0x178a131c0a50152 0x1dec47f88eb0b0e))) (q (q (w 0x113c1ee876d0ee2 0x1bf435286af1206 0x84446d826311ee 0x84605380a50152) (w 0x233c1088a1d11dd 0x170c481421181d2 0x58e60788eb02c6 0x4741e18b931195)) (q (w 0x240c2a380eb0ec6 0x29447185c30a92 0x303c47580e9119e 0x28c007847b0896) (w 0x23dc10888df0152 0x16402e88b102c6 0x1ec03e805b00fe 0x3a45c988ce82c7)))))))) (q (q (q (q (q (w 0x16a44fc42638786 0xa1e28f801484db 0x14f20f6c5c303d9 0x5446d84310bd2) (w 0x119c2e283c908ee 0x151c0f689030896 0x47406680eb0b86 0x2940548549023e)) (q (w 0x1446b800f0146 0x237c0b18c0f11d6 0x2520f6c8e30422 0x3b5c47b8d5503ae) (w 0x16c35281431a2e 0x1f403d805d00b2 0x232c1b6816300fe 0x50e07488cf03da))) (q (q (w 0x18b40a1872d11fd 0x34a0a1c16311c6 0x50c31d88f70e5a 0x29c054816311c6) (w 0x1d32069c0e9119e 0x19fc2d54143956e 0x29e05380a90dfe 0x85c6e683271c09)) (q (w 0x20dc62e80d30426 0x3a4467863b05e6 0x240c1e18d708153 0x2a446d8091180a) (w 0x7dc00288d7001e 0x2a605388f701a6 0x145fe8a6b0455 0x2a44588b8f0d4a)))) (q (q (q (w 0x1fc02c80d303ee 0x16c02e807b00fa 0xe3c0b98cda82c7 0x2fa417b83ab11a6) (w 0x58c1e18e5b0656 0x23dc46b80e9119e 0x1a940028b39014e 0x7dc05488b1171e)) (q (w 0x1fc02c800f01a6 0x16c02e807b00fa 0x240c1e18c0082c7 0x58c46d8091180a) (w 0x2a44588b8f0d4a 0x34c0fb800511ae 0x1ec03e807f00b2 0x23dc007805b00ba))) (q (q (w 0x37ec47f40a9814e 0x238c2e1872d11d6 0x236c0488903089e 0x7dc00288d7001e) (w 0x1fc02c8ed701a6 0x16c02e807b00fa 0x22c458f8b8e82c7 0x7dc3bc846f07ba)) (q (w 0x1f403f805901a6 0x240c02d805d00f6 0x29c47b80a902c6 0x234c187811e82c7) (w 0x238c13187311196 0x28c0528dfb11d6 0xa1a051cad7001e 0x1e2c209871b036e))))) (q (q (q (q (w 0x28c55988e6814b 0x3a446780d3042e 0x23bc05388f71aaa 0x2a476b816315c2) (w 0x1ec03e807f00b2 0x34c0fb805b00ba 0xbdc09d40598b56 0x1446b80590656)) (q (w 0x1606981f7001e 0x160028caf11f5 0x14012803713d9 0x94662804e801f) (w 0x1b7c241404f800a 0xcec4b240598c7e 0x2dbc4878efb1d86 0x259419d891c80b7))) (q (q (w 0x2dbc02d83991d86 0x154c2e78241090a 0x7dc370801509ae 0x330c73486310c56) (w 0x16439481eb160a 0x25f202dc63f0e4e 0x26644c7898d0216 0x171439387291a4e)) (q (w 0x462fb801080bb 0x5400885cf00b9 0x39a402a805b08ce 0x16e31f81050e56) (w 0x27c414c82410781 0x84c12180d9154a 0xb143af86a50c5a 0x3fc0d981350262)))) (q (q (q (w 0x27d42328467002a 0x39a431f805b0ab6 0x164394872b1986 0x22b202cc36f0e4e) (w 0x191c6e7405b988e 0x1ee3938cd480bb 0x53c0a384ad00f1 0x29d203ec27b04e6)) (q (w 0x22ea01ec03b007a 0x140c23d407f8f0e 0x29e2358c128147 0x22ba054cc7b04a1) (w 0x22cc27a87891826 0x22a203fc07f007a 0xdca03fc07f0a9a 0xd0419740d38c7e))) (w 0x226417b80d3112a 0xd942ad872b113a 0x22cc03f803b0072 0x39807a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,3758301189),(2,17),(3,8389091381),(6,15089733908562725355524),(7,23576857594774246886965257),(8,9187564026180796752008),(9,1062978720179380399),(10,13825851550),(11,72544109475053028991615112),(12,1080992567657357415),(13,981874339568910491),(14,954870335467126933),(16,7527145383217088184475),(17,72846488553453821007102113),(22,8781695141206245695646),(23,1085498367583641769),(24,616566079247609626062098907298),(25,15906611389),(26,15704498285),(28,16711360519),(30,843783),(31,76775054542658520262819899),(32,873798943896756375),(33,594282856382804848253833912473),(34,1040431),(37,145138219417609),(38,528130862587728608763308392004059899494404),(39,2804229382568962916361),(41,11275534473),(42,13423018121),(43,9372081025208846090310),(44,136904970133673),(45,76171182144862937153110215),(46,9445818464107209760937),(47,1564799),(52,15089778950057228369924),(53,11476992165),(54,9445561724838488285292),(55,274750366615412774),(56,68725584134173),(60,13691617436),(61,2072696),(62,8670884048183659585691),(63,17249017863),(64,11216192416093779099688),(65,8892344074404737130656),(66,1058472920522186918),(68,574469468045031985667647225992),(69,14942214005766452543494),(70,100617462005913),(71,68725987041360),(72,571989592027619366),(73,1085478022457639065),(74,8892371076208338976932),(75,9150665994297548857451),(79,954863187835805735),(80,563012082740928553),(81,114903864623112),(82,596759038582123027520885751982),(83,62128917127175),(84,140754603090103),(85,252231819259592726),(86,10201563160),(87,100059316658183),(88,116561924366499),(89,13020446739),(90,1523770),(92,6863008549512208138260),(94,1270064574820999191),(98,110513066680473),(99,12483518613),(100,119857237680279),(101,873787398487720084),(106,83417947822950443213070344),(107,1243022086335823893),(108,873787398689071253),(109,873797844385079445),(110,959373384130699413),(113,574473698879455158262861996185),(114,98966449619093),(115,986394983572717723),(119,9445872508951267451049),(120,128658363621485),(121,1252017190694215698),(122,1080956278068961333),(123,4686017986905946644521),(124,873798943896707223),(125,8892375605648502759575),(129,995399983871516829),(131,106664910143639),(136,8389451853),(137,1071986469458370723),(139,17114185831),(141,8892407127548030836895),(146,855784545655660693),(148,77379554485579865845629104),(150,8744815164409612288203),(153,72846340961476386118508697),(158,56631426072623),(159,9445714854924011135127),(161,77377746429895980700516460),(162,68724644552745),(165,1148547663124029642),(167,873801142920011931),(168,986394981894971547),(170,1085496718316355740),(171,15704498268),(172,981891931754954907),(175,13356228791),(188,77380550681814691420242096),(189,70730241040197231972810914),(195,252231819058225183),(197,1144037462735388731),(200,123156108107928),(202,77379517592080173151682712),(205,103366643761311),(207,9372081032906099392638),(212,53332421091353),(213,1144050660901912702),(214,1297106518113787932),(216,9372031486162768306302),(221,102816686727334),(224,1008894837821505688),(225,15100993689),(226,459394102711345189),(228,9187334326103434567733),(236,463899901496205347),(238,8633932013241286017178),(242,14499375053308271304738),(243,72846303856305310170136739),(247,94569275629730),(248,98967322140834),(249,3624003139441101663229569740353695029838004228),(250,98967590600869),(253,1044962119492493478),(254,1085482422651699358),(255,58829375463459),(257,62129319567395),(260,10846928735012546469922),(261,10847144907794660253730),(262,10847144912193109418018),(269,138554573168797),(273,9372026955621817253998),(274,1035923583082487970),(275,1035927981128999074),(276,1035932929870856359),(280,8389533756),(283,571987942558785577),(285,131407411994782),(286,1135030266031145053),(288,14228611241),(290,9408897950511454011578),(291,563003285842599981),(292,127558852591774),(293,130303403532450),(294,8523215512854781509790),(296,2089134),(297,1044962122244227267),(301,279807698138767307039261720580),(302,633898146049144224169996574782),(310,8892344072205713907872),(311,77682376290324982141395107),(312,71335294173754012357468323),(315,1058459173606678686),(320,8892186430823579590816),(322,140754603065531),(323,1085491219281592478),(324,6044420523010137706346325943230490),(330,1080961229026320552),(333,1044962118888358051),(337,14315182367881767813124),(340,130857454854351),(342,8855473044873034522677),(344,571987942156083236),(348,77378853432731775649710238),(349,9372081028507380973679),(352,7010609525906390442144),(353,77380107739269544325480608),(363,572019280452116521),(365,1369121227842879528),(367,1369155862660497452),(368,1369155862660481064),(370,9445818436616130519200),(372,72846562137745039782396073),(375,596759038582046463027678879880),(378,72542559786405306744242336),(385,140203907702971),(397,128651249950822),(403,12617998495),(404,21104030009141027007087100420042047492),(406,68725584076829),(408,15101182126),(409,1843374),(412,128651249934404),(427,1040435979809628329),(432,127005875314841),(433,1144052859521712237),(434,136904701304985),(437,136905305702511),(442,633898146676459634463824584912),(445,270246767524782099),(451,56630956286002),(471,20605244905497411524121488118362800132),(472,102816619602077),(473,1085496715564769455),(474,1144046262183952436),(475,13691756725),(476,128658297225343),(477,873802793664045225),(503,1148521271623278765),(504,140203236188335),(505,9408879913571680829602),(507,1085497268340482223),(508,810740300024061992),(509,1144046262183968822),(510,1135006073419169829),(514,15100919966),(516,123707340431513),(528,4631060530),(532,75264192573685146416914568),(533,918838790138970266),(538,7971254385303482668233657216450564),(540,1459208065542299714),(542,138554169589859),(543,72844791214251076483489845),(544,131955623452775),(545,68726658138189),(546,1053939631262097570),(547,927844889882189994),(548,116561924391109),(553,1468216364308684866),(554,1468229558850871362),(556,119859318284469),(564,1080990364607701016),(566,436889300794646560),(567,140203907670203),(572,9150409311109021220904),(575,136904298799273),(576,8633950029289935356063),(578,16711630906),(580,954863184681312297),(581,1148550407876067494),(582,9298240005718479437935),(583,9445746387818185621663),(586,8560212598639050645640),(591,2072583),(597,8892375605648972603550),(605,132506654941337),(606,8560329690579020873890),(616,1071986469458550989),(619,1044962121640165574),(627,102816619552937),(628,1153025970560802971),(630,72846562344937012799799465),(631,127558852739270),(632,1058449279075770522),(635,132504842805404),(637,129758144356522),(639,9445881487010913779872),(642,1040442027190706345),(643,8302025742198462685332),(644,62129588412495),(645,8389410861),(649,12396644407632502292552),(650,12396716465226540220488),(651,12396716473473078771788),(660,1008927826593300680),(661,633897843965317322347101356189),(662,1080987069898670284),(663,1080987069898670280),(666,1801489334542024722),(667,1085497267669508265),(668,130304880107693),(672,68726724927533),(673,112162938249370),(677,8892344065607100465333),(683,127558852534455),(688,8523323608043005337753),(691,136905372541081),(700,62129655570479),(701,136903896236219),(702,901257829432726516781994573860),(703,1058472919582498986),(714,13503521126143666995231),(720,1541591888941272553707278082113540),(726,8892398125847408255189),(727,139103322218685),(728,132507057873052),(729,1541601795182038897289613988200452),(730,1135028616763703469),(734,563009333559205917),(739,17114603694),(744,9445746379021354344601),(745,112162736890010),(750,9371765736944067092537),(759,8892402629447035256993),(761,8892344063958369771673),(770,1058448729051619482),(771,17114833127),(772,58829979541554),(773,16711999689),(785,972886384183795874),(786,1085496717913481377),(787,4612194978516494032937),(788,499949591920762906),(791,104465887043737),(804,127558852657303),(814,817073675336435017756311044138),(815,102816619503766),(816,129208120107174),(821,1324112719359836199),(829,1085498367583838409),(830,127558851551271),(835,72846082662024456281907353),(842,139104127639708),(845,1139543212849496237),(846,138554573168874),(847,130857655681133),(857,8560194570494699405465),(860,9445818464107210006697),(873,132507192090782),(877,12483231802),(882,9445746380121671336093),(884,1148544910854881448),(886,6863008542919232012345),(887,7181082669),(888,1153054011597381808),(890,116560313516069),(902,1058448727910678691),(927,12684599404),(928,810731503931039785),(939,1148544912868319401),(946,69826169659454),(949,1144028117624897718),(953,9371630605861944369161),(958,91882531741305218944827432),(959,132507192058014),(967,14351864145614343290884),(968,1058473471284469929),(969,8892371098750474960950),(970,1769969080590188548),(971,14647012050793696116740),(972,127007888842902),(973,14794631044877875544068),(974,15089787958356128956422),(976,126457461932231),(978,17047388351),(980,14610163604140780027908),(981,14794640053176776130566),(982,14942204997467551956996),(983,1787978535659913234),(984,752135226389880882),(985,9445818463007429746864),(986,1153054011328946352),(987,117572721930475793989894150),(988,1751949738640949266),(989,9445579743636118282393),(990,8302007711304393064584),(991,3252501),(994,1135035760232996921),(995,3186971),(996,3219739),(1002,106665380077737),(1003,103366643802266),(1007,3186987),(1008,3219755),(1017,3219773),(1018,140750106263711),(1020,3187007),(1022,193137688850243785514731831302),(1026,3219781),(1027,3252549),(1028,463901001746030600),(1029,14499438098204019703812),(1030,98959805005829),(1031,14315015698961427202052),(1032,3219787),(1036,3219805),(1037,13825990839),(1038,178125917454405),(1039,77380144857965714686615757),(1040,9445651802879423676575),(1043,16913473660),(1044,8892344074403931488409),(1046,3187055),(1048,1144042963649331311),(1051,8892389116999288594608),(1052,1053934680305098792),(1053,680074333749944358),(1054,100617059377302),(1056,30789882634260),(1057,12080996517),(1059,132506654728361),(1060,127006143865001),(1061,139100771770522),(1063,3800470662737129971748),(1065,69826572541994),(1067,10847144907794861588519),(1069,314466089824020336221834379270),(1071,1062952328142102692),(1072,9445746396615688134809),(1073,5192891141693441703634822935986344),(1075,8707921675158453280930),(1077,130304208838818),(1079,1837510434241421378),(1081,113262516986030),(1083,633901772789214102029219545124),(1085,1148547113099509926),(1087,9445818434416838828192),(1091,544968543952085028),(1094,544969643463712790),(1095,1243039128766054421),(1097,127004734316671),(1099,77380587593328784301293728),(1101,9445881484811152253088),(1103,68726389317673),(1105,623982232289476911651101114393),(1107,69826572542026),(1110,9298240007917838893258),(1112,569483248557709473859642834972),(1114,1080992565912174650),(1116,7600900822769125843102),(1118,9445881516147770515616),(1120,9445818464107142906029),(1126,23575750731575332442406918),(1128,76171181910645516604006524),(1130,20770729053268071102268319071845089284),(1132,267424065694036752976560070684),(1134,126452226678852),(1136,8523287544602980450359),(1138,981901275388805217),(1140,981897980142665818),(1142,20771378177042071702229884386209472528),(1144,131405465313438),(1148,1486237360290619461),(1152,70125667485961969869537416),(1154,4612194984565821554741),(1171,900812289283104805),(1216,76473450412164107768037529),(1218,72846488539946319787458718),(1258,4686017964915714072617),(1259,1071986469458452675),(1260,14462598659850004201478),(1261,1139541563380555949),(1262,2089281327771555914135819929124868),(1263,59380205248579),(1264,69826370822199),(1265,104466155479194),(1267,8892344056810604724377),(1268,1058450378654703789),(1269,14499483139698522718212),(1271,110514207400086),(1272,1071985916615409820),(1273,572017632728260663),(1274,1044962121640099993),(1275,111063963557957),(1276,8892344074404938490016),(1277,954863188641259577),(1278,15905644612),(1279,8634112177563251892320),(1280,1044962120968954014),(1281,68726859587658),(1283,72846082639502610794053768),(1285,8781690621113876734121),(1286,1071985917487964323),(1287,117108391477397),(1288,7248601124),(1290,1040432681274597526),(1291,140204444598459),(1292,14228742341),(1293,3252551),(1295,5570592804),(1296,9187523498183606435976),(1297,1144037464480137307),(1298,3252519),(1299,6912770084),(1301,495452590436900937),(1303,127558852739273),(1304,69826572509246),(1305,16980213949),(1306,1144030866068389951),(1307,140754603040943),(1308,127558852329583),(1310,14351918195407746891782),(1311,132506722296015),(1312,113261980008599),(1313,188421),(1315,104465887043734),(1316,140200283381914),(1318,136903023509662),(1320,1958015),(1321,9187564045975026213039),(1322,9298240000213807407177),(1323,139100973129882),(1324,11732701222670459912222),(1325,68727060881444),(1326,252230719546728493),(1327,139104396091548),(1328,8523489359),(1329,69825498570784),(1330,68726725288027),(1331,131405465313431),(1333,1071985916682657967),(1335,102816686727318),(1336,13423149193),(1337,69826572509222),(1338,6912786470),(1339,7382818886),(1340,8523276319),(1342,77380587593332631518388400),(1343,1884165),(1344,101167351931007),(1345,8523669583),(1346,1135043461243666541),(1347,100063678734341),(1348,252231819259576340),(1349,8389533788),(1350,9335137973273452019881),(1351,62128917127200),(1353,842274297670394025),(1354,127007083143318),(1355,130857454854339),(1356,77380661380308926490812592),(1357,69825498677327),(1358,2693476858882863341588),(1359,9372026969915737407656),(1360,102265051635863),(1361,104465886945446),(1362,7010609521507941212313),(1363,70126220762173494508462216),(1364,152462618852245461469714505351593193422852),(1366,3187019),(1368,68727060914268),(1369,1794222),(1372,837761893560393765),(1373,102266796671027),(1374,7379517383580169338937),(1375,1071983718397690025),(1377,21103766325435267800946992707302195206),(1378,1153024871250722991),(1379,265743167897444377),(1380,959380533573869704),(1381,1144046262184312928),(1382,12819267636),(1383,130857387499689),(1385,102816619479190),(1386,7584178244),(1387,8389484604),(1388,463924642386993193),(1390,68726054035529),(1391,9445579743086698168480),(1392,69826169856038),(1393,140200014848166),(1394,508966138030923824),(1395,508967238280945737),(1396,7248633892),(1397,1044962120432017571),(1398,1071983718196240547),(1399,495455339820146730),(1400,9335137999664952508592),(1401,8523751531),(1403,851211119455780900),(1404,252230719546662932),(1405,8264979113517006028896),(1406,12684599388),(1408,60480052191267),(1409,123707340300424),(1410,2039860),(1411,109414226124958),(1413,62128917282889),(1414,55012766376997380338499636),(1415,62129319616557),(1416,8523751527),(1417,1071984270166646959),(1418,2072628),(1419,1085498367181136041),(1420,59380540547113),(1421,495452590436933699),(1422,117111277412505),(1424,499930348655099951),(1425,9150666052577101668520),(1426,1053937981860438183),(1428,1135006069392375860),(1430,104465886994601),(1431,7248076835),(1432,2693476858883266084889),(1433,9371981917425580884038),(1435,1459225657996804132),(1436,126456052408487),(1437,8523309111),(1438,8523702375),(1440,12349530271),(1441,14610172612439680614406),(1442,7584178212),(1443,69825498677279),(1444,70124486750212318741995656),(1445,1071984270166532259),(1446,1080962875139088436),(1448,1297106513885888536),(1449,855787295844130979),(1450,9297969753449839820898),(1451,104465886945319),(1452,68727060938832),(1453,9371954898027645567028),(1455,9335137999664952705249),(1456,8389402653),(1457,1053941280126369860),(1458,270248416993779748),(1459,21104029989325219710870354255985819652),(1461,15705358435),(1462,1787970838340345922),(1465,140754603090095),(1466,1117025214377189577),(1467,623994323613834496639500861481),(1470,139103322218668),(1473,127006345191593),(1475,132507192090849),(1477,6862999526923884249145),(1478,7248633924),(1479,7382818854),(1480,139654084739284),(1481,1085491218006483097),(1482,8892402627797768020144),(1483,131955623436397),(1484,1148547113099247687),(1485,1058459725174702275),(1487,68727060832347),(1488,508967788036612144),(1490,188181697009966716149051817988),(1491,1058450378654703779),(1492,562980743303954461),(1494,562980743304069149),(1495,62127574949958),(1496,8892402629997261234345),(1497,128657088454765),(1498,1144042956669296708),(1499,1044962120969011358),(1500,128657088553020),(1502,4685981961960171184183),(1504,1139540463198109884),(1505,508966138702258250),(1506,1058450378654703791),(1507,252231819058356271),(1511,139104328958079),(1513,819754098429468729),(1515,927842690590482582),(1516,4611938249146934468633),(1517,68725986730013),(1520,13893140675),(1522,8634112153374935605300),(1523,1085498367852232860),(1524,8892402629444485013660),(1525,8855491096657825472564),(1526,1071983718196175011),(1527,131403384914083),(1528,106663500783767),(1529,4464440855001540362265),(1531,990912327766794394),(1532,819747501359702073),(1533,2292152470062705267505270049783812),(1534,1071985916682657955),(1535,1044953874698936456),(1539,819754099503210553),(1540,15121631802781931071988749865056337926),(1541,188180185373013794954013704196),(1542,53881573171253),(1544,409872651033698323),(1546,14647124667723489001476),(1548,15121510078609214046209153087049875460),(1549,21103076649220553042591711637287256068),(1550,77380144844449415293264047),(1551,1008921229187940551),(1552,571989592027619350),(1553,131957100544127),(1554,572015983460802601),(1555,91882494613610099357548552),(1556,11275305000),(1557,104465954168985),(1558,76775349875233827682164937),(1561,53332421484617),(1566,932356736383549611),(1567,252231819058339862),(1570,9445818464107209818285),(1571,119860459299015),(1573,9187491959788853690504),(1574,12752183449),(1575,98531217794714170529488921),(1576,2515296122368746694291070814126084),(1577,9445588746436856766617),(1579,103366643867818),(1580,572019281995718711),(1581,69826572542014),(1582,1085496718383702214),(1583,544967994061987881),(1584,1765437995051483176),(1585,2039932),(1586,59378191736873),(1587,5503361059),(1588,62129789739085),(1589,8389042221),(1590,17047724158),(1591,130857387450534),(1592,360328106927792153),(1593,752131927318011940),(1594,136355146301539),(1596,8707921659766498492578),(1600,68727060521013),(1602,127007083389081),(1604,123709890928812),(1606,130857387499686),(1607,132507124949193),(1610,8855473082259450224692),(1611,128654940856372),(1612,116560447397947),(1613,16980017204),(1614,12080611380),(1616,544968544220520489),(1618,219908366032931),(1621,1080990368634232943),(1622,1416267477408586064645015188729272055726391300),(1626,9445818463007429755053),(1628,508967237542584389),(1629,1135035764393894012),(1631,237712598388855283939478208516),(1632,283757564930498568),(1633,17047691390),(1637,15033368672),(1638,563016477834649641),(1639,1148521271623344298),(1640,8389091373),(1643,314474552489432260888930336772),(1645,846776247090700436),(1646,486421748863377444),(1648,53332421509197),(1650,1157564204669861942),(1651,77380661222659848177696918),(1653,855785096552505507),(1655,30789882683399),(1656,1071983718196240559),(1658,6510190624),(1660,9445746380121671336095),(1661,104465886945433),(1662,68727060471853),(1663,68727060521005),(1666,508966136889843753),(1667,68725986779165),(1668,69826572116015),(1669,9298172423680214138904),(1670,16980508784),(1674,69826572148783),(1676,64078676578567315838517284),(1677,131957100691583),(1678,62129588052009),(1679,314474553079723567647203311620),(1681,103366643630143),(1686,103915929772194),(1689,1153061708111863998),(1690,1139543212849717450),(1693,1751954682080706564),(1694,59380205002793),(1695,9445746380121402900633),(1696,9298212954429740515436),(1697,140203907670199),(1698,436899746758762521),(1699,132506923622601),(1700,126455917600820),(1701,104465887043750),(1702,571987942693027887),(1703,8523669551),(1704,4685725226541284319257),(1705,71637525696216612669448346),(1706,8389484580),(1707,68726724976693),(1708,8781505959233624285350),(1709,8781690615065019236521),(1711,8523751503),(1712,8523309087),(1713,69825498578975),(1714,104466155479210),(1716,139100973129898),(1717,188185324230183448801647394820),(1719,7181320242),(1725,104466222637083),(1726,405634195730033641538971163176512285605923),(1727,884741),(1728,104465886789671),(1729,8486331036854419472534),(1730,102816686727321),(1731,12550856857),(1732,8523096095),(1734,6577430605),(1735,1153061708312830135),(1740,8892344074404938457248),(1741,4899495972),(1742,9335137998565105336489),(1744,69826169856062),(1745,1148554258247311480),(1746,4611938249145994944537),(1747,8389402701),(1749,37782879898563637913108484),(1754,463901551501918253),(1755,9445818464107210014893),(1756,9150395774467387613225),(1757,8634085131779922862176),(1760,1139539911093215405),(1762,269893900405549592242462785540),(1763,824257698123431988),(1765,76775423657685629755785274),(1766,13691756731),(1767,9445818464107210014889),(1768,1153024871049322656),(1769,306275564543836180),(1773,9371999958213174616116),(1774,14462751801482010001480),(1775,1053942376751988790),(1776,49515893021059882311932294552961187875),(1778,905332938790838430),(1779,102816619372694),(1781,53332488216601),(1782,1080961228892078247),(1783,56826302738952798155849876),(1784,69825901084719),(1785,7969714099904672096277),(1788,878301993499820183),(1789,68726658179163),(1790,1148549312122437783),(1791,7248601156),(1792,4464440851153048338457),(1794,1040440927007817886),(1797,127006949236919),(1799,16040583331),(1804,132506654793897),(1805,103366643867802),(1806,127005875314838),(1807,12282282143),(1808,127007083389097),(1810,9408717783985095516313),(1812,8781690619464139595927),(1817,860287595661549730),(1818,7527100343922078220436),(1819,1148547113166889161),(1820,941365035351441603),(1821,1058458075370315951),(1823,633893006970622645338836811932),(1827,68727060840484),(1829,1135019818724311220),(1830,1135039063399309484),(1832,237712598388877801937615060996),(1833,1135039063197188164),(1835,8855491096660711178348),(1836,9372081028500267327591),(1837,1035932929870848162),(1838,9372026955621683495024),(1840,8633913994991197044797),(1841,1144052859521237054),(1842,60480321019942),(1843,76776087713450685401202812),(1846,1144046262184001594),(1847,21104029974469940420186047504741089284),(1849,8892402629996791333040),(1850,76775940211555689762717816),(1851,129758144225455),(1852,129205166956671),(1853,138554573144173),(1855,8892344074404938457247),(1858,131399223476272),(1859,3680028592285670980589248279334514784429506594),(1860,8855256909476933795897),(1862,1040445326933655747),(1863,1144050660901961848),(1864,131957099831356),(1865,633898146602654643219580125360),(1866,9150422829055064604764),(1867,128658296160306),(1868,10201006085),(1869,9298212981914779746415),(1870,68726657818665),(1872,8855274923875711713372),(1876,9371765743541136859193),(1878,76776087785508279439130748),(1881,140203504656559),(1882,1080963974650716214),(1884,130306356609221),(1885,8707723493685574607012),(1887,819750801170038951),(1888,1148544911861473449),(1889,9297996782744386895935),(1890,103915929796773),(1893,8892393620048757522607),(1895,132506923262127),(1896,1040440377319129251),(1897,990912328102264981),(1898,8781713157804248031390),(1899,579387977797812130688010534940),(1900,1040445327000658083),(1901,1080966177365155952),(1902,1080990366889853055),(1904,1040435979876753583),(1905,138554572963932),(1907,1085498367852109997),(1908,1058450378587398298),(1909,9372081028500267327595),(1910,6863008549516570624054),(1911,544964694386090003),(1913,1139543212715376827),(1914,127558852419759),(1915,15503843494)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456873 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cac44c834b19dd 0x34e44a80391122 0xdac2a98ae7115d 0x1d1445d88c30636) (w 0xdbc008872700b2 0x2294069872b0c7e 0x1fc305803900aa 0x27d2008c03d1166)) (q (w 0xe6320845f0ab2 0x16622f85510931 0xec01b834d0469 0xde0f08011117e) (w 0xd3c44e84091121 0xee00888bf068a 0x1c4508849015d 0xdc44a803b00ff))) (q (q (w 0x29c457803d1166 0x22a201dc49f1186 0xec053c8990e62 0xf403f88b28077) (w 0x229203fc49f1186 0x1fc44a403b8076 0x386444e40af806e 0x22cc00888bf068a)) (q (w 0x22ec01b8895007a 0x226201bc0af0076 0x22a401b803b8e62 0x1fe03f80a6806f) (w 0x22544548cef0075 0x141444e403b80fe 0x22641a68345112a 0x4445f803d1166)))) (q (q (q (w 0x1cc401d833f006e 0x6fc41440119152 0x1cc40628928806f 0x149c34383328077) (w 0x541db8dd0807b 0x171443085c10a42 0xb0a03fc1bf06d2 0xf46cc40a78b6a)) (q (w 0xb0a01ec563037e 0x1042057c4170542 0x1cc44ab40d380be 0xee01d834701d3) (w 0xf641c482bf0819 0xe0c0b080bc820b 0x2d8442d40bd86fa 0x13fa085c011008a))) (q (q (w 0xafc14a411f874e 0x6c06d8dee8277 0x103c0d982f102b2 0x29241ee811f09d2) (w 0x1de42e68369074e 0x5861d38ac4823f 0x67c0b1cb3b12d5 0xda40b087350b9a)) (q (w 0x1cd43c6873101d2 0x58655985cd0e5e 0x1f5c1c4827501cd 0x115c22d801507b2) (w 0x4ac24a4173874e 0x9d40bd8def01ce 0x1f5c1c4826b04f2 0xe9c062836907b2))))) (q (q (q (q (w 0x5ce0d981731566 0x4ac24b8a191da5 0x2fdc24b417b8ab2 0x151c0938aa117e2) (w 0x1e40bd832103d2 0x1cc41b483b70b6e 0x151a0bdc1b90ab2 0x148c24c81eb824e)) (q (w 0x2dd40b9855902f6 0x2d459d8b3282f7 0x3a406285cd03db 0x112c39a8b7502e6) (w 0x1cd40b0817b08be 0x137476941738e5e 0x7b4225849109a6 0x1cd45ba85cd0ab2))) (q (q (w 0x13742c0417b8a46 0x84603a8aa109a6 0x844248844b03d9 0x3141b4817b0262) (w 0x2dd42e6855901d2 0x5ee25d85230e6a 0x5ec1d381051565 0x2fc4098410586d2)) (q (w 0x4140b0417b81b6 0x2cec4cd410582e6 0x266a115cdcb0423 0x10341e185cd0ec6) (w 0x54398816105d6 0x4141db85cf0b96 0x34a082c36902e6 0x34e39a819f0f1a)))) (q (q (q (w 0x586208870f0819 0x1932069c0d30f4a 0x1d9c1718ded0c6a 0xf94208840d02c2) (w 0xda439a80d304a2 0x34e3978731018a 0x3aec1f287050f19 0xb8c0f4840d082e)) (q (w 0x3fc06f801500f2 0x121c0bd8135026e 0x1cd4069845708b6 0x34e397855906d2) (w 0x9bc135822705a5 0x112c22d81ed002a 0x151a0b9c7010c72 0x372a090c3210242))) (q (q (w 0xa5c33482110712 0x5cc2ec84f90242 0xda438284010e02 0x6cc2ac80e9018a) (w 0xbc431c8731020a 0x48415286f082e7 0x5cc2ec855908b6 0x6cc082836905e2)) (q (w 0x48414e840e82e7 0x17643b1845b0786 0x1cd40b9819f0f1a 0x414397855906d2) (w 0xbfc45a41738366 0x7dc21889d7065e 0xb4c5f8849313c6 0x7a407581270192)))))) (q (q (q (q (q (w 0x4842a38297054a 0xb8c1b481b90ab2 0x1de43b3852d1646 0x94417183e5081e) (w 0x3141b487350baa 0x1e40b981b900f2 0x3a401d80d30372 0x2c40f740d3820a)) (q (w 0xc842a284910163 0x14b403c80df0262 0x1044206877905c6 0x156439880c506d2) (w 0x5ce12883e50baa 0x15642a38127002d 0xc840f480ca824f 0x7a4095808883d3))) (q (q (w 0x115c2a283ef02b6 0x103c3bc852d024e 0x5cc0dc807905c6 0x175412885d707ca) (w 0x2262ac873106d2 0x103406f84f70f19 0x6cc0d181310822 0x116c1b485d90a8a)) (q (w 0x22439785590e6a 0x1daa0b9c10501a6 0xa5c064840d071e 0xc840828073053a) (w 0x124419080b106d2 0x17645ff84f30246 0x1564062836901fe 0x41406980890e62)))) (q (q (q (w 0x5cc2ac854702e6 0x17640f58bfe8163 0x2240b980b10366 0x226082855901a6) (w 0x140477b866d0455 0x6c1c785d909f2 0x6cc07f81308163 0x1c7c56c892881a7)) (q (w 0x28dc20582d282e7 0x26440b98e970dce 0x4c454a85470896 0x24da098c3e50ab2) (w 0x264411c893314b6 0x5c206804705aa 0x1cd42ac864d024e 0x5c6fe8634802f))) (q (q (w 0x2d417f81310a8a 0xe3c12883e50916 0xda4069801b0162 0x1cc4074803b018a) (w 0x1d4082872f0ab2 0x7440e7831f0112 0x1dc06281ef03ae 0x38e424940178112)) (q (w 0x3b4432640b18876 0x34e28c8523002a 0x1e343b38bed04a1 0x398a093c2c30c9a) (w 0x75433282c904a2 0x5841e182291c1e 0x137c26981270c72 0x240406984930862))))) (q (q (q (q (w 0x3fc09180b102f6 0x31439a81210a8e 0x1dc398872f0ab2 0xda400b83210112) (w 0x19b426a8ed48163 0xbfc0b98e9704ee 0x1f5c5f780b51322 0x34e03a801b002a)) (q (w 0x34c0d980ff0269 0x175c06941218896 0x1dc39a82c30f1a 0x17643bc88bc81a7) (w 0x175c0f64123802a 0x4ac0698123064e 0x115c22d80db0242 0xc84058844b08be))) (q (q (w 0x3141b48089002e 0x1cbc398855901d2 0x1d3c4cc4017820a 0x41400b8393047a) (w 0x266a00bc7310e5e 0x5c39885c31dba 0xda4053807e8113 0x1cbc0df8731018a)) (q (w 0x1dec3988b9080ff 0xf404483a700fe 0x5c2dc801706d2 0x2fb471982c0807b) (w 0x117c3af86a50c6a 0xda40628017037e 0x170400a899b007a 0x5e00b85c50e62)))) (q (q (q (w 0x117c4cd88e112d5 0x3a401d8017074e 0x88a00bc03d0e62 0x1d2a01dc74b0cfe) (w 0x2c44499403d81e2 0x144ee407f925e 0x1400883288113 0x2c6002880e814f)) (q (w 0x1ea2069c00513d5 0x1403440e9800a 0x3c600287ac80d3 0x22a082c0050f35) (w 0x1eaa045c011000a 0x1e72090c011000a 0x28f2091c011000a 0x2d0a093c0050022))) (q (q (w 0x2762095c011000a 0x1e3a098c011000a 0x443cb41618022 0x746008880a82e7) (w 0x335a006c0110019 0x445fd41e98022 0x7b600888cc83d7 0x7be00880051959)) (q (w 0x306a108c005197d 0x1e52111c0050022 0x1446a42278022 0x8d60088c148457) (w 0x8f600880051811 0x90e00880051585 0x347a131c0051b89 0x1eda135c0050022))))))) (q (q (q (q (q (q (w 0x34ea137c011000a 0x1460c42918022 0x4455442958022 0xa6600288ec852f) (w 0x39ba14ec0051ad5 0x13214fc0050022 0x14628404d800a 0xafe0028ba4856b)) (q (w 0xeba160c0050b41 0x446d542c3800a 0x142d942c5800a 0xa8e00282a285a3) (w 0x2d9a12dc00504b5 0x1ff2169c0050022 0x10d216ec011000a 0x7ca171c0050022))) (q (q (w 0x3942008c011000a 0x1460541f3800a 0xc3e09380b0800b 0xdc40df85d1015d) (w 0x36e44b143178f12 0x3a218dcc07126a 0x15dc2b982350b12 0x25e04b89c2863f)) (q (w 0xb0a194cb8f137d 0xd144af433b8cee 0x8421a9c9c31292 0xdce147836f82de) (w 0x26ca04bc36b012d 0x2c4c00a436b8a92 0x3a21beca3f0efe 0x1b84336437f8f7e)))) (q (q (q (w 0xe3e0838d828703 0x4aa1d7c1a3160d 0x19221e0cc4f1436 0x323c3cc86390dae) (w 0xf1e5198bc0878b 0xf2e0958a250411 0x368c27c84fd0489 0xafa122cd3307ba)) (q (w 0x1ca44c643ef978e 0x109635a81308817 0x1d2a216c591061d 0x4fc70d443586de) (w 0x4fe1af8a6f07ae 0x147c292848f0029 0xd04188444f9ce6 0x2c0a22bc1e105ee))) (q (q (w 0x4440e445b94e2 0x2f0c5778c690df6 0x8d439240118d4e 0x147424c447781d2) (w 0x5c4065445d88ba 0xd3457c412f825e 0x120e5f0801482e3 0xbf430c800d10dd)) (q (w 0x922006c72105f6 0x2e6a243c45f0b9e 0xf9c629446188c2 0x122e33f89ae87cf) (w 0x3afa247c1750191 0x10e430c4491858e 0x125613780b08927 0x88a24bc14f0715))))) (q (q (q (q (w 0x1404533449f873a 0x285c1af81bb14de 0x15c40c682dc8987 0x134e3b180451506) (w 0x2c921f8c3f104a1 0xeac0648391058e 0x4fc19b83350752 0x89226ec35f07ae)) (q (w 0xeac0648ee90c0a 0xf5c09f8337066a 0x137c529413f86be 0x17145108429002a) (w 0x159c23f80530b82 0x2fc2214c6430a4e 0x8a416481d5003a 0x279c20a8ec502fa))) (q (q (w 0x760df810105d6 0x3f60da80fd0269 0x4d40d0801d0809 0x29c41b88c4b037e) (w 0x163c221401d8aca 0x6d641c892e82fb 0x75620687090821 0x2df2114c2f30ba1)) (q (w 0x1cb441842c98d36 0x206c2a543718eba 0x110e1aa85250a3e 0x1fb223fc36d0f75) (w 0x143c67044e18116 0x13d617b8c3e89d3 0x13de640826b1285 0x18e457582530c45)))) (q (q (q (w 0x1e2c17a44f988be 0xd641d383d70822 0xa411c42f5837e 0x154427c4025804a) (w 0x7a4264826286b3 0x2d842ef874b0e9e 0x2f0c251801083d3 0x13e639489568023)) (q (w 0xf2a27fc4330c29 0x4f62fd8a75027a 0x52085cb470215 0x2a6c16e450184f2) (w 0x1b3438b42dd968e 0x146624783888a0b 0x148637d8cb9057d 0x34f415f8add0531))) (q (q (w 0x148c57282988a47 0xe7c1d088690af2 0x17ec30b85fb133a 0x1cc4472899c8a47) (w 0x992291c5231286 0x2ab447c865b038e 0x1ab426580b10fbe 0x2ac46aa8b8d0bfa)) (q (w 0xc0419541c78cfe 0xbcc4f34301965e 0x14ee003896c8a5b 0xd144ac833f1b0a) (w 0x102c4d2834f1222 0x185c185874c8a7f 0x14fe29f89428a8b 0xa022a6ca8305a5)))))) (q (q (q (q (q (w 0x1cc44c645538322 0x84229fc53f0ab3 0x16c22adc28f1b1a 0xa2c5f94563837a) (w 0xdcc6aa4565851e 0x21a44d0815715ae 0x26a21b9c5fd15ba 0xf0c3b185678b86)) (q (w 0x166e396898c8ae3 0x13422d0c3d910e5 0x21a41b744d189b6 0x51449545ab8bb6) (w 0x5143be45b39092 0x256453c808b0fda 0x267c2d584c70b66 0x1d7c35786b50d6e))) (q (q (w 0x15644a1874d0e96 0x12a461e80208b57 0x9e4139807d002a 0x25b433f85aa8043) (w 0x33f42ac886909ee 0x15644a185c31352 0x13de2cd89a680fb 0x1c44094407d80fa)) (q (w 0x14943c58b5f078e 0xbcc650892a8253 0x25b429286990e32 0x250c1c983ad1466) (w 0x1e2c20589a50ab2 0x24aa2d5c07d1346 0x17f420982f31a7a 0x1a3c52f89a1037a)))) (q (q (q (w 0x250c164875b0cde 0x268c3c585710ab2 0x104a164c5ab00fa 0xb2409485ed0e16) (w 0x1f44d1878b0b56 0x2ea410841298ae2 0x373425f81e118d6 0x24ac3a78ccd12da)) (q (w 0x176c434871905e6 0x102c4d285591286 0x4a44d3853f0f16 0xb261c9807d1346) (w 0x19bc094874d134d 0x14ea164c3930592 0x250c16485251b9a 0x269c03e89a30ab2))) (q (q (w 0x158c73942c98252 0x158e3c582eb05ca 0x311403c84a917cd 0x6f40db85b1002a) (w 0x1f44d185270f16 0x16ce01086648b57 0x267c10089591c36 0x2e9c38983890c72)) (q (w 0x19bc21a8cdc8403 0x104c16a82330402 0x51463585630b56 0x1c74e896d1342) (w 0x149c58b892b03c2 0x15644a185db10d2 0x269c29f878b0ae2 0xb2403e89a30252))))) (q (q (q (q (w 0x24ac0a2836e8403 0x1d2c0de841305e6 0x21a433785b10e9a 0xb24635878b0bb6) (w 0x1f44d18129134e 0x1f62ac89430ae2 0x2e9c33280210715 0x25b4164807d0712)) (q (w 0x4a44d38571000e 0x268203ec5591286 0x8044bf807d06e6 0x1f609489a70bb6) (w 0x222094c2f71a99 0x2266108d5101da 0x158203eca5100f9 0x1f42b3420186ba))) (q (q (w 0xb26247839080fb 0xa447234373888e 0x31ac0f080b11dde 0xce619c89a0886b) (w 0x1d320bac1750035 0x123e33f8dff0a46 0x148e4d0826f0ebd 0x158e667827904a1)) (q (w 0x159e3bc8b7304a1 0x37c2247c07d091d 0x159c4d143cf879e 0x2d5c4954571891e) (w 0x474238804914ea 0x179428a8d871222 0x1d8c4ac83c3031e 0x34c53c8d89102a)))) (q (q (q (w 0x2a0c6d38c6b05a6 0x123c2b889a917b6 0x15644a1899d10d2 0x250c29d807d0a7e) (w 0x28dc08b448f8ab2 0x123c27b41178ee2 0x16843d88660891f 0x9e447444f78786)) (q (w 0x2e9c1c58389029e 0x198440d8b828a2b 0x215c05e453b8432 0x7ac00285e48ae3) (w 0x148435581c6800b 0x268419c8e9d0dde 0x268c33f85bd14d6 0x2674434896d08de))) (q (q (w 0x166c4d385591286 0x1bac1f282ab00fa 0x1c247899f04a2 0x166c4d385591286) (w 0x3a7421a86c6838f 0x21246c3892b1222 0x20cc0988a7912b2 0x2f6c4b680f101a6)) (q (w 0xaf40038c6b1b4e 0x267443487630ebe 0x269c4d285591286 0x267c205807d0b36) (w 0x176427281eb891e 0xaf603e81c71352 0x20dc54b8dcd0a29 0x148c4d182f30c76)))))))) (q (q (q (q (q (q (q (w 0x7ac05886a50d6a 0x369c6358bdb0ebe 0x123c4cf899d10d2 0xaf40d181850136) (w 0x269c03e800712da 0xce62ac89430b36 0x24ac19c85d71351 0x31bc28a4339857a)) (q (w 0x8cc44381f70726 0x1fb43ff82df07a6 0x7ac07886a50d6a 0xac46358bdb0ebe) (w 0x71c4d48da70ec6 0xce474e81e11342 0x2694434800712da 0x267c2ac8943133a))) (q (q (w 0x166c4d3853f091e 0x61404d840b00fa 0x1d7a03ec2bd0346 0x16543af40a7814e) (w 0x7ae17e8172838f 0xa8a15ec0d31bb9 0x5c4188833982d6 0x2742205c1e11a7a)) (q (w 0x4fc26e448f9986 0x15ec2618b910f0e 0xd2c598413f8482 0xd94305890f12fa) (w 0x4fc1af81bb03ee 0x1cac58289290dea 0x70209fc7290482 0x39e468d41938326)))) (q (q (q (w 0x74c1648b5286bf 0xc6018862a8593 0xd962488e330719 0x4fc2d08e330cc1) (w 0x2992261c7290482 0x145636684dd972e 0x218a291c6df142d 0x18b439b873d0c6e)) (q (w 0x130c0e482790922 0xd0437a83110726 0x250417b82411252 0x263c4c885150e56) (w 0x15ec03e8727104e 0x39e409f84f90e52 0x1ca44c885231986 0x1244623866c8393))) (q (q (w 0x73402282688987 0x14cc05887df02c2 0xe7c1c387251b4e 0xc0c66184570742) (w 0x1bd417b80a1132a 0x27c39585fb1282 0x263c12089290392 0xddc393882710ca)) (q (w 0x1f4329813f09f2 0x202204fc7290af6 0x744be890f0092 0x13e439584291282) (w 0x1e14494813f0c3a 0x170c66187290882 0x130c316401d813e 0x1e1431b881f0c56))))) (q (q (q (q (w 0xc5c68c40a18d9a 0x7dc582834103c2 0x18f431a82a112fa 0x4b462389f10d46) (w 0x199c336821b09aa 0x264405084f90e4e 0x24a409f857b003a 0x2932096c09f0e52)) (q (w 0x9320e4c4a90b8a 0x393439d85f9032e 0x16c26881c90cca 0x9e424880310c5a) (w 0x1c9c096827b04e6 0x27c00e89910142 0xc609f87290af6 0x1d341c985a119f1))) (q (q (w 0x2844ca867f0276 0x1b84526813f0af6 0x744c880310dc6 0x16e394809f18c6) (w 0x19fc3a683930335 0x4fc2bd80a1132a 0x293404f8c630e52 0xc437086e300b6)) (q (w 0x1e24394801d1322 0x763948241013e 0x209c00e8e9d1325 0x24a439589410e4e) (w 0x15ca00ec7290482 0x1f2018c31f0b0a 0xa54018405b8b9a 0x2860038826813f)))) (q (q (q (w 0x712096c1950eb5 0x284582413f845e 0x7600e84850e4e 0x28613c83e905d1) (w 0x32a0cac1231069 0x16cc333419781b2 0xe240ba83908337 0x9fc03980c882eb)) (q (w 0x1ce0ee851903ba 0x19644988d3d1291 0xb2c1b940c996d6 0xfb42e68d8f19ce) (w 0xe220e2c099013a 0xcf40e282c70806 0x8920e4c3ed066e 0x7241f6833d0cbe))) (q (q (w 0xe440ce81748393 0xcf42e681c903a6 0x29946a0417587da 0x171c22c8e571b76) (w 0x86473d85cd00fa 0x5d41f6833d0442 0x7120bac1751a86 0x27fa0e2c2510ef2)) (q (w 0x395c064874b0b0e 0x2dac571845916aa 0x39ec03e83f30b86 0xb1c13a8261038a) (w 0x5d41f6809d06e6 0x173422c40c98b9a 0x1d2c2c38dba8393 0x173403e8ae30b8e)))))) (q (q (q (q (q (w 0x71473d8ae31cae 0x5d406480730592 0x74e0e485cd07da 0x74c21e8aa316a9) (w 0x32403982c90392 0xfb42e681c51cf6 0x1da45e2407382ea 0x5042b940c984a2)) (q (w 0x32657e80c882eb 0x7164a785871289 0xfa0e4c1091429 0x15201fc83d07be) (w 0x193a0e9c25906da 0x7432841dd803a 0x88600e864a8433 0x246a117c01d1375))) (q (q (w 0x744a64259803a 0x9d600e899684e7 0x273a164c01d130d 0x7439942e9803a) (w 0xc5e00e878c8607 0x258a18fc01d1391 0x744e14341803a 0xfa600e887c86e7)) (q (w 0x11e21f6c01d1269 0x7473a43f3803a 0x10a600e8e948807 0x2a12220c01d1d1d) (w 0x7463a4457803a 0x6ae00e81aa88b3 0x9120cfc01d033d 0x7418d4245803a)))) (q (q (q (w 0x7600e83528637 0xcd41aa835b0315 0x65e5f88196866b 0xe421a9cbf113dd) (w 0x7ba1c8c27900be 0x163c67e80451b12 0x11e65858a8f0b22 0xfb2017c77f005d)) (q (w 0x3aa424743f987f2 0x130e37686da890b 0xb22268c9fb04e9 0x2e2c36d44f9957a) (w 0x6c62b381b08a2b 0x8228cca8707d1 0xd643c9402184f6 0xd661b38e3484f7))) (q (q (w 0x3ba1b3c6d70cf5 0xd545eb40ef8f06 0x14fe3bc80a88a47 0x80222ec63908b9) (w 0xf7c59642019036 0xb0601482c087bf 0x225a099c6410265 0xd4454e45598f06)) (q (w 0x40e0c081028af7 0x14aa0c0c8a305d1 0x121c616452b80ea 0x127e1cd849e890f) (w 0xb8a14fcda7053d 0xd1409442e39afe 0x600082d08253 0x96a012c0250099))))) (q (q (q (q (w 0x136412e404d80c2 0x7c23284bc80c3 0x96e257807c803f 0x1f212ec4b700f9) (w 0x12d403e42d18b96 0x12d62cc807c895f 0x1f225bc59d00f9 0x16ec03e44bd8b72)) (q (w 0x16662df807c89b3 0x1f22cdc5cf00f9 0x54c03e459d8b4a 0x5360a6807c82a7) (w 0x1f20a4c14900f9 0x168c03e45a58b4e 0x167e2cf807c8b47 0x1f2258c4b100f9))) (q (q (w 0x54403e40e781ce 0x1f62c0807c82a3 0x12e20adc56902b5 0x15a40ac44b98ad2) (w 0x6e2b4801a82b3 0x15ba0cdc1130335 0xbec00045698e46 0x136031804c8003)) (q (w 0x18ba040c08105c1 0x7ea046c08d059a 0x1c48e41fb843e 0xb86182834f0a2a) (w 0x160619f8d3f17a5 0x16c64d8b9f129d 0xf9417385808b4f 0xc6a1f2c31b0ef6)))) (q (q (q (w 0x252a2d5cbd31726 0x159c2e189450b4e 0x16ce4eb84608b4f 0x16d630186bb1455) (w 0x2472054c76f0151 0x2ecc4ca41818302 0x16e611a80e88b6f 0x56a063c0c700f9)) (q (w 0x206c71f415b833a 0x115e03d84568b77 0x1ae22dec34b04b1 0xb4400a45bf8f02) (w 0x1b5c29445c98b36 0xeb42df8d9d0eb6 0x54c1c545298f02 0x9be13787608b97))) (q (q (w 0x5660ac801b01b5 0x11122cec59d00f1 0x6ec562840f16a6 0x1672222c3d70712) (w 0x74c04a459d8b4a 0xd0c12c41d385e6 0xbac16587188687 0x16960db877e8597)) (q (w 0x33c2232c465085d 0xcda2e6c0150efe 0x25e22e7cee11482 0x2ca2039c96500e6) (w 0xd341fc45d585c2 0x53403e434d860a 0x17cc1d780928baf 0xebe5e9831b0b56))))))) (q (q (q (q (q (q (w 0x17663c18b7d0bf1 0x25721f2c3e50b8d 0xf942428eb50072 0xd045e983af0636) (w 0xd045458e88875f 0x256c02d89650b0e 0xebe268872d075e 0x420adc15b0195)) (q (w 0x2d146ff81db03c6 0x17a639689568b8f 0x23c40e7886b1b9d 0x1de41f38a9904be) (w 0xebc17986470126 0x2f4c18d8051067e 0x6cc3bf43af8682 0x105c02e8e5b07cf))) (q (q (w 0x73c37b8ce5151a 0x144179864704be 0x261407145eb8126 0x191c179809d0a3a) (w 0x17ce00389528bdb 0x4cc72d89650712 0x97c0e782ef0a3a 0x24c02882f30c8e)) (q (w 0x1b5c09942ef8bd6 0x191c17982cf01c6 0x21ac177451d8126 0x24ec5a48d2d1086) (w 0x144179825f039e 0x147419f86470126 0x73e18d834117a6 0x2f4c18d803907f5)))) (q (q (q (w 0x73e0e783af0682 0x1342177c23112c9 0x3a2417783af8e5a 0xe1436986688bd7) (w 0x373412d807d02a6 0x254c2c185870cde 0x74003874f0e9a 0x25941c9893b15ae)) (q (w 0x1ed42d085f2870b 0xe144ad843f0f16 0xbcc1a0893b12ca 0xd042f583af0636) (w 0xe4c17745eb8726 0xb9c02f85808be7 0x17642e2851b002a 0x2f4c0df831b0aaa))) (q (q (w 0x170c24287830682 0xef62f98a33077a 0x11f423d842108a9 0x4ac3cf8a1b0096) (w 0x357c6b08d15024e 0x2aec4a98607090a 0x256c28882ef075a 0x1bdc110861d077a)) (q (w 0x24ec1a7831b045a 0xe4c0e784f90682 0xebc1c2404b8bd6 0xf9402f84848443) (w 0x2584110895b087e 0x12e1a0893b0096 0xc6c179805f0819 0x1782110c33f0096))))) (q (q (q (q (w 0x256c2c18221034a 0x12c18d82f313ce 0xe161a08bd3067e 0xe241dec2790b91) (w 0x18ec4ae8b3d003a 0x2d442f285030e2e 0x216463580d30f9e 0x254c1a78bdb1b4e)) (q (w 0xe144c08965000e 0xbcc4f3895b1276 0x2f4c19f804b0636 0xc2c6aa43e58682) (w 0x19bc2d8874d003a 0x17c1f2443f9276 0xe144c08965087e 0xcfc025831b05e6))) (q (q (w 0x42a1f2c34117a6 0x29441f2410b8b0e 0x26044b2810b0372 0xbcc4f3895b070a) (w 0x2f4c19f804b0636 0x8841a0893b069e 0x8842b389668443 0xbbc1cc89528443)) (q (w 0x6fc3bd841107ba 0xcfc3a38b9f12b6 0x3a240258bd31276 0xe1602d83410442) (w 0xe141ccc5e912c9 0x1a0435b8004870b 0xb5437f86fd0d06 0x6940b48189081a)))) (q (q (q (w 0xf0c2888b0b151e 0x216419f895b0ec6 0x73c27c893b069e 0x3a241c284850096) (w 0x1212002c3410442 0xa420b4c3850ec6 0x6340c7871f0186 0xe8411586170162)) (q (w 0x114186830b060e 0x216437f850d05de 0x259463589650cfe 0x1044206878305aa) (w 0x140df81690786 0x8847448385090a 0x24ec5e9833f0096 0x160e784f90682))) (q (q (w 0x1992025c55504a5 0x373436d40c3895e 0x5a61e183c9081a 0x1b20c4c3bf08fd) (w 0x253c18b86ff05aa 0x1742036c5110bb6 0x1d320e7c2ed054e 0x16442c782bf0516)) (q (w 0x2b9c37f86b71516 0x79430d42218a22 0x2b7421b87e90c02 0x79614582bf0102) (w 0x2154115cb3b0539 0xbbe263816f12a2 0x14f406e83270905 0x19b4506855f04f2)))))) (q (q (q (q (q (w 0x24f426a84df09a2 0xbbc1418cff00f2 0x8844a2869d0436 0x160c352822d10aa) (w 0x253c3a683930e96 0xd142d389511d12 0x1bfc337831b000a 0x1d2c3a6816f03ca)) (q (w 0x253c42a866f045a 0xd142d389510d6e 0x13e4744831b000a 0xd142d389510ebe) (w 0x136c03c42ef800a 0x2df43c185d90a56 0xbbe1d782ee860f 0x60c06c825d00f9))) (q (q (w 0x176206cc14d09e2 0x1e0c0e786a109b6 0xbbc01c83b4839f 0x1418d83450b4e) (w 0xc6c01c844085df 0x1a72186c2ef0617 0xba20e7c1bf039e 0xc9e02d831f173e)) (q (w 0xbbc18685c31996 0x91408b822e870b 0xbbc18683850ee2 0x45c03d869c822f) (w 0x3acc128411785de 0xc365cf831e848b 0x332a193c72d064d 0xbbc26883270b86)))) (q (q (q (w 0xe1635b82da864f 0x1b6a183c697060d 0x10342d083bf800e 0x15fa1f2c2ed054e) (w 0x14f406e827784ee 0x135426f801508ca 0xf9472686a30b8a 0xba422082750b82)) (q (w 0x6fc2aa81cf060e 0x9de13b8014839f 0x264047c08f0b91 0x23e04e808e8133) (w 0x1c36d85a114d5 0x26404780150dc6 0x9cc174869d0882 0xebc18f8ccb0a22))) (q (q (w 0x9cc18d833f039e 0xc9c08b82ef0592 0x2f4c1a18272811f 0xa9412f4099800a) (w 0x14602886471692 0xbcc52f87810311 0x6e40b48762822f 0x11642a2407580ea)) (q (w 0x121403a85b102d3 0xbcc08b82e90cde 0x264047800504e6 0x23c2b3833f0636) (w 0xa3c16040758132 0x62630a861b0c02 0x73e0dc8acd03a9 0x3a400487af03fd))))) (q (q (q (q (w 0x746aa828f0582 0x62421981cf0b62 0x1d346d385910726 0x434116810b0e96) (w 0xbcc02884f90cde 0x45c4a78855067e 0x169c4a88099011e 0x1d418d8005068a)) (q (w 0x251439f89e68013 0x1d41a2894f0012 0x19bc04782f3022e 0x264002831b067e) (w 0x1e0c25b875a8013 0x169c3af895080a3 0x88203ac005068a 0x23e42a894f0cfe))) (q (q (w 0x253a0c4c9450e5a 0xd14744872d0462 0x16aa0e7c4d1000a 0x141a281cf159a) (w 0x2b5c332801c839f 0x1a942df84ed129e 0x26400480750072 0x75600283450636)) (q (w 0x13e40ea81891d11 0x254404c822d0072 0xc6c00283450b4e 0x10b20c4c1cf09a2) (w 0x1d343a78a790d16 0x1b0c396894f0222 0x25140c489470d8a 0x25442688075039e)))) (q (q (q (w 0x141a288550b4e 0x3b9c12d807880eb 0x5741ce893d0cca 0x62642a868b0162) (w 0x28442c8828f03dd 0xc943b041cf8e96 0x62435289f283ab 0x2a0c53c8127039e)) (q (w 0x253c08581111a9e 0x2154004810d0e5a 0x26417989e7128a 0x254403a8393067e) (w 0xc6c00283450b4e 0x754732418989a2 0x251c0c4801d1bb6 0x141a285a712a2))) (q (q (w 0x3a2464a8bbc8313 0x169c4a889470312 0x25420c4c005068a 0x141a285a71676) (w 0x4cc04d85ec839f 0x62401c80988137 0x17042d040398636 0x103417383328267)) (q (w 0x26419f81bf0266 0x24f403a83930636 0x4ce0028345039e 0x1bfc0d287490bcd) (w 0x3a2418b85110822 0xe4c19f82d505e6 0x169c1d7894f00ea 0xd1409989450636))))))))) (q (q (q (q (q (q (q (q (w 0x75601c84f9000a 0x18ec38b85030bc9 0x2a9418b81a50efe 0xcfc0ea840f081a) (w 0x1d41c980090132 0xc6c2d383af0312 0x141a28133128a 0x75631d87b280eb)) (q (w 0xffc0ea808f1d11 0xebc004822d0802 0x251418d85a712a2 0x62401c84f90266) (w 0x73c49e80750b42 0x30a047c005068a 0x42c5f580c38dc2 0x43419f8e8900da))) (q (q (w 0x253c0c480090132 0x25142d38951075e 0x168401c84f90266 0xd140e7893d00ea) (w 0x18aa01cc08f000a 0xe431d806d8efe 0x1d41ed85a108ce 0x73c49e81890636)) (q (w 0x7b201cc005068a 0x342453c875f0d6a 0xba45ed831f021a 0x10943af40759996) (w 0x1092047cd0914f2 0x23c18f41338d6e 0x62467e80d28313 0xfa45ed85e30b1e)))) (q (q (q (w 0xb24665851105d2 0x373424b4189863e 0x97412d85a1002a 0x4c0898665095e) (w 0x26403a8188839f 0x121401c800504e6 0x6263af848480eb 0xefc0eac0130665)) (q (w 0x25c357822f03ff 0x2424280750312 0xe4174831f04e6 0xba41df827280eb) (w 0x9ca118c0390313 0xba418f867f02d2 0x32414241698072 0x332c2c38ae70d4a))) (q (q (w 0x16c17482c9063e 0x8c433f81690b86 0x1d401c82e9063e 0x9da03ac03900f6) (w 0x96c63c807d033a 0xc2c04c40c98186 0x1d601c875d00ea 0xebc174830d1995)) (q (w 0xe403a848f00b6 0x944173889a82d3 0xcfc0b481bf0ef6 0x1d424780990636) (w 0xe241df40758072 0x396c3c082e91a5a 0x38c3598b39041e 0x191c28e809300ba))))) (q (q (q (q (w 0x9cc00480990136 0xc6c03a82f30072 0x9cc301854480bb 0xe41178457003a) (w 0x741d782e8803b 0x1ec174401d8072 0x2ec42e2877e8127 0xebc725409b8c76)) (q (w 0x1741798e93082e 0x1d400e809b0c76 0x38e19f831b0012 0x9cc3c0800705d1) (w 0x1ae41f380e282d3 0x7401c86db02d2 0xc6c04c800900ea 0x288c073838a81c7))) (q (q (w 0x101c20084f30956 0x1dfc35c8717152e 0x26c31d82f30366 0x34b410b809482d3) (w 0x16842558015081a 0x120204ac63b05e6 0xaa42d080951696 0x38c0b4863b152e)) (q (w 0x2640048075003a 0x172204ac33f0636 0x25436c816994ca 0x332c071852905d2) (w 0xc6c22b801d0136 0x17403a80390012 0x20dc60f8504803b 0x18ec04d809598ba)))) (q (q (q (w 0x78c30b409b85e6 0x11418740e38d16 0x369c541824714f2 0x67617483e9065a) (w 0x2cc12e89d7085d 0x2c04225844d02c2 0x974332420f94ee 0x4c463580d28463)) (q (w 0x369c5ed83cf14f2 0xfa40028ccb1506 0x1ec174848504e6 0x17400e809b045e) (w 0xe418d800900ea 0x14946e683be800b 0x142968b871ce6 0xcfc00e807b05d2))) (q (q (w 0xe413980090132 0x159c18d807505e6 0x2fa4073400580ea 0x103a004c14d0462) (w 0x39a00ec7070e0a 0x191c02a40399d1a 0x129202ec25504ae 0x1d632d86590d7e)) (q (w 0x2c7204cc1051049 0x14a04dcc2b02be 0x282c5f6849906a6 0x1b6431c8527152e) (w 0x28aa073c45f0aa2 0x9b20afc5fb0d62 0x14f2118c1bf0abe 0x2b841f94247941e)))))) (q (q (q (q (q (w 0x1c8c2ba425583ee 0x97e76c838084af 0x2600481530da5 0x1992136c25b00fa) (w 0x2745114277895a 0xa9615e85e4850b 0x288c08380531591 0x32140848aed157e)) (q (w 0x3512154c79908be 0x76c00842bd8b12 0x1f8c14480e88023 0xa2617c8235052a) (w 0x4620f5c2fb03d5 0x1b1a076c0cf01da 0x7846394195832a 0xb060f58310852b))) (q (q (w 0x82216ac4d90029 0x96c27141cb8396 0x117c678833285df 0xc1e371833285f7) (w 0x17f44c942fb85f6 0x5343eb82d48617 0xb562cc8a5f0eb2 0x229a12bc4a304ad)) (q (w 0x2152186cad511f2 0x374c42a430f8a32 0x9e01580270052 0x185a014ccab0ebd) (w 0xae2fe867903be 0xc20efc8310ebd 0x15b42b58d8d0002 0x264c2db85c6864b)))) (q (q (q (w 0x3782193c99510ca 0x7dc41d4343840a 0x4c407984f4868b 0x61c2f043538f86) (w 0x1a520c3c1d106a6 0xf6c3ad838b028e 0x2bdc3ad4147875a 0xd4e337861303a3)) (q (w 0xe062a88641145d 0xebe3968bcf1335 0x2e9c10c801f0165 0x255c1d6824109ee) (w 0x154404280b2803f 0x7c1c48ba70922 0x2d41d6824109ee 0x9c39282271676))) (q (q (w 0x29e4684813105ee 0x146af89571282 0x185a00fc9950e5e 0x76c42083110672) (w 0x49c00f871f046a 0x342417b8a790256 0x357c01389571282 0x265425e872f000a)) (q (w 0x7dc51c875e803f 0x24a437a897d1c02 0x70c3978747015a 0xbec10c82fb0a76) (w 0xebc396801f0a76 0x2584156894a803f 0x1cb400f8028810b 0xa60a38500803f))))) (q (q (q (q (w 0x266a0a3c3df1265 0xa200fc72d003e 0x16846e08d6916fa 0x28d43b140298f06) (w 0xce63a083f8855b 0x121a1d7c3df0665 0x90415643bf8c82 0x9021f3c72d07cb)) (q (w 0xf242b843f38e5a 0x31640488c2105fe 0x49c113840a87ff 0x3bbc53c8d5f011e) (w 0x24a448786f505ee 0x2fe46848e991282 0x1cb44ab83e70e5a 0xf9e396872f132a))) (q (q (w 0x12200caf31261 0x11cc01244078e5e 0x19c11c86ff18ca 0x1fc41d2828b0546) (w 0x5c4093888702d6 0x1d1c17b8a7903c2 0x9c49489411a12 0xddc086872d1abe)) (q (w 0x1cbc2f483e707e6 0xab2012cd0d080e 0x2cba012c0250e5a 0x88c1e683cb0d02) (w 0x2c3c5188a731506 0xde462d410d9a2a 0x2644563810c855b 0xc8c4b5890f1282)))) (q (q (q (w 0x90429d8a7f045a 0x2502086c0250e5a 0x1cb4086890f069e 0x1a943aa819a821b) (w 0x4ec209884b0ebe 0xf5c42581911ad2 0x43454f801f075a 0x1cb4611872d004a)) (q (w 0xde61a78916821b 0x940868d8712d5 0xf0c67d43cb8e5a 0x7c1e5818b0ec6) (w 0x35a200fc10d004a 0x97c125402587ae 0x7a086c06b09f6 0x206c2b0401f8e5e))) (q (q (w 0x3432086c10d0497 0x206c2e7401f803e 0x2c8452e82be84bf 0x144417b8ae70dfe) (w 0x7e00f8c6c8797 0x190422f859b0491 0xaf428884388493 0x8d40b080e91006)) (q (w 0x18242748d6f0a66 0x14cc1928186857b 0x17f417b86091ade 0x19c457481db0dde) (w 0x181c00f41878a12 0x1dc451b8250864b 0xc9c00c8ae687cf 0x169c02d89910b6e))))))) (q (q (q (q (q (q (w 0x170c00f898f07ce 0x34343968325003e 0x7e2ae849a8033 0x1ec192c72f0031) (w 0xf9e0a6842a864f 0xd6c1b08055154d 0xfce2d0841280ab 0x9040b1c16312ad)) (q (w 0x181c17980551336 0x7f202ac3270c76 0x1fd43bf871b1416 0x15422f8a7d1466) (w 0xc9c31d82f30f02 0x17c42a340558e5a 0x12e43d083c71bf2 0x2bc433285250a3e))) (q (q (w 0x7f634785c50da6 0x6de0db83e10829 0x1b4c00a851f15e1 0x1e041ad83df036e) (w 0x12f2203c68f05e6 0x154179840703fa 0x222077c32701de 0x2aec304832b0eca)) (q (w 0x255c4c8890f12d6 0x1d741208993146a 0x3bc25e8a7f000a 0xde44a4408980aa) (w 0x7f61d6844481df 0x159c4cd83af0111 0x27e41e34089864e 0x45c1b685550ab2)))) (q (q (q (w 0x1cb40444379837e 0xeea044c32706f2 0x1d8c35283c304ee 0xd6c0968a330ebe) (w 0x159c179878107ca 0x4b6193868f0112 0x154193856703bd 0xc9c2b3899b025a)) (q (w 0xde61ef85c8825b 0xeec20782771465 0x1d8c35283c3146a 0xbcc3c082410ebe) (w 0x4b41b681170ace 0xc9c2b3899b064e 0xf0c19a8a34822f 0x25ac5c78da103ee))) (q (q (w 0xdc412089931322 0x45c04480550ace 0xc9c2b3899b064e 0x185202ac72f0e5a) (w 0x1362fd804d0a42 0x1461d682d500a1 0x1672044cd1d06e5 0x704779841305e2)) (q (w 0x5340a9835d14be 0xeb41eb884b03fa 0x166c5db41178f02 0x4b61b3863908be) (w 0x2a402a818b0169 0x89470f41c1864e 0x5dc69a81550da6 0x3bcc5d3802104f2))))) (q (q (q (q (w 0xeb41eb884b004a 0xc9c02a868f0382 0x1243f68c2682ab 0x2c644df41fd81e2) (w 0x254213bc1df1272 0x1c1c51f827703be 0x6c0818ef30cde 0x9fc5a98e1f1172)) (q (w 0x210c172841305e2 0x361c08b872d0322 0xeb41eb884b004a 0x15405481550382) (w 0x6e39783270f02 0xbdc37a833b1a79 0x250449489570616 0x1418780550e8e))) (q (q (w 0x8452b40a99326 0x1a3c69a866712d6 0x1d7c1e186a50152 0x6c02a818b0ec6) (w 0x159c4cd80190ace 0x1afc3af40198032 0x2a616885a08037 0x1cb413a872d0031)) (q (w 0x7ac3f540198e5e 0x10cc15782df0586 0x185c7008bf3086e 0x1d1c0f0861912fa) (w 0x2504081c02b0bfa 0xddc02a8339004e 0x160c12b800c822f 0x19bc33b875b0586)))) (q (q (q (w 0xddc3a381e10c2e 0x376a0aac5fd075a 0xb2c19941c184f6 0x5540e086590cde) (w 0x4e43ae8783004e 0x17f401282611096 0x1bdc08b852708d6 0x243c4ab80550672)) (q (w 0x10dc0fe40259326 0x40c30c897d158e 0x250401585fd03c2 0x40e02a8339004e) (w 0x2b1c3048b6d01d1 0x185c4b5867705f2 0xac2fe81e10c32 0x40c23580271282))) (q (q (w 0x9402a83390dee 0x24a44c9890f0032 0xdc22d402580aa 0x4e61ae81178ab2) (w 0x5560df80551276 0xd7417c855906a5 0x186430b895712d6 0x6fc3c1815503c2)) (q (w 0x120aac0190bfa 0x1540aa833f022e 0x45e00c8025037e 0x15408b813912bd) (w 0x45e00c8025037e 0xeb44ab835d0889 0x640128783022e 0x45c09c8922822f)))))) (q (q (q (q (q (w 0x6402a8025037e 0x149c31c8058804b 0x243c61281031322 0x15402986f70032) (w 0x29c46f940599326 0x155425d83151842 0xdfc447410383c2 0x2d9418a8437072e)) (q (w 0x7842fe802b0c32 0x30940818990822f 0x1402a894112d6 0x2aec00c8059037e) (w 0x40e01289930646 0x40c1d682e50665 0x643c18059037e 0x9602a8929004a))) (q (q (w 0x9601285671335 0x250437a82f910ed 0x12dc3c180550bfa 0x264c00c8051016a) (w 0x1541a68b1480a3 0x9d4012805100b3 0x2df436889da804b 0xa63478ef30052)) (q (w 0x784347878303a1 0xa601480b505f2 0x8c2098e770665 0xa42d78b7d05e2) (w 0x643478783162a 0x24a403d8059004a 0xc9413a401980aa 0x66397872d0032)))) (q (q (q (w 0x274c49c8e9d138d 0x6dc01740258032 0xa63c582f306b6 0x1192017c3ab07e5) (w 0x64181405184ba 0x4a411b892280ab 0x1b4c0d7814280b3 0x2c5c33785b10d4a)) (q (w 0x1ee3c5853705e6 0x1b4c10a82871ce5 0xbcc1ad81b700ba 0x1894199405d8f16) (w 0x40e2a885270bf2 0x534004c5b10011 0x10cc22684748273 0x2c440b81610a2e))) (q (q (w 0xf5c36d414380d2 0x6fc43f833282ab 0x1b340e741af8f16 0x244c6c3896e8383) (w 0x77e2a98e1a83a3 0x5c425380b70aed 0x4cc5308b5883fb 0x29e468482158262)) (q (w 0x149c31c8712846f 0x1efc0d680d484af 0x35606980e90f9e 0x112c02480a31d95) (w 0x17142e68909002a 0x29c449f85c11606 0x19bc01a86cd04ae 0x252c3c58921129e))))) (q (q (q (q (w 0xbac00a40a38032 0x1dfc22e8b9504ef 0x157401b8e7f00a6 0x159406a40378c72) (w 0x162c58189090092 0x5bc2ed8855129e 0x185a13dc019127e 0x31c213fc16f0ab6)) (q (w 0x5bc147861103e6 0x136407e8014850f 0xd740df855f10fe 0xa2c10842af8f16) (w 0xa1c30d8bf3086e 0x9ec13f82af1212 0x5bc01b893f14e2 0x28c3a5874d0b06))) (q (q (w 0x21544a780550bb6 0x28e00c89211296 0x66c0e28afd1c35 0x19bc01a86cd039e) (w 0x252213dc019129e 0xe2c015814d0012 0x29942c88393053a 0xf5c13d874b0e9a)) (q (w 0x62c4a28b5b1b4e 0x21544a789210146 0x386400c894b12a2 0x11cc46c40099296) (w 0xb6430d86ff0472 0x2e7c2c5829d051e 0x1d340b78d5f04d6 0x12f4051ca8b0cfe)))) (q (q (q (w 0x248400c894f10aa 0x8426f80388473 0x1e42dd81cf174e 0x4ec14189490476) (w 0xa745798153029a 0x163c1eb8e1b0712 0xc5c0c5894516b6 0x5bc1c986f70472)) (q (w 0x28c545867f0e9a 0x21544a880091242 0x24f2010c019129e 0x21544a7826b1092) (w 0x79449f40398032 0x21540f986ff1c42 0xe6c116816f0cfe 0x212449e8d15129e))) (q (q (w 0xa7c3b141538032 0x212449e81531abe 0x253c33f874d10aa 0x2a2c01080390032) (w 0x644a8894f0012 0x8602480d48013 0x35c59d81d50171 0x3a449f87bf0042)) (q (w 0x7142c3858d006e 0x21544a785830e92 0x252c33789211276 0x2cec13140398032) (w 0xe740ea893c8173 0x19bc42a894f0172 0x2d8413140b98032 0x1d3c05c818b128a)))))))) (q (q (q (q (q (q (w 0xd434586890072 0x254442a894f00aa 0xe600c80091276 0x31bc48480dd0a79) (w 0x2fcc38684310d9a 0x186c49e894903ee 0xac037828b03ea 0x8ac141828f19a2)) (q (w 0x163401b893f0a92 0x1d342c181c50b16 0x253c02a80390e96 0x2449d895110aa) (w 0xe600c894b1242 0x1b340e78b3b1279 0x24ec4a7866f006a 0xb9205cc0191296))) (q (q (w 0x16c426c8015037a 0xf2449e81cf0b96 0x325c36687630786 0x21542ed878b04fe) (w 0x1d341c9874b1296 0x175a06ac019129e 0x73c2d8814d1aa6 0x25243b186cd0786)) (q (w 0x24f42c7829d0056 0x5bc06a818b128a 0x1d2c3a685830726 0x254442a894f0172) (w 0x252c49080091276 0x3082015c0190072 0x99c1d183c9017a 0x1fcc40c859300ce)))) (q (q (q (w 0x29e410a87c90fc2 0x9fc39085fd0c02 0x2cda01cc16f0cfe 0xa74403828f0c4e) (w 0x357c53c818b0256 0x342401c85db0b1e 0x5bc42a89510146 0x2a2c490867f0e9a)) (q (w 0x24ec0158019129e 0x59c131402b8012 0x7143a78b3b0bc6 0x1b342818bb1128a) (w 0x19bc01a86890a0a 0x24ec4a88855129e 0xac179863b0012 0xc0410540bd8032))) (q (q (w 0xbfc1e480911a9a 0x246069829d0fb2 0x1e428f81bd005d 0x252436688370e36) (w 0xa3c6688d55127a 0x1e2c3a680910506 0x1d2c0e2858b0b1a 0x6442a894f0c3a)) (q (w 0x20c2d28b16805f 0xbcc05e802e8107 0x8b4004893b12a2 0xbe4a5802b0c76) (w 0x230403c83c30dc9 0x325c36688370ec6 0x21542ed878b04fe 0x1d341c9874b1296))))) (q (q (q (q (w 0x10aa05ec019129e 0x5342eb83c30cc6 0x20dc0e780790ec6 0x355449e89490d9a) (w 0x244141828f19a2 0x5bc05e89450b1e 0x2e43a5874d0b06 0x24ec42a894f0c3a)) (q (w 0x8b417980191296 0x2544017894b0c76 0xcba017c02b0012 0x2894253866b1822) (w 0x8540958811044e 0x1c7c39085ff14f2 0x19fc1478d550c2e 0x244545858b1a12))) (q (q (w 0x1d340b78d5f0b16 0x2cda05cca8b0cfe 0x24410a828f100a 0xe4110858f14f2) (w 0x19fc3a6816f1a12 0x8b401780b91516 0x2544004893b0056 0x6430e894f10aa)) (q (w 0xae04c85968013 0xbe0b6816f0631 0xac41182930581 0xdc4c48d9b0b2e) (w 0xbc26785830bb6 0x195411e402b8032 0x10456940918036 0x12a425681f7002a)))) (q (q (q (w 0xa3433285d30466 0xad4089819b0026 0x1143528091138a 0x1d7c3b1872305fa) (w 0xac0c589790586 0x9c33784cf005e 0x641fe89371396 0x18e4293801e8057)) (q (w 0xb0c08b8724803f 0x26246cd804903d6 0x309c2188047003e 0x3a42fe87ed0c32) (w 0x644e582b501e2 0x29c46388d0a803f 0x271436682571312 0x19bc33b84cd0992))) (q (q (w 0x10600c878b126e 0xdc2938cb51911 0x1ef2023c78b0c72 0x334068891d0abe) (w 0x15ec68540918032 0x64048831902ce 0xa345f98d0a8123 0x26245388091003e)) (q (w 0x272c3378041008e 0xb72020c019126e 0x62c4d98763008a 0xc8c1fe802b0082) (w 0x124a015c019004e 0x2c000860117e6 0xac416f8233041a 0x71c52c400b83c2)))))) (q (q (q (q (w 0x3c43ff88330ec6 0x19d43458689000e 0x154013802b065a 0xae19180090c3a) (w 0x27143b181d51d85 0x24dc337801f0cee 0x2a24443816b0526 0x90a00fc01912ca)) (q (w 0x19dc26684cf143e 0x29e400f818b0586 0x18741fe896505ee 0x90a00fc019004e) (w 0x29e40fc8749046a 0x7840058233110e 0x3a440387dd0cea 0x1a2407887ed05be))) (q (q (w 0x2a6a020c68b065a 0x4c4199892d0b0e 0x248c4928a790026 0xcb402c80d30082) (w 0xd43458689000e 0x1540158027003e 0x7e33780090c3a 0x131430c871f0add)) (q (w 0x99a015c4cd099e 0x27541c18761056e 0x1fdc0b083a5016e 0x220407880b10fca) (w 0x381202cc01902d6 0x18d419e83b30332 0x15da048c6cd1c36 0x29e40ca84eb1af6)))) (q (q (q (w 0x1141e1809112ca 0x7dc386875f0ec6 0xe5403781f512f2 0x24dc4e5861d0506) (w 0x2622037c0190726 0x24600c84371a8e 0x6449b806f00b1 0x17fc0b88cdd0122)) (q (w 0x1c8421e85fd0c02 0xff45aa861b0e3e 0x7c00489cb126e 0x18a43af406f8032) (w 0x29e45448131016e 0x2c158871f0522 0x2c406981e11a7a 0x201c07887ed0fba))) (q (q (w 0x35fc2c58c6b01d2 0xcca048c74b0b1a 0x24c404cc78b183a 0x24449689251266) (w 0x35fc3a682c50726 0x18743a58587000e 0x7e004801f00de 0xc4411a87490add)) (w 0x366c02481eb0002 0x31ac19680e903c2 0x6f828a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2804157329922995806232),(1,3758301189),(2,12215287865),(3,8389091381),(4,9371986419922541936692),(5,29598798269414128196247741305157663958535030276137),(6,22972247201091284382285828),(7,23576857594774246886965257),(8,1260139123480003824913283522779059219717201924),(9,1062978720179380399),(10,13825851550),(11,9371851313037259776121),(12,253),(13,8523702351),(14,8892398124745547546808),(15,5152304022033534694060365139632184),(16,172879394673430044480011898169587696607236),(17,72846488553453821007102113),(18,1144042959487877173),(19,12080054277),(20,1085494518890291369),(21,59929491251236),(22,8781695141206245695646),(23,418865555228098589),(24,29319808766366736588161028),(25,15906611389),(26,15704498285),(27,72846304040974338322145448),(28,1416267480067447820787187451520929601744650244),(29,76775644820453927817166940),(30,128658363621468),(31,9371954896378042433595),(32,1416267481397000374743470892547175825000439812),(33,594282856382804848253833912473),(34,1040431),(35,72846488535439421960954024),(37,1044962122244055193),(38,18777576772944520292885662878922932228),(39,2804229382568962916361),(40,1058472919180009562),(41,11275534473),(42,1736884),(43,9372081025208846090310),(44,11602052057230630214181446426594637722816149209109),(45,2089050),(46,596758434229893680798989844632),(47,1564799),(48,77380144781388024588001342),(52,1842014031989407748),(53,11476992165),(54,1085495069048881310),(55,20771398442113563517277141719180189700),(56,68725584134173),(57,9408974513349151113270),(58,6693509638619974900721425469423658),(60,13691617436),(61,72846451614916479684698237),(62,120959836307546),(63,1080990365681442856),(64,1369164108997689384),(65,72846304040974338322145449),(66,8855473083362518630482),(68,1053908291086098473),(69,222656339492894),(70,100617462079641),(71,215512802795575),(72,21104030033901339356118303745633591337),(73,1015928),(74,596758434229925232388351787184),(75,1080992561953177711),(76,1085496717913587899),(77,117110337888409),(79,1967619059613682958403792300949508),(80,72846562340409222574235817),(81,314474553079723566000352075780),(82,596759038582123027520885751982),(83,38388006940721393684430852),(84,12819325018),(85,252231819259592726),(86,10201563160),(87,77380107959948125895196832),(88,1747438439814627332),(89,13020446739),(90,1523770),(97,1062978720179544154),(98,110513066680473),(99,990902981179383898),(100,584378731457988515900660482138),(101,873787398487720084),(105,1769956437951479812),(108,581898316321025566623774482522),(109,873797844385079445),(113,68726053838893),(114,98966449619093),(115,1085494518890438831),(116,1783467236833591300),(118,2066283063374180982803),(119,8633886958000001597497),(120,1823999633479925764),(121,1252017190694215698),(122,1080956278068961333),(123,4686017986905946644521),(124,873798943896707223),(125,8892375605648502759575),(126,68010047175525681025196168),(129,9445818462457204277449),(130,1805985234970443780),(131,106664910143639),(133,572025878663094296),(134,71032915126884465852588185),(136,8389451853),(137,1071986469458370723),(141,8892407127548030836895),(143,9408924947918552891545),(144,220457316237342),(145,224855362748446),(146,855784545655660693),(147,213860246470686),(148,572023676820955183),(149,217708537167902),(150,132506654941274),(151,534848735850987817417493872776),(152,215509513912350),(153,1765480880501809182),(156,1085496715363180634),(157,131953275003048),(158,31132717862433863353253918),(159,56078381670437),(161,152463616138330625992428336156946750128132),(162,68724644552745),(163,1080964527627829288),(164,87421711769690),(165,1148547663124029642),(167,873801142920011931),(168,873787398823305306),(170,105015642357818),(171,15704498268),(172,54709723211336026663592027),(173,58639765169773846534979675),(175,62129319829577),(176,1751936541212688388),(177,116560716284031),(180,95665901109345),(184,544964695325745172),(185,1787965338231652356),(186,698225990808446331189538816018),(188,77380550681814691420242096),(189,65289152424652422851592345),(190,68726658179149),(192,76169706090039430430900260),(195,2292177233700854514592859692400644),(196,138550948823160),(197,1144037462735388731),(200,123156108107928),(201,1008894837687255191),(202,33854018603831621241389086),(203,873787398689079449),(205,1071986469458370715),(206,623960167622286924809788383285),(207,1144052859925168254),(212,53332421091353),(213,139654084690046),(214,1297106518113787932),(215,1085491217603944601),(216,1085496718316085374),(218,1053968767917219880),(219,9445746376822800908447),(221,102816686727334),(224,8892393622248183259226),(225,15100993689),(226,9298167918428433375284),(227,13503588680687833366559),(228,1040432681274597535),(229,10846928737761728200743),(231,8781713157805925949530),(232,1008906928287858712),(233,72846340961473085436117156),(234,1062978720179691707),(236,463899901496205347),(238,128108541313192),(239,596754805792061239291356192920),(243,72846303856305310170136739),(244,4686035998008135811076),(245,1787965339506991108),(246,2877899259225504448536),(247,21104029974469334850386011432547450884),(248,98967322140834),(249,29017651170517309806837764),(253,1044962119492493475),(254,3679787672037259399039520706768215644918063123),(255,71335294367432982167224373),(256,127007418933401),(257,62129319567395),(260,10846928735012546469922),(261,10847144907794660253730),(263,529518912249085397642042568213570787926020),(264,29017651170514561027768324),(268,131957033337000),(269,138554573168797),(272,314474553079800149735415021572),(273,314460346836157933512206548996),(274,1035923583082487970),(276,9445818456957162692761),(279,15436021862),(280,1085491219550281881),(282,1787979085415464964),(283,1765480881307131959),(285,131407411994782),(286,225329873007266686439346520082),(288,14228611241),(289,314470623812604960813328515102),(290,17114685627),(291,8117540287062857703576),(292,127007083274330),(293,1040444775969775769),(294,8523215512854781509790),(296,2089134),(297,1044962122244227267),(298,6752260501942509068328),(300,10201530392),(301,129206375243866),(302,129206240960602),(303,127007418941623),(309,4686036006804161781764),(310,72846488553451071154380890),(311,1751970081216643102),(312,71335294173754012357468323),(313,12080578612),(314,1736824),(315,132504977023134),(319,32644613123830132347740164),(320,8892186430823579590816),(322,1144037462399762523),(324,17614116848945086165165785583842508804),(328,213861655527428),(330,752131927653613609),(331,18611159527861994808314758954051903492),(332,2535568625127206018338608933863461),(333,1044962118888358051),(334,22971841336692315527544836),(337,1747458785141817348),(338,2271870059553466163123259906949124),(340,628945479566644935566472699995),(342,4685981960308085186603),(344,571987942156083236),(346,307042983687591149205452980228),(348,77378853432731775649710238),(349,9372081028507380973679),(350,18777515898477400663137529571326500868),(351,22971398560786952654913540),(353,2515288684753101992690611342573572),(354,563008783736283140),(356,13422755912),(360,1695834),(361,314474552710730131132458958852),(363,572019280452116521),(365,1369121227842879528),(367,1369155862660497452),(368,9297996766251309277237),(369,14499627259835474739218),(370,9445818436616130519200),(372,16912449656),(375,71335294317884045786644570),(378,8301877106917078532249),(381,1058472921126215863),(387,131407411994849),(390,12175423107930568474702),(395,1157564759124345056),(397,100067639099449),(399,16107110512),(404,1144040757645918246),(406,68725584076829),(408,15101182126),(409,1843374),(412,810740302104961081),(416,12214796342),(417,405634195730033641538934247168167706394659),(418,752184154657316917),(422,92367097372725),(427,1040435979809628329),(428,918833841128571028),(431,1080990366956806271),(432,127005875314841),(433,1144052859521712237),(434,56826413423918640950165658),(437,1135026417404182624),(439,29017651170514562168750084),(441,15704457322),(442,633898146676459634463824584912),(444,12282306650),(445,270246767524782099),(446,1085495069048758430),(448,127008694149289),(450,91883048272674323580682280),(451,56630956286002),(455,8486376073401455673506),(456,1058448728514576511),(460,12214829110),(471,15100993705),(472,102816619602077),(473,1085496715564769455),(474,1144046262183952436),(475,13691756725),(476,128658297225343),(477,873802793664045225),(478,129205167022170),(479,9371986444117972951209),(480,252563949408630732225922711577),(482,132506655039689),(485,153825576393789202354875423909498214121476),(487,69825901027375),(495,12282355881),(499,7527127368818444443738),(500,983045),(502,11275272232),(503,1541601795786501829619875588571140),(504,17114652855),(507,1085497268340482223),(508,98967321255976),(509,1144046262183968822),(510,1135006073419169829),(511,48854848799074813553844842124479414312),(512,1053934680305180712),(513,9372026955621683495032),(514,15100919966),(516,123707340431513),(528,4631060530),(532,837768495127003228),(538,2535600816100924412945732154368004),(540,1459208065542299714),(542,138554169589859),(544,139654084739192),(545,1085491219281666229),(547,927844889882189994),(548,116561924391109),(551,633898146676459634461542580398),(553,1468216364308684866),(555,15704457325),(560,129206509404355),(564,1080990364607701016),(566,436889300794646560),(567,140203907670203),(571,242663753566461070070711025668),(572,314474553079750596944032104452),(575,9445579739237602009241),(579,9371990951566629314761),(580,954863184681312297),(581,1080987064260730976),(582,9298240005718479437935),(583,17046683768),(584,100067035119783),(586,314470321617926425320769159172),(587,7158192487895150117023),(591,314474551788383930695167729668),(599,129206509461594),(600,113813078171738),(602,123709890928730),(606,1843290),(609,837769597523804217),(617,38387195216424859465105462),(619,1044962121640165574),(620,15101190234),(622,1080980467190866011),(624,167680758104094),(627,102816619552937),(631,127558852739270),(635,71032915158411854750343218),(639,59380205166659),(643,8302025742198462685332),(645,8389410861),(649,12396644407632502292552),(650,837768496938434617),(657,113261980065942),(662,8892344056810604667033),(663,1080987069898670280),(666,1801489334542024722),(667,1085497267669508265),(668,130304880107693),(669,129208119910569),(671,17114734775),(672,68726724927533),(673,112162938249370),(674,563009333626347573),(677,8892344065607100465333),(678,38388006922677856573292548),(683,127558852534455),(689,1148547110213738679),(691,2089201),(692,50583642390579),(700,62129655570479),(702,901257829432726516781994573860),(714,13503521126143666995231),(716,15100797018),(719,121510330736730),(720,13825990843),(721,121510330343514),(723,17114234932),(726,8892398125847408255189),(728,132507057873052),(729,1071986469458534595),(730,58830784946249),(732,27506124898046812728033284),(734,684613117883621417),(740,1425498),(743,1040444776372437175),(745,112162736890010),(746,623978001491956219012283334713),(747,990902981246558298),(750,9371765736944067092537),(759,8892402629447035256993),(770,1058448729051619482),(787,4612194978516494032937),(791,104465887043737),(804,127558852657303),(814,817073675336435017756311044138),(815,102816619503766),(816,129208120107174),(830,127558851551271),(835,72846082662024456281907353),(846,138554573168874),(847,130857655681133),(873,132507192090782),(877,12483231802),(884,1148544910854881448),(887,7181082669),(927,12684599404),(928,810731503931039785),(939,1148544912868319401),(953,9371630605861944369161),(959,132507192058014),(968,1058473471284469929),(972,127007888842902),(978,17047388351),(988,1751949738640949266),(991,3252501),(994,1135035760232996921),(995,3186971),(1002,106665380077737),(1007,3186987),(1008,3219755),(1018,140750106263711),(1020,3187007),(1027,3252549),(1030,98959805005829),(1032,3219787),(1037,13825990839),(1039,77380144857965714686615757),(1040,9445651802879423676575),(1046,3187055),(1056,30789882634260),(1059,132506654728361),(1060,127006143865001),(1063,3800470662737129971748),(1065,69826572541994),(1071,1062952328142102692),(1075,8707921675158453280930),(1077,130304208838818),(1085,1148547113099509926),(1087,9445818434416838828192),(1091,544968543952085028),(1094,544969643463712790),(1095,1243039128766054421),(1097,127004734316671),(1103,68726389317673),(1110,9298240007917838893258),(1112,569483248557709473859642834972),(1128,76171181910645516604006524),(1134,126452226678852),(1136,8523287544602980450359),(1148,1486237360290619461),(1154,4612194984565821554741),(1171,900812289283104805),(1259,1071986469458452675),(1263,59380205248579),(1264,69826370822199),(1267,8892344056810604724377),(1268,1058450378654703789),(1275,111063963557957),(1276,8892344074404938490016),(1278,15905644612),(1280,1044962120968954014),(1281,68726859587658),(1283,72846082639502610794053768),(1288,7248601124),(1293,3252551),(1297,1144037464480137307),(1298,3252519),(1299,6912770084),(1311,132506722296015),(1312,113261980008599),(1313,188421),(1315,104465887043734),(1316,140200283381914),(1320,1958015),(1322,9298240000213807407177),(1325,68727060881444),(1329,69825498570784),(1330,68726725288027),(1333,1071985916682657967),(1335,102816686727318),(1336,13423149193),(1338,6912786470),(1339,7382818886),(1340,8523276319),(1343,1884165),(1344,101167351931007),(1345,8523669583),(1348,252231819259576340),(1349,8389533788),(1351,62128917127200),(1353,842274297670394025),(1355,130857454854339),(1357,69825498677327),(1361,104465886945446),(1366,3187019),(1372,837761893560393765),(1373,102266796671027),(1379,265743167897444377),(1381,1144046262184312928),(1383,130857387499689),(1390,68726054035529),(1391,9445579743086698168480),(1392,69826169856038),(1395,508967238280945737),(1401,8523751531),(1405,8264979113517006028896),(1406,12684599388),(1408,60480052191267),(1409,123707340300424),(1413,62128917282889),(1414,55012766376997380338499636),(1415,62129319616557),(1416,8523751527),(1420,59380540547113),(1421,495452590436933699),(1422,117111277412505),(1424,499930348655099951),(1435,1459225657996804132),(1437,8523309111),(1438,8523702375),(1440,12349530271),(1443,69825498677279),(1445,1071984270166532259),(1446,1080962875139088436),(1450,9297969753449839820898),(1452,68727060938832),(1457,1053941280126369860),(1461,15705358435),(1467,623994323613834496639500861481),(1479,7382818854),(1480,139654084739284),(1481,1085491218006483097),(1484,1148547113099247687),(1487,68727060832347),(1488,508967788036612144),(1491,1058450378654703779),(1494,562980743304069149),(1495,62127574949958),(1496,8892402629997261234345),(1498,1144042956669296708),(1500,128657088553020),(1513,819754098429468729),(1516,4611938249146934468633),(1517,68725986730013),(1522,8634112153374935605300),(1523,1085498367852232860),(1529,4464440855001540362265),(1532,819747501359702073),(1534,1071985916682657955),(1542,53881573171253),(1552,571989592027619350),(1553,131957100544127),(1555,91882494613610099357548552),(1556,11275305000),(1561,53332421484617),(1570,9445818464107209818285),(1574,12752183449),(1579,103366643867818),(1581,69826572542014),(1583,544967994061987881),(1584,1765437995051483176),(1586,59378191736873),(1587,5503361059),(1589,8389042221),(1591,130857387450534),(1600,68727060521013),(1602,127007083389081),(1604,123709890928812),(1606,130857387499686),(1612,116560447397947),(1614,12080611380),(1616,544968544220520489),(1618,219908366032931),(1629,1135035764393894012),(1632,283757564930498568),(1637,15033368672),(1640,8389091373),(1645,846776247090700436),(1646,486421748863377444),(1653,855785096552505507),(1658,6510190624),(1662,68727060471853),(1666,508966136889843753),(1667,68725986779165),(1668,69826572116015),(1678,62129588052009),(1681,103366643630143),(1694,59380205002793),(1699,132506923622601),(1700,126455917600820),(1701,104465887043750),(1703,8523669551),(1706,8389484580),(1707,68726724976693),(1708,8781505959233624285350),(1709,8781690615065019236521),(1711,8523751503),(1712,8523309087),(1713,69825498578975),(1714,104466155479210),(1726,405634195730033641538971163176512285605923),(1727,884741),(1728,104465886789671),(1731,12550856857),(1732,8523096095),(1734,6577430605),(1741,4899495972),(1746,4611938249145994944537),(1747,8389402701),(1754,463901551501918253),(1755,9445818464107210014893),(1757,8634085131779922862176),(1763,824257698123431988),(1766,13691756731),(1773,9371999958213174616116),(1775,1053942376751988790),(1778,905332938790838430),(1779,102816619372694),(1781,53332488216601),(1783,56826302738952798155849876),(1789,68726658179163),(1791,7248601156),(1794,1040440927007817886),(1797,127006949236919),(1804,132506654793897),(1805,103366643867802),(1806,127005875314838),(1807,12282282143),(1808,127007083389097),(1810,9408717783985095516313),(1812,8781690619464139595927),(1819,1148547113166889161),(1821,1058458075370315951),(1833,1135039063197188164),(1836,9372081028500267327591),(1838,9372026955621683495024),(1840,8633913994991197044797),(1843,76776087713450685401202812),(1846,1144046262184001594),(1849,8892402629996791333040),(1852,129205166956671),(1853,138554573144173),(1858,131399223476272),(1859,3680028592285670980589248279334514784429506594),(1864,131957099831356),(1868,10201006085),(1869,9298212981914779746415),(1870,68726657818665),(1872,8855274923875711713372),(1878,76776087785508279439130748),(1881,140203504656559),(1884,130306356609221),(1888,1148544911861473449),(1889,9297996782744386895935),(1893,8892393620048757522607),(1895,132506923262127),(1898,8781713157804248031390),(1899,579387977797812130688010534940),(1900,1040445327000658083),(1901,1080966177365155952),(1905,138554572963932),(1909,9372081028500267327595),(1910,6863008549516570624054),(1911,544964694386090003),(1914,127558852419759)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456873 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x309c0378d471315 0xcb407887ed03c2 0x12740a28c6b110a 0x2734366866f0cca) (w 0x274c49c8e9d138e 0x334283406f8032 0x1240b880b7923e 0x1c842c18431136a)) (q (w 0x186c5328b37184e 0x201c0378d3d0e96 0x51407880e90fda 0x24e40f0832d18d6) (w 0x15400f89d3110a 0x25e200fc0190012 0x1a943bf811b13c2 0x18ec3c58bb10e3a))) (q (q (w 0x152037c01905e6 0x125415a40b9878a 0x177c161858903c6 0x140c05c89891866) (w 0x1a9438b8a791676 0xbcc31d88810ebe 0x259403789b305ee 0x644e5866f1c32)) (q (w 0xcca037c01f0012 0x2f600c89cb108e 0x34600c80b91395 0x50430b81db0061) (w 0x4c43e5829109d6 0xc617181050162 0x139406ac4970029 0x27140ca83930f22)))) (q (q (q (w 0x18740f186ef19ba 0x272c31d86a51696 0x59418940d78032 0xc42c485e102ce) (w 0x3444c48c3301ae 0x1a9454b8b4b0166 0x1d7c59d83c31d86 0x220405e89b30ec6)) (q (w 0x29e417b806f0c76 0x38644b280090252 0xc600c89cb003e 0x19bc01a86cd1761) (w 0x85c0e9406f8c76 0x2ec45a580a510d6 0x1d7c3b186a50786 0xe4c04182f30c76))) (q (q (w 0x1bc3a5874d0b06 0x29ac199406f80aa 0x1d8c1e1875f0d4a 0xb1403789751382) (w 0x1be2ed8007004e 0x20e33780950069 0x2ff42728a9701a9 0x4c427b86cd0f22)) (q (w 0xbdc0948a79135a 0xe4c4ad82c501a6 0x1d345328afb0b16 0x9c1e280830e96) (w 0x1bc635832d00aa 0x2561798e190c76 0x34c53c8a9b0261 0x161c6d38961008a))))) (q (q (q (q (w 0x21e44ba89af1092 0x1c00f806f012a 0xc40048c6b065a 0x1be2ed82c48063) (w 0x6c44e3888513a6 0x26d204ac0190012 0x25400c89d314ca 0x274c4e681b1006a)) (q (w 0x7e00c801f0062 0xc60e785990475 0x24b204ac01f0979 0x7ba052cda7028a) (w 0x18e424340bd8092 0x2fcc1468c2681a3 0x1fac6c3891d0092 0x220417b81eb12ca))) (q (q (w 0x26246cd80d58032 0x271433b82c301a2 0x25e4440866f0382 0x3b3c2e440d78032) (w 0x35c5aa843d01bb 0x2449b83fd12f2 0x640c58055003e 0xd40e080b481af)) (q (w 0x249c59b41178cde 0x9943608a028237 0x10cc00d8075094a 0x5065b189310c22) (w 0x16c41ec827907cd 0x5360e085c90d22 0x7840ed8ab90282 0x7bc15585c88283)))) (q (q (q (w 0xa440e38315019e 0x50430b8d550e42 0x20cc40388130236 0x1a405882110fca) (w 0x9c05280f101d2 0x1d341d0839f0c3a 0x1541e281170e96 0x62c00f800901ae)) (q (w 0x2f459b40d7812a 0x1d7c35281cf0cde 0x1fb440381c7184e 0x2c407880e9105a) (w 0x2945ed82b11382 0x26bc0f08e9d18d6 0x272c43c8e5d1266 0x2430e809501ae))) (q (q (w 0xd205ec019003e 0x19b206bc66f0382 0x6e406c411784ba 0x1a442d88dcd0b46) (w 0x34402a40d98382 0x74c10b85c881a3 0x19dc16181d70283 0x2cec4bc81c1138a)) (q (w 0xbdc4e5863b1102 0x259406880190cde 0x2425e89cb1c32 0x34600c801f017a) (w 0x1f84408826500e9 0x76c21984370262 0x185c30a86ef0036 0x37400c843d138a)))))) (q (q (q (q (q (w 0x4a453c8b3b12f2 0x3441e289890032 0x1544e58e1912ca 0x64004801f017a) (w 0x2bec0a689ac81a3 0x9920a9c86d058a 0x195c0ed80750d82 0x355400d843311f2)) (q (w 0x2ab44af8ddf0bfa 0x2554058814d0fbe 0x31ac00388591dda 0x1ee20a6cbdb1b4e) (w 0x2cc148872513be 0x1d7c3528a971696 0x53417b880d0162 0x18ec6358da717b6))) (q (q (w 0x54c02a83c51c32 0x18ec17983c50106 0x356a0a6c4bd00aa 0xf0c2e486e304f2) (w 0x29e405387631382 0x1c4ba884912c2 0x3440a689af10f2 0x2f400f8009097a)) (q (w 0x2f405c89cc817b 0x309c06c87728173 0x7840a280f10fda 0x22144e68939004a) (w 0x34600c89d318d6 0x5840fb80bf0155 0x2c40eb81db03a6 0x355421982f70e4a)))) (q (q (q (w 0x2ed44b385fd02fa 0x18ec0d88e19138e 0x31ac5ed897b01a2 0x26d405c898b000e) (w 0x274c4e68885012a 0x2402a801f017a 0xbec4b2401f8032 0x220434082c305ee)) (q (w 0x13042b740958032 0x160c644828300b2 0x10c40b880cd0a7a 0x1c7c39086010bfe) (w 0x2545aa8c6519ba 0x1bdc07a80550aba 0x24dc68e89c507fa 0x16600c801f0012))) (q (q (w 0x2d6437f81e10709 0x20544038513166e 0x3c406980e90fda 0x19fc5458d7f0b16) (w 0x25667e832d1abe 0x176c00f800900b2 0xb202cc38108d6 0x3812016c5c50476)) (q (w 0xe245d3814f04f2 0x259444383930716 0x94c26b85a1005a 0x642ed836b0b82) (w 0xff44688d1d138a 0x2402a8219126e 0x6402c801f0dee 0x6457989c48173))))) (q (q (q (q (w 0x16845358330817b 0x25e418380d18b82 0x2e429d89651676 0x2e600c801f017a) (w 0x1c7c39081fd0521 0x2d8c69e8433029b 0x35fc0588aad1262 0x366c0a6414f865a)) (q (w 0x2ab46bf81e11a7a 0xb453c8922829b 0x17042a484d70266 0x53c0a680810df6) (w 0xb1406980b10fd2 0x2a2c04a8d7f0b16 0xcb46af85db0cfe 0x162c3a5402d99fa))) (q (q (w 0x864016414f8d0a 0x1bdc02c800900aa 0x257a016c0b9003e 0x254a02cc9731092) (w 0x29e402c853b01a2 0x20437d86a50266 0x35fc16280d30fd2 0xcb400385db0cfe)) (q (w 0x2e40a7800919fa 0xb6016822d003e 0xaa40d082850499 0xf040f640598f32) (w 0x295454785891b12 0x39e402c89891616 0x1bdc30e893711a2 0x259202cc0191366)))) (q (q (q (w 0x49c151853b0796 0x2a3c2c485851b12 0x8b456789891616 0x3bac35b89c500b2) (w 0x26cc3af8d5f0d4a 0x1bdc00480551102 0x16600c802d003e 0x24b205ccb9f0129)) (q (w 0x2e416280b1029a 0x33f433f8d7f173e 0x2e66af814f065a 0x34c424823712b5) (w 0x16344368cfd15f6 0x19fc545814f0b0e 0x2401680590172 0x16625e802d803e))) (q (q (w 0x224c37182cd14d5 0x2f402a87990b92 0x7c37b88d1005a 0x19f45bb40b98032) (w 0x644c489370302 0x34c1618d0481a3 0x221c544813102d6 0x361c4b282f714f2)) (q (w 0x2ebc00c82d71102 0x3442a784ef0896 0x2e44c4821914aa 0x62c49b83fd11a2) (w 0x357c37b80550012 0x2e600c801f00b2 0x1a0c0e780811d09 0x19c1e541278cde))))))) (q (q (q (q (q (q (w 0x49c37f808100c6 0x1fb43e583ff12f2 0x29e404581210fba 0x220429d89651a12) (w 0x295400c822d1abe 0x26cc05c83bf1312 0x1bdc00480bd00b2 0x6402a802d003e)) (q (w 0xdbc2658b6280c7 0x39ec74881571afe 0x19e00c8cfd0dee 0x1a8c25785a10a71) (w 0x24943528031115a 0x12fc26381450df2 0x2a2c6bf874d06de 0x33f437b80f50cfe))) (q (q (w 0x176c03380190bb6 0x18c016801f0012 0x3b5c2888d628063 0xc340f082b1166e) (w 0x357c5ed8cfd0802 0x3a403488071026 0x55c6bf8bdb0b1e 0xb437b8e7b1b76)) (q (w 0x2400f806319fa 0x29aa033c0190062 0x172405cc6e307b2 0x2942358b371572) (w 0x88421a8478817b 0x3a440380bd0236 0x35fc3a6836f0742 0xb433f8a8b014a)))) (q (q (q (w 0x18c67e86f701ea 0x19c0188009003e 0x20453c84e08063 0x1bfc4ad86b70d6a) (w 0x2bec0f9884916b2 0x19e67e867f045a 0x25a4424808f12a9 0x19c6d3822101a6)) (q (w 0x33f43a683a1077e 0x19fc54580071afe 0x18c0188059045a 0x154004801f005a) (w 0x5c477780b6805b 0x34f421887210522 0xc644281e118ca 0x2c8415f8ba10d95))) (q (q (w 0x1bea02cc0f11066 0x16617b805907de 0xc449c884912ce 0x160c33f861d0162) (w 0x67c2ed82c51516 0x25ec67e88850dee 0xc600c89d3000e 0x2ac3fc818f07a9)) (q (w 0xb6c4b387e70656 0x1c84159813f1092 0x2d6437f861b1272 0x131c26581451b1a) (w 0x1d344bd83a10062 0x19fc545800719fa 0x2400f802d13a6 0x2600c861d00aa))))) (q (q (q (q (w 0x7e00c85671395 0x22016c3971941 0xbdc039401f803e 0x22018c725181a) (w 0x4c12840638b86 0x29940ab866f00cf 0x159c4ba89af0b0e 0x242d3805b000e)) (q (w 0xc200fc063003e 0x323410c40318032 0x199c37484910c5a 0x271436f86f70cde) (w 0x642d389371a3a 0x1e641a28c8c80e7 0x1924097815a811f 0x944233821d1d66))) (q (q (w 0x18b454b862b0a9e 0x23c538821901a2 0x5c406686e912ca 0x1b7c0398b550e42) (w 0x24dc1fe8d1d138a 0x242d3805b00aa 0x64031801f0dee 0xd840c3896480e7)) (q (w 0x76c39182bd123a 0x394c30b80310dde 0x16c73d843d138a 0xb0a018c0190dee) (w 0x1c942ff860f013e 0x11ea047c2f718ce 0x73408a81f71732 0x27e0ed88410002)))) (q (q (q (w 0x27c144806712f1 0x23c38f8531151e 0x26244b28a5505ee 0x1274130875707e2) (w 0x1a04341814b0cce 0x26cc37b805b0cde 0x19e00c86df0ca6 0x2c2a047cec104a1)) (q (w 0x112c5d783cb0b12 0xfc44c48965011e 0x8b401880670eae 0x15403189b300e6) (w 0x9c00485a700b6 0x2a5a018c019003e 0xa4423580b30432 0x24b40f08d3d166e))) (q (q (w 0x212402c895a80c7 0x1b7c5d38063045a 0x170c57d89ad07ba 0x3a40588393100e) (w 0x2e7c196874d058a 0xc433f814f19fa 0x187400f86f7004e 0x242d3805b0eba)) (q (w 0x1c6c3fa877e8013 0x11c64482a70542 0x7e31c8527006e 0x220406a802b0585) (w 0x274a013c01912f2 0xad2015c0191976 0x64440802d18be 0xf5c1d98332805b)))))) (q (q (q (q (q (w 0x220416182f712ca 0x194c37b802d12f2 0x26f41fe8a27099a 0xb600c894f126e) (w 0xb4018c2bb0ebd 0x17ec4e98b550056 0xb600c8009137a 0x15c20d80d50019)) (q (w 0x2c6433b8a271102 0xde00c89c5137a 0x11e29383750205 0x1b4a02cc1030b5a) (w 0x11c011c0231042 0x32242d4869305e2 0x2f943af40478206 0x24c2031c00912a2))) (q (q (w 0x2dac69e8851058a 0x242ed8063006a 0x1e2c02c4063805a 0x16c46db807880b3) (w 0x2c0c484802102ba 0x774538893f103e 0x176c004878b00b2 0x1714369892110aa)) (q (w 0x3dc49d802180aa 0x227c08883b500c6 0x254400489471242 0x373404c4067805a) (w 0x77458686a5103e 0x35243c580470042 0x24f402a8009128e 0x2484088889f00ce)))) (q (q (q (w 0x241da8951128e 0x242010c063005a 0x78415880dd0082 0x29fc003892f12e2) (w 0x147c13b40418dee 0x1e2c36987130e2a 0x76c184847680cf 0x28443a6815d0422)) (q (w 0x19c33785b10e96 0x1714369805903ba 0x176c02085fb0222 0x2402a8c6b14fe) (w 0x357c0a680948083 0x51401782110162 0x24bc33f8a8b03c2 0x91a017cc6b1372))) (q (q (w 0xccc1c8885f1912 0xfec1af8d8703e2 0x29fc196854d14f2 0x19bc0038e6d18d6) (w 0x289c21885fb1a7a 0x1524588893303c2 0x10401784bd00aa 0x18c329802114fe)) (q (w 0xbe00485db005a 0x11c0ee85c500cd 0x19bc003897b0f16 0x78452d89cd1632) (w 0x15401789bf1272 0x84031802d0012 0xb66da868c8043 0x1e2c08185ad0a6d))))) (q (q (q (q (w 0x1c9427f81ea805f 0x4ac41582350d1a 0x26f42fd88810246 0x10600c81e303b6) (w 0x1741e1869102f1 0x25943b1840906b6 0x64179878b14f2 0x15a4262861480b3)) (q (w 0x8d421b8d8d0e4a 0x76c02c812b0082 0x26f42fd888103ae 0x10600c86f70ca6) (w 0x4ac41581eb0059 0xb600c88810246 0x8fc1e681bb12f1 0x19c4b28763049e))) (q (q (w 0xb40c28a7900b2 0x18646cd866f099a 0x2a0c6a780411422 0x1bdc32989bd0bf6) (w 0xbc4c484bd0032 0x274c01580310032 0x253c01080550032 0x2842015c0190012)) (q (w 0x36d411a81db0afa 0x4ac41581eb0e4a 0x642fd88810246 0x251c03789b6805b) (w 0xc6015800910e2 0x1064a882c5138d 0x2cf43b18d231cc1 0x8a407280410726)))) (q (q (q (w 0x1d3421883930a7a 0x1d2c2c18a7f1bfe 0x176c02a85490062 0xd4004878b0042) (w 0x8c46e640318056 0x172020c78b0452 0x7ac4ae8d9b03ae 0x8a02cc87105ee)) (q (w 0xfdc29e844f0b52 0x210430c80cd0862 0x1c94011c23503b6 0x21c4179878b00b2) (w 0xeac04c40598082 0x16407440638b62 0x1c4b8887115ba 0x2c4777829080b3))) (q (q (w 0x2572037c6890c1e 0x3bbc07681d700ba 0x2c43e88291035a 0x1bc3a5858b020a) (w 0x260c2a4806300b2 0x31ac43885db00f6 0x25c40208915065a 0xc40108055000e)) (q (w 0xac00489bf128e 0x136412d82b880b3 0x4e4369807d0bde 0x1644b884b50b32) (w 0x2402a8947000e 0x84179878b0056 0x88c3b140598062 0x3344037ca830222)))))))) (q (q (q (q (q (q (q (w 0x1c61ce807080e7 0x28449d407b80e6 0x1b4c3b1844f07a2 0x1f6179878b030a) (w 0x16343a783930131 0x23c03e82d2811f 0x1ec541893d00c6 0x113c2928e3a80fb)) (q (w 0xf0c05a80631ce6 0xb4c0c286d30ec6 0x1e2c03d807d065a 0x17ec2858a8305e6) (w 0xac0048a7f097a 0x1f602c80310042 0x109a011c78b0045 0x50c219844d0942))) (q (q (w 0x319c39282fd03d6 0x1bdc2ed80e90046 0x1744b340238bf6 0x2f646d282f703ae) (w 0x38c011405d923e 0x18c4c58add00ba 0x25ec0208549005e 0x22142fd82f3000e)) (q (w 0xc4010802b00aa 0x12f403e895100b2 0xfec27383328047 0x1bec099802f94f2) (w 0x3c406987ed0102 0x31ac53f822d029e 0x5bc4df80071cda 0x26e4545867f0e9a)))) (q (q (q (w 0x16845fe80b28063 0x1f9c12e84af0522 0x1bfc3528081115a 0x9fc0f984bf16b2) (w 0x1d340b780310422 0x26fc4db867f1516 0x39b4635822d1372 0x176c53f82c5000e)) (q (w 0xbc2a640318032 0x39b46358a7f065a 0xbe01884bd000e 0x76c0b785b906dd) (w 0x241452d874d1b1a 0x17ec635867f1516 0x10401789cc8083 0x8c1da8a7f0062))) (q (q (w 0x176c00480210056 0x19fc48240218b86 0x9c0064023810a 0x1c8c3b1823d083a) (w 0x220426682c305fa 0x167c136400d8032 0xdc00681390ba6 0x133416182f712ca)) (q (w 0x62c7338a270cde 0x15449b83fd16aa 0x2a0c4a788810dee 0x26f40108d4f0bf6) (w 0x3600c89d30012 0x118421889fd13ad 0x543528e9b004f 0x29bc0fb8109171e))))) (q (q (q (q (w 0xf5c1dd8a930376 0x25e417b896506b6 0x26f42fd8c0d0e4a 0x6465d402b8032) (w 0xb6298802c805f 0xe4c0d283c30501 0x2fc1bd81190706 0x14d448e80bb0182)) (q (w 0x99c2258423163a 0x194c0168ca5027a 0x8b437b8323005e 0x48401587231b6a) (w 0x353c6b0808b0fca 0xbe00c89bd1506 0x25e40178ec30ec5 0x11c4027402f8032))) (q (q (w 0x6a467a85e514ea 0x6ec48e81f7023a 0x63c4b2835b1b0e 0x1d8c0168d8914f2) (w 0x353c54189b3167a 0x643918db5045a 0xd6c54985c8805b 0x15c211865c8063)) (q (w 0x644e989c51d36 0x363426485de806f 0x48c4158db50d1a 0x2a0c6a7872314f2) (w 0xef41c6404f8bf6 0xc4c44683930786 0x107c29a80bb017e 0x194c09c804f1bfe)))) (q (q (q (w 0x204c3f28265006e 0x484091808b194a 0xb4018896514f2 0x1c8c6da802f06ee) (w 0x2a0c6a7800d0056 0x26f44d989d30bf6 0x840048055129e 0x7ba006c0190dee)) (q (w 0xbdc3928291019e 0x2c1588a89038e 0x1f6405881e11d3a 0x201c069882f0fd2) (w 0x369c6358bdb01d2 0x161c0e382428057 0xf5c1dd402d9bf6 0x7ac4ae841906b6))) (q (q (w 0x19b2017c87105ee 0x1a94059825d077a 0x2dac148875f1cf2 0x24bc016802f0e4a) (w 0x2c4074882f0056 0x2f6c635897101a6 0x21c437b80071b4e 0x2401089471356)) (q (w 0x3c3a48a9a8057 0x34f444382b1038e 0x78474e800b184e 0x16540ba400b8e3e) (w 0x161c02286c709d6 0x3e3af8dfb0a66 0x185408787490625 0x14d42108a9b14c6)))))) (q (q (q (q (q (w 0xf4c19780bf01e6 0x1c8c38f87631162 0x2c10587fb0f86 0x1f643f480e9100e) (w 0x2c43e3800f194a 0x41400380d3105e 0x31ac4388da717b6 0x1d427f8298805b)) (q (w 0x71c33a88dd1aaa 0x1f7c38f8265005a 0x1f1c0078ca5155a 0x1c069882f0162) (w 0x21c46d38bdb020a 0x694140402d98d6 0x2ec1bd81190726 0x197c20c80eb0a6a))) (q (q (w 0xf5c6c383bb122a 0xb4094895d06b6 0x1bdc005892f001e 0x1f64082800712e2) (w 0x1f1c069882f0fd2 0x2f6c07488070162 0x26ac4388da718d6 0xac0048021128e)) (q (w 0x2e0068009137e 0x3e2e481390c09 0x29e43a7893b038a 0x64088854d053a) (w 0x35843af893d1bb6 0x25442fd850b0a9a 0xac2c881e88057 0x2453f8951128a)))) (q (q (q (w 0xae006800b0042 0x197c19e82951259 0x106416f8bfd020e 0x6140f587ed0da6) (w 0x1bdc2a680e901e2 0x25bc1eb8d4f0222 0xb617b895b000e 0x256c016832d001d)) (q (w 0x25bc2fd850b05ee 0x107c0b0400f800e 0x7840ec8a271dde 0xeec0138014805b) (w 0x24b4013c35b0142 0x9a40e883d7005a 0x29e43f286d312b6 0x153407880b1030a))) (q (q (w 0x26b40078bad0e4a 0x17ec28582c512de 0x3e6a78111000e 0x31346cd82971219) (w 0x3a40f58abb1572 0xde2c384d2805f 0x13e01a8d3d0369 0x150c2cf869104d9)) (q (w 0xbc02780578272 0x1d8c1e18a7f0dee 0x1134152402f80aa 0xbc11681cb14ea) (w 0x1bdc39281eb006e 0x362453c80e9144a 0x353c0078bdb0a9a 0x142c00381111506))))) (q (q (q (q (w 0x840048a7f0bf6 0x5c4016888e805f 0xf0c02b402d8e46 0x129c2b940378ec6) (w 0x114a027c5310b0e 0x29d46ff842308da 0x329401b8209006a 0xbc01680b5009e)) (q (w 0x1d8c59e8269031a 0x289450d87e51026 0x2c46c48a790f7e 0x3a40788069020a) (w 0x353c0078bdb0a9a 0x8402a81111506 0x17ec285800914fe 0x41c6c0400f800e))) (q (q (w 0x1b4c3648bfd0652 0x194c37b8185010e 0xcf45fe8106805f 0x29d453b81f70d4a) (w 0x1064017813108a2 0x24e401281e1109e 0x7ac41984190faa 0x17ec07480f101a6)) (q (w 0xbdc4b383d714fe 0x4243698026804b 0x175a013c3d70cbe 0x2cc2d8825d0b46) (w 0x114c11a8161041e 0x2ff430f8b010846 0x61404386d30d92 0x194c50d85fb0dee)))) (q (q (q (w 0x81411a8056805f 0xbe01783d50656 0x2fc3648b1b02e5 0xcac44684e5040a) (w 0x259c01783c30b42 0x9a40168939004e 0x1efc4bd86f70ca6 0x3a1a016c5fb0e4a)) (q (w 0x107c21c81db0b6a 0x271c5da861714ca 0x2c4003802d06c6 0x1ffc3f280e9100e) (w 0x1a440980f11066 0x1c942858bdb1b4e 0x213a016c0190bf6 0xca2017c5fb03c2))) (q (q (w 0x2e3a01bcb21040e 0x2a8c4e381f70d7a 0xdc4b383d7004e 0x94016802f1272) (w 0x25ec2fd850b14fe 0x26d46d38bdb000e 0x34005802b001e 0x2e010800900aa)) (q (w 0x161c02481470b91 0x11a46f582971982 0xfec3b18a7f1b0e 0x2c44736854d14f2) (w 0x4440038c6b17b6 0x353c5418a7f1596 0x1d7a006c019033e 0x241da800d1cb2))))))) (q (q (q (q (q (q (w 0x64010800b033e 0x111c53c895c801b 0x27415582791162 0xe4c57989b70b92) (w 0x2e7c6af8e6d0e9a 0x1c6358bdb0cfe 0x344de89b91b4e 0x2c0cf8acb076a)) (q (w 0x2e00c80210012 0xd453282c51359 0x3e2b3800a801b 0x1c8c11a81db1af9) (w 0x1f942b1802312c2 0x1d3c07480f10726 0x161c6d38b9f1d42 0xcb42fd850b000e))) (q (q (w 0x8e32985a700b6 0x340118041135d 0x29fc00585a700b6 0x360048021001e) (w 0x8d43f281db0685 0xbdc2fd80e901e2 0xb8c63086fe8047 0x9144bc40259a7a)) (q (w 0x13431040278032 0x39ec24685791a7a 0x644e58a7f0bf6 0x2a3c0d381308057) (w 0x430c843902be 0xa2440381db0406 0x1c9458780e901a6 0xb617c83870bf6)))) (q (q (q (w 0x143c34085790049 0xbe43928533005a 0x16c0158653004e 0x272c5878a7f0bf6) (w 0x2b9c00840258032 0x123472989c50c2e 0x2c3c53f85fb1cf6 0xa22008c0191396)) (q (w 0x2b1c39283870002 0x194122897905f2 0x2c3c53f85fb004a 0x16c00886531396) (w 0x2400585a70032 0x3c00680211366 0x159c4dc40018032 0x26f44d585871516))) (q (q (w 0x84005805b0002 0x772000c0190012 0x171419980670142 0x1b4c3c5804700c6) (w 0x640c4400b8b8a 0x3e0548056801b 0x41c36985b30029 0xa04112833d1c3e)) (q (w 0x2e9c1c4819104f2 0xd041eb8d871c36 0x18743a78393033a 0x19bc6658587091e) (w 0x3c532801905d2 0x332c13982e9001a 0x2cf41b940118032 0x1a72008c48f0022))))) (q (q (q (q (w 0x644cc40218032 0x9e00c8316804b 0x39ea015c0191d59 0x64771402d8032) (w 0xde00c82ba805f 0x86a020c0190f89 0x640e240478032 0x13600c82e08093)) (q (w 0x20a00cc0190ba9 0x32027c2f30c76 0x168424b400d8002 0x18d43308c6f1c0a) (w 0x66c57e8e1b06ca 0x19bc02781130026 0x24c2c386cd1a8e 0x340078a651996))) (q (q (w 0x441178ccb0126 0x502006c00100aa 0x7841f6863b078a 0x1545328d5503ae) (w 0xdcc00082730126 0x44117800d08ae 0x360008ccb00aa 0x4632f83df1481)) (q (w 0xc7a009c0070125 0x3562027c0931902 0x85c37183d904f2 0x24c33f8ccb02d2) (w 0x15c579837280af 0x13c36d831f091e 0x2e40b440578882 0x19fc665804f0db6)))) (q (q (q (w 0xfb40448093063e 0xc7c220827300ae 0x159c006c001001a 0x345cf805a809f) (w 0x24c027831f1996 0x8c392400d8002 0xd0417b83cf0047 0x163400386db0016)) (q (w 0x1a24345865307d2 0x17ec049867f063e 0x10a4049404f845e 0xbdc2fd802280af) (w 0xfa41968023879e 0xddc11786530126 0x13c02b800b0682 0x12f4344868b04e6))) (q (q (w 0x4049867f063e 0x19bc0ff8055001a 0x3400082730126 0x15e6ab8092809f) (w 0xfa42c5858d0045 0xd043a586530126 0x24c2a0822f0016 0x18c0ea80570db6)) (q (w 0x9cc25e80570db6 0x13c02a800d0002 0x24c64086da8017 0x29aa011c31f04e6) (w 0x16842e283330476 0x2c22085c10046 0x2e0068001091e 0xfa400582c506e5)))))) (q (q (q (q (q (w 0x342ed82730126 0x8e2b3800b8002 0x13e1eb8d8703bd 0xc0ca80a703d1) (w 0x1d7c0228b471536 0xcda001c5870216 0x26a022c10907d6 0x15e0118005067e)) (q (w 0x1514026800f0069 0xd3c05689150bf6 0x16602a80570046 0x252202ecd0700dd) (w 0x17449e8b3d001e 0x35244a289470a16 0x16442a8951193a 0xeac027400f80aa))) (q (q (w 0x13e36984b317ce 0x1f540fb8ae1122e 0x1141eb80110376 0xd3c48f8915009a) (w 0x15c19c8005067e 0x7a202bc02300aa 0x254464e89450092 0x3e007805710aa)) (q (w 0x4046c3803f0db5 0x2d04511403f8b92 0xcfc58e84fd007e 0x1c01886da807f) (w 0xd2c1f68093000a 0xc6139802304b2 0x4e3ea801302a9 0x12604985870851)))) (q (q (q (w 0x11412a804f06e5 0x4c02480110376 0x9641a583ed0062 0x1419f8055007e) (w 0x332c24782730046 0xd32007c00f0023 0xce2009c0050812 0x1419f81af075e)) (q (w 0x12018c023001e 0xd2c1f68023075e 0xcfc0d7827304b2 0x3c0188023000a) (w 0x8c29f8004801f 0x27dc5b1400f801e 0x42c06c84b101ae 0x87c07c846300aa))) (q (q (w 0x254410081bb1bce 0xce419f818b127a 0x251464e83f906a2 0x3c0028e19069a) (w 0x38641a685a70046 0x440078023000a 0xcc4f340118ace 0x147c1788c450bf2)) (q (w 0x3843bf801500f2 0x8c4538813701fa 0x15443f801f0abe 0xa43c5833f037e) (w 0x8c002800f0022 0x1d042de8272803f 0xa41fc801f0063 0x440078023000a))))) (q (q (q (q (w 0x6ac01b875e801f 0x361c7364011801e 0x460078011000e 0x444a3800f1699) (w 0x1f52008c00f0356 0x4600883e31c4a 0x4600880050001 0x62c000834d1b8d)) (q (w 0xd34000401f8022 0x7e008801f0b4e 0x4400f831b0001 0x41a784688023) (w 0x7e00781ab0022 0xed2011c3390001 0x94200fc00f003e 0x44026835b1526))) (q (q (w 0x8c00f80010b4e 0x2f4c000401f8022 0x2008c011003e 0x25d200fc0ad069e) (w 0x246400280071b0e 0x3c4a58001069e 0x17ec33f85448047 0x8e00080230053)) (q (w 0x3c01185a70769 0xd3c20489148047 0x40028947069a 0x2011c0230022) (w 0x8c0088c9d0026 0x460118c9d003e 0x163c6af849f18b5 0x35fc7488afb1296)))) (q (q (q (w 0x3bc01680070032 0x21241b0853b0a2a 0x6ac0088001000a 0x371c19c4007801e) (w 0x62c0008005069a 0x140044007800e 0x441f880068027 0x263a003c0110026)) (q (w 0x361c015401994ca 0x1c008800f06c2 0x2200fc01107e2 0x4400f80ad069e) (w 0x440098007193a 0x262e0825e800f 0xcfc0028011000e 0x170c00640018002))) (q (q (w 0xea44f440078016 0xc7c01482728017 0x24c117800f000e 0xc41f6400d8002) (w 0x140008e21190a 0x361c2014011800e 0x1c002800106c2 0x1be2009c00d001e)) (q (w 0xc41f6853b012e 0x4416485110026 0x346658007000a 0x24c007831f0cfe) (w 0x12000c001091e 0x34000800707e2 0x419f80088003 0x60038005001a))))))))) (q (q (q (q (q (q (q (w 0x1cc4da4005860a 0x363988000800f 0x263a007c58703d1 0x29fc4c88cd100ba) (w 0x344cd800d12d6 0x12f2008c00d004a 0x29fc00880b500f6 0xd436987188023)) (q (w 0x1e2c1aa81b70cde 0x266a009c0010886 0x344c8800d0022 0x7e00680248023) (w 0x1400740118022 0x21641358960801f 0xda42aa81348047 0xa72014c001037e))) (q (q (w 0xb6002802b8a16 0x16a018c5670021 0x122c018801109ba 0x4402d800d0032) (w 0x122a018c01f0062 0xc2019c01909ba 0x4b2008c0110b86 0xc66a380350032)) (q (w 0x4201bc1631335 0xcca018c00d0062 0xc6008803101ce 0x265201fcc850021) (w 0x21944cd804584d6 0xfc00b4049816a 0x30c12f403f8002 0x122a026c00106aa)))) (q (q (q (w 0xbec0d58019001e 0x3a6402680310022 0x13e008803f001a 0x25ac22f88e112ad) (w 0x12f400880310356 0x15e006804f00ab 0x8c1358a431841 0x25ac470802280b3)) (q (w 0x4422f899b0022 0x13c02b800d0062 0x264c1568852809f 0x15e748896b132a) (w 0x13c00684bd0356 0x1144b5404f8062 0x3a6402780459336 0xfe018803f001a))) (q (q (w 0x31a01ccd090071 0x4341258321095e 0x291a027c00106aa 0x9c02f80af0326) (w 0x38841aa84bd0356 0x1d341c9804f0002 0x19bc710874b0b06 0xc401f80470022)) (q (w 0xc4010800d00aa 0x340224021807e 0xfc010866f1afe 0x170c00c40218062) (w 0x190471b8031806a 0x124434f403f80b6 0x1b7c43d80458032 0xfc018805b0b86))))) (q (q (q (q (w 0xfc4006805b08be 0x173a010c0110042 0x266c02f801d147e 0xd540268691076e) (w 0x76000800d00b6 0x74006805b006d 0x9c406d401d8022 0xedc03c835905da)) (q (w 0x52400a403f8002 0x6e406f82e70306 0xbbc1db803f08fe 0x402d80270a5e) (w 0x6aa023c0c3097a 0x15625e804f9932 0x3405a804d00b6 0x152026c011003a))) (q (q (w 0x15602d800d0a76 0x17c19b81fb020d 0x8640d5804f06aa 0x3ae402880b500aa) (w 0x4402d804d001a 0x12f4000801d0042 0x1a942c1803a803b 0x266c001898e8077)) (q (w 0x3b52001c0110c3a 0x199c13e81c91db2 0x110c6228ecb0cca 0x741aa80030f16) (w 0x342b386cd0dee 0x3401b80010022 0x1c1c1be404d8ace 0x6f42a58adf07c2)))) (q (q (q (w 0x741aa80030f16 0x3400885670dee 0x13434883b70b62 0x159c00680370002) (w 0x13676d89cc8007 0x7402680591335 0x13e2e18032809b 0x14ec006896b009a)) (q (w 0x1560088003003a 0x173c08386e1152d 0xd540fd8557148e 0x1344b540598002) (w 0x15410c8059001a 0x13600880030042 0x170c39880450c59 0x86402c804d0dbe))) (q (q (w 0xc008801d00aa 0x35fa001c0010042 0x3634016401d8cfe 0x1d340b789730bfa) (w 0x8601a8d7f02ae 0x3584058849f04dd 0x264c2fe8d8d0036 0xe6c1ce8d7f1336)) (q (w 0x8401e80350e9a 0x460088003001a 0x4402d80030061 0x88c1374003801a) (w 0xc00f40118162 0x244c68380728007 0x6e4268915123e 0xe6c6b088650021)))))) (q (q (q (q (q (w 0x1d344cd89930b1e 0x4601a8d0702ae 0x860008a410a45 0x266a003c0071355) (w 0x1c4003800f001a 0x1e05a8a7f06f2 0xb6000808d0b91 0x444cd8a831321)) (q (w 0x33ac167838f022e 0x206c0108d4b058e 0x24b41a889128023 0x3416880108063) (w 0xcfc01680310002 0x4600380b50006 0x6c00783511271 0x18ba00dca7f0062))) (q (q (w 0x400d800d0f4a 0x2d400180070022 0x1c0068036800f 0x3c1a88850800f) (w 0x136401040118216 0x1cc4c8401b87be 0x29fc3a5858d12d6 0xbcc009801b005b)) (q (w 0x344cd8007001a 0x149434389f88037 0x14b40d183f5076e 0x42aa81bf1726) (w 0x255c1a4890e806f 0x6c01b803d801a 0x6e0038003067e 0x11649c8351123d)))) (q (q (q (w 0x33ac2a5843b071d 0x281c2e083331036 0x17146f281c300a6 0x82026c0010aa2) (w 0x4c38982eb0da2 0x774016866f0082 0x70c02284bd009a 0xc19f8443001a)) (q (w 0x400d80070f16 0xf0c03089f88027 0xbac20b8415076e 0x29c409a80ff080a) (w 0x177400b8555037e 0xcfc00d801317f2 0x4003878b0006 0xd440564007803e))) (q (q (w 0xb442e740139852 0x2a04018801100be 0x1c70c8003067e 0xcfc70c8a810026) (w 0x344cd80070006 0x3e007898e8023 0xc19f80090021 0x18ec51f4011800e)) (q (w 0x32c00c81508027 0x2a5a00cc00101b6 0x5200cc01914a2 0x20c0098019108e) (w 0x417980c50c76 0x410981e68027 0x6400980248033 0x1b2009c003067e))))) (q (q (q (q (w 0x18ec00980ff01f6 0xcfc01b800d1336 0x1e00380110006 0x4e1cc83490159) (w 0xc00880070079 0x30a41a38398800f 0x130c0068c988033 0xc00880070bba)) (q (w 0x460068b90800f 0x382c714401b800e 0x38741e187610d4a 0x6c00381ab06ae) (w 0x12412440218002 0xc00b8013001a 0x4010801b000e 0x5dc66d81968027))) (q (q (w 0x144023803f02fe 0x41db84490086 0x32401d8664805b 0x10a018c25b00ee) (w 0xb4018866f0e7e 0x840d5804900ae 0x1c009801b001a 0xf400680250002)) (q (w 0x2652009c0210006 0x12f2010c00d000e 0x25ac010801d04d6 0x344cd800d0026) (w 0x1fa009c00d004a 0x2a02010c46906a2 0x1c0d58003067e 0x1c4b581ab1932)))) (q (q (q (w 0xd44494402d801a 0xc0168031921e 0x70c016c013001a 0xa6c18e840c806f) (w 0x400a8a011dea 0x1a944f08022802b 0x12f400a84670c56 0xa409b817b01fe)) (q (w 0xb40df85550096 0x1774261833f0036 0x86453880030032 0x1c0098037002e) (w 0x2401040158002 0xb400a804517f2 0x4c0038003067e 0x1e24489288007))) (q (q (w 0x16a004c5670005 0xc2e180030066 0x340128009001a 0x902004c0dd0007) (w 0x4e00080030e62 0x1d346c6816f0055 0xddc01a815716d6 0x560028a7f0006)) (q (w 0x16c46f788670249 0x321400a800b174e 0xe9c00b83d70762 0xc009811f06d2) (w 0x2b7414e400b8002 0x5bc4c985fd0a16 0x55c5dc8d7f12fa 0x266a00ac005006a))))))) (q (q (q (q (w 0x24007c865001e 0x260018377002a 0xb9420883db0809 0x2c00481bf0f16) (w 0x47c3988369074e 0x9400080030026 0x315a004c0010e62 0xe9c1eb840f0276)) (q (w 0x1d32005c00106d2 0x19fc6d38591053a 0x263c01789950c4e 0xddc432892912fa) (w 0x2c00b80050006 0x4c0018731004e 0xe2005c0010012 0x2a2c33f874d000a))) (q (q (w 0x266c003899512ae 0x7443c401590ca 0x1cc42ed8014802f 0x4c001800b05ea) (w 0x28a00ac0010012 0x2194494899b000e 0xbd400a8995000a 0x4c00187310016)) (q (w 0x562003c0010012 0xc8420680df0366 0xf746b2806b0276 0xda41d3805b1492) (w 0x1c012400b8002 0x1cc400480130016 0xaa003c0010006 0xc1bb8d7f1b1a)))) (q (q (q (w 0x142fe874b02de 0x359400040099326 0x24a400280a28003 0xf6413c8000800b) (w 0x37400783330003 0x44005c003001a 0x341dc899a801f 0x462b3800f801e)) (q (w 0x3400ac04f00b5 0x1d32007c011001e 0x3400580350012 0xc00085c88013) (w 0x266c00289948003 0x5c00080058062 0x4c0048007001a 0x12f461181aa8003))) (q (w 0x14004800d0002 0x2400680170026 0x11bc0014001800e 0x2001c001001e) (w 0x7c001800d002a 0x400682748003 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h42 h44 h50 h52 h58 h59 h61 h64 h96 h107 h111 h114 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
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
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2456873 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R u1 Z6 1),(R u1 Z6 1)⟩,Z907,(R u96 Z1623 96),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u7 Z292 7),Z3935,(R u7 Z292 7),(R u7 Z292 7)⟩,(R Z1055 u69 69),Z1829,(R u50 Z2765 50)⟩,⟨⟨(R u107 Z510 107),Z4012,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u57 Z1231 57),(R u111 (R u71 Z2004 71) 111),Z2890⟩,⟨⟨(R u70 Z679 70),Z4105,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1453 u61 61) u157 157),(R (R Z2327 u105 105) u125 125),(R u96 Z3305 96)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3743,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z942,(R u1 Z1650 1),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z315,Z3951,Z315,Z315⟩,(R u70 Z1099 70),Z1863,(R Z2802 u114 114)⟩,⟨⟨Z554,Z4032,Z554,Z554⟩,(R Z1316 u89 89),Z2048,(R u57 Z2927 57)⟩,⟨⟨(R u111 (R u71 Z730 71) 111),Z4135,(R u111 (R u71 Z730 71) 111),(R u111 (R u71 Z730 71) 111)⟩,Z1500,Z2361,Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3897,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z982,Z1730,Z2683⟩,⟨⟨(R u1 Z386 1),Z3974,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1142 71),(R u6 Z1912 6),Z2821⟩,⟨⟨(R Z601 u5 5),(R Z4052 u42 42),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1377,(R u111 (R u107 Z2203 107) 111),Z3096⟩,⟨⟨Z787,Z4158,Z787,Z787⟩,Z1532,(R u111 (R u107 Z2413 107) 111),Z3417⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3915,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1004,(R u107 Z1783 107),Z2730⟩,⟨⟨Z460,Z3992,Z460,Z460⟩,(R Z1189 u32 32),(R u70 Z1951 70),Z2844⟩,⟨⟨(R u6 Z641 6),Z4073,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1409,Z2266,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u50 Z860 50),(R u96 Z1566 96),(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R u1 Z15 1),(R u1 Z15 1)⟩,Z919,(R u96 Z1631 96),(R u57 Z2505 57)⟩,⟨⟨(R u7 Z297 7),Z3939,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1069 6),Z1837,(R u50 Z2770 50)⟩,⟨⟨(R u107 Z519 107),Z4016,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1274,Z2019,Z2900⟩,⟨⟨(R u7 Z694 7),Z4111,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1476 u89 89) u125 125),Z2333,(R u96 Z3309 96)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3756,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z949,(R u65 Z1670 65),Z2639⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3957 u42 42),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1105,Z1881,Z2808⟩,⟨⟨Z559,(R Z4037 u42 42),Z559,Z559⟩,Z1339,Z2059,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z752,Z4139,Z752,Z752⟩,(R u96 Z1509 96),Z2366,Z3375⟩⟩,⟨⟨⟨Z161,Z3901,Z161,Z161⟩,Z987,(R Z1745 u114 114),Z2693⟩,⟨⟨(R u65 Z405 65),Z3978,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1150 71),(R u6 Z1921 6),Z2830⟩,⟨⟨Z610,Z4058,Z610,Z610⟩,Z1385,(R u107 Z2250 107),Z3178⟩,⟨⟨(R u1 Z804 1),Z4162,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1547,(R u111 Z2418 111),Z3443⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3921,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1028 u5 5),Z1795,(R Z2750 u125 125)⟩,⟨⟨Z473,Z3998,Z473,Z473⟩,Z1196,(R u7 Z1968 7),Z2849⟩,⟨⟨(R u6 Z648 6),Z4078,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u96 Z1413 96),Z2276,(R u111 Z3247 111)⟩,⟨Z876,Z1571,(R u111 Z2464 111),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R u65 Z22 65),(R u65 Z22 65)⟩,Z926,(R u96 Z1636 96),(R u50 Z2551 50)⟩,⟨⟨(R u71 Z303 71),Z3943,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1076 6),Z1846,Z2782⟩,⟨⟨Z529,Z4023,Z529,Z529⟩,(R (R Z1291 u58 58) u154 154),Z2028,Z2904⟩,⟨⟨(R u71 Z714 71),(R Z4117 u42 42),(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1480 u89 89) u125 125),Z2345,Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3823,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z972 u148 148),Z1693,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3964,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1118 7),Z1889,Z2812⟩,⟨⟨Z576,Z4043,Z576,Z576⟩,Z1356,(R u57 Z2081 57),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z769,Z4144,Z769,Z769⟩,Z1513,Z2371,Z3382⟩⟩,⟨⟨⟨Z187,Z3905,Z187,Z187⟩,Z995,Z1758,(R Z2699 u114 114)⟩,⟨⟨Z433,Z3982,Z433,Z433⟩,(R u71 Z1156 71),(R u70 Z1935 70),Z2835⟩,⟨⟨Z619,Z4062,Z619,Z619⟩,Z1395,(R u107 Z2254 107),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨⟨(R u65 Z824 65),Z4166,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1553,(R u111 Z2422 111),Z3472⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3927,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1037,Z1806,(R u50 Z2754 50)⟩,⟨⟨Z486,Z4004,Z486,Z486⟩,(R u96 Z1204 96),(R u71 Z1991 71),Z2855⟩,⟨⟨(R u70 Z661 70),Z4084,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1420 96),(R (R (R Z2299 u47 47) u61 61) u173 173),(R u96 Z3294 96)⟩,⟨(R Z895 u114 114),Z1578,Z2472,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3697,(R u65 Z27 65),(R u65 Z27 65)⟩,Z933,Z1640,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z311 71),Z3947,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1091 70),Z1850,Z2793⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4028,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R Z1295 u58 58) u154 154),Z2038,Z2909⟩,⟨⟨(R u71 Z723 71),(R Z4121 u42 42),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1488,Z2356,Z3322⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z977 u52 52) u148 148),(R Z1715 u42 42),Z2679⟩,⟨⟨(R u1 Z376 1),Z3970,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1127 7),(R Z1900 u69 69),Z2817⟩,⟨⟨Z580,Z4047,Z580,Z580⟩,(R (R Z1372 u89 89) u123 123),(R u122 Z2160 122),(R u122 Z3090 122)⟩,⟨⟨(R u96 Z777 96),Z4154,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1519 96),(R u111 (R u107 Z2409 107) 111),Z3388⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3909,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1000,Z1775,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z448,Z3986,Z448,Z448⟩,Z1176,(R u70 Z1946 70),Z2839⟩,⟨⟨(R Z628 u69 69),Z4068,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1404,(R u107 Z2258 107),(R u122 Z3202 122)⟩,⟨Z847,(R u96 Z1562 96),(R u111 Z2432 111),Z3500⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3931,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1045,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u50 Z2760 50)⟩,⟨⟨Z503,Z4008,Z503,Z503⟩,(R u57 Z1223 57),(R u111 (R u71 Z1999 71) 111),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u70 Z673 70),Z4088,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1430,(R u111 Z2304 111),(R u96 Z3299 96)⟩,⟨Z900,(R u96 Z1615 96),Z2487,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3632,(R u1 Z7 1),(R u1 Z7 1)⟩,Z911,(R u96 Z1626 96),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z294 7),Z3936,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1057,Z1832,(R u50 Z2766 50)⟩,⟨⟨Z512,Z4013,Z512,Z512⟩,(R u57 Z1232 57),Z2011,Z2895⟩,⟨⟨Z682,Z4107,Z682,Z682⟩,(R (R Z1454 u61 61) u157 157),Z2329,(R u96 Z3306 96)⟩⟩,⟨⟨⟨Z35,Z3745,Z35,Z35⟩,Z945,(R u1 Z1655 1),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3952,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1100 70),Z1869,(R Z2805 u114 114)⟩,⟨⟨Z555,Z4033,Z555,Z555⟩,Z1322,Z2049,(R u57 Z2928 57)⟩,⟨⟨(R u111 (R u71 Z732 71) 111),Z4136,(R u111 (R u71 Z732 71) 111),(R u111 (R u71 Z732 71) 111)⟩,(R Z1502 u32 32),Z2362,Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3898,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z983,(R Z1742 u114 114),Z2690⟩,⟨⟨(R Z391 u137 137),Z3975,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u71 Z1144 71),(R u6 Z1914 6),Z2823⟩,⟨⟨(R Z602 u5 5),Z4054,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1378,(R u107 Z2205 107),Z3098⟩,⟨⟨Z792,Z4159,Z792,Z792⟩,Z1534,(R u111 (R u107 Z2414 107) 111),Z3424⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3916,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1019,Z1784,Z2736⟩,⟨⟨Z463,(R Z3993 u42 42),Z463,Z463⟩,(R u96 Z1191 96),Z1952,Z2845⟩,⟨⟨(R u6 Z642 6),Z4074,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1410,Z2267,(R (R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u50 Z863 50),(R u96 Z1567 96),(R (R (R Z2459 u47 47) u64 64) u176 176),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,(R u1 Z17 1),(R u1 Z17 1)⟩,Z921,(R u96 Z1633 96),(R u57 Z2506 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3940,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1071 6),Z1839,(R u50 Z2771 50)⟩,⟨⟨Z521,Z4017,Z521,Z521⟩,Z1280,Z2022,Z2901⟩,⟨⟨(R u7 Z697 7),Z4112,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1477 u89 89) u125 125),Z2337,(R u96 Z3310 96)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3817,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z950,(R u65 Z1673 65),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3958 u42 42),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1110,Z1883,Z2809⟩,⟨⟨Z564,Z4039,Z564,Z564⟩,(R (R Z1344 u59 59) u155 155),Z2060,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R Z760 u32 32),Z4141,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1510 96),Z2367,Z3376⟩⟩,⟨⟨⟨Z162,Z3902,Z162,Z162⟩,Z989,Z1746,(R Z2694 u114 114)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3979,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1152 71),(R u6 Z1923 6),Z2832⟩,⟨⟨Z612,Z4059,Z612,Z612⟩,Z1389,(R u107 Z2251 107),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R u1 Z806 1),Z4163,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1549,(R u111 (R u107 Z2419 107) 111),Z3446⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3922,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1032,Z1799,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z474,Z3999,Z474,Z474⟩,(R u96 Z1198 96),(R u7 Z1974 7),Z2850⟩,⟨⟨(R u6 Z650 6),(R Z4079 u42 42),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1414 96),Z2281,(R u111 Z3257 111)⟩,⟨Z882,Z1572,(R u111 Z2465 111),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,Z928,(R u96 Z1637 96),(R u50 Z2560 50)⟩,⟨⟨(R u71 Z308 71),Z3944,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1077 6),Z1847,Z2783⟩,⟨⟨Z532,Z4024,Z532,Z532⟩,(R (R Z1292 u58 58) u154 154),Z2033,Z2906⟩,⟨⟨(R u71 Z717 71),(R Z4118 u42 42),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1481,(R Z2351 u42 42),Z3319⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3824,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z973 u52 52) u148 148),(R u50 Z1696 50),(R Z2645 u123 123)⟩,⟨⟨Z368,Z3967,Z368,Z368⟩,(R u7 Z1120 7),Z1890,Z2813⟩,⟨⟨Z577,Z4044,Z577,Z577⟩,Z1365,(R u57 Z2083 57),(R u122 (R Z2998 u114 114) 122)⟩,⟨⟨(R u96 Z771 96),Z4145,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1516,Z2379,Z3384⟩⟩,⟨⟨⟨Z188,Z3906,Z188,Z188⟩,Z996,(R Z1768 u43 43),Z2700⟩,⟨⟨(R Z443 u42 42),Z3983,(R Z443 u42 42),(R Z443 u42 42)⟩,Z1158,(R u70 Z1938 70),Z2836⟩,⟨⟨Z622,Z4063,Z622,Z622⟩,(R Z1400 u32 32),(R u107 Z2255 107),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R u65 Z830 65),Z4167,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1555 u32 32),(R u111 Z2424 111),Z3489⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3928,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1039,Z1812,Z2755⟩,⟨⟨(R Z496 u43 43),Z4005,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u96 Z1207 96),(R u111 (R u71 Z1993 71) 111),Z2856⟩,⟨⟨(R u70 Z664 70),Z4085,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1421,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3295⟩,⟨(R Z896 u114 114),Z1579,Z2474,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3701,(R u65 Z31 65),(R u65 Z31 65)⟩,Z935,(R u1 Z1644 1),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z312 71),Z3948,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1093 70),Z1851,Z2794⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4029,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u122 Z1310 122),Z2039,Z2910⟩,⟨⟨(R u71 Z726 71),(R Z4122 u42 42),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1490,Z2357,Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z978,Z1720,Z2680⟩,⟨⟨(R u1 Z377 1),Z3971,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1129 7),(R Z1901 u69 69),Z2818⟩,⟨⟨Z590,Z4048,Z590,Z590⟩,(R Z1373 u123 123),(R u122 Z2163 122),(R u122 Z3092 122)⟩,⟨⟨Z778,Z4155,Z778,Z778⟩,(R u96 Z1520 96),(R u111 Z2410 111),Z3390⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3910,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1001,(R u107 Z1777 107),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z450,Z3987,Z450,Z450⟩,(R Z1184 u32 32),(R u70 Z1947 70),Z2840⟩,⟨⟨(R Z630 u69 69),Z4069,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u96 Z1406 96),(R u107 Z2259 107),(R Z3208 u125 125)⟩,⟨(R u50 Z854 50),(R u96 Z1563 96),Z2435,Z3501⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3932,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1048,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2761⟩,⟨⟨(R u107 Z504 107),Z4009,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u57 Z1225 57),(R u71 Z2000 71),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u70 Z674 70),Z4089,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1431,(R u111 Z2306 111),(R u96 Z3300 96)⟩,⟨Z902,(R u96 Z1618 96),(R u57 (R u50 Z2490 50) 57),Z3608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R u1 Z9 1),(R u1 Z9 1)⟩,Z913,(R u96 Z1628 96),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z295 7),Z3937,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1060 6),Z1833,Z2767⟩,⟨⟨(R u107 Z513 107),Z4014,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1269,Z2016,Z2896⟩,⟨⟨Z686,Z4108,Z686,Z686⟩,Z1462,Z2331,Z3307⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3746,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z947,(R u1 Z1658 1),Z2626⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3955,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1102 70),(R Z1874 u5 5),Z2806⟩,⟨⟨Z556,Z4034,Z556,Z556⟩,Z1327,Z2051,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨Z739,Z4137,Z739,Z739⟩,(R Z1505 u32 32),Z2363,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3899,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z984,(R Z1743 u114 114),Z2691⟩,⟨⟨(R u65 Z396 65),Z3976,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1146 71),(R u6 Z1915 6),Z2824⟩,⟨⟨(R Z604 u5 5),Z4055,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1379,(R u111 (R u107 Z2214 107) 111),(R Z3103 u123 123)⟩,⟨⟨(R u1 Z795 1),Z4160,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1545,(R u111 (R u107 Z2415 107) 111),Z3427⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3917 u42 42),(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1025 u5 5),(R u107 Z1786 107),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z468,(R Z3994 u42 42),Z468,Z468⟩,Z1193,Z1958,Z2846⟩,⟨⟨(R u6 Z644 6),Z4075,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1411,Z2268,(R (R (R (R Z3237 u47 47) u59 59) u61 61) u191 191)⟩,⟨Z866,(R u96 Z1569 96),(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3645,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z924,(R u96 Z1634 96),(R u50 Z2547 50)⟩,⟨⟨(R u71 Z301 71),Z3941,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1073 6),Z1841,Z2777⟩,⟨⟨Z527,Z4018,Z527,Z527⟩,Z1281,Z2023,Z2902⟩,⟨⟨(R u7 Z700 7),(R Z4114 u42 42),(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1478 u125 125),Z2339,Z3311⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3818,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z951,(R u65 Z1679 65),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3962,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1113 7),Z1884,Z2810⟩,⟨⟨Z574,Z4040,Z574,Z574⟩,(R (R Z1345 u59 59) u155 155),Z2061,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R Z763 u32 32),Z4142,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u96 Z1511 96),Z2368,Z3378⟩⟩,⟨⟨⟨Z163,Z3903,Z163,Z163⟩,Z990,Z1749,(R Z2695 u114 114)⟩,⟨⟨Z421,Z3980,Z421,Z421⟩,(R u71 Z1153 71),(R u6 Z1924 6),Z2833⟩,⟨⟨Z616,Z4060,Z616,Z616⟩,Z1390,(R u107 Z2252 107),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R Z814 u145 145),Z4164,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1550,(R u111 (R u107 Z2420 107) 111),Z3469⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3923,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1034,Z1800,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z477,Z4000,Z477,Z477⟩,(R u96 Z1200 96),(R u7 Z1977 7),Z2853⟩,⟨⟨(R u6 Z651 6),Z4081,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1418 96),Z2283,(R (R Z3259 u123 123) u125 125)⟩,⟨Z892,Z1573,(R u111 Z2470 111),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R u65 Z25 65),(R u65 Z25 65)⟩,Z929,(R u96 Z1638 96),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z309 71),Z3945,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1086 70),Z1848,Z2787⟩,⟨⟨Z538,Z4026,Z538,Z538⟩,(R (R Z1293 u58 58) u154 154),Z2034,Z2907⟩,⟨⟨(R u71 Z720 71),(R Z4119 u42 42),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1486,(R Z2354 u42 42),Z3320⟩⟩,⟨⟨⟨Z88,Z3825,Z88,Z88⟩,(R (R Z975 u52 52) u148 148),(R u50 Z1699 50),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u1 Z370 1),Z3968,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1124 7),Z1892,Z2814⟩,⟨⟨Z578,Z4045,Z578,Z578⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2086 u42 42) u43 43),Z3052⟩,⟨⟨Z772,Z4146,Z772,Z772⟩,Z1517,Z2380,Z3385⟩⟩,⟨⟨⟨Z189,Z3907,Z189,Z189⟩,Z998,(R Z1772 u43 43),Z2703⟩,⟨⟨(R Z446 u42 42),Z3984,(R Z446 u42 42),(R Z446 u42 42)⟩,Z1163,(R u70 Z1941 70),Z2837⟩,⟨⟨Z625,Z4065,Z625,Z625⟩,(R u96 Z1402 96),(R u107 Z2256 107),(R u122 Z3195 122)⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1558 u32 32),(R u111 (R u107 Z2425 107) 111),Z3491⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3929,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1041,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u50 Z2758 50)⟩,⟨⟨(R Z500 u43 43),Z4006,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1212,(R u71 Z1994 71),Z2857⟩,⟨⟨(R u70 Z667 70),Z4086,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1425,(R (R Z2301 u61 61) u173 173),(R u96 Z3297 96)⟩,⟨(R Z897 u114 114),Z1586,Z2476,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3703,(R u65 Z32 65),(R u65 Z32 65)⟩,Z937,(R u1 Z1647 1),Z2594⟩,⟨⟨(R u71 Z313 71),Z3949,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1095 70),Z1852,(R Z2800 u114 114)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4030,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1312,Z2043,Z2911⟩,⟨⟨(R u111 (R u71 Z727 71) 111),Z4132,(R u111 (R u71 Z727 71) 111),(R u111 (R u71 Z727 71) 111)⟩,Z1491,Z2358,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3895,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z979,Z1721,Z2681⟩,⟨⟨(R u1 Z379 1),Z3972,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1130 7),(R Z1902 u69 69),Z2819⟩,⟨⟨Z596,Z4049,Z596,Z596⟩,(R (R Z1374 u89 89) u123 123),(R Z2165 u105 105),(R u122 Z3093 122)⟩,⟨⟨(R u96 Z781 96),Z4156,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1522 96),(R u111 Z2411 111),Z3413⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3911,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1002,Z1778,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z451,Z3988,Z451,Z451⟩,Z1186,(R u70 Z1949 70),Z2841⟩,⟨⟨Z633,Z4071,Z633,Z633⟩,(R u96 Z1407 96),Z2260,Z3211⟩,⟨Z856,(R u96 Z1564 96),Z2450,Z3505⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3933,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1051 u69 69),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2762⟩,⟨⟨Z506,Z4010,Z506,Z506⟩,(R u57 Z1226 57),(R u111 (R u71 Z2002 71) 111),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u70 Z676 70),(R Z4102 u42 42),(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1450 u61 61) u157 157),Z2311,(R u96 Z3303 96)⟩,⟨Z903,(R u96 Z1620 96),(R u57 (R u50 Z2493 50) 57),Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3635,(R u1 Z10 1),(R u1 Z10 1)⟩,Z916,(R u96 Z1629 96),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z296 7),Z3938,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1063 6),Z1835,Z2768⟩,⟨⟨(R u107 Z516 107),Z4015,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1270,Z2017,Z2898⟩,⟨⟨(R u7 Z691 7),Z4110,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1468,Z2332,(R u96 Z3308 96)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3749,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z948,(R Z1661 u161 161),Z2630⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3956,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1103 70),(R Z1875 u5 5),Z2807⟩,⟨⟨Z558,Z4036,Z558,Z558⟩,Z1333,Z2054,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z746,Z4138,Z746,Z746⟩,(R u96 Z1508 96),Z2365,Z3373⟩⟩,⟨⟨⟨Z141,Z3900,Z141,Z141⟩,Z986,(R Z1744 u114 114),Z2692⟩,⟨⟨(R u65 Z399 65),Z3977,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1148 71),(R u6 Z1920 6),Z2829⟩,⟨⟨Z609,Z4057,Z609,Z609⟩,Z1384,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3158⟩,⟨⟨(R u1 Z798 1),Z4161,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1546,(R u111 Z2416 111),Z3441⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3918 u42 42),(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1027 u5 5),(R u107 Z1789 107),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z472,Z3997,Z472,Z472⟩,(R u96 Z1194 96),(R u7 Z1965 7),Z2847⟩,⟨⟨(R u6 Z647 6),Z4076,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1412 96),Z2269,(R u111 Z3245 111)⟩,⟨Z873,(R u96 Z1570 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,Z925,(R u96 Z1635 96),(R u50 Z2548 50)⟩,⟨⟨(R u71 Z302 71),Z3942,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1074 6),Z1844,Z2781⟩,⟨⟨Z528,(R Z4021 u42 42),Z528,Z528⟩,Z1286,Z2025,Z2903⟩,⟨⟨(R u7 Z703 7),(R Z4115 u42 42),(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1479 u89 89) u125 125),Z2343,Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3820,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z952,(R (R Z1687 u105 105) u113 113),(R Z2643 u113 113)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3963,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1116 7),Z1886,Z2811⟩,⟨⟨Z575,Z4042,Z575,Z575⟩,(R (R Z1346 u59 59) u155 155),Z2062,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u96 Z768 96),Z4143,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1512,Z2369,Z3380⟩⟩,⟨⟨⟨Z164,Z3904,Z164,Z164⟩,Z992,Z1752,(R Z2697 u114 114)⟩,⟨⟨Z424,Z3981,Z424,Z424⟩,(R u71 Z1155 71),(R u6 Z1925 6),Z2834⟩,⟨⟨Z618,Z4061,Z618,Z618⟩,Z1391,(R u107 Z2253 107),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R u65 Z821 65),Z4165,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1552,(R u111 (R u107 Z2421 107) 111),Z3470⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3924,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1035,Z1803,Z2753⟩,⟨⟨Z480,Z4003,Z480,Z480⟩,Z1202,(R u71 Z1988 71),Z2854⟩,⟨⟨(R u6 Z653 6),Z4082,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1419 96),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3292⟩,⟨(R Z894 u114 114),Z1575,(R u111 Z2471 111),Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3696,(R u65 Z26 65),(R u65 Z26 65)⟩,Z931,(R u96 Z1639 96),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z310 71),Z3946,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1089 70),Z1849,Z2788⟩,⟨⟨Z544,Z4027,Z544,Z544⟩,(R (R Z1294 u58 58) u154 154),Z2035,Z2908⟩,⟨⟨(R u111 (R u71 Z721 71) 111),(R Z4120 u42 42),(R u111 (R u71 Z721 71) 111),(R u111 (R u71 Z721 71) 111)⟩,Z1487,(R Z2355 u42 42),Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z976 u52 52) u148 148),(R u50 Z1705 50),Z2678⟩,⟨⟨(R u1 Z373 1),Z3969,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1126 7),Z1895,Z2815⟩,⟨⟨Z579,Z4046,Z579,Z579⟩,(R (R Z1371 u89 89) u123 123),(R u122 Z2157 122),(R u122 Z3089 122)⟩,⟨⟨(R u96 Z775 96),Z4153,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1518 96),Z2381,Z3386⟩⟩,⟨⟨⟨Z190,Z3908,Z190,Z190⟩,Z999,(R u107 Z1774 107),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R Z447 u42 42),Z3985,(R Z447 u42 42),(R Z447 u42 42)⟩,Z1170,(R u70 Z1944 70),Z2838⟩,⟨⟨(R Z627 u69 69),(R Z4066 u42 42),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1403,(R u107 Z2257 107),(R u122 Z3201 122)⟩,⟨Z845,(R u96 Z1561 96),(R u111 (R u107 Z2427 107) 111),Z3498⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3930,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1043,(R (R Z1821 u44 44) u164 164),(R u50 Z2759 50)⟩,⟨⟨Z501,Z4007,Z501,Z501⟩,(R u57 Z1220 57),(R u71 Z1997 71),Z2859⟩,⟨⟨(R u70 Z668 70),Z4087,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1428,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3298⟩,⟨Z898,(R u96 Z1614 96),Z2479,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3706,(R u65 Z33 65),(R u65 Z33 65)⟩,Z939,(R u1 Z1649 1),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3950,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1097 70),Z1860,(R Z2801 u114 114)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4031,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u122 Z1315 122),Z2045,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z729 71),Z4134,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1499,Z2360,Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3896,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z981,Z1724,Z2682⟩,⟨⟨(R u1 Z383 1),Z3973,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1139 71),Z1905,Z2820⟩,⟨⟨Z599,Z4051,Z599,Z599⟩,Z1375,(R u111 (R u107 Z2201 107) 111),Z3095⟩,⟨⟨(R u96 Z784 96),Z4157,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1523 96),(R u111 Z2412 111),Z3415⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3912,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1003,(R u107 Z1780 107),Z2729⟩,⟨⟨Z459,Z3991,Z459,Z459⟩,(R Z1187 u32 32),(R u70 Z1950 70),Z2843⟩,⟨⟨(R u6 Z635 6),Z4072,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u96 Z1408 96),Z2262,(R (R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u50 Z858 50),(R u96 Z1565 96),(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3517⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3934,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1053 u69 69),Z1828,(R u50 Z2764 50)⟩,⟨⟨(R u107 Z507 107),Z4011,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u57 Z1229 57),(R u71 Z2003 71),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u70 Z677 70),Z4104,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1451 u61 61) u157 157),(R u111 Z2317 111),Z3304⟩,⟨Z905,(R u96 Z1621 96),(R u57 (R u50 Z2496 50) 57),Z3611⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
